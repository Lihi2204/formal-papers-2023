module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.ContinuousPolicyApprox
public import Papers.arxiv_2306_14224.RiskSensitivePoisson
public import Papers.arxiv_2306_14224.RiskSensitiveStationary

/-!
# Continuous Policy Approximation for Risk-Sensitive Optimal Value (`Proposition 5`)

Formalization of Proposition `\ref{prop5}` of Łukasz Stettner, *Long run stochastic control
problems with general discounting* (`arXiv:2306.14224`, Section 3, lines 591–616).

## Main declarations

- `Papers.«arxiv-2306.14224».SatisfiesA3.satisfiesB1_sq` &
  `Papers.«arxiv-2306.14224».SatisfiesA3.satisfiesB1Uniform_sq`: uniform density minorization
  `(A.3)` implies `(B.1)` and action-uniform `(B.1)` with constant $M^2$.
- `Papers.«arxiv-2306.14224».prop5`: under `(A.3)` and `[TietzeExtension U]`, for every
  $\gamma \in \mathbb{R}$ and $x \in E$,
  $\lambda^\gamma = \sup_{u \in C(E, U)} \lambda^{u, \gamma}$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 3 lines
591–616). In Proposition `\ref{prop5}` (`Ge.tex`, line 591), the source assumes only that $U$ is
compact without `[TietzeExtension U]` needed to extend continuous restrictions from compact
subsets of $E$ to $C(E, U)$ (inherited from Proposition `\ref{prop1}`). See
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2306_14224

universe u v

/-! ### 1. Uniform Minorization Consequences of `(A.3)` -/

section UniformMinorization

lemma SatisfiesA3.satisfiesB1Uniform_sq {E U : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U] [MeasurableSpace U]
    [Nonempty E] [Nonempty U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M) :
    SatisfiesB1Uniform P (M ^ 2) where
  one_le := by nlinarith [hA3.one_le_M]
  ratio_le w x x' a a' := by
    have := hA3.isProb
    have hM0 : 0 ≤ M := hA3.M_pos.le
    have hinv0 : 0 ≤ 1 / M := div_nonneg zero_le_one hM0
    have hint_w : Integrable (fun y ↦ Real.exp (w y)) η :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp w.continuous.measurable).aestronglyMeasurable
        (Real.exp ‖w‖) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y)))
    have hpos_η : 0 < ∫ y, Real.exp (w y) ∂η := by
      have hlow : Real.exp (-‖w‖) ≤ ∫ y, Real.exp (w y) ∂η := by
        calc
          Real.exp (-‖w‖) = ∫ _y, Real.exp (-‖w‖) ∂η := by simp
          _ ≤ ∫ y, Real.exp (w y) ∂η :=
              integral_mono (integrable_const _) hint_w fun y ↦
                Real.exp_le_exp.mpr (neg_le_of_abs_le (w.norm_coe_le_norm y))
      exact lt_of_lt_of_le (Real.exp_pos _) hlow
    have h_int_eq : ∀ q : E × U,
        ∫ y, Real.exp (w y) ∂P q = ∫ y, p q y * Real.exp (w y) ∂η := by
      intro q
      have hwith : P q = η.withDensity (fun y ↦ ENNReal.ofReal (p q y)) := by
        ext B hB
        rw [hA3.kernel_eq q B hB, withDensity_apply _ hB]
      rw [hwith, integral_withDensity_eq_integral_toReal_smul
        (hA3.measurable_density.of_uncurry_left.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hp0 : 0 ≤ p q y := hinv0.trans (hA3.density_lower q y)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hp0]
    have h_int_bdd : ∀ q : E × U, Integrable (fun y ↦ p q y * Real.exp (w y)) η := by
      intro q
      refine Integrable.of_bound
        ((hA3.measurable_density.of_uncurry_left).mul
          (Real.continuous_exp.measurable.comp w.continuous.measurable)).aestronglyMeasurable
        (M * Real.exp ‖w‖) (ae_of_all _ fun y ↦ ?_)
      have hp0 : 0 ≤ p q y := hinv0.trans (hA3.density_lower q y)
      rw [Real.norm_of_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)]
      exact mul_le_mul (hA3.density_upper q y)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y)))
        (Real.exp_pos _).le hM0
    have h_num : ∫ y, Real.exp (w y) ∂P (x, a) ≤ M * ∫ y, Real.exp (w y) ∂η := by
      rw [h_int_eq, ← integral_const_mul]
      exact integral_mono (h_int_bdd _) (hint_w.const_mul M) fun y ↦
        mul_le_mul_of_nonneg_right (hA3.density_upper _ y) (Real.exp_pos _).le
    have h_den : (1 / M) * ∫ y, Real.exp (w y) ∂η ≤ ∫ y, Real.exp (w y) ∂P (x', a') := by
      rw [h_int_eq, ← integral_const_mul]
      exact integral_mono (hint_w.const_mul (1 / M)) (h_int_bdd _) fun y ↦
        mul_le_mul_of_nonneg_right (hA3.density_lower _ y) (Real.exp_pos _).le
    have h_den_pos : 0 < ∫ y, Real.exp (w y) ∂P (x', a') :=
      lt_of_lt_of_le (mul_pos (div_pos zero_lt_one hA3.M_pos) hpos_η) h_den
    rw [div_le_iff₀ h_den_pos]
    have hM_sq : M = M ^ 2 * (1 / M) := by field_simp [hA3.M_pos.ne']
    calc
      ∫ y, Real.exp (w y) ∂P (x, a) ≤ M * ∫ y, Real.exp (w y) ∂η := h_num
      _ = (M ^ 2 * (1 / M)) * ∫ y, Real.exp (w y) ∂η := congrArg (· * _) hM_sq
      _ = M ^ 2 * ((1 / M) * ∫ y, Real.exp (w y) ∂η) := mul_assoc _ _ _
      _ ≤ M ^ 2 * ∫ y, Real.exp (w y) ∂P (x', a') :=
          mul_le_mul_of_nonneg_left h_den (sq_nonneg M)

lemma SatisfiesA3.satisfiesB1_sq {E U : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace U] [MeasurableSpace U]
    [Nonempty E] [Nonempty U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M) :
    SatisfiesB1 P (M ^ 2) :=
  hA3.satisfiesB1Uniform_sq.satisfiesB1

end UniformMinorization

/-! ### 2. Continuous Policy Approximation for Risk-Sensitive Optimal Value (`Proposition 5`) -/

section RiskContinuousApprox

private noncomputable def multStepIter {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U]
    (P : Kernel (E × U) E) (γ : ℝ) (c : (E × U) →ᵇ ℝ) (v : E → U) : ℕ → (E → ℝ) → E → ℝ
  | 0, g, y => g y
  | n + 1, g, y => ∫ z, Real.exp (γ * c (y, v y)) * multStepIter P γ c v n g z ∂P (y, v y)

private lemma multStepIter_measurable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (γ : ℝ) (c : (E × U) →ᵇ ℝ)
    (v : E → U) (hv : Measurable v) :
    ∀ (n : ℕ) {g : E → ℝ}, Measurable g → Measurable (multStepIter P γ c v n g)
  | 0, _, hg => hg
  | n + 1, g, hg => by
    have hstep : Measurable (fun q : E × U ↦
        ∫ z, Real.exp (γ * c q) * multStepIter P γ c v n g z ∂P q) := by
      have hprod : Measurable (fun p : (E × U) × E ↦
          Real.exp (γ * c p.1) * multStepIter P γ c v n g p.2) :=
        (Real.continuous_exp.measurable.comp
          ((c.continuous.measurable.comp measurable_fst).const_mul γ)).mul
          ((multStepIter_measurable P γ c v hv n hg).comp measurable_snd)
      exact (hprod.stronglyMeasurable.integral_kernel_prod_right').measurable
    exact hstep.comp (measurable_id.prodMk hv)

private lemma multStepIter_nonneg_and_le {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (γ : ℝ) (c : (E × U) →ᵇ ℝ) (v : E → U) :
    ∀ (n : ℕ) {g : E → ℝ} {B : ℝ}, 0 ≤ B → (∀ y, 0 ≤ g y ∧ g y ≤ B) →
      ∀ y, 0 ≤ multStepIter P γ c v n g y ∧
        multStepIter P γ c v n g y ≤ Real.exp ((n : ℝ) * |γ| * ‖c‖) * B
  | 0, g, B, _, hg, y => by
    simp only [multStepIter, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
    exact hg y
  | n + 1, g, B, hB, hg, y => by
    dsimp only [multStepIter]
    rw [integral_const_mul]
    have ih := fun z ↦ multStepIter_nonneg_and_le P γ c v n hB hg z
    have hlow : 0 ≤ ∫ z, multStepIter P γ c v n g z ∂P (y, v y) :=
      integral_nonneg fun z ↦ (ih z).1
    have hhigh : ∫ z, multStepIter P γ c v n g z ∂P (y, v y) ≤
        Real.exp ((n : ℝ) * |γ| * ‖c‖) * B := by
      by_cases hmeas : Integrable (multStepIter P γ c v n g) (P (y, v y))
      · calc
          ∫ z, multStepIter P γ c v n g z ∂P (y, v y)
            ≤ ∫ _z, Real.exp ((n : ℝ) * |γ| * ‖c‖) * B ∂P (y, v y) :=
              integral_mono hmeas (integrable_const _) fun z ↦ (ih z).2
          _ = Real.exp ((n : ℝ) * |γ| * ‖c‖) * B := by simp
      · rw [integral_undef hmeas]
        positivity
    refine ⟨mul_nonneg (Real.exp_pos _).le hlow, ?_⟩
    have hc_le : γ * c (y, v y) ≤ |γ| * ‖c‖ := by
      calc
        γ * c (y, v y) ≤ |γ * c (y, v y)| := le_abs_self _
        _ = |γ| * |c (y, v y)| := abs_mul _ _
        _ ≤ |γ| * ‖c‖ := mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg _)
    calc
      Real.exp (γ * c (y, v y)) * ∫ z, multStepIter P γ c v n g z ∂P (y, v y)
        ≤ Real.exp (|γ| * ‖c‖) * (Real.exp ((n : ℝ) * |γ| * ‖c‖) * B) :=
          mul_le_mul (Real.exp_le_exp.mpr hc_le) hhigh hlow (Real.exp_pos _).le
      _ = (Real.exp (|γ| * ‖c‖) * Real.exp ((n : ℝ) * |γ| * ‖c‖)) * B := by ring
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * |γ| * ‖c‖) * B := by
          rw [← Real.exp_add]
          congr 2
          push_cast
          ring

private lemma multStepIter_succ_right {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U]
    (P : Kernel (E × U) E) (γ : ℝ) (c : (E × U) →ᵇ ℝ) (v : E → U) :
    ∀ (n : ℕ) (g : E → ℝ) (y : E),
      multStepIter P γ c v (n + 1) g y =
        multStepIter P γ c v n (multStepIter P γ c v 1 g) y
  | 0, _, _ => rfl
  | n + 1, g, y => by
      have ih : multStepIter P γ c v (n + 1) g =
          multStepIter P γ c v n (multStepIter P γ c v 1 g) :=
        funext fun z ↦ multStepIter_succ_right P γ c v n g z
      change ∫ z, Real.exp (γ * c (y, v y)) * multStepIter P γ c v (n + 1) g z ∂P (y, v y) =
        ∫ z, Real.exp (γ * c (y, v y)) *
          multStepIter P γ c v n (multStepIter P γ c v 1 g) z ∂P (y, v y)
      rw [ih]

private lemma sum_Iic_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Finset.Iic n, f j.1) = ∑ j ∈ Finset.range (n + 1), f j := by
  rw [← Nat.range_succ_eq_Iic, Finset.sum_coe_sort]

private lemma multStepIter_eq_integral_trajMeasure {E U : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    [TopologicalSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] [OpensMeasurableSpace (E × U)] [MeasurableEq U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (γ : ℝ) (c : (E × U) →ᵇ ℝ)
    (v : E → U) (hv : Measurable v)
    {g : E → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ y, 0 ≤ g y ∧ g y ≤ B) :
    ∀ (n : ℕ) (y : E),
      multStepIter P γ c v n g y =
        ∫ ω, Real.exp (∑ j ∈ Finset.range n, γ * c (ω j)) * g (ω n).1
          ∂trajMeasure P y (AdmissibleStrategy.ofStationary v hv)
  | 0, y => by
    simp only [multStepIter, Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
    have hmap := trajMeasure_map_state_zero P y (AdmissibleStrategy.ofStationary v hv)
    have h1 : ∫ ω, g (ω 0).1 ∂trajMeasure P y (AdmissibleStrategy.ofStationary v hv) =
        ∫ z, g z ∂((trajMeasure P y (AdmissibleStrategy.ofStationary v hv)).map
          (fun ω : ℕ → E × U ↦ (ω 0).1)) :=
      (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        hg_meas.aestronglyMeasurable).symm
    rw [h1, hmap, integral_dirac]
  | n + 1, y => by
    let G : (Π _ : Finset.Iic n, E × U) → ℝ := fun h ↦
      Real.exp (∑ j : Finset.Iic n, γ * c (h j))
    have hGm : Measurable G := Real.continuous_exp.measurable.comp
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ)
    have hGb : ∀ h, |G h| ≤ Real.exp (((n + 1 : ℕ) : ℝ) * |γ| * ‖c‖) := fun h ↦ by
      dsimp only [G]
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc
        ∑ j : Finset.Iic n, γ * c (h j)
          ≤ ∑ _j : Finset.Iic n, |γ| * ‖c‖ := Finset.sum_le_sum fun j _ ↦
            (le_abs_self (γ * c (h j))).trans ((abs_mul γ (c (h j))).symm ▸
              mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg γ))
        _ = ((n + 1 : ℕ) : ℝ) * |γ| * ‖c‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Iic,
              nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            ring
    have htower := integral_trajMeasure_mul_state P y
      (AdmissibleStrategy.ofStationary v hv) n hGm hGb hg_meas
      fun z ↦ by rw [abs_of_nonneg (hg_bd z).1]; exact (hg_bd z).2
    have hprod_lhs :
        (fun ω : ℕ → E × U ↦
          G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * g (ω (n + 1)).1) =
        fun ω : ℕ → E × U ↦
          Real.exp (∑ j ∈ Finset.range (n + 1), γ * c (ω j)) * g (ω (n + 1)).1 := by
      ext ω
      dsimp only [G, Preorder.frestrictLe]
      congr 2
      change ∑ j : Finset.Iic n, γ * c (ω j.1) = _
      exact sum_Iic_eq_sum_range n (fun j ↦ γ * c (ω j))
    rw [← hprod_lhs, htower]
    have hae := trajMeasure_ae_ofMarkov P y 0 (fun _ ↦ v) (fun _ ↦ hv) n
    have hae_eq : ∀ᵐ ω ∂trajMeasure P y (AdmissibleStrategy.ofStationary v hv),
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * (∫ z, g z ∂P (ω n)) =
        Real.exp (∑ j ∈ Finset.range n, γ * c (ω j)) *
          (∫ z, Real.exp (γ * c ((ω n).1, v (ω n).1)) * g z ∂P ((ω n).1, v (ω n).1)) := by
      filter_upwards [hae] with ω hact
      have hq : ω n = ((ω n).1, v (ω n).1) := Prod.ext rfl hact
      dsimp only [G, Preorder.frestrictLe]
      rw [hq, integral_const_mul]
      have hsum_split :
          (∑ j : Finset.Iic n, γ * c (ω j.1)) =
            (∑ j ∈ Finset.range n, γ * c (ω j)) + γ * c ((ω n).1, v (ω n).1) := by
        rw [sum_Iic_eq_sum_range n (fun j ↦ γ * c (ω j)), Finset.sum_range_succ, ← hq]
      change Real.exp (∑ j : Finset.Iic n, γ * c (ω j.1)) * _ = _
      rw [hsum_split, Real.exp_add, mul_assoc]
    rw [integral_congr_ae hae_eq, multStepIter_succ_right]
    exact multStepIter_eq_integral_trajMeasure P γ c v hv
      (multStepIter_measurable P γ c v hv 1 hg_meas)
      (mul_nonneg (Real.exp_pos _).le hB)
      (fun z ↦ multStepIter_nonneg_and_le P γ c v 1 hB hg_bd z) n y

private lemma tendsto_multStepIter_ae_of_satisfiesA3 {E U : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    (γ : ℝ) (c : (E × U) →ᵇ ℝ)
    (u_seq : ℕ → E → U) (hu_seq : ∀ k, Measurable (u_seq k))
    (u : E → U) (hu : Measurable u)
    (hu_ae : ∀ᵐ y ∂η, Tendsto (fun k ↦ u_seq k y) atTop (𝓝 (u y))) :
    ∀ n : ℕ, ∀ᵐ y ∂η,
      Tendsto (fun k ↦ multStepIter P γ c (u_seq k) n (fun _ ↦ 1) y) atTop
        (𝓝 (multStepIter P γ c u n (fun _ ↦ 1) y))
  | 0 => ae_of_all _ fun _ ↦ tendsto_const_nhds
  | n + 1 => by
    have := hA3.isProb
    have ih := tendsto_multStepIter_ae_of_satisfiesA3 hA3 γ c u_seq hu_seq u hu hu_ae n
    filter_upwards [hu_ae] with y hy_u
    let fn : ℕ → E → ℝ := fun k z ↦
      p (y, u_seq k y) z * Real.exp (γ * c (y, u_seq k y)) *
        multStepIter P γ c (u_seq k) n (fun _ ↦ 1) z
    let f_lim : E → ℝ := fun z ↦
      p (y, u y) z * Real.exp (γ * c (y, u y)) *
        multStepIter P γ c u n (fun _ ↦ 1) z
    have heq_k : ∀ k : ℕ,
        multStepIter P γ c (u_seq k) (n + 1) (fun _ ↦ 1) y = ∫ z, fn k z ∂η := by
      intro k
      dsimp only [multStepIter]
      have hwith : P (y, u_seq k y) =
          η.withDensity (fun z ↦ ENNReal.ofReal (p (y, u_seq k y) z)) := by
        ext B hB
        rw [hA3.kernel_eq (y, u_seq k y) B hB, withDensity_apply _ hB]
      rw [hwith, integral_withDensity_eq_integral_toReal_smul
        (hA3.measurable_density.of_uncurry_left.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hp0 : 0 ≤ p (y, u_seq k y) z :=
        (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower _ z)
      simp only [fn, smul_eq_mul, ENNReal.toReal_ofReal hp0]
      ring
    have heq_lim :
        multStepIter P γ c u (n + 1) (fun _ ↦ 1) y = ∫ z, f_lim z ∂η := by
      dsimp only [multStepIter]
      have hwith : P (y, u y) = η.withDensity (fun z ↦ ENNReal.ofReal (p (y, u y) z)) := by
        ext B hB
        rw [hA3.kernel_eq (y, u y) B hB, withDensity_apply _ hB]
      rw [hwith, integral_withDensity_eq_integral_toReal_smul
        (hA3.measurable_density.of_uncurry_left.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hp0 : 0 ≤ p (y, u y) z :=
        (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower _ z)
      simp only [f_lim, smul_eq_mul, ENNReal.toReal_ofReal hp0]
      ring
    simp_rw [heq_k]
    rw [heq_lim]
    let B_dom : ℝ := M * Real.exp (((n + 1 : ℕ) : ℝ) * |γ| * ‖c‖)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_dom)
      (fun k ↦ (((hA3.measurable_density.of_uncurry_left).mul measurable_const).mul
        (multStepIter_measurable P γ c (u_seq k) (hu_seq k) n
          measurable_const)).aestronglyMeasurable)
      (integrable_const B_dom)
      (fun k ↦ ae_of_all _ fun z ↦ ?_)
      (?_)
    · have hp0 : 0 ≤ p (y, u_seq k y) z :=
        (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower _ z)
      have hm_bd := multStepIter_nonneg_and_le P γ c (u_seq k) n zero_le_one
        (fun _ ↦ ⟨zero_le_one, le_rfl⟩) z
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) hm_bd.1)]
      have hc_le : γ * c (y, u_seq k y) ≤ |γ| * ‖c‖ :=
        (le_abs_self (γ * c (y, u_seq k y))).trans ((abs_mul γ (c (y, u_seq k y))).symm ▸
          mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg γ))
      calc
        p (y, u_seq k y) z * Real.exp (γ * c (y, u_seq k y)) *
            multStepIter P γ c (u_seq k) n (fun _ ↦ 1) z
          ≤ M * Real.exp (|γ| * ‖c‖) * (Real.exp ((n : ℝ) * |γ| * ‖c‖) * 1) :=
            mul_le_mul (mul_le_mul (hA3.density_upper _ z) (Real.exp_le_exp.mpr hc_le)
              (Real.exp_pos _).le hA3.M_pos.le) hm_bd.2 hm_bd.1
              (mul_nonneg hA3.M_pos.le (Real.exp_pos _).le)
        _ = B_dom := by
            have h_exp : Real.exp (|γ| * ‖c‖) * Real.exp ((n : ℝ) * |γ| * ‖c‖) =
                Real.exp (((n + 1 : ℕ) : ℝ) * |γ| * ‖c‖) := by
              rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
              congr 1
              ring
            dsimp only [B_dom]
            rw [mul_one, mul_assoc, h_exp]
    · filter_upwards [ih] with z hz_m
      have hp_tend : Tendsto (fun k ↦ p (y, u_seq k y) z) atTop (𝓝 (p (y, u y) z)) :=
        (hA3.continuous_density z).continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hy_u)
      have hc_tend : Tendsto (fun k ↦ Real.exp (γ * c (y, u_seq k y))) atTop
          (𝓝 (Real.exp (γ * c (y, u y)))) :=
        (Real.continuous_exp.comp (continuous_const.mul c.continuous)).continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hy_u)
      exact (hp_tend.mul hc_tend).mul hz_m

private lemma stationary_riskReward_eq_of_poisson_sol {E U : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (v : E → U) (hv : Measurable v)
    (w : E →ᵇ ℝ) (lam : ℝ) {R : ℝ} (hw_nn : ∀ y, 0 ≤ w y) (hw_le : ∀ y, w y ≤ R)
    (hpois : ∀ y, w y = (c (y, v y) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, v y)))
    (x : E) :
    riskReward P c γ x (AdmissibleStrategy.ofStationary v hv) = lam := by
  have hR_nn : 0 ≤ R := (hw_nn x).trans (hw_le x)
  have htele : ∀ n : ℕ,
      Real.exp (w x) =
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv) := by
    intro n
    have h1 := integral_exp_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ γ) (fun _ ↦ lam)
      (fun _ ↦ w) (fun _ ↦ w.continuous.measurable) (Cw := R)
      (fun _ y ↦ by rw [abs_of_nonneg (hw_nn y)]; exact hw_le y)
      0 (fun _ ↦ v) (fun _ ↦ hv) n
      (fun _ _ y ↦ by linarith [hpois y]) x
    simpa [AdmissibleStrategy.ofStationary_def] using h1.symm
  have hbound : ∀ {n : ℕ} (hn : 1 ≤ n),
      |(γ * (n : ℝ))⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, c (ω j))
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv)) - lam| ≤
      (2 * R) / (|γ| * (n : ℝ)) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, c (ω j)
    let Zn : ℝ := ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv)
    have hZn_pos : 0 < Zn := by
      have hlow : Real.exp (-|γ| * (n : ℝ) * ‖c‖) ≤ Zn := by
        calc
          Real.exp (-|γ| * (n : ℝ) * ‖c‖)
            = ∫ _ω, Real.exp (-|γ| * (n : ℝ) * ‖c‖)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv) := by simp
          _ ≤ Zn := integral_mono (integrable_const _)
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                    c.continuous.measurable.comp
                      (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
                (Real.exp (|γ| * (n : ℝ) * ‖c‖))
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  rw [abs_mul]
                  have hsum : |Yn ω| ≤ (n : ℝ) * ‖c‖ :=
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
                  nlinarith [abs_nonneg γ]))
              fun ω ↦ Real.exp_le_exp.mpr (by
                have hsum : |Yn ω| ≤ (n : ℝ) * ‖c‖ :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
                have h1 := (abs_le.mp hsum).1
                have h2 := (abs_le.mp hsum).2
                rcases le_or_gt 0 γ with hγ0 | hγ0
                · rw [abs_of_nonneg hγ0]; nlinarith
                · rw [abs_of_neg hγ0]; nlinarith)
      exact lt_of_lt_of_le (Real.exp_pos _) hlow
    let Iw : ℝ := ∫ ω, Real.exp (γ * Yn ω + w (ω n).1)
      ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv)
    have hshift :
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv) =
        Real.exp (-γ * (n : ℝ) * lam) * Iw := by
      dsimp only [Iw]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Yn]
      rw [← Real.exp_add]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum]
      ring
    have hint_w_bounds : 1 * Zn ≤ Iw ∧ Iw ≤ Real.exp R * Zn := by
      have hint1 : Integrable (fun ω : ℕ → E × U ↦ Real.exp (γ * Yn ω))
          (trajMeasure P x (AdmissibleStrategy.ofStationary v hv)) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            ((Finset.measurable_sum (Finset.range n) fun j _ ↦
              c.continuous.measurable.comp
                (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
          (Real.exp (|γ| * (n : ℝ) * ‖c‖))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul]
            have hsum : |Yn ω| ≤ (n : ℝ) * ‖c‖ :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
            nlinarith [abs_nonneg γ])
      have hint2 : Integrable (fun ω : ℕ → E × U ↦ Real.exp (γ * Yn ω + w (ω n).1))
          (trajMeasure P x (AdmissibleStrategy.ofStationary v hv)) :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (((Finset.measurable_sum (Finset.range n) fun j _ ↦
              c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ).add
              (w.continuous.measurable.comp
                (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
          (Real.exp (|γ| * (n : ℝ) * ‖c‖ + R))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ?_
            have hsum : |Yn ω| ≤ (n : ℝ) * ‖c‖ :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
            have h1 : γ * Yn ω ≤ |γ| * (n : ℝ) * ‖c‖ :=
              (le_abs_self (γ * Yn ω)).trans ((abs_mul γ (Yn ω)).symm ▸ by nlinarith [abs_nonneg γ])
            linarith [h1, hw_le (ω n).1])
      dsimp only [Iw, Zn]
      constructor
      · rw [one_mul]
        exact integral_mono hint1 hint2 fun ω ↦ Real.exp_le_exp.mpr (by linarith [hw_nn (ω n).1])
      · rw [← integral_const_mul]
        refine integral_mono hint2 (hint1.const_mul (Real.exp R)) fun ω ↦ ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hw_le (ω n).1])
    have hexp_wx := htele n
    rw [hshift] at hexp_wx
    have hlog_eq : w x = -γ * (n : ℝ) * lam + Real.log Iw := by
      have h1 := congrArg Real.log hexp_wx
      rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne'
        (lt_of_lt_of_le hZn_pos (one_mul Zn ▸ hint_w_bounds.1)).ne', Real.log_exp] at h1
      exact h1
    have hlog_low : Real.log Zn ≤ Real.log Iw :=
      Real.log_le_log hZn_pos (one_mul Zn ▸ hint_w_bounds.1)
    have hlog_high : Real.log Iw ≤ R + Real.log Zn := by
      have h1 := Real.log_le_log (lt_of_lt_of_le hZn_pos (one_mul Zn ▸ hint_w_bounds.1))
        hint_w_bounds.2
      rwa [Real.log_mul (Real.exp_pos _).ne' hZn_pos.ne', Real.log_exp] at h1
    have hdiff_prod : |Real.log Zn - γ * (n : ℝ) * lam| ≤ 2 * R := by
      rw [abs_le]
      constructor <;> linarith [hlog_eq, hlog_low, hlog_high, hw_nn x, hw_le x]
    have hident : (γ * (n : ℝ))⁻¹ * Real.log Zn - lam =
        (γ * (n : ℝ))⁻¹ * (Real.log Zn - γ * (n : ℝ) * lam) := by
      field_simp [hγ, hnpos.ne']
    rw [hident, abs_mul, abs_inv, abs_mul, abs_of_pos hnpos, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hdiff_prod (mul_nonneg hγ_abs_pos.le hnpos.le)
  have htend : Tendsto (fun n : ℕ ↦
      (γ * (n : ℝ))⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, c (ω j))
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary v hv))) atTop (𝓝 lam) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / (|γ| * ε))
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    rw [Real.dist_eq]
    refine (hbound hn1).trans_lt ?_
    rw [div_lt_iff₀ (mul_pos hγ_abs_pos hnpos)]
    have hN_lt : 2 * R / (|γ| * ε) < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
    rw [div_lt_iff₀ (mul_pos hγ_abs_pos hε)] at hN_lt
    nlinarith
  rw [riskReward_def, riskDiscountedReward_def]
  simp only [one_mul, discountPartialSum_const_one]
  exact htend.liminf_eq

private lemma rawSpan_comp_le_local {α β : Type*} [Nonempty α] (f : β → ℝ) (g : α → β)
    (hbddA : BddAbove (Set.range f)) (hbddB : BddBelow (Set.range f)) :
    rawSpan (fun a ↦ f (g a)) ≤ rawSpan f := by
  rw [rawSpan_def, rawSpan_def]
  have h1 : (⨆ a, f (g a)) ≤ ⨆ b, f b := ciSup_le fun a ↦ le_ciSup hbddA (g a)
  have h2 : (⨅ b, f b) ≤ ⨅ a, f (g a) := le_ciInf fun a ↦ ciInf_le hbddB (g a)
  linarith

private lemma riskReward_bddAbove_local {E U : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (E × U)]
    {P : Kernel (E × U) E} [IsMarkovKernel P] {γ : ℝ} (hγ : γ ≠ 0)
    (c : (E × U) →ᵇ ℝ) (x : E) :
    BddAbove (Set.range fun V : AdmissibleStrategy E U ↦ riskReward P c γ x V) := by
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨V, rfl⟩
  dsimp only
  rw [riskReward_def, riskDiscountedReward_def]
  simp only [one_mul, discountPartialSum_const_one]
  have hev : ∀ᶠ n : ℕ in atTop,
      (γ * (n : ℝ))⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, c (ω j)) ∂trajMeasure P x V) ≤ ‖c‖ := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, c (ω j)
    have hsum_bd : ∀ ω, |Yn ω| ≤ (n : ℝ) * ‖c‖ := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
    have hint : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          ((Finset.measurable_sum (Finset.range n) fun j _ ↦
            c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
        (Real.exp (|γ| * (n : ℝ) * ‖c‖))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]; nlinarith [hsum_bd ω, abs_nonneg γ])
    have hZ_low : Real.exp (-(|γ| * (n : ℝ) * ‖c‖)) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      calc
        Real.exp (-(|γ| * (n : ℝ) * ‖c‖))
          = ∫ _ω, Real.exp (-(|γ| * (n : ℝ) * ‖c‖)) ∂trajMeasure P x V := by simp
        _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
            integral_mono (integrable_const _) hint fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
              nlinarith [hsum_bd ω, abs_nonneg γ])
    have hZ_high : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
        Real.exp (|γ| * (n : ℝ) * ‖c‖) := by
      calc
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
          ≤ ∫ _ω, Real.exp (|γ| * (n : ℝ) * ‖c‖) ∂trajMeasure P x V :=
            integral_mono hint (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
              nlinarith [hsum_bd ω, abs_nonneg γ])
        _ = Real.exp (|γ| * (n : ℝ) * ‖c‖) := by simp
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_low
    have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
        |γ| * (n : ℝ) * ‖c‖ := by
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at h1
      · have h1 := Real.log_le_log hZ_pos hZ_high; rwa [Real.log_exp] at h1
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_inv, abs_mul, abs_of_pos hnpos]
    have h1 := mul_le_mul_of_nonneg_left hlog_abs
      (inv_nonneg.mpr (mul_nonneg hγ_abs_pos.le hnpos.le))
    have h2 : (|γ| * (n : ℝ))⁻¹ * (|γ| * (n : ℝ) * ‖c‖) = ‖c‖ := by
      field_simp [hγ_abs_pos.ne', hnpos.ne']
    linarith
  have hbdd_low : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (γ * (n : ℝ))⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, c (ω j)) ∂trajMeasure P x V)) := by
    refine ⟨-‖c‖, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, c (ω j)
    have hsum_bd : ∀ ω, |Yn ω| ≤ (n : ℝ) * ‖c‖ := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
    have hint : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          ((Finset.measurable_sum (Finset.range n) fun j _ ↦
            c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
        (Real.exp (|γ| * (n : ℝ) * ‖c‖))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]; nlinarith [hsum_bd ω, abs_nonneg γ])
    have hZ_low : Real.exp (-(|γ| * (n : ℝ) * ‖c‖)) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      calc
        Real.exp (-(|γ| * (n : ℝ) * ‖c‖))
          = ∫ _ω, Real.exp (-(|γ| * (n : ℝ) * ‖c‖)) ∂trajMeasure P x V := by simp
        _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
            integral_mono (integrable_const _) hint fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
              nlinarith [hsum_bd ω, abs_nonneg γ])
    have hZ_high : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
        Real.exp (|γ| * (n : ℝ) * ‖c‖) := by
      calc
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
          ≤ ∫ _ω, Real.exp (|γ| * (n : ℝ) * ‖c‖) ∂trajMeasure P x V :=
            integral_mono hint (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
              nlinarith [hsum_bd ω, abs_nonneg γ])
        _ = Real.exp (|γ| * (n : ℝ) * ‖c‖) := by simp
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_low
    have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
        |γ| * (n : ℝ) * ‖c‖ := by
      rw [abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at h1
      · have h1 := Real.log_le_log hZ_pos hZ_high; rwa [Real.log_exp] at h1
    have habs :
        |(γ * (n : ℝ))⁻¹ * Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤ ‖c‖ := by
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos hnpos]
      have h1 := mul_le_mul_of_nonneg_left hlog_abs
        (inv_nonneg.mpr (mul_nonneg hγ_abs_pos.le hnpos.le))
      have h2 : (|γ| * (n : ℝ))⁻¹ * (|γ| * (n : ℝ) * ‖c‖) = ‖c‖ := by
        field_simp [hγ_abs_pos.ne', hnpos.ne']
      linarith
    exact (abs_le.mp habs).1
  exact liminf_le_of_le hbdd_low fun b hb ↦ by
    obtain ⟨n, hbn, hnc⟩ := (hb.and hev).exists
    linarith

/-- **Proposition 5** (`Ge.tex`, `\label{prop5}`, lines 591–616): Under `(A.3)` and the Tietze
extension property `[TietzeExtension U]`, for every $\gamma \in \mathbb{R}$ and $x \in E$,
$$\lambda^\gamma = \sup_{u \in C(E, U)} \lambda^{u, \gamma}.$$ -/
theorem prop5 {E : Type u} {U : Type v}
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)] [MeasurableEq U] [TietzeExtension.{u, v} U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    (c : (E × U) →ᵇ ℝ) (γ : ℝ) (x : E) :
    riskValue P c γ x =
      ⨆ u : C(E, U), riskReward P c γ x
        (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
  have : Nonempty C(E, U) := ⟨ContinuousMap.const E (Classical.arbitrary U)⟩
  have : Nonempty (AdmissibleStrategy E U) :=
    ⟨AdmissibleStrategy.ofStationary (fun _ ↦ Classical.arbitrary U) measurable_const⟩
  by_cases hγ : γ = 0
  · subst hγ
    simp [riskValue_def, riskReward_def, riskDiscountedReward_def]
  · have := hA3.isProb
    have hA1 := hA3.satisfiesA1
    have hA2 := hA3.satisfiesA2
    have hB1 := SatisfiesA3.satisfiesB1_sq hA3
    have hreg : RiskBellmanRegime P c (ProbabilityTheory.dobrushinCoeff P) γ :=
      Or.inl ⟨M ^ 2, hB1⟩
    obtain ⟨w_u, lam_u, u_hat, hu_hat, _, hw_u_nn, hw_u_B1, _, _, hpois_u, hval_u⟩ :=
      cor6 hA1 hA2 c hγ hreg
    rw [(hval_u x).1]
    have hbdd_cont : BddAbove (Set.range fun u : C(E, U) ↦
        riskReward P c γ x (AdmissibleStrategy.ofStationary u u.continuous.measurable)) := by
      obtain ⟨B, hB⟩ := riskReward_bddAbove_local (P := P) hγ c x
      refine ⟨B, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact (le_ciSup (riskReward_bddAbove_local (P := P) hγ c x)
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)).trans
        (ciSup_le fun V ↦ hB ⟨V, rfl⟩)
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨u_seq, hu_ae⟩ := exists_continuous_approx_ae_of_polish_tietze η u_hat hu_hat
      let R : ℝ := rawSpan (fun q ↦ γ * c q) + Real.log (M ^ 2)
      have hw_u_le : ∀ y, w_u y ≤ R := hw_u_B1 (M ^ 2) hB1
      have hR_nn : 0 ≤ R := (hw_u_nn x).trans (hw_u_le x)
      have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
      obtain ⟨n, hn_gt⟩ := exists_nat_gt (4 * R / (|γ| * ε))
      let n₁ : ℕ := max n 1
      have hn₁_pos : 1 ≤ n₁ := le_max_right n 1
      have hn₁_real : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
      have hm_ae := tendsto_multStepIter_ae_of_satisfiesA3 hA3 γ c (fun k ↦ (u_seq k : E → U))
        (fun k ↦ (u_seq k).continuous.measurable) u_hat hu_hat hu_ae n₁
      have hex_x₁ : ∃ x₁ : E,
          Tendsto (fun k ↦ multStepIter P γ c (u_seq k) n₁ (fun _ ↦ 1) x₁) atTop
            (𝓝 (multStepIter P γ c u_hat n₁ (fun _ ↦ 1) x₁)) := by
        by_contra hall
        push Not at hall
        have hzero : η Set.univ = 0 := by
          rw [ae_iff] at hm_ae
          have hsub : (Set.univ : Set E) ⊆
              {y | ¬ Tendsto (fun k ↦ multStepIter P γ c (u_seq k) n₁ (fun _ ↦ 1) y) atTop
                (𝓝 (multStepIter P γ c u_hat n₁ (fun _ ↦ 1) y))} := fun y _ ↦ hall y
          exact le_antisymm ((measure_mono hsub).trans hm_ae.le) bot_le
        exact absurd hzero (by simp)
      obtain ⟨x₁, hx₁_tend⟩ := hex_x₁
      have hZ_hat_pos : 0 < multStepIter P γ c u_hat n₁ (fun _ ↦ 1) x₁ := by
        rw [multStepIter_eq_integral_trajMeasure P γ c u_hat hu_hat measurable_const zero_le_one
          (fun _ ↦ ⟨zero_le_one, le_rfl⟩) n₁ x₁]
        simp only [mul_one]
        have hlow : Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖) ≤
            ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) := by
          calc
            Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖)
              = ∫ _ω, Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖)
                  ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) := by simp
            _ ≤ ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
                  ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) :=
                integral_mono (integrable_const _)
                  (Integrable.of_bound
                    (Real.continuous_exp.measurable.comp
                      (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                        (c.continuous.measurable.comp
                          (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
                    (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖))
                    (ae_of_all _ fun ω ↦ by
                      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                      refine Real.exp_le_exp.mpr
                        ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                          ((Finset.abs_sum_le_sum_abs _ _).trans
                            ((Finset.sum_le_sum fun j _ ↦
                              (abs_mul γ (c (ω j))).symm ▸
                                mul_le_mul_of_nonneg_left
                                  (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))))))
                  fun ω ↦ Real.exp_le_exp.mpr (by
                    have hsum : |∑ j ∈ Finset.range n₁, c (ω j)| ≤ (n₁ : ℝ) * ‖c‖ :=
                      (Finset.abs_sum_le_sum_abs _ _).trans
                        ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
                    have h1 := (abs_le.mp hsum).1
                    have h2 := (abs_le.mp hsum).2
                    have hfactor : ∑ j ∈ Finset.range n₁, γ * c (ω j) =
                        γ * ∑ j ∈ Finset.range n₁, c (ω j) := by rw [← Finset.mul_sum]
                    rw [hfactor]
                    rcases le_or_gt 0 γ with hγ0 | hγ0
                    · rw [abs_of_nonneg hγ0]; nlinarith
                    · rw [abs_of_neg hγ0]; nlinarith)
        exact lt_of_lt_of_le (Real.exp_pos _) hlow
      have hlog_tend :
          Tendsto (fun k ↦ Real.log (multStepIter P γ c (u_seq k) n₁ (fun _ ↦ 1) x₁)) atTop
            (𝓝 (Real.log (multStepIter P γ c u_hat n₁ (fun _ ↦ 1) x₁))) :=
        (Real.continuousAt_log hZ_hat_pos.ne').tendsto.comp hx₁_tend
      rw [Metric.tendsto_atTop] at hlog_tend
      obtain ⟨K, hK⟩ := hlog_tend ((|γ| * (n₁ : ℝ)) * (ε / 2)) (by positivity)
      let uK : C(E, U) := u_seq K
      let embedK : C(E × Unit, E × U) :=
        ⟨fun q ↦ (q.1, uK q.1), continuous_fst.prodMk (uK.continuous.comp continuous_fst)⟩
      let PK : Kernel (E × Unit) E := Kernel.comap P embedK embedK.continuous.measurable
      let cK : (E × Unit) →ᵇ ℝ := c.compContinuous embedK
      have hA3_K : SatisfiesA3 PK η (fun q z ↦ p (q.1, uK q.1) z) M :=
        { M_pos := hA3.M_pos
          isProb := hA3.isProb
          measurable_density := hA3.measurable_density.comp
            ((embedK.continuous.measurable.comp measurable_fst).prodMk measurable_snd)
          continuous_density := fun z ↦ (hA3.continuous_density z).comp embedK.continuous
          density_lower := fun q z ↦ hA3.density_lower (q.1, uK q.1) z
          density_upper := fun q z ↦ hA3.density_upper (q.1, uK q.1) z
          kernel_eq := fun q B hB ↦ by
            rw [Kernel.comap_apply]
            exact hA3.kernel_eq (q.1, uK q.1) B hB }
      have hreg_K : RiskBellmanRegime PK cK (ProbabilityTheory.dobrushinCoeff PK) γ :=
        Or.inl ⟨M ^ 2, SatisfiesA3.satisfiesB1_sq hA3_K⟩
      obtain ⟨w_k, lam_k, v_k, hv_k, _, hw_k_nn, hw_k_B1, _, _, hpois_k, _⟩ :=
        cor6 hA3_K.satisfiesA1 hA3_K.satisfiesA2 cK hγ hreg_K
      have hw_k_le : ∀ y, w_k y ≤ R := by
        intro y
        have h1 := hw_k_B1 (M ^ 2) (SatisfiesA3.satisfiesB1_sq hA3_K) y
        have hbddA : BddAbove (Set.range fun q : E × U ↦ γ * c q) :=
          ⟨|γ| * ‖c‖, by
            rintro _ ⟨q, rfl⟩
            exact (le_abs_self (γ * c q)).trans ((abs_mul γ (c q)).symm ▸
              mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg γ))⟩
        have hbddB : BddBelow (Set.range fun q : E × U ↦ γ * c q) :=
          ⟨-(|γ| * ‖c‖), by
            rintro _ ⟨q, rfl⟩
            refine neg_le_of_abs_le ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (abs_nonneg γ)⟩
        have hspan_le :
            rawSpan (fun q : E × Unit ↦ γ * cK q) ≤ rawSpan (fun q : E × U ↦ γ * c q) :=
          rawSpan_comp_le_local (fun q : E × U ↦ γ * c q) embedK hbddA hbddB
        dsimp only [R]; linarith
      have hpois_k' : ∀ y,
          w_k y = (c (y, uK y) - lam_k) * γ + Real.log (∫ z, Real.exp (w_k z) ∂P (y, uK y)) := by
        intro y
        have h1 := hpois_k y
        have hv_eq : v_k y = () := Subsingleton.elim _ _
        rw [hv_eq] at h1
        simpa [PK, cK, embedK, Kernel.comap_apply] using h1
      have hrew_k :
          riskReward P c γ x (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) =
            lam_k :=
        stationary_riskReward_eq_of_poisson_sol c hγ uK uK.continuous.measurable
          w_k lam_k hw_k_nn hw_k_le hpois_k' x
      have htele_u :
          Real.exp (w_u x₁) =
            Real.exp (-γ * (n₁ : ℝ) * lam_u) *
              ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_u (ω n₁).1)
                ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) := by
        have h1 := integral_exp_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ γ) (fun _ ↦ lam_u)
          (fun _ ↦ w_u) (fun _ ↦ w_u.continuous.measurable) (Cw := R)
          (fun _ y ↦ by rw [abs_of_nonneg (hw_u_nn y)]; exact hw_u_le y)
          0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat) n₁
          (fun _ _ y ↦ by linarith [hpois_u y]) x₁
        rw [← h1, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      have htele_k :
          Real.exp (w_k x₁) =
            Real.exp (-γ * (n₁ : ℝ) * lam_k) *
              ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_k (ω n₁).1)
                ∂trajMeasure P x₁
                  (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) := by
        have h1 := integral_exp_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ γ) (fun _ ↦ lam_k)
          (fun _ ↦ w_k) (fun _ ↦ w_k.continuous.measurable) (Cw := R)
          (fun _ y ↦ by rw [abs_of_nonneg (hw_k_nn y)]; exact hw_k_le y)
          0 (fun _ ↦ uK) (fun _ ↦ uK.continuous.measurable) n₁
          (fun _ _ y ↦ by linarith [hpois_k' y]) x₁
        rw [← h1, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      let Z_hat := multStepIter P γ c u_hat n₁ (fun _ ↦ 1) x₁
      let Z_k := multStepIter P γ c uK n₁ (fun _ ↦ 1) x₁
      have hZ_k_pos : 0 < Z_k := by
        dsimp only [Z_k]
        rw [multStepIter_eq_integral_trajMeasure P γ c uK uK.continuous.measurable
          measurable_const zero_le_one (fun _ ↦ ⟨zero_le_one, le_rfl⟩) n₁ x₁]
        simp only [mul_one]
        have hlow : Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖) ≤
            ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) := by
          calc
            Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖)
              = ∫ _ω, Real.exp (-|γ| * (n₁ : ℝ) * ‖c‖)
                  ∂trajMeasure P x₁
                    (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) := by simp
            _ ≤ ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
                  ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) :=
                integral_mono (integrable_const _)
                  (Integrable.of_bound
                    (Real.continuous_exp.measurable.comp
                      (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                        (c.continuous.measurable.comp
                          (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
                    (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖))
                    (ae_of_all _ fun ω ↦ by
                      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                      refine Real.exp_le_exp.mpr
                        ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                          ((Finset.abs_sum_le_sum_abs _ _).trans
                            ((Finset.sum_le_sum fun j _ ↦
                              (abs_mul γ (c (ω j))).symm ▸
                                mul_le_mul_of_nonneg_left
                                  (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))))))
                  fun ω ↦ Real.exp_le_exp.mpr (by
                    have hsum : |∑ j ∈ Finset.range n₁, c (ω j)| ≤ (n₁ : ℝ) * ‖c‖ :=
                      (Finset.abs_sum_le_sum_abs _ _).trans
                        ((Finset.sum_le_sum fun j _ ↦ c.norm_coe_le_norm _).trans_eq (by simp))
                    have h1 := (abs_le.mp hsum).1
                    have h2 := (abs_le.mp hsum).2
                    have hfactor : ∑ j ∈ Finset.range n₁, γ * c (ω j) =
                        γ * ∑ j ∈ Finset.range n₁, c (ω j) := by rw [← Finset.mul_sum]
                    rw [hfactor]
                    rcases le_or_gt 0 γ with hγ0 | hγ0
                    · rw [abs_of_nonneg hγ0]; nlinarith
                    · rw [abs_of_neg hγ0]; nlinarith)
        exact lt_of_lt_of_le (Real.exp_pos _) hlow
      have hZ_hat_eq : Z_hat =
          ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) := by
        simpa [Z_hat] using multStepIter_eq_integral_trajMeasure P γ c u_hat hu_hat
          measurable_const zero_le_one (fun _ ↦ ⟨zero_le_one, le_rfl⟩) n₁ x₁
      have hZ_k_eq : Z_k =
          ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j))
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) := by
        simpa [Z_k] using multStepIter_eq_integral_trajMeasure P γ c uK uK.continuous.measurable
          measurable_const zero_le_one (fun _ ↦ ⟨zero_le_one, le_rfl⟩) n₁ x₁
      have hdiff_bound : |lam_u - lam_k| ≤
          (|Real.log Z_hat - Real.log Z_k| + 2 * R) / (|γ| * (n₁ : ℝ)) := by
        have hint_u_bd :
            Z_hat ≤ ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_u (ω n₁).1)
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) ∧
            ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_u (ω n₁).1)
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) ≤
            Real.exp R * Z_hat := by
          have hint0 : Integrable (fun ω : ℕ → E × U ↦
              Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)))
              (trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat)) :=
            Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                  (c.continuous.measurable.comp
                    (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
              (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr
                  ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                    ((Finset.abs_sum_le_sum_abs _ _).trans
                      ((Finset.sum_le_sum fun j _ ↦
                        (abs_mul γ (c (ω j))).symm ▸
                          mul_le_mul_of_nonneg_left
                            (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)))))
          have hintw : Integrable (fun ω : ℕ → E × U ↦
              Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_u (ω n₁).1))
              (trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat)) :=
            Integrable.of_bound
              ((Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                  (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ)).mul
                (Real.continuous_exp.measurable.comp
                  (w_u.continuous.measurable.comp
                    (measurable_fst.comp (measurable_pi_apply n₁))))).aestronglyMeasurable
              (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖) * Real.exp R)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
                refine mul_le_mul
                  (Real.exp_le_exp.mpr
                    ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                      ((Finset.abs_sum_le_sum_abs _ _).trans
                        ((Finset.sum_le_sum fun j _ ↦
                          (abs_mul γ (c (ω j))).symm ▸
                            mul_le_mul_of_nonneg_left
                              (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)))))
                  (Real.exp_le_exp.mpr (hw_u_le _)) (Real.exp_pos _).le (Real.exp_pos _).le)
          rw [hZ_hat_eq]
          refine ⟨integral_mono hint0 hintw fun ω ↦ ?_, ?_⟩
          · exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (hw_u_nn _))
          · rw [← integral_const_mul]
            refine integral_mono hintw (hint0.const_mul (Real.exp R)) fun ω ↦ ?_
            rw [mul_comm (Real.exp R)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw_u_le _)) (Real.exp_pos _).le
        have hint_k_bd :
            Z_k ≤ ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_k (ω n₁).1)
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) ∧
            ∫ ω, Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_k (ω n₁).1)
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) ≤
            Real.exp R * Z_k := by
          have hint0 : Integrable (fun ω : ℕ → E × U ↦
              Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)))
              (trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable)) :=
            Integrable.of_bound
              (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                  (c.continuous.measurable.comp
                    (measurable_pi_apply j)).const_mul γ)).aestronglyMeasurable
              (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖))
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                refine Real.exp_le_exp.mpr
                  ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                    ((Finset.abs_sum_le_sum_abs _ _).trans
                      ((Finset.sum_le_sum fun j _ ↦
                        (abs_mul γ (c (ω j))).symm ▸
                          mul_le_mul_of_nonneg_left
                            (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)))))
          have hintw : Integrable (fun ω : ℕ → E × U ↦
              Real.exp (∑ j ∈ Finset.range n₁, γ * c (ω j)) * Real.exp (w_k (ω n₁).1))
              (trajMeasure P x₁ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable)) :=
            Integrable.of_bound
              ((Real.continuous_exp.measurable.comp
                (Finset.measurable_sum (Finset.range n₁) fun j _ ↦
                  (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul γ)).mul
                (Real.continuous_exp.measurable.comp
                  (w_k.continuous.measurable.comp
                    (measurable_fst.comp (measurable_pi_apply n₁))))).aestronglyMeasurable
              (Real.exp (|γ| * (n₁ : ℝ) * ‖c‖) * Real.exp R)
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
                refine mul_le_mul
                  (Real.exp_le_exp.mpr
                    ((le_abs_self (∑ j ∈ Finset.range n₁, γ * c (ω j))).trans
                      ((Finset.abs_sum_le_sum_abs _ _).trans
                        ((Finset.sum_le_sum fun j _ ↦
                          (abs_mul γ (c (ω j))).symm ▸
                            mul_le_mul_of_nonneg_left
                              (c.norm_coe_le_norm _) (abs_nonneg γ)).trans_eq
                          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)))))
                  (Real.exp_le_exp.mpr (hw_k_le _)) (Real.exp_pos _).le (Real.exp_pos _).le)
          rw [hZ_k_eq]
          refine ⟨integral_mono hint0 hintw fun ω ↦ ?_, ?_⟩
          · exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (hw_k_nn _))
          · rw [← integral_const_mul]
            refine integral_mono hintw (hint0.const_mul (Real.exp R)) fun ω ↦ ?_
            rw [mul_comm (Real.exp R)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw_k_le _)) (Real.exp_pos _).le
        have hlu_rel : |Real.log Z_hat - γ * (n₁ : ℝ) * lam_u| ≤ R := by
          have h1 := congrArg Real.log htele_u
          rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne'
            (lt_of_lt_of_le hZ_hat_pos hint_u_bd.1).ne', Real.log_exp] at h1
          have h2 := Real.log_le_log hZ_hat_pos hint_u_bd.1
          have h3 := Real.log_le_log (lt_of_lt_of_le hZ_hat_pos hint_u_bd.1) hint_u_bd.2
          rw [Real.log_mul (Real.exp_pos _).ne' hZ_hat_pos.ne', Real.log_exp] at h3
          rw [abs_le]; constructor <;> linarith [h1, h2, h3, hw_u_nn x₁, hw_u_le x₁]
        have hlk_rel : |Real.log Z_k - γ * (n₁ : ℝ) * lam_k| ≤ R := by
          have h1 := congrArg Real.log htele_k
          rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne'
            (lt_of_lt_of_le hZ_k_pos hint_k_bd.1).ne', Real.log_exp] at h1
          have h2 := Real.log_le_log hZ_k_pos hint_k_bd.1
          have h3 := Real.log_le_log (lt_of_lt_of_le hZ_k_pos hint_k_bd.1) hint_k_bd.2
          rw [Real.log_mul (Real.exp_pos _).ne' hZ_k_pos.ne', Real.log_exp] at h3
          rw [abs_le]; constructor <;> linarith [h1, h2, h3, hw_k_nn x₁, hw_k_le x₁]
        have hprod_diff : |γ * (n₁ : ℝ) * (lam_u - lam_k)| ≤
            |Real.log Z_hat - Real.log Z_k| + 2 * R := by
          have hid : γ * (n₁ : ℝ) * (lam_u - lam_k) =
              (Real.log Z_hat - Real.log Z_k) -
              (Real.log Z_hat - γ * (n₁ : ℝ) * lam_u) +
              (Real.log Z_k - γ * (n₁ : ℝ) * lam_k) := by ring
          rw [hid]
          have h1 := abs_add_le
            ((Real.log Z_hat - Real.log Z_k) - (Real.log Z_hat - γ * (n₁ : ℝ) * lam_u))
            (Real.log Z_k - γ * (n₁ : ℝ) * lam_k)
          have h2 := abs_sub (Real.log Z_hat - Real.log Z_k) (Real.log Z_hat - γ * (n₁ : ℝ) * lam_u)
          linarith
        rw [abs_mul, abs_mul, abs_of_pos hn₁_real] at hprod_diff
        exact (le_div_iff₀ (mul_pos hγ_abs_pos hn₁_real)).mpr
          (by linarith [mul_comm (|γ| * (n₁ : ℝ)) |lam_u - lam_k|])
      have hlog_close : |Real.log Z_hat - Real.log Z_k| < (|γ| * (n₁ : ℝ)) * (ε / 2) := by
        have hk := hK K le_rfl
        rw [Real.dist_eq, abs_sub_comm] at hk
        exact hk
      have hR_small : 2 * R / (|γ| * (n₁ : ℝ)) < ε / 2 := by
        rw [div_lt_iff₀ (mul_pos hγ_abs_pos hn₁_real)]
        have hn_lt : 4 * R / (|γ| * ε) < (n₁ : ℝ) :=
          hn_gt.trans_le (by exact_mod_cast le_max_left n 1)
        rw [div_lt_iff₀ (mul_pos hγ_abs_pos hε)] at hn_lt
        nlinarith
      have hlam_close : |lam_u - lam_k| < ε := by
        have h1 : (|Real.log Z_hat - Real.log Z_k| + 2 * R) / (|γ| * (n₁ : ℝ)) =
            |Real.log Z_hat - Real.log Z_k| / (|γ| * (n₁ : ℝ)) + 2 * R / (|γ| * (n₁ : ℝ)) :=
          add_div _ _ _
        have h2 : |Real.log Z_hat - Real.log Z_k| / (|γ| * (n₁ : ℝ)) < ε / 2 :=
          (div_lt_iff₀ (mul_pos hγ_abs_pos hn₁_real)).mpr
            (by linarith [mul_comm (|γ| * (n₁ : ℝ)) (ε / 2)])
        linarith [hdiff_bound]
      have hle_sup := le_ciSup hbdd_cont uK
      rw [hrew_k] at hle_sup
      linarith [(abs_le.mp hlam_close.le).2]
    · refine ciSup_le fun u ↦ ?_
      rw [← (hval_u x).1]
      exact le_ciSup (riskReward_bddAbove_local hγ c x)
        (AdmissibleStrategy.ofStationary u u.continuous.measurable)

end RiskContinuousApprox

end Papers.arxiv_2306_14224
