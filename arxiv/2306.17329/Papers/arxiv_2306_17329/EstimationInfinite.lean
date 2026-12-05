module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_17329.FiltrationVariance

/-!
# Infinite-Dimensional RKHS Estimation Error and Proof of Theorem 1

Infinite-dimensional RKHS estimation bounds for online IPWKR under polynomial eigenvalue decay
$(\mathcal{A}_3)$ and Hölder source smoothness $(\mathcal{A}_4)$ (Sections 4, 7.1 of Arya and
Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*), proved from
`IsEpsGreedyMABCFiltration` under standard Lean axioms.

Source correspondence: Section 4 (`\label{assump: Levaluedecay_rep}`, Theorem 1 `\label{thm:
theorem1}`),
Section 7.1 (`\label{proof: proof1}`–`\label{eq: balancing_term_thm1}`).
Formalization note: Theorem 1 prints
$A_1(\bar{C}, \alpha) = \bar{C}^{-1/\alpha} \int_0^\infty (1 + x^\alpha)^{-1} dx$, whereas
$x = (\lambda/\bar{C})^{1/\alpha} u$ gives $\bar{C}^{1/\alpha}$; we prove counterexamples on
$\Sigma = 8 I$ over `EuclideanSpace ℝ (Fin 1)` and as $\bar{C} \to \infty$.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

/-! ### 1. Eigenvalue decay $(\mathcal{A}_3)$, effective dimension, and Discrepancy 1 -/

section EigenvalueDecay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {SigmaCov : H →L[ℝ] H} {C_bar α : ℝ}

/-- **Assumption $(\mathcal{A}_3)$: Polynomial eigenvalue decay**. -/
def HasEigenvalueDecay (SigmaCov : H →L[ℝ] H) (C_bar α : ℝ) : Prop :=
  0 < C_bar ∧ 1 < α ∧ ∀ m : ℕ, (SigmaCov.singularValue m : ℝ) ≤ C_bar * ((m : ℝ) + 1) ^ (-α)

@[simp]
theorem hasEigenvalueDecay_iff (SigmaCov : H →L[ℝ] H) (C_bar α : ℝ) :
    HasEigenvalueDecay SigmaCov C_bar α ↔ 0 < C_bar ∧ 1 < α ∧
      ∀ m : ℕ, (SigmaCov.singularValue m : ℝ) ≤ C_bar * ((m : ℝ) + 1) ^ (-α) := by rfl
theorem hasEigenvalueDecay_def (SigmaCov : H →L[ℝ] H) (C_bar α : ℝ) :
    HasEigenvalueDecay SigmaCov C_bar α = (0 < C_bar ∧ 1 < α ∧
      ∀ m : ℕ, (SigmaCov.singularValue m : ℝ) ≤ C_bar * ((m : ℝ) + 1) ^ (-α)) := by rfl

theorem HasEigenvalueDecay.c_bar_pos (h : HasEigenvalueDecay SigmaCov C_bar α) : 0 < C_bar := h.1
theorem HasEigenvalueDecay.one_lt_alpha (h : HasEigenvalueDecay SigmaCov C_bar α) : 1 < α := h.2.1
theorem HasEigenvalueDecay.alpha_pos (h : HasEigenvalueDecay SigmaCov C_bar α) : 0 < α :=
  zero_lt_one.trans h.2.1
theorem HasEigenvalueDecay.le_mul_rpow (h : HasEigenvalueDecay SigmaCov C_bar α) (m : ℕ) :
    (SigmaCov.singularValue m : ℝ) ≤ C_bar * ((m : ℝ) + 1) ^ (-α) := h.2.2 m
theorem HasEigenvalueDecay.mono_c_bar {C_bar₀ : ℝ}
    (h₀ : HasEigenvalueDecay SigmaCov C_bar₀ α) (hC : C_bar₀ ≤ C_bar) :
    HasEigenvalueDecay SigmaCov C_bar α :=
  ⟨h₀.c_bar_pos.trans_le hC, h₀.one_lt_alpha, fun m ↦
    (h₀.le_mul_rpow m).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- Polynomial decay $(\mathcal{A}_3)$ with $\alpha > 1$ implies trace-class summability. -/
theorem HasEigenvalueDecay.summable_singularValue (h : HasEigenvalueDecay SigmaCov C_bar α) :
    Summable SigmaCov.singularValue := by
  have hbase : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-α)) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (Real.summable_nat_rpow.mpr (by linarith [h.one_lt_alpha])).comp_injective
        (add_left_injective 1)
  rw [← NNReal.summable_coe]
  exact Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _)
    (fun m ↦ h.le_mul_rpow m) (hbase.mul_left C_bar)

end EigenvalueDecay

section EffectiveDimensionAndCounterexamples

/-- The improper integral $\int_0^\infty (1 + x^\alpha)^{-1} dx$. -/
noncomputable def effectiveDimIntegral (α : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), (1 + x ^ α)⁻¹
theorem effectiveDimIntegral_def (α : ℝ) :
    effectiveDimIntegral α = ∫ x in Set.Ioi (0 : ℝ), (1 + x ^ α)⁻¹ := by rfl

/-- Repaired effective-dimension constant $A_1(\bar{C}, \alpha)$. -/
noncomputable def effectiveDimConst (C_bar α : ℝ) : ℝ := C_bar ^ (1 / α) * effectiveDimIntegral α
theorem effectiveDimConst_def (C_bar α : ℝ) :
    effectiveDimConst C_bar α = C_bar ^ (1 / α) * effectiveDimIntegral α := by rfl

/-- Printed effective-dimension constant with $\bar{C}^{-1/\alpha}$. -/
noncomputable def paperEffectiveDimConst (C_bar α : ℝ) : ℝ :=
  C_bar ^ (-(1 / α)) * effectiveDimIntegral α
theorem paperEffectiveDimConst_def (C_bar α : ℝ) :
    paperEffectiveDimConst C_bar α = C_bar ^ (-(1 / α)) * effectiveDimIntegral α := by rfl

private lemma integrableOn_Ioc_const (c : ℝ) : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 1) :=
  integrableOn_const (C := c) (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem integrableOn_Ioi_inv_one_add_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    IntegrableOn (fun u : ℝ ↦ (1 + c * u ^ α)⁻¹) (Set.Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ (1 + c * u ^ α)⁻¹) :=
    ((measurable_id.pow_const α).const_mul c).const_add 1 |>.inv
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ((integrableOn_Ioc_const 1).mono' hmeas.aestronglyMeasurable ?_)
    (((integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul c⁻¹).mono'
      hmeas.aestronglyMeasurable ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hu.1; positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by have := hu.1; positivity))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hu_pos α))
      (le_add_of_nonneg_left zero_le_one)).trans_eq (by rw [mul_inv, Real.rpow_neg hu_pos.le])

private theorem integrableOn_Ioi_inv_one_add_rpow {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun x : ℝ ↦ (1 + x ^ α)⁻¹) (Set.Ioi 0) := by
  simpa only [one_mul] using integrableOn_Ioi_inv_one_add_mul_rpow zero_lt_one hα

theorem effectiveDimIntegral_nonneg (α : ℝ) : 0 ≤ effectiveDimIntegral α :=
  setIntegral_nonneg measurableSet_Ioi fun _ (hx : 0 < _) ↦ by positivity

/-- Upper bound $\int_0^\infty (1 + x^\alpha)^{-1} dx \le 1 + \frac{1}{\alpha - 1}$. -/
theorem effectiveDimIntegral_le_one_add_inv_sub_one {α : ℝ} (hα : 1 < α) :
    effectiveDimIntegral α ≤ 1 + 1 / (α - 1) := by
  have hint := integrableOn_Ioi_inv_one_add_rpow hα
  rw [effectiveDimIntegral_def, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  refine add_le_add ((setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self)
      (integrableOn_Ioc_const 1) measurableSet_Ioc fun x hx ↦
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.rpow_nonneg hx.1.le α))).trans_eq
      (by simp)) ?_
  exact (setIntegral_mono_on (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one) measurableSet_Ioi
    fun x hx ↦ (inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) α)
      (le_add_of_nonneg_left zero_le_one)).trans_eq
      (Real.rpow_neg (zero_lt_one.trans hx).le α).symm).trans_eq
    ((integral_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).trans
      (by rw [Real.one_rpow, neg_div, ← div_neg]; congr 1; ring))

/-- Lower bound $\frac{1}{2} \le \int_0^\infty (1 + x^\alpha)^{-1} dx$ for $\alpha > 1$. -/
theorem half_le_effectiveDimIntegral {α : ℝ} (hα : 1 < α) : 1 / 2 ≤ effectiveDimIntegral α := by
  have hint := integrableOn_Ioi_inv_one_add_rpow hα
  calc (1 / 2 : ℝ) = ∫ _x in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by simp
    _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, (1 + x ^ α)⁻¹ := setIntegral_mono_on
        (integrableOn_Ioc_const (1 / 2)) (hint.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun x hx ↦ by
          have := Real.rpow_le_one hx.1.le hx.2 (by linarith)
          rw [one_div]; exact inv_anti₀ (by linarith [Real.rpow_nonneg hx.1.le α]) (by linarith)
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), (1 + x ^ α)⁻¹ := setIntegral_mono_set hint
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x); positivity)
        (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)

theorem effectiveDimIntegral_pos {α : ℝ} (hα : 1 < α) : 0 < effectiveDimIntegral α :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_effectiveDimIntegral hα)
theorem effectiveDimConst_pos {C_bar α : ℝ} (hC : 0 < C_bar) (hα : 1 < α) :
    0 < effectiveDimConst C_bar α :=
  mul_pos (Real.rpow_pos_of_pos hC _) (effectiveDimIntegral_pos hα)
theorem effectiveDimConst_nonneg {C_bar : ℝ} (hC : 0 ≤ C_bar) (α : ℝ) :
    0 ≤ effectiveDimConst C_bar α :=
  mul_nonneg (Real.rpow_nonneg hC _) (effectiveDimIntegral_nonneg α)

private theorem tsum_div_add_le_effectiveDimConst_mul_rpow {η : ℕ → ℝ} {C_bar α lam : ℝ}
    (hC : 0 < C_bar) (hα : 1 < α) (hη0 : ∀ m : ℕ, 0 ≤ η m)
    (hη : ∀ m : ℕ, η m ≤ C_bar * ((m : ℝ) + 1) ^ (-α)) (hlam : 0 < lam) :
    (∑' m : ℕ, η m / (η m + lam)) ≤ effectiveDimConst C_bar α * lam ^ (-(1 / α)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set c : ℝ := lam / C_bar; have hc_pos : 0 < c := div_pos hlam hC
  set g : ℝ → ℝ := fun u ↦ (1 + c * u ^ α)⁻¹
  have hg_cont : ∀ a b : ℝ, 0 ≤ a → ContinuousOn g (Set.Icc a b) := fun a b ha ↦
    ContinuousOn.inv₀ (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα_pos.le)))
      fun x hx ↦ by have := mul_nonneg hc_pos.le (Real.rpow_nonneg (ha.trans hx.1) α); linarith
  have hterm_le : ∀ m : ℕ, η m / (η m + lam) ≤ ∫ x in (m : ℝ)..((m : ℝ) + 1), g x := fun m ↦ by
    set u₁ : ℝ := (m : ℝ) + 1; have hu₁_pos : 0 < u₁ := by positivity
    have h1 : η m / (η m + lam) ≤ (C_bar * u₁ ^ (-α)) / (C_bar * u₁ ^ (-α) + lam) := by
      rw [div_le_div_iff₀ (by linarith [hη0 m]) (by positivity)]; nlinarith [hη m]
    have h2 : (C_bar * u₁ ^ (-α)) / (C_bar * u₁ ^ (-α) + lam) = g u₁ := by
      have hmul : (C_bar * u₁ ^ (-α)) * (C_bar⁻¹ * u₁ ^ α) = 1 := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hC.ne', ← Real.rpow_add hu₁_pos]; simp
      rw [← mul_div_mul_right _ _
        (mul_ne_zero (inv_ne_zero hC.ne') (Real.rpow_pos_of_pos hu₁_pos α).ne'), hmul,
        show (C_bar * u₁ ^ (-α) + lam) * (C_bar⁻¹ * u₁ ^ α) = 1 + c * u₁ ^ α by
          rw [add_mul, hmul]; dsimp [c]; ring, one_div]
    refine (h1.trans_eq h2).trans ?_
    rw [← show ∫ _x in (m : ℝ)..u₁, g u₁ = g u₁ by simp [u₁]]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hg_cont _ _ (Nat.cast_nonneg m)).intervalIntegrable_of_Icc (by linarith)) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1
    exact inv_anti₀ (by have := mul_nonneg hc_pos.le (Real.rpow_nonneg hx0 α); linarith)
      (by have := Real.rpow_le_rpow hx0 hx.2 hα_pos.le; nlinarith)
  have hsum_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, η m / (η m + lam) ≤ ∫ u in Set.Ioi (0 : ℝ), g u := fun N ↦ by
    have hadj : ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x =
        ∫ x in (0 : ℝ)..(N : ℝ), g x := by
      simpa only [Nat.cast_zero] using intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (a := fun k : ℕ ↦ (k : ℝ)) fun k _ ↦
          (hg_cont _ _ (Nat.cast_nonneg k)).intervalIntegrable_of_Icc
            (by exact_mod_cast k.le_succ)
    calc ∑ m ∈ Finset.range N, η m / (η m + lam)
        ≤ ∑ m ∈ Finset.range N, ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), g x := Finset.sum_le_sum
          fun m _ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hterm_le m
      _ = ∫ x in Set.Ioc (0 : ℝ) (N : ℝ), g x := by
          rw [hadj, intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), g u := setIntegral_mono_set
          (integrableOn_Ioi_inv_one_add_mul_rpow hc_pos hα) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
            dsimp [g]; positivity) (Filter.Eventually.of_forall fun x hx ↦ hx.1)
  set b : ℝ := c ^ (1 / α); have hb_pos : 0 < b := Real.rpow_pos_of_pos hc_pos (1 / α)
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ), g u = b⁻¹ * effectiveDimIntegral α := by
    have hb_pow : b ^ α = c := by
      dsimp [b]; rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ ↦ (1 + (b * u) ^ α)⁻¹)
      fun u (hu : 0 < u) ↦ by dsimp [g]; rw [Real.mul_rpow hb_pos.le hu.le, hb_pow]]
    simpa only [mul_zero, smul_eq_mul, effectiveDimIntegral_def] using
      integral_comp_mul_left_Ioi (fun x : ℝ ↦ (1 + x ^ α)⁻¹) 0 hb_pos
  have hbinv : b⁻¹ = C_bar ^ (1 / α) * lam ^ (-(1 / α)) := by
    dsimp [b, c]; rw [div_eq_mul_inv, Real.mul_rpow hlam.le (inv_nonneg.mpr hC.le), mul_inv,
      ← Real.rpow_neg hlam.le, Real.inv_rpow hC.le, inv_inv, mul_comm]
  exact (Real.tsum_le_of_sum_range_le (fun m ↦ div_nonneg (hη0 m) (add_nonneg (hη0 m) hlam.le))
    hsum_le).trans_eq (by rw [hint_eq, hbinv, effectiveDimConst_def]; ring)

/-- **First-order effective dimension bound under $(\mathcal{A}_3)$:**
$N_{\Sigma,1}(\lambda) \le A_1(\bar{C}, \alpha) \lambda^{-1/\alpha}$. -/
theorem effectiveDimOne_le_effectiveDimConst_mul_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {SigmaCov : H →L[ℝ] H} {C_bar α : ℝ}
    (h : HasEigenvalueDecay SigmaCov C_bar α) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimOne SigmaCov lam ≤ effectiveDimConst C_bar α * lam ^ (-(1 / α)) := by
  rw [effectiveDimOne_def]
  exact tsum_div_add_le_effectiveDimConst_mul_rpow h.c_bar_pos h.one_lt_alpha
    (fun _ ↦ NNReal.coe_nonneg _) h.le_mul_rpow hlam

/-- **Second-order effective dimension bound under $(\mathcal{A}_3)$:**
$N_{\Sigma,2}(\lambda) \le A_1(\bar{C}, \alpha) \lambda^{-1/\alpha}$. -/
theorem effectiveDimTwo_le_effectiveDimConst_mul_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {SigmaCov : H →L[ℝ] H} {C_bar α : ℝ}
    (h : HasEigenvalueDecay SigmaCov C_bar α) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimTwo SigmaCov lam ≤ effectiveDimConst C_bar α * lam ^ (-(1 / α)) :=
  (effectiveDimTwo_le_effectiveDimOne_of_summable_singularValue h.summable_singularValue
    hlam).trans (effectiveDimOne_le_effectiveDimConst_mul_rpow h hlam)

/-- **Discrepancy 1 Counterexample 1:** failure on $\Sigma = 8 I$ over
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_effectiveDimOne_le_paperEffectiveDimConst :
    ∃ SigmaCov : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      0 ≤ SigmaCov ∧ HasEigenvalueDecay SigmaCov 8 2 ∧
        effectiveDimOne SigmaCov 1 = 8 / 9 ∧
        paperEffectiveDimConst 8 2 * (1 : ℝ) ^ (-(1 / (2 : ℝ))) <
          effectiveDimOne SigmaCov 1 := by
  let SigmaCov : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := (8 : ℝ) • 1
  have hsing0 : (SigmaCov.singularValue 0 : ℝ) = 8 := by simp [SigmaCov]
  have hsing_pos : ∀ {m : ℕ}, m ≠ 0 → (SigmaCov.singularValue m : ℝ) = 0 := fun {m} hm ↦ by
    simpa using SigmaCov.singularValue_eq_zero_of_rank_domain_le (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.pos_of_ne_zero hm)
  have hdim : effectiveDimOne SigmaCov 1 = 8 / 9 := by
    rw [effectiveDimOne_def, tsum_eq_single 0 (fun m hm ↦ by rw [hsing_pos hm]; simp), hsing0]
    norm_num
  have hpow_le : (8 : ℝ) ^ (-(1 / (2 : ℝ))) * 2 < 8 / 9 := lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  refine ⟨SigmaCov, nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg (by norm_num)),
    ⟨by norm_num, by norm_num, fun m ↦ ?_⟩, hdim, ?_⟩
  · by_cases hm : m = 0; · subst hm; rw [hsing0]; norm_num
    · rw [hsing_pos hm]; positivity
  · rw [hdim, Real.one_rpow, mul_one, paperEffectiveDimConst_def]
    exact (mul_le_mul_of_nonneg_left
      ((effectiveDimIntegral_le_one_add_inv_sub_one (by norm_num)).trans_eq (by norm_num))
      (by positivity)).trans_lt hpow_le

/-- **Discrepancy 1 Counterexample 2:** vanishing as $\bar{C} \to \infty$. -/
theorem tendsto_paperEffectiveDimConst_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun C_bar : ℝ ↦ paperEffectiveDimConst C_bar α) atTop (𝓝 0) := by
  simpa only [paperEffectiveDimConst_def, zero_mul] using
    (tendsto_rpow_neg_atTop (one_div_pos.mpr (zero_lt_one.trans hα))).mul_const
      (effectiveDimIntegral α)

end EffectiveDimensionAndCounterexamples

/-! ### 2. Balancing schedule, Chebyshev tail bounds, and Theorem 1 -/

section Theorem1InfiniteRKHS

/-- The variance constant $C_0 = \sqrt{\sigma^2 (L - 1) A_1(\bar{C}, \alpha)}$. -/
noncomputable def estConstZero (σSq : ℝ) (L : ℕ) (A1 : ℝ) : ℝ :=
  Real.sqrt (σSq * ((L : ℝ) - 1) * A1)
theorem estConstZero_def (σSq : ℝ) (L : ℕ) (A1 : ℝ) :
    estConstZero σSq L A1 = Real.sqrt (σSq * ((L : ℝ) - 1) * A1) := by rfl
theorem estConstZero_nonneg (σSq : ℝ) (L : ℕ) (A1 : ℝ) : 0 ≤ estConstZero σSq L A1 :=
  Real.sqrt_nonneg _
theorem estConstZero_sq {σSq : ℝ} (hσ : 0 ≤ σSq) {L : ℕ} (hL : 1 ≤ L) {A1 : ℝ} (hA1 : 0 ≤ A1) :
    (estConstZero σSq L A1) ^ 2 = σSq * ((L : ℝ) - 1) * A1 := by
  rw [estConstZero_def, Real.sq_sqrt
    (by have : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL); positivity)]

/-- Infinite-dimensional RKHS regularization schedule $\lambda_{i,t}$. -/
noncomputable def regParamInfinite {t : ℕ} (ε : Fin t → ℝ) (δ α γ : ℝ) : ℝ :=
  ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (α / (2 * γ * α + α + 1))
theorem regParamInfinite_def {t : ℕ} (ε : Fin t → ℝ) (δ α γ : ℝ) :
    regParamInfinite ε δ α γ =
      ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (α / (2 * γ * α + α + 1)) := by rfl
theorem regParamInfinite_pos {t : ℕ} (ht : 0 < t) {ε : Fin t → ℝ}
    (hε : ∀ s : Fin t, 0 < ε s) {δ : ℝ} (hδ : 0 < δ) (α γ : ℝ) :
    0 < regParamInfinite ε δ α γ := by
  rw [regParamInfinite_def]
  exact Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr (mul_pos hδ
    (sq_pos_of_pos (Nat.cast_pos.mpr ht))))
    (Finset.sum_pos (fun s _ ↦ one_div_pos.mpr (hε s)) ⟨⟨0, ht⟩, Finset.mem_univ _⟩)) _

/-- Lower-bound regularization constraint quantity. -/
noncomputable def regConstraintLowerInfinite {t : ℕ} (ε : Fin t → ℝ) (L : ℕ) (κ A1 δ α : ℝ) : ℝ :=
  ((4 * ((L : ℝ) - 1) * κ * A1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (α / (1 + α))
theorem regConstraintLowerInfinite_def {t : ℕ} (ε : Fin t → ℝ) (L : ℕ) (κ A1 δ α : ℝ) :
    regConstraintLowerInfinite ε L κ A1 δ α =
      ((4 * ((L : ℝ) - 1) * κ * A1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^
        (α / (1 + α)) := by rfl

/-- Convergence rate exponent $\frac{\gamma \alpha}{2\gamma \alpha + \alpha + 1}$. -/
noncomputable def estRateExponent (α γ : ℝ) : ℝ := γ * α / (2 * γ * α + α + 1)
theorem estRateExponent_def (α γ : ℝ) :
    estRateExponent α γ = γ * α / (2 * γ * α + α + 1) := by rfl
theorem estRateExponent_pos {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) : 0 < estRateExponent α γ :=
  div_pos (mul_pos hγ hα) (by nlinarith)

/-- **Algebraic bias-variance balancing identity**. -/
theorem balancing_term_eq_two_mul_rpow {D α γ : ℝ} (hD : 0 < D) (hα : 0 < α) (hγ : 0 < γ) :
    let lam := D ^ (α / (2 * γ * α + α + 1))
    (D * lam ^ (-(1 + 1 / α))) ^ (1 / (2 : ℝ)) + lam ^ γ = 2 * D ^ (estRateExponent α γ) := by
  intro lam; have hden_pos : 0 < 2 * γ * α + α + 1 := by nlinarith
  have h2 : (D * lam ^ (-(1 + 1 / α))) ^ (1 / (2 : ℝ)) = D ^ (estRateExponent α γ) := by
    dsimp [lam, estRateExponent]; rw [← Real.rpow_mul hD.le]; nth_rw 1 [← Real.rpow_one D]
    rw [← Real.rpow_add hD, ← Real.rpow_mul hD.le]; congr 1
    field_simp [hα.ne', hden_pos.ne']; ring
  rw [h2, ← Real.rpow_mul hD.le,
    show α / (2 * γ * α + α + 1) * γ = estRateExponent α γ by rw [estRateExponent_def]; ring,
    two_mul]

/-- **Variance tail bound consequence of the regularization lower-bound constraint.** -/
theorem four_mul_variance_bound_le_delta_of_regConstraint {t : ℕ} (ht : 0 < t)
    {ε : Fin t → ℝ} (hε : ∀ s : Fin t, 0 < ε s) {L : ℕ} (hL : 1 ≤ L)
    {κ A1 δ α lam : ℝ} (hκ : 0 ≤ κ) (hA1 : 0 ≤ A1) (hδ : 0 < δ) (hα : 0 < α)
    (hlam_pos : 0 < lam) (hlam : regConstraintLowerInfinite ε L κ A1 δ α ≤ lam) :
    4 * A1 * (κ / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε s) *
      lam ^ (-(1 + 1 / α)) ≤ δ := by
  have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hL)
  set M : ℝ := (4 * ((L : ℝ) - 1) * κ * A1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s
  have hM_nonneg : 0 ≤ M := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hε s).le)
  have hM_le : M ≤ lam ^ (1 + 1 / α) := by
    simpa only [regConstraintLowerInfinite_def, ← Real.rpow_mul hM_nonneg,
      show (α / (1 + α)) * (1 + 1 / α) = 1 by
        field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]; ring,
      Real.rpow_one] using Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg _) hlam
      (by positivity : 0 ≤ 1 + 1 / α)
  have hM_mul : M * δ = 4 * A1 * (κ / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε s) := by
    rw [show (∑ s : Fin t, ((L : ℝ) - 1) / ε s) = ((L : ℝ) - 1) * ∑ s : Fin t, 1 / ε s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ div_eq_mul_one_div _ _]
    dsimp [M]; field_simp [hδ.ne', (Nat.cast_pos.mpr ht).ne']
  calc 4 * A1 * (κ / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε s) * lam ^ (-(1 + 1 / α))
      = δ * (M * lam ^ (-(1 + 1 / α))) := by rw [← hM_mul]; ring
    _ ≤ δ := by
        simpa only [← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero, mul_one] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_le
            (Real.rpow_nonneg hlam_pos.le (-(1 + 1 / α)))) hδ.le

/-- **Deterministic estimation bound on the joint good event.** -/
theorem norm_ipwkrEstimator_sub_le_on_good_event (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {t : ℕ} (ht : 0 < t)
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s)
    (Y e : Fin t → ℝ) (ε : Fin t → ℝ) (hε : ∀ s : Fin t, 0 < ε s)
    (L : ℕ) {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {f_i : H} (σSq C_bar : ℝ) {α γ_i C_i δ : ℝ} (hα : 1 < α)
    (hf : HasSourceSmoothness SigmaCov f_i γ_i C_i) (hδ : 0 < δ)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f_i (X_cov s) + e s))
    (hB : ‖covDeviationOp (empiricalCovOp H X_cov w) SigmaCov (regParamInfinite ε δ α γ_i)‖ ≤
      1 / 2)
    (hNoise : ‖resolventSqrt SigmaCov (regParamInfinite ε δ α γ_i) (ipwNoiseVec H X_cov w e)‖ ≤
        estConstZero σSq L (effectiveDimConst C_bar α) *
          (((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) *
            (regParamInfinite ε δ α γ_i) ^ (-(1 / α))) ^ (1 / (2 : ℝ))) :
    ‖ipwkrEstimator H X_cov w Y (regParamInfinite ε δ α γ_i) - f_i‖ ≤
      2 * Real.sqrt 2 * max (estConstZero σSq L (effectiveDimConst C_bar α)) C_i *
        ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (estRateExponent α γ_i) := by
  set C0 := estConstZero σSq L (effectiveDimConst C_bar α)
  set D := (1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s
  set lam := regParamInfinite ε δ α γ_i
  have hD_pos : 0 < D := mul_pos (one_div_pos.mpr (mul_pos hδ
    (sq_pos_of_pos (Nat.cast_pos.mpr ht))))
    (Finset.sum_pos (fun s _ ↦ one_div_pos.mpr (hε s)) ⟨⟨0, ht⟩, Finset.mem_univ _⟩)
  have hlam_pos : 0 < lam := regParamInfinite_pos ht hε hδ α γ_i
  have hdiv1 : (D * lam ^ (-(1 / α))) ^ (1 / (2 : ℝ)) / Real.sqrt lam =
      (D * lam ^ (-(1 + 1 / α))) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.div_rpow (by positivity) hlam_pos.le (1 / (2 : ℝ))]
    congr 1; rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos]
    ring_nf
  have hdiv2 : lam ^ (γ_i + 1 / 2) / Real.sqrt lam = lam ^ γ_i := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hlam_pos]; ring_nf
  calc ‖ipwkrEstimator H X_cov w Y lam - f_i‖
      ≤ estScaleFactor (empiricalCovOp H X_cov w) SigmaCov lam *
          estResidualNorm SigmaCov lam f_i (ipwNoiseVec H X_cov w e) / Real.sqrt lam :=
        norm_ipwkrEstimator_sub_le_div_sqrt_lam H X_cov hw Y e hSigma hlam_pos f_i hY
    _ ≤ Real.sqrt 2 * (C0 * (D * lam ^ (-(1 / α))) ^ (1 / (2 : ℝ)) + lam ^ (γ_i + 1 / 2) * C_i) /
          Real.sqrt lam := div_le_div_of_nonneg_right (mul_le_mul
          (estScaleFactor_le_sqrt_two_of_norm_le_half (empiricalCovOp_nonneg H X_cov hw) hSigma
            hlam_pos hB)
          ((estResidualNorm_le_of_hasSourceSmoothness hf hSigma hlam_pos _).trans
            (add_le_add hNoise le_rfl))
          (estResidualNorm_nonneg _ _ _ _) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg lam)
    _ ≤ Real.sqrt 2 * max C0 C_i * ((D * lam ^ (-(1 + 1 / α))) ^ (1 / (2 : ℝ)) + lam ^ γ_i) := by
        rw [mul_div_assoc, add_div, mul_div_assoc, mul_comm _ C_i, mul_div_assoc, hdiv1, hdiv2,
          mul_assoc (Real.sqrt 2), mul_add (max C0 C_i)]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left C0 C_i) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right C0 C_i) (by positivity))) (Real.sqrt_nonneg 2)
    _ = 2 * Real.sqrt 2 * max C0 C_i * D ^ (estRateExponent α γ_i) := by
        rw [show lam = D ^ (α / (2 * γ_i * α + α + 1)) from regParamInfinite_def ε δ α γ_i,
          balancing_term_eq_two_mul_rpow hD_pos (zero_lt_one.trans hα) hf.gamma_pos]; ring

private theorem measureReal_gt_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hvar : (∫ ω, (g ω) ^ 2 ∂μ) ≤ δ * M ^ 2) :
    μ.real {ω | M < g ω} ≤ δ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hae0 : (fun ω ↦ (g ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (g ω))
        hg_int).mp (le_antisymm (by simpa using hvar) (integral_nonneg fun ω ↦ sq_nonneg (g ω)))
    have hnull : μ {ω | 0 < g ω} = 0 :=
      measure_mono_null (fun ω (hω : 0 < g ω) ↦ pow_ne_zero 2 hω.ne') (ae_iff.mp hae0)
    simp [Measure.real, hnull, hδ.le]
  · exact (measureReal_gt_le_integral_sq_div hg_int hM_pos).trans
      ((div_le_iff₀ (sq_pos_of_pos hM_pos)).mpr hvar)

section FiltrationTheorem1

variable {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  {L T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration (Fin (T + 1)) m₀}
  {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin L} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ}
  {SigmaCov : H →L[ℝ] H} {σSq : ℝ}

/-- **Tail form of Theorem 1** directly
from `IsEpsGreedyMABCFiltration`. -/
theorem theorem1_infinite_rkhs_estimation_bound_tail [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) {κ C_bar α : ℝ} (hκ : IsBoundedRKHS H κ)
    (hDecay : HasEigenvalueDecay SigmaCov C_bar α) (fVec : Fin L → H) (i : Fin L)
    {γ_i C_i δ : ℝ} (hf : HasSourceSmoothness SigmaCov (fVec i) γ_i C_i)
    {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (hδ : 0 < δ)
    (hConstraint :
      regConstraintLowerInfinite (prefixFin ht_le ε) L κ (effectiveDimConst C_bar α) δ α ≤
        regParamInfinite (prefixFin ht_le ε) δ α γ_i) :
    μ.real {ω | 2 * Real.sqrt 2 * max (estConstZero σSq L (effectiveDimConst C_bar α)) C_i *
        ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) ^
          (estRateExponent α γ_i) <
      ‖ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
          (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
            (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω))
          (regParamInfinite (prefixFin ht_le ε) δ α γ_i) - fVec i‖} ≤ 2 * δ := by
  set A1 := effectiveDimConst C_bar α; set C0 := estConstZero σSq L A1
  set D := (1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)
  set lam := regParamInfinite (prefixFin ht_le ε) δ α γ_i
  set ξ := C0 * (D * lam ^ (-(1 / α))) ^ (1 / (2 : ℝ))
  let X_sub : Ω → Fin t → X := fun ω s ↦ X_cov (Fin.castLE ht_le s) ω
  let w_sub : Ω → Fin t → ℝ := fun ω s ↦ ipwWeight (epsGreedyPropensity L
    (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i
  let fHat : Ω → H := fun ω ↦ ipwkrEstimator H (X_sub ω) (w_sub ω) (fun s ↦ banditReward fVec
    (X_sub ω s) (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω)) lam
  change μ.real {ω | 2 * Real.sqrt 2 * max C0 C_i * D ^ (estRateExponent α γ_i) <
    ‖fHat ω - fVec i‖} ≤ 2 * δ
  have hL1_le : 1 ≤ L := le_trans (by decide) hFilt.two_le_arms
  have hσ : 0 ≤ σSq := hFilt.base.sigmaSq_nonneg (ht.trans_le ht_le)
  have hA1_pos : 0 < A1 := effectiveDimConst_pos hDecay.c_bar_pos hDecay.one_lt_alpha
  have hε_sub : ∀ s : Fin t, 0 < prefixFin ht_le ε s :=
    fun s ↦ by rw [prefixFin_apply]; exact hFilt.eps_pos _
  have hsumL_nn : 0 ≤ ∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s) := Finset.sum_nonneg
    fun s _ ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast hL1_le)) (hFilt.eps_pos _).le
  have hD_nn : 0 ≤ D := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hFilt.eps_pos _).le)
  have hlam_pos : 0 < lam := regParamInfinite_pos ht hε_sub hδ α γ_i
  have hξ_nn : 0 ≤ ξ := mul_nonneg (estConstZero_nonneg _ _ _)
    (Real.rpow_nonneg (mul_nonneg hD_nn (Real.rpow_nonneg hlam_pos.le _)) _)
  let B_op : Ω → H →L[ℝ] H := fun ω ↦
    covDeviationOp (empiricalCovOp H (X_sub ω) (w_sub ω)) SigmaCov lam
  let N_vec : Ω → H := fun ω ↦ resolventSqrt SigmaCov lam
    (ipwNoiseVec H (X_sub ω) (w_sub ω) (fun s ↦ e (Fin.castLE ht_le s) ω))
  have hB_bound : (∫ ω, ‖B_op ω‖ ^ 2 ∂μ) ≤ δ * (1 / 2 : ℝ) ^ 2 := by
    have hvar := hFilt.integral_sq_norm_covDeviationOp_le hSigma hDecay.summable_singularValue hκ
      ht ht_le i hlam_pos
    have hconstr := four_mul_variance_bound_le_delta_of_regConstraint ht hε_sub hL1_le
      hκ.kappa_nonneg hA1_pos.le hδ hDecay.alpha_pos hlam_pos hConstraint
    simp only [prefixFin_apply] at hvar hconstr
    have h4 : 4 * (∫ ω, ‖B_op ω‖ ^ 2 ∂μ) ≤ δ :=
      calc 4 * (∫ ω, ‖B_op ω‖ ^ 2 ∂μ)
          ≤ 4 * ((1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
              (A1 * lam ^ (-(1 / α))) * (κ / lam)) := mul_le_mul_of_nonneg_left
            (hvar.trans (mul_le_mul (mul_le_mul_of_nonneg_left
              (effectiveDimOne_le_effectiveDimConst_mul_rpow hDecay hlam_pos)
              (mul_nonneg (by positivity) hsumL_nn))
              (by simpa only [one_div, mul_comm κ, div_eq_mul_inv, one_mul] using
                mul_le_mul_of_nonneg_right (norm_resolventOp_le hSigma hlam_pos) hκ.kappa_nonneg)
              (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)
              (mul_nonneg (mul_nonneg (by positivity) hsumL_nn) (by positivity)))) (by norm_num)
        _ = 4 * A1 * (κ / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
              lam ^ (-(1 + 1 / α)) := by
            rw [div_eq_mul_inv κ lam, ← Real.rpow_neg_one lam,
              show -(1 + 1 / α) = -(1 / α) + -1 by ring, Real.rpow_add hlam_pos]; ring
        _ ≤ δ := hconstr
    linarith
  have hB_tail := measureReal_gt_le_of_integral_sq_le (g := fun ω ↦ ‖B_op ω‖)
    (by simpa only [prefixFin_apply] using hFilt.integrable_sq_norm_covDeviationOp hκ ht_le i lam)
    (by norm_num) hδ hB_bound
  have hN_bound : (∫ ω, ‖N_vec ω‖ ^ 2 ∂μ) ≤ δ * ξ ^ 2 := by
    have hvar := hFilt.integral_sq_norm_resolventSqrt_ipwNoiseVec_le hSigma
      hDecay.summable_singularValue hκ ht ht_le i hlam_pos
    simp only [prefixFin_apply] at hvar
    have hsum_eq : (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) =
        ((L : ℝ) - 1) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ div_eq_mul_one_div _ _
    rw [show δ * ξ ^ 2 = (σSq / (t : ℝ) ^ 2) *
        (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * (A1 * lam ^ (-(1 / α))) by
      dsimp [ξ]; rw [mul_pow, estConstZero_sq hσ hL1_le hA1_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (mul_nonneg hD_nn (Real.rpow_nonneg hlam_pos.le _)),
        (by norm_num : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1), Real.rpow_one, hsum_eq]
      dsimp [D]; field_simp [hδ.ne', (Nat.cast_pos.mpr ht).ne']]
    exact hvar.trans (mul_le_mul_of_nonneg_left
      (effectiveDimOne_le_effectiveDimConst_mul_rpow hDecay hlam_pos)
      (mul_nonneg (div_nonneg hσ (sq_nonneg _)) hsumL_nn))
  have hN_tail := measureReal_gt_le_of_integral_sq_le (g := fun ω ↦ ‖N_vec ω‖)
    (by simpa only [prefixFin_apply] using
      hFilt.integrable_sq_norm_resolventSqrt_ipwNoiseVec hκ ht_le i lam) hξ_nn hδ hN_bound
  have hsub : {ω | 2 * Real.sqrt 2 * max C0 C_i * D ^ (estRateExponent α γ_i) <
      ‖fHat ω - fVec i‖} ⊆ {ω | (1 / 2 : ℝ) < ‖B_op ω‖} ∪ {ω | ξ < ‖N_vec ω‖} := by
    intro ω hω; by_contra hnot
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hnot
    have hgood := norm_ipwkrEstimator_sub_le_on_good_event H ht (X_sub ω)
      (fun s ↦ hFilt.base.ipwWeight_nonneg _ i ω) (fun s ↦ banditReward fVec (X_sub ω s)
        (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω))
      (fun s ↦ e (Fin.castLE ht_le s) ω) (prefixFin ht_le ε) hε_sub L hSigma σSq C_bar
      hDecay.one_lt_alpha hf hδ
      (fun s ↦ ipwWeight_mul_banditReward_eq (H := H) _ fVec _ _ i _) hnot.1
      (by simpa only [prefixFin_apply] using hnot.2)
    simp only [prefixFin_apply] at hgood; exact not_le_of_gt hω hgood
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **High-probability infinite-dimensional RKHS estimation error bound (Theorem 1).** -/
theorem theorem1_infinite_rkhs_estimation_bound [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) {κ C_bar α : ℝ} (hκ : IsBoundedRKHS H κ)
    (hDecay : HasEigenvalueDecay SigmaCov C_bar α) (fVec : Fin L → H) (i : Fin L)
    {γ_i C_i δ : ℝ} (hf : HasSourceSmoothness SigmaCov (fVec i) γ_i C_i)
    {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (hδ : 0 < δ)
    (hConstraint :
      regConstraintLowerInfinite (prefixFin ht_le ε) L κ (effectiveDimConst C_bar α) δ α ≤
        regParamInfinite (prefixFin ht_le ε) δ α γ_i) :
    1 - 2 * δ ≤ μ.real {ω |
      ‖ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
          (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
            (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω))
          (regParamInfinite (prefixFin ht_le ε) δ α γ_i) - fVec i‖ ≤
        2 * Real.sqrt 2 * max (estConstZero σSq L (effectiveDimConst C_bar α)) C_i *
          ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) ^
            (estRateExponent α γ_i)} := by
  set fHat : Ω → H := fun ω ↦ ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω)
    (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
      (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
    (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω)
      (e (Fin.castLE ht_le s) ω)) (regParamInfinite (prefixFin ht_le ε) δ α γ_i)
  set B : ℝ := 2 * Real.sqrt 2 * max (estConstZero σSq L (effectiveDimConst C_bar α)) C_i *
    ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) ^ (estRateExponent α γ_i)
  have hsm : StronglyMeasurable[m₀] fHat := by
    dsimp only [fHat]; simpa only [prefixFin_apply] using
      (hFilt.base.stronglyMeasurable_ipwkrEstimator_prefix ht_le i
        (fun s ω ↦ banditReward fVec (X_cov s ω) (aHat s ω) (e s ω))
        (fun s ↦ hFilt.base.measurable_banditReward fVec s) (regParamInfinite_pos ht
          (fun s ↦ by rw [prefixFin_apply]; exact hFilt.eps_pos _) hδ α γ_i)).mono (ℱ.le _)
  have hm : MeasurableSet {ω | ‖fHat ω - fVec i‖ ≤ B} :=
    (hsm.sub stronglyMeasurable_const).norm.measurable measurableSet_Iic
  have htail : μ.real {ω | B < ‖fHat ω - fVec i‖} ≤ 2 * δ :=
    theorem1_infinite_rkhs_estimation_bound_tail hFilt hSigma hκ hDecay fVec i hf ht ht_le hδ
      hConstraint
  have hc : {ω | B < ‖fHat ω - fVec i‖} = {ω | ‖fHat ω - fVec i‖ ≤ B}ᶜ :=
    Set.ext fun ω ↦ (not_le (a := ‖fHat ω - fVec i‖)).symm
  rw [hc, measureReal_compl hm, probReal_univ] at htail; linarith

end FiltrationTheorem1

/-- **Counterexample to `paperEffectiveDimConst` for large $\bar{C}$.** -/
theorem counterexample_theorem1_paperEstConstZero {t : ℕ} (ht : 0 < t)
    {ε : Fin t → ℝ} (hε : ∀ s : Fin t, 0 < ε s) (L : ℕ)
    {σSq κ δ α γ_i errNorm : ℝ} (hδ : 0 < δ) (hα : 1 < α) (herr : 0 < errNorm) :
    ∀ᶠ C_bar : ℝ in atTop, regConstraintLowerInfinite ε L κ (paperEffectiveDimConst C_bar α) δ α ≤
        regParamInfinite ε δ α γ_i ∧
      2 * Real.sqrt 2 * max (estConstZero σSq L (paperEffectiveDimConst C_bar α)) 0 *
        ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (estRateExponent α γ_i) < errNorm := by
  have h1α_pos : 0 < α / (1 + α) := div_pos (zero_lt_one.trans hα) (by linarith)
  have hA1_lim := tendsto_paperEffectiveDimConst_zero hα
  have hConstr_lim : Tendsto (fun C_bar : ℝ ↦
      regConstraintLowerInfinite ε L κ (paperEffectiveDimConst C_bar α) δ α) atTop (𝓝 0) := by
    have hinner : Tendsto (fun C_bar : ℝ ↦
        (4 * ((L : ℝ) - 1) * κ * paperEffectiveDimConst C_bar α / (δ * (t : ℝ) ^ 2)) *
          ∑ s : Fin t, 1 / ε s) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div, zero_mul, mul_assoc] using
        ((hA1_lim.const_mul (4 * ((L : ℝ) - 1) * κ)).div_const (δ * (t : ℝ) ^ 2)).mul_const
          (∑ s : Fin t, 1 / ε s)
    simpa only [regConstraintLowerInfinite_def, Function.comp_def, Real.zero_rpow h1α_pos.ne']
      using (Real.continuousAt_rpow_const 0 (α / (1 + α)) (Or.inr h1α_pos.le)).tendsto.comp hinner
  have hBound_lim : Tendsto (fun C_bar : ℝ ↦
      2 * Real.sqrt 2 * max (estConstZero σSq L (paperEffectiveDimConst C_bar α)) 0 *
        ((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (estRateExponent α γ_i))
      atTop (𝓝 0) := by
    simpa only [estConstZero_def, Function.comp_def, mul_zero, Real.sqrt_zero, max_self,
      zero_mul] using (((Real.continuous_sqrt.continuousAt.tendsto.comp
        (hA1_lim.const_mul (σSq * ((L : ℝ) - 1)))).max
        (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (2 * Real.sqrt 2)).mul_const
        (((1 / (δ * (t : ℝ) ^ 2)) * ∑ s : Fin t, 1 / ε s) ^ (estRateExponent α γ_i))
  exact (hConstr_lim.eventually (ge_mem_nhds (regParamInfinite_pos ht hε hδ α γ_i))).and
    (hBound_lim.eventually (gt_mem_nhds herr))

/-- **Asymptotic consistency under $\sum_{s=1}^t \epsilon_s^{-1} = o(t^2)$.** -/
theorem eventually_regConstraintLowerInfinite_le_and_tendsto_zero
    {t : ℕ → ℕ} (ε : ∀ n : ℕ, Fin (t n) → ℝ) {L : ℕ} (hL : 1 ≤ L)
    {κ A1 δ α γ_i C0 C_i : ℝ} (hκ : 0 ≤ κ) (hA1 : 0 ≤ A1) (hα : 1 < α) (hγ : 0 < γ_i)
    (hD_pos : ∀ n : ℕ, 0 < (1 / (δ * (t n : ℝ) ^ 2)) * ∑ s : Fin (t n), 1 / ε n s)
    (hD_zero : Tendsto (fun n : ℕ ↦ (1 / (δ * (t n : ℝ) ^ 2)) * ∑ s : Fin (t n), 1 / ε n s)
        atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop, regConstraintLowerInfinite (ε n) L κ A1 δ α ≤
        regParamInfinite (ε n) δ α γ_i) ∧
    Tendsto (fun n : ℕ ↦ 2 * Real.sqrt 2 * max C0 C_i *
        ((1 / (δ * (t n : ℝ) ^ 2)) * ∑ s : Fin (t n), 1 / ε n s) ^ (estRateExponent α γ_i))
      atTop (𝓝 0) := by
  set D : ℕ → ℝ := fun n ↦ (1 / (δ * (t n : ℝ) ^ 2)) * ∑ s : Fin (t n), 1 / ε n s
  set K := 4 * ((L : ℝ) - 1) * κ * A1; have hα_pos : 0 < α := zero_lt_one.trans hα
  have hK_nonneg : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (by exact_mod_cast hL))) hκ) hA1
  set p1 := α / (2 * γ_i * α + α + 1); set p2 := α / (1 + α)
  have hp_sub_pos : 0 < p2 - p1 := by
    have hden_pos : 0 < 2 * γ_i * α + α + 1 := by have := mul_pos hγ hα_pos; linarith
    dsimp [p1, p2]; rw [div_sub_div _ _ (by linarith) hden_pos.ne']
    exact div_pos (by nlinarith [mul_pos hα_pos hα_pos]) (mul_pos (by linarith) hden_pos)
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ K ^ p2 * (D n) ^ (p2 - p1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hp_sub_pos.ne', mul_zero] using
        ((Real.continuousAt_rpow_const 0 (p2 - p1) (Or.inr hp_sub_pos.le)).tendsto.comp
          hD_zero).const_mul (K ^ p2)
    filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one)] with n hn
    rw [regConstraintLowerInfinite_def, regParamInfinite_def,
      show (4 * ((L : ℝ) - 1) * κ * A1 / (δ * (t n : ℝ) ^ 2)) * ∑ s : Fin (t n), 1 / ε n s =
        K * D n by dsimp [K, D]; ring]
    calc (K * D n) ^ p2 = (K ^ p2 * (D n) ^ (p2 - p1)) * (D n) ^ p1 := by
          rw [Real.mul_rpow hK_nonneg (hD_pos n).le, mul_assoc, ← Real.rpow_add (hD_pos n),
            sub_add_cancel]
      _ ≤ (D n) ^ p1 := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (hD_pos n).le p1)
  · simpa only [Function.comp_def, Real.zero_rpow (estRateExponent_pos hα_pos hγ).ne',
      mul_zero] using ((Real.continuousAt_rpow_const 0 (estRateExponent α γ_i)
        (Or.inr (estRateExponent_pos hα_pos hγ).le)).tendsto.comp
        hD_zero).const_mul (2 * Real.sqrt 2 * max C0 C_i)

end Theorem1InfiniteRKHS

end Papers.arxiv_2306_17329
