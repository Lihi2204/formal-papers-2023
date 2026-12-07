module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.CurrentBounds
public import Papers.arxiv_2302_09866.DiscretePDE

import PaperLib.Probability.Concentration.SubgaussianProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Section 4 Relative Entropy Method and Discrete Hydrodynamic Approximation

This module formalizes Section 4 (lines 667–712) and Section 4.1.4 (lines 1345–1356) of Barret and
Torri (`arXiv:2302.09866v4`) under standard Lean axioms: finiteness and continuity of the relative
entropy $\mathcal{H}_N(t) = D_{\mathrm{KL}}(\mu_t^N \| \nu_{u^N(t)})$, the differential relative
entropy bound (`\label{eq:goalJ_t}`) cancelling the Kawasaki current error against the Dirichlet
dissipation, Grönwall integration (`\label{eq:control-entropy}`), sub-volume
$O(N^{d - \varepsilon})$ relative entropy propagation (`\label{thm:entropy}`, Theorem 4.2) in both
the arbitrary-$\delta$ short-time formulation and the fixed-horizon small-$\delta$ formulation, the
Birgé–Kipnis–Landim event entropy inequality (`\label{eq:entropyineqforB}`), Hoeffding
product-Bernoulli concentration for empirical pairings (`\label{eq:guA}`), and convergence in
probability of the empirical measure $\pi^N$ to the discrete PDE profile $u^N(t)$
(`\label{thm:intermediateGoal}`, Theorem 4.1).

## Main declarations

- **Finiteness, continuity, differential, and Grönwall bounds (`\label{eq:goalJ_t}`,
  `\label{eq:control-entropy}`)**: `klDiv_bernoulliProdProfile_ne_top`, `klDiv_schellingLaw_ne_top`,
  `continuousOn_toReal_klDiv_schellingLaw_Icc`, `continuousOn_toReal_klDiv_schellingLaw`,
  `exists_hasDerivAt_klDiv_schellingLaw_le_split`, `exists_hasDerivAt_klDiv_schellingLaw_le`,
  `toReal_klDiv_schellingLaw_le_of_deriv_le`, `toReal_klDiv_schellingLaw_le_gronwall`.
- **Theorem 4.2 (`\label{thm:entropy}`)**: `exp_torusBoxRadius_pow_mul_le_rpow`,
  `exists_horizon_klDiv_schellingLaw_subvolume`, `exists_delta_klDiv_schellingLaw_subvolume`.
- **Event entropy inequality (`\label{eq:entropyineqforB}`) & Hoeffding concentration
  (`\label{eq:guA}`)**: `measureReal_le_log_two_add_klDiv_div`, `measureReal_le_of_measureReal_le`,
  `integral_discreteProfileMeasure_any`, `integral_schellingEmpMeasure_any`,
  `bernoulliProdProfile_empMeasure_sub_gt_eq_zero`,
  `bernoulliProdProfile_empMeasure_sub_gt_le_of_pos`, `bernoulliProdProfile_empMeasure_sub_gt_le`.
- **Theorem 4.1 (`\label{thm:intermediateGoal}`) & joint non-vacuity witness**:
  `tendstoUniformlyOn_empMeasure_sub_discreteProfileMeasure_of_klDiv_le`,
  `exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure_of_bdd`,
  `exists_horizon_tendstoUniformlyOn_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_horizon_tendsto_ennreal_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_delta_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_entropyMethod_assumptions_witness`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 4 & Section 4.1.4 (`\label{eq:goalJ_t}`, `\label{eq:control-entropy}`, lines 687–695 and
  1345–1356): `exists_hasDerivAt_klDiv_schellingLaw_le`, `toReal_klDiv_schellingLaw_le_gronwall`,
  `exp_torusBoxRadius_pow_mul_le_rpow`.
- Theorem 4.2 (`\label{thm:entropy}`, lines 680–686):
  `exists_horizon_klDiv_schellingLaw_subvolume`, `exists_delta_klDiv_schellingLaw_subvolume`.
- Event entropy inequality (`\label{eq:entropyineqforB}`, lines 699–702):
  `measureReal_le_log_two_add_klDiv_div`, `measureReal_le_of_measureReal_le`.
- Product Bernoulli concentration (`\label{eq:guA}`, lines 703–711):
  `bernoulliProdProfile_empMeasure_sub_gt_le_of_pos`, `bernoulliProdProfile_empMeasure_sub_gt_le`.
- Theorem 4.1 (`\label{thm:intermediateGoal}`, lines 672–677):
  `exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_horizon_tendstoUniformlyOn_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_horizon_tendsto_ennreal_schellingEmpMeasure_sub_discreteProfileMeasure`,
  `exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure_of_bdd`,
  `exists_delta_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09866

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Finiteness, Continuity, Differential, and Grönwall Bounds (`\label{eq:goalJ_t}`,
`\label{eq:control-entropy}`) -/

section GronwallEntropy

/-- On $(\mathbb{Z}/N\mathbb{Z})^d \to \mathrm{Bool}$, every finite measure $\mu$ has finite
Kullback–Leibler divergence with respect to `bernoulliProdProfile u` whenever $u_i \in (0, 1)$ for
all $i$. -/
theorem klDiv_bernoulliProdProfile_ne_top {d N : ℕ} [NeZero N]
    (μ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure μ]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo 0 1) :
    InformationTheory.klDiv μ (bernoulliProdProfile u) ≠ ⊤ := by
  have hν_pos := bernoulliProdProfile_real_singleton_pos hu
  have hν_ne : ∀ η : (Fin d → ZMod N) → Bool, bernoulliProdProfile u {η} ≠ 0 := fun η h0 ↦
    (hν_pos η).ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of the relative entropy
$D_{\mathrm{KL}}(\mu_t^N \| \nu_{u^N(t)}) \ne \infty$ for all $t \ge 0$ along any discrete PDE
solution starting strictly inside $[p^\ell(\beta), 1 - p^\ell(\beta)]$. -/
theorem klDiv_schellingLaw_ne_top {d N : ℕ} [NeZero N] {V : Finset (Fin d → ZMod N)}
    (hV : V.Nonempty) (T : ℝ) {α β ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hε0 : 0 < ε)
    (hε_le : ε ≤ schellingPhaseLeft β) (μ₀ : Measure ((Fin d → ZMod N) → Bool))
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc ε (1 - ε)) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.klDiv (schellingLaw V T α β μ₀ t)
      (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ t)) ≠ ⊤ := by
  have hord := schellingPhase_strict_order hβ
  have hε_half : ε < 1 / 2 := hε_le.trans_lt (hord.2.1.trans hord.2.2.1)
  have hu_ioo : ∀ i, schellingDiscreteSol V T α β u₀ t i ∈ Set.Ioo 0 1 := fun i ↦ by
    have hm := schellingDiscreteSol_mem_Icc hV T hα hβ hε0.le hε_le hu₀ ht i
    exact ⟨hε0.trans_le hm.1, hm.2.trans_lt (by linarith)⟩
  rw [schellingLaw_def]
  exact klDiv_bernoulliProdProfile_ne_top _ hu_ioo

/-- Closed-interval continuity of $t \mapsto D_{\mathrm{KL}}(\mu_t^N \| \nu_{u(t)})$ on $[0, \tau]$
for any continuous profile $u : \mathbb{R} \to (\mathbb{Z}/N\mathbb{Z})^d \to (0, 1)$. -/
theorem continuousOn_toReal_klDiv_schellingLaw_Icc {d N : ℕ} [NeZero N]
    (V : Finset (Fin d → ZMod N)) (T : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure μ₀]
    {u : ℝ → (Fin d → ZMod N) → ℝ} {τ : ℝ}
    (hu_cont : ∀ i, ContinuousOn (fun t ↦ u t i) (Set.Icc 0 τ))
    (hu_mem : ∀ t ∈ Set.Icc 0 τ, ∀ i, u t i ∈ Set.Ioo 0 1) :
    ContinuousOn (fun t ↦ (InformationTheory.klDiv
      (schellingLaw V T α β μ₀ t) (bernoulliProdProfile (u t))).toReal) (Set.Icc 0 τ) := by
  have hν_cont : ∀ η : (Fin d → ZMod N) → Bool,
      ContinuousOn (fun t ↦ (bernoulliProdProfile (u t)).real {η}) (Set.Icc 0 τ) := fun η ↦ by
    have hprod : ContinuousOn
        (fun t ↦ ∏ i : Fin d → ZMod N, if η i then u t i else 1 - u t i) (Set.Icc 0 τ) :=
      continuousOn_finsetProd Finset.univ fun i _ ↦ by
        split_ifs
        · exact hu_cont i
        · exact continuousOn_const.sub (hu_cont i)
    exact hprod.congr fun t ht ↦ bernoulliProdProfile_real_singleton_eq
      (fun i ↦ ⟨(hu_mem t ht i).1.le, (hu_mem t ht i).2.le⟩) η
  exact continuousOn_toReal_klDiv_jumpLaw (hasNonnegOffDiag_schellingRate V T hα hβ)
    (fun _ _ ↦ inferInstance) hν_cont fun t ht η ↦ bernoulliProdProfile_real_singleton_pos
      (hu_mem t ht) η

/-- Half-line continuity of $t \mapsto D_{\mathrm{KL}}(\mu_t^N \| \nu_{u^N(t)})$ on $[0, \infty)$
along the discrete PDE solution `schellingDiscreteSol`. -/
theorem continuousOn_toReal_klDiv_schellingLaw {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β ε : ℝ} (hα : 0 ≤ α)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε_le : ε ≤ schellingPhaseLeft β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure μ₀]
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc ε (1 - ε)) :
    ContinuousOn (fun t ↦ (InformationTheory.klDiv
      (schellingLaw V T α β μ₀ t)
      (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ t))).toReal) (Set.Ici 0) := by
  have hord := schellingPhase_strict_order hβ
  have hε_half : ε < 1 / 2 := hε_le.trans_lt (hord.2.1.trans hord.2.2.1)
  have hu_cont_global : ∀ i, Continuous (fun t ↦ schellingDiscreteSol V T α β u₀ t i) := fun i ↦
    (continuous_apply i).comp (continuous_schellingDiscreteSol hV T α β u₀)
  intro t₀ ht₀
  have hIcc : ContinuousOn (fun t ↦ (InformationTheory.klDiv
      (schellingLaw V T α β μ₀ t)
      (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ t))).toReal)
      (Set.Icc 0 (t₀ + 1)) :=
    continuousOn_toReal_klDiv_schellingLaw_Icc V T hα hβ.le μ₀
      (fun i ↦ (hu_cont_global i).continuousOn) fun t ht i ↦ by
        have hm := schellingDiscreteSol_mem_Icc hV T hα hβ hε0.le hε_le hu₀ ht.1 i
        exact ⟨hε0.trans_le hm.1, hm.2.trans_lt (by linarith)⟩
  have hnhds : Set.Icc 0 (t₀ + 1) ∈ 𝓝[Set.Ici 0] t₀ := by
    rw [← Set.Ici_inter_Iic]
    exact Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith [mem_Ici.mp ht₀])))
  exact (hIcc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- **Differential relative entropy inequality (split-constant form)**: the exponential growth
constant $C_1 > 0$ depends only on $(d, \alpha, \beta, \varepsilon_m, C_0, \tau_{\max})$ and is
completely independent of $\delta_{\mathrm{rad}}$, $a$, $V$, $T$, and $\mu_0$. -/
theorem exists_hasDerivAt_klDiv_schellingLaw_le_split (d : ℕ) [NeZero d]
    {α β ε_m C₀ τ_max : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε_m : 0 < ε_m) (hC₀ : 0 < C₀)
    (hτ : 0 < τ_max) :
    ∃ C₁ > 0, ∀ {δ_rad a : ℝ}, 0 < a → a < (if d = 1 then (1 : ℝ) / 2 else 1) →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ C₂ > 0, ∀ {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ},
        HasUniformDensityMargin ε_m u₀ → HasUniformDiscreteGradBound C₀ u₀ →
        ∀ (N : ℕ+), (V N).Nonempty →
          ∀ (T : ℝ) (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀],
          ∀ t ∈ Set.Ioc 0 τ_max,
          ∃ D : ℝ,
            HasDerivAt (fun s ↦ (InformationTheory.klDiv
              (schellingLaw (V N) T α β μ₀ s)
              (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) s))).toReal) D t ∧
            D ≤ C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
                  (InformationTheory.klDiv
                    (schellingLaw (V N) T α β μ₀ t)
                    (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal +
                C₂ * (N : ℝ) ^ ((d : ℝ) - a) := by
  let ε' : ℝ := min ε_m (schellingPhaseLeft β)
  have hord := schellingPhase_strict_order hβ
  have hε' : 0 < ε' := lt_min hε_m hord.1
  have hε'_half : ε' < 1 / 2 := (min_le_right _ _).trans_lt (hord.2.1.trans hord.2.2.1)
  let C_grad : ℝ := C₀ + (4 * (β + 1) / Real.sqrt α) * Real.sqrt τ_max
  have hC_grad : 0 < C_grad :=
    add_pos hC₀ (mul_pos (div_pos (by positivity) (Real.sqrt_pos.mpr hα)) (Real.sqrt_pos.mpr hτ))
  have h2α : 0 < 2 * α := by positivity
  obtain ⟨C₁, hC₁, hcurr⟩ := exists_integral_schellingCurrent_mul_le d α hε' hC_grad h2α
  refine ⟨C₁, hC₁, fun {δ_rad a} ha0 ha_lt {V} h0 hV_rad ↦ ?_⟩
  obtain ⟨C₂, hC₂, hbound⟩ := hcurr ha0 ha_lt h0 hV_rad
  refine ⟨C₂, hC₂, fun {u₀} hu₀_margin hu₀_grad N hVN T μ₀ _ t ht ↦ ?_⟩
  let u := schellingDiscreteSol (V N) T α β (u₀ N)
  have hu₀_Icc : ∀ i, u₀ N i ∈ Set.Icc ε' (1 - ε') := fun i ↦
    ⟨(min_le_left _ _).trans (hu₀_margin.2 N i).1,
     (hu₀_margin.2 N i).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
  have hu₀_01 : ∀ i, u₀ N i ∈ Set.Icc 0 1 := fun i ↦
    ⟨hε'.le.trans (hu₀_Icc i).1, (hu₀_Icc i).2.trans (by linarith)⟩
  have hu_icc : ∀ i, u t i ∈ Set.Icc ε' (1 - ε') := fun i ↦
    schellingDiscreteSol_mem_Icc hVN T hα.le hβ hε'.le (min_le_right _ _) hu₀_Icc ht.1.le i
  have hu_ioo : ∀ i, u t i ∈ Set.Ioo 0 1 := fun i ↦
    ⟨hε'.trans_le (hu_icc i).1, (hu_icc i).2.trans_lt (by linarith)⟩
  have hgrad : discreteGradSup (u t) ≤ C_grad / (N : ℝ) := by
    refine (discreteGradSup_schellingDiscreteSol_le_of_div hVN T hα hβ.le hu₀_01
      (hu₀_grad.2 N) ht.1.le).trans ?_
    refine div_le_div_of_nonneg_right (add_le_add_right ?_ C₀) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity)
  have hu' : ∀ i, HasDerivAt (fun s ↦ u s i) (discretePDERhs (V N) T α β (u t) i) t :=
    hasDerivAt_schellingDiscreteSol hVN T α β (u₀ N) t
  have hpde : ∀ i, discretePDERhs (V N) T α β (u t) i = 2 * α * (N : ℝ) ^ 2 *
      (∑ k : Fin d, (u t (i + Pi.single k 1) + u t (i - Pi.single k 1) - 2 * u t i)) +
      β * (1 - 2 * u t i) + schellingDrift (V N) T i (u t) :=
    discretePDERhs_eq_sum (V N) T α β (u t)
  obtain ⟨D, hD, hD_le⟩ := hasDerivAt_klDiv_schellingLaw_le (V N) T hα.le hβ μ₀ ht.1 hu_ioo hu'
  obtain ⟨hf0, hf1, hwd⟩ := withDensity_schellingLaw_eq (V N) T hα.le hβ.le μ₀ ht.1.le hu_ioo
  have hcur := hbound N hVN T β hu_icc hgrad hpde hf0 hf1
  rw [hwd] at hcur
  have hcomm : (∫ η, ((schellingLaw (V N) T α β μ₀ t).real {η} /
        (bernoulliProdProfile (u t)).real {η}) *
      schellingCurrent (V N) T α β (u t) (discretePDERhs (V N) T α β (u t)) η
        ∂bernoulliProdProfile (u t)) =
      ∫ η, schellingCurrent (V N) T α β (u t) (discretePDERhs (V N) T α β (u t)) η *
        ((schellingLaw (V N) T α β μ₀ t).real {η} / (bernoulliProdProfile (u t)).real {η})
        ∂bernoulliProdProfile (u t) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hcomm] at hD_le
  exact ⟨D, hD, by linarith⟩

/-- **Differential relative entropy inequality**: under the logarithmic radius, interior density,
and discrete gradient assumptions, on $(0, \tau_{\max}]$ the time derivative of $\mathcal{H}_N(t)$
is bounded by $C_1 \max(1, \ell_{V_N})^d \mathcal{H}_N(t) + C_2 N^{d - a}$. -/
theorem exists_hasDerivAt_klDiv_schellingLaw_le {d : ℕ} [NeZero d]
    {α β ε_m C₀ τ_max δ_rad a : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ_max)
    (ha0 : 0 < a) (ha_lt : a < if d = 1 then (1 : ℝ) / 2 else 1)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_rad : IsLogBoundedRadius δ_rad V)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (N : ℕ+), (V N).Nonempty →
      ∀ (T : ℝ) (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀],
      ∀ t ∈ Set.Ioc 0 τ_max,
      ∃ D : ℝ,
        HasDerivAt (fun s ↦ (InformationTheory.klDiv
          (schellingLaw (V N) T α β μ₀ s)
          (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) s))).toReal) D t ∧
        D ≤ C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                (schellingLaw (V N) T α β μ₀ t)
                (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal +
            C₂ * (N : ℝ) ^ ((d : ℝ) - a) := by
  obtain ⟨C₁, hC₁, hsplit⟩ := exists_hasDerivAt_klDiv_schellingLaw_le_split d hα hβ hu₀_margin.1
    hu₀_grad.1 hτ
  obtain ⟨C₂, hC₂, hbound⟩ := hsplit ha0 ha_lt h0 hV_rad
  exact ⟨C₁, hC₁, C₂, hC₂, fun N hVN T μ₀ _ t ht ↦ hbound hu₀_margin hu₀_grad N hVN T μ₀ t ht⟩

/-- Deterministic Grönwall integration of a differential relative entropy inequality along
`schellingLaw` and `schellingDiscreteSol` on $[0, \tau_{\max}]$. -/
theorem toReal_klDiv_schellingLaw_le_of_deriv_le {d N : ℕ} [NeZero N]
    {V : Finset (Fin d → ZMod N)} (hV : V.Nonempty) (T : ℝ) {α β ε τ_max A B : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε0 : 0 < ε) (hε_le : ε ≤ schellingPhaseLeft β)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure μ₀]
    {u₀ : (Fin d → ZMod N) → ℝ} (hu₀ : ∀ i, u₀ i ∈ Set.Icc ε (1 - ε))
    (hderiv : ∀ s ∈ Set.Ioc 0 τ_max, ∃ D : ℝ,
      HasDerivAt (fun r ↦ (InformationTheory.klDiv
        (schellingLaw V T α β μ₀ r)
        (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ r))).toReal) D s ∧
      D ≤ A * (InformationTheory.klDiv
            (schellingLaw V T α β μ₀ s)
            (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ s))).toReal + B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ_max) :
    (InformationTheory.klDiv
      (schellingLaw V T α β μ₀ t)
      (bernoulliProdProfile (schellingDiscreteSol V T α β u₀ t))).toReal ≤
      ((InformationTheory.klDiv μ₀ (bernoulliProdProfile u₀)).toReal + t * B) *
        Real.exp (A * t) := by
  let u := schellingDiscreteSol V T α β u₀
  let H : ℝ → ℝ := fun r ↦
    (InformationTheory.klDiv (jumpLaw (schellingRate V T α β) μ₀ r)
      (bernoulliProdProfile (u r))).toReal
  have hcont : ContinuousOn H (Set.Icc 0 τ_max) :=
    (continuousOn_toReal_klDiv_schellingLaw hV T hα hβ hε0 hε_le μ₀ hu₀).mono
      Set.Icc_subset_Ici_self
  have hderiv_Ioo : ∀ s ∈ Set.Ioo 0 τ_max, HasDerivAt H (deriv H s) s := fun s hs ↦ by
    obtain ⟨D, hD, _⟩ := hderiv s ⟨hs.1, hs.2.le⟩
    exact hD.deriv ▸ hD
  have hbound_Ioo : ∀ s ∈ Set.Ioo 0 τ_max, deriv H s ≤ A * H s + B := fun s hs ↦ by
    obtain ⟨D, hD, hle⟩ := hderiv s ⟨hs.1, hs.2.le⟩
    exact hD.deriv ▸ hle
  have hgr := toReal_klDiv_jumpLaw_le_of_yau_gronwall (schellingRate V T α β) μ₀
    (fun r ↦ bernoulliProdProfile (u r)) hA hB hcont hderiv_Ioo hbound_Ioo ht
  have hu0_eq : u 0 = u₀ := funext (schellingDiscreteSol_zero V T α β u₀)
  rw [jumpLaw_zero, hu0_eq, mul_comm B t] at hgr
  exact hgr

/-- **Grönwall relative entropy bound**: integrating the differential entropy inequality yields
$\mathcal{H}_N(t) \le (\mathcal{H}_N(0) + t C_2 N^{d - a}) \exp(C_1 \max(1, \ell_{V_N})^d t)$
for every $N \in \mathbb{N}_+$ with $(V_N) \ne \emptyset$ and every $t \in [0, \tau_{\max}]$. -/
theorem toReal_klDiv_schellingLaw_le_gronwall {d : ℕ} [NeZero d]
    {α β ε_m C₀ τ_max δ_rad a : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ_max)
    (ha0 : 0 < a) (ha_lt : a < if d = 1 then (1 : ℝ) / 2 else 1)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_rad : IsLogBoundedRadius δ_rad V)
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (N : ℕ+), (V N).Nonempty →
      ∀ (T : ℝ) (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀],
      ∀ t ∈ Set.Icc 0 τ_max,
      (InformationTheory.klDiv
        (schellingLaw (V N) T α β μ₀ t)
        (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal ≤
        ((InformationTheory.klDiv μ₀ (bernoulliProdProfile (u₀ N))).toReal +
          t * C₂ * (N : ℝ) ^ ((d : ℝ) - a)) *
          Real.exp (C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d * t) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hderiv⟩ :=
    exists_hasDerivAt_klDiv_schellingLaw_le hα hβ hτ ha0 ha_lt h0 hV_rad hu₀_margin hu₀_grad
  let ε' : ℝ := min ε_m (schellingPhaseLeft β)
  have hε' : 0 < ε' := lt_min hu₀_margin.1 (schellingPhase_strict_order hβ).1
  refine ⟨C₁, hC₁, C₂, hC₂, fun N hVN T μ₀ _ t ht ↦ ?_⟩
  have hu₀_Icc : ∀ i, u₀ N i ∈ Set.Icc ε' (1 - ε') := fun i ↦
    ⟨(min_le_left _ _).trans (hu₀_margin.2 N i).1,
     (hu₀_margin.2 N i).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
  have hgr := toReal_klDiv_schellingLaw_le_of_deriv_le hVN T hα.le hβ hε' (min_le_right _ _)
    (by positivity) (by positivity) μ₀ hu₀_Icc (hderiv N hVN T μ₀) ht
  simpa only [mul_assoc] using hgr

end GronwallEntropy

/-! ### 2. Theorem 4.2 (`\label{thm:entropy}`) — Sub-Volume Relative Entropy Propagation -/

section SubvolumeEntropy

/-- Logarithmic radius growth bound: when $0 \notin V_N$, $V_N \ne \emptyset$, and
`IsLogBoundedRadius δ_rad V`, we have $\ell_{V_N} \ge 1$ and
$\exp(C \max(1, \ell_{V_N})^d t) \le N^{C \delta_{\mathrm{rad}}^d t}$ for all $C, t \ge 0$. -/
theorem exp_torusBoxRadius_pow_mul_le_rpow {d : ℕ} [NeZero d] {δ_rad : ℝ}
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_rad : IsLogBoundedRadius δ_rad V)
    {N : ℕ+} (hVN : (V N).Nonempty) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Real.exp (C * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d * t) ≤
      (N : ℝ) ^ (C * δ_rad ^ d * t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.2
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr N.2)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmax : max 1 (torusBoxRadius (V N)) = torusBoxRadius (V N) :=
    max_eq_right (one_le_torusBoxRadius (h0 N) hVN)
  have hpow_log : (Real.log (N : ℝ) ^ (1 / (d : ℝ))) ^ d = Real.log (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hrad_pow : ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d ≤
      δ_rad ^ d * Real.log (N : ℝ) := by
    rw [hmax]
    calc (torusBoxRadius (V N) : ℝ) ^ d
        ≤ (δ_rad * Real.log (N : ℝ) ^ (1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hV_rad.2 N) d
      _ = δ_rad ^ d * Real.log (N : ℝ) := by rw [mul_pow, hpow_log]
  have hexp_le : C * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d * t ≤
      Real.log (N : ℝ) * (C * δ_rad ^ d * t) := by
    calc C * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d * t
        ≤ C * (δ_rad ^ d * Real.log (N : ℝ)) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad_pow hC) ht
      _ = Real.log (N : ℝ) * (C * δ_rad ^ d * t) := by ring
  rw [Real.rpow_def_of_pos hN_pos]
  exact Real.exp_le_exp.mpr hexp_le

private lemma klDiv_schellingLaw_le_subvolume_of_gronwall {d : ℕ} [NeZero d]
    {α β δ_rad ε_m a ε₀ C_init C₁ C₂ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)
    (hC_init : 0 ≤ C_init) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hinit : ∀ N : ℕ+, InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N)) ≤
      ENNReal.ofReal (C_init * (N : ℝ) ^ ((d : ℝ) - ε₀)))
    (hsmall : C₁ * δ_rad ^ d * τ ≤ min ε₀ a / 2)
    (hderiv : ∀ (N : ℕ+), (V N).Nonempty → ∀ (T : ℝ), ∀ t ∈ Set.Ioc 0 τ,
      ∃ D : ℝ,
        HasDerivAt (fun s ↦ (InformationTheory.klDiv
          (schellingLaw (V N) T α β (μ₀ N) s)
          (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) s))).toReal) D t ∧
        D ≤ C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d *
              (InformationTheory.klDiv
                (schellingLaw (V N) T α β (μ₀ N) t)
                (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal +
            C₂ * (N : ℝ) ^ ((d : ℝ) - a))
    {N : ℕ+} (hVN : (V N).Nonempty) (T : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    InformationTheory.klDiv
      (schellingLaw (V N) T α β (μ₀ N) t)
      (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t)) ≤
      ENNReal.ofReal ((C_init + τ * C₂ + 1) * (N : ℝ) ^ ((d : ℝ) - min ε₀ a / 2)) := by
  let ε₁ : ℝ := min ε₀ a
  let ε' : ℝ := min ε_m (schellingPhaseLeft β)
  have hε' : 0 < ε' := lt_min hu₀_margin.1 (schellingPhase_strict_order hβ).1
  have hu₀_Icc : ∀ i, u₀ N i ∈ Set.Icc ε' (1 - ε') := fun i ↦
    ⟨(min_le_left _ _).trans (hu₀_margin.2 N i).1,
     (hu₀_margin.2 N i).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr N.2
  have hgr := toReal_klDiv_schellingLaw_le_of_deriv_le hVN T hα.le hβ hε' (min_le_right _ _)
    (by positivity) (by positivity) (μ₀ N) hu₀_Icc (hderiv N hVN T) ht
  have hH0 : (InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N))).toReal ≤
      C_init * (N : ℝ) ^ ((d : ℝ) - ε₁) := by
    have h1 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hinit N)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (sub_le_sub_left (min_le_left ε₀ a) (d : ℝ))) hC_init)
  have hB : t * (C₂ * (N : ℝ) ^ ((d : ℝ) - a)) ≤ τ * C₂ * (N : ℝ) ^ ((d : ℝ) - ε₁) := by
    calc t * (C₂ * (N : ℝ) ^ ((d : ℝ) - a))
        ≤ τ * (C₂ * (N : ℝ) ^ ((d : ℝ) - a)) :=
          mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ ≤ τ * (C₂ * (N : ℝ) ^ ((d : ℝ) - ε₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (sub_le_sub_left (min_le_right ε₀ a) (d : ℝ)))
            hC₂.le) hτ.le
      _ = τ * C₂ * (N : ℝ) ^ ((d : ℝ) - ε₁) := by ring
  have hexp : Real.exp (C₁ * ((max 1 (torusBoxRadius (V N)) : ℕ) : ℝ) ^ d * t) ≤
      (N : ℝ) ^ (ε₁ / 2) := by
    refine (exp_torusBoxRadius_pow_mul_le_rpow h0 hV_rad hVN hC₁.le ht.1).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    calc C₁ * δ_rad ^ d * t
        ≤ C₁ * δ_rad ^ d * τ :=
          mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC₁.le (pow_nonneg hV_rad.1.le d))
      _ ≤ ε₁ / 2 := hsmall
  have hprod : (InformationTheory.klDiv
      (schellingLaw (V N) T α β (μ₀ N) t)
      (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal ≤
      (C_init + τ * C₂ + 1) * (N : ℝ) ^ ((d : ℝ) - ε₁ / 2) := by
    have hpre : (InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N))).toReal +
        t * (C₂ * (N : ℝ) ^ ((d : ℝ) - a)) ≤
        (C_init + τ * C₂ + 1) * (N : ℝ) ^ ((d : ℝ) - ε₁) := by
      have hrp_nn : 0 ≤ (N : ℝ) ^ ((d : ℝ) - ε₁) := Real.rpow_nonneg hN_pos.le _
      linarith
    calc (InformationTheory.klDiv (schellingLaw (V N) T α β (μ₀ N) t)
            (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal
        ≤ ((C_init + τ * C₂ + 1) * (N : ℝ) ^ ((d : ℝ) - ε₁)) * (N : ℝ) ^ (ε₁ / 2) :=
          hgr.trans (mul_le_mul hpre hexp (Real.exp_nonneg _) (by positivity))
      _ = (C_init + τ * C₂ + 1) * ((N : ℝ) ^ ((d : ℝ) - ε₁) * (N : ℝ) ^ (ε₁ / 2)) := by ring
      _ = (C_init + τ * C₂ + 1) * (N : ℝ) ^ ((d : ℝ) - ε₁ / 2) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hne_top := klDiv_schellingLaw_ne_top hVN T hα.le hβ hε' (min_le_right _ _) (μ₀ N)
    hu₀_Icc ht.1
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hprod

/-- **Sub-volume relative entropy bound (arbitrary $\delta_{\mathrm{rad}} > 0$, short time
$\tau = \tau(\delta_{\mathrm{rad}}) > 0$)**: under the logarithmic radius, interior density,
discrete gradient, and sub-volume initial entropy hypotheses, for any $\delta_{\mathrm{rad}} > 0$
there exist $\tau > 0$, $\varepsilon > 0$, and $C > 0$ (independent of $T$) such that
$\mathcal{H}_N(t) \le C N^{d - \varepsilon}$ for every $N \in \mathbb{N}_+$ with
$V_N \ne \emptyset$ and every $t \in [0, \tau]$. -/
theorem exists_horizon_klDiv_schellingLaw_subvolume {d : ℕ} [NeZero d]
    {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ τ > 0, ∃ ε > 0, ∃ C > 0, ∀ (N : ℕ+), (V N).Nonempty →
      ∀ (T : ℝ), ∀ t ∈ Set.Icc 0 τ,
      InformationTheory.klDiv
        (schellingLaw (V N) T α β (μ₀ N) t)
        (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε)) := by
  obtain ⟨ε₀, hε₀, C_init, hC_init, hinit_bd⟩ := hinit
  let a_max : ℝ := if d = 1 then (1 : ℝ) / 2 else 1
  have ha_max : 0 < a_max := by dsimp [a_max]; split_ifs <;> norm_num
  let a : ℝ := a_max / 2
  have ha0 : 0 < a := half_pos ha_max
  have ha_lt : a < a_max := half_lt_self ha_max
  obtain ⟨C₁, hC₁, C₂, hC₂, hderiv1⟩ := exists_hasDerivAt_klDiv_schellingLaw_le hα hβ zero_lt_one
    ha0 ha_lt h0 hV_rad hu₀_margin hu₀_grad
  let ε₁ : ℝ := min ε₀ a
  have hε₁ : 0 < ε₁ := lt_min hε₀ ha0
  have hδ_pow : 0 < δ_rad ^ d := pow_pos hV_rad.1 d
  let τ : ℝ := min 1 (ε₁ / (2 * C₁ * δ_rad ^ d))
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε₁ (by positivity))
  have hsmall : C₁ * δ_rad ^ d * τ ≤ ε₁ / 2 := by
    calc C₁ * δ_rad ^ d * τ
        ≤ C₁ * δ_rad ^ d * (ε₁ / (2 * C₁ * δ_rad ^ d)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε₁ / 2 := by field_simp [hC₁.ne', hδ_pow.ne']
  refine ⟨τ, hτ, ε₁ / 2, half_pos hε₁, C_init + τ * C₂ + 1, by positivity,
    fun N hVN T t ht ↦ ?_⟩
  exact klDiv_schellingLaw_le_subvolume_of_gronwall hα hβ hτ hC_init hC₁ hC₂ h0 hV_rad
    hu₀_margin hinit_bd hsmall
    (fun M hVM T' s hs ↦ hderiv1 M hVM T' (μ₀ M) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
    hVN T ht

/-- **Fixed-horizon sub-volume relative entropy bound (small $\delta_{\mathrm{rad}} > 0$)**:
for any given horizon $\tau > 0$, there exists $\delta_{\max} > 0$ such that whenever
$\delta_{\mathrm{rad}} < \delta_{\max}$ and `IsLogBoundedRadius δ_rad V`, there exist
$\varepsilon > 0$ and $C > 0$ with $\mathcal{H}_N(t) \le C N^{d - \varepsilon}$ on $[0, \tau]$
for every $N \in \mathbb{N}_+$ with $V_N \ne \emptyset$. -/
theorem exists_delta_klDiv_schellingLaw_subvolume {d : ℕ} [NeZero d]
    {α β ε_m C₀ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ δ_max > 0, ∀ {δ_rad : ℝ}, δ_rad < δ_max →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → IsLogBoundedRadius δ_rad V →
      ∃ ε > 0, ∃ C > 0, ∀ (N : ℕ+), (V N).Nonempty →
        ∀ (T : ℝ), ∀ t ∈ Set.Icc 0 τ,
        InformationTheory.klDiv
          (schellingLaw (V N) T α β (μ₀ N) t)
          (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t)) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε)) := by
  obtain ⟨ε₀, hε₀, C_init, hC_init, hinit_bd⟩ := hinit
  let a_max : ℝ := if d = 1 then (1 : ℝ) / 2 else 1
  have ha_max : 0 < a_max := by dsimp [a_max]; split_ifs <;> norm_num
  let a : ℝ := a_max / 2
  have ha0 : 0 < a := half_pos ha_max
  have ha_lt : a < a_max := half_lt_self ha_max
  obtain ⟨C₁, hC₁, hsplit⟩ := exists_hasDerivAt_klDiv_schellingLaw_le_split d hα hβ hu₀_margin.1
    hu₀_grad.1 hτ
  let ε₁ : ℝ := min ε₀ a
  have hε₁ : 0 < ε₁ := lt_min hε₀ ha0
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let q : ℝ := ε₁ / (2 * C₁ * τ)
  have hq : 0 < q := div_pos hε₁ (by positivity)
  let δ_max : ℝ := q ^ (1 / (d : ℝ))
  refine ⟨δ_max, Real.rpow_pos_of_pos hq _, fun {δ_rad} hδ_lt {V} h0 hV_rad ↦ ?_⟩
  obtain ⟨C₂, hC₂, hderiv⟩ := hsplit ha0 ha_lt h0 hV_rad
  have hδ_pow : δ_rad ^ d ≤ q := by
    calc δ_rad ^ d ≤ δ_max ^ d := pow_le_pow_left₀ hV_rad.1.le hδ_lt.le d
      _ = q := by
          dsimp [δ_max]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, one_div_mul_cancel hd_ne, Real.rpow_one]
  have hsmall : C₁ * δ_rad ^ d * τ ≤ ε₁ / 2 := by
    calc C₁ * δ_rad ^ d * τ
        ≤ C₁ * q * τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_pow hC₁.le) hτ.le
      _ = ε₁ / 2 := by dsimp [q]; field_simp [hC₁.ne', hτ.ne']
  refine ⟨ε₁ / 2, half_pos hε₁, C_init + τ * C₂ + 1, by positivity, fun N hVN T t ht ↦ ?_⟩
  exact klDiv_schellingLaw_le_subvolume_of_gronwall hα hβ hτ hC_init hC₁ hC₂ h0 hV_rad
    hu₀_margin hinit_bd hsmall
    (fun M hVM T' s hs ↦ hderiv hu₀_margin hu₀_grad M hVM T' (μ₀ M) s hs) hVN T ht

end SubvolumeEntropy

/-! ### 3. Event Entropy Inequality (`\label{eq:entropyineqforB}`) and Product Bernoulli
Concentration (`\label{eq:guA}`) -/

section EventEntropyAndConcentration

/-- **Event relative-entropy inequality**: for any probability measures $\mu, \nu$ with
$D_{\mathrm{KL}}(\mu \| \nu) \ne \infty$ and any measurable event $A$ with $\nu(A) > 0$,
$$
  \mu(A) \le \frac{\log 2 + D_{\mathrm{KL}}(\mu \| \nu)}{\log(1 + 1 / \nu(A))}.
$$ -/
theorem measureReal_le_log_two_add_klDiv_div {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (hkl : InformationTheory.klDiv μ ν ≠ ⊤)
    (hνA : 0 < ν.real A) :
    μ.real A ≤
      (Real.log 2 + (InformationTheory.klDiv μ ν).toReal) / Real.log (1 + 1 / ν.real A) := by
  let c : ℝ := Real.log (1 + 1 / ν.real A)
  have h1p : 1 < 1 + 1 / ν.real A := lt_add_of_pos_right 1 (one_div_pos.mpr hνA)
  have hc : 0 < c := Real.log_pos h1p
  let f : Ω → ℝ := A.indicator (fun _ ↦ c)
  have hf : Integrable f μ := (integrable_const c).indicator hA
  have hexp_eq : (fun x ↦ Real.exp (f x)) =
      fun x ↦ (1 : ℝ) + A.indicator (fun _ ↦ 1 / ν.real A) x := by
    ext x
    by_cases hx : x ∈ A
    · dsimp only [f, c]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.exp_log (zero_lt_one.trans h1p)]
    · simp [f, hx]
  have hef : Integrable (fun x ↦ Real.exp (f x)) ν := by
    rw [hexp_eq]; exact (integrable_const 1).add ((integrable_const (1 / ν.real A)).indicator hA)
  have hint_f : ∫ x, f x ∂μ = μ.real A * c := by
    simp [f, integral_indicator_const _ hA, smul_eq_mul]
  have hint_exp : ∫ x, Real.exp (f x) ∂ν = 2 := by
    rw [hexp_eq, integral_add (integrable_const 1)
      ((integrable_const (1 / ν.real A)).indicator hA), integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hA, smul_eq_mul, mul_one_div_cancel hνA.ne']
    norm_num
  have hvar := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef)
  rw [hint_f, hint_exp] at hvar
  exact (le_div_iff₀ hc).mpr (by linarith)

/-- Monotonicity form of the event relative-entropy inequality when $\nu(A) \le r$ with $r > 0$
(including the case $\nu(A) = 0$, where $D_{\mathrm{KL}}(\mu \| \nu) \ne \infty$ forces
$\mu \ll \nu$ and hence $\mu(A) = 0$). -/
theorem measureReal_le_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) (hkl : InformationTheory.klDiv μ ν ≠ ⊤)
    {r : ℝ} (hr : 0 < r) (hνA : ν.real A ≤ r) :
    μ.real A ≤ (Real.log 2 + (InformationTheory.klDiv μ ν).toReal) / Real.log (1 + 1 / r) := by
  have hlog_r : 0 < Real.log (1 + 1 / r) :=
    Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr hr))
  have hnum_nn : 0 ≤ Real.log 2 + (InformationTheory.klDiv μ ν).toReal :=
    add_nonneg (Real.log_nonneg one_le_two) ENNReal.toReal_nonneg
  rcases (measureReal_nonneg (μ := ν) (s := A)).eq_or_lt with h0 | hpos
  · have hac : μ ≪ ν := by
      by_contra hnac; exact hkl (InformationTheory.klDiv_of_not_ac hnac)
    have hν0 : ν A = 0 := (measureReal_eq_zero_iff (h := measure_ne_top ν A)).mp h0.symm
    have hμ0 : μ.real A = 0 := by rw [measureReal_def, hac hν0, ENNReal.toReal_zero]
    rw [hμ0]; exact div_nonneg hnum_nn hlog_r.le
  · refine (measureReal_le_log_two_add_klDiv_div hA hkl hpos).trans ?_
    have hlog_le : Real.log (1 + 1 / r) ≤ Real.log (1 + 1 / ν.real A) :=
      Real.log_le_log (by positivity) (add_le_add_right (one_div_le_one_div_of_le hpos hνA) 1)
    exact div_le_div_of_nonneg_left hnum_nn hlog_r hlog_le

/-- Exact pairing of any function $\phi : \mathbb{T}^d \to \mathbb{R}$ against
`discreteProfileMeasure u` for nonnegative $u$ (using `MeasurableSingletonClass` on
`UnitAddTorus (Fin d)` without requiring continuity). -/
theorem integral_discreteProfileMeasure_any {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, 0 ≤ u i) (ϕ : UnitAddTorus (Fin d) → ℝ) :
    ∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))) =
      ((N : ℝ) ^ d)⁻¹ * ∑ i : Fin d → ZMod N, u i * ϕ (torusEmbed i) := by
  rw [discreteProfileMeasure_toMeasure]
  have hint : Integrable ϕ (Measure.sum fun i : Fin d → ZMod N ↦
      ENNReal.ofReal (((N : ℝ) ^ d)⁻¹ * u i) • Measure.dirac (torusEmbed i)) :=
    integrable_sum_measure
      (fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      Summable.of_finite
  rw [integral_sum_measure hint, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : 0 ≤ ((N : ℝ) ^ d)⁻¹ * u i :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) d)) (hu i)
  rw [integral_smul_measure, integral_dirac ϕ (torusEmbed i), smul_eq_mul,
    ENNReal.toReal_ofReal hc, mul_assoc]

/-- Exact pairing of any function $\phi : \mathbb{T}^d \to \mathbb{R}$ against the empirical
measure `schellingEmpMeasure η`. -/
theorem integral_schellingEmpMeasure_any {d N : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → Bool) (ϕ : UnitAddTorus (Fin d) → ℝ) :
    ∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))) =
      ((N : ℝ) ^ d)⁻¹ * ∑ i : Fin d → ZMod N, occInd (η i) * ϕ (torusEmbed i) := by
  rw [schellingEmpMeasure_def,
    integral_discreteProfileMeasure_any fun _ ↦ by split_ifs <;> norm_num]
  rfl

/-- Degenerate zero-observable case of product Bernoulli concentration: when $\phi = 0$ and
$\delta \ge 0$, the deviation event is empty and has zero probability. -/
theorem bernoulliProdProfile_empMeasure_sub_gt_eq_zero {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 1)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : ∀ x, ϕ x = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliProdProfile u).real {η | δ <
      |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))))|} = 0 := by
  have hempty : {η : (Fin d → ZMod N) → Bool | δ <
      |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))))|} = ∅ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
      integral_schellingEmpMeasure_any, integral_discreteProfileMeasure_any fun i ↦ (hu i).1, hϕ,
      mul_zero, Finset.sum_const_zero, sub_self, abs_zero]
    exact hδ
  rw [hempty, measureReal_empty]

/-- **Sharp product Bernoulli Hoeffding concentration** ($M > 0$): for any profile
$u : (\mathbb{Z}/N\mathbb{Z})^d \to [0, 1]$, any test function $\phi$ bounded by $M > 0$, and
any $\delta \ge 0$,
$$
  \nu_u\bigl(|\langle \pi^N(\eta), \phi \rangle - \langle u, \phi \rangle| > \delta\bigr)
  \le 2 \exp\!\Bigl(-\frac{2 \delta^2 N^d}{M^2}\Bigr).
$$ -/
theorem bernoulliProdProfile_empMeasure_sub_gt_le_of_pos {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 1)
    {ϕ : UnitAddTorus (Fin d) → ℝ} {M : ℝ} (hM : 0 < M) (hϕ : ∀ x, |ϕ x| ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliProdProfile u).real {η | δ <
      |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))))|} ≤
      2 * Real.exp (-2 * δ ^ 2 * (N : ℝ) ^ d / M ^ 2) := by
  let ν := bernoulliProdProfile u
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  let w : (Fin d → ZMod N) → ℝ := fun i ↦ ((N : ℝ) ^ d)⁻¹ * ϕ (torusEmbed i)
  let X : (Fin d → ZMod N) → ((Fin d → ZMod N) → Bool) → ℝ :=
    fun i η ↦ w i * (occInd (η i) - u i)
  have hindep : iIndepFun X ν :=
    iIndepFun_torus_of_disjoint_hasCylinderSupport u
      (S := fun i ↦ {i})
      (fun i _ _ h ↦ by dsimp [X]; rw [h i (Finset.mem_singleton_self i)])
      (fun _ _ hne ↦ Finset.disjoint_singleton.mpr hne)
  let v₀ : ℝ≥0 := Real.toNNReal (((N : ℝ) ^ d)⁻¹ * M) ^ 2 * (1 / 4)
  have hv₀_coe : (v₀ : ℝ) = (((N : ℝ) ^ d)⁻¹ * M) ^ 2 * (1 / 4) := by
    dsimp [v₀]
    rw [max_eq_left (by positivity)]
  have hX_sg : ∀ i ∈ (Finset.univ : Finset (Fin d → ZMod N)), HasSubgaussianMGF (X i) v₀ ν := by
    intro i _
    have hm_ev : MeasurableSet {η : (Fin d → ZMod N) → Bool | η i = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply i)
    have hint_occ : ∫ η, occInd (η i) ∂ν = u i := by
      have heq : (fun η : (Fin d → ZMod N) → Bool ↦ occInd (η i)) =
          {η | η i = true}.indicator 1 := by
        ext η; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        cases η i <;> simp
      rw [heq, integral_indicator_one hm_ev, show ν = bernoulliProdProfile u from rfl,
        bernoulliProdProfile_def, bernoulliProdMeasure_real_eval_true, Set.coe_projIcc,
        min_eq_right (hu i).2, max_eq_right (hu i).1]
    have hmeas_occ : AEMeasurable (fun η : (Fin d → ZMod N) → Bool ↦ occInd (η i)) ν :=
      ((measurable_of_countable occInd).comp (measurable_pi_apply i)).aemeasurable
    have hsg0 := hasSubgaussianMGF_of_mem_Icc (μ := ν) hmeas_occ
      (Filter.Eventually.of_forall fun η ↦ ⟨occInd_nonneg (η i), occInd_le_one (η i)⟩)
    have hp0 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by ext; simp; norm_num
    rw [hp0, hint_occ] at hsg0
    refine hasSubgaussianMGF_mono (hsg0.const_mul_nnnorm (w i)) ?_
    rw [← NNReal.coe_le_coe, hv₀_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm]
    have hw_le : ‖w i‖ ≤ ((N : ℝ) ^ d)⁻¹ * M := by
      dsimp [w]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      exact mul_le_mul_of_nonneg_left (hϕ (torusEmbed i)) (inv_nonneg.mpr hN_pos.le)
    have hquarter : (((1 / 4 : ℝ≥0) : ℝ)) = 1 / 4 := by norm_num
    rw [hquarter]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw_le 2) (by norm_num)
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hindep hX_sg
  have hdiff_eq : ∀ η : (Fin d → ZMod N) → Bool,
      (∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d)))) =
      ∑ i : Fin d → ZMod N, X i η := fun η ↦ by
    rw [integral_schellingEmpMeasure_any, integral_discreteProfileMeasure_any fun i ↦ (hu i).1,
      ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [X, w]; ring
  simp_rw [hdiff_eq]
  refine (hsum_sg.measureReal_abs_gt_le hδ).trans_eq ?_
  congr 2
  have hcard : ((∑ _i ∈ (Finset.univ : Finset (Fin d → ZMod N)), v₀ : ℝ≥0) : ℝ) =
      M ^ 2 / (4 * (N : ℝ) ^ d) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, hv₀_coe]
    push_cast
    field_simp [hN_pos.ne']
  rw [hcard]
  field_simp [hN_pos.ne', hM.ne']
  ring

/-- **Unconditional product Bernoulli concentration**: valid for every bounded function
$\phi : \mathbb{T}^d \to \mathbb{R}$ ($|\phi(x)| \le M$, including $M = 0$) and every
$\delta \ge 0$, avoiding division by zero via denominator $M^2 + 1$. -/
theorem bernoulliProdProfile_empMeasure_sub_gt_le {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, u i ∈ Set.Icc 0 1)
    {ϕ : UnitAddTorus (Fin d) → ℝ} {M : ℝ} (hϕ : ∀ x, |ϕ x| ≤ M) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliProdProfile u).real {η | δ <
      |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
        (∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))))|} ≤
      2 * Real.exp (-2 * δ ^ 2 * (N : ℝ) ^ d / (M ^ 2 + 1)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (ϕ 0)).trans (hϕ 0)
  rcases hM0.eq_or_lt with rfl | hM_pos
  · rw [bernoulliProdProfile_empMeasure_sub_gt_eq_zero hu
      (fun x ↦ abs_nonpos_iff.mp (hϕ x)) hδ]
    positivity
  · refine (bernoulliProdProfile_empMeasure_sub_gt_le_of_pos hu hM_pos hϕ hδ).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hnum_nn : 0 ≤ 2 * δ ^ 2 * (N : ℝ) ^ d := by positivity
    have hdiv_le : 2 * δ ^ 2 * (N : ℝ) ^ d / (M ^ 2 + 1) ≤
        2 * δ ^ 2 * (N : ℝ) ^ d / M ^ 2 :=
      div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hM_pos) (by linarith)
    simp only [neg_mul, neg_div]
    exact neg_le_neg hdiv_le

end EventEntropyAndConcentration

/-! ### 4. Theorem 4.1 (`\label{thm:intermediateGoal}`) and Joint Non-Vacuity Witness -/

section IntermediateGoal

private lemma tendsto_pnat_cast_atTop : Tendsto (fun N : ℕ+ ↦ (N : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ by
    let n : ℕ := max 1 ⌈b⌉₊
    refine ⟨⟨n, Nat.le_max_left 1 _⟩, fun N hN ↦ ?_⟩
    have hn : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _))
    exact hn.trans (Nat.cast_le.mpr hN)

/-- **Uniform-in-time empirical concentration from sub-volume relative entropy**: whenever
$\mathcal{H}_N(t) \le C N^{d - \varepsilon}$ holds on $[0, \tau]$, the deviation probability
$\mu_t^N(|\langle \pi^N, \phi \rangle - \langle u^N(t), \phi \rangle| > \delta)$ converges to $0$
uniformly in $t \in [0, \tau]$ as $N \to \infty$ for every bounded $\phi$ and every $\delta > 0$. -/
theorem tendstoUniformlyOn_empMeasure_sub_discreteProfileMeasure_of_klDiv_le
    {d : ℕ} [NeZero d] {α β ε_m τ ε C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) (hC : 0 ≤ C)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)} (hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (T : ℝ)
    (hkl_bd : ∀ (N : ℕ+), (V N).Nonempty → ∀ t ∈ Set.Icc 0 τ,
      InformationTheory.klDiv
        (schellingLaw (V N) T α β (μ₀ N) t)
        (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε)))
    {ϕ : UnitAddTorus (Fin d) → ℝ} {M : ℝ} (hϕ : ∀ x, |ϕ x| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn
      (fun (N : ℕ+) (t : ℝ) ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
      0 atTop (Set.Icc 0 τ) := by
  let c : ℝ := 2 * δ ^ 2 / (M ^ 2 + 1)
  have hc : 0 < c := div_pos (by positivity) (by positivity)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let B : ℕ+ → ℝ := fun N ↦
    (2 * Real.log 2 / c) * (N : ℝ) ^ (-(d : ℝ)) + (2 * C / c) * (N : ℝ) ^ (-ε)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop hd_pos).comp tendsto_pnat_cast_atTop).const_mul
      (2 * Real.log 2 / c)
    have h2 := ((tendsto_rpow_neg_atTop hε).comp tendsto_pnat_cast_atTop).const_mul (2 * C / c)
    simpa [B] using h1.add h2
  have hev_large : ∀ᶠ N : ℕ+ in atTop, 2 * Real.log 2 ≤ c * (N : ℝ) ^ d := by
    have hpow_top : Tendsto (fun N : ℕ+ ↦ c * (N : ℝ) ^ d) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc
        ((tendsto_pow_atTop (NeZero.ne d)).comp tendsto_pnat_cast_atTop)
    exact hpow_top.eventually_ge_atTop (2 * Real.log 2)
  let ε' : ℝ := min ε_m (schellingPhaseLeft β)
  have hord := schellingPhase_strict_order hβ
  have hε' : 0 < ε' := lt_min hu₀_margin.1 hord.1
  have hε'_half : ε' < 1 / 2 := (min_le_right _ _).trans_lt (hord.2.1.trans hord.2.2.1)
  have hpt_bd : ∀ᶠ N : ℕ+ in atTop, ∀ t ∈ Set.Icc 0 τ,
      (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|} ≤
        B N := by
    filter_upwards [hV_ne, hev_large] with N hVN hlarge t ht
    have _ : IsProbabilityMeasure (schellingLaw (V N) T α β (μ₀ N) t) :=
      isProbabilityMeasure_schellingLaw (V N) T hα.le hβ.le ht.1
    have hu₀_Icc : ∀ i, u₀ N i ∈ Set.Icc ε' (1 - ε') := fun i ↦
      ⟨(min_le_left _ _).trans (hu₀_margin.2 N i).1,
       (hu₀_margin.2 N i).2.trans (sub_le_sub_left (min_le_left _ _) 1)⟩
    have hu_icc : ∀ i, schellingDiscreteSol (V N) T α β (u₀ N) t i ∈ Set.Icc ε' (1 - ε') :=
      fun i ↦ schellingDiscreteSol_mem_Icc hVN T hα.le hβ hε'.le (min_le_right _ _) hu₀_Icc ht.1 i
    have hu_01 : ∀ i, schellingDiscreteSol (V N) T α β (u₀ N) t i ∈ Set.Icc 0 1 := fun i ↦
      ⟨hε'.le.trans (hu_icc i).1, (hu_icc i).2.trans (by linarith)⟩
    have hkl_ne := klDiv_schellingLaw_ne_top hVN T hα.le hβ hε' (min_le_right _ _) (μ₀ N)
      hu₀_Icc ht.1
    let r : ℝ := 2 * Real.exp (-c * (N : ℝ) ^ d)
    have hr_pos : 0 < r := by positivity
    have hconc : (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t)).real
        {η | δ < |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V N) T α β (u₀ N) t) :
              Measure (UnitAddTorus (Fin d))))|} ≤ r := by
      refine (bernoulliProdProfile_empMeasure_sub_gt_le hu_01 hϕ hδ.le).trans_eq ?_
      dsimp [r, c]; congr 2; ring
    have hm_set : MeasurableSet {η : (Fin d → ZMod N) → Bool | δ <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|} :=
      MeasurableSet.of_discrete
    have hbkl := measureReal_le_of_measureReal_le hm_set hkl_ne hr_pos hconc
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.2
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
    have hlog_lb : (c / 2) * (N : ℝ) ^ d ≤ Real.log (1 + 1 / r) := by
      have hexp_le : Real.exp ((c / 2) * (N : ℝ) ^ d) ≤ 1 + 1 / r := by
        have h1 : Real.exp ((c / 2) * (N : ℝ) ^ d + Real.log 2) ≤ Real.exp (c * (N : ℝ) ^ d) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add, Real.exp_log zero_lt_two] at h1
        have h2 : Real.exp ((c / 2) * (N : ℝ) ^ d) ≤ 1 / r := by
          dsimp [r]
          rw [one_div, mul_inv, neg_mul, Real.exp_neg, inv_inv]
          linarith
        linarith
      exact (Real.log_exp ((c / 2) * (N : ℝ) ^ d)).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) hexp_le)
    have hkl_toReal : (InformationTheory.klDiv
        (schellingLaw (V N) T α β (μ₀ N) t)
        (bernoulliProdProfile (schellingDiscreteSol (V N) T α β (u₀ N) t))).toReal ≤
        C * (N : ℝ) ^ ((d : ℝ) - ε) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_bd N hVN t ht)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hden_pos : 0 < (c / 2) * (N : ℝ) ^ d := by positivity
    refine hbkl.trans ((div_le_div_of_nonneg_left
      (add_nonneg (Real.log_nonneg one_le_two) ENNReal.toReal_nonneg) hden_pos hlog_lb).trans ?_)
    refine (div_le_div_of_nonneg_right (add_le_add_right hkl_toReal (Real.log 2))
      hden_pos.le).trans_eq ?_
    dsimp [B]
    rw [add_div, ← Real.rpow_natCast (N : ℝ) d]
    have hp1 : ((N : ℝ) ^ (d : ℝ))⁻¹ = (N : ℝ) ^ (-(d : ℝ)) := (Real.rpow_neg hN_pos.le _).symm
    have hp2 : (N : ℝ) ^ ((d : ℝ) - ε) / (N : ℝ) ^ (d : ℝ) = (N : ℝ) ^ (-ε) := by
      rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have halg1 : Real.log 2 / (c / 2 * (N : ℝ) ^ (d : ℝ)) =
        (2 * Real.log 2 / c) * ((N : ℝ) ^ (d : ℝ))⁻¹ := by
      field_simp [hc.ne', (Real.rpow_pos_of_pos hN_pos (d : ℝ)).ne']
    have halg2 : C * (N : ℝ) ^ ((d : ℝ) - ε) / (c / 2 * (N : ℝ) ^ (d : ℝ)) =
        (2 * C / c) * ((N : ℝ) ^ ((d : ℝ) - ε) / (N : ℝ) ^ (d : ℝ)) := by
      field_simp [hc.ne', (Real.rpow_pos_of_pos hN_pos (d : ℝ)).ne']
    rw [halg1, halg2, hp1, hp2]
  rw [Metric.tendstoUniformlyOn_iff]
  intro η_eps hη_eps
  filter_upwards [hpt_bd, (Metric.tendsto_nhds.mp hB_lim) η_eps hη_eps] with N hN hBN t ht
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans measureReal_nonneg (hN t ht))] at hBN
  exact (hN t ht).trans_lt hBN

/-- **Empirical-measure convergence on a short horizon (general bounded test functions)**:
under `0 ∉ V N`, eventual nonemptiness of `V N`, `IsLogBoundedRadius`, `HasUniformDensityMargin`,
`HasUniformDiscreteGradBound`, and `HasSubvolumeInitEntropy`, there exists a time horizon $\tau > 0$
(independent of $T$, $\phi$, and $\delta$) such that for every bounded function
$\phi : \mathbb{T}^d \to \mathbb{R}$ and every $\delta > 0$,
$\mu_t^N(|\langle \pi^N, \phi \rangle - \langle u^N(t), \phi \rangle| > \delta) \to 0$ uniformly on
$[0, \tau]$ (and hence pointwise in both `Measure.real` and `ENNReal`). -/
theorem exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure_of_bdd
    {d : ℕ} [NeZero d] {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ τ > 0, ∀ (T : ℝ) {ϕ : UnitAddTorus (Fin d) → ℝ} {M : ℝ}, (∀ x, |ϕ x| ≤ M) →
      ∀ {δ : ℝ}, 0 < δ →
      TendstoUniformlyOn
        (fun (N : ℕ+) (t : ℝ) ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        0 atTop (Set.Icc 0 τ) ∧
      (∀ t ∈ Set.Icc 0 τ, Tendsto
        (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        atTop (𝓝 0)) ∧
      (∀ t ∈ Set.Icc 0 τ, Tendsto
        (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        atTop (𝓝 0)) := by
  obtain ⟨τ, hτ, ε, hε, C, hC, hkl_bd⟩ := exists_horizon_klDiv_schellingLaw_subvolume hα hβ h0
    hV_rad hu₀_margin hu₀_grad hinit
  refine ⟨τ, hτ, fun T {ϕ M} hϕ {δ} hδ ↦ ?_⟩
  have hunif := tendstoUniformlyOn_empMeasure_sub_discreteProfileMeasure_of_klDiv_le hα hβ hε hC.le
    hV_ne hu₀_margin T (fun N hVN t ht ↦ hkl_bd N hVN T t ht) hϕ hδ
  have hpt : ∀ t ∈ Set.Icc 0 τ, Tendsto
      (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
        |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
          (∫ x, ϕ x ∂(discreteProfileMeasure
            (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
      atTop (𝓝 0) := fun t ht ↦ hunif.tendsto_at ht
  refine ⟨hunif, hpt, fun t ht ↦ ?_⟩
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp (hpt t ht)
  rw [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [schellingLaw_def]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Uniform-in-time empirical-measure convergence for continuous test functions**: uniform
convergence on $[0, \tau]$ of the empirical-measure deviation probability for every continuous
$\phi : \mathbb{T}^d \to \mathbb{R}$ and every $\delta > 0$. -/
theorem exists_horizon_tendstoUniformlyOn_schellingEmpMeasure_sub_discreteProfileMeasure
    {d : ℕ} [NeZero d] {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ τ > 0, ∀ (T : ℝ) {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
      ∀ {δ : ℝ}, 0 < δ →
      TendstoUniformlyOn
        (fun (N : ℕ+) (t : ℝ) ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        0 atTop (Set.Icc 0 τ) := by
  obtain ⟨τ, hτ, hbdd⟩ :=
    exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure_of_bdd hα hβ h0 hV_ne
      hV_rad hu₀_margin hu₀_grad hinit
  refine ⟨τ, hτ, fun T {ϕ} hϕ {δ} hδ ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_range hϕ.abs).bddAbove
  exact (hbdd T (fun x ↦ hM (Set.mem_range_self x)) hδ).1

/-- **Empirical-measure convergence for continuous test functions**: under the logarithmic radius,
interior density margin, discrete gradient, and sub-volume initial entropy assumptions (with
$0 \notin V_N$ and $V_N \ne \emptyset$ eventually), there exists $\tau > 0$ (independent of $T$,
$\phi$, and $\delta$) such that for every continuous $\phi : \mathbb{T}^d \to \mathbb{R}$, every
$\delta > 0$, and every $t \in [0, \tau]$,
$$
  \lim_{N \to \infty} \mu_t^N\bigl(|\langle \pi^N, \phi \rangle - \langle u^N(t), \phi \rangle|
    > \delta\bigr) = 0.
$$ -/
theorem exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure
    {d : ℕ} [NeZero d] {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ τ > 0, ∀ (T : ℝ) {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
      ∀ {δ : ℝ}, 0 < δ → ∀ t ∈ Set.Icc 0 τ,
      Tendsto
        (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        atTop (𝓝 0) := by
  obtain ⟨τ, hτ, hunif⟩ :=
    exists_horizon_tendstoUniformlyOn_schellingEmpMeasure_sub_discreteProfileMeasure hα hβ h0
      hV_ne hV_rad hu₀_margin hu₀_grad hinit
  exact ⟨τ, hτ, fun T {ϕ} hϕ {δ} hδ t ht ↦ (hunif T hϕ hδ).tendsto_at ht⟩

/-- `ENNReal`-measure formulation of empirical-measure concentration for continuous test functions
$\phi : \mathbb{T}^d \to \mathbb{R}$. -/
theorem exists_horizon_tendsto_ennreal_schellingEmpMeasure_sub_discreteProfileMeasure
    {d : ℕ} [NeZero d] {α β δ_rad ε_m C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)}
    (h0 : ∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) (hV_ne : ∀ᶠ N : ℕ+ in atTop, (V N).Nonempty)
    (hV_rad : IsLogBoundedRadius δ_rad V)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ τ > 0, ∀ (T : ℝ) {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
      ∀ {δ : ℝ}, 0 < δ → ∀ t ∈ Set.Icc 0 τ,
      Tendsto
        (fun N : ℕ+ ↦ schellingLaw (V N) T α β (μ₀ N) t {η | δ <
          |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
            (∫ x, ϕ x ∂(discreteProfileMeasure
              (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
        atTop (𝓝 0) := by
  obtain ⟨τ, hτ, hbdd⟩ :=
    exists_horizon_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure_of_bdd hα hβ h0 hV_ne
      hV_rad hu₀_margin hu₀_grad hinit
  refine ⟨τ, hτ, fun T {ϕ} hϕ {δ} hδ t ht ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_range hϕ.abs).bddAbove
  exact (hbdd T (fun x ↦ hM (Set.mem_range_self x)) hδ).2.2 t ht

/-- Fixed-horizon small-$\delta_{\mathrm{rad}}$ empirical-measure convergence: for any prescribed
$\tau > 0$, there exists $\delta_{\max} > 0$ such that whenever $\delta_{\mathrm{rad}} <
\delta_{\max}$ and `IsLogBoundedRadius δ_rad V`, empirical concentration holds across
$[0, \tau]$. -/
theorem exists_delta_tendsto_schellingEmpMeasure_sub_discreteProfileMeasure
    {d : ℕ} [NeZero d] {α β ε_m C₀ τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)} [∀ N, IsProbabilityMeasure (μ₀ N)]
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ}
    (hu₀_margin : HasUniformDensityMargin ε_m u₀)
    (hu₀_grad : HasUniformDiscreteGradBound C₀ u₀)
    (hinit : HasSubvolumeInitEntropy μ₀ u₀) :
    ∃ δ_max > 0, ∀ {δ_rad : ℝ}, δ_rad < δ_max →
      ∀ {V : ∀ N : ℕ+, Finset (Fin d → ZMod N)},
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) → (∀ᶠ N : ℕ+ in atTop, (V N).Nonempty) →
      IsLogBoundedRadius δ_rad V →
      ∀ (T : ℝ) {ϕ : UnitAddTorus (Fin d) → ℝ}, Continuous ϕ →
        ∀ {δ : ℝ}, 0 < δ → ∀ t ∈ Set.Icc 0 τ,
        Tendsto
          (fun N : ℕ+ ↦ (schellingLaw (V N) T α β (μ₀ N) t).real {η | δ <
            |(∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d)))) -
              (∫ x, ϕ x ∂(discreteProfileMeasure
                (schellingDiscreteSol (V N) T α β (u₀ N) t) : Measure (UnitAddTorus (Fin d))))|})
          atTop (𝓝 0) := by
  obtain ⟨δ_max, hδ_max, hsub⟩ := exists_delta_klDiv_schellingLaw_subvolume hα hβ hτ hu₀_margin
    hu₀_grad hinit
  refine ⟨δ_max, hδ_max, fun {δ_rad} hδ_lt {V} h0 hV_ne hV_rad T {ϕ} hϕ {δ} hδ t ht ↦ ?_⟩
  obtain ⟨ε, hε, C, hC, hkl_bd⟩ := hsub hδ_lt h0 hV_rad
  obtain ⟨M, hM⟩ := (isCompact_range hϕ.abs).bddAbove
  exact (tendstoUniformlyOn_empMeasure_sub_discreteProfileMeasure_of_klDiv_le hα hβ hε hC.le hV_ne
    hu₀_margin T (fun N hVN s hs ↦ hkl_bd N hVN T s hs)
    (fun x ↦ hM (Set.mem_range_self x)) hδ).tendsto_at ht

/-- **Joint non-vacuity witness** in every dimension $d \ge 1$: exhibits concrete neighborhoods
$V_N$, initial profiles $u_0^N$, and initial probability laws $\mu_0^N$ simultaneously satisfying
all standing hypotheses for sub-volume entropy and empirical-measure convergence (`0 ∉ V N` for
every $N \in \mathbb{N}_+$, `(V N).Nonempty` eventually as $N \to \infty$, `IsLogBoundedRadius`,
`HasUniformDensityMargin`, `HasUniformDiscreteGradBound`, and `HasSubvolumeInitEntropy`). -/
theorem exists_entropyMethod_assumptions_witness (d : ℕ) [NeZero d] :
    ∃ (V : ∀ N : ℕ+, Finset (Fin d → ZMod N))
      (μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool))
      (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ),
      (∀ N, IsProbabilityMeasure (μ₀ N)) ∧
      (∀ N : ℕ+, (0 : Fin d → ZMod N) ∉ V N) ∧
      (∀ᶠ N : ℕ+ in atTop, (V N).Nonempty) ∧
      IsLogBoundedRadius 2 V ∧
      HasUniformDensityMargin (1 / 4) u₀ ∧
      HasUniformDiscreteGradBound 1 u₀ ∧
      HasSubvolumeInitEntropy μ₀ u₀ := by
  let k₀ : Fin d := ⟨0, NeZero.pos d⟩
  let V : ∀ N : ℕ+, Finset (Fin d → ZMod N) :=
    fun N ↦ if (3 : ℕ) ≤ (N : ℕ) then {Pi.single k₀ 1} else ∅
  let u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ := fun _ _ ↦ 1 / 2
  let μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool) := fun N ↦ bernoulliProdProfile (u₀ N)
  refine ⟨V, μ₀, u₀, fun _ ↦ inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N; dsimp [V]; split_ifs with h3
    · rw [Finset.mem_singleton]
      intro heq
      have h1 := congrFun heq k₀
      simp only [Pi.zero_apply, Pi.single_eq_same] at h1
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_zero, ZMod.val_one'' (by omega : (N : ℕ) ≠ 1)] at hval
      omega
    · exact Finset.notMem_empty _
  · refine Filter.eventually_atTop.mpr ⟨⟨3, by decide⟩, fun N hN ↦ ?_⟩
    have h3 : (3 : ℕ) ≤ (N : ℕ) := hN
    simp [V, h3]
  · refine ⟨zero_lt_two, fun N ↦ ?_⟩
    dsimp [V]; split_ifs with h3
    · have hrad_le1 :
          torusBoxRadius ({Pi.single k₀ (1 : ZMod N)} : Finset (Fin d → ZMod N)) ≤ 1 := by
        rw [torusBoxRadius_singleton]
        refine Finset.sup_le fun k _ ↦ ?_
        by_cases hk : k = k₀
        · subst hk; simp only [Pi.single_eq_same]
          have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
          rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one'' (by omega : (N : ℕ) ≠ 1)]
          exact Nat.min_le_left 1 _
        · simp [Pi.single_eq_of_ne hk, ZMod.valMinAbs_zero]
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ (N : ℕ))
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact hlog2.trans (Real.log_le_log zero_lt_two h2N)
      have hrpow_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
        have hexp_le : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 (by positivity)
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
          _ ≤ Real.log (N : ℝ) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) hlog_ge (by positivity)
      calc (torusBoxRadius ({Pi.single k₀ (1 : ZMod N)} : Finset (Fin d → ZMod N)) : ℝ)
          ≤ 1 := by exact_mod_cast hrad_le1
        _ ≤ 2 * Real.log (N : ℝ) ^ (1 / (d : ℝ)) := by linarith
    · simp only [torusBoxRadius_empty, Nat.cast_zero]
      exact mul_nonneg zero_le_two
        (Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr N.2)) _)
  · exact ⟨by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · refine ⟨zero_lt_one, fun N ↦ ?_⟩; rw [discreteGradSup_const]; positivity
  · exact ⟨1 / 2, by norm_num, 0, le_rfl, fun _ ↦ by simp [μ₀]⟩

end IntermediateGoal

end Papers.arxiv_2302_09866
