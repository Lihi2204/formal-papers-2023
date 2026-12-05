module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2306_00608.Defs

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Bias–Variance Trade-Off and Chi-Squared Variance Bounds

Formalization of Section 3.1 (`sections/mutual_information.tex`, Eqs. (11)–(12)) and Appendix C.2
(`appendix/proofs.tex`, "Variance") of Federici, Ruhe, and Forré (`arXiv:2306.00608v1`).

We establish:
* The Fenchel-dual / NWJ lower bound `fenchelDualKL P R f ≤ unnormKL P R f` (`eq:kl_dual`) together
  with its exact slack identity and equality characterization `criticPartition R f = 1`.
* The exact second-moment and variance identities for exponential critics `z ↦ Real.exp (f z)` in
  terms of the critic partition function $Z_f(R)$ and Pearson $\chi^2$-divergence
  $\chi^2(R.\mathrm{tilted}\,f \Vert R)$ (Appendix C.2).
* The exponential relative-entropy lower bound
  `Real.exp (klDiv Q R).toReal - 1 ≤ (chiSqDiv Q R).toReal` and the resulting variance lower bound
  `criticPartition R f ^ 2 * (Real.exp (klDiv (criticTilt R f) R).toReal - 1) ≤
  variance (fun z ↦ Real.exp (f z)) R` (`eq:variance`).
* Specialization to constant critics (vanishing variance and $\chi^2$-divergence) and optimal
  critics $q = p$ (exponential variance growth in mutual information).

## Main declarations

* `Papers.arxiv_2306_00608.unnormKL_sub_fenchelDualKL`,
  `Papers.arxiv_2306_00608.fenchelDualKL_le_unnormKL`,
  `Papers.arxiv_2306_00608.fenchelDualKL_eq_unnormKL_iff`: Fenchel-dual / NWJ lower bound on the
  unnormalized KL objective and tightness at unit partition function (`eq:kl_dual`).
* `Papers.arxiv_2306_00608.chiSqDiv_criticTilt_ne_top`,
  `Papers.arxiv_2306_00608.integral_sq_exp_critic_eq_sq_mul_toReal_chiSqDiv_add_one`,
  `Papers.arxiv_2306_00608.variance_exp_critic_eq_sq_mul_toReal_chiSqDiv`: finiteness of
  `chiSqDiv (criticTilt R f) R` and exact variance representation $\mathrm{Var}_R[e^f] =
  Z_f(R)^2 \chi^2(q \Vert R)$ (Appendix C.2).
* `Papers.arxiv_2306_00608.exp_toReal_klDiv_sub_one_le_toReal_chiSqDiv`,
  `Papers.arxiv_2306_00608.sq_mul_exp_klDiv_sub_one_le_variance_exp_critic`: exponential KL lower
  bound on $\chi^2$-divergence and exponential variance lower bound (`eq:variance`).
* `Papers.arxiv_2306_00608.variance_exp_critic_const`,
  `Papers.arxiv_2306_00608.variance_exp_optimal_critic_ge`,
  `Papers.arxiv_2306_00608.variance_exp_optimal_critic_prod_ge`,
  `Papers.arxiv_2306_00608.hybrid_optimal_critic_variance_bound_lt_discriminative`:
  constant-critic vanishing, optimal-critic exponential variance growth in mutual information, and
  strict hybrid variance-bound reduction when $\mathrm{KL}(P \Vert R) < I(P)$.

## Source correspondence

* `sections/mutual_information.tex` (`eq:kl_dual`): `fenchelDualKL_le_unnormKL`,
  `fenchelDualKL_eq_unnormKL_iff`.
* `sections/mutual_information.tex` (`eq:variance`) and `appendix/proofs.tex` (Appendix C.2):
  `integral_sq_exp_critic_eq_sq_mul_toReal_chiSqDiv_add_one`,
  `variance_exp_critic_eq_sq_mul_toReal_chiSqDiv`, `exp_toReal_klDiv_sub_one_le_toReal_chiSqDiv`,
  `sq_mul_exp_klDiv_sub_one_le_variance_exp_critic`.
* `sections/mutual_information.tex` (Section 3.1, lines 89–93, and Section 3.3, line 114):
  `variance_exp_critic_const`, `variance_exp_optimal_critic_ge`,
  `variance_exp_optimal_critic_prod_ge`, `hybrid_optimal_critic_variance_bound_lt_discriminative`,
  `exp_klDiv_sub_one_lt_exp_mutualInfo_sub_one`.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_00608

/-! ### Fenchel-dual / NWJ lower bound (`eq:kl_dual`) -/

section FenchelDualBounds

variable {γ : Type*} [MeasurableSpace γ]

/-- Exact gap between the unnormalized KL (Donsker–Varadhan) objective and the Fenchel-dual / NWJ
objective: $\mathrm{KL}_f(P \Vert R) - (\mathbb{E}_P[f] - Z_f(R) + 1) = Z_f(R) - 1 - \log Z_f(R)$.
-/
theorem unnormKL_sub_fenchelDualKL (P R : Measure γ) (f : γ → ℝ) :
    unnormKL P R f - fenchelDualKL P R f =
      criticPartition R f - 1 - Real.log (criticPartition R f) := by
  rw [unnormKL_def, fenchelDualKL_def]
  ring

/-- **Fenchel-dual / NWJ lower bound** (`eq:kl_dual`): for a probability measure $R$ and critic $f$
with $e^f \in L^1(R)$,
$\mathbb{E}_P[f] - \mathbb{E}_R[e^f] + 1 \le \mathbb{E}_P[f] - \log \mathbb{E}_R[e^f]$. -/
theorem fenchelDualKL_le_unnormKL {P R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    fenchelDualKL P R f ≤ unnormKL P R f := by
  have hZ : 0 < criticPartition R f := criticPartition_pos hexpR
  have hlog : Real.log (criticPartition R f) ≤ criticPartition R f - 1 :=
    Real.log_le_sub_one_of_pos hZ
  rw [fenchelDualKL_def, unnormKL_def]
  linarith

/-- **Tightness characterization of `eq:kl_dual`**: for a probability measure $R$ and critic $f$
with $e^f \in L^1(R)$, the Fenchel-dual objective equals the unnormalized KL objective if and
only if the normalization constant satisfies $Z_f(R) = 1$. -/
theorem fenchelDualKL_eq_unnormKL_iff {P R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    fenchelDualKL P R f = unnormKL P R f ↔ criticPartition R f = 1 := by
  have hZ : 0 < criticPartition R f := criticPartition_pos hexpR
  rw [fenchelDualKL_def, unnormKL_def]
  refine ⟨fun heq ↦ ?_, fun hZ1 ↦ ?_⟩
  · by_contra hne
    have hexp : criticPartition R f < Real.exp (criticPartition R f - 1) := by
      linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
    have hlt : Real.log (criticPartition R f) < criticPartition R f - 1 := by
      simpa only [Real.log_exp] using Real.log_lt_log hZ hexp
    linarith
  · rw [hZ1, Real.log_one]
    ring

/-- Evaluation of `fenchelDualKL` on a constant critic $f(z) = k$ under probability measures
$P, R$: `fenchelDualKL P R (fun _ ↦ k) = k - Real.exp k + 1 ≤ 0`. -/
theorem fenchelDualKL_const (P R : Measure γ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (k : ℝ) :
    fenchelDualKL P R (fun _ ↦ k) = k - Real.exp k + 1 ∧ fenchelDualKL P R (fun _ ↦ k) ≤ 0 := by
  have heq : fenchelDualKL P R (fun _ ↦ k) = k - Real.exp k + 1 := by
    rw [fenchelDualKL_def, integral_const, probReal_univ, smul_eq_mul, one_mul,
      criticPartition_const]
  refine ⟨heq, ?_⟩
  linarith [Real.add_one_le_exp k]

/-- Subtracting $\log Z_f(R)$ normalizes the critic partition function to $1$. -/
theorem criticPartition_sub_log_criticPartition {R : Measure γ} [IsProbabilityMeasure R]
    {f : γ → ℝ} (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    criticPartition R (fun z ↦ f z - Real.log (criticPartition R f)) = 1 := by
  have hZ : 0 < criticPartition R f := criticPartition_pos hexpR
  have hsub : (fun z ↦ f z - Real.log (criticPartition R f)) =
      fun z ↦ f z + (-Real.log (criticPartition R f)) := by
    ext z
    ring
  rw [hsub, criticPartition_add_const, Real.exp_neg, Real.exp_log hZ, inv_mul_cancel₀ hZ.ne']

/-- At the normalized critic $\tilde{f}(z) = f(z) - \log Z_f(R)$, the Fenchel-dual objective
recovers the unnormalized KL objective `unnormKL P R f`. -/
theorem fenchelDualKL_sub_log_criticPartition_eq_unnormKL {P R : Measure γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] {f : γ → ℝ}
    (hfP : Integrable f P) (hexpR : Integrable (fun z ↦ Real.exp (f z)) R) :
    fenchelDualKL P R (fun z ↦ f z - Real.log (criticPartition R f)) = unnormKL P R f := by
  have hexp_sub : Integrable (fun z ↦ Real.exp (f z - Real.log (criticPartition R f))) R := by
    have hrew : (fun z ↦ Real.exp (f z - Real.log (criticPartition R f))) =
        fun z ↦ (criticPartition R f)⁻¹ * Real.exp (f z) := by
      ext z
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg,
        Real.exp_log (criticPartition_pos hexpR), mul_comm]
    rw [hrew]
    exact hexpR.const_mul _
  have hsub_add : (fun z ↦ f z - Real.log (criticPartition R f)) =
      fun z ↦ f z + (-Real.log (criticPartition R f)) := by
    ext z
    ring
  rw [(fenchelDualKL_eq_unnormKL_iff hexp_sub).mpr
    (criticPartition_sub_log_criticPartition hexpR), hsub_add, unnormKL_add_const hfP hexpR]

end FenchelDualBounds

/-! ### Exact variance representation and exponential KL lower bound (`eq:variance`, App. C.2) -/

section ChiSqAndVarianceIdentities

variable {γ : Type*} [MeasurableSpace γ]

private lemma aemeasurable_of_memLp_exp {R : Measure γ} {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    AEMeasurable f R := by
  have hlog : AEMeasurable (fun z ↦ Real.log (Real.exp (f z))) R :=
    Real.measurable_log.comp_aemeasurable hexp2.aemeasurable
  simpa only [Real.log_exp] using hlog

private lemma toReal_rnDeriv_criticTilt_ae {R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    (fun z ↦ ((criticTilt R f).rnDeriv R z).toReal) =ᵐ[R]
      fun z ↦ (criticPartition R f)⁻¹ * Real.exp (f z) := by
  have hexp1 : Integrable (fun z ↦ Real.exp (f z)) R := hexp2.integrable one_le_two
  have hZ : 0 < criticPartition R f := criticPartition_pos hexp1
  filter_upwards [rnDeriv_criticTilt_ae R (aemeasurable_of_memLp_exp hexp2)] with z hz
  rw [hz, ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) hZ.le), div_eq_inv_mul, mul_comm]

/-- When $e^f \in L^2(R)$ under a probability measure $R$, the Pearson $\chi^2$-divergence
`chiSqDiv (criticTilt R f) R` is finite. -/
theorem chiSqDiv_criticTilt_ne_top {R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    chiSqDiv (criticTilt R f) R ≠ ∞ := by
  set Z := criticPartition R f
  have hL2 : MemLp (fun z ↦ Z⁻¹ * Real.exp (f z) - 1) 2 R :=
    (hexp2.const_mul Z⁻¹).sub (memLp_const (1 : ℝ))
  have hint_sq : Integrable (fun z ↦ (Z⁻¹ * Real.exp (f z) - 1) ^ 2) R := hL2.integrable_sq
  have hae_lint :
      (fun z ↦ ENNReal.ofReal ((((criticTilt R f).rnDeriv R z).toReal - 1) ^ 2)) =ᵐ[R]
        fun z ↦ ENNReal.ofReal ((Z⁻¹ * Real.exp (f z) - 1) ^ 2) := by
    filter_upwards [toReal_rnDeriv_criticTilt_ae hexp2] with z hz
    dsimp [Z]
    rw [hz]
  rw [chiSqDiv_of_ac (criticTilt_absolutelyContinuous R f), lintegral_congr_ae hae_lint,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- When $e^f \in L^2(R)$ under a probability measure $R$, the relative entropy
`klDiv (criticTilt R f) R` is finite. -/
theorem klDiv_criticTilt_ne_top {R : Measure γ} [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    klDiv (criticTilt R f) R ≠ ∞ := by
  have := isProbabilityMeasure_criticTilt (hexp2.integrable one_le_two)
  exact ne_top_of_le_ne_top (chiSqDiv_criticTilt_ne_top hexp2)
    (klDiv_le_chiSqDiv (criticTilt R f) R)

/-- **Exact second-moment identity** (Appendix C.2, lines 15–17): for a probability measure $R$
and critic $f$ with $e^f \in L^2(R)$,
$\mathbb{E}_R[(e^f)^2] = Z_f(R)^2 (\chi^2(R.\mathrm{tilted}\,f \Vert R) + 1)$. -/
theorem integral_sq_exp_critic_eq_sq_mul_toReal_chiSqDiv_add_one {R : Measure γ}
    [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    ∫ z, Real.exp (f z) ^ 2 ∂R =
      criticPartition R f ^ 2 * ((chiSqDiv (criticTilt R f) R).toReal + 1) := by
  have hexp1 : Integrable (fun z ↦ Real.exp (f z)) R := hexp2.integrable one_le_two
  have hZ : 0 < criticPartition R f := criticPartition_pos hexp1
  have := isProbabilityMeasure_criticTilt hexp1
  have hχ : chiSqDiv (criticTilt R f) R ≠ ∞ := chiSqDiv_criticTilt_ne_top hexp2
  have hr2_ae : (fun z ↦ ((criticTilt R f).rnDeriv R z).toReal ^ 2) =ᵐ[R]
      fun z ↦ ((criticPartition R f)⁻¹) ^ 2 * Real.exp (f z) ^ 2 := by
    filter_upwards [toReal_rnDeriv_criticTilt_ae hexp2] with z hz
    rw [hz, mul_pow]
  have hid := integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one (μ := criticTilt R f) (ν := R) hχ
  rw [integral_congr_ae hr2_ae, integral_const_mul] at hid
  have hmul := congrArg (fun t : ℝ ↦ criticPartition R f ^ 2 * t) hid
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ.ne', one_pow, one_mul] at hmul
  exact hmul

/-- **Exact variance representation for exponential critics** (Eq. (12) and Appendix C.2,
lines 15–18): for a probability measure $R$ and critic $f$ with $e^f \in L^2(R)$,
$\mathrm{Var}_R[e^f] = Z_f(R)^2 \chi^2(R.\mathrm{tilted}\,f \Vert R)$. -/
theorem variance_exp_critic_eq_sq_mul_toReal_chiSqDiv {R : Measure γ}
    [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    variance (fun z ↦ Real.exp (f z)) R =
      criticPartition R f ^ 2 * (chiSqDiv (criticTilt R f) R).toReal := by
  have hexp1 : Integrable (fun z ↦ Real.exp (f z)) R := hexp2.integrable one_le_two
  have hZ : 0 < criticPartition R f := criticPartition_pos hexp1
  have := isProbabilityMeasure_criticTilt hexp1
  have hχ : chiSqDiv (criticTilt R f) R ≠ ∞ := chiSqDiv_criticTilt_ne_top hexp2
  have hvar_rn := variance_rnDeriv_eq_toReal_chiSqDiv (μ := criticTilt R f) (ν := R) hχ
  rw [variance_congr (toReal_rnDeriv_criticTilt_ae hexp2), variance_const_mul] at hvar_rn
  have hmul := congrArg (fun t : ℝ ↦ criticPartition R f ^ 2 * t) hvar_rn
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ.ne', one_pow, one_mul] at hmul
  exact hmul

/-- **Exponential relative-entropy lower bound on $\chi^2$-divergence** (Eq. (12), last step,
and Appendix C.2, line 19): for probability measures $Q, R$ with $\chi^2(Q \Vert R) < \infty$,
$e^{\mathrm{KL}(Q \Vert R)} - 1 \le \chi^2(Q \Vert R)$. -/
theorem exp_toReal_klDiv_sub_one_le_toReal_chiSqDiv {Q R : Measure γ}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (hχ : chiSqDiv Q R ≠ ∞) :
    Real.exp (klDiv Q R).toReal - 1 ≤ (chiSqDiv Q R).toReal := by
  have hlog_bound := klDiv_le_ofReal_log_one_add_toReal_chiSqDiv (μ := Q) (ν := R) hχ
  have hlog_nonneg : 0 ≤ Real.log (1 + (chiSqDiv Q R).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv Q R)])
  have htoReal : (klDiv Q R).toReal ≤ Real.log (1 + (chiSqDiv Q R).toReal) := by
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlog_bound
    rwa [ENNReal.toReal_ofReal hlog_nonneg] at hmono
  have hexp_le : Real.exp (klDiv Q R).toReal ≤ 1 + (chiSqDiv Q R).toReal := by
    calc Real.exp (klDiv Q R).toReal
        ≤ Real.exp (Real.log (1 + (chiSqDiv Q R).toReal)) := Real.exp_le_exp.mpr htoReal
      _ = 1 + (chiSqDiv Q R).toReal :=
          Real.exp_log (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv Q R)])
  linarith

/-- **Exponential variance lower bound for exponential critics** (`eq:variance`, lines 82–85):
for a probability measure $R$ and critic $f$ with $e^f \in L^2(R)$,
$Z_f(R)^2 \bigl(e^{\mathrm{KL}(R.\mathrm{tilted}\,f \Vert R)} - 1\bigr) \le \mathrm{Var}_R[e^f]$. -/
theorem sq_mul_exp_klDiv_sub_one_le_variance_exp_critic {R : Measure γ}
    [IsProbabilityMeasure R] {f : γ → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R) :
    criticPartition R f ^ 2 * (Real.exp (klDiv (criticTilt R f) R).toReal - 1) ≤
      variance (fun z ↦ Real.exp (f z)) R := by
  have := isProbabilityMeasure_criticTilt (hexp2.integrable one_le_two)
  have hχ : chiSqDiv (criticTilt R f) R ≠ ∞ := chiSqDiv_criticTilt_ne_top hexp2
  calc criticPartition R f ^ 2 * (Real.exp (klDiv (criticTilt R f) R).toReal - 1)
      ≤ criticPartition R f ^ 2 * (chiSqDiv (criticTilt R f) R).toReal :=
        mul_le_mul_of_nonneg_left (exp_toReal_klDiv_sub_one_le_toReal_chiSqDiv hχ) (sq_nonneg _)
    _ = variance (fun z ↦ Real.exp (f z)) R :=
        (variance_exp_critic_eq_sq_mul_toReal_chiSqDiv hexp2).symm

end ChiSqAndVarianceIdentities

/-! ### Constant and optimal critic regimes (Section 3.1, lines 89–93) -/

section SpecialCriticRegimes

variable {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]

/-- **Constant-critic regime** (Section 3.1, line 89): for a constant critic $f(z) = k$ under a
probability measure $R$, both $\mathrm{Var}_R[e^f]$ and $\chi^2(R.\mathrm{tilted}\,f \Vert R)$
vanish. -/
theorem variance_exp_critic_const (R : Measure γ) [IsProbabilityMeasure R] (k : ℝ) :
    variance (fun _ : γ ↦ Real.exp k) R = 0 ∧
      chiSqDiv (criticTilt R (fun _ ↦ k)) R = 0 := by
  refine ⟨?_, ?_⟩
  · rw [variance_eq_integral (by fun_prop), integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp
  · rw [criticTilt_const, chiSqDiv_self]

/-- **Optimal-critic exponential variance bound** (Section 3.1, lines 91–92): whenever the critic
$f$ is optimal in the sense that $R.\mathrm{tilted}\,f = P$, the variance of $e^f$ under $R$ is
bounded below by $Z_f(R)^2 (e^{\mathrm{KL}(P \Vert R)} - 1)$. -/
theorem variance_exp_optimal_critic_ge {P R : Measure (α × β)} [IsProbabilityMeasure R]
    {f : α × β → ℝ} (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 R)
    (hopt : criticTilt R f = P) :
    criticPartition R f ^ 2 * (Real.exp (klDiv P R).toReal - 1) ≤
      variance (fun z ↦ Real.exp (f z)) R := by
  rw [← hopt]
  exact sq_mul_exp_klDiv_sub_one_le_variance_exp_critic hexp2

/-- **Discriminative optimal-critic variance growth in mutual information** (Section 3.1,
line 93): for $R = P_X \otimes P_Y$ and an optimal critic with $(P_X \otimes P_Y).\mathrm{tilted}\,f
= P$, the variance grows exponentially with the mutual information $I(P)$:
$Z_f(P_X \otimes P_Y)^2 (e^{I(P)} - 1) \le \mathrm{Var}_{P_X \otimes P_Y}[e^f]$. -/
theorem variance_exp_optimal_critic_prod_ge {P : Measure (α × β)} [IsProbabilityMeasure P]
    {f : α × β → ℝ} (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 (P.fst.prod P.snd))
    (hopt : criticTilt (P.fst.prod P.snd) f = P) :
    criticPartition (P.fst.prod P.snd) f ^ 2 * (Real.exp (mutualInfo P).toReal - 1) ≤
      variance (fun z ↦ Real.exp (f z)) (P.fst.prod P.snd) := by
  rw [mutualInfo_def]
  exact variance_exp_optimal_critic_ge hexp2 hopt

/-- **Normalized optimal-critic exponential variance lower bound** (Section 3.1, line 93): when
$R = P_X \otimes P_Y$, $(P_X \otimes P_Y).\mathrm{tilted}\,f = P$, and $Z_f(P_X \otimes P_Y) = 1$
(corresponding to $f^* = \log(p / (p_X p_Y))$), $\mathrm{Var}_{P_X \otimes P_Y}[e^f] \ge
e^{I(P)} - 1$. -/
theorem variance_exp_optimal_critic_normalized_prod_ge {P : Measure (α × β)}
    [IsProbabilityMeasure P] {f : α × β → ℝ}
    (hexp2 : MemLp (fun z ↦ Real.exp (f z)) 2 (P.fst.prod P.snd))
    (hopt : criticTilt (P.fst.prod P.snd) f = P)
    (hZ : criticPartition (P.fst.prod P.snd) f = 1) :
    Real.exp (mutualInfo P).toReal - 1 ≤
      variance (fun z ↦ Real.exp (f z)) (P.fst.prod P.snd) := by
  have h := variance_exp_optimal_critic_prod_ge hexp2 hopt
  rwa [hZ, one_pow, one_mul] at h

/-- **Hybrid exponential variance-bound reduction (Section 3.3, line 114)**: whenever a proposal
$R$ lies strictly closer to $P$ in KL divergence than the product of marginals $P_X \otimes P_Y$,
i.e. $\mathrm{KL}(P \Vert R) < I(P) < \infty$, the exponential variance lower bound for any
equal-partition-scale ($Z \ne 0$) optimal critic is strictly smaller for $R$ than for
$P_X \otimes P_Y$. -/
theorem hybrid_optimal_critic_variance_bound_lt_discriminative {P R : Measure (α × β)}
    (hfin : mutualInfo P ≠ ∞)
    (hlt : klDiv P R < klDiv P (P.fst.prod P.snd)) {Z : ℝ} (hZ : Z ≠ 0) :
    Z ^ 2 * (Real.exp (klDiv P R).toReal - 1) <
      Z ^ 2 * (Real.exp (mutualInfo P).toReal - 1) := by
  have htop : klDiv P (P.fst.prod P.snd) ≠ ∞ := by rwa [← mutualInfo_def]
  have hreal : (klDiv P R).toReal < (mutualInfo P).toReal := by
    rw [mutualInfo_def]
    exact ENNReal.toReal_strict_mono htop hlt
  have hexp : Real.exp (klDiv P R).toReal - 1 < Real.exp (mutualInfo P).toReal - 1 := by
    linarith [Real.exp_lt_exp.mpr hreal]
  exact mul_lt_mul_of_pos_left hexp (sq_pos_of_ne_zero hZ)

/-- **Normalized hybrid vs. discriminative variance-bound reduction (Section 3.3, line 114)**:
under $\mathrm{KL}(P \Vert R) < I(P) < \infty$,
$e^{\mathrm{KL}(P \Vert R)} - 1 < e^{I(P)} - 1$. -/
theorem exp_klDiv_sub_one_lt_exp_mutualInfo_sub_one {P R : Measure (α × β)}
    (hfin : mutualInfo P ≠ ∞)
    (hlt : klDiv P R < klDiv P (P.fst.prod P.snd)) :
    Real.exp (klDiv P R).toReal - 1 < Real.exp (mutualInfo P).toReal - 1 := by
  simpa using hybrid_optimal_critic_variance_bound_lt_discriminative hfin hlt one_ne_zero

end SpecialCriticRegimes

/-! ### Non-degenerate witness on `Bool × Bool` -/

section Witnesses

private noncomputable def witnessCriticBool : Bool × Bool → ℝ :=
  fun p ↦ if p.1 = p.2 then Real.log (3 / 2) else Real.log (1 / 2)

private noncomputable def witnessProdBool : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private noncomputable instance instIsProbabilityMeasureWitnessProdBool :
    IsProbabilityMeasure witnessProdBool := by
  dsimp [witnessProdBool]
  infer_instance

private noncomputable def witnessJointBool : Measure (Bool × Bool) :=
  criticTilt witnessProdBool witnessCriticBool

private lemma witnessProdBool_singleton (p : Bool × Bool) :
    witnessProdBool {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [witnessProdBool, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma witnessProdBool_real_singleton (p : Bool × Bool) :
    witnessProdBool.real {p} = (4 : ℝ)⁻¹ := by
  rw [Measure.real, witnessProdBool_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma exp_witnessCriticBool (p : Bool × Bool) :
    Real.exp (witnessCriticBool p) = if p.1 = p.2 then 3 / 2 else 1 / 2 := by
  dsimp [witnessCriticBool]
  split_ifs
  · exact Real.exp_log (by norm_num)
  · exact Real.exp_log (by norm_num)

private lemma criticPartition_witness :
    criticPartition witnessProdBool witnessCriticBool = 1 := by
  rw [criticPartition_def, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul,
    witnessProdBool_real_singleton, exp_witnessCriticBool]
  norm_num

private lemma witnessJointBool_singleton (p : Bool × Bool) :
    witnessJointBool {p} = ENNReal.ofReal ((4 : ℝ)⁻¹ * (if p.1 = p.2 then 3 / 2 else 1 / 2)) := by
  rw [witnessJointBool, criticTilt_def,
    tilted_apply' witnessProdBool witnessCriticBool (measurableSet_singleton p),
    lintegral_singleton, ← criticPartition_def, criticPartition_witness, div_one,
    exp_witnessCriticBool, witnessProdBool_singleton,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, mul_comm]

private lemma witnessJointBool_fst : witnessJointBool.fst = uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hpre : Prod.fst ⁻¹' {b} = {(b, false), (b, true)} := by
    ext ⟨x, y⟩
    cases y <;> simp
  rw [Measure.fst_apply (measurableSet_singleton b), hpre,
    Set.insert_eq, measure_union (by simp) (measurableSet_singleton _),
    witnessJointBool_singleton, witnessJointBool_singleton, uniformBoolMeasure_singleton]
  cases b <;>
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma witnessJointBool_snd : witnessJointBool.snd = uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hpre : Prod.snd ⁻¹' {b} = {(false, b), (true, b)} := by
    ext ⟨x, y⟩
    cases x <;> simp
  rw [Measure.snd_apply (measurableSet_singleton b), hpre,
    Set.insert_eq, measure_union (by simp) (measurableSet_singleton _),
    witnessJointBool_singleton, witnessJointBool_singleton, uniformBoolMeasure_singleton]
  cases b <;>
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **Non-vacuity witness on `Bool × Bool`**: there exist a correlated joint probability measure
$P$ with strictly positive finite mutual information ($0 < I(P) < \infty$) and a normalized optimal
critic $f$ with $R = P_X \otimes P_Y$, $Z_f(R) = 1$, $R.\mathrm{tilted}\,f = P$,
$\mathrm{fenchelDualKL}(P, R, f) = \mathrm{unnormKL}(P, R, f) = I(P)$, and strictly positive
variance gap $0 < e^{I(P)} - 1 < \mathrm{Var}_R[e^f]$. -/
theorem exists_optimal_critic_bias_variance_witness :
    ∃ (P : Measure (Bool × Bool)) (f : Bool × Bool → ℝ),
      IsProbabilityMeasure P ∧
      0 < mutualInfo P ∧ mutualInfo P ≠ ∞ ∧
      Integrable f P ∧
      MemLp (fun z ↦ Real.exp (f z)) 2 (P.fst.prod P.snd) ∧
      criticPartition (P.fst.prod P.snd) f = 1 ∧
      criticTilt (P.fst.prod P.snd) f = P ∧
      fenchelDualKL P (P.fst.prod P.snd) f = unnormKL P (P.fst.prod P.snd) f ∧
      0 < Real.exp (mutualInfo P).toReal - 1 ∧
      Real.exp (mutualInfo P).toReal - 1 <
        variance (fun z ↦ Real.exp (f z)) (P.fst.prod P.snd) := by
  have hprobP : IsProbabilityMeasure witnessJointBool :=
    isProbabilityMeasure_criticTilt Integrable.of_finite
  have hprod_eq : witnessJointBool.fst.prod witnessJointBool.snd = witnessProdBool := by
    rw [witnessJointBool_fst, witnessJointBool_snd, witnessProdBool]
  have hmi_val : mutualInfo witnessJointBool =
      ENNReal.ofReal ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) := by
    rw [mutualInfo_def, hprod_eq]
    have hne : ∀ p : Bool × Bool, witnessProdBool {p} ≠ 0 := by
      intro p
      rw [witnessProdBool_singleton]
      simp
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
      witnessJointBool_singleton, witnessProdBool_singleton, measure_univ, ENNReal.toReal_one,
      add_sub_cancel_right]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
    ring_nf
  have hmi_pos_real :
      0 < (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
    have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog_neg : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h2 : (2 : ℝ) < (3 / 2 : ℝ) ^ 3 := by norm_num
    have hlog2 : Real.log 2 < 3 * Real.log (3 / 2) := by
      calc Real.log 2 < Real.log ((3 / 2 : ℝ) ^ 3) := Real.log_lt_log zero_lt_two h2
        _ = 3 * Real.log (3 / 2) := by rw [Real.log_pow]; norm_num
    linarith
  have hvar_val : variance (fun z ↦ Real.exp (witnessCriticBool z)) witnessProdBool = 1 / 4 := by
    rw [variance_eq_integral AEMeasurable.of_discrete]
    have hmean : ∫ z, Real.exp (witnessCriticBool z) ∂witnessProdBool = 1 := by
      simpa only [criticPartition_def] using criticPartition_witness
    rw [hmean, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul,
      witnessProdBool_real_singleton, exp_witnessCriticBool]
    norm_num
  have hexp_lt : Real.exp (mutualInfo witnessJointBool).toReal - 1 < 1 / 4 := by
    rw [hmi_val, ENNReal.toReal_ofReal hmi_pos_real.le]
    set x := (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)
    have h4x : (4 : ℕ) * x = Real.log (27 / 16) := by
      dsimp [x]
      have h3 : 3 * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 3) := by
        rw [Real.log_pow]
        norm_num
      have hsum : (4 : ℝ) * ((3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2)) =
          Real.log ((3 / 2 : ℝ) ^ 3) + Real.log (1 / 2) := by
        linarith
      rw [hsum, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hexp4 : Real.exp x ^ (4 : ℕ) = 27 / 16 := by
      rw [← Real.exp_nat_mul, h4x, Real.exp_log (by norm_num)]
    have hlt54 : Real.exp x < 5 / 4 := by
      by_contra hge
      push Not at hge
      have hpow4 : (5 / 4 : ℝ) ^ (4 : ℕ) ≤ Real.exp x ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hge 4
      rw [hexp4] at hpow4
      norm_num at hpow4
    linarith
  refine ⟨witnessJointBool, witnessCriticBool, hprobP, ?_, ?_, Integrable.of_finite,
    MemLp.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmi_val, ENNReal.ofReal_pos]
    exact hmi_pos_real
  · rw [hmi_val]
    exact ENNReal.ofReal_ne_top
  · rw [hprod_eq]
    exact criticPartition_witness
  · rw [hprod_eq]
    rfl
  · rw [hprod_eq]
    exact (fenchelDualKL_eq_unnormKL_iff Integrable.of_finite).mpr criticPartition_witness
  · rw [hmi_val, ENNReal.toReal_ofReal hmi_pos_real.le]
    linarith [Real.add_one_lt_exp hmi_pos_real.ne']
  · rw [hprod_eq, hvar_val]
    exact hexp_lt

end Witnesses

end Papers.arxiv_2306_00608
