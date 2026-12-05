module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Iñaki Esnaola, Gaetan
   Bisson, H. Vincent Poor, "On the Validation of Gibbs Algorithms: Training Datasets, Test
   Datasets and their Aggregation", arXiv:2306.12380 (v1), https://arxiv.org/abs/2306.12380v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12380.EmpiricalRisk

/-!
# ERM-RER Optimality, Free Energy Identity, and Sensitivity of the Gibbs Algorithm

This module formalizes Section II-C (Lemmas 2 and 3) and Section III (Definition 3 and Theorem 1)
of *On the Validation of Gibbs Algorithms: Training Datasets, Test Datasets and their Aggregation*
(`arXiv:2306.12380v1`) by Samir M. Perlaza, Iñaki Esnaola, Gaetan Bisson, and H. Vincent Poor:

1. **Radon–Nikodym characterization and unique ERM-RER optimality of the Gibbs measure**:
   - Almost-everywhere Radon–Nikodym formula
     $\frac{\mathrm{d}P^{(Q, \lambda)}_{\Theta \mid Z = z}}{\mathrm{d}Q}(\theta) =
     \exp\bigl(-K_{Q, z}(-1/\lambda) - \frac{1}{\lambda}\mathsf{L}_z(\theta)\bigr)$
     (`Papers.arxiv_2306_12380.rnDeriv_gibbsMeasure_eq`,
     `Papers.arxiv_2306_12380.toReal_rnDeriv_gibbsMeasure`).
   - Unique optimality of $P^{(Q, \lambda)}_{\Theta \mid Z = z}$ for the ERM-RER objective
     $\mathsf{R}_z(P) + \lambda D(P \Vert Q)$ over probability measures without requiring
     integrability of $\mathrm{llr}(P, Q)$ or $P \ll Q$
     (`Papers.arxiv_2306_12380.ermRerObjective_gibbsMeasure_le`,
     `Papers.arxiv_2306_12380.ermRerObjective_eq_gibbsMeasure_iff`, and global finite-prior
     versions `Papers.arxiv_2306_12380.ermRerObjective_gibbsMeasure_le_of_isFiniteMeasure`,
     `Papers.arxiv_2306_12380.ermRerObjective_eq_gibbsMeasure_iff_of_isFiniteMeasure`).
2. **Optimal ERM-RER value and automatic finiteness criteria**:
   - Exact free-energy identity
     $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) +
     \lambda D(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q) = -\lambda K_{Q, z}(-1/\lambda)$
     (`Papers.arxiv_2306_12380.expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure`).
   - Automatic finiteness of $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z})$ whenever $Q$ is
     finite (`mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure`) or
     whenever $\lambda$ lies strictly below another admissible parameter $s \in \mathcal{K}_{Q, z}$
     (`expectedEmpiricalRisk_gibbsMeasure_ne_top_of_lt_mem_admissibleRegSet`).
3. **Sensitivity of the Gibbs algorithm**:
   - Unified extended-real sensitivity $\mathsf{S}_{Q, \lambda}(z, P)$
     (`Papers.arxiv_2306_12380.sensitivity`).
   - Closed-form identity
     $\mathsf{S}_{Q, \lambda}(z, P) = \lambda \bigl(D(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q)
     + D(P \Vert P^{(Q, \lambda)}_{\Theta \mid Z = z}) - D(P \Vert Q)\bigr)$
     (`Papers.arxiv_2306_12380.sensitivity_eq_mul_boltzmannEntropy`), holding in `EReal` even
     when $\mathsf{R}_z(P) = +\infty$.

## Main declarations

- `Papers.arxiv_2306_12380.rnDeriv_gibbsMeasure_eq`,
  `Papers.arxiv_2306_12380.toReal_rnDeriv_gibbsMeasure`: Radon–Nikodym formula.
- `Papers.arxiv_2306_12380.ermRerObjective_gibbsMeasure_le`,
  `Papers.arxiv_2306_12380.ermRerObjective_eq_gibbsMeasure_iff`: unique ERM-RER optimality.
- `Papers.arxiv_2306_12380.expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure`: exact
  optimal ERM-RER value.
- `Papers.arxiv_2306_12380.sensitivity`: sensitivity $\mathsf{S}_{Q, \lambda}(z, P)$.
- `Papers.arxiv_2306_12380.sensitivity_eq_mul_boltzmannEntropy`: closed-form sensitivity formula.

## Source correspondence

- `CameraReady-ISIT2023.tex` (`arXiv:2306.12380v1`):
  - Lemma :
    `rnDeriv_gibbsMeasure_eq`, `toReal_rnDeriv_gibbsMeasure`,
    `ermRerObjective_gibbsMeasure_le`, `ermRerObjective_eq_gibbsMeasure_iff`.
  - Lemma :
    `expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure`.
  - Definition : `sensitivity`.
  - Theorem : `sensitivity_eq_mul_boltzmannEntropy`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_12380/BoundaryCounterexample.lean`
for the integrability requirement $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) < +\infty$
at the right boundary of $\mathcal{K}_{Q, z}$ for infinite $\sigma$-finite reference measures.
-/

@[expose] public section

open MeasureTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_12380

/-! ### Section II-C: Radon–Nikodym Formula, Free Energy Identity, and ERM-RER Optimality -/

section OptimalityAndFreeEnergy

variable {M X Y : Type*} [MeasurableSpace M]

/-- **Radon–Nikodym derivative of the Gibbs measure**: for $\lambda \in \mathcal{K}_{Q, z}$ and
a nonzero reference measure $Q$ with
$Q(\{\mathsf{L}_z = +\infty\}) = 0$, the Radon–Nikodym derivative of
$P^{(Q, \lambda)}_{\Theta \mid Z = z}$ with respect to $Q$ satisfies for $Q$-almost all $\theta$:
$$\frac{\mathrm{d}P^{(Q, \lambda)}_{\Theta \mid Z = z}}{\mathrm{d}Q}(\theta) =
\exp\left(-K_{Q, z}\left(-\frac{1}{\lambda}\right) - \frac{1}{\lambda}
\mathsf{L}_z(\theta)\right).$$ -/
theorem rnDeriv_gibbsMeasure_eq {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [NeZero Q]
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    (gibbsMeasure f ℓ Q z lam).rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (Real.exp (-(logPartitionFun f ℓ Q z (-(1 / lam))).toReal -
        (1 / lam) * empiricalRiskReal f ℓ z θ)) := by
  have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2
  rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hlam,
    logPartitionFun_eq_logPartition hQfin hmeas hlam, EReal.toReal_coe]
  filter_upwards [MeasureTheory.rnDeriv_gibbsMeasure_eq_exp_sub_logPartition hint] with θ hθ
  rw [hθ]
  congr 2
  ring

/-- Real-valued form of `rnDeriv_gibbsMeasure_eq`. -/
theorem toReal_rnDeriv_gibbsMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [NeZero Q]
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) :
    (fun θ ↦ ((gibbsMeasure f ℓ Q z lam).rnDeriv Q θ).toReal) =ᵐ[Q]
      fun θ ↦ Real.exp (-(logPartitionFun f ℓ Q z (-(1 / lam))).toReal -
        (1 / lam) * empiricalRiskReal f ℓ z θ) := by
  filter_upwards [rnDeriv_gibbsMeasure_eq hQfin hmeas hlam] with θ hθ
  rw [hθ, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- For a probability measure $P$ with finite expected empirical risk $\mathsf{R}_z(P) \ne +\infty$
and $P \ll Q$, the lower finiteness bound `TauCeti.boltzmannEntropy Q P ≠ ⊥` holds automatically
whenever $\lambda \in \mathcal{K}_{Q, z}$. -/
theorem boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} {P : Measure M} [IsProbabilityMeasure P] (hPQ : P ≪ Q) {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) (hRP : expectedEmpiricalRisk f ℓ z P ≠ ⊤) :
    TauCeti.boltzmannEntropy Q P ≠ ⊥ := by
  have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2
  have hLP : Integrable (empiricalRiskReal f ℓ z) P :=
    (integrable_empiricalRiskReal_iff (hPQ hQfin) (hmeas.mono_ac hPQ)).2 hRP
  exact TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hint ((hLP.const_mul (1 / lam)).neg)

/-- **Free-energy / KL gap identity for the ERM-RER objective**: for $\lambda \in
\mathcal{K}_{Q, z}$ and any probability measure $P$ on $M$ with $D(P \Vert Q) \ne -\infty$,
$$\mathsf{R}_z(P) + \lambda D(P \Vert Q) = -\lambda K_{Q, z}(-1/\lambda) +
\lambda D_{\mathrm{KL}}\!\left(P \Vert P^{(Q, \lambda)}_{\Theta \mid Z = z}\right),$$
holding in `EReal` even when $\mathsf{R}_z(P) = +\infty$, and requiring neither $P \ll Q$,
$P(\{\mathsf{L}_z = +\infty\}) = 0$, $P$-measurability of $\mathsf{L}_z$, nor integrability of
$\mathrm{llr}(P, Q)$. -/
theorem ermRerObjective_eq_neg_mul_logPartitionFun_add_klDiv {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [NeZero Q] {P : Measure M} [IsProbabilityMeasure P] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeasQ : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z) (hEntP_bot : TauCeti.boltzmannEntropy Q P ≠ ⊥) :
    ermRerObjective f ℓ Q lam z P =
      -((lam : EReal) * logPartitionFun f ℓ Q z (-(1 / lam))) +
        (lam : EReal) * (InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam) : EReal) := by
  by_cases hPQ : P ≪ Q
  · have hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0 := hPQ hQfin
    have hmeasP : AEMeasurable (empiricalRisk f ℓ z) P := hmeasQ.mono_ac hPQ
    have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
      ((mem_admissibleRegSet_iff_integrable hQfin hmeasQ).1 hlam).2
    by_cases hRP : expectedEmpiricalRisk f ℓ z P = ⊤
    · have hmul_ne_bot : (lam : EReal) * TauCeti.boltzmannEntropy Q P ≠ ⊥ :=
        (EReal.mul_ne_bot _ _).2 ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hEntP_bot,
          Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 hlam.1.le)⟩
      have hkl_top : InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam) = ⊤ := by
        by_contra hkl_ne_top
        have hGprob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) :=
          isProbabilityMeasure_gibbsMeasure hQfin hmeasQ hlam
        have : SigmaFinite Q := MeasureTheory.sigmaFinite_of_integrable_exp hint
        have hPG : P ≪ gibbsMeasure f ℓ Q z lam :=
          hPQ.trans (absolutelyContinuous_gibbsMeasure hQfin hmeasQ hlam)
        have hEntG_eq : (InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam) : EReal) =
            TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P :=
          TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by rw [measure_univ, measure_univ])
        have hEntG_top : TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P ≠ ⊤ := by
          rw [← hEntG_eq, ← EReal.coe_ennreal_toReal hkl_ne_top]
          exact EReal.coe_ne_top _
        have hEntG_bot : TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P ≠ ⊥ :=
          TauCeti.boltzmannEntropy_ne_bot
        have hllrG : Integrable (llr P (gibbsMeasure f ℓ Q z lam)) P := by
          rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPG] at hEntG_top hEntG_bot
          exact (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
            (measurable_llr P (gibbsMeasure f ℓ Q z lam)).aestronglyMeasurable).2
            ⟨hEntG_top, hEntG_bot⟩
        have hae : llr P (gibbsMeasure f ℓ Q z lam) =ᵐ[P]
            fun θ ↦ (1 / lam) * empiricalRiskReal f ℓ z θ +
              MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z) + llr P Q θ := by
          rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeasQ hlam,
            MeasureTheory.gibbsMeasure_def]
          filter_upwards [llr_tilted_right hPQ hint] with θ hθ
          rw [hθ, MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def]
          ring
        have hbound : Integrable (fun θ ↦ llr P (gibbsMeasure f ℓ Q z lam) θ -
            MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) P :=
          hllrG.sub (integrable_const _)
        have hbound_pos : ∫⁻ θ, ENNReal.ofReal (llr P (gibbsMeasure f ℓ Q z lam) θ -
            MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) ∂P ≠ ⊤ := by
          intro htop
          exact ((TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
            hbound.aestronglyMeasurable).1 hbound).1 (TauCeti.potentialEnergy_eq_top_iff.2 htop)
        have hpos_le : ∫⁻ θ, ENNReal.ofReal (llr P Q θ) ∂P ≤
            ∫⁻ θ, ENNReal.ofReal (llr P (gibbsMeasure f ℓ Q z lam) θ -
              MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with θ hθ
          apply ENNReal.ofReal_le_ofReal
          have hnn : 0 ≤ (1 / lam) * empiricalRiskReal f ℓ z θ :=
            mul_nonneg (one_div_nonneg.2 hlam.1.le) (empiricalRiskReal_nonneg f ℓ z θ)
          linarith
        have hEntP_top : TauCeti.boltzmannEntropy Q P ≠ ⊤ := by
          rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPQ, ne_eq,
            TauCeti.potentialEnergy_eq_top_iff]
          exact ne_top_of_le_ne_top hbound_pos hpos_le
        have hllrQ : Integrable (llr P Q) P := by
          rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPQ] at hEntP_top hEntP_bot
          exact (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
            (measurable_llr P Q).aestronglyMeasurable).2 ⟨hEntP_top, hEntP_bot⟩
        have hL_int : Integrable (empiricalRiskReal f ℓ z) P := by
          have hsub : Integrable (fun θ ↦ (1 / lam) * empiricalRiskReal f ℓ z θ) P := by
            have h1 : Integrable (fun θ ↦ llr P (gibbsMeasure f ℓ Q z lam) θ - llr P Q θ -
                MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) P :=
              (hllrG.sub hllrQ).sub (integrable_const _)
            refine h1.congr ?_
            filter_upwards [hae] with θ hθ
            linarith
          have h2 := hsub.const_mul lam
          refine h2.congr (ae_of_all _ fun θ ↦ ?_)
          field_simp [hlam.1.ne']
        exact ((integrable_empiricalRiskReal_iff hPfin hmeasP).1 hL_int) hRP
      rw [ermRerObjective_def, hRP, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot hmul_ne_bot,
        hkl_top, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hlam.1,
        logPartitionFun_eq_logPartition hQfin hmeasQ hlam, ← EReal.coe_mul, ← EReal.coe_neg,
        EReal.coe_add_top]
    · have hLP : Integrable (empiricalRiskReal f ℓ z) P :=
        (integrable_empiricalRiskReal_iff hPfin hmeasP).2 hRP
      have hβ : 0 < 1 / lam := one_div_pos.2 hlam.1
      rw [ermRerObjective_eq_variationalFreeEnergy Q hPfin,
        MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv hβ hint hLP,
        ← gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeasQ hlam,
        logPartitionFun_eq_logPartition hQfin hmeasQ hlam, MeasureTheory.helmholtzFreeEnergy_def,
        one_div, inv_inv]
      congr 1
      rw [← EReal.coe_mul, ← EReal.coe_neg]
      congr 1
      field_simp [hlam.1.ne']
  · have : SigmaFinite Q :=
      MeasureTheory.sigmaFinite_of_integrable_exp
        ((mem_admissibleRegSet_iff_integrable hQfin hmeasQ).1 hlam).2
    have hPG : ¬ P ≪ gibbsMeasure f ℓ Q z lam :=
      fun h ↦ hPQ (h.trans (gibbsMeasure_absolutelyContinuous f ℓ Q z lam))
    rw [ermRerObjective_def,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hPQ,
      EReal.coe_mul_top_of_pos hlam.1,
      EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _),
      InformationTheory.klDiv_of_not_ac hPG,
      EReal.coe_ennreal_top,
      EReal.coe_mul_top_of_pos hlam.1,
      logPartitionFun_eq_logPartition hQfin hmeasQ hlam,
      ← EReal.coe_mul, ← EReal.coe_neg,
      EReal.coe_add_top]

/-- **Optimal ERM-RER value of the Gibbs measure**: for $\lambda \in \mathcal{K}_{Q, z}$,
$Q(\{\mathsf{L}_z =
+\infty\}) = 0$, and $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) \ne +\infty$,
$$\mathsf{R}_z\left(P^{(Q, \lambda)}_{\Theta \mid Z = z}\right) +
\lambda D\left(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q\right) =
-\lambda K_{Q, z}\left(-\frac{1}{\lambda}\right).$$ -/
theorem expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [NeZero Q] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤) :
    (expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) : EReal) +
      (lam : EReal) * TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam) =
        -((lam : EReal) * logPartitionFun f ℓ Q z (-(1 / lam))) := by
  have : IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) :=
    isProbabilityMeasure_gibbsMeasure hQfin hmeas hlam
  have h := ermRerObjective_eq_neg_mul_logPartitionFun_add_klDiv hQfin hmeas hlam
    (boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top
      (gibbsMeasure_absolutelyContinuous _ _ _ _ _) hQfin hmeas hlam hR)
  rw [ermRerObjective_def, InformationTheory.klDiv_self, EReal.coe_ennreal_zero, mul_zero,
    add_zero] at h
  exact h

/-- When $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) \ne +\infty$, the generalized relative
entropy $D(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q)$ is finite (neither $+\infty$ nor
$-\infty$). -/
theorem boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [NeZero Q] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤) :
    TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam) ≠ ⊤ ∧
      TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam) ≠ ⊥ := by
  have h := expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure hQfin hmeas hlam hR
  rw [logPartitionFun_eq_logPartition hQfin hmeas hlam, ← EReal.coe_ennreal_toReal hR,
    ← EReal.coe_mul, ← EReal.coe_neg] at h
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · rw [htop, EReal.coe_mul_top_of_pos hlam.1, EReal.coe_add_top] at h
    exact EReal.top_ne_coe _ h
  · rw [hbot, EReal.coe_mul_bot_of_pos hlam.1, EReal.add_bot] at h
    exact EReal.bot_ne_coe _ h

/-- **Optimality of the Gibbs measure for the ERM-RER problem**: for $\lambda \in
\mathcal{K}_{Q, z}$ with finite Gibbs expected risk and any
probability measure $P$ on $M$ with $D(P \Vert Q) \ne -\infty$,
$$\mathsf{R}_z\left(P^{(Q, \lambda)}_{\Theta \mid Z = z}\right) +
\lambda D\left(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q\right) \le
\mathsf{R}_z(P) + \lambda D(P \Vert Q).$$
This holds even when $\mathsf{R}_z(P) = +\infty$, and requires neither $P \ll Q$,
$P(\{\mathsf{L}_z = +\infty\}) = 0$, $P$-measurability of $\mathsf{L}_z$, nor integrability of
$\mathrm{llr}(P, Q)$. -/
theorem ermRerObjective_gibbsMeasure_le {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {P : Measure M} [IsProbabilityMeasure P] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeasQ : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤)
    (hEntP_bot : TauCeti.boltzmannEntropy Q P ≠ ⊥) :
    ermRerObjective f ℓ Q lam z (gibbsMeasure f ℓ Q z lam) ≤ ermRerObjective f ℓ Q lam z P := by
  rw [ermRerObjective_def,
    expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure hQfin hmeasQ hlam hR,
    ermRerObjective_eq_neg_mul_logPartitionFun_add_klDiv hQfin hmeasQ hlam hEntP_bot]
  exact le_add_of_nonneg_right
    (mul_nonneg (EReal.coe_nonneg.2 hlam.1.le) (EReal.coe_ennreal_nonneg _))

/-- **Unique optimality of the Gibbs measure for the ERM-RER problem**: among all probability
measures $P$ on $M$
with $D(P \Vert Q) \ne -\infty$, the ERM-RER objective achieves its minimum if and only if
$P = P^{(Q, \lambda)}_{\Theta \mid Z = z}$, holding even when $\mathsf{R}_z(P) = +\infty$ and
requiring neither $P \ll Q$, $P(\{\mathsf{L}_z = +\infty\}) = 0$, $P$-measurability of
$\mathsf{L}_z$, nor integrability of $\mathrm{llr}(P, Q)$. -/
theorem ermRerObjective_eq_gibbsMeasure_iff {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {P : Measure M} [IsProbabilityMeasure P] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeasQ : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤)
    (hEntP_bot : TauCeti.boltzmannEntropy Q P ≠ ⊥) :
    ermRerObjective f ℓ Q lam z P = ermRerObjective f ℓ Q lam z (gibbsMeasure f ℓ Q z lam) ↔
      P = gibbsMeasure f ℓ Q z lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hG : IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) :=
    isProbabilityMeasure_gibbsMeasure hQfin hmeasQ hlam
  rw [ermRerObjective_eq_neg_mul_logPartitionFun_add_klDiv hQfin hmeasQ hlam hEntP_bot,
    ermRerObjective_def,
    expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure hQfin hmeasQ hlam hR,
    logPartitionFun_eq_logPartition hQfin hmeasQ hlam, ← EReal.coe_mul, ← EReal.coe_neg] at heq
  set c : ℝ := -(lam * MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z))
  have hkl : InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam) = 0 := by
    by_contra hne
    rcases eq_or_ne (InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam)) ⊤ with htop | hntop
    · rw [htop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hlam.1, EReal.coe_add_top] at heq
      exact EReal.top_ne_coe c heq
    · have hpos : 0 < (InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam)).toReal :=
        ENNReal.toReal_pos hne hntop
      rw [← EReal.coe_ennreal_toReal hntop, ← EReal.coe_mul, ← EReal.coe_add] at heq
      have heq' : c + lam * (InformationTheory.klDiv P (gibbsMeasure f ℓ Q z lam)).toReal = c :=
        EReal.coe_eq_coe_iff.1 heq
      linarith [mul_pos hlam.1 hpos]
  exact (InformationTheory.klDiv_eq_zero_iff).1 hkl

/-- On any finite nonzero reference measure $Q$ with $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and
$Q$-a.e. measurable $\mathsf{L}_z$, every $\lambda > 0$ belongs to $\mathcal{K}_{Q, z}$ and the
Gibbs expected empirical risk $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z})$ is finite. -/
theorem mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ admissibleRegSet f ℓ Q z ∧
      expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤ := by
  have hmeasR : AEMeasurable (empiricalRiskReal f ℓ z) Q := hmeas.ennreal_toReal
  have hexp_int : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q := by
    refine (integrable_const (1 : ℝ)).mono'
      ((hmeasR.const_mul (1 / lam)).neg.exp).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (one_div_nonneg.2 hlam.le) (empiricalRiskReal_nonneg f ℓ z θ))
  have hadm : lam ∈ admissibleRegSet f ℓ Q z :=
    (mem_admissibleRegSet_iff_integrable hQfin hmeas).2 ⟨hlam, hexp_int⟩
  refine ⟨hadm, ?_⟩
  have hac := gibbsMeasure_absolutelyContinuous f ℓ Q z lam
  rw [← integrable_empiricalRiskReal_iff (hac hQfin) (hmeas.mono_ac hac),
    gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hadm,
    MeasureTheory.integrable_gibbsMeasure_iff hexp_int]
  refine (integrable_const lam).mono'
    (((hmeasR.const_mul (1 / lam)).neg.exp).mul hmeasR).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  have hL0 : 0 ≤ empiricalRiskReal f ℓ z θ := empiricalRiskReal_nonneg f ℓ z θ
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hL0)]
  have hu : (1 / lam) * empiricalRiskReal f ℓ z θ ≤
      Real.exp ((1 / lam) * empiricalRiskReal f ℓ z θ) :=
    (add_one_le_exp _).trans' (le_add_of_nonneg_right zero_le_one)
  have hmul := mul_le_mul_of_nonneg_left hu
    (Real.exp_pos (-((1 / lam) * empiricalRiskReal f ℓ z θ))).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← mul_assoc] at hmul
  have hmul' := mul_le_mul_of_nonneg_left hmul hlam.le
  rw [mul_one, ← mul_assoc, ← mul_assoc, mul_comm lam (Real.exp _), mul_assoc (Real.exp _),
    mul_one_div_cancel hlam.ne', mul_one] at hmul'
  exact hmul'

/-- **Interior-admissibility finiteness criterion**: for any nonzero reference measure $Q$
(possibly infinite $\sigma$-finite) with $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and $Q$-a.e.
measurable $\mathsf{L}_z$, if $0 < \lambda < s$ and $s \in \mathcal{K}_{Q, z}$, then
$\lambda \in \mathcal{K}_{Q, z}$ and $\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) \ne
+\infty$. -/
theorem expectedEmpiricalRisk_gibbsMeasure_ne_top_of_lt_mem_admissibleRegSet {f : M → X → Y}
    {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} [NeZero Q] {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam s : ℝ} (hlam : 0 < lam) (hlt : lam < s)
    (hs : s ∈ admissibleRegSet f ℓ Q z) :
    lam ∈ admissibleRegSet f ℓ Q z ∧
      expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤ := by
  have hmeasR : AEMeasurable (empiricalRiskReal f ℓ z) Q := hmeas.ennreal_toReal
  have hs_int : Integrable (fun θ ↦ Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hs).2
  have hδ : 0 < 1 / lam - 1 / s := sub_pos.2 (one_div_lt_one_div_of_lt hlam hlt)
  have hexp_int : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q := by
    refine hs_int.mono' ((hmeasR.const_mul (1 / lam)).neg.exp).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hL0 : 0 ≤ empiricalRiskReal f ℓ z θ := empiricalRiskReal_nonneg f ℓ z θ
    have hle : (1 / s) * empiricalRiskReal f ℓ z θ ≤ (1 / lam) * empiricalRiskReal f ℓ z θ :=
      mul_le_mul_of_nonneg_right (one_div_lt_one_div_of_lt hlam hlt).le hL0
    linarith
  have hadm : lam ∈ admissibleRegSet f ℓ Q z :=
    (mem_admissibleRegSet_iff_integrable hQfin hmeas).2 ⟨hlam, hexp_int⟩
  refine ⟨hadm, ?_⟩
  have hac := gibbsMeasure_absolutelyContinuous f ℓ Q z lam
  rw [← integrable_empiricalRiskReal_iff (hac hQfin) (hmeas.mono_ac hac),
    gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hadm,
    MeasureTheory.integrable_gibbsMeasure_iff hexp_int]
  refine (hs_int.const_mul (1 / (1 / lam - 1 / s))).mono'
    (((hmeasR.const_mul (1 / lam)).neg.exp).mul hmeasR).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  have hL0 : 0 ≤ empiricalRiskReal f ℓ z θ := empiricalRiskReal_nonneg f ℓ z θ
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hL0)]
  have hu : (1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ ≤
      Real.exp ((1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ) :=
    (add_one_le_exp _).trans' (le_add_of_nonneg_right zero_le_one)
  have hstep : Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) *
      ((1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ) ≤
      Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ)) := by
    calc Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) *
          ((1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ)
        ≤ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) *
            Real.exp ((1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ) :=
          mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hmul := mul_le_mul_of_nonneg_left hstep (one_div_pos.2 hδ).le
  have hinv : (1 / (1 / lam - 1 / s)) * (1 / lam - 1 / s) = 1 := one_div_mul_cancel hδ.ne'
  calc Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) * empiricalRiskReal f ℓ z θ
      = (1 / (1 / lam - 1 / s) * (1 / lam - 1 / s)) *
          (Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) *
            empiricalRiskReal f ℓ z θ) := by rw [hinv, one_mul]
    _ = (1 / (1 / lam - 1 / s)) * (Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ)) *
          ((1 / lam - 1 / s) * empiricalRiskReal f ℓ z θ)) := by ring
    _ ≤ (1 / (1 / lam - 1 / s)) * Real.exp (-((1 / s) * empiricalRiskReal f ℓ z θ)) := hmul

/-- **Unrestricted ERM-RER optimality on finite reference measures**: when $Q$ is finite and
nonzero with $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and $Q$-a.e. measurable $\mathsf{L}_z$, for every
$\lambda > 0$, the Gibbs measure $P^{(Q, \lambda)}_{\Theta \mid Z = z}$ minimizes the ERM-RER
objective over **all** probability measures $P$ on $M$, with zero integrability or absolute
continuity hypotheses on $P$. -/
theorem ermRerObjective_gibbsMeasure_le_of_isFiniteMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q] {P : Measure M} [IsProbabilityMeasure P]
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ} (hlam : 0 < lam) :
    ermRerObjective f ℓ Q lam z (gibbsMeasure f ℓ Q z lam) ≤ ermRerObjective f ℓ Q lam z P := by
  obtain ⟨hadm, hR⟩ :=
    mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin hmeas hlam
  exact ermRerObjective_gibbsMeasure_le hQfin hmeas hadm hR TauCeti.boltzmannEntropy_ne_bot

/-- **Unrestricted ERM-RER uniqueness on finite reference measures**: when $Q$ is finite and
nonzero with $Q(\{\mathsf{L}_z = +\infty\}) = 0$ and $Q$-a.e. measurable $\mathsf{L}_z$, for every
$\lambda > 0$ and every probability measure $P$ on $M$, the ERM-RER objective achieves its minimum
if and only if $P = P^{(Q, \lambda)}_{\Theta \mid Z = z}$. -/
theorem ermRerObjective_eq_gibbsMeasure_iff_of_isFiniteMeasure {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞}
    {Q : Measure M} [IsFiniteMeasure Q] [NeZero Q] {P : Measure M} [IsProbabilityMeasure P]
    {z : List (X × Y)} (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ} (hlam : 0 < lam) :
    ermRerObjective f ℓ Q lam z P = ermRerObjective f ℓ Q lam z (gibbsMeasure f ℓ Q z lam) ↔
      P = gibbsMeasure f ℓ Q z lam := by
  obtain ⟨hadm, hR⟩ :=
    mem_admissibleRegSet_and_expectedEmpiricalRisk_ne_top_of_isFiniteMeasure hQfin hmeas hlam
  exact ermRerObjective_eq_gibbsMeasure_iff hQfin hmeas hadm hR TauCeti.boltzmannEntropy_ne_bot

end OptimalityAndFreeEnergy

/-! ### Section III: Sensitivity of the ERM-RER Solution -/

section Sensitivity

variable {M X Y : Type*} [MeasurableSpace M]

/-- The **sensitivity** $\mathsf{S}_{Q, \lambda}(z, P)$, equal to
$\mathsf{R}_z(P) - \mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z})$ when
$\lambda \in \mathcal{K}_{Q, z}$ and $+\infty$ otherwise. -/
noncomputable def sensitivity (f : M → X → Y) (ℓ : Y → Y → ℝ≥0∞) (Q : Measure M) (lam : ℝ)
    (z : List (X × Y)) (P : Measure M) : EReal := by
  classical
  exact if lam ∈ admissibleRegSet f ℓ Q z then
    (expectedEmpiricalRisk f ℓ z P : EReal) -
      (expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) : EReal)
  else ⊤

/-- When $\lambda \in \mathcal{K}_{Q, z}$, `sensitivity` evaluates to
$\mathsf{R}_z(P) - \mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z})$. -/
@[simp]
lemma sensitivity_of_mem {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} {lam : ℝ}
    {z : List (X × Y)} (hlam : lam ∈ admissibleRegSet f ℓ Q z) (P : Measure M) :
    sensitivity f ℓ Q lam z P =
      (expectedEmpiricalRisk f ℓ z P : EReal) -
        (expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) : EReal) := by
  unfold sensitivity
  exact ite_eq_left hlam

/-- When $\lambda \notin \mathcal{K}_{Q, z}$, `sensitivity` evaluates to $+\infty$. -/
@[simp]
lemma sensitivity_of_notMem {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} {lam : ℝ}
    {z : List (X × Y)} (hlam : lam ∉ admissibleRegSet f ℓ Q z) (P : Measure M) :
    sensitivity f ℓ Q lam z P = ⊤ := by
  unfold sensitivity
  exact ite_eq_right hlam

/-- For $\lambda \in \mathcal{K}_{Q, z}$ with finite Gibbs expected risk, the sensitivity of the
Gibbs measure with respect to itself is zero. -/
lemma sensitivity_self {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M} {lam : ℝ}
    {z : List (X × Y)} (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤) :
    sensitivity f ℓ Q lam z (gibbsMeasure f ℓ Q z lam) = 0 := by
  rw [sensitivity_of_mem hlam, ← EReal.coe_ennreal_toReal hR, ← EReal.coe_sub, sub_self,
    EReal.coe_zero]

/-- **Change-of-reference relative entropy identity** (step `\eqref{EqTheProofBroadCast1}` in the
proof of Theorem 1): for $\lambda \in \mathcal{K}_{Q, z}$, $Q(\{\mathsf{L}_z = +\infty\}) = 0$,
and a probability measure $P \ll Q$ with finite relative entropy $D(P \Vert Q)$,
$$D\left(P \Vert P^{(Q, \lambda)}_{\Theta \mid Z = z}\right) =
K_{Q, z}\left(-\frac{1}{\lambda}\right) + \frac{1}{\lambda} \mathsf{R}_z(P) + D(P \Vert Q)$$
in `EReal`, holding even when $\mathsf{R}_z(P) = +\infty$. -/
theorem boltzmannEntropy_gibbsMeasure_right {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {P : Measure M} [IsProbabilityMeasure P] (hPQ : P ≪ Q) {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hEnt_top : TauCeti.boltzmannEntropy Q P ≠ ⊤)
    (hEnt_bot : TauCeti.boltzmannEntropy Q P ≠ ⊥) :
    TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P =
      logPartitionFun f ℓ Q z (-(1 / lam)) +
        ((1 / lam : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z P : EReal) +
        TauCeti.boltzmannEntropy Q P := by
  have hint : Integrable (fun θ ↦ Real.exp (-((1 / lam) * empiricalRiskReal f ℓ z θ))) Q :=
    ((mem_admissibleRegSet_iff_integrable hQfin hmeas).1 hlam).2
  have hGprob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) :=
    isProbabilityMeasure_gibbsMeasure hQfin hmeas hlam
  have hPfin : P {θ | empiricalRisk f ℓ z θ = ⊤} = 0 := hPQ hQfin
  have hmeasP : AEMeasurable (empiricalRisk f ℓ z) P := hmeas.mono_ac hPQ
  have hK : logPartitionFun f ℓ Q z (-(1 / lam)) =
      (MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z) : EReal) :=
    logPartitionFun_eq_logPartition hQfin hmeas hlam
  by_cases hRP : expectedEmpiricalRisk f ℓ z P = ⊤
  · have hRHS : logPartitionFun f ℓ Q z (-(1 / lam)) +
        ((1 / lam : ℝ) : EReal) * (expectedEmpiricalRisk f ℓ z P : EReal) +
        TauCeti.boltzmannEntropy Q P = ⊤ := by
      rw [hK, hRP, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (one_div_pos.2 hlam.1),
        EReal.coe_add_top, EReal.top_add_of_ne_bot hEnt_bot]
    rw [hRHS]
    by_contra hne_top
    have : SigmaFinite Q := MeasureTheory.sigmaFinite_of_integrable_exp hint
    have hPG : P ≪ gibbsMeasure f ℓ Q z lam :=
      hPQ.trans (absolutelyContinuous_gibbsMeasure hQfin hmeas hlam)
    have hllrQ : Integrable (llr P Q) P := by
      rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPQ] at hEnt_top hEnt_bot
      exact (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
        (measurable_llr P Q).aestronglyMeasurable).2 ⟨hEnt_top, hEnt_bot⟩
    have hllrG : Integrable (llr P (gibbsMeasure f ℓ Q z lam)) P := by
      have hne_bot : TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P ≠ ⊥ :=
        TauCeti.boltzmannEntropy_ne_bot
      rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hPG] at hne_top hne_bot
      exact (TauCeti.integrable_iff_potentialEnergy_ne_top_and_ne_bot
        (measurable_llr P (gibbsMeasure f ℓ Q z lam)).aestronglyMeasurable).2 ⟨hne_top, hne_bot⟩
    have hae : llr P (gibbsMeasure f ℓ Q z lam) =ᵐ[P]
        fun θ ↦ (1 / lam) * empiricalRiskReal f ℓ z θ +
          MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z) + llr P Q θ := by
      rw [gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hlam,
        MeasureTheory.gibbsMeasure_def]
      filter_upwards [llr_tilted_right hPQ hint] with θ hθ
      rw [hθ, MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def]
      ring
    have hL_int : Integrable (empiricalRiskReal f ℓ z) P := by
      have hsub : Integrable (fun θ ↦ (1 / lam) * empiricalRiskReal f ℓ z θ) P := by
        have h1 : Integrable (fun θ ↦ llr P (gibbsMeasure f ℓ Q z lam) θ - llr P Q θ -
            MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) P :=
          (hllrG.sub hllrQ).sub (integrable_const _)
        refine h1.congr ?_
        filter_upwards [hae] with θ hθ
        linarith
      have h2 := hsub.const_mul lam
      refine h2.congr (ae_of_all _ fun θ ↦ ?_)
      field_simp [hlam.1.ne']
    exact ((integrable_empiricalRiskReal_iff hPfin hmeasP).1 hL_int) hRP
  · have hLP : Integrable (empiricalRiskReal f ℓ z) P :=
      (integrable_empiricalRiskReal_iff hPfin hmeasP).2 hRP
    have hfμ : Integrable (fun θ ↦ -((1 / lam) * empiricalRiskReal f ℓ z θ)) P :=
      (hLP.const_mul (1 / lam)).neg
    have htilted := TauCeti.boltzmannEntropy_tilted hint hfμ
    rw [← MeasureTheory.gibbsMeasure_def,
      ← gibbsMeasure_eq_paperLib_gibbsMeasure hQfin hmeas hlam,
      integral_neg, integral_const_mul, integral_empiricalRiskReal_eq_toReal hPfin hmeasP,
      probReal_univ, one_mul, ← MeasureTheory.gibbsPartition_def, ← MeasureTheory.logPartition_def,
      ← hK] at htilted
    have hRcoe : ((expectedEmpiricalRisk f ℓ z P).toReal : EReal) =
        (expectedEmpiricalRisk f ℓ z P : EReal) :=
      EReal.coe_ennreal_toReal hRP
    have hS : TauCeti.boltzmannEntropy Q P = ((TauCeti.boltzmannEntropy Q P).toReal : EReal) :=
      (EReal.coe_toReal hEnt_top hEnt_bot).symm
    rw [htilted, hS, hK, ← hRcoe]
    norm_cast
    ring

/-- **Exact closed-form expression for the sensitivity of the Gibbs algorithm**: given a nonzero
reference measure $Q$ with
$Q(\{\mathsf{L}_z = +\infty\}) = 0$, a probability measure $P \ll Q$ with
$D(P \Vert Q) \ne +\infty$, and $\lambda \in \mathcal{K}_{Q, z}$ with finite Gibbs expected risk
$\mathsf{R}_z(P^{(Q, \lambda)}_{\Theta \mid Z = z}) \ne +\infty$,
$$\mathsf{S}_{Q, \lambda}(z, P) = \lambda \Bigl(
D\left(P^{(Q, \lambda)}_{\Theta \mid Z = z} \Vert Q\right) +
D\left(P \Vert P^{(Q, \lambda)}_{\Theta \mid Z = z}\right) - D(P \Vert Q) \Bigr)$$
in `EReal`, holding even when $\mathsf{R}_z(P) = +\infty$ or $D(P \Vert Q) = -\infty$. -/
theorem sensitivity_eq_mul_boltzmannEntropy {f : M → X → Y} {ℓ : Y → Y → ℝ≥0∞} {Q : Measure M}
    [NeZero Q] {P : Measure M} [IsProbabilityMeasure P] (hPQ : P ≪ Q) {z : List (X × Y)}
    (hQfin : Q {θ | empiricalRisk f ℓ z θ = ⊤} = 0)
    (hmeas : AEMeasurable (empiricalRisk f ℓ z) Q) {lam : ℝ}
    (hlam : lam ∈ admissibleRegSet f ℓ Q z)
    (hR_gibbs : expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam) ≠ ⊤)
    (hEnt_top : TauCeti.boltzmannEntropy Q P ≠ ⊤) :
    sensitivity f ℓ Q lam z P =
      (lam : EReal) * (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam) +
        TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P -
        TauCeti.boltzmannEntropy Q P) := by
  have ⟨hEG_top, hEG_bot⟩ :=
    boltzmannEntropy_gibbsMeasure_ne_top_and_ne_bot hQfin hmeas hlam hR_gibbs
  by_cases hEnt_bot : TauCeti.boltzmannEntropy Q P = ⊥
  · have hRP : expectedEmpiricalRisk f ℓ z P = ⊤ := by
      by_contra hne
      exact boltzmannEntropy_ne_bot_of_expectedEmpiricalRisk_ne_top hPQ hQfin hmeas hlam hne
        hEnt_bot
    have hGprob : IsProbabilityMeasure (gibbsMeasure f ℓ Q z lam) :=
      isProbabilityMeasure_gibbsMeasure hQfin hmeas hlam
    have hsum_ne_bot : TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam) +
        TauCeti.boltzmannEntropy (gibbsMeasure f ℓ Q z lam) P ≠ ⊥ := fun h ↦
      (EReal.add_eq_bot_iff.1 h).elim hEG_bot TauCeti.boltzmannEntropy_ne_bot
    rw [sensitivity_of_mem hlam, hRP, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR_gibbs,
      EReal.top_sub_coe, hEnt_bot, EReal.sub_bot hsum_ne_bot, EReal.coe_mul_top_of_pos hlam.1]
  · have h1 := boltzmannEntropy_gibbsMeasure_right hPQ hQfin hmeas hlam hEnt_top hEnt_bot
    have h2 := expectedEmpiricalRisk_add_mul_boltzmannEntropy_gibbsMeasure hQfin hmeas hlam hR_gibbs
    have hK : logPartitionFun f ℓ Q z (-(1 / lam)) =
        (MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z) : EReal) :=
      logPartitionFun_eq_logPartition hQfin hmeas hlam
    rw [sensitivity_of_mem hlam, h1]
    by_cases hRP : expectedEmpiricalRisk f ℓ z P = ⊤
    · rw [hRP, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hR_gibbs, EReal.top_sub_coe,
        hK, EReal.coe_mul_top_of_pos (one_div_pos.2 hlam.1), EReal.coe_add_top,
        EReal.top_add_of_ne_bot hEnt_bot,
        ← EReal.coe_toReal hEG_top hEG_bot, EReal.coe_add_top,
        ← EReal.coe_toReal hEnt_top hEnt_bot, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos hlam.1]
    · rw [hK, ← EReal.coe_ennreal_toReal hR_gibbs, ← EReal.coe_toReal hEG_top hEG_bot] at h2
      have h2' : (expectedEmpiricalRisk f ℓ z (gibbsMeasure f ℓ Q z lam)).toReal +
          lam * (TauCeti.boltzmannEntropy Q (gibbsMeasure f ℓ Q z lam)).toReal =
          -(lam * MeasureTheory.logPartition Q (1 / lam) (empiricalRiskReal f ℓ z)) := by
        exact_mod_cast h2
      rw [hK, ← EReal.coe_ennreal_toReal hRP, ← EReal.coe_ennreal_toReal hR_gibbs,
        ← EReal.coe_toReal hEG_top hEG_bot, ← EReal.coe_toReal hEnt_top hEnt_bot]
      norm_cast
      have hne : lam ≠ 0 := hlam.1.ne'
      linear_combination -h2' +
        (expectedEmpiricalRisk f ℓ z P).toReal * (mul_one_div_cancel hne).symm

end Sensitivity

end Papers.arxiv_2306_12380
