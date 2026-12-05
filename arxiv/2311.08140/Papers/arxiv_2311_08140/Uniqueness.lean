module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski, "On
   the existence of extreme coherent distributions with no atoms", arXiv:2311.08140,
   https://arxiv.org/abs/2311.08140. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2311_08140.Coherent
public import Papers.arxiv_2311_08140.Construction

/-!
# Coherent Representation, Jordan Dominance, and Uniqueness for Tent Distributions

Coherence of the non-atomic tent distribution $m_r = \mu_r + \nu_r$ on $[0, 1]^2$ for $r \in (0, 1)$
and uniqueness of its coherent representation $(\mu_r, \nu_r) \in \mathcal{R}$ via Jordan
decomposition and ergodicity of the rescaled tent map $t_r$:

1. Membership $(\mu_r, \nu_r) \in \mathcal{R}$
   (`ProbabilityTheory.coherentTentRep_mem_coherentRepSet`), the coherent representation property
   `IsCoherentRep (coherentTentMeasure r hr) (diagCoherentPart r hr) (tentCoherentPart r hr)`
   (`ProbabilityTheory.isCoherentRep_coherentTentMeasure`), and membership
   $m_r \in \mathcal{C}$ (`ProbabilityTheory.coherentTentMeasure_mem_coherentDistributions`).
2. Marginal determination for any coherent representation $(\tilde{\mu}, \tilde{\nu})$ of $m_r$
   (`ProbabilityTheory.coherentTentRep_marginals_eq`), equality of marginals of the Jordan parts
   $\delta_+, \delta_-$ of $\delta = \tilde{\nu} - \nu$ whenever $\tilde{\nu}$ and $\nu$ share
   marginals (`ProbabilityTheory.jordanPosPart_sub_marginals_eq`), and general Jordan dominance
   $\delta_- \le \nu$, $\delta_+ \le \mu$ whenever $\mu + \nu = \tilde{\mu} + \tilde{\nu}$
   (`ProbabilityTheory.jordanNegPart_sub_le_and_jordanPosPart_sub_le`, specialized to $m_r$ in
   `ProbabilityTheory.jordanParts_coherentTentRep_le`).
3. Support inclusions $\mathrm{supp}(\delta_-) \subseteq \Gamma_r$ and
   $\mathrm{supp}(\delta_+) \subseteq \Delta_r$, four-way marginal coincidence
   $\delta_-^x = \delta_+^x = \delta_+^y = \delta_-^y$, probability normalization and
   $t_r$-invariance of the normalized negative-part marginal $\alpha_- \cdot \delta_-^x$ when
   $\delta_- \ne 0$, the ergodic uniform-marginal domination contradiction, and uniqueness of the
   coherent representation $(\mu_r, \nu_r)$ of $m_r$
   (`ProbabilityTheory.eq_of_isCoherentRep_coherentTentMeasure`,
   `ProbabilityTheory.isUniqueCoherentRep_coherentTentMeasure`).

## Main declarations

- `ProbabilityTheory.coherentTentRep_mem_coherentRepSet`,
  `ProbabilityTheory.isCoherentRep_coherentTentMeasure`,
  `ProbabilityTheory.coherentTentMeasure_mem_coherentDistributions`
- `ProbabilityTheory.isFiniteMeasure_of_isCoherentRep_coherentTentMeasure`,
  `ProbabilityTheory.coherentTentRep_marginals_eq`
- `ProbabilityTheory.jordanPosPart_sub_fst_eq_negPart_fst`,
  `ProbabilityTheory.jordanPosPart_sub_snd_eq_negPart_snd`,
  `ProbabilityTheory.jordanPosPart_sub_marginals_eq`
- `ProbabilityTheory.jordanNegPart_sub_le_and_jordanPosPart_sub_le`,
  `ProbabilityTheory.jordanParts_coherentTentRep_le`
- `ProbabilityTheory.support_jordanNegPart_coherentTentRep_subset`,
  `ProbabilityTheory.support_jordanPosPart_coherentTentRep_subset`,
  `ProbabilityTheory.jordanParts_coherentTentRep_marginals_eq`,
  `ProbabilityTheory.jordanNegPart_coherentTentRep_prod_Iic_eq`,
  `ProbabilityTheory.comap_jordanNegPart_coherentTentRep_snd_eq_preimage`,
  `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_smul_comap_jordanNegPart_fst`
- `ProbabilityTheory.jordanNegPart_coherentTentRep_real_pos`,
  `ProbabilityTheory.ofReal_one_div_jordanNegPart_coherentTentRep_real_eq_inv`,
  `ProbabilityTheory.isProbabilityMeasure_inv_smul_comap_jordanNegPart_fst`,
  `ProbabilityTheory.isProbabilityMeasure_inv_smul_jordanNegPart_fst`,
  `ProbabilityTheory.isProbabilityMeasure_and_measurePreserving_inv_smul_jordanNegPart_fst`,
  `ProbabilityTheory.ofReal_one_div_smul_comap_jordanNegPart_fst_prob_and_measurePreserving`
- `ProbabilityTheory.smul_map_uniformIccMeasure_le_diagCoherentPart_fst_of_negPart_ne_zero`,
  `ProbabilityTheory.jordanNegPart_coherentTentRep_eq_zero`,
  `ProbabilityTheory.jordanPosPart_coherentTentRep_eq_zero`,
  `ProbabilityTheory.eq_of_isCoherentRep_coherentTentMeasure`,
  `ProbabilityTheory.isUniqueCoherentRep_coherentTentMeasure`

## Source correspondence

- `Ergodicity.tex`:
  - Section 2.1, Proposition 2.2 (unlabelled `prop`, lines 138–150):
    $(\mu_r, \nu_r) \in \mathcal{R}$ is a coherent representation of $m_r \in \mathcal{C}$
    (`ProbabilityTheory.coherentTentRep_mem_coherentRepSet`,
    `ProbabilityTheory.isCoherentRep_coherentTentMeasure`,
    `ProbabilityTheory.coherentTentMeasure_mem_coherentDistributions`).
  - Section 3, lines 276–286 and Eq. (3.1): marginal equalities
    $\tilde{\mu}^x = \mu_r^x$, $\tilde{\mu}^y = \mu_r^y$, $\tilde{\nu}^x = \nu_r^x$, and
    $\tilde{\nu}^y = \nu_r^y$ and finiteness of $(\tilde{\mu}, \tilde{\nu})$ for any coherent
    representation of $m_r$ (`ProbabilityTheory.coherentTentRep_marginals_eq`,
    `ProbabilityTheory.isFiniteMeasure_of_isCoherentRep_coherentTentMeasure`).
  - Section 3, Eq. (3.2) (`\label{d+d-}`, line 288) and Eq. (3.3) (`\label{delta+x-x}`, line 291):
    Jordan decomposition $\delta = \delta_+ - \delta_-$ with $\delta_+ \perp \delta_-$
    (`MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`,
    `MeasureTheory.JordanDecomposition.mutuallySingular`) and marginal equalities
    $\delta_+^x = \delta_-^x$, $\delta_+^y = \delta_-^y$
    (`ProbabilityTheory.jordanPosPart_sub_fst_eq_negPart_fst`,
    `ProbabilityTheory.jordanPosPart_sub_snd_eq_negPart_snd`,
    `ProbabilityTheory.jordanPosPart_sub_marginals_eq`).
  - Section 3, Proposition 3.1 (`\label{d<m,d<n}`, lines 294–313): Hahn-partition proof of
    $\delta_- \le \nu$ and $\delta_+ \le \mu$
    (`ProbabilityTheory.jordanNegPart_sub_le_and_jordanPosPart_sub_le`,
    `ProbabilityTheory.jordanParts_coherentTentRep_le`).
  - Section 3, Proposition 3.2 (`\label{a-d-tr-inv}`, lines 325–352), Eqs. (3.4)–(3.8): support
    inclusions $\mathrm{supp}(\delta_-) \subseteq \Gamma_r$ and
    $\mathrm{supp}(\delta_+) \subseteq \Delta_r$, four-way marginal equality
    $\delta_-^x = \delta_+^x = \delta_+^y = \delta_-^y$, norming constant
    $\alpha_- = 1 / \delta_-([0, r]^2)$, probability normalization, and $t_r$-invariance of
    $\alpha_- \cdot \delta_-^x$
    (`ProbabilityTheory.support_jordanNegPart_coherentTentRep_subset`,
    `ProbabilityTheory.support_jordanPosPart_coherentTentRep_subset`,
    `ProbabilityTheory.jordanParts_coherentTentRep_marginals_eq`,
    `ProbabilityTheory.jordanNegPart_coherentTentRep_prod_Iic_eq`,
    `ProbabilityTheory.comap_jordanNegPart_coherentTentRep_snd_eq_preimage`,
    `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_smul_comap_jordanNegPart_fst`,
    `ProbabilityTheory.jordanNegPart_coherentTentRep_real_pos`,
    `ProbabilityTheory.ofReal_one_div_jordanNegPart_coherentTentRep_real_eq_inv`,
    `ProbabilityTheory.isProbabilityMeasure_inv_smul_comap_jordanNegPart_fst`,
    `ProbabilityTheory.isProbabilityMeasure_inv_smul_jordanNegPart_fst`,
    `ProbabilityTheory.isProbabilityMeasure_and_measurePreserving_inv_smul_jordanNegPart_fst`,
    `ProbabilityTheory.ofReal_one_div_smul_comap_jordanNegPart_fst_prob_and_measurePreserving`).
  - Section 3, Remark 3.1 (`\label{ERGO-rem}`, lines 356–359): uniqueness of $t_r$-invariant
    probability measures absolutely continuous with respect to $\mathcal{U}(r)$ (reused from
    `Dynamics.eq_of_ergodic_measurePreserving_absolutelyContinuous_icc` and
    `Dynamics.eq_uniformIccMeasure_of_rescaledTentMapIcc` in `TentErgodic.lean`).
  - Section 3, Proof of Uniqueness and Eq. (3.12) (`\label{U(r)<=mu-x}`, lines 379–390): uniform
    marginal domination bound $\alpha_-^{-1} \cdot \mathcal{U}(r) \le \mu_r^x$ when
    $\delta_- \ne 0$, vanishing $\delta_- = \delta_+ = 0$, and uniqueness
    $(\tilde{\mu}, \tilde{\nu}) = (\mu_r, \nu_r)$
    (`ProbabilityTheory.smul_map_uniformIccMeasure_le_diagCoherentPart_fst_of_negPart_ne_zero`,
    `ProbabilityTheory.jordanNegPart_coherentTentRep_eq_zero`,
    `ProbabilityTheory.jordanPosPart_coherentTentRep_eq_zero`,
    `ProbabilityTheory.eq_of_isCoherentRep_coherentTentMeasure`,
    `ProbabilityTheory.isUniqueCoherentRep_coherentTentMeasure`).

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open Dynamics Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Section 2.1: Coherence of the Tent Distribution $m_r = \mu_r + \nu_r$ -/

section CoherentRepresentation

/-- For every $r \in (0, 1)$, the pair $(\mu_r, \nu_r)$ of diagonal and tent-graph measures belongs
to the representation cone $\mathcal{R}$ (`ProbabilityTheory.coherentRepSet`). -/
theorem coherentTentRep_mem_coherentRepSet {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diagCoherentPart r hr, tentCoherentPart r hr) ∈ coherentRepSet := by
  rw [mem_coherentRepSet_iff]
  exact ⟨fun _ hA ↦ setLIntegral_one_sub_diagCoherentPart_fst hr hA,
    fun _ hB ↦ setLIntegral_one_sub_diagCoherentPart_snd hr hB⟩

/-- For every $r \in (0, 1)$, the pair $(\mu_r, \nu_r)$ is a coherent representation of
$m_r = \mu_r + \nu_r$ (`ProbabilityTheory.coherentTentMeasure`). -/
theorem isCoherentRep_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsCoherentRep (coherentTentMeasure r hr) (diagCoherentPart r hr) (tentCoherentPart r hr) := by
  rw [isCoherentRep_iff]
  exact ⟨coherentTentRep_mem_coherentRepSet hr, coherentTentMeasure_def r hr⟩

/-- For every $r \in (0, 1)$, the measure $m_r = \mu_r + \nu_r$ is a bivariate coherent
distribution in $\mathcal{C}$ (`ProbabilityTheory.coherentDistributions`). -/
theorem coherentTentMeasure_mem_coherentDistributions {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    coherentTentMeasure r hr ∈ coherentDistributions := by
  rw [mem_coherentDistributions_iff_exists_rep]
  exact ⟨diagCoherentPart r hr, tentCoherentPart r hr,
    coherentTentRep_mem_coherentRepSet hr, coherentTentMeasure_def r hr⟩

end CoherentRepresentation

/-! ### Section 3: Marginal Equalities and Jordan Decomposition Dominance -/

section JordanDominance

/-- Any coherent representation $(\mu', \nu')$ of $m_r$ consists of finite Borel measures on
$[0, 1]^2$. -/
theorem isFiniteMeasure_of_isCoherentRep_coherentTentMeasure {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    IsFiniteMeasure μ' ∧ IsFiniteMeasure ν' := by
  have hm := (isCoherentRep_iff.mp hrep).2
  exact ⟨isFiniteMeasure_of_le (coherentTentMeasure r hr) (hm ▸ Measure.le_add_right le_rfl),
    isFiniteMeasure_of_le (coherentTentMeasure r hr) (hm ▸ Measure.le_add_left le_rfl)⟩

/-- For any $(\mu', \nu') \in \mathcal{R}$ satisfying $m_r = \mu' + \nu'$, both coordinate
marginals of $\mu'$ and $\nu'$ agree with those of $\mu_r$ and $\nu_r$:
$\mu'^x = \mu_r^x$, $\mu'^y = \mu_r^y$, $\nu'^x = \nu_r^x$, and $\nu'^y = \nu_r^y$. -/
theorem coherentTentRep_marginals_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : (μ', ν') ∈ coherentRepSet) (hm : coherentTentMeasure r hr = μ' + ν') :
    μ'.fst = (diagCoherentPart r hr).fst ∧
      μ'.snd = (diagCoherentPart r hr).snd ∧
      ν'.fst = (tentCoherentPart r hr).fst ∧
      ν'.snd = (tentCoherentPart r hr).snd :=
  marginals_eq_of_mem_coherentRepSet_add_eq hrep (coherentTentRep_mem_coherentRepSet hr)
    (hm.symm.trans (coherentTentMeasure_def r hr))

private lemma jordanPosPart_sub_map_eq_negPart_map {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν ν' : Measure α}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {f : α → β} (hf : Measurable f)
    (hmap : ν'.map f = ν.map f) :
    (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.map f =
      (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.map f := by
  let δ := ν'.toSignedMeasure - ν.toSignedMeasure
  ext E hE
  have hpre : MeasurableSet (f ⁻¹' E) := hE.preimage hf
  rw [Measure.map_apply hf hE, Measure.map_apply hf hE, ← measureReal_eq_measureReal_iff]
  have hsub := SignedMeasure.apply_eq_posPart_real_sub_negPart_real δ hpre
  rw [Measure.toSignedMeasure_sub_apply hpre] at hsub
  have hν_eq : ν'.real (f ⁻¹' E) = ν.real (f ⁻¹' E) := by
    have hmap_apply := congrArg (fun ρ : Measure β ↦ ρ E) hmap
    rw [Measure.map_apply hf hE, Measure.map_apply hf hE] at hmap_apply
    exact congrArg ENNReal.toReal hmap_apply
  linarith

/-- If two finite Borel measures $\nu, \nu'$ on a product measurable space have equal first
marginals $\nu'^x = \nu^x$, then the positive and negative Jordan parts of $\nu' - \nu$ have equal
first marginals $\delta_+^x = \delta_-^x$. -/
theorem jordanPosPart_sub_fst_eq_negPart_fst {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν ν' : Measure (X × Y)}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (hfst : ν'.fst = ν.fst) :
    (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.fst =
      (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.fst :=
  jordanPosPart_sub_map_eq_negPart_map measurable_fst hfst

/-- If two finite Borel measures $\nu, \nu'$ on a product measurable space have equal second
marginals $\nu'^y = \nu^y$, then the positive and negative Jordan parts of $\nu' - \nu$ have equal
second marginals $\delta_+^y = \delta_-^y$. -/
theorem jordanPosPart_sub_snd_eq_negPart_snd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν ν' : Measure (X × Y)}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (hsnd : ν'.snd = ν.snd) :
    (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.snd =
      (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.snd :=
  jordanPosPart_sub_map_eq_negPart_map measurable_snd hsnd

/-- If two finite Borel measures $\nu, \nu'$ on a product measurable space have identical first and
second marginals, then both marginals of the positive and negative Jordan parts of $\nu' - \nu$
coincide: $\delta_+^x = \delta_-^x$ and $\delta_+^y = \delta_-^y$. -/
theorem jordanPosPart_sub_marginals_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν ν' : Measure (X × Y)}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] (hfst : ν'.fst = ν.fst) (hsnd : ν'.snd = ν.snd) :
    (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.fst =
        (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.fst ∧
      (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart.snd =
        (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart.snd :=
  ⟨jordanPosPart_sub_fst_eq_negPart_fst hfst, jordanPosPart_sub_snd_eq_negPart_snd hsnd⟩

private lemma measure_eq_inter_of_null_compl {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hnull : ρ Sᶜ = 0) (B : Set α) :
    ρ B = ρ (B ∩ S) := by
  conv_lhs =>
    rw [← measure_inter_add_sdiff B hS, measure_mono_null (Set.sdiff_subset_compl _ _) hnull,
      add_zero]

/-- For any finite measures $\mu, \nu, \mu', \nu'$ on a measurable space satisfying
$\mu + \nu = \mu' + \nu'$, the Jordan decomposition $\delta = \delta_+ - \delta_-$ of the signed
measure $\delta = \nu' - \nu$ satisfies $\delta_- \le \nu$ and $\delta_+ \le \mu$. -/
theorem jordanNegPart_sub_le_and_jordanPosPart_sub_le {α : Type*} [MeasurableSpace α]
    {μ ν μ' ν' : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] (hadd : μ + ν = μ' + ν') :
    (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.negPart ≤ ν ∧
      (ν'.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition.posPart ≤ μ := by
  let δ := ν'.toSignedMeasure - ν.toSignedMeasure
  obtain ⟨S_neg, hS_meas, hpos_S_neg, hneg_S_pos⟩ := δ.toJordanDecomposition.mutuallySingular
  refine ⟨Measure.le_iff.mpr fun B hB ↦ ?_, Measure.le_iff.mpr fun B hB ↦ ?_⟩
  · have hE : MeasurableSet (B ∩ S_neg) := hB.inter hS_meas
    have hpos_E : δ.toJordanDecomposition.posPart.real (B ∩ S_neg) = 0 := by
      rw [measureReal_def, measure_mono_null Set.inter_subset_right hpos_S_neg, ENNReal.toReal_zero]
    have hδ_E := SignedMeasure.apply_eq_posPart_real_sub_negPart_real δ hE
    rw [Measure.toSignedMeasure_sub_apply hE, hpos_E, zero_sub] at hδ_E
    have hreal_le : δ.toJordanDecomposition.negPart.real (B ∩ S_neg) ≤ ν.real (B ∩ S_neg) := by
      linarith [measureReal_nonneg (μ := ν') (s := B ∩ S_neg)]
    calc
      δ.toJordanDecomposition.negPart B
        = δ.toJordanDecomposition.negPart (B ∩ S_neg) :=
          measure_eq_inter_of_null_compl hS_meas hneg_S_pos B
      _ = ENNReal.ofReal (δ.toJordanDecomposition.negPart.real (B ∩ S_neg)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (ν.real (B ∩ S_neg)) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ν (B ∩ S_neg) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ ν B := measure_mono Set.inter_subset_left
  · have hF : MeasurableSet (B ∩ S_negᶜ) := hB.inter hS_meas.compl
    have hneg_F : δ.toJordanDecomposition.negPart.real (B ∩ S_negᶜ) = 0 := by
      rw [measureReal_def, measure_mono_null Set.inter_subset_right hneg_S_pos, ENNReal.toReal_zero]
    have hδ_F := SignedMeasure.apply_eq_posPart_real_sub_negPart_real δ hF
    rw [Measure.toSignedMeasure_sub_apply hF, hneg_F, sub_zero] at hδ_F
    have hsum_F : μ.real (B ∩ S_negᶜ) + ν.real (B ∩ S_negᶜ) =
        μ'.real (B ∩ S_negᶜ) + ν'.real (B ∩ S_negᶜ) := by
      have h := congrArg (fun ρ : Measure α ↦ ρ.real (B ∩ S_negᶜ)) hadd
      rwa [measureReal_add_apply, measureReal_add_apply] at h
    have hreal_le : δ.toJordanDecomposition.posPart.real (B ∩ S_negᶜ) ≤ μ.real (B ∩ S_negᶜ) := by
      linarith [measureReal_nonneg (μ := μ') (s := B ∩ S_negᶜ)]
    have hpos_compl : δ.toJordanDecomposition.posPart S_negᶜᶜ = 0 := by
      rwa [compl_compl]
    calc
      δ.toJordanDecomposition.posPart B
        = δ.toJordanDecomposition.posPart (B ∩ S_negᶜ) :=
          measure_eq_inter_of_null_compl hS_meas.compl hpos_compl B
      _ = ENNReal.ofReal (δ.toJordanDecomposition.posPart.real (B ∩ S_negᶜ)) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (μ.real (B ∩ S_negᶜ)) := ENNReal.ofReal_le_ofReal hreal_le
      _ = μ (B ∩ S_negᶜ) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ μ B := measure_mono Set.inter_subset_left

/-- For any coherent representation $(\mu', \nu')$ of $m_r = \mu_r + \nu_r$ ($r \in (0, 1)$), the
Jordan parts of $\delta = \nu' - \nu_r$ satisfy $\delta_- \le \nu_r$ and $\delta_+ \le \mu_r$. -/
theorem jordanParts_coherentTentRep_le {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≤
        tentCoherentPart r hr ∧
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.posPart ≤
        diagCoherentPart r hr := by
  have : IsFiniteMeasure μ' := (isFiniteMeasure_of_isCoherentRep_coherentTentMeasure hr hrep).1
  exact jordanNegPart_sub_le_and_jordanPosPart_sub_le
    ((coherentTentMeasure_def r hr).symm.trans (isCoherentRep_iff.mp hrep).2)

end JordanDominance

/-! ### Section 3: Supports, Marginals, and $t_r$-Invariance of $\alpha_- \cdot \delta_-^x$ -/

section InvarianceOfJordanNegPart

/-- For any coherent representation $(\mu', \nu')$ of $m_r$, the topological support of the
negative Jordan part $\delta_-$ of $\nu' - \nu_r$ is contained in $\Gamma_r$
(`ProbabilityTheory.tentGraphSet r`). -/
theorem support_jordanNegPart_coherentTentRep_subset {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart.support ⊆
      tentGraphSet r :=
  support_subset_tentGraphSet_of_le_tentCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).1

/-- For any coherent representation $(\mu', \nu')$ of $m_r$, the topological support of the
positive Jordan part $\delta_+$ of $\nu' - \nu_r$ is contained in $\Delta_r$
(`ProbabilityTheory.diagSet r`). -/
theorem support_jordanPosPart_coherentTentRep_subset {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.posPart.support ⊆
      diagSet r :=
  support_subset_diagSet_of_le_diagCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).2

/-- Four-way marginal identity $\delta_-^x = \delta_+^x = \delta_+^y = \delta_-^y$ for the Jordan
parts of $\delta = \nu' - \nu_r$ associated with any coherent representation $(\mu', \nu')$ of
$m_r$. -/
theorem jordanParts_coherentTentRep_marginals_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    let δ := ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure
    δ.toJordanDecomposition.negPart.fst = δ.toJordanDecomposition.posPart.fst ∧
      δ.toJordanDecomposition.posPart.fst = δ.toJordanDecomposition.posPart.snd ∧
      δ.toJordanDecomposition.posPart.snd = δ.toJordanDecomposition.negPart.snd := by
  obtain ⟨hmem, hm⟩ := isCoherentRep_iff.mp hrep
  obtain ⟨_, _, hν_fst, hν_snd⟩ := coherentTentRep_marginals_eq hr hmem hm
  have hdiag_null :=
    compl_diagSet_eq_zero_of_le_diagCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).2
  exact ⟨(jordanPosPart_sub_fst_eq_negPart_fst hν_fst).symm,
    fst_eq_snd_of_compl_diagSet_eq_zero hdiag_null,
    jordanPosPart_sub_snd_eq_negPart_snd hν_snd⟩

/-- Concentration mass equalities $\delta_-([0, r]^2) = \delta_-([0, 1]^2) =
\delta_-^x([0, r]) = \delta_-^x([0, 1])$ for the negative Jordan part $\delta_-$ of
$\nu' - \nu_r$. -/
theorem jordanNegPart_coherentTentRep_prod_Iic_eq {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} = δ_neg Set.univ ∧
      δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} = (δ_neg.fst.comap (iccIncl hr.2.le)) Set.univ ∧
      δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} = δ_neg.fst Set.univ := by
  intro δ_neg
  have htent_null : δ_neg (tentGraphSet r)ᶜ = 0 :=
    compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).1
  have hprod_compl : δ_neg {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}ᶜ = 0 :=
    compl_prod_Iic_eq_zero_of_compl_tentGraphSet_eq_zero htent_null
  have hprod_meas : MeasurableSet {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).measurableSet
  have huniv : δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} = δ_neg Set.univ := by
    rw [measure_eq_inter_of_null_compl hprod_meas hprod_compl Set.univ, Set.univ_inter]
  refine ⟨huniv, ?_, ?_⟩
  · rw [huniv, measure_univ_eq_comap_fst_univ_of_compl_tentGraphSet_eq_zero hr.2.le htent_null]
  · rw [huniv, Measure.fst_univ]

/-- Preimage marginal identity $\delta_-^y(A) = \delta_-^x(t_r^{-1}(A))$ on $[0, r]$ for every
Borel subset $A \subseteq [0, r]$ and any coherent representation $(\mu', \nu')$ of $m_r$. -/
theorem comap_jordanNegPart_coherentTentRep_snd_eq_preimage {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    {A : Set (Set.Icc (0 : ℝ) r)} (hA : MeasurableSet A) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    δ_neg.snd.comap (iccIncl hr.2.le) A =
      δ_neg.fst.comap (iccIncl hr.2.le) (Dynamics.rescaledTentMapIcc r hr.1.le ⁻¹' A) := by
  intro δ_neg
  have htent_null : δ_neg (tentGraphSet r)ᶜ = 0 :=
    compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).1
  exact comap_snd_eq_comap_fst_preimage_of_compl_tentGraphSet_eq_zero hr htent_null hA

/-- For any coherent representation $(\mu', \nu')$ of $m_r$ and scalar $c \in [0, \infty]$, the
scaled restricted marginal $c \cdot \delta_-^x$ on $[0, r]$ is invariant under
`Dynamics.rescaledTentMapIcc r hr.1.le`. -/
theorem measurePreserving_rescaledTentMapIcc_smul_comap_jordanNegPart_fst
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') (c : ℝ≥0∞) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
      (c • δ_neg.fst.comap (iccIncl hr.2.le))
      (c • δ_neg.fst.comap (iccIncl hr.2.le)) := by
  intro δ_neg
  have htent_null : δ_neg (tentGraphSet r)ᶜ = 0 :=
    compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr (jordanParts_coherentTentRep_le hr hrep).1
  obtain ⟨hm₁, hm₂, hm₃⟩ := jordanParts_coherentTentRep_marginals_eq hr hrep
  have hmp := measurePreserving_rescaledTentMapIcc_of_compl_tentGraphSet_eq_zero hr htent_null
    (hm₁.trans (hm₂.trans hm₃))
  rw [Dynamics.measurePreserving_icc_iff_forall_measurableSet_preimage
    (Dynamics.measurable_rescaledTentMapIcc hr.1.le)] at hmp ⊢
  intro A hA
  rw [smul_apply, smul_apply, hmp A hA]

/-- When $\delta_- \ne 0$ for a coherent representation $(\mu', \nu')$ of $m_r$, the real mass
$\delta_-([0, r]^2)$ is strictly positive. -/
theorem jordanNegPart_coherentTentRep_real_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    0 < (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart.real
        {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} := by
  let δ_neg :=
    (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
  have hmass := (jordanNegPart_coherentTentRep_prod_Iic_eq hr hrep).1
  have huniv_ne : δ_neg Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hδ_ne
  have hSr_ne : δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} ≠ 0 := hmass.symm ▸ huniv_ne
  exact ENNReal.toReal_pos hSr_ne (measure_ne_top δ_neg _)

/-- Equivalence between the real reciprocal $\alpha_- = 1 / \delta_-([0, r]^2)$ embedded into
$\mathbb{R}_{\ge 0, \infty}$ and the inverse `(δ_neg {p | p.1 ≤ r ∧ p.2 ≤ r})⁻¹` when
$\delta_- \ne 0$. -/
theorem ofReal_one_div_jordanNegPart_coherentTentRep_real_eq_inv
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    ENNReal.ofReal (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}) =
      (δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})⁻¹ := by
  intro δ_neg
  have hpos := jordanNegPart_coherentTentRep_real_pos hr hrep hδ_ne
  rw [one_div, ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top δ_neg _)]

/-- If $\delta_- \ne 0$ for a coherent representation $(\mu', \nu')$ of $m_r$, then scaling the
restricted first marginal $\delta_-^x$ on $[0, r]$ by $\alpha_- = \delta_-([0, r]^2)^{-1}$ yields
a Borel probability measure on $[0, r]$. -/
theorem isProbabilityMeasure_inv_smul_comap_jordanNegPart_fst
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    IsProbabilityMeasure
      ((δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})⁻¹ • δ_neg.fst.comap (iccIncl hr.2.le)) := by
  intro δ_neg
  obtain ⟨hmass_univ, hmass_comap, _⟩ := jordanNegPart_coherentTentRep_prod_Iic_eq hr hrep
  have hSr_ne : δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} ≠ 0 :=
    hmass_univ.symm ▸ mt Measure.measure_univ_eq_zero.mp hδ_ne
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← hmass_comap,
    ENNReal.inv_mul_cancel hSr_ne (measure_ne_top δ_neg _)]

/-- If $\delta_- \ne 0$ for a coherent representation $(\mu', \nu')$ of $m_r$, then scaling the
first marginal $\delta_-^x$ on $[0, 1]$ by $\alpha_- = \delta_-([0, r]^2)^{-1}$ yields a Borel
probability measure on $[0, 1]$. -/
theorem isProbabilityMeasure_inv_smul_jordanNegPart_fst
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    IsProbabilityMeasure ((δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})⁻¹ • δ_neg.fst) := by
  intro δ_neg
  obtain ⟨hmass_univ, _, hmass_fst⟩ := jordanNegPart_coherentTentRep_prod_Iic_eq hr hrep
  have hSr_ne : δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} ≠ 0 :=
    hmass_univ.symm ▸ mt Measure.measure_univ_eq_zero.mp hδ_ne
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← hmass_fst,
    ENNReal.inv_mul_cancel hSr_ne (measure_ne_top δ_neg _)]

/-- If $\delta_- \ne 0$ for a coherent representation $(\mu', \nu')$ of $m_r$ and
$\alpha_- = \delta_-([0, r]^2)^{-1}$ is its norming constant, then $\alpha_- \cdot \delta_-^x$ is a
probability measure (both on $[0, r]$ and on $[0, 1]$) and is $t_r$-invariant on $[0, r]$. -/
theorem isProbabilityMeasure_and_measurePreserving_inv_smul_jordanNegPart_fst
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    let α_neg : ℝ≥0∞ := (δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})⁻¹
    (IsProbabilityMeasure (α_neg • δ_neg.fst.comap (iccIncl hr.2.le)) ∧
      IsProbabilityMeasure (α_neg • δ_neg.fst)) ∧
      MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
        (α_neg • δ_neg.fst.comap (iccIncl hr.2.le))
        (α_neg • δ_neg.fst.comap (iccIncl hr.2.le)) :=
  ⟨⟨isProbabilityMeasure_inv_smul_comap_jordanNegPart_fst hr hrep hδ_ne,
    isProbabilityMeasure_inv_smul_jordanNegPart_fst hr hrep hδ_ne⟩,
    measurePreserving_rescaledTentMapIcc_smul_comap_jordanNegPart_fst hr hrep _⟩

/-- Real-reciprocal formulation of probability normalization and $t_r$-invariance for
$\alpha_- \cdot \delta_-^x$ with $\alpha_- = 1 / \delta_-([0, r]^2)$ when $\delta_- \ne 0$. -/
theorem ofReal_one_div_smul_comap_jordanNegPart_fst_prob_and_measurePreserving
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    let α_neg := ENNReal.ofReal (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})
    (IsProbabilityMeasure (α_neg • δ_neg.fst.comap (iccIncl hr.2.le)) ∧
      IsProbabilityMeasure (α_neg • δ_neg.fst)) ∧
      MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
        (α_neg • δ_neg.fst.comap (iccIncl hr.2.le))
        (α_neg • δ_neg.fst.comap (iccIncl hr.2.le)) := by
  intro δ_neg α_neg
  change (IsProbabilityMeasure (ENNReal.ofReal
      (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}) • δ_neg.fst.comap (iccIncl hr.2.le)) ∧
    IsProbabilityMeasure (ENNReal.ofReal
      (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}) • δ_neg.fst)) ∧
    MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
      (ENNReal.ofReal (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}) •
        δ_neg.fst.comap (iccIncl hr.2.le))
      (ENNReal.ofReal (1 / δ_neg.real {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r}) •
        δ_neg.fst.comap (iccIncl hr.2.le))
  rw [ofReal_one_div_jordanNegPart_coherentTentRep_real_eq_inv hr hrep hδ_ne]
  exact isProbabilityMeasure_and_measurePreserving_inv_smul_jordanNegPart_fst hr hrep hδ_ne

end InvarianceOfJordanNegPart

/-! ### Section 3: Main Proof of Uniqueness of the Representation $(\mu_r, \nu_r)$ -/

section UniquenessProof

/-- If $\delta_- \ne 0$ for a coherent representation $(\mu', \nu')$ of $m_r$, ergodicity of
$\mathcal{U}(r)$ under $t_r$ forces $\alpha_- \cdot \delta_-^x = \mathcal{U}(r)$ on $[0, r]$ and
hence $\delta_-([0, 1]^2) \cdot \mathcal{U}(r) \le \mu_r^x$ on $[0, 1]$. -/
theorem smul_map_uniformIccMeasure_le_diagCoherentPart_fst_of_negPart_ne_zero
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν')
    (hδ_ne : (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart ≠ 0) :
    let δ_neg :=
      (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
    let α_neg : ℝ≥0∞ := (δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r})⁻¹
    α_neg • δ_neg.fst.comap (iccIncl hr.2.le) = Dynamics.uniformIccMeasure r hr.1 ∧
      ENNReal.ofReal (δ_neg.real Set.univ) •
        (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) ≤
        (diagCoherentPart r hr).fst := by
  intro δ_neg α_neg
  obtain ⟨hδ_neg_le, hδ_pos_le⟩ := jordanParts_coherentTentRep_le hr hrep
  obtain ⟨⟨hprob_σ, _⟩, hmp_σ⟩ :=
    isProbabilityMeasure_and_measurePreserving_inv_smul_jordanNegPart_fst hr hrep hδ_ne
  have hac : α_neg • δ_neg.fst.comap (iccIncl hr.2.le) ≪ Dynamics.uniformIccMeasure r hr.1 := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hU0 ↦ ?_
    have he := measurableEmbedding_iccIncl hr.2.le
    have hle_A : δ_neg.fst.comap (iccIncl hr.2.le) A ≤
        (tentCoherentPart r hr).fst.comap (iccIncl hr.2.le) A := by
      rw [he.comap_apply, he.comap_apply]
      exact Measure.map_mono hδ_neg_le measurable_fst (iccIncl hr.2.le '' A)
    rw [comap_tentCoherentPart_fst_eq_smul_uniformIccMeasure hr, smul_apply, hU0,
      smul_zero] at hle_A
    rw [smul_apply, nonpos_iff_eq_zero.mp hle_A, smul_zero]
  have hσ_eq : α_neg • δ_neg.fst.comap (iccIncl hr.2.le) = Dynamics.uniformIccMeasure r hr.1 :=
    Dynamics.eq_uniformIccMeasure_of_rescaledTentMapIcc hr.1 hmp_σ hac
  refine ⟨hσ_eq, ?_⟩
  have hmass_univ := (jordanNegPart_coherentTentRep_prod_Iic_eq hr hrep).1
  have huniv_ne : δ_neg Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hδ_ne
  have hSr_ne : δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} ≠ 0 := hmass_univ.symm ▸ huniv_ne
  have hcomap_eq : δ_neg.fst.comap (iccIncl hr.2.le) =
      ENNReal.ofReal (δ_neg.real Set.univ) • Dynamics.uniformIccMeasure r hr.1 := by
    have hmul := congrArg (fun ρ : Measure (Set.Icc (0 : ℝ) r) ↦
      δ_neg {p | (p.1 : ℝ) ≤ r ∧ (p.2 : ℝ) ≤ r} • ρ) hσ_eq
    dsimp only [α_neg] at hmul
    rw [smul_smul, ENNReal.mul_inv_cancel hSr_ne (measure_ne_top δ_neg _), one_smul, hmass_univ,
      ← ENNReal.ofReal_toReal (measure_ne_top δ_neg Set.univ), ← measureReal_def] at hmul
    exact hmul
  have htent_null : δ_neg (tentGraphSet r)ᶜ = 0 :=
    compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr hδ_neg_le
  have hfst_eq : δ_neg.fst = ENNReal.ofReal (δ_neg.real Set.univ) •
      (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by
    rw [← map_comap_iccIncl_of_compl_range_eq_zero hr.2.le
        (fst_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero hr.2.le htent_null),
      hcomap_eq, Measure.map_smul _ (measurable_iccIncl hr.2.le).aemeasurable]
  rw [← hfst_eq, (jordanParts_coherentTentRep_marginals_eq hr hrep).1]
  exact Measure.map_mono hδ_pos_le measurable_fst

/-- For any coherent representation $(\mu', \nu')$ of $m_r$, the negative Jordan part $\delta_-$ of
$\nu' - \nu_r$ vanishes identically. -/
theorem jordanNegPart_coherentTentRep_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart = 0 := by
  by_contra hδ_ne
  let δ_neg :=
    (ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.negPart
  have hle :=
    (smul_map_uniformIccMeasure_le_diagCoherentPart_fst_of_negPart_ne_zero hr hrep hδ_ne).2
  have hpos : 0 < δ_neg.real Set.univ :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hδ_ne) (measure_ne_top δ_neg Set.univ)
  exact not_smul_map_uniformIccMeasure_le_diagCoherentPart_fst hr hpos hle

/-- For any coherent representation $(\mu', \nu')$ of $m_r$, the positive Jordan part $\delta_+$ of
$\nu' - \nu_r$ vanishes identically. -/
theorem jordanPosPart_coherentTentRep_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure ν']
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    (ν'.toSignedMeasure -
      (tentCoherentPart r hr).toSignedMeasure).toJordanDecomposition.posPart = 0 := by
  have hfst_eq := (jordanParts_coherentTentRep_marginals_eq hr hrep).1
  rw [jordanNegPart_coherentTentRep_eq_zero hr hrep, Measure.fst_zero] at hfst_eq
  refine Measure.measure_univ_eq_zero.mp ?_
  rw [← Measure.fst_univ, ← hfst_eq, zero_apply]

/-- Every coherent representation $(\mu', \nu')$ of $m_r = \mu_r + \nu_r$ ($r \in (0, 1)$)
coincides with $(\mu_r, \nu_r)$. -/
theorem eq_of_isCoherentRep_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep : IsCoherentRep (coherentTentMeasure r hr) μ' ν') :
    μ' = diagCoherentPart r hr ∧ ν' = tentCoherentPart r hr := by
  obtain ⟨_, hfin_ν'⟩ := isFiniteMeasure_of_isCoherentRep_coherentTentMeasure hr hrep
  let δ := ν'.toSignedMeasure - (tentCoherentPart r hr).toSignedMeasure
  have hjd_zero : δ.toJordanDecomposition = 0 :=
    JordanDecomposition.ext (jordanPosPart_coherentTentRep_eq_zero hr hrep)
      (jordanNegPart_coherentTentRep_eq_zero hr hrep)
  have hδ_zero : δ = 0 := by
    rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition δ, hjd_zero,
      JordanDecomposition.toSignedMeasure_zero]
  have hν' : ν' = tentCoherentPart r hr :=
    Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp hδ_zero)
  refine ⟨?_, hν'⟩
  have hm := (isCoherentRep_iff.mp hrep).2
  rw [coherentTentMeasure_def, hν'] at hm
  ext S _
  refine (ENNReal.add_left_inj (measure_ne_top (tentCoherentPart r hr) S)).mp ?_
  simpa only [add_apply] using congrArg (fun ρ : Measure _ ↦ ρ S) hm.symm

/-- For every $r \in (0, 1)$, the pair $(\mu_r, \nu_r)$ is the unique coherent representation of
$m_r = \mu_r + \nu_r$. -/
theorem isUniqueCoherentRep_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsUniqueCoherentRep (coherentTentMeasure r hr)
      (diagCoherentPart r hr) (tentCoherentPart r hr) := by
  rw [isUniqueCoherentRep_iff]
  exact ⟨isCoherentRep_coherentTentMeasure hr,
    fun _ _ hmem hm ↦ eq_of_isCoherentRep_coherentTentMeasure hr
      (isCoherentRep_iff.mpr ⟨hmem, hm⟩)⟩

end UniquenessProof

end ProbabilityTheory
