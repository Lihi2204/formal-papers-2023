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

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2311_08140.Coherent
public import Papers.arxiv_2311_08140.Construction

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Minimality of the Coherent Tent Representation

Complete formalization of the minimality of the non-atomic coherent representation
$(\mu_r, \nu_r)$ (`ProbabilityTheory.diagCoherentPart r hr` and
`ProbabilityTheory.tentCoherentPart r hr`) in the cone $\mathcal{R}$
(`ProbabilityTheory.coherentRepSet`) for every $r \in (0, 1)$:

1. **Dominated diagonal support, marginal symmetry, and weighted marginal equality**:
   if $(\mu', \nu') \in \mathcal{R}$ satisfies $\mu' \le \mu_r$, then
   $\mathrm{supp}(\mu') \subseteq \mathrm{supp}(\mu_r) = \Delta_r$, $\mu'^x = \mu'^y$, and
   $\int_A x\,\mathrm{d}\nu'^x = \int_A x\,\mathrm{d}\nu'^y$ for every Borel subset
   $A \subseteq [0, 1]$ (in both Lebesgue and Bochner set-integral forms).
2. **Positive-weight Radon–Nikodym cancellation and marginal symmetry of $\nu'$**:
   if $\nu' \le \nu_r$, then $\nu'^x \ll \nu_r^x$ and $\nu'^y \ll \nu_r^x$; for any finite Borel
   measures $\sigma_1, \sigma_2 \ll \pi$ on $[0, 1]$ agreeing on weighted set integrals against a
   $\pi$-almost everywhere strictly positive weight $w$, the weighted Radon–Nikodym difference
   integrals over $A_+ = \{\varphi_2 < \varphi_1\}$ and $A_- = \{\varphi_1 < \varphi_2\}$ vanish,
   forcing $\pi(A_+ \cup A_-) = 0$ and $\sigma_1 = \sigma_2$, and hence $\nu'^x = \nu'^y$.
3. **Tent-graph concentration, $t_r$-invariance, and ergodic proportionality**:
   if $(\mu', \nu') \in \mathcal{R}$ satisfies $\mu' \le \mu_r$ and $\nu' \le \nu_r$, then
   $\mathrm{supp}(\nu') \subseteq \mathrm{supp}(\nu_r) = \Gamma_r$, the restricted marginal of
   $\nu'^x$ on $[0, r]$ is $t_r$-invariant, and ergodicity of $\mathcal{U}(r)$ under $t_r$ yields
   $\nu'^x = \alpha \cdot \mathcal{U}(r) = \alpha' \cdot \nu_r^x$ with $\alpha \ge 0$ and
   $\alpha' \in [0, 1]$.
4. **Diagonal marginal proportionality and full minimality**:
   combining $\nu'^x = \alpha' \cdot \nu_r^x$ with $(\mu', \nu') \in \mathcal{R}$ yields
   $\int_A (1 - x)\,\mathrm{d}\mu'^x = \alpha' \int_A (1 - x)\,\mathrm{d}\mu_r^x$, positive-weight
   Radon–Nikodym cancellation against $1 - x > 0$ ($\mu_r^x$-a.e.) gives
   $\mu'^x = \alpha' \cdot \mu_r^x$, and lifting along $\Delta_r$ and $\Gamma_r$ establishes
   $(\mu', \nu') = \alpha' \cdot (\mu_r, \nu_r)$ and
   `ProbabilityTheory.IsMinimalCoherentRep (diagCoherentPart r hr) (tentCoherentPart r hr)`.

## Main declarations

- `ProbabilityTheory.dominated_diag_support_subset_support`,
  `ProbabilityTheory.dominated_diag_support_subset`,
  `ProbabilityTheory.dominated_diag_fst_eq_snd`,
  `ProbabilityTheory.setLIntegral_coe_fst_eq_snd_of_dominated`,
  `ProbabilityTheory.setIntegral_coe_fst_eq_snd_of_dominated`
- `ProbabilityTheory.dominated_tent_absolutelyContinuous`,
  `ProbabilityTheory.dominated_tent_snd_absolutelyContinuous`,
  `ProbabilityTheory.setIntegral_mul_sub_rnDeriv_eq_sub`,
  `ProbabilityTheory.setIntegral_rnDeriv_lt_pos_neg_eq_zero`,
  `ProbabilityTheory.measure_rnDeriv_lt_union_eq_zero_of_pos_weight`,
  `ProbabilityTheory.eq_of_absolutelyContinuous_of_setIntegral_pos_weight_eq`,
  `ProbabilityTheory.ae_coe_pos_tentCoherentPart_fst`,
  `ProbabilityTheory.setIntegral_coe_rnDeriv_tent_pos_neg_eq_zero`,
  `ProbabilityTheory.dominated_tent_fst_eq_snd`
- `ProbabilityTheory.dominated_tent_support_subset_support`,
  `ProbabilityTheory.dominated_tent_support_subset`,
  `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_dominated_tent_fst`,
  `ProbabilityTheory.exists_smul_tentCoherentPart_fst_of_dominated`
- `ProbabilityTheory.setLIntegral_one_sub_fst_eq_mul_of_fst_eq_smul`,
  `ProbabilityTheory.setIntegral_one_sub_fst_eq_mul_of_fst_eq_smul`,
  `ProbabilityTheory.ae_one_sub_pos_diagCoherentPart_fst`,
  `ProbabilityTheory.dominated_diag_fst_eq_smul_of_fst_eq_smul`,
  `ProbabilityTheory.exists_smul_diag_and_tent_of_dominated`,
  `ProbabilityTheory.isMinimalCoherentRep_coherentTentMeasure`

## Source correspondence

- `Ergodicity.tex`:
  - Section 4, Eq. (4.1) (`\label{support-tilde-mu}`, lines 397–398):
    $\mathrm{supp}(\widetilde{\mu}) \subseteq \mathrm{supp}(\mu_r) = \Delta_r$
    (`ProbabilityTheory.dominated_diag_support_subset_support`,
    `ProbabilityTheory.dominated_diag_support_subset`).
  - Section 4, Eq. (4.2) (`\label{tilde-mu-x=y}`, lines 399–400):
    $\widetilde{\mu}^x = \widetilde{\mu}^y$ (`ProbabilityTheory.dominated_diag_fst_eq_snd`).
  - Section 4, Eq. (4.3) (`\label{R-set-tilde-mu}`, lines 401–406):
    $\int_A x\,\mathrm{d}\widetilde{\nu}^x = \int_A (1 - x)\,\mathrm{d}\widetilde{\mu}^x =
    \int_A (1 - x)\,\mathrm{d}\widetilde{\mu}^y = \int_A x\,\mathrm{d}\widetilde{\nu}^y$
    (`ProbabilityTheory.setLIntegral_coe_fst_eq_snd_of_dominated`,
    `ProbabilityTheory.setIntegral_coe_fst_eq_snd_of_dominated`).
  - Section 4, lines 406–414 and Eq. (4.4) (`int-A+` / `-`, line 412):
    $\widetilde{\nu}^x \ll \nu_r^x$, $\widetilde{\nu}^y \ll \nu_r^y = \nu_r^x$, Radon–Nikodym
    cancellation on $A_+$ and $A_-$, $\nu_r^x(A_+ \cup A_-) = 0$, and
    $\widetilde{\nu}^x = \widetilde{\nu}^y$
    (`ProbabilityTheory.dominated_tent_absolutelyContinuous`,
    `ProbabilityTheory.dominated_tent_snd_absolutelyContinuous`,
    `ProbabilityTheory.setIntegral_mul_sub_rnDeriv_eq_sub`,
    `ProbabilityTheory.setIntegral_rnDeriv_lt_pos_neg_eq_zero`,
    `ProbabilityTheory.measure_rnDeriv_lt_union_eq_zero_of_pos_weight`,
    `ProbabilityTheory.eq_of_absolutelyContinuous_of_setIntegral_pos_weight_eq`,
    `ProbabilityTheory.ae_coe_pos_tentCoherentPart_fst`,
    `ProbabilityTheory.setIntegral_coe_rnDeriv_tent_pos_neg_eq_zero`,
    `ProbabilityTheory.dominated_tent_fst_eq_snd`).
  - Section 4, Eq. (4.5) (`\label{support-tilde-nu}`, lines 414–416), $t_r$-invariance (line 417),
    and Eq. (4.6) (`\label{tilde-nu-x-alpha*U}`, lines 418–419):
    $\mathrm{supp}(\widetilde{\nu}) \subseteq \mathrm{supp}(\nu_r) = \Gamma_r$, $t_r$-invariance of
    $\widetilde{\nu}^x$, and $\widetilde{\nu}^x = \alpha \cdot \mathcal{U}(r) =
    \alpha' \cdot \nu_r^x$
    (`ProbabilityTheory.dominated_tent_support_subset_support`,
    `ProbabilityTheory.dominated_tent_support_subset`,
    `ProbabilityTheory.measurePreserving_rescaledTentMapIcc_dominated_tent_fst`,
    `ProbabilityTheory.exists_smul_tentCoherentPart_fst_of_dominated`).
  - Section 4, Eq. (4.7) (`\label{R-set-tilde-mu-2}`, lines 419–426):
    $\int_A (1 - x)\,\mathrm{d}\widetilde{\mu}^x = \alpha' \int_A (1 - x)\,\mathrm{d}\mu_r^x$,
    $\widetilde{\mu}^x = \alpha' \cdot \mu_r^x$, $(\widetilde{\mu}, \widetilde{\nu}) =
    \alpha' \cdot (\mu_r, \nu_r)$, and minimality of $(\mu_r, \nu_r)$
    (`ProbabilityTheory.setLIntegral_one_sub_fst_eq_mul_of_fst_eq_smul`,
    `ProbabilityTheory.setIntegral_one_sub_fst_eq_mul_of_fst_eq_smul`,
    `ProbabilityTheory.ae_one_sub_pos_diagCoherentPart_fst`,
    `ProbabilityTheory.dominated_diag_fst_eq_smul_of_fst_eq_smul`,
    `ProbabilityTheory.exists_smul_diag_and_tent_of_dominated`,
    `ProbabilityTheory.isMinimalCoherentRep_coherentTentMeasure`).

## Formalization Notes

None.
-/

@[expose] public section

namespace ProbabilityTheory

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

private lemma integrable_unit_coe_minimality (ρ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure ρ] :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg x.2.1]
  exact x.2.2

private lemma integrable_unit_sub_minimality (ρ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure ρ] :
    Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ 1 - (x : ℝ)) ρ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sub_nonneg.mpr x.2.2)]
  linarith [x.2.1]

private lemma fst_le_of_le {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h : π₁ ≤ π₂) : π₁.fst ≤ π₂.fst := by
  rw [Measure.le_iff]
  intro A hA
  rw [Measure.fst_apply hA, Measure.fst_apply hA]
  exact h (Prod.fst ⁻¹' A)

private lemma snd_le_of_le {π₁ π₂ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (h : π₁ ≤ π₂) : π₁.snd ≤ π₂.snd := by
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.snd_apply hB, Measure.snd_apply hB]
  exact h (Prod.snd ⁻¹' B)

private lemma diagCoherentPart_tentCoherentPart_mem_coherentRepSet_aux {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (diagCoherentPart r hr, tentCoherentPart r hr) ∈ coherentRepSet :=
  mem_coherentRepSet_iff.mpr
    ⟨fun _ hA ↦ setLIntegral_one_sub_diagCoherentPart_fst hr hA,
      fun _ hB ↦ setLIntegral_one_sub_diagCoherentPart_snd hr hB⟩

/-! ### Section 4.1: Dominated Diagonal & Weighted Marginal Symmetry -/

section DominatedDiagonal

/-- If a Borel measure $\mu'$ on $[0, 1]^2$ is dominated by $\mu_r$ ($r \in (0, 1)$), its
topological support is contained in the topological support of $\mu_r$. -/
theorem dominated_diag_support_subset_support {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hμ' : μ' ≤ diagCoherentPart r hr) :
    μ'.support ⊆ (diagCoherentPart r hr).support := by
  rw [support_diagCoherentPart hr]
  exact support_subset_diagSet_of_le_diagCoherentPart hr hμ'

/-- If a Borel measure $\mu'$ on $[0, 1]^2$ is dominated by $\mu_r$ ($r \in (0, 1)$), its
topological support is contained in the truncated diagonal $\Delta_r$. -/
theorem dominated_diag_support_subset {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hμ' : μ' ≤ diagCoherentPart r hr) :
    μ'.support ⊆ diagSet r :=
  support_subset_diagSet_of_le_diagCoherentPart hr hμ'

/-- Any Borel measure $\mu'$ on $[0, 1]^2$ dominated by $\mu_r$ ($r \in (0, 1)$) has equal first
and second coordinate marginals $\mu'^x = \mu'^y$. -/
theorem dominated_diag_fst_eq_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hμ' : μ' ≤ diagCoherentPart r hr) :
    μ'.fst = μ'.snd :=
  fst_eq_snd_of_compl_diagSet_eq_zero (compl_diagSet_eq_zero_of_le_diagCoherentPart hr hμ')

/-- For $(\mu', \nu') \in \mathcal{R}$ with $\mu' \le \mu_r$ ($r \in (0, 1)$), the weighted
Lebesgue set integrals $\int_A x\,\mathrm{d}\nu'^x$ and $\int_A x\,\mathrm{d}\nu'^y$ coincide on
every Borel subset $A \subseteq [0, 1]$. -/
theorem setLIntegral_coe_fst_eq_snd_of_dominated {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet) (hμ' : μ' ≤ diagCoherentPart r hr)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν'.fst =
      ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν'.snd := by
  have hrep := mem_coherentRepSet_iff.mp hrep'
  calc
    ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν'.fst
      = ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ'.fst := (hrep.1 A hA).symm
    _ = ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ'.snd := by
          rw [dominated_diag_fst_eq_snd hr hμ']
    _ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν'.snd := hrep.2 A hA

/-- For $(\mu', \nu') \in \mathcal{R}$ with $\mu' \le \mu_r$ and $\nu' \le \nu_r$ ($r \in (0, 1)$),
the weighted Bochner set integrals $\int_A x\,\mathrm{d}\nu'^x$ and $\int_A x\,\mathrm{d}\nu'^y$
coincide on every Borel subset $A \subseteq [0, 1]$. -/
theorem setIntegral_coe_fst_eq_snd_of_dominated {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet) (hμ' : μ' ≤ diagCoherentPart r hr)
    (hν' : ν' ≤ tentCoherentPart r hr)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ x in A, (x : ℝ) ∂ν'.fst = ∫ x in A, (x : ℝ) ∂ν'.snd := by
  have hfin_μ' : IsFiniteMeasure μ' := isFiniteMeasure_of_le (diagCoherentPart r hr) hμ'
  have hfin_ν' : IsFiniteMeasure ν' := isFiniteMeasure_of_le (tentCoherentPart r hr) hν'
  have hrep := (mem_coherentRepSet_iff_setIntegral (μ := μ') (ν := ν')).mp hrep'
  calc
    ∫ x in A, (x : ℝ) ∂ν'.fst
      = ∫ x in A, (1 - (x : ℝ)) ∂μ'.fst := (hrep.1 A hA).symm
    _ = ∫ x in A, (1 - (x : ℝ)) ∂μ'.snd := by rw [dominated_diag_fst_eq_snd hr hμ']
    _ = ∫ x in A, (x : ℝ) ∂ν'.snd := hrep.2 A hA

end DominatedDiagonal

/-! ### Section 4.2: Radon–Nikodym Positive-Weight Cancellation & Marginal Equality of $\nu'$ -/

section RadonNikodymCancellation

/-- If $\nu' \le \nu_r$ ($r \in (0, 1)$), the second marginal $\nu'^y$ is absolutely continuous
with respect to $\nu_r^y$. -/
theorem dominated_tent_snd_absolutelyContinuous {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hν' : ν' ≤ tentCoherentPart r hr) :
    ν'.snd ≪ (tentCoherentPart r hr).snd :=
  Measure.absolutelyContinuous_of_le (snd_le_of_le hν')

/-- If $\nu' \le \nu_r$ ($r \in (0, 1)$), both coordinate marginals $\nu'^x$ and $\nu'^y$ are
absolutely continuous with respect to the first marginal $\nu_r^x$. -/
theorem dominated_tent_absolutelyContinuous {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hν' : ν' ≤ tentCoherentPart r hr) :
    ν'.fst ≪ (tentCoherentPart r hr).fst ∧ ν'.snd ≪ (tentCoherentPart r hr).fst := by
  refine ⟨Measure.absolutelyContinuous_of_le (fst_le_of_le hν'), ?_⟩
  rw [tentCoherentPart_fst_eq_snd hr]
  exact dominated_tent_snd_absolutelyContinuous hr hν'

/-- Weighted Radon–Nikodym difference formula on $[0, 1]$: for finite Borel measures
$\sigma_1, \sigma_2 \ll \pi$ and a weight $w$ integrable under both $\sigma_1$ and $\sigma_2$,
$\int_A w(x) (\varphi_1(x) - \varphi_2(x))\,\mathrm{d}\pi =
\int_A w\,\mathrm{d}\sigma_1 - \int_A w\,\mathrm{d}\sigma_2$ on every Borel subset $A$. -/
theorem setIntegral_mul_sub_rnDeriv_eq_sub
    {π σ₁ σ₂ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hσ₁ : σ₁ ≪ π) (hσ₂ : σ₂ ≪ π) {w : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw₁ : Integrable w σ₁) (hw₂ : Integrable w σ₂)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ x in A, w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) ∂π =
      ∫ x in A, w x ∂σ₁ - ∫ x in A, w x ∂σ₂ := by
  have hint₁ : IntegrableOn (fun x ↦ (σ₁.rnDeriv π x).toReal * w x) A π :=
    ((integrable_toReal_rnDeriv_mul_iff hσ₁).mpr hw₁).integrableOn
  have hint₂ : IntegrableOn (fun x ↦ (σ₂.rnDeriv π x).toReal * w x) A π :=
    ((integrable_toReal_rnDeriv_mul_iff hσ₂).mpr hw₂).integrableOn
  have hcongr : ∀ x : Set.Icc (0 : ℝ) 1,
      w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) =
        (σ₁.rnDeriv π x).toReal * w x - (σ₂.rnDeriv π x).toReal * w x := fun x ↦ by ring
  simp_rw [hcongr]
  rw [integral_sub hint₁ hint₂, setIntegral_toReal_rnDeriv_mul hσ₁ hA,
    setIntegral_toReal_rnDeriv_mul hσ₂ hA]

/-- If finite Borel measures $\sigma_1, \sigma_2 \ll \pi$ on $[0, 1]$ have equal $w$-weighted set
integrals over all Borel subsets, then the weighted Radon–Nikodym difference integral vanishes on
both $A_+ = \{\varphi_2 < \varphi_1\}$ and $A_- = \{\varphi_1 < \varphi_2\}$. -/
theorem setIntegral_rnDeriv_lt_pos_neg_eq_zero
    {π σ₁ σ₂ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hσ₁ : σ₁ ≪ π) (hσ₂ : σ₂ ≪ π) {w : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw₁ : Integrable w σ₁) (hw₂ : Integrable w σ₂)
    (heq : ∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
      ∫ x in A, w x ∂σ₁ = ∫ x in A, w x ∂σ₂) :
    (∫ x in {x | σ₂.rnDeriv π x < σ₁.rnDeriv π x},
        w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) ∂π = 0) ∧
      (∫ x in {x | σ₁.rnDeriv π x < σ₂.rnDeriv π x},
        w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) ∂π = 0) := by
  have hA_pos : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | σ₂.rnDeriv π x < σ₁.rnDeriv π x} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  have hA_neg : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | σ₁.rnDeriv π x < σ₂.rnDeriv π x} :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  refine ⟨?_, ?_⟩
  · rw [setIntegral_mul_sub_rnDeriv_eq_sub hσ₁ hσ₂ hw₁ hw₂ hA_pos, heq _ hA_pos, sub_self]
  · rw [setIntegral_mul_sub_rnDeriv_eq_sub hσ₁ hσ₂ hw₁ hw₂ hA_neg, heq _ hA_neg, sub_self]

private lemma measure_rnDeriv_lt_eq_zero_of_pos_weight
    {π σ₁ σ₂ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hσ₁ : σ₁ ≪ π) (hσ₂ : σ₂ ≪ π) {w : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw₁ : Integrable w σ₁) (hw₂ : Integrable w σ₂)
    (hw_pos : ∀ᵐ x ∂π, 0 < w x)
    (hint_zero : ∫ x in {x | σ₂.rnDeriv π x < σ₁.rnDeriv π x},
      w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) ∂π = 0) :
    π {x | σ₂.rnDeriv π x < σ₁.rnDeriv π x} = 0 := by
  let Apos : Set (Set.Icc (0 : ℝ) 1) := {x | σ₂.rnDeriv π x < σ₁.rnDeriv π x}
  have hApos : MeasurableSet Apos :=
    measurableSet_lt (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  have hint_fn : IntegrableOn
      (fun x ↦ w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal)) Apos π := by
    have h₁ : IntegrableOn (fun x ↦ (σ₁.rnDeriv π x).toReal * w x) Apos π :=
      ((integrable_toReal_rnDeriv_mul_iff hσ₁).mpr hw₁).integrableOn
    have h₂ : IntegrableOn (fun x ↦ (σ₂.rnDeriv π x).toReal * w x) Apos π :=
      ((integrable_toReal_rnDeriv_mul_iff hσ₂).mpr hw₂).integrableOn
    refine (h₁.sub h₂).congr_fun (fun x _ ↦ ?_) hApos
    change (σ₁.rnDeriv π x).toReal * w x - (σ₂.rnDeriv π x).toReal * w x =
      w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal)
    ring
  have hae_pos : ∀ᵐ x ∂π.restrict Apos,
      0 < w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) := by
    rw [ae_restrict_iff' hApos]
    filter_upwards [hw_pos, Measure.rnDeriv_lt_top σ₁ π, Measure.rnDeriv_lt_top σ₂ π]
      with x hwx htop₁ htop₂ hxA
    have hlt_real : (σ₂.rnDeriv π x).toReal < (σ₁.rnDeriv π x).toReal :=
      (ENNReal.toReal_lt_toReal htop₂.ne htop₁.ne).mpr hxA
    exact mul_pos hwx (sub_pos.mpr hlt_real)
  have hae_nn : 0 ≤ᵐ[π.restrict Apos]
      fun x ↦ w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal) :=
    hae_pos.mono fun _ hx ↦ hx.le
  have hae_zero :
      (fun x ↦ w x * ((σ₁.rnDeriv π x).toReal - (σ₂.rnDeriv π x).toReal))
        =ᵐ[π.restrict Apos] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_fn).mp hint_zero
  have hae_false : ∀ᵐ _ ∂π.restrict Apos, False := by
    filter_upwards [hae_pos, hae_zero] with x hx_pos hx_zero
    exact hx_pos.ne' hx_zero
  simpa only [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] using
    hae_false

/-- For finite Borel measures $\sigma_1, \sigma_2 \ll \pi$ on $[0, 1]$ and a $\pi$-almost
everywhere positive weight $w$ integrable under $\sigma_1$ and $\sigma_2$, equality of $w$-weighted
set integrals forces $\pi(A_+ \cup A_-) = 0$, where $A_+ = \{\varphi_2 < \varphi_1\}$ and
$A_- = \{\varphi_1 < \varphi_2\}$. -/
theorem measure_rnDeriv_lt_union_eq_zero_of_pos_weight
    {π σ₁ σ₂ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hσ₁ : σ₁ ≪ π) (hσ₂ : σ₂ ≪ π) {w : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw₁ : Integrable w σ₁) (hw₂ : Integrable w σ₂)
    (hw_pos : ∀ᵐ x ∂π, 0 < w x)
    (heq : ∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
      ∫ x in A, w x ∂σ₁ = ∫ x in A, w x ∂σ₂) :
    π ({x | σ₂.rnDeriv π x < σ₁.rnDeriv π x} ∪ {x | σ₁.rnDeriv π x < σ₂.rnDeriv π x}) = 0 := by
  have hzero₁ := (setIntegral_rnDeriv_lt_pos_neg_eq_zero hσ₁ hσ₂ hw₁ hw₂ heq).1
  have hzero₂ := (setIntegral_rnDeriv_lt_pos_neg_eq_zero hσ₂ hσ₁ hw₂ hw₁
    (fun A hA ↦ (heq A hA).symm)).1
  exact measure_union_null
    (measure_rnDeriv_lt_eq_zero_of_pos_weight hσ₁ hσ₂ hw₁ hw₂ hw_pos hzero₁)
    (measure_rnDeriv_lt_eq_zero_of_pos_weight hσ₂ hσ₁ hw₂ hw₁ hw_pos hzero₂)

/-- Positive-weight Radon–Nikodym cancellation on $[0, 1]$: if finite Borel measures
$\sigma_1, \sigma_2 \ll \pi$ have equal $w$-weighted set integrals on all Borel subsets for a
$\pi$-almost everywhere strictly positive weight $w$, then $\sigma_1 = \sigma_2$. -/
theorem eq_of_absolutelyContinuous_of_setIntegral_pos_weight_eq
    {π σ₁ σ₂ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hσ₁ : σ₁ ≪ π) (hσ₂ : σ₂ ≪ π) {w : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw₁ : Integrable w σ₁) (hw₂ : Integrable w σ₂)
    (hw_pos : ∀ᵐ x ∂π, 0 < w x)
    (heq : ∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
      ∫ x in A, w x ∂σ₁ = ∫ x in A, w x ∂σ₂) :
    σ₁ = σ₂ := by
  have hnull := measure_rnDeriv_lt_union_eq_zero_of_pos_weight hσ₁ hσ₂ hw₁ hw₂ hw_pos heq
  have hrn_eq : σ₁.rnDeriv π =ᵐ[π] σ₂.rnDeriv π := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rcases lt_trichotomy (σ₁.rnDeriv π x) (σ₂.rnDeriv π x) with hlt | heq_x | hgt
    · exact Or.inr hlt
    · exact (hx heq_x).elim
    · exact Or.inl hgt
  rw [← Measure.withDensity_rnDeriv_eq σ₁ π hσ₁, ← Measure.withDensity_rnDeriv_eq σ₂ π hσ₂]
  exact withDensity_congr_ae hrn_eq

/-- Under the first marginal $\nu_r^x$ of `ProbabilityTheory.tentCoherentPart` ($r \in (0, 1)$),
the coordinate weight $x \mapsto (x : \mathbb{R})$ is strictly positive almost everywhere. -/
theorem ae_coe_pos_tentCoherentPart_fst {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂(tentCoherentPart r hr).fst, 0 < (x : ℝ) := by
  rw [ae_iff]
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hset : {x : Set.Icc (0 : ℝ) 1 | ¬ 0 < (x : ℝ)} = {z₀} := by
    ext x
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ Subtype.ext (le_antisymm hx x.2.1), fun hx ↦ by rw [hx]⟩
  rw [hset, tentCoherentPart_fst_eq_smul_map_uniformIccMeasure hr, smul_apply,
    Measure.map_apply (measurable_iccIncl hr.2.le) (measurableSet_singleton z₀)]
  have hsub : (iccIncl hr.2.le ⁻¹' {z₀}).Subsingleton :=
    Set.subsingleton_singleton.preimage (injective_iccIncl hr.2.le)
  rw [hsub.measure_zero (Dynamics.uniformIccMeasure r hr.1), smul_zero]

/-- Concrete Radon–Nikodym cancellation step for $(\mu', \nu') \in \mathcal{R}$ with
$\mu' \le \mu_r$ and $\nu' \le \nu_r$ ($r \in (0, 1)$): the $x$-weighted Radon–Nikodym difference
integrals of $\nu'^x$ and $\nu'^y$ with respect to $\nu_r^x$ vanish on $A_+$ and $A_-$, and
$\nu_r^x(A_+ \cup A_-) = 0$. -/
theorem setIntegral_coe_rnDeriv_tent_pos_neg_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet)
    (hμ' : μ' ≤ diagCoherentPart r hr) (hν' : ν' ≤ tentCoherentPart r hr) :
    let π := (tentCoherentPart r hr).fst
    let Apos := {x : Set.Icc (0 : ℝ) 1 | ν'.snd.rnDeriv π x < ν'.fst.rnDeriv π x}
    let Aneg := {x : Set.Icc (0 : ℝ) 1 | ν'.fst.rnDeriv π x < ν'.snd.rnDeriv π x}
    (∫ x in Apos,
        (x : ℝ) * ((ν'.fst.rnDeriv π x).toReal - (ν'.snd.rnDeriv π x).toReal) ∂π = 0) ∧
      (∫ x in Aneg,
        (x : ℝ) * ((ν'.fst.rnDeriv π x).toReal - (ν'.snd.rnDeriv π x).toReal) ∂π = 0) ∧
      π (Apos ∪ Aneg) = 0 := by
  have hfin_ν' : IsFiniteMeasure ν' := isFiniteMeasure_of_le (tentCoherentPart r hr) hν'
  obtain ⟨hac₁, hac₂⟩ := dominated_tent_absolutelyContinuous hr hν'
  have hw₁ := integrable_unit_coe_minimality ν'.fst
  have hw₂ := integrable_unit_coe_minimality ν'.snd
  have heq : ∀ A : Set (Set.Icc (0 : ℝ) 1), MeasurableSet A →
      ∫ x in A, (x : ℝ) ∂ν'.fst = ∫ x in A, (x : ℝ) ∂ν'.snd :=
    fun _ hA ↦ setIntegral_coe_fst_eq_snd_of_dominated hr hrep' hμ' hν' hA
  obtain ⟨hz₁, hz₂⟩ := setIntegral_rnDeriv_lt_pos_neg_eq_zero hac₁ hac₂ hw₁ hw₂ heq
  exact ⟨hz₁, hz₂, measure_rnDeriv_lt_union_eq_zero_of_pos_weight hac₁ hac₂ hw₁ hw₂
    (ae_coe_pos_tentCoherentPart_fst hr) heq⟩

/-- For $(\mu', \nu') \in \mathcal{R}$ dominated by $(\mu_r, \nu_r)$ ($r \in (0, 1)$), the
coordinate marginals of $\nu'$ coincide: $\nu'^x = \nu'^y$. -/
theorem dominated_tent_fst_eq_snd {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet)
    (hμ' : μ' ≤ diagCoherentPart r hr) (hν' : ν' ≤ tentCoherentPart r hr) :
    ν'.fst = ν'.snd := by
  have hfin_ν' : IsFiniteMeasure ν' := isFiniteMeasure_of_le (tentCoherentPart r hr) hν'
  obtain ⟨hac₁, hac₂⟩ := dominated_tent_absolutelyContinuous hr hν'
  exact eq_of_absolutelyContinuous_of_setIntegral_pos_weight_eq hac₁ hac₂
    (integrable_unit_coe_minimality ν'.fst) (integrable_unit_coe_minimality ν'.snd)
    (ae_coe_pos_tentCoherentPart_fst hr)
    (fun _ hA ↦ setIntegral_coe_fst_eq_snd_of_dominated hr hrep' hμ' hν' hA)

end RadonNikodymCancellation

/-! ### Section 4.3: Tent-Graph Concentration, $t_r$-Invariance & Ergodic Proportionality -/

section ErgodicProportionality

/-- If a Borel measure $\nu'$ on $[0, 1]^2$ is dominated by $\nu_r$ ($r \in (0, 1)$), its
topological support is contained in the topological support of $\nu_r$. -/
theorem dominated_tent_support_subset_support {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hν' : ν' ≤ tentCoherentPart r hr) :
    ν'.support ⊆ (tentCoherentPart r hr).support := by
  rw [support_tentCoherentPart hr]
  exact support_subset_tentGraphSet_of_le_tentCoherentPart hr hν'

/-- If a Borel measure $\nu'$ on $[0, 1]^2$ is dominated by $\nu_r$ ($r \in (0, 1)$), its
topological support is contained in the rescaled tent-map graph $\Gamma_r$. -/
theorem dominated_tent_support_subset {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hν' : ν' ≤ tentCoherentPart r hr) :
    ν'.support ⊆ tentGraphSet r :=
  support_subset_tentGraphSet_of_le_tentCoherentPart hr hν'

/-- For $(\mu', \nu') \in \mathcal{R}$ dominated by $(\mu_r, \nu_r)$ ($r \in (0, 1)$), the
pullback of $\nu'^x$ to $[0, r]$ along `ProbabilityTheory.iccIncl` is invariant under the rescaled
tent map $t_r$. -/
theorem measurePreserving_rescaledTentMapIcc_dominated_tent_fst
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet)
    (hμ' : μ' ≤ diagCoherentPart r hr) (hν' : ν' ≤ tentCoherentPart r hr) :
    MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le)
      (ν'.fst.comap (iccIncl hr.2.le)) (ν'.fst.comap (iccIncl hr.2.le)) :=
  measurePreserving_rescaledTentMapIcc_of_compl_tentGraphSet_eq_zero hr
    (compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr hν')
    (dominated_tent_fst_eq_snd hr hrep' hμ' hν')

/-- Ergodic proportionality of $\nu'^x$: for $(\mu', \nu') \in \mathcal{R}$ dominated by
$(\mu_r, \nu_r)$ ($r \in (0, 1)$), there exist scalars $\alpha \ge 0$ and $\alpha' \in [0, 1]$
such that $\nu'^x = \alpha \cdot \mathcal{U}(r)$ (pushed forward to $[0, 1]$) and
$\nu'^x = \alpha' \cdot \nu_r^x$. -/
theorem exists_smul_tentCoherentPart_fst_of_dominated {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet)
    (hμ' : μ' ≤ diagCoherentPart r hr) (hν' : ν' ≤ tentCoherentPart r hr) :
    ∃ α ≥ (0 : ℝ), ∃ α' ∈ Set.Icc (0 : ℝ) 1,
      ν'.fst = ENNReal.ofReal α • (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) ∧
      ν'.fst = ENNReal.ofReal α' • (tentCoherentPart r hr).fst := by
  have hfin_ν' : IsFiniteMeasure ν' := isFiniteMeasure_of_le (tentCoherentPart r hr) hν'
  have he := measurableEmbedding_iccIncl hr.2.le
  let σ : Measure (Set.Icc (0 : ℝ) r) := ν'.fst.comap (iccIncl hr.2.le)
  have hσ_le :
      σ ≤ ENNReal.ofReal (r / coherentNormConst r) • Dynamics.uniformIccMeasure r hr.1 := by
    rw [← comap_tentCoherentPart_fst_eq_smul_uniformIccMeasure hr, Measure.le_iff]
    intro A _
    rw [he.comap_apply, he.comap_apply]
    exact fst_le_of_le hν' (iccIncl hr.2.le '' A)
  have hfin_σ : IsFiniteMeasure σ := by
    refine ⟨(hσ_le Set.univ).trans_lt ?_⟩
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  have hσ_ac : σ ≪ Dynamics.uniformIccMeasure r hr.1 :=
    (Measure.absolutelyContinuous_of_le hσ_le).trans Measure.smul_absolutelyContinuous
  have hσ_mp : MeasurePreserving (Dynamics.rescaledTentMapIcc r hr.1.le) σ σ :=
    measurePreserving_rescaledTentMapIcc_dominated_tent_fst hr hrep' hμ' hν'
  obtain ⟨c, hc⟩ := Dynamics.exists_smul_uniformIccMeasure_of_rescaledTentMapIcc hr.1 hσ_mp hσ_ac
  have hν'_range : ν'.fst (Set.range (iccIncl hr.2.le))ᶜ = 0 :=
    fst_compl_range_iccIncl_of_compl_tentGraphSet_eq_zero hr.2.le
      (compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr hν')
  have hν'_eq_c : ν'.fst =
      ENNReal.ofReal (c : ℝ) • (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by
    calc
      ν'.fst = σ.map (iccIncl hr.2.le) :=
        (map_comap_iccIncl_of_compl_range_eq_zero hr.2.le hν'_range).symm
      _ = ((c : ℝ≥0∞) • Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by rw [hc]
      _ = ENNReal.ofReal (c : ℝ) •
            (Dynamics.uniformIccMeasure r hr.1).map (iccIncl hr.2.le) := by
          rw [ENNReal.ofReal_coe_nnreal,
            Measure.map_smul _ (measurable_iccIncl hr.2.le).aemeasurable]
  have hc_pos : 0 < coherentNormConst r := coherentNormConst_pos hr
  have hc_le : (c : ℝ) ≤ r / coherentNormConst r := by
    have huniv := hσ_le Set.univ
    rw [hc, smul_apply, smul_apply, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_coe_nnreal] at huniv
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hr.1.le hc_pos.le)).mp huniv
  let α' : ℝ := (c : ℝ) * (coherentNormConst r / r)
  have hα'_nonneg : 0 ≤ α' := mul_nonneg c.2 (div_nonneg hc_pos.le hr.1.le)
  have hα'_le_one : α' ≤ 1 := by
    calc
      α' ≤ (r / coherentNormConst r) * (coherentNormConst r / r) :=
        mul_le_mul_of_nonneg_right hc_le (div_nonneg hc_pos.le hr.1.le)
      _ = 1 := by field_simp [hr.1.ne', hc_pos.ne']
  refine ⟨(c : ℝ), NNReal.coe_nonneg c, α', ⟨hα'_nonneg, hα'_le_one⟩, hν'_eq_c, ?_⟩
  dsimp only [α']
  rw [hν'_eq_c, ← smul_tentCoherentPart_fst_eq_map_uniformIccMeasure hr, smul_smul,
    ENNReal.ofReal_mul (NNReal.coe_nonneg c)]

end ErgodicProportionality

/-! ### Section 4.4: Diagonal Marginal Proportionality & Full Minimality -/

section DiagonalProportionalityAndMinimality

/-- For $(\mu', \nu') \in \mathcal{R}$ satisfying $\nu'^x = \alpha' \cdot \nu_r^x$ ($r \in (0, 1)$),
the weighted Lebesgue set integral satisfies
$\int_A (1 - x)\,\mathrm{d}\mu'^x = \alpha' \int_A (1 - x)\,\mathrm{d}\mu_r^x$ on every Borel
subset $A \subseteq [0, 1]$. -/
theorem setLIntegral_one_sub_fst_eq_mul_of_fst_eq_smul {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet) {α' : ℝ}
    (hfst : ν'.fst = ENNReal.ofReal α' • (tentCoherentPart r hr).fst)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ'.fst =
      ENNReal.ofReal α' *
        ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst := by
  calc
    ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂μ'.fst
      = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂ν'.fst :=
        (mem_coherentRepSet_iff.mp hrep').1 A hA
    _ = ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(ENNReal.ofReal α' • (tentCoherentPart r hr).fst) := by
        rw [hfst]
    _ = ENNReal.ofReal α' * ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(tentCoherentPart r hr).fst := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal α' *
          ∫⁻ x in A, ENNReal.ofReal (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst := by
        rw [setLIntegral_one_sub_diagCoherentPart_fst hr hA]

/-- Bochner set-integral form of diagonal weight proportionality: for $(\mu', \nu') \in \mathcal{R}$
with $\mu' \le \mu_r$, $\alpha' \ge 0$, and $\nu'^x = \alpha' \cdot \nu_r^x$ ($r \in (0, 1)$),
$\int_A (1 - x)\,\mathrm{d}\mu'^x = \alpha' \int_A (1 - x)\,\mathrm{d}\mu_r^x$ on every Borel
subset $A \subseteq [0, 1]$. -/
theorem setIntegral_one_sub_fst_eq_mul_of_fst_eq_smul {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet) (hμ' : μ' ≤ diagCoherentPart r hr)
    {α' : ℝ} (hα' : 0 ≤ α')
    (hfst : ν'.fst = ENNReal.ofReal α' • (tentCoherentPart r hr).fst)
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    ∫ x in A, (1 - (x : ℝ)) ∂μ'.fst =
      α' * ∫ x in A, (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst := by
  have hfin_μ' : IsFiniteMeasure μ' := isFiniteMeasure_of_le (diagCoherentPart r hr) hμ'
  have h₁ := ofReal_integral_eq_lintegral_ofReal
    ((integrable_unit_sub_minimality μ'.fst).integrableOn (s := A))
    (Eventually.of_forall fun x ↦ sub_nonneg.mpr x.2.2)
  have h₂ := ofReal_integral_eq_lintegral_ofReal
    ((integrable_unit_sub_minimality (diagCoherentPart r hr).fst).integrableOn (s := A))
    (Eventually.of_forall fun x ↦ sub_nonneg.mpr x.2.2)
  have hnn₁ : 0 ≤ ∫ x in A, (1 - (x : ℝ)) ∂μ'.fst :=
    integral_nonneg fun x ↦ sub_nonneg.mpr x.2.2
  have hnn₂ : 0 ≤ ∫ x in A, (1 - (x : ℝ)) ∂(diagCoherentPart r hr).fst :=
    integral_nonneg fun x ↦ sub_nonneg.mpr x.2.2
  have hlin := setLIntegral_one_sub_fst_eq_mul_of_fst_eq_smul hr hrep' hfst hA
  rw [← h₁, ← h₂, ← ENNReal.ofReal_mul hα'] at hlin
  simpa only [ENNReal.toReal_ofReal hnn₁, ENNReal.toReal_ofReal (mul_nonneg hα' hnn₂)] using
    congrArg ENNReal.toReal hlin

/-- Under the first marginal $\mu_r^x$ of `ProbabilityTheory.diagCoherentPart` ($r \in (0, 1)$),
the weight $x \mapsto 1 - (x : \mathbb{R})$ is strictly positive almost everywhere. -/
theorem ae_one_sub_pos_diagCoherentPart_fst {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂(diagCoherentPart r hr).fst, 0 < 1 - (x : ℝ) := by
  rw [ae_iff]
  refine measure_mono_null ?_
    (fst_compl_range_iccIncl_of_compl_diagSet_eq_zero hr.2.le (diagCoherentPart_compl_diagSet hr))
  intro x hx hmem
  refine hx ?_
  rw [range_iccIncl hr.2.le, Set.mem_ofPred_eq] at hmem
  linarith [hr.2]

/-- If $(\mu', \nu') \in \mathcal{R}$ satisfies $\mu' \le \mu_r$ and
$\nu'^x = \alpha' \cdot \nu_r^x$ with $\alpha' \ge 0$ ($r \in (0, 1)$), positive-weight
Radon–Nikodym cancellation yields $\mu'^x = \alpha' \cdot \mu_r^x$. -/
theorem dominated_diag_fst_eq_smul_of_fst_eq_smul {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet) (hμ' : μ' ≤ diagCoherentPart r hr)
    {α' : ℝ} (hα' : 0 ≤ α')
    (hfst : ν'.fst = ENNReal.ofReal α' • (tentCoherentPart r hr).fst) :
    μ'.fst = ENNReal.ofReal α' • (diagCoherentPart r hr).fst := by
  have hfin_μ' : IsFiniteMeasure μ' := isFiniteMeasure_of_le (diagCoherentPart r hr) hμ'
  let σ₂ := ENNReal.ofReal α' • (diagCoherentPart r hr).fst
  have hfin_σ₂ : IsFiniteMeasure σ₂ := by
    refine ⟨by
      dsimp [σ₂]
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hac₁ : μ'.fst ≪ (diagCoherentPart r hr).fst :=
    Measure.absolutelyContinuous_of_le (fst_le_of_le hμ')
  have hac₂ : σ₂ ≪ (diagCoherentPart r hr).fst := Measure.smul_absolutelyContinuous
  refine eq_of_absolutelyContinuous_of_setIntegral_pos_weight_eq hac₁ hac₂
    (integrable_unit_sub_minimality μ'.fst) (integrable_unit_sub_minimality σ₂)
    (ae_one_sub_pos_diagCoherentPart_fst hr) fun A hA ↦ ?_
  rw [setIntegral_one_sub_fst_eq_mul_of_fst_eq_smul hr hrep' hμ' hα' hfst hA,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hα', smul_eq_mul]

/-- Every pair $(\mu', \nu') \in \mathcal{R}$ dominated by $(\mu_r, \nu_r)$ ($r \in (0, 1)$) is a
simultaneous scalar multiple $(\mu', \nu') = \alpha' \cdot (\mu_r, \nu_r)$ for some
$\alpha' \in [0, 1]$. -/
theorem exists_smul_diag_and_tent_of_dominated {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {μ' ν' : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)}
    (hrep' : (μ', ν') ∈ coherentRepSet)
    (hμ' : μ' ≤ diagCoherentPart r hr) (hν' : ν' ≤ tentCoherentPart r hr) :
    ∃ α' ∈ Set.Icc (0 : ℝ) 1,
      μ' = ENNReal.ofReal α' • diagCoherentPart r hr ∧
      ν' = ENNReal.ofReal α' • tentCoherentPart r hr := by
  obtain ⟨_, _, α', hα'_mem, _, hfst⟩ :=
    exists_smul_tentCoherentPart_fst_of_dominated hr hrep' hμ' hν'
  have hμ'_fst := dominated_diag_fst_eq_smul_of_fst_eq_smul hr hrep' hμ' hα'_mem.1 hfst
  refine ⟨α', hα'_mem, ?_, ?_⟩
  · exact eq_smul_of_compl_diagSet_eq_zero
      (compl_diagSet_eq_zero_of_le_diagCoherentPart hr hμ')
      (diagCoherentPart_compl_diagSet hr) hμ'_fst
  · exact eq_smul_of_compl_tentGraphSet_eq_zero
      (compl_tentGraphSet_eq_zero_of_le_tentCoherentPart hr hν')
      (tentCoherentPart_compl_tentGraphSet hr) hfst

/-- For every $r \in (0, 1)$, the pair $(\mu_r, \nu_r)$ (`ProbabilityTheory.diagCoherentPart r hr`
and `ProbabilityTheory.tentCoherentPart r hr`) is a minimal coherent representation in
$\mathcal{R}$. -/
theorem isMinimalCoherentRep_coherentTentMeasure {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinimalCoherentRep (diagCoherentPart r hr) (tentCoherentPart r hr) :=
  isMinimalCoherentRep_iff.mpr
    ⟨diagCoherentPart_tentCoherentPart_mem_coherentRepSet_aux hr,
      fun _ _ hrep' hμ' hν' ↦ exists_smul_diag_and_tent_of_dominated hr hrep' hμ' hν'⟩

end DiagonalProportionalityAndMinimality

end ProbabilityTheory
