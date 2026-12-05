module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.ModelAndRisk
public import Papers.arxiv_2311_05874.KernelSpectrum
public import Papers.arxiv_2311_05874.PoissonSecondMoment
public import PaperLib.Probability.Combinatorics.RandomPermutation.CycleCount

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Exact Second-Moment Formula via Cycle-Orbit Factorization and Kernel Traces (arXiv:2311.05874)

Formalization of Section 4.1 (`\label{sec:proofLowerBounds}`, lines 524--597) of Vered Paslev and
Wasim Huleihel, *Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1): single-row and
database Radon--Nikodym derivatives, Ingster--Suslina double-permutation expansion, cycle-orbit
Fubini factorization, shift invariance, orbit-trace identification (`lem_secoLOrbit`), and the
cycle-count second-moment formulas.

## Main declarations

- `rowLikelihood`, `rowLikelihood_def`, `rowLikelihood_apply`, `rowLikelihood_zero`,
  `rowLikelihood_nonneg`, `measurable_rowLikelihood`, `aestronglyMeasurable_rowLikelihood`,
  `integrable_sq_rowLikelihood`, `memLp_rowLikelihood`, `rnDeriv_pi_prod`,
  `rnDeriv_map_arrowProdEquivProdArrow`, `rnDeriv_altDbMeasure`, `rnDeriv_avgAltDbMeasure`.
- `pairKernelProd`, `pairKernelProd_def`, `pairKernelProd_apply`, `pairKernelProd_nonneg`,
  `measurable_pairKernelProd`, `memLp_prod_rowLikelihood_finset`,
  `integrable_prod_pairKernelProd_finset`, `integrable_prod_pairKernelProd`,
  `memLp_rnDeriv_avgAltDbMeasure`, `integrable_sq_rnDeriv_avgAltDbMeasure`,
  `integral_sq_rnDeriv_avgAlt_eq_double_sum`.
- `permOrbits`, `permOrbits_def`, `mem_permOrbits_iff`, `nonempty_of_mem_permOrbits`,
  `apply_mem_of_mem_permOrbits`, `filter_cycleOrbit_eq_self`, `orbitKernelProd`,
  `orbitKernelProd_def`, `orbitKernelProd_apply`, `orbitKernelProd_nonneg`,
  `measurable_orbitKernelProd`, `integrable_orbitKernelProd`, `prod_pairKernelProd_eq_prod_orbits`,
  `integral_orbitKernelProd_eq_one_left`, `integral_prod_pairKernelProd_eq_prod_orbits`,
  `lem_secoLOrbit`, `prod_permOrbits_eigPowSum_eq_prod_Icc`,
  `integral_sq_rnDeriv_avgAlt_eq_perm_sum`, `integral_sq_rnDeriv_avgAlt_eq_integral_exp`,
  `witness_second_moment_formula_bernoulli` (all in `namespace Papers.arxiv_2311_05874`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`), Section 4.1:
`\eqref{eqn:ZiDef}` (lines 536--542), `\eqref{eq:LikeSquare2}` and `\eqref{eqn:Product}`
(lines 528--547), `\eqref{eqn:ZoDef}`, `\eqref{eqn:secORb}`, and Remark 1 (lines 548--562),
`\label{lem:secoLOrbit}` (lines 571--587), and `\eqref{eq:PermProd2}` and
`\eqref{eqn:seocndMoment}` (lines 588--597).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### 1. Single-row likelihood ratio -/

section RowLikelihood

variable {α : Type*} [MeasurableSpace α]

/-- Single-row $d$-letter likelihood ratio
$\mathsf{L}(x, y) = \prod_{\ell = 1}^d \mathcal{L}(x_\ell, y_\ell)$. -/
noncomputable def rowLikelihood (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (x y : Fin d → α) : ℝ := ∏ l : Fin d, likelihoodKernel μ P (x l, y l)

/-- Definitional unfolding of `rowLikelihood`. -/
theorem rowLikelihood_def (d : ℕ) (μ : Measure α) (P : Measure (α × α)) :
    rowLikelihood d μ P = fun x y ↦ ∏ l : Fin d, likelihoodKernel μ P (x l, y l) := by rfl

/-- Pointwise evaluation of `rowLikelihood`. -/
@[simp, grind =]
theorem rowLikelihood_apply (d : ℕ) (μ : Measure α) (P : Measure (α × α)) (x y : Fin d → α) :
    rowLikelihood d μ P x y = ∏ l : Fin d, likelihoodKernel μ P (x l, y l) := by rfl

/-- For `d = 0`, `rowLikelihood` is identically `1`. -/
theorem rowLikelihood_zero (μ : Measure α) (P : Measure (α × α)) (x y : Fin 0 → α) :
    rowLikelihood 0 μ P x y = 1 := by simp [rowLikelihood_apply]

/-- `rowLikelihood` is everywhere nonnegative. -/
theorem rowLikelihood_nonneg (d : ℕ) (μ : Measure α) (P : Measure (α × α)) (x y : Fin d → α) :
    0 ≤ rowLikelihood d μ P x y :=
  Finset.prod_nonneg fun l _ ↦ likelihoodKernel_nonneg μ P (x l, y l)

/-- `rowLikelihood d μ P` is jointly measurable on `(Fin d → α) × (Fin d → α)`. -/
theorem measurable_rowLikelihood (d : ℕ) (μ : Measure α) (P : Measure (α × α)) :
    Measurable (fun p : (Fin d → α) × (Fin d → α) ↦ rowLikelihood d μ P p.1 p.2) :=
  Finset.measurable_prod _ fun l _ ↦ (measurable_likelihoodKernel μ P).comp
    (((measurable_pi_apply l).comp measurable_fst).prodMk
      ((measurable_pi_apply l).comp measurable_snd))

/-- `rowLikelihood d μ P` is a.e. strongly measurable under `(μ^{⊗ d}).prod (μ^{⊗ d})`. -/
theorem aestronglyMeasurable_rowLikelihood (d : ℕ) (μ : Measure α) (P : Measure (α × α)) :
    AEStronglyMeasurable (fun p : (Fin d → α) × (Fin d → α) ↦ rowLikelihood d μ P p.1 p.2)
      ((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)) :=
  (measurable_rowLikelihood d μ P).aestronglyMeasurable

/-- Square-integrability of `rowLikelihood d μ P` under `(μ^{⊗ d}).prod (μ^{⊗ d})`. -/
theorem integrable_sq_rowLikelihood (d : ℕ) {μ : Measure α} [SigmaFinite μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Integrable (fun p : (Fin d → α) × (Fin d → α) ↦ rowLikelihood d μ P p.1 p.2 ^ 2)
      ((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow α α (Fin d) (fun _ ↦ μ) (fun _ ↦ μ)
  rw [← hmp.map_eq, integrable_map_measure
    ((measurable_rowLikelihood d μ P).pow_const 2).aestronglyMeasurable hmp.measurable.aemeasurable]
  have hsq : Integrable (fun q : α × α ↦ likelihoodKernel μ P q ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_likelihoodKernel μ P)).mp hmem
  refine (Integrable.fintype_prod (fun _ ↦ hsq)).congr (Filter.Eventually.of_forall fun f ↦ ?_)
  simp only [Function.comp_apply, rowLikelihood_apply, Finset.prod_pow]; rfl

/-- `rowLikelihood d μ P` belongs to $L^2(\mu^{\otimes d} \otimes \mu^{\otimes d})$. -/
theorem memLp_rowLikelihood (d : ℕ) {μ : Measure α} [SigmaFinite μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    MemLp (fun p : (Fin d → α) × (Fin d → α) ↦ rowLikelihood d μ P p.1 p.2) 2
      ((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)) :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_rowLikelihood d μ P)).mpr
    (integrable_sq_rowLikelihood d hmem)

private lemma withDensity_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (ν : Measure X) (e : X ≃ᵐ Y) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity g).map e = (ν.map e).withDensity (fun y ↦ g (e.symm y)) := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    show s.indicator (fun y ↦ g (e.symm y)) = s.indicator (g ∘ e.symm) from rfl,
    lintegral_map ((hg.comp e.symm.measurable).indicator hs) e.measurable]
  exact lintegral_congr fun x ↦ by by_cases hx : e x ∈ s <;> simp [hx]

private lemma pi_rnDeriv_eq_withDensity (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ) :
    Measure.pi (fun _ : Fin d ↦ P) = (Measure.pi fun _ : Fin d ↦ μ.prod μ).withDensity
        (fun f ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l)) := by
  have hP := Measure.withDensity_rnDeriv_eq P (μ.prod μ) hPQ
  have hsf : ∀ _ : Fin d, SigmaFinite ((μ.prod μ).withDensity (P.rnDeriv (μ.prod μ))) :=
    fun _ ↦ by rw [hP]; infer_instance
  rw [← @TauCeti.pi_withDensity (Fin d) _ (fun _ ↦ α × α) _ (fun _ ↦ μ.prod μ) _
    (fun _ ↦ P.rnDeriv (μ.prod μ)) (fun _ ↦ Measure.measurable_rnDeriv _ _) hsf]
  congr 1; funext _; exact hP.symm

private lemma ae_rnDeriv_ne_top_pi (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    (P : Measure (α × α)) [SigmaFinite P] :
    ∀ᵐ f : Fin d → α × α ∂(Measure.pi fun _ : Fin d ↦ μ.prod μ),
      ∀ l : Fin d, P.rnDeriv (μ.prod μ) (f l) ≠ ⊤ := by
  rw [Filter.eventually_all]; intro l
  filter_upwards [(measurePreserving_eval (fun _ : Fin d ↦ μ.prod μ) l).quasiMeasurePreserving.ae
    (Measure.rnDeriv_lt_top P (μ.prod μ))] with f hf using hf.ne

/-- Radon--Nikodym derivative of $P^{\otimes d}$ with respect to $(\mu \otimes \mu)^{\otimes d}$.
-/
theorem rnDeriv_pi_prod (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ) :
    ∀ᵐ f : Fin d → α × α ∂(Measure.pi fun _ : Fin d ↦ μ.prod μ),
      ((Measure.pi fun _ : Fin d ↦ P).rnDeriv (Measure.pi fun _ : Fin d ↦ μ.prod μ) f).toReal =
        ∏ l : Fin d, likelihoodKernel μ P (f l) := by
  rw [pi_rnDeriv_eq_withDensity d hPQ]
  have hmeas : Measurable (fun f : Fin d → α × α ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l)) :=
    Finset.measurable_prod _ fun l _ ↦
      (Measure.measurable_rnDeriv P (μ.prod μ)).comp (measurable_pi_apply l)
  filter_upwards [Measure.rnDeriv_withDensity _ hmeas, ae_rnDeriv_ne_top_pi d P] with f hrn _
  rw [hrn, ENNReal.toReal_prod]; rfl

/-- Radon--Nikodym derivative of $P^{\otimes d}$ pushed forward along `arrowProdEquivProdArrow`.
-/
theorem rnDeriv_map_arrowProdEquivProdArrow (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ) :
    ∀ᵐ p : (Fin d → α) × (Fin d → α)
        ∂((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)),
      (((Measure.pi fun _ : Fin d ↦ P).map
        (MeasurableEquiv.arrowProdEquivProdArrow α α (Fin d))).rnDeriv
        ((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)) p).toReal =
        rowLikelihood d μ P p.1 p.2 := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin d)
  have hmp := measurePreserving_arrowProdEquivProdArrow α α (Fin d) (fun _ ↦ μ) (fun _ ↦ μ)
  have hmeas : Measurable (fun f : Fin d → α × α ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l)) :=
    Finset.measurable_prod _ fun l _ ↦
      (Measure.measurable_rnDeriv P (μ.prod μ)).comp (measurable_pi_apply l)
  have hmeas' : Measurable (fun p : (Fin d → α) × (Fin d → α) ↦
      ∏ l : Fin d, P.rnDeriv (μ.prod μ) (p.1 l, p.2 l)) :=
    Finset.measurable_prod _ fun l _ ↦ (Measure.measurable_rnDeriv P (μ.prod μ)).comp
      (((measurable_pi_apply l).comp measurable_fst).prodMk
        ((measurable_pi_apply l).comp measurable_snd))
  have hmap : (Measure.pi fun _ : Fin d ↦ P).map e =
      ((Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)).withDensity
        (fun p ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (p.1 l, p.2 l)) := by
    rw [pi_rnDeriv_eq_withDensity d hPQ, withDensity_map_measurableEquiv _ e hmeas, hmp.map_eq]; rfl
  change ∀ᵐ p ∂_, (((Measure.pi fun _ : Fin d ↦ P).map e).rnDeriv _ p).toReal = _
  rw [hmap]
  filter_upwards [Measure.rnDeriv_withDensity _ hmeas',
    (hmp.symm e).quasiMeasurePreserving.ae (ae_rnDeriv_ne_top_pi d P)] with p hrn _
  rw [hrn, ENNReal.toReal_prod, rowLikelihood_apply]; rfl

end RowLikelihood

/-! ### 2. Database Radon--Nikodym derivatives -/

section DatabaseRadonNikodym

variable {α : Type*} [MeasurableSpace α]

private lemma withDensity_finset_sum {X ι : Type*} [MeasurableSpace X] (ν : Measure X)
    (s : Finset ι) (g : ι → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∑ i ∈ s, ν.withDensity (g i) = ν.withDensity (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih,
      ← withDensity_add_right _ (Finset.measurable_sum s fun i _ ↦ hg i)]
    congr 1; ext x; rw [Pi.add_apply, Finset.sum_insert ha]

private lemma ae_rnDeriv_ne_top_nullDbMeasure (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    (P : Measure (α × α)) [SigmaFinite P] :
    ∀ᵐ z : DbPair α α n d ∂(nullDbMeasure n d (μ.prod μ)),
      ∀ i j : Fin n, ∀ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 j l) ≠ ⊤ := by
  rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
  rw [Filter.eventually_all]; intro l
  have hmp : MeasurePreserving (fun z : DbPair α α n d ↦ (z.1 i l, z.2 j l))
      (nullDbMeasure n d (μ.prod μ)) (μ.prod μ) := by
    have h := ((measurePreserving_eval (fun _ : Fin d ↦ μ) l).comp
      (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ) i)).prod
      ((measurePreserving_eval (fun _ : Fin d ↦ μ) l).comp
        (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ) j))
    rwa [← nullDbMeasure_prod_eq n d μ μ] at h
  filter_upwards [hmp.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top P (μ.prod μ))] with z hz
  exact hz.ne

private lemma measurable_prod_rnDeriv_db (n d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun z : DbPair α α n d ↦
      ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun l _ ↦
    (Measure.measurable_rnDeriv P (μ.prod μ)).comp
      (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((measurable_pi_apply l).comp ((measurable_pi_apply (π i)).comp measurable_snd)))

private lemma altDbMeasure_eq_withDensity (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ)
    (π : Equiv.Perm (Fin n)) :
    altDbMeasure n d P π = (nullDbMeasure n d (μ.prod μ)).withDensity (fun z : DbPair α α n d ↦
        ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) := by
  have hrow := pi_rnDeriv_eq_withDensity d hPQ
  have hmeas_row : Measurable (fun f : Fin d → α × α ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l)) :=
    Finset.measurable_prod _ fun l _ ↦
      (Measure.measurable_rnDeriv P (μ.prod μ)).comp (measurable_pi_apply l)
  have hsf : ∀ _ : Fin n, SigmaFinite ((Measure.pi fun _ : Fin d ↦ μ.prod μ).withDensity
      (fun f ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l))) := fun _ ↦ by rw [← hrow]; infer_instance
  have hpi : Measure.pi (fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ P) =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ.prod μ).withDensity
        (fun F ↦ ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (F i l)) := by
    rw [← @TauCeti.pi_withDensity (Fin n) _ (fun _ ↦ Fin d → α × α) _
      (fun _ ↦ Measure.pi fun _ : Fin d ↦ μ.prod μ) _
      (fun _ f ↦ ∏ l : Fin d, P.rnDeriv (μ.prod μ) (f l)) (fun _ ↦ hmeas_row) hsf]
    congr 1; funext _; exact hrow
  have hmeas_F : Measurable (fun F : Fin n → Fin d → α × α ↦
      ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (F i l)) :=
    Finset.measurable_prod _ fun i _ ↦ hmeas_row.comp (measurable_pi_apply i)
  have haligned : alignedDbMeasure n d P = (nullDbMeasure n d (μ.prod μ)).withDensity
      (fun z : DbPair α α n d ↦
        ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 i l)) := by
    rw [alignedDbMeasure_def, hpi, withDensity_map_measurableEquiv _ (rowPairToDbPair α α n d)
      hmeas_F, ← alignedDbMeasure_def, ← nullDbMeasure_def]; rfl
  rw [altDbMeasure_def, haligned, withDensity_map_measurableEquiv _ (rowPermuteDb π⁻¹)
    (by simpa using measurable_prod_rnDeriv_db n d μ P 1),
    (measurePreserving_rowPermuteDb_nullDbMeasure n d μ μ π⁻¹).map_eq]; rfl

/-- Radon--Nikodym derivative of `altDbMeasure n d P π` w.r.t. `nullDbMeasure n d (μ.prod μ)`. -/
theorem rnDeriv_altDbMeasure (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (π : Equiv.Perm (Fin n))
    (hPQ : P ≪ μ.prod μ) :
    ∀ᵐ z ∂(nullDbMeasure n d (μ.prod μ)),
      ((altDbMeasure n d P π).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal =
        ∏ i : Fin n, rowLikelihood d μ P (z.1 i) (z.2 (π i)) := by
  rw [altDbMeasure_eq_withDensity n d hPQ π]
  filter_upwards [Measure.rnDeriv_withDensity _ (measurable_prod_rnDeriv_db n d μ P π),
    ae_rnDeriv_ne_top_nullDbMeasure n d P] with z hrn hne
  have hne_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) ≠ ⊤ := fun i _ ↦
    ENNReal.prod_ne_top fun l _ ↦ hne i (π i) l
  rw [hrn, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [ENNReal.toReal_prod, rowLikelihood_apply]; rfl

/-- Radon--Nikodym derivative of `avgAltDbMeasure n d P` w.r.t. `nullDbMeasure n d (μ.prod μ)`. -/
theorem rnDeriv_avgAltDbMeasure (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ) :
    ∀ᵐ z ∂(nullDbMeasure n d (μ.prod μ)),
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal =
        (n.factorial : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, rowLikelihood d μ P (z.1 i) (z.2 (π i)) := by
  have hmeas_sum : Measurable (fun z : DbPair α α n d ↦ ∑ π : Equiv.Perm (Fin n),
      ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) :=
    Finset.measurable_sum _ fun π _ ↦ measurable_prod_rnDeriv_db n d μ P π
  have hmeas_avg : Measurable (fun z : DbPair α α n d ↦ (n.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin n),
        ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) :=
    measurable_const.mul hmeas_sum
  have havg : avgAltDbMeasure n d P = (nullDbMeasure n d (μ.prod μ)).withDensity (fun z ↦
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        ∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) := by
    rw [avgAltDbMeasure_def]; simp_rw [altDbMeasure_eq_withDensity n d hPQ]
    rw [withDensity_finset_sum _ _ _ (measurable_prod_rnDeriv_db n d μ P),
      ← withDensity_smul _ hmeas_sum]; rfl
  rw [havg]
  filter_upwards [Measure.rnDeriv_withDensity _ hmeas_avg,
    ae_rnDeriv_ne_top_nullDbMeasure n d P] with z hrn hne
  have hterm_ne : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (∏ i : Fin n, ∏ l : Fin d, P.rnDeriv (μ.prod μ) (z.1 i l, z.2 (π i) l)) ≠ ⊤ :=
    fun π _ ↦ ENNReal.prod_ne_top fun i _ ↦ ENNReal.prod_ne_top fun l _ ↦ hne i (π i) l
  rw [hrn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hterm_ne]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_; rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [ENNReal.toReal_prod, rowLikelihood_apply]; rfl

end DatabaseRadonNikodym

/-! ### 3. Ingster--Suslina double-permutation expansion -/

section DoublePermutationExpansion

variable {α : Type*} [MeasurableSpace α]

private lemma memLp_finset_sum {X ι E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {p : ℝ≥0∞} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, MemLp (f i) p ν) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pairwise kernel product $\mathsf{Z}_i(\pi, \pi') = \mathsf{L}(X_i, Y_{\pi i})
\mathsf{L}(X_i, Y_{\pi' i})$ at row index `i : Fin n`. -/
noncomputable def pairKernelProd {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (z : DbPair α α n d) (i : Fin n) : ℝ :=
  rowLikelihood d μ P (z.1 i) (z.2 (π i)) * rowLikelihood d μ P (z.1 i) (z.2 (π' i))

/-- Definitional unfolding of `pairKernelProd`. -/
theorem pairKernelProd_def {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) :
    pairKernelProd d μ P π π' = fun z i ↦
      rowLikelihood d μ P (z.1 i) (z.2 (π i)) * rowLikelihood d μ P (z.1 i) (z.2 (π' i)) := by rfl

/-- Pointwise evaluation of `pairKernelProd`. -/
@[simp, grind =]
theorem pairKernelProd_apply {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (z : DbPair α α n d) (i : Fin n) :
    pairKernelProd d μ P π π' z i =
      rowLikelihood d μ P (z.1 i) (z.2 (π i)) * rowLikelihood d μ P (z.1 i) (z.2 (π' i)) := by rfl

/-- `pairKernelProd` is everywhere nonnegative. -/
theorem pairKernelProd_nonneg {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (z : DbPair α α n d) (i : Fin n) :
    0 ≤ pairKernelProd d μ P π π' z i :=
  mul_nonneg (rowLikelihood_nonneg d μ P _ _) (rowLikelihood_nonneg d μ P _ _)

private lemma measurable_rowLikelihood_coord {n : ℕ} (d : ℕ) (μ : Measure α)
    (P : Measure (α × α)) (i j : Fin n) :
    Measurable (fun z : DbPair α α n d ↦ rowLikelihood d μ P (z.1 i) (z.2 j)) :=
  (measurable_rowLikelihood d μ P).comp
    (((measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : DbPair α α n d → _))).prodMk
      ((measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : DbPair α α n d → _))))

/-- `fun z ↦ pairKernelProd d μ P π π' z i` is measurable. -/
theorem measurable_pairKernelProd {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (i : Fin n) :
    Measurable (fun z : DbPair α α n d ↦ pairKernelProd d μ P π π' z i) :=
  (measurable_rowLikelihood_coord d μ P i (π i)).mul
    (measurable_rowLikelihood_coord d μ P i (π' i))

/-- `∏ i ∈ s, rowLikelihood d μ P (z.1 i) (z.2 (π i))` belongs to $L^2(\mathbb{P}_{\mathcal{H}_0})$.
-/
theorem memLp_prod_rowLikelihood_finset {n : ℕ} (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    MemLp (fun z : DbPair α α n d ↦ ∏ i ∈ s, rowLikelihood d μ P (z.1 i) (z.2 (π i))) 2
      (nullDbMeasure n d (μ.prod μ)) := by
  let f : DbPair α α n d → ℝ := fun z ↦ ∏ i ∈ s, rowLikelihood d μ P (z.1 i) (z.2 i)
  rw [show (fun z : DbPair α α n d ↦ ∏ i ∈ s, rowLikelihood d μ P (z.1 i) (z.2 (π i))) =
      f ∘ ⇑(rowPermuteDb (α := α) (β := α) (n := n) (d := d) π) from
    funext fun z ↦ by simp [f, rowPermuteDb_apply]]
  refine MemLp.comp_measurePreserving ?_ (measurePreserving_rowPermuteDb_nullDbMeasure n d μ μ π)
  have hf_meas : Measurable f :=
    Finset.measurable_prod s fun i _ ↦ measurable_rowLikelihood_coord d μ P i i
  rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
  let νd := (Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)
  have hmp : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → α) (Fin d → α) (Fin n))
      (Measure.pi fun _ : Fin n ↦ νd) (nullDbMeasure n d (μ.prod μ)) := by
    have h := measurePreserving_arrowProdEquivProdArrow (Fin d → α) (Fin d → α) (Fin n)
      (fun _ ↦ Measure.pi fun _ : Fin d ↦ μ) (fun _ ↦ Measure.pi fun _ : Fin d ↦ μ)
    rwa [← nullDbMeasure_prod_eq n d μ μ] at h
  rw [← hmp.map_eq, integrable_map_measure (hf_meas.pow_const 2).aestronglyMeasurable
    hmp.measurable.aemeasurable]
  have hfactor : ∀ i : Fin n, Integrable (fun p : (Fin d → α) × (Fin d → α) ↦
      if i ∈ s then rowLikelihood d μ P p.1 p.2 ^ 2 else 1) νd := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [hi] using integrable_sq_rowLikelihood d hmem
    · simp [hi]
  refine (Integrable.fintype_prod hfactor).congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply, f]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow]; rfl

/-- `∏ i ∈ s, pairKernelProd d μ P π π' z i` is integrable under `nullDbMeasure n d (μ.prod μ)`.
-/
theorem integrable_prod_pairKernelProd_finset (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (π π' : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    Integrable (fun z : DbPair α α n d ↦ ∏ i ∈ s, pairKernelProd d μ P π π' z i)
      (nullDbMeasure n d (μ.prod μ)) := by
  refine (memLp_one_iff_integrable.mp ((memLp_prod_rowLikelihood_finset d hmem π s).mul
    (memLp_prod_rowLikelihood_finset d hmem π' s))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply, pairKernelProd_apply, Finset.prod_mul_distrib]

/-- `∏ i : Fin n, pairKernelProd d μ P π π' z i` is integrable under `nullDbMeasure n d (μ.prod μ)`.
-/
theorem integrable_prod_pairKernelProd (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (π π' : Equiv.Perm (Fin n)) :
    Integrable (fun z : DbPair α α n d ↦ ∏ i : Fin n, pairKernelProd d μ P π π' z i)
      (nullDbMeasure n d (μ.prod μ)) :=
  integrable_prod_pairKernelProd_finset n d hmem π π' Finset.univ

/-- The mixture likelihood ratio belongs to $L^2(\mathbb{P}_{\mathcal{H}_0})$. -/
theorem memLp_rnDeriv_avgAltDbMeasure (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    MemLp (fun z : DbPair α α n d ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal) 2
      (nullDbMeasure n d (μ.prod μ)) :=
  ((memLp_finset_sum Finset.univ fun π _ ↦
      memLp_prod_rowLikelihood_finset d hmem π Finset.univ).const_smul (n.factorial : ℝ)⁻¹).ae_eq
    ((rnDeriv_avgAltDbMeasure n d hPQ).mono fun _ h ↦ h.symm)

/-- Square-integrability of the mixture likelihood ratio under `nullDbMeasure n d (μ.prod μ)`. -/
theorem integrable_sq_rnDeriv_avgAltDbMeasure (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    Integrable (fun z : DbPair α α n d ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2)
      (nullDbMeasure n d (μ.prod μ)) :=
  (memLp_two_iff_integrable_sq
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable)).mp
    (memLp_rnDeriv_avgAltDbMeasure n d hPQ hmem)

/-- **Ingster--Suslina double-permutation expansion**:
$\mathbb{E}_{\mathcal{H}_0}[\mathsf{L}_n^2] = (n!)^{-2} \sum_{\pi, \pi' \in \mathfrak{S}_n}
\mathbb{E}_{\mathcal{H}_0}[\prod_i \mathsf{Z}_i(\pi, \pi')]$. -/
theorem integral_sq_rnDeriv_avgAlt_eq_double_sum (n d : ℕ) {μ : Measure α}
    [IsProbabilityMeasure μ] {P : Measure (α × α)} [IsProbabilityMeasure P]
    (hPQ : P ≪ μ.prod μ) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2
        ∂(nullDbMeasure n d (μ.prod μ)) =
      ((n.factorial : ℝ) ^ 2)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), ∑ π' : Equiv.Perm (Fin n),
          ∫ z, ∏ i : Fin n, pairKernelProd d μ P π π' z i ∂(nullDbMeasure n d (μ.prod μ)) := by
  have hae : (fun z : DbPair α α n d ↦
      ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2) =ᵐ[
        nullDbMeasure n d (μ.prod μ)]
      fun z ↦ ((n.factorial : ℝ) ^ 2)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑ π' : Equiv.Perm (Fin n),
        ∏ i : Fin n, pairKernelProd d μ P π π' z i := by
    filter_upwards [rnDeriv_avgAltDbMeasure n d hPQ] with z hz
    rw [hz, mul_pow, inv_pow,
      pow_two (∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, rowLikelihood d μ P (z.1 i) (z.2 (π i))),
      Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun π' _ ↦ ?_
    simp [pairKernelProd_apply, Finset.prod_mul_distrib]
  rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum _ fun π _ ↦
    integrable_finsetSum _ fun π' _ ↦ integrable_prod_pairKernelProd n d hmem π π']
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  exact integral_finsetSum _ fun π' _ ↦ integrable_prod_pairKernelProd n d hmem π π'

end DoublePermutationExpansion

/-! ### 4. Cycle-orbit factorization, Fubini independence, and shift invariance -/

section CycleOrbitFactorization

variable {α : Type*} [MeasurableSpace α]

/-- The finite set of disjoint cycle orbits of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permOrbits {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image σ.cycleOrbit

/-- Definitional unfolding of `permOrbits`. -/
theorem permOrbits_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permOrbits σ = Finset.univ.image σ.cycleOrbit := by rfl

/-- Membership in `permOrbits σ`. -/
@[simp, grind =]
theorem mem_permOrbits_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {O : Finset (Fin n)} :
    O ∈ permOrbits σ ↔ ∃ x : Fin n, σ.cycleOrbit x = O := by simp [permOrbits_def]

/-- Every orbit in `permOrbits σ` is nonempty (`1 ≤ O.card`). -/
theorem nonempty_of_mem_permOrbits {n : ℕ} {σ : Equiv.Perm (Fin n)} {O : Finset (Fin n)}
    (hO : O ∈ permOrbits σ) : O.Nonempty := by
  obtain ⟨x, rfl⟩ := mem_permOrbits_iff.mp hO; exact ⟨x, Equiv.Perm.self_mem_cycleOrbit σ x⟩

/-- Every orbit in `permOrbits σ` is closed under `σ`. -/
theorem apply_mem_of_mem_permOrbits {n : ℕ} {σ : Equiv.Perm (Fin n)} {O : Finset (Fin n)}
    (hO : O ∈ permOrbits σ) {i : Fin n} (hi : i ∈ O) : σ i ∈ O := by
  obtain ⟨x, rfl⟩ := mem_permOrbits_iff.mp hO
  rw [Equiv.Perm.mem_cycleOrbit_iff] at hi ⊢; exact Equiv.Perm.sameCycle_apply_right.mpr hi

/-- For any `O ∈ permOrbits σ`, the fiber `{i : Fin n | σ.cycleOrbit i = O}` equals `O`. -/
theorem filter_cycleOrbit_eq_self {n : ℕ} {σ : Equiv.Perm (Fin n)} {O : Finset (Fin n)}
    (hO : O ∈ permOrbits σ) : Finset.univ.filter (fun i : Fin n ↦ σ.cycleOrbit i = O) = O := by
  obtain ⟨x, rfl⟩ := mem_permOrbits_iff.mp hO; ext i
  simp [Equiv.Perm.cycleOrbit_eq_iff_sameCycle, Equiv.Perm.sameCycle_comm]

/-- Orbit-block product $\mathsf{Z}_O(\pi, \pi') = \prod_{i \in O} \mathsf{Z}_i(\pi, \pi')$. -/
noncomputable def orbitKernelProd {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) (z : DbPair α α n d) : ℝ :=
  ∏ i ∈ O, pairKernelProd d μ P π π' z i

/-- Definitional unfolding of `orbitKernelProd`. -/
theorem orbitKernelProd_def {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) :
    orbitKernelProd d μ P π π' O = fun z ↦ ∏ i ∈ O, pairKernelProd d μ P π π' z i := by rfl

/-- Pointwise evaluation of `orbitKernelProd`. -/
@[simp, grind =]
theorem orbitKernelProd_apply {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) (z : DbPair α α n d) :
    orbitKernelProd d μ P π π' O z = ∏ i ∈ O, pairKernelProd d μ P π π' z i := by rfl

/-- `orbitKernelProd` is everywhere nonnegative. -/
theorem orbitKernelProd_nonneg {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) (z : DbPair α α n d) :
    0 ≤ orbitKernelProd d μ P π π' O z :=
  Finset.prod_nonneg fun i _ ↦ pairKernelProd_nonneg d μ P π π' z i

/-- `orbitKernelProd d μ P π π' O` is measurable. -/
theorem measurable_orbitKernelProd {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) :
    Measurable (orbitKernelProd d μ P π π' O) :=
  Finset.measurable_prod O fun i _ ↦ measurable_pairKernelProd d μ P π π' i

/-- `orbitKernelProd d μ P π π' O` is integrable under `nullDbMeasure n d (μ.prod μ)`. -/
theorem integrable_orbitKernelProd (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) :
    Integrable (orbitKernelProd d μ P π π' O) (nullDbMeasure n d (μ.prod μ)) := by
  simpa only [orbitKernelProd_def] using integrable_prod_pairKernelProd_finset n d hmem π π' O

/-- Cycle-orbit partition identity for `pairKernelProd`. -/
theorem prod_pairKernelProd_eq_prod_orbits {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (z : DbPair α α n d) :
    ∏ i : Fin n, pairKernelProd d μ P π π' z i =
      ∏ O ∈ permOrbits (π⁻¹ * π'), orbitKernelProd d μ P π π' O z := by
  let σ := π⁻¹ * π'
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), σ.cycleOrbit i ∈ permOrbits σ := fun i _ ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun i ↦ pairKernelProd d μ P π π' z i)]
  refine Finset.prod_congr rfl fun O hO ↦ ?_
  rw [orbitKernelProd_apply, filter_cycleOrbit_eq_self hO]

private lemma orbitKernelProd_rowPermuteDb {n : ℕ} (d : ℕ) (μ : Measure α) (P : Measure (α × α))
    (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) (z : DbPair α α n d) :
    orbitKernelProd d μ P 1 (π⁻¹ * π') O (rowPermuteDb π z) =
      orbitKernelProd d μ P π π' O z := by
  simp only [orbitKernelProd_apply, pairKernelProd_apply, rowPermuteDb_apply, Equiv.Perm.one_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpi : (π * (π⁻¹ * π')) i = π' i := by simp
  rw [Equiv.Perm.mul_apply] at hpi; rw [hpi]

/-- **Shift invariance**: the null expectation of `orbitKernelProd` depends only on `π⁻¹ * π'`. -/
theorem integral_orbitKernelProd_eq_one_left (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    (P : Measure (α × α)) (π π' : Equiv.Perm (Fin n)) (O : Finset (Fin n)) :
    ∫ z, orbitKernelProd d μ P π π' O z ∂(nullDbMeasure n d (μ.prod μ)) =
      ∫ z, orbitKernelProd d μ P 1 (π⁻¹ * π') O z ∂(nullDbMeasure n d (μ.prod μ)) := by
  rw [← (measurePreserving_rowPermuteDb_nullDbMeasure n d μ μ π).integral_comp'
    (orbitKernelProd d μ P 1 (π⁻¹ * π') O)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    (orbitKernelProd_rowPermuteDb d μ P π π' O z).symm)

/-- **Orbit-block Fubini independence**: under `nullDbMeasure n d (μ.prod μ)`, the expectation of
$\prod_i \mathsf{Z}_i(\pi, \pi')$ factors as the product of orbit expectations over
`permOrbits (π⁻¹ * π')`. -/
theorem integral_prod_pairKernelProd_eq_prod_orbits (n d : ℕ) {μ : Measure α}
    [IsProbabilityMeasure μ] (P : Measure (α × α)) (π π' : Equiv.Perm (Fin n)) :
    ∫ z, ∏ i : Fin n, pairKernelProd d μ P π π' z i ∂(nullDbMeasure n d (μ.prod μ)) =
      ∏ O ∈ permOrbits (π⁻¹ * π'),
        ∫ z, orbitKernelProd d μ P π π' O z ∂(nullDbMeasure n d (μ.prod μ)) := by
  classical
  let σ : Equiv.Perm (Fin n) := π⁻¹ * π'
  let c : Fin n → permOrbits σ := fun i ↦
    ⟨σ.cycleOrbit i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let νd := (Measure.pi fun _ : Fin d ↦ μ).prod (Measure.pi fun _ : Fin d ↦ μ)
  let M : (O : permOrbits σ) → Measure ({i : Fin n // c i = O} → (Fin d → α) × (Fin d → α)) :=
    fun _ ↦ Measure.pi fun _ ↦ νd
  let eDb := MeasurableEquiv.arrowProdEquivProdArrow (Fin d → α) (Fin d → α) (Fin n)
  have hmp_eDb : MeasurePreserving eDb (Measure.pi fun _ : Fin n ↦ νd)
      (nullDbMeasure n d (μ.prod μ)) := by
    have h := measurePreserving_arrowProdEquivProdArrow (Fin d → α) (Fin d → α) (Fin n)
      (fun _ ↦ Measure.pi fun _ : Fin d ↦ μ) (fun _ ↦ Measure.pi fun _ : Fin d ↦ μ)
    rwa [← nullDbMeasure_prod_eq n d μ μ] at h
  let proj : (Fin n → (Fin d → α) × (Fin d → α)) →
      (O : permOrbits σ) → {i : Fin n // c i = O} → (Fin d → α) × (Fin d → α) :=
    fun u _ i ↦ u i.1
  have hmp_proj : MeasurePreserving proj (Measure.pi fun _ : Fin n ↦ νd) (Measure.pi M) :=
    TauCeti.measurePreserving_pi_fiberwise c (fun _ ↦ νd) M (fun _ ↦ MeasurePreserving.id _)
  have hc_apply : ∀ i : Fin n, c (σ i) = c i := fun i ↦ Subtype.ext <|
    Equiv.Perm.cycleOrbit_eq_iff_sameCycle.mpr
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  have hc_iff : ∀ (O : permOrbits σ) (i : Fin n), i ∈ O.1 ↔ c i = O := fun O i ↦ by
    obtain ⟨x, hx⟩ := mem_permOrbits_iff.mp O.2
    rw [Subtype.ext_iff, ← hx, Equiv.Perm.mem_cycleOrbit_iff,
      Equiv.Perm.cycleOrbit_eq_iff_sameCycle, Equiv.Perm.sameCycle_comm]
  let g : (O : permOrbits σ) →
      ({i : Fin n // c i = O} → (Fin d → α) × (Fin d → α)) → ℝ := fun O v ↦
    ∏ i : {i : Fin n // c i = O}, rowLikelihood d μ P (v i).1 (v i).2 *
      rowLikelihood d μ P (v i).1 (v (⟨σ i.1, (hc_apply i.1).trans i.2⟩ : {i : Fin n // c i = O})).2
  let heval (O : permOrbits σ) (j : {i : Fin n // c i = O}) :
      Measurable (fun v : {i : Fin n // c i = O} → (Fin d → α) × (Fin d → α) ↦ v j) :=
    measurable_pi_apply j
  have hg_meas : ∀ O : permOrbits σ, Measurable (g O) := fun O ↦ by
    dsimp only [g]; refine Finset.measurable_prod _ fun i _ ↦ Measurable.mul ?_ ?_
    · exact (measurable_rowLikelihood d μ P).comp
        ((measurable_fst.comp (heval O i)).prodMk (measurable_snd.comp (heval O i)))
    · exact (measurable_rowLikelihood d μ P).comp
        ((measurable_fst.comp (heval O i)).prodMk
          (measurable_snd.comp (heval O ⟨σ i.1, (hc_apply i.1).trans i.2⟩)))
  let hevalOuter (O : permOrbits σ) : Measurable (fun U : (O' : permOrbits σ) →
      {i : Fin n // c i = O'} → (Fin d → α) × (Fin d → α) ↦ U O) := measurable_pi_apply O
  have horb_eq : ∀ (O : permOrbits σ) (u : Fin n → (Fin d → α) × (Fin d → α)),
      orbitKernelProd d μ P 1 σ O.1 (eDb u) = g O (proj u O) := fun O u ↦ by
    simp only [orbitKernelProd_apply, pairKernelProd_apply, Equiv.Perm.one_apply]
    refine Finset.prod_bij (fun i hi ↦ (⟨i, (hc_iff O i).mp hi⟩ : {i : Fin n // c i = O}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, (hc_iff O j.1).mpr j.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  have h1 : ∫ z, ∏ i : Fin n, pairKernelProd d μ P π π' z i ∂(nullDbMeasure n d (μ.prod μ)) =
      ∫ z, ∏ O ∈ permOrbits σ, orbitKernelProd d μ P 1 σ O z ∂(nullDbMeasure n d (μ.prod μ)) := by
    rw [← (measurePreserving_rowPermuteDb_nullDbMeasure n d μ μ π).integral_comp'
      (fun z ↦ ∏ O ∈ permOrbits σ, orbitKernelProd d μ P 1 σ O z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [prod_pairKernelProd_eq_prod_orbits]
    exact Finset.prod_congr rfl fun O _ ↦ (orbitKernelProd_rowPermuteDb d μ P π π' O z).symm
  have hprod_meas : Measurable (fun U : (O : permOrbits σ) → {i : Fin n // c i = O} →
      (Fin d → α) × (Fin d → α) ↦ ∏ O : permOrbits σ, g O (U O)) :=
    Finset.measurable_prod _ fun O _ ↦ (hg_meas O).comp (hevalOuter O)
  have hLHS : ∫ z, ∏ i : Fin n, pairKernelProd d μ P π π' z i ∂(nullDbMeasure n d (μ.prod μ)) =
      ∏ O : permOrbits σ, ∫ v, g O v ∂(M O) := by
    rw [h1, ← hmp_eDb.integral_comp' (fun z ↦ ∏ O ∈ permOrbits σ, orbitKernelProd d μ P 1 σ O z)]
    have hrew : (fun u : Fin n → (Fin d → α) × (Fin d → α) ↦
        ∏ O ∈ permOrbits σ, orbitKernelProd d μ P 1 σ O (eDb u)) =
        (fun U ↦ ∏ O : permOrbits σ, g O (U O)) ∘ proj := by
      ext u; dsimp only [Function.comp_apply]; rw [← Finset.prod_coe_sort (permOrbits σ)]
      exact Finset.prod_congr rfl fun O _ ↦ horb_eq O u
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hrew)),
      hmp_proj.hasLaw.integral_comp hprod_meas.aestronglyMeasurable]
    exact integral_fintype_prod_eq_prod g
  have hterm : ∀ O : permOrbits σ, ∫ v, g O v ∂(M O) =
      ∫ z, orbitKernelProd d μ P π π' O.1 z ∂(nullDbMeasure n d (μ.prod μ)) := fun O ↦ by
    rw [integral_orbitKernelProd_eq_one_left n d P π π' O.1,
      ← hmp_eDb.integral_comp' (orbitKernelProd d μ P 1 σ O.1)]
    have hrew : (fun u ↦ orbitKernelProd d μ P 1 σ O.1 (eDb u)) =
        (fun U ↦ g O (U O)) ∘ proj := funext fun u ↦ horb_eq O u
    rw [hrew, hmp_proj.hasLaw.integral_comp (f := fun U ↦ g O (U O))
      ((hg_meas O).comp (hevalOuter O)).aestronglyMeasurable]
    exact (integral_comp_eval (μ := M) (hg_meas O).aestronglyMeasurable).symm
  rw [hLHS, ← Finset.prod_coe_sort (permOrbits σ)]
  exact Finset.prod_congr rfl fun O _ ↦ hterm O

end CycleOrbitFactorization

/-! ### 5. Single-orbit expectation and operator trace (`lem:secoLOrbit`) -/

section OrbitTraceLemma

variable {α : Type*} [MeasurableSpace α]

private lemma orbit_pow_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) :
    Function.Injective (fun j : Fin (σ.cycleLength x₀) ↦ (σ ^ (j : ℕ)) x₀) := by
  intro i j hij; dsimp only at hij; ext; by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have heq : (σ ^ ((j : ℕ) - (i : ℕ))) x₀ = x₀ := (σ ^ (i : ℕ)).injective
    (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hij])
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    ((Equiv.Perm.pow_apply_eq_self_iff_cycleLength_dvd σ x₀ _).mp heq)
  omega

private lemma cycleOrbit_eq_map_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) :
    σ.cycleOrbit x₀ = Finset.univ.map
      ⟨fun j : Fin (σ.cycleLength x₀) ↦ (σ ^ (j : ℕ)) x₀, orbit_pow_inj σ x₀⟩ := by
  ext y
  simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨(j : ℕ), by simpa using hj⟩⟩
  subst hk
  have hd_pos : (0 : ℤ) < (σ.cycleLength x₀ : ℤ) := Nat.cast_pos.mpr (σ.cycleLength_pos x₀)
  let r : ℕ := (k % (σ.cycleLength x₀ : ℤ)).toNat
  refine ⟨⟨r, by have := Int.emod_lt_of_pos k hd_pos; omega⟩, ?_⟩
  have hk_eq : k = (r : ℤ) + (σ.cycleLength x₀ : ℤ) * (k / (σ.cycleLength x₀ : ℤ)) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hd_pos.ne')]
    exact (Int.emod_add_mul_ediv k (σ.cycleLength x₀ : ℤ)).symm
  have hper : (σ ^ ((σ.cycleLength x₀ : ℤ) * (k / (σ.cycleLength x₀ : ℤ)))) x₀ = x₀ := by
    rw [zpow_mul, zpow_natCast]
    exact Function.IsFixedPt.perm_zpow (Equiv.Perm.pow_cycleLength_apply σ x₀) _
  conv_rhs => rw [hk_eq, zpow_add, Equiv.Perm.mul_apply, hper, zpow_natCast]

private lemma orbit_apply_pow_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n)
    [NeZero (σ.cycleLength x₀)] (j : Fin (σ.cycleLength x₀)) :
    σ ((σ ^ (j : ℕ)) x₀) = (σ ^ ((j + 1 : Fin (σ.cycleLength x₀)) : ℕ)) x₀ := by
  have h1 : ((1 : Fin (σ.cycleLength x₀)) : ℕ) = 1 % σ.cycleLength x₀ := Fin.val_one' _
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
  · have hv : ((j + 1 : Fin (σ.cycleLength x₀)) : ℕ) = j.1 + 1 := by
      rw [Fin.val_add, h1, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
    rw [hv, pow_succ', Equiv.Perm.mul_apply]
  · have heq' : j.1 + 1 = σ.cycleLength x₀ := heq
    have hv : ((j + 1 : Fin (σ.cycleLength x₀)) : ℕ) = 0 := by
      rw [Fin.val_add, h1, Nat.add_mod_mod, heq', Nat.mod_self]
    rw [hv, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', heq',
      Equiv.Perm.pow_cycleLength_apply]

private lemma integral_orbitKernelProd_one_eq_pow (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ]
    (P : Measure (α × α)) (σ : Equiv.Perm (Fin n)) (O : Finset (Fin n)) :
    ∫ z, orbitKernelProd d μ P 1 σ O z ∂(nullDbMeasure n d (μ.prod μ)) =
      (∫ p : (Fin n → α) × (Fin n → α),
        ∏ i ∈ O, (likelihoodKernel μ P (p.1 i, p.2 i) * likelihoodKernel μ P (p.1 i, p.2 (σ i)))
        ∂((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))) ^ d := by
  let eSwap : ((_ : Fin d) × Fin n) ≃ ((_ : Fin n) × Fin d) :=
    ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.2, p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hT : MeasurePreserving (fun (f : Fin d → Fin n → α) i l ↦ f l i)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin d ↦ μ) := by
    have hcomp := (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin d) ↦ μ)).comp
      ((measurePreserving_piCongrLeft (fun _ : (_ : Fin n) × Fin d ↦ μ) eSwap).comp
        (TauCeti.measurePreserving_piCurry (fun (_ : Fin d) (_ : Fin n) ↦ μ)).symm)
    have hfun : ⇑(MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) ↦ α)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : (_ : Fin n) × Fin d ↦ α) eSwap) ∘
        ⇑(MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin n) ↦ α)).symm =
        fun (f : Fin d → Fin n → α) i l ↦ f l i := by
      funext f i l; rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.coe_piCurry]
      exact (Equiv.piCongrLeft_apply_apply (fun _ : (_ : Fin n) × Fin d ↦ α) eSwap _
        ⟨l, i⟩).trans (MeasurableEquiv.piCurry_symm_apply _ f ⟨l, i⟩)
    rwa [hfun] at hcomp
  have hmp : MeasurePreserving (fun u : Fin d → (Fin n → α) × (Fin n → α) ↦
      ((fun i l ↦ (u l).1 i, fun i l ↦ (u l).2 i) : DbPair α α n d))
      (Measure.pi fun _ : Fin d ↦
        (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (nullDbMeasure n d (μ.prod μ)) := by
    have h := (hT.prod hT).comp (measurePreserving_arrowProdEquivProdArrow (Fin n → α)
      (Fin n → α) (Fin d) (fun _ ↦ Measure.pi fun _ : Fin n ↦ μ)
      (fun _ ↦ Measure.pi fun _ : Fin n ↦ μ))
    rwa [← nullDbMeasure_prod_eq n d μ μ] at h
  have hrew : ∀ u : Fin d → (Fin n → α) × (Fin n → α),
      orbitKernelProd d μ P 1 σ O (fun i l ↦ (u l).1 i, fun i l ↦ (u l).2 i) =
        ∏ l : Fin d, ∏ i ∈ O, (likelihoodKernel μ P ((u l).1 i, (u l).2 i) *
          likelihoodKernel μ P ((u l).1 i, (u l).2 (σ i))) := fun u ↦ by
    simp only [orbitKernelProd_apply, pairKernelProd_apply, Equiv.Perm.one_apply,
      rowLikelihood_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_comm
  rw [← hmp.hasLaw.integral_comp (measurable_orbitKernelProd d μ P 1 σ O).aestronglyMeasurable]
  simp_rw [Function.comp_apply, hrew]
  rw [integral_fintype_prod_eq_pow (fun p : (Fin n → α) × (Fin n → α) ↦ ∏ i ∈ O,
      (likelihoodKernel μ P (p.1 i, p.2 i) * likelihoodKernel μ P (p.1 i, p.2 (σ i)))),
    Fintype.card_fin]

private lemma integrable_cyclic_likelihoodKernel {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (k : ℕ) [NeZero k] :
    Integrable (fun p : (Fin k → α) × (Fin k → α) ↦ ∏ j : Fin k,
      (likelihoodKernel μ P (p.1 j, p.2 j) * likelihoodKernel μ P (p.1 j, p.2 (j + 1))))
      ((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)) := by
  let νk := (Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)
  have hmem0 : MemLp (fun p : (Fin k → α) × (Fin k → α) ↦ rowLikelihood k μ P p.1 p.2) 2 νk :=
    memLp_rowLikelihood k hmem
  let eShift : Fin k ≃ Fin k := Equiv.addRight (1 : Fin k)
  let ePerm := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ α) eShift.symm
  have hmpShift : MeasurePreserving (fun p : (Fin k → α) × (Fin k → α) ↦ (p.1, ePerm p.2))
      νk νk :=
    (MeasurePreserving.id _).prod (measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ) eShift.symm)
  have hcomp : (fun p : (Fin k → α) × (Fin k → α) ↦ rowLikelihood k μ P p.1 (fun j ↦ p.2 (j + 1))) =
      (fun p : (Fin k → α) × (Fin k → α) ↦ rowLikelihood k μ P p.1 p.2) ∘
        fun p ↦ (p.1, ePerm p.2) := by
    ext ⟨x, y⟩; simp only [Function.comp_apply, rowLikelihood_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hy : ePerm y j = y (j + 1) := by
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin k ↦ α) eShift.symm y (eShift j)
      rwa [Equiv.symm_apply_apply] at h
    rw [hy]
  refine (memLp_one_iff_integrable.mp (hmem0.mul (hcomp ▸ hmem0.comp_measurePreserving
    hmpShift))).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [Pi.mul_apply, rowLikelihood_apply, Finset.prod_mul_distrib]

private noncomputable def cycleProd (r : ℕ) (K M : α × α → ℝ) (y : Fin (r + 2) → α) : ℝ :=
  (∏ j : Fin (r + 1), K (y j.castSucc, y j.succ)) * M (y (Fin.last (r + 1)), y 0)

omit [MeasurableSpace α] in
private lemma cycleProd_nonneg (r : ℕ) {K M : α × α → ℝ} (hK : ∀ q, 0 ≤ K q) (hM : ∀ q, 0 ≤ M q)
    (y : Fin (r + 2) → α) : 0 ≤ cycleProd r K M y :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hK _) (hM _)

private lemma measurable_cycleProd (r : ℕ) {K M : α × α → ℝ}
    (hK : Measurable K) (hM : Measurable M) : Measurable (cycleProd r K M) :=
  (Finset.measurable_prod _ fun j _ ↦
    hK.comp ((measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ))).mul
    (hM.comp ((measurable_pi_apply (Fin.last (r + 1))).prodMk (measurable_pi_apply 0)))

omit [MeasurableSpace α] in
private lemma cycleProd_finCons (r : ℕ) (K M : α × α → ℝ) (a : α) (w : Fin (r + 2) → α) :
    cycleProd (r + 1) K M (Fin.cons a w) = (∏ j : Fin (r + 1), K (w j.castSucc, w j.succ)) *
      (M (w (Fin.last (r + 1)), a) * K (a, w 0)) := by
  rw [cycleProd, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, ← Fin.succ_last, Fin.cons_zero, Fin.cons_succ]
  ring

omit [MeasurableSpace α] in
private lemma prod_cycle_eq_cycleProd (r : ℕ) (K : α × α → ℝ) (y : Fin (r + 2) → α) :
    ∏ j : Fin (r + 2), K (y j, y (j + 1)) = cycleProd r K K y := by
  rw [Fin.prod_univ_castSucc, cycleProd]; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (j.castSucc + 1 : Fin (r + 2)) = j.succ from Fin.ext (by simp)]
  · rw [show (Fin.last (r + 1) + 1 : Fin (r + 2)) = 0 from Fin.ext (by simp)]

private lemma ae_nonneg_compKernelL2 {μ : Measure α} [IsProbabilityMeasure μ]
    {K M : Lp ℝ 2 (μ.prod μ)} {K_m M_m : α × α → ℝ}
    (hK_nn : ∀ q, 0 ≤ K_m q) (hM_nn : ∀ q, 0 ≤ M_m q)
    (hK_ae : (K : α × α → ℝ) =ᵐ[μ.prod μ] K_m) (hM_ae : (M : α × α → ℝ) =ᵐ[μ.prod μ] M_m) :
    (compKernelL2 M K : α × α → ℝ) =ᵐ[μ.prod μ]
      fun q ↦ max 0 ((Lp.aestronglyMeasurable (compKernelL2 M K)).mk (compKernelL2 M K) q) := by
  have hM_s := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
    (Measure.ae_ae_of_ae_prod hM_ae)
  have hK_s := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK_ae))
  filter_upwards [coeFn_compKernelL2 M K, (Lp.aestronglyMeasurable (compKernelL2 M K)).ae_eq_mk,
    hM_s, hK_s] with q hcomp hmk hMq hKq
  have h0 : 0 ≤ (compKernelL2 M K : α × α → ℝ) q := by
    rw [hcomp]; refine integral_nonneg_of_ae ?_
    filter_upwards [hMq, hKq] with a hMa hKa
    rw [show (M : α × α → ℝ) (q.1, a) = M_m (q.1, a) from hMa,
      show (K : α × α → ℝ) (a, q.2) = K_m (a, q.2) from hKa]
    exact mul_nonneg (hM_nn _) (hK_nn _)
  rw [hmk, max_eq_right (hmk ▸ h0)]

private lemma integrable_and_integral_cycleProd {μ : Measure α} [IsProbabilityMeasure μ] (r : ℕ) :
    ∀ (K M : Lp ℝ 2 (μ.prod μ)) (K_m M_m : α × α → ℝ),
      Measurable K_m → Measurable M_m → (∀ q, 0 ≤ K_m q) → (∀ q, 0 ≤ M_m q) →
      (K : α × α → ℝ) =ᵐ[μ.prod μ] K_m → (M : α × α → ℝ) =ᵐ[μ.prod μ] M_m →
      Integrable (cycleProd r K_m M_m) (Measure.pi fun _ : Fin (r + 2) ↦ μ) ∧
      ∫ y : Fin (r + 2) → α, cycleProd r K_m M_m y ∂(Measure.pi fun _ : Fin (r + 2) ↦ μ) =
        (hilbertSchmidtIntegralCLM M ∘L (hilbertSchmidtIntegralCLM K) ^ (r + 1)).operatorTrace := by
  induction r with
  | zero =>
    intro K M K_m M_m _ _ _ _ hK_ae hM_ae
    have hmp2 := measurePreserving_finTwoArrow μ
    have hrew : ∀ y : Fin 2 → α, cycleProd 0 K_m M_m y =
        M_m (MeasurableEquiv.finTwoArrow y).swap * K_m (MeasurableEquiv.finTwoArrow y) := fun y ↦ by
      simp [cycleProd, MeasurableEquiv.finTwoArrow]; ring
    have hae : (fun p : α × α ↦ M_m p.swap * K_m p) =ᵐ[μ.prod μ] fun p ↦ M p.swap * K p := by
      filter_upwards [(Measure.measurePreserving_swap (μ := μ)
        (ν := μ)).quasiMeasurePreserving.ae_eq_comp hM_ae, hK_ae] with p hpM hpK
      rw [show (M : α × α → ℝ) p.swap = M_m p.swap from hpM, hpK]
    have hint_m : Integrable (fun p : α × α ↦ M_m p.swap * K_m p) (μ.prod μ) :=
      (memLp_one_iff_integrable.mp (((Lp.memLp M).comp_measurePreserving
        (Measure.measurePreserving_swap (μ := μ) (ν := μ))).mul (Lp.memLp K))).congr hae.symm
    refine ⟨(hmp2.integrable_comp_of_integrable hint_m).congr
      (Filter.Eventually.of_forall fun y ↦ (hrew y).symm), ?_⟩
    simp_rw [hrew]
    rw [hmp2.integral_comp' (fun p : α × α ↦ M_m p.swap * K_m p), integral_congr_ae hae,
      ← PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM
        (K₁ := M) (K₂ := K), pow_one]
  | succ r ih =>
    intro K M K_m M_m hK_meas hM_meas hK_nn hM_nn hK_ae hM_ae
    let MK := compKernelL2 M K
    let MK_m : α × α → ℝ := fun q ↦ max 0 ((Lp.aestronglyMeasurable MK).mk MK q)
    have hMK_ae := ae_nonneg_compKernelL2 hK_nn hM_nn hK_ae hM_ae
    let νtail := Measure.pi fun _ : Fin (r + 2) ↦ μ
    let F : α × (Fin (r + 2) → α) → ℝ := fun q ↦ cycleProd (r + 1) K_m M_m (Fin.cons q.1 q.2)
    have hF_meas : Measurable F := (measurable_cycleProd (r + 1) hK_meas hM_meas).comp_finCons
    have hp := (TauCeti.measurePreserving_eval_pair (fun _ : Fin (r + 2) ↦ μ)
      (Fin.ext_iff.not.mpr (by simp) : (Fin.last (r + 1) : Fin (r + 2)) ≠ 0)).quasiMeasurePreserving
    have h_ae_w : ∀ᵐ w : Fin (r + 2) → α ∂νtail,
        Integrable (fun a ↦ M (w (Fin.last (r + 1)), a) * K (a, w 0)) μ ∧
        MK_m (w (Fin.last (r + 1)), w 0) = ∫ a, M (w (Fin.last (r + 1)), a) * K (a, w 0) ∂μ ∧
        (fun a ↦ F (a, w)) =ᵐ[μ] fun a ↦
          (∏ j : Fin (r + 1), K_m (w j.castSucc, w j.succ)) *
            (M (w (Fin.last (r + 1)), a) * K (a, w 0)) := by
      filter_upwards [hp.ae (ae_integrable_compKernel M K), hp.ae (coeFn_compKernelL2 M K),
        hp.ae hMK_ae, (measurePreserving_eval (fun _ : Fin (r + 2) ↦ μ)
          (Fin.last (r + 1))).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod hM_ae),
        (measurePreserving_eval (fun _ : Fin (r + 2) ↦ μ)
          (0 : Fin (r + 2))).quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_prod
          ((Measure.measurePreserving_swap (μ := μ)
            (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK_ae))] with w h1 h2 h3 h4 h5
      refine ⟨h1, h3.symm.trans h2, ?_⟩
      filter_upwards [h4, h5] with a hma hka
      dsimp only [F]; rw [cycleProd_finCons,
        show (M : α × α → ℝ) (w (Fin.last (r + 1)), a) = M_m (w (Fin.last (r + 1)), a) from hma,
        show (K : α × α → ℝ) (a, w 0) = K_m (a, w 0) from hka]
    have hIH := ih K MK K_m MK_m hK_meas
      (measurable_const.max (Lp.aestronglyMeasurable MK).stronglyMeasurable_mk.measurable)
      hK_nn (fun _ ↦ le_max_left 0 _) hK_ae hMK_ae
    have hinner : (fun w ↦ ∫ a, F (a, w) ∂μ) =ᵐ[νtail] cycleProd r K_m MK_m := by
      filter_upwards [h_ae_w] with w ⟨_, hmk_int, hae_a⟩
      rw [integral_congr_ae hae_a, integral_const_mul, ← hmk_int]; rfl
    have hF_int : Integrable F (μ.prod νtail) := by
      rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
      · filter_upwards [h_ae_w] with w ⟨hint, _, hae_a⟩; exact (hint.const_mul _).congr hae_a.symm
      · rw [show (fun w ↦ ∫ a, ‖F (a, w)‖ ∂μ) = fun w ↦ ∫ a, F (a, w) ∂μ from
          funext fun w ↦ integral_congr_ae (Filter.Eventually.of_forall fun a ↦
            Real.norm_of_nonneg (cycleProd_nonneg (r + 1) hK_nn hM_nn _))]
        exact hIH.1.congr hinner.symm
    have hpi_int : Integrable (cycleProd (r + 1) K_m M_m) (Measure.pi fun _ : Fin (r + 3) ↦ μ) := by
      have h0 := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 3) ↦ μ) 0).symm
      rw [← h0.map_eq, integrable_map_measure
        (measurable_cycleProd (r + 1) hK_meas hM_meas).aestronglyMeasurable
        h0.measurable.aemeasurable]
      exact hF_int.congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp_apply, F]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons])
    refine ⟨hpi_int, ?_⟩
    rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons μ (cycleProd (r + 1) K_m M_m)
      hF_int]
    change (∫ w, ∫ a, F (a, w) ∂μ ∂νtail) = _
    rw [integral_congr_ae hinner, hIH.2]; congr 1
    rw [show MK = compKernelL2 M K from rfl, hilbertSchmidtIntegralCLM_compKernelL2]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc, ← pow_succ']

private lemma cyclic_integral_K2_eq_operatorTrace {μ : Measure α} [IsProbabilityMeasure μ]
    {P : Measure (α × α)} (hswap : P.map Prod.swap = P)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) {k : ℕ} [NeZero k] (hk : 1 ≤ k) :
    ∫ p : (Fin k → α) × (Fin k → α), ∏ j : Fin k,
        (likelihoodKernel μ P (p.1 j, p.2 j) * likelihoodKernel μ P (p.1 j, p.2 (j + 1)))
      ∂((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)) =
      ((likelihoodIntegralCLM hmem) ^ (2 * k)).operatorTrace := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmp : MeasurePreserving (fun p : (Fin 1 → α) × (Fin 1 → α) ↦ (p.1 0, p.2 0))
        ((Measure.pi fun _ : Fin 1 ↦ μ).prod (Measure.pi fun _ : Fin 1 ↦ μ)) (μ.prod μ) :=
      (measurePreserving_eval _ 0).prod (measurePreserving_eval _ 0)
    have hrew : (fun p : (Fin 1 → α) × (Fin 1 → α) ↦ ∏ j : Fin 1,
        (likelihoodKernel μ P (p.1 j, p.2 j) * likelihoodKernel μ P (p.1 j, p.2 (j + 1)))) =
        (fun q : α × α ↦ likelihoodKernel μ P q ^ 2) ∘ fun p ↦ (p.1 0, p.2 0) := by
      ext p; simp [sq]
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hrew)),
      hmp.hasLaw.integral_comp ((measurable_likelihoodKernel μ P).pow_const 2).aestronglyMeasurable,
      mul_one, operatorTrace_sq_eq_integral hswap hmem]
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    rw [integral_prod_symm _ (integrable_cyclic_likelihoodKernel hmem (r + 2))]
    let K_Lp := likelihoodKernelLp hmem
    let K2 := compKernelL2 K_Lp K_Lp
    let K2_m : α × α → ℝ := fun q ↦ max 0 ((Lp.aestronglyMeasurable K2).mk K2 q)
    have hK2_ae : (K2 : α × α → ℝ) =ᵐ[μ.prod μ] K2_m :=
      ae_nonneg_compKernelL2 (fun q ↦ likelihoodKernel_nonneg μ P q)
        (fun q ↦ likelihoodKernel_nonneg μ P q) (likelihoodKernelLp_ae_eq hmem)
        (likelihoodKernelLp_ae_eq hmem)
    have hinner_eq : ∀ y : Fin (r + 2) → α, (∫ x : Fin (r + 2) → α, ∏ j : Fin (r + 2),
        (likelihoodKernel μ P (x j, y j) * likelihoodKernel μ P (x j, y (j + 1)))
        ∂(Measure.pi fun _ : Fin (r + 2) ↦ μ)) = ∏ j : Fin (r + 2),
        ∫ x₀ : α, likelihoodKernel μ P (x₀, y j) * likelihoodKernel μ P (x₀, y (j + 1)) ∂μ :=
      fun y ↦ integral_fintype_prod_eq_prod
        (fun j (x₀ : α) ↦ likelihoodKernel μ P (x₀, y j) * likelihoodKernel μ P (x₀, y (j + 1)))
    simp_rw [hinner_eq]
    have hK2_pair_ae : ∀ᵐ q : α × α ∂(μ.prod μ),
        (∫ x₀ : α, likelihoodKernel μ P (x₀, q.1) * likelihoodKernel μ P (x₀, q.2) ∂μ) =
          K2_m q := by
      have hKLp := likelihoodKernelLp_ae_eq hmem
      filter_upwards [coeFn_compKernelL2 K_Lp K_Lp, hK2_ae,
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (Measure.ae_ae_of_ae_prod hKLp),
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
          (Measure.ae_ae_of_ae_prod (likelihoodKernel_swap_ae_eq hswap)),
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (Measure.ae_ae_of_ae_prod
          ((Measure.measurePreserving_swap (μ := μ)
            (ν := μ)).quasiMeasurePreserving.ae_eq_comp hKLp))] with q hcomp hkm hq1 hq1s hq2
      rw [← hkm, hcomp]; refine integral_congr_ae ?_
      filter_upwards [hq1, hq1s, hq2] with x₀ hx1 hx1s hx2
      rw [show (K_Lp : α × α → ℝ) (q.1, x₀) = likelihoodKernel μ P (q.1, x₀) from hx1,
        show (K_Lp : α × α → ℝ) (x₀, q.2) = likelihoodKernel μ P (x₀, q.2) from hx2,
        ← (show likelihoodKernel μ P (x₀, q.1) = likelihoodKernel μ P (q.1, x₀) from hx1s)]
    have h_ae_j : ∀ j : Fin (r + 2), ∀ᵐ y : Fin (r + 2) → α ∂(Measure.pi fun _ : Fin (r + 2) ↦ μ),
        (∫ x₀ : α, likelihoodKernel μ P (x₀, y j) * likelihoodKernel μ P (x₀, y (j + 1)) ∂μ) =
          K2_m (y j, y (j + 1)) := fun j ↦ by
      have hne : j ≠ j + 1 := fun h ↦ by
        have hval := congrArg Fin.val h
        rw [Fin.val_add, Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)] at hval
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have heq' : j.1 + 1 = r + 2 := heq; rw [heq', Nat.mod_self] at hval; omega
      exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin (r + 2) ↦ μ)
        hne).quasiMeasurePreserving.ae hK2_pair_ae
    have h_ae_prod : ∀ᵐ y : Fin (r + 2) → α ∂(Measure.pi fun _ : Fin (r + 2) ↦ μ),
        (∏ j : Fin (r + 2),
          ∫ x₀ : α, likelihoodKernel μ P (x₀, y j) * likelihoodKernel μ P (x₀, y (j + 1)) ∂μ) =
          cycleProd r K2_m K2_m y := by
      rw [← Filter.eventually_all] at h_ae_j
      filter_upwards [h_ae_j] with y hy
      rw [← prod_cycle_eq_cycleProd r K2_m y]; exact Finset.prod_congr rfl fun j _ ↦ hy j
    have hK2_meas : Measurable K2_m :=
      measurable_const.max (Lp.aestronglyMeasurable K2).stronglyMeasurable_mk.measurable
    rw [integral_congr_ae h_ae_prod, (integrable_and_integral_cycleProd r K2 K2 K2_m K2_m
      hK2_meas hK2_meas (fun _ ↦ le_max_left 0 _) (fun _ ↦ le_max_left 0 _) hK2_ae hK2_ae).2]
    congr 1
    rw [← ContinuousLinearMap.mul_def, ← pow_succ', show K2 = compKernelL2 K_Lp K_Lp from rfl,
      hilbertSchmidtIntegralCLM_compKernelL2, ← likelihoodIntegralCLM_def,
      ← ContinuousLinearMap.mul_def, ← pow_two, ← pow_mul]

/-- **Cycle-orbit expectation formula**: for any cycle orbit `O ∈ permOrbits (π⁻¹ * π')`,
the expectation of `orbitKernelProd d μ P π π' O` equals
`(eigPowSum (kernelSingVals hmem) O.card) ^ d`. -/
theorem lem_secoLOrbit (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure (α × α)}
    (hPQ : P ≪ μ.prod μ) (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (π π' : Equiv.Perm (Fin n)) {O : Finset (Fin n)} (hO : O ∈ permOrbits (π⁻¹ * π')) :
    ∫ z, orbitKernelProd d μ P π π' O z ∂(nullDbMeasure n d (μ.prod μ)) =
      (eigPowSum (kernelSingVals hmem) O.card) ^ d := by
  let σ : Equiv.Perm (Fin n) := π⁻¹ * π'
  obtain ⟨x₀, hx₀⟩ := mem_permOrbits_iff.mp hO
  let k : ℕ := σ.cycleLength x₀
  have hk_pos : 1 ≤ k := σ.one_le_cycleLength x₀
  let _ : NeZero k := ⟨Nat.ne_of_gt hk_pos⟩
  rw [integral_orbitKernelProd_eq_one_left n d P π π' O,
    integral_orbitKernelProd_one_eq_pow n d P σ O]
  congr 1
  let ι : Fin k ↪ Fin n := ⟨fun j ↦ (σ ^ (j : ℕ)) x₀, orbit_pow_inj σ x₀⟩
  let fCyc : (Fin k → α) × (Fin k → α) → ℝ := fun q ↦
    ∏ j : Fin k, likelihoodKernel μ P (q.1 j, q.2 j) * likelihoodKernel μ P (q.1 j, q.2 (j + 1))
  have h_prod_rel : (fun p : (Fin n → α) × (Fin n → α) ↦
      ∏ i ∈ O, (likelihoodKernel μ P (p.1 i, p.2 i) * likelihoodKernel μ P (p.1 i, p.2 (σ i)))) =
      fCyc ∘ Prod.map (fun x i ↦ x (ι i)) (fun x i ↦ x (ι i)) := by
    ext p; dsimp only [Function.comp_apply, Prod.map, fCyc]
    rw [← hx₀, cycleOrbit_eq_map_fin σ x₀, Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [ι, Function.Embedding.coeFn_mk]; rw [orbit_apply_pow_succ σ x₀ j]
  have hfCyc_meas : Measurable fCyc := Finset.measurable_prod _ fun j _ ↦
    ((measurable_likelihoodKernel μ P).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))).mul
    ((measurable_likelihoodKernel μ P).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply (j + 1)).comp measurable_snd)))
  have hmp_emb := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) ι
  rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun h_prod_rel)),
    (hmp_emb.prod hmp_emb).hasLaw.integral_comp hfCyc_meas.aestronglyMeasurable,
    cyclic_integral_K2_eq_operatorTrace hswap hmem hk_pos,
    operatorTrace_pow_two_mul_eq_eigPowSum hswap hPQ hfst hmem hk_pos, ← hx₀,
    Equiv.Perm.card_cycleOrbit]

end OrbitTraceLemma

/-! ### 6. Cycle-count second-moment formula -/

section SecondMomentCycleFormula

variable {α : Type*} [MeasurableSpace α]

/-- Grouping the orbit product over `O ∈ permOrbits σ` by cycle length `k = O.card` expresses it
as `∏ k ∈ Finset.Icc 1 n, (eigPowSum (kernelSingVals hmem) k) ^ (d * σ.cycleCount k)`. -/
theorem prod_permOrbits_eigPowSum_eq_prod_Icc {μ : Measure α} [IsFiniteMeasure μ]
    {P : Measure (α × α)} (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ))
    (n d : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∏ O ∈ permOrbits σ, (eigPowSum (kernelSingVals hmem) O.card) ^ d =
      ∏ k ∈ Finset.Icc 1 n, (eigPowSum (kernelSingVals hmem) k) ^ (d * σ.cycleCount k) := by
  have hmaps : ∀ O ∈ permOrbits σ, O.card ∈ Finset.Icc 1 n := fun O hO ↦ by
    obtain ⟨x, rfl⟩ := mem_permOrbits_iff.mp hO
    rw [Equiv.Perm.card_cycleOrbit, Finset.mem_Icc]
    exact ⟨σ.one_le_cycleLength x, by simpa using σ.cycleLength_le_card x⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps
    (fun O : Finset (Fin n) ↦ (eigPowSum (kernelSingVals hmem) O.card) ^ d)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_congr rfl fun O hO ↦ by rw [(Finset.mem_filter.mp hO).2], Finset.prod_const,
    ← pow_mul, permOrbits_def, ← Equiv.Perm.cycleCount_eq_card_filter_cycleOrbit]

/-- **Cycle-count second-moment formula**:
$\mathbb{E}_{\mathcal{H}_0}[\mathsf{L}_n^2] = (n!)^{-1} \sum_{\sigma \in \mathfrak{S}_n}
\prod_{k=1}^n \bigl(\sum_{i \in \mathbb{N}} \lambda_i^{2k}\bigr)^{d N_k(\sigma)}$. -/
theorem integral_sq_rnDeriv_avgAlt_eq_perm_sum (n d : ℕ) {μ : Measure α}
    [IsProbabilityMeasure μ] {P : Measure (α × α)} [IsProbabilityMeasure P]
    (hPQ : P ≪ μ.prod μ) (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2
        ∂(nullDbMeasure n d (μ.prod μ)) =
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        ∏ k ∈ Finset.Icc 1 n, (eigPowSum (kernelSingVals hmem) k) ^ (d * σ.cycleCount k) := by
  rw [integral_sq_rnDeriv_avgAlt_eq_double_sum n d hPQ hmem]
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    ∏ k ∈ Finset.Icc 1 n, (eigPowSum (kernelSingVals hmem) k) ^ (d * σ.cycleCount k)
  have hinner : ∀ π π' : Equiv.Perm (Fin n),
      (∫ z, ∏ i : Fin n, pairKernelProd d μ P π π' z i ∂(nullDbMeasure n d (μ.prod μ))) =
        f (π⁻¹ * π') := fun π π' ↦ by
    rw [integral_prod_pairKernelProd_eq_prod_orbits, Finset.prod_congr rfl fun O hO ↦
      lem_secoLOrbit n d hPQ hswap hfst hmem π π' hO]
    exact prod_permOrbits_eigPowSum_eq_prod_Icc hmem n d (π⁻¹ * π')
  have hshift : ∀ π : Equiv.Perm (Fin n),
      (∑ π' : Equiv.Perm (Fin n), f (π⁻¹ * π')) = ∑ σ : Equiv.Perm (Fin n), f σ := fun π ↦
    Equiv.sum_comp (Equiv.mulLeft π⁻¹) f
  simp_rw [hinner, hshift, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hpos]; rfl

/-- **Exponential cycle-count second-moment formula**:
$\mathbb{E}_{\mathcal{H}_0}[\mathsf{L}_n^2] = \mathbb{E}_{\sigma \sim \mathrm{Unif}(\mathfrak{S}_n)}
\bigl[\exp\bigl(d \sum_{k=1}^n N_k(\sigma) \log g_k\bigr)\bigr]$. -/
theorem integral_sq_rnDeriv_avgAlt_eq_integral_exp (n d : ℕ) {μ : Measure α}
    [IsProbabilityMeasure μ] {P : Measure (α × α)} [IsProbabilityMeasure P]
    (hPQ : P ≪ μ.prod μ) (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2
        ∂(nullDbMeasure n d (μ.prod μ)) =
      ∫ σ : Equiv.Perm (Fin n), Real.exp ((d : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (σ.cycleCount k : ℝ) * Real.log (eigPowSum (kernelSingVals hmem) k))
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have hsnd : P.map Prod.snd = μ := by
    rw [show Prod.snd = (Prod.fst : α × α → α) ∘ Prod.swap from rfl,
      ← Measure.map_map measurable_fst measurable_swap, hswap, hfst]
  rw [integral_sq_rnDeriv_avgAlt_eq_perm_sum n d hPQ hswap hfst hmem]
  change (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ∏ k ∈ Finset.Icc 1 n, (eigPowSum (kernelSingVals hmem) k) ^ (d * σ.cycleCount k) =
    ∫ σ : Equiv.Perm (Fin n), Real.exp ((d : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (σ.cycleCount k : ℝ) * Real.log (eigPowSum (kernelSingVals hmem) k))
      ∂(Equiv.Perm.uniformMeasure (Fin n))
  rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hpos : ∀ k ∈ Finset.Icc 1 n, 0 < eigPowSum (kernelSingVals hmem) k := fun k hk ↦
    zero_lt_one.trans_le (one_le_eigPowSum (kernelSingVals_zero hmem)
      (summable_eigPow (summable_sq_kernelSingVals hmem)
        (abs_kernelSingVals_le_one hPQ hfst hsnd hmem) (Finset.mem_Icc.mp hk).1))
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [← mul_assoc, show (d : ℝ) * (σ.cycleCount k : ℝ) = ((d * σ.cycleCount k : ℕ) : ℝ) by
    push_cast; rfl, Real.exp_nat_mul, Real.exp_log (hpos k hk)]

end SecondMomentCycleFormula

/-! ### 7. Concrete correlated Bernoulli witness (`n = 2`, `d = 1`) -/

section Witness

private lemma witnessLam_zero : witnessLam 0 = 1 := rfl
private lemma witnessLam_one : witnessLam 1 = 1 / 2 := rfl
private lemma witnessLam_succ_succ (n : ℕ) : witnessLam (n + 2) = 0 := rfl

/-- Concrete second-moment witness on `Bool` (`n = 2`, `d = 1`) reusing the correlated Bernoulli
database law from `KernelSpectrum`: proves $\mathbb{E}_{\mathcal{H}_0}[\mathsf{L}_2^2] = 21 / 16$
and verifies equality with both the permutation-sum and exponential cycle-count formulas. -/
theorem witness_second_moment_formula_bernoulli :
    ∃ (μB : Measure Bool) (PB : Measure (Bool × Bool))
      (_ : IsProbabilityMeasure μB) (_ : IsProbabilityMeasure PB)
      (_ : PB ≪ μB.prod μB) (_ : PB.map Prod.swap = PB) (_ : PB.map Prod.fst = μB)
      (hmem : MemLp (likelihoodKernel μB PB) 2 (μB.prod μB)),
      ∫ z, ((avgAltDbMeasure 2 1 PB).rnDeriv (nullDbMeasure 2 1 (μB.prod μB)) z).toReal ^ 2
          ∂(nullDbMeasure 2 1 (μB.prod μB)) = 21 / 16 ∧
      ∫ σ : Equiv.Perm (Fin 2), Real.exp ((1 : ℝ) * ∑ k ∈ Finset.Icc 1 2,
        (σ.cycleCount k : ℝ) * Real.log (eigPowSum (kernelSingVals hmem) k))
        ∂(@Equiv.Perm.uniformMeasure (Fin 2) ⊤) = 21 / 16 := by
  obtain ⟨μB, PB, hμB, hmem, hswap, hPQ, hfst, _, _, hsing, heig1, _, _, _, _⟩ :=
    witness_bernoulli_kernel_spectrum
  have hPB : IsProbabilityMeasure PB :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst),
      ← Measure.map_apply measurable_fst MeasurableSet.univ, hfst, measure_univ]⟩
  have heig2 : eigPowSum (kernelSingVals hmem) 2 = 17 / 16 := by
    rw [hsing, eigPowSum_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide), witnessLam_zero, witnessLam_one]; norm_num
    · intro i hi; rcases i with _ | _ | i
      · simp at hi
      · simp at hi
      · rw [witnessLam_succ_succ]; norm_num
  have hperm := integral_sq_rnDeriv_avgAlt_eq_perm_sum 2 1 hPQ hswap hfst hmem
  have hexp := integral_sq_rnDeriv_avgAlt_eq_integral_exp 2 1 hPQ hswap hfst hmem
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have h_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · exact Or.inl (Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1])
    · exact Or.inr (Equiv.ext fun i ↦ by fin_cases i <;> simp [sw, h0, h1])
    · exact absurd (h0.trans h1.symm) h01
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := fun h ↦ by
    have h0 := congrArg (fun τ : Equiv.Perm (Fin 2) ↦ τ 0) h; simp [sw] at h0
  have hsw_c1 : sw.cycleCount 1 = 0 := by
    rw [Equiv.Perm.cycleCount_one_eq_fixedPointCount, Equiv.Perm.fixedPointCount_def,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; rw [Equiv.Perm.mem_fixedPointFinset_iff] at hi; fin_cases i <;> simp [sw] at hi
  have hsw_c2 : sw.cycleCount 2 = 1 := by
    have hsum := sw.sum_mul_cycleCount_eq_card
    rw [Fintype.card_fin, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      hsw_c1] at hsum; omega
  have hS2 : (∑ σ : Equiv.Perm (Fin 2), ∏ k ∈ Finset.Icc 1 2,
      (eigPowSum (kernelSingVals hmem) k) ^ (1 * σ.cycleCount k)) = 21 / 8 := by
    rw [h_univ, Finset.sum_pair hne, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Equiv.Perm.cycleCount_one_perm, Equiv.Perm.cycleCount_one_perm, hsw_c1, hsw_c2,
      heig1, heig2]
    norm_num
  rw [hS2] at hperm; norm_num at hperm
  exact ⟨μB, PB, hμB, hPB, hPQ, hswap, hfst, hmem, hperm, by simpa using hexp.symm.trans hperm⟩

end Witness

end Papers.arxiv_2311_05874
