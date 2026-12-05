module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2312_10831.SimplexDefs
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Dirichlet Simplex Law, Wright–Fisher Generator Stein Characterization, and Beta Tail Bound

Simplex representation of the Dirichlet distribution on $\mathbb{R}^{K-1}$, its Lebesgue density
and $K$-th coordinate Beta marginal, the Wright–Fisher diffusion generator and its Stein
characterization, and the Beta boundary tail estimate for the trimmed simplex (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`). All results in this module are proved under
standard Lean axioms.

## Main declarations

- **Dirichlet simplex law and density** (`\label{eq:densitydirichlet}`): `dirichletSimplexProj`,
  `dirichletSimplexLaw`, `isProbabilityMeasure_dirichletSimplexLaw`,
  `ae_mem_openSimplex_dirichletSimplexLaw`, `ae_mem_closedSimplex_dirichletSimplexLaw`,
  `dirichletSimplexPDFReal`, `dirichletSimplexLaw_eq_withDensity`, and
  `map_one_sub_sum_dirichletSimplexLaw`.
- **Wright–Fisher generator and Stein characterization** (`\label{eq:gz}`, `\label{lem:dirbar}`):
  `dirichletGenerator`, `dirichletSteinClass`, `mem_dirichletSteinClass_of_contDiff_three`,
  `integral_dirichletGenerator_eq_zero`,
  `eq_dirichletSimplexLaw_of_forall_integral_dirichletGenerator_eq_zero`, and
  `hasLaw_dirichletSimplexLaw_iff`.
- **Beta boundary tail bound** (`\label{eq:proby}`): `betaMeasure_Iic_toReal_le` and
  `dirichletSimplexLaw_compl_closedTrimmedSimplex_le`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 1
  (eq. (1.2), eq. (1.9), Lemma 1.2); Section 2.3 (eq. (2.9)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_10831

/-! ### Helper index equivalence for the first $K - 1$ coordinates -/

private def finPredEquivSubtypeNe {K : ℕ} (hK : 1 ≤ K) :
    Fin (K - 1) ≃ {m : Fin K // m ≠ ⟨K - 1, by omega⟩} where
  toFun i := ⟨⟨i.1, by omega⟩, fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
  invFun m := ⟨m.1.1, by have hne : m.1.1 ≠ K - 1 := fun h ↦ m.2 (Fin.ext h); omega⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma sum_fin_eq_last_add_sum_pred {K : ℕ} (hK : 1 ≤ K) (g : Fin K → ℝ) :
    ∑ m : Fin K, g m = g ⟨K - 1, by omega⟩ + ∑ i : Fin (K - 1), g ⟨i.1, by omega⟩ := by
  rw [Fintype.sum_eq_add_sum_subtype_ne g ⟨K - 1, by omega⟩]
  exact congrArg _ (Equiv.sum_comp (finPredEquivSubtypeNe hK) fun m ↦ g m.1).symm

/-! ### Dirichlet simplex projection, law, density, and Beta marginal -/

/-- Projection from `EuclideanSpace ℝ (Fin K)` onto its first $K - 1$ coordinates in
$\mathbb{R}^{K-1}$. -/
def dirichletSimplexProj {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) : Fin (K - 1) → ℝ :=
  fun i ↦ z ⟨i.1, by omega⟩

theorem dirichletSimplexProj_def {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) :
    dirichletSimplexProj z = fun i ↦ z ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem dirichletSimplexProj_apply {K : ℕ} (z : EuclideanSpace ℝ (Fin K)) (i : Fin (K - 1)) :
    dirichletSimplexProj z i = z ⟨i.1, by omega⟩ := by rfl

@[fun_prop]
theorem continuous_dirichletSimplexProj {K : ℕ} : Continuous (dirichletSimplexProj (K := K)) :=
  continuous_pi fun i ↦
    (continuous_apply (⟨i.1, by omega⟩ : Fin K)).comp (EuclideanSpace.equiv (Fin K) ℝ).continuous

@[fun_prop]
theorem measurable_dirichletSimplexProj {K : ℕ} : Measurable (dirichletSimplexProj (K := K)) :=
  continuous_dirichletSimplexProj.measurable

/-- The Dirichlet probability measure with parameters $\bm{\beta} \in (0, \infty)^K$ pushed forward
onto the $(K - 1)$-dimensional simplex in $\mathbb{R}^{K-1}$. -/
def dirichletSimplexLaw {K : ℕ} (β : Fin K → ℝ) : Measure (Fin (K - 1) → ℝ) :=
  (TauCeti.Probability.dirichletMeasure β).map dirichletSimplexProj

theorem dirichletSimplexLaw_def {K : ℕ} (β : Fin K → ℝ) :
    dirichletSimplexLaw β = (TauCeti.Probability.dirichletMeasure β).map dirichletSimplexProj := by
  rfl

/-- For $K \ge 1$ and positive parameters $\beta_m > 0$, `dirichletSimplexLaw β` is a probability
measure on $\mathbb{R}^{K-1}$. -/
theorem isProbabilityMeasure_dirichletSimplexLaw {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) : IsProbabilityMeasure (dirichletSimplexLaw β) := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure β) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hβ
  exact (Measure.isProbabilityMeasure_map_iff measurable_dirichletSimplexProj.aemeasurable).mpr
    inferInstance

/-- Almost every draw from `dirichletSimplexLaw β` lies in $\mathrm{int}(\bar{\nabla}^K)$. -/
theorem ae_mem_openSimplex_dirichletSimplexLaw {K : ℕ} (hK : 1 ≤ K) (β : Fin K → ℝ) :
    ∀ᵐ x ∂dirichletSimplexLaw β, x ∈ openSimplex (K - 1) := by
  rw [dirichletSimplexLaw_def]
  exact (ae_map_iff measurable_dirichletSimplexProj.aemeasurable
    (isOpen_openSimplex (K - 1)).measurableSet).mpr <| by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := β),
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := β)] with z hpos hsum
    change dirichletSimplexProj z ∈ openSimplex (K - 1)
    rw [mem_openSimplex_iff]
    refine ⟨fun i ↦ hpos ⟨i.1, by omega⟩, ?_⟩
    have hsplit := sum_fin_eq_last_add_sum_pred hK (fun m ↦ z m)
    have hlast : 0 < z ⟨K - 1, by omega⟩ := hpos ⟨K - 1, by omega⟩
    have hlt : ∑ i : Fin (K - 1), z ⟨i.1, by omega⟩ < 1 := by linarith
    simpa [dirichletSimplexProj_apply] using hlt

/-- Almost every draw from `dirichletSimplexLaw β` lies in the closed simplex $\bar{\nabla}^K$. -/
theorem ae_mem_closedSimplex_dirichletSimplexLaw {K : ℕ} (hK : 1 ≤ K) (β : Fin K → ℝ) :
    ∀ᵐ x ∂dirichletSimplexLaw β, x ∈ closedSimplex (K - 1) :=
  (ae_mem_openSimplex_dirichletSimplexLaw hK β).mono fun _ hx ↦
    openSimplex_subset_closedSimplex (K - 1) hx

/-- The complement of $\bar{\nabla}^K$ has measure zero under `dirichletSimplexLaw β`. -/
theorem dirichletSimplexLaw_compl_closedSimplex {K : ℕ} (hK : 1 ≤ K) (β : Fin K → ℝ) :
    dirichletSimplexLaw β (closedSimplex (K - 1))ᶜ = 0 :=
  ae_iff.mp (ae_mem_closedSimplex_dirichletSimplexLaw hK β)

/-- The real-valued Dirichlet probability density on $\mathrm{int}(\bar{\nabla}^K)$:
$\psi_{\bm{\beta}}(\bm{x}) = \frac{\Gamma(s)}{\prod_{m=1}^K \Gamma(\beta_m)}
\big(\prod_{i=1}^{K-1} x_i^{\beta_i - 1}\big) (1 - \sum_{i=1}^{K-1} x_i)^{\beta_K - 1}$
for $\bm{x} \in \mathrm{int}(\bar{\nabla}^K)$ and $0$ otherwise. -/
def dirichletSimplexPDFReal {K : ℕ} (β : Fin K → ℝ) (x : Fin (K - 1) → ℝ) : ℝ :=
  if hK : 1 ≤ K then
    Set.indicator (openSimplex (K - 1)) (fun x ↦
      (Real.Gamma (∑ m : Fin K, β m) / ∏ m : Fin K, Real.Gamma (β m)) *
        (∏ i : Fin (K - 1), x i ^ (β ⟨i.1, by omega⟩ - 1)) *
        (1 - ∑ i : Fin (K - 1), x i) ^ (β ⟨K - 1, by omega⟩ - 1)) x
  else 0

theorem dirichletSimplexPDFReal_def {K : ℕ} (β : Fin K → ℝ) (x : Fin (K - 1) → ℝ) :
    dirichletSimplexPDFReal β x =
      if hK : 1 ≤ K then
        Set.indicator (openSimplex (K - 1)) (fun x ↦
          (Real.Gamma (∑ m : Fin K, β m) / ∏ m : Fin K, Real.Gamma (β m)) *
            (∏ i : Fin (K - 1), x i ^ (β ⟨i.1, by omega⟩ - 1)) *
            (1 - ∑ i : Fin (K - 1), x i) ^ (β ⟨K - 1, by omega⟩ - 1)) x
      else 0 := by rfl

theorem dirichletSimplexPDFReal_of_mem {K : ℕ} (hK : 1 ≤ K) (β : Fin K → ℝ)
    {x : Fin (K - 1) → ℝ} (hx : x ∈ openSimplex (K - 1)) :
    dirichletSimplexPDFReal β x =
      (Real.Gamma (∑ m : Fin K, β m) / ∏ m : Fin K, Real.Gamma (β m)) *
        (∏ i : Fin (K - 1), x i ^ (β ⟨i.1, by omega⟩ - 1)) *
        (1 - ∑ i : Fin (K - 1), x i) ^ (β ⟨K - 1, by omega⟩ - 1) := by
  simp [dirichletSimplexPDFReal_def, hK, Set.indicator_of_mem hx]

theorem dirichletSimplexPDFReal_of_notMem {K : ℕ} (β : Fin K → ℝ)
    {x : Fin (K - 1) → ℝ} (hx : x ∉ openSimplex (K - 1)) :
    dirichletSimplexPDFReal β x = 0 := by
  simp [dirichletSimplexPDFReal_def, Set.indicator_of_notMem hx]

theorem dirichletSimplexPDFReal_nonneg {K : ℕ} {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) (x : Fin (K - 1) → ℝ) :
    0 ≤ dirichletSimplexPDFReal β x := by
  by_cases hK : 1 ≤ K
  · by_cases hx : x ∈ openSimplex (K - 1)
    · rw [dirichletSimplexPDFReal_of_mem hK β hx]
      rw [mem_openSimplex_iff] at hx
      have hsum : 0 < ∑ m : Fin K, β m :=
        Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact mul_nonneg (mul_nonneg
        (div_nonneg (Real.Gamma_pos_of_pos hsum).le
          (Finset.prod_nonneg fun m _ ↦ (Real.Gamma_pos_of_pos (hβ m)).le))
        (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hx.1 i) _).le))
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).le
    · rw [dirichletSimplexPDFReal_of_notMem β hx]
  · simp [dirichletSimplexPDFReal_def, hK]

/-- `dirichletSimplexLaw β` has Lebesgue density `dirichletSimplexPDFReal β` on
$\mathbb{R}^{K-1}$. -/
theorem dirichletSimplexLaw_eq_withDensity {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) :
    dirichletSimplexLaw β =
      volume.withDensity fun x ↦ ENNReal.ofReal (dirichletSimplexPDFReal β x) := by
  let i₀ : Fin K := ⟨K - 1, by omega⟩
  let e : Fin (K - 1) ≃ {m : Fin K // m ≠ i₀} := finPredEquivSubtypeNe hK
  let Φ : ({m : Fin K // m ≠ i₀} → ℝ) ≃ᵐ (Fin (K - 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  have hcomp : dirichletSimplexProj ∘ TauCeti.Probability.dirichletChart i₀ = Φ := by
    ext y i
    change TauCeti.Probability.dirichletChart i₀ y (e i).1 =
      (Equiv.piCongrLeft (fun _ ↦ ℝ) e.symm y) i
    rw [TauCeti.Probability.dirichletChart_apply_coe]
    simpa using (Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e.symm y (e i)).symm
  have hΦ_symm : ∀ (x : Fin (K - 1) → ℝ) (m : {m : Fin K // m ≠ i₀}),
      Φ.symm x m = x (e.symm m) := fun x m ↦ by
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e.symm (Φ.symm x) m
    have h2 : Φ (Φ.symm x) (e.symm m) = x (e.symm m) := congrFun (Φ.apply_symm_apply x) (e.symm m)
    exact h1.symm.trans h2
  have hvol : Measure.map Φ volume = (volume : Measure (Fin (K - 1) → ℝ)) := by
    rw [volume_pi, volume_pi]
    exact (measurePreserving_piCongrLeft (fun _ : Fin (K - 1) ↦ (volume : Measure ℝ)) e.symm).map_eq
  rw [dirichletSimplexLaw_def,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hβ i₀,
    Measure.map_map measurable_dirichletSimplexProj TauCeti.Probability.measurable_dirichletChart,
    hcomp, MeasurableEquiv.map_withDensity Φ volume _, hvol]
  congr 1; ext x; rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal]; congr 1
  have hsum_eq : ∑ j : {m : Fin K // m ≠ i₀}, Φ.symm x j = ∑ i : Fin (K - 1), x i :=
    (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp [hΦ_symm])
  have hmem_iff : Φ.symm x ∈ TauCeti.Probability.dirichletChartRegion i₀ ↔
      x ∈ openSimplex (K - 1) := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, mem_openSimplex_iff, hsum_eq]
    exact and_congr ⟨fun h i ↦ by simpa [hΦ_symm] using h (e i),
      fun h j ↦ by rw [hΦ_symm]; exact h (e.symm j)⟩ Iff.rfl
  by_cases hx : x ∈ openSimplex (K - 1)
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_mem β (hmem_iff.mpr hx),
      dirichletSimplexPDFReal_of_mem hK β hx, hsum_eq]
    have hprod_eq : ∏ j : {m : Fin K // m ≠ i₀}, (Φ.symm x j) ^ (β j.1 - 1) =
        ∏ i : Fin (K - 1), x i ^ (β ⟨i.1, by omega⟩ - 1) :=
      (Equiv.prod_comp e _).symm.trans (Finset.prod_congr rfl fun i _ ↦ by simp [hΦ_symm, e,
        finPredEquivSubtypeNe])
    rw [hprod_eq]
  · rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem β (mt hmem_iff.mp hx),
      dirichletSimplexPDFReal_of_notMem β hx]

/-- Under `dirichletSimplexLaw β` with $K \ge 2$, the residual $K$-th coordinate
$1 - \sum_{i=1}^{K-1} x_i$ has the $\mathrm{Beta}(\beta_K, \sum_{i=1}^{K-1} \beta_i)$ law. -/
theorem map_one_sub_sum_dirichletSimplexLaw {K : ℕ} (hK : 2 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) :
    (dirichletSimplexLaw β).map (fun x : Fin (K - 1) → ℝ ↦ 1 - ∑ i : Fin (K - 1), x i) =
      ProbabilityTheory.betaMeasure (β ⟨K - 1, by omega⟩)
        (∑ i : Fin (K - 1), β ⟨i.1, by omega⟩) := by
  have : Nontrivial (Fin K) := ⟨⟨⟨0, by omega⟩, ⟨K - 1, by omega⟩,
    fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩⟩
  rw [dirichletSimplexLaw_def, Measure.map_map (by fun_prop) measurable_dirichletSimplexProj]
  have hae : ((fun x : Fin (K - 1) → ℝ ↦ 1 - ∑ i : Fin (K - 1), x i) ∘ dirichletSimplexProj)
      =ᵐ[TauCeti.Probability.dirichletMeasure β]
      fun z : EuclideanSpace ℝ (Fin K) ↦ z ⟨K - 1, by omega⟩ := by
    filter_upwards [TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := β)] with z hsum
    have hsplit := sum_fin_eq_last_add_sum_pred (by omega : 1 ≤ K) (fun m ↦ z m)
    simp only [Function.comp_apply, dirichletSimplexProj_apply]; linarith
  rw [Measure.map_congr hae, TauCeti.Probability.map_eval_dirichletMeasure hβ ⟨K - 1, by omega⟩]
  congr 1
  have h1 := sum_fin_eq_last_add_sum_pred (by omega : 1 ≤ K) β
  have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ (⟨K - 1, by omega⟩ : Fin K))
  have hfilt : Finset.univ.filter (fun j : Fin K ↦ j ≠ ⟨K - 1, by omega⟩) =
      Finset.univ.erase ⟨K - 1, by omega⟩ := by ext j; simp
  rw [hfilt]; linarith

/-! ### Wright–Fisher diffusion generator and Stein test class -/

/-- The Wright–Fisher diffusion generator
$\mathcal{G}_{\bm{Z}} f(\bm{z}) = \frac{1}{2} \Big[ \sum_{i,j=1}^{K-1} z_i (\delta_{ij} - z_j)
\partial_i \partial_j f(\bm{z}) + \sum_{i=1}^{K-1} (\beta_i - s z_i) \partial_i f(\bm{z}) \Big]$,
where $s = \sum_{m=1}^K \beta_m$. -/
def dirichletGenerator {K : ℕ} (β : Fin K → ℝ) (f : (Fin (K - 1) → ℝ) → ℝ)
    (z : Fin (K - 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
        z i * ((if i = j then (1 : ℝ) else 0) - z j) * partDeriv i (partDeriv j f) z) +
      ∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - (∑ m : Fin K, β m) * z i) * partDeriv i f z)

theorem dirichletGenerator_def {K : ℕ} (β : Fin K → ℝ) (f : (Fin (K - 1) → ℝ) → ℝ)
    (z : Fin (K - 1) → ℝ) :
    dirichletGenerator β f z =
      (1 / 2 : ℝ) *
        ((∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
            z i * ((if i = j then (1 : ℝ) else 0) - z j) * partDeriv i (partDeriv j f) z) +
          ∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - (∑ m : Fin K, β m) * z i) * partDeriv i f z) :=
  by rfl

@[simp]
theorem dirichletGenerator_const {K : ℕ} (β : Fin K → ℝ) (c : ℝ) (z : Fin (K - 1) → ℝ) :
    dirichletGenerator β (fun _ ↦ c) z = 0 := by
  have h0 : ∀ j : Fin (K - 1), partDeriv j (fun _ ↦ c) = fun _ ↦ 0 := fun j ↦
    funext (partDeriv_const j c)
  simp [dirichletGenerator_def, h0]

/-- For $C^2$ functions $f$, $\bm{z} \mapsto \mathcal{G}_{\bm{Z}} f(\bm{z})$ is continuous on
$\mathbb{R}^{K-1}$. -/
theorem continuous_dirichletGenerator {K : ℕ} (β : Fin K → ℝ) {f : (Fin (K - 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (dirichletGenerator β f) := by
  have h1 : ∀ i, Continuous (partDeriv i f) := fun i ↦
    (contDiff_partDeriv_of_le (m := 0) (by norm_num) hf).continuous
  have h2 : ∀ i j, Continuous (partDeriv i (partDeriv j f)) := fun i j ↦
    (contDiff_partDeriv (n := 0) (contDiff_partDeriv (n := 1) hf)).continuous
  rw [show dirichletGenerator β f = fun z ↦ _ from funext (dirichletGenerator_def β f)]
  fun_prop

/-- The Dirichlet Stein test class of $C^2$ functions on $\mathbb{R}^d$ with bounded partial
derivatives up to order two and Lipschitz continuous second-order partial derivatives on the closed
simplex $\bar{\nabla}^{d+1}$. -/
def dirichletSteinClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ContDiff ℝ 2 f ∧
    (∃ M : ℝ, ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ 2 →
      ∀ x ∈ closedSimplex d, |multiPartDeriv a f x| ≤ M) ∧
    (∃ L : ℝ≥0, ∀ a : Fin d → ℕ, multiIdxOrder a = 2 →
      LipschitzOnWith L (multiPartDeriv a f) (closedSimplex d))}

theorem dirichletSteinClass_def (d : ℕ) :
    dirichletSteinClass d =
      {f | ContDiff ℝ 2 f ∧
        (∃ M : ℝ, ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ 2 →
          ∀ x ∈ closedSimplex d, |multiPartDeriv a f x| ≤ M) ∧
        (∃ L : ℝ≥0, ∀ a : Fin d → ℕ, multiIdxOrder a = 2 →
          LipschitzOnWith L (multiPartDeriv a f) (closedSimplex d))} := by rfl

@[simp, grind =]
theorem mem_dirichletSteinClass_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ dirichletSteinClass d ↔
      ContDiff ℝ 2 f ∧
        (∃ M : ℝ, ∀ a : Fin d → ℕ, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ 2 →
          ∀ x ∈ closedSimplex d, |multiPartDeriv a f x| ≤ M) ∧
        (∃ L : ℝ≥0, ∀ a : Fin d → ℕ, multiIdxOrder a = 2 →
          LipschitzOnWith L (multiPartDeriv a f) (closedSimplex d)) := by rfl

/-- Every $C^3$ function on $\mathbb{R}^d$ belongs to `dirichletSteinClass d`. -/
theorem mem_dirichletSteinClass_of_contDiff_three {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 3 f) : f ∈ dirichletSteinClass d := by
  let A : Set (Fin d → ℕ) := Set.pi Set.univ fun _ ↦ Set.Iic 2
  have hA_fin : A.Finite := Set.Finite.pi fun _ ↦ Set.finite_Iic 2
  let A₂ : Finset (Fin d → ℕ) := hA_fin.toFinset.filter fun a ↦ multiIdxOrder a ≤ 2
  refine ⟨hf.of_le (by norm_num), ?_, ?_⟩
  · have hM_each : ∀ a ∈ A₂, ∃ Ma : ℝ, 0 ≤ Ma ∧
        ∀ x ∈ closedSimplex d, |multiPartDeriv a f x| ≤ Ma := fun a ha ↦ by
      have hord : multiIdxOrder a ≤ 2 := (Finset.mem_filter.mp ha).2
      have hcont : Continuous (fun x ↦ |multiPartDeriv a f x|) :=
        (contDiff_multiPartDeriv_of_le (m := 0)
          (by rw [zero_add]; exact_mod_cast (hord.trans (by omega : 2 ≤ 3))) hf).continuous.abs
      obtain ⟨Ma, hMa⟩ := (isCompact_closedSimplex d).bddAbove_image hcont.continuousOn
      exact ⟨max Ma 0, le_max_right _ _, fun x hx ↦ (hMa ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
    choose Ma hMa0 hMa using hM_each
    refine ⟨∑ a ∈ A₂.attach, Ma a.1 a.2, fun a _ ha2 x hx ↦ ?_⟩
    have ha_mem : a ∈ A₂ := Finset.mem_filter.mpr
      ⟨hA_fin.mem_toFinset.mpr fun i _ ↦ (apply_le_multiIdxOrder a i).trans ha2, ha2⟩
    exact (hMa a ha_mem x hx).trans (Finset.single_le_sum (fun b _ ↦ hMa0 b.1 b.2)
      (Finset.mem_attach A₂ ⟨a, ha_mem⟩))
  · let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hB_sub : closedSimplex d ⊆ B := fun x hx i _ ↦ by
      rw [mem_closedSimplex_iff] at hx
      exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
    have hL_each : ∀ a ∈ A₂, ∃ La : ℝ, 0 ≤ La ∧
        ∀ i : Fin d, ∀ z ∈ B, |partDeriv i (multiPartDeriv a f) z| ≤ La := fun a ha ↦ by
      have hord : multiIdxOrder a ≤ 2 := (Finset.mem_filter.mp ha).2
      have ha_cd : ContDiff ℝ 1 (multiPartDeriv a f) :=
        contDiff_multiPartDeriv_of_le
          (by exact_mod_cast (by omega : 1 + multiIdxOrder a ≤ 3)) hf
      obtain ⟨La, hLa⟩ := (isCompact_iUnion fun i : Fin d ↦
        hB_compact.image (contDiff_partDeriv (n := 0) ha_cd).continuous.abs).bddAbove
      exact ⟨max La 0, le_max_right _ _, fun i z hz ↦
        (hLa (Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩)).trans (le_max_left _ _)⟩
    choose La hLa0 hLa using hL_each
    let M : ℝ := ∑ a ∈ A₂.attach, La a.1 a.2
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun b _ ↦ hLa0 b.1 b.2
    refine ⟨⟨M * (d : ℝ), by positivity⟩, fun a ha2 ↦
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have ha_mem : a ∈ A₂ := Finset.mem_filter.mpr
      ⟨hA_fin.mem_toFinset.mpr fun i _ ↦ (apply_le_multiIdxOrder a i).trans_eq ha2, ha2.le⟩
    have ha_diff : Differentiable ℝ (multiPartDeriv a f) :=
      (contDiff_multiPartDeriv_of_le (m := 1) (by rw [ha2]; norm_num) hf).differentiable one_ne_zero
    have hbound : ∀ (i : Fin d) (z : Fin d → ℝ), x ⊓ y ≤ z → z ≤ x ⊔ y →
        |partDeriv i (multiPartDeriv a f) z| ≤ M := fun i z hzx hzy ↦ by
      have hzB : z ∈ B := fun j _ ↦
        ⟨le_trans (le_min (hB_sub hx j (Set.mem_univ j)).1 (hB_sub hy j (Set.mem_univ j)).1)
          (hzx j),
         le_trans (hzy j) (max_le (hB_sub hx j (Set.mem_univ j)).2
          (hB_sub hy j (Set.mem_univ j)).2)⟩
      exact (hLa a ha_mem i z hzB).trans (Finset.single_le_sum (fun b _ ↦ hLa0 b.1 b.2)
        (Finset.mem_attach A₂ ⟨a, ha_mem⟩))
    have hl1 : vecL1Norm (x - y) ≤ (d : ℝ) * dist x y := by
      rw [vecL1Norm_def]
      exact (Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist x y i).trans_eq (by simp)
    rw [Real.dist_eq]
    calc |multiPartDeriv a f x - multiPartDeriv a f y|
        ≤ M * vecL1Norm (x - y) := abs_sub_le_of_partDeriv_le ha_diff x y hbound
      _ ≤ M * ((d : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hl1 hM0
      _ = ((⟨M * (d : ℝ), by positivity⟩ : ℝ≥0) : ℝ) * dist x y := by simp [mul_assoc]

/-! ### Forward direction of Stein's characterization via Gamma integration by parts -/

private lemma hasDerivAt_comp_pi {d : ℕ} {F : (Fin d → ℝ) → ℝ} {γ : ℝ → Fin d → ℝ}
    {v : Fin d → ℝ} {t₀ : ℝ} (hF : DifferentiableAt ℝ F (γ t₀))
    (hγ : ∀ i : Fin d, HasDerivAt (fun t ↦ γ t i) (v i) t₀) :
    HasDerivAt (fun t ↦ F (γ t)) (∑ j : Fin d, v j * partDeriv j F (γ t₀)) t₀ := by
  have hγ_pi : HasDerivAt γ v t₀ := by
    simpa using (hasFDerivAt_pi.mpr fun i ↦ (hγ i).hasFDerivAt).hasDerivAt
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    classical ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hval : fderiv ℝ F (γ t₀) v = ∑ j : Fin d, v j * partDeriv j F (γ t₀) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, partDeriv_eq_fderiv hF]
  have hc : HasDerivAt (fun t ↦ F (γ t)) (fderiv ℝ F (γ t₀) v) t₀ :=
    hF.hasFDerivAt.comp_hasDerivAt t₀ hγ_pi
  exact hc.congr_deriv hval

private lemma integral_gammaMeasure_ibp {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {φ φ' : ℝ → ℝ} (hderiv : ∀ t > 0, HasDerivAt φ (φ' t) t)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hφ'_meas : AEStronglyMeasurable φ' (volume.restrict (Ioi 0)))
    (hφ_bdd : ∀ t > 0, |φ t| ≤ M) (hφ'_bdd : ∀ t > 0, |t * φ' t| ≤ M) :
    ∫ t, (t * φ' t + (a - t) * φ t) ∂gammaMeasure a 1 = 0 := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha one_pos]
  let g : ℝ → ℝ := fun t ↦ if 0 < t then t ^ a * Real.exp (-t) * φ t else 0
  let g' : ℝ → ℝ := fun t ↦ t ^ (a - 1) * Real.exp (-t) * (t * φ' t + (a - t) * φ t)
  have hrew : ∀ t ∈ Ioi (0 : ℝ),
      (1 ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(1 * t))) • (t * φ' t + (a - t) * φ t) =
      (1 / Real.Gamma a) * g' t := fun t _ ↦ by
    dsimp only [g']; simp only [Real.one_rpow, one_mul, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
  suffices h0 : ∫ t in Ioi (0 : ℝ), g' t = 0 by rw [h0, mul_zero]
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t (ht : 0 < t) ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * t ^ (a - 1)) t :=
      Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')
    have hp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hp := (hp1.fun_mul hp2).fun_mul (hderiv t ht)
    have hEq : g =ᶠ[𝓝 t] fun s ↦ s ^ a * Real.exp (-s) * φ s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ ite_eq_left hs
    refine (hp.congr_of_eventuallyEq hEq).congr_deriv ?_
    have hta : t ^ a = t ^ (a - 1) * t := by rw [Real.rpow_sub_one ht.ne']; field_simp [ht.ne']
    dsimp only [g']; rw [hta]; ring
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 from ite_eq_right (lt_irrefl (0 : ℝ))]
    refine squeeze_zero_norm' (a := fun t ↦ M * t ^ a) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      rw [Real.norm_eq_abs]; dsimp only [g]; split_ifs with hpos
      · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos a),
          abs_of_pos (Real.exp_pos (-t))]
        calc t ^ a * Real.exp (-t) * |φ t|
            ≤ t ^ a * 1 * M := mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (by linarith)) (Real.rpow_pos_of_pos hpos a).le)
              (hφ_bdd t hpos) (abs_nonneg _) (by positivity)
          _ = M * t ^ a := by ring
      · rw [abs_zero]; exact mul_nonneg hM (Real.rpow_nonneg ht a)
    · have hc : ContinuousAt (fun t : ℝ ↦ M * t ^ a) 0 :=
        (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).const_mul M
      simpa [Real.zero_rpow ha.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ M * (t ^ a * Real.exp (-t))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs]; dsimp only [g]
      rw [ite_eq_left ht, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht a),
        abs_of_pos (Real.exp_pos (-t))]
      exact (mul_le_mul_of_nonneg_left (hφ_bdd t ht) (by positivity)).trans_eq (by ring)
    · simpa [mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos).const_mul M
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    have ht_int : Integrable (fun t : ℝ ↦ t) (gammaMeasure a 1) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure ha one_pos 1
    have hcomb : Integrable (fun t : ℝ ↦ (M + a * M) * (1 : ℝ) + M * t) (gammaMeasure a 1) :=
      ((integrable_const (1 : ℝ)).const_mul _).add (ht_int.const_mul _)
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha one_pos] at hcomb
    have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t) *
        ((M + a * M) + M * t)) (Ioi 0) := by
      refine (hcomb.const_mul (Real.Gamma a)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      simp only [Real.one_rpow, one_mul, smul_eq_mul]; field_simp [hΓ]
    have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Ioi 0)) :=
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t))
        (volume.restrict (Ioi 0))).mul ((aestronglyMeasurable_id.mul hφ'_meas).add
          ((aestronglyMeasurable_const.sub aestronglyMeasurable_id).mul hφ_meas))
    refine hdom.mono' hg'_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs]; dsimp only [g']
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos (-t))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |t * φ' t + (a - t) * φ t|
        ≤ |t * φ' t| + |a - t| * |φ t| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M + (a + t) * M := add_le_add (hφ'_bdd t ht) (mul_le_mul
          ((abs_sub _ _).trans (by rw [abs_of_pos ha, abs_of_pos ht]))
          (hφ_bdd t ht) (abs_nonneg _) (by positivity))
      _ = (M + a * M) + M * t := by ring
  simpa [g] using
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_top

private def gammaToSimplex {K : ℕ} (y : Fin K → ℝ) : Fin (K - 1) → ℝ :=
  fun i ↦ y ⟨i.1, by omega⟩ / ∑ m : Fin K, y m

private lemma gammaToSimplex_eq_comp {K : ℕ} (y : Fin K → ℝ) :
    gammaToSimplex y = dirichletSimplexProj (TauCeti.Probability.dirichletNormalize y) := by
  ext i
  simp [gammaToSimplex, dirichletSimplexProj_apply, TauCeti.Probability.dirichletNormalize_apply]

private lemma gammaToSimplex_mem_openSimplex {K : ℕ} (hK : 1 ≤ K) {y : Fin K → ℝ}
    (hy : ∀ m : Fin K, 0 < y m) : gammaToSimplex y ∈ openSimplex (K - 1) := by
  rw [mem_openSimplex_iff]
  have hS : 0 < ∑ m : Fin K, y m :=
    Finset.sum_pos (fun m _ ↦ hy m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun i ↦ div_pos (hy ⟨i.1, by omega⟩) hS, ?_⟩
  dsimp only [gammaToSimplex]
  rw [← Finset.sum_div, div_lt_one hS]
  have hsplit := sum_fin_eq_last_add_sum_pred hK y
  have hlast := hy ⟨K - 1, by omega⟩
  linarith

private lemma hasDerivAt_gammaToSimplex_update {K : ℕ} {y : Fin K → ℝ}
    (hy : ∀ m : Fin K, 0 < y m) (k : Fin K) (i : Fin (K - 1)) :
    HasDerivAt (fun t ↦ gammaToSimplex (Function.update y k t) i)
      (((if i.1 = k.1 then (1 : ℝ) else 0) - gammaToSimplex y i) / ∑ m : Fin K, y m) (y k) := by
  have hS_pos : 0 < ∑ m : Fin K, y m :=
    Finset.sum_pos (fun m _ ↦ hy m) ⟨k, Finset.mem_univ k⟩
  have hden : HasDerivAt (fun t ↦ ∑ m : Fin K, Function.update y k t m) 1 (y k) := by
    have hS_eq : ∀ t : ℝ, ∑ m : Fin K, Function.update y k t m = (∑ m : Fin K, y m) - y k + t :=
      fun t ↦ by
        rw [Fintype.sum_eq_add_sum_subtype_ne (Function.update y k t) k,
          Fintype.sum_eq_add_sum_subtype_ne y k, Function.update_self,
          Finset.sum_congr rfl fun j _ ↦ Function.update_of_ne j.2 t y]; ring
    simp_rw [hS_eq]; simpa using (hasDerivAt_id (y k)).const_add ((∑ m : Fin K, y m) - y k)
  have hnum : HasDerivAt (fun t ↦ Function.update y k t ⟨i.1, by omega⟩)
      (if i.1 = k.1 then (1 : ℝ) else 0) (y k) := by
    by_cases hik : i.1 = k.1
    · have hfeq : (⟨i.1, by omega⟩ : Fin K) = k := Fin.ext hik
      simp only [ite_eq_left hik, hfeq, Function.update_self]; exact hasDerivAt_id (y k)
    · have hfne : (⟨i.1, by omega⟩ : Fin K) ≠ k := fun h ↦ hik (congrArg Fin.val h)
      simp only [ite_eq_right hik, Function.update_of_ne hfne]; exact hasDerivAt_const (y k) _
  refine (hnum.div hden (by simpa [Function.update_eq_self] using hS_pos.ne')).congr_deriv ?_
  simp only [Function.update_eq_self, gammaToSimplex]; field_simp [hS_pos.ne']

/-- Forward direction of the Dirichlet Stein characterization: for $K \ge 1$, $\bm{\beta} > 0$,
and any $f \in C^2(\mathbb{R}^{K-1})$, $\mathbb{E}[\mathcal{G}_{\bm{Z}} f(\bm{Z})] = 0$ for
$\bm{Z} \sim \mathrm{Dir}(\bm{\beta})$. -/
theorem integral_dirichletGenerator_eq_zero {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) {f : (Fin (K - 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ z, dirichletGenerator β f z ∂dirichletSimplexLaw β = 0 := by
  by_cases hK1 : K = 1
  · subst hK1
    simp [show ∀ z : Fin (1 - 1) → ℝ, dirichletGenerator β f z = 0 from fun z ↦ by
      simp [dirichletGenerator_def]]
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  let P : Measure (Fin K → ℝ) := Measure.pi fun m : Fin K ↦ gammaMeasure (β m) 1
  have : ∀ m : Fin K, IsProbabilityMeasure (gammaMeasure (β m) 1) :=
    fun m ↦ isProbabilityMeasure_gammaMeasure (hβ m) one_pos
  have hmeas_g : Measurable (gammaToSimplex (K := K)) :=
    (funext gammaToSimplex_eq_comp : gammaToSimplex = _).symm ▸
      measurable_dirichletSimplexProj.comp TauCeti.Probability.measurable_dirichletNormalize
  have hlaw : dirichletSimplexLaw β = P.map gammaToSimplex := by
    rw [dirichletSimplexLaw_def, TauCeti.Probability.dirichletMeasure_of_pos hβ,
      Measure.map_map measurable_dirichletSimplexProj
        TauCeti.Probability.measurable_dirichletNormalize]
    dsimp only [P]
    congr 1; funext y; exact (gammaToSimplex_eq_comp y).symm
  rw [hlaw, integral_map hmeas_g.aemeasurable
    (continuous_dirichletGenerator β hf).aestronglyMeasurable]
  let δ : Fin (K - 1) → Fin K → ℝ := fun i k ↦ if i.1 = k.1 then 1 else 0
  let ψ : Fin K → (Fin K → ℝ) → ℝ := fun k y ↦
    ∑ i : Fin (K - 1), (δ i k - gammaToSimplex y i) * partDeriv i f (gammaToSimplex y)
  let dψ : Fin K → (Fin K → ℝ) → ℝ := fun k y ↦
    (1 / ∑ m : Fin K, y m) * ∑ i : Fin (K - 1), (δ i k - gammaToSimplex y i) *
      ((∑ j : Fin (K - 1), (δ j k - gammaToSimplex y j) *
          partDeriv j (partDeriv i f) (gammaToSimplex y)) - partDeriv i f (gammaToSimplex y))
  have hψ_deriv : ∀ (k : Fin K) (y : Fin K → ℝ), (∀ m, 0 < y m) →
      HasDerivAt (fun t ↦ ψ k (Function.update y k t)) (dψ k y) (y k) := fun k y hy ↦ by
    have hf1 : ∀ i, Differentiable ℝ (partDeriv i f) := fun i ↦
      (contDiff_partDeriv (n := 1) hf).differentiable one_ne_zero
    have hterm : ∀ i : Fin (K - 1), HasDerivAt (fun t ↦ (δ i k -
        gammaToSimplex (Function.update y k t) i) *
          partDeriv i f (gammaToSimplex (Function.update y k t)))
        (-((δ i k - gammaToSimplex y i) / ∑ m : Fin K, y m) * partDeriv i f (gammaToSimplex y) +
          (δ i k - gammaToSimplex y i) * ∑ j : Fin (K - 1),
            ((δ j k - gammaToSimplex y j) / ∑ m : Fin K, y m) *
              partDeriv j (partDeriv i f) (gammaToSimplex y)) (y k) := fun i ↦ by
      have hsub := (hasDerivAt_const (y k) (δ i k)).fun_sub
        (hasDerivAt_gammaToSimplex_update hy k i)
      have hcomp := hasDerivAt_comp_pi (hf1 i (gammaToSimplex (Function.update y k (y k))))
        (fun j ↦ hasDerivAt_gammaToSimplex_update hy k j)
      simpa only [δ, zero_sub, Function.update_eq_self] using hsub.fun_mul hcomp
    refine (HasDerivAt.fun_sum fun i _ ↦ hterm i).congr_deriv ?_
    simp only [dψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, Finset.mul_sum, mul_sub, Finset.mul_sum]
    have hsum_eq : ∑ j : Fin (K - 1), (δ i k - gammaToSimplex y i) *
        (((δ j k - gammaToSimplex y j) / ∑ m : Fin K, y m) *
          partDeriv j (partDeriv i f) (gammaToSimplex y)) =
        ∑ j : Fin (K - 1), (1 / ∑ m : Fin K, y m) * ((δ i k - gammaToSimplex y i) *
          ((δ j k - gammaToSimplex y j) * partDeriv j (partDeriv i f) (gammaToSimplex y))) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]; ring
  have hsum_δ : ∀ (w : Fin K → ℝ) (i : Fin (K - 1)), ∑ k : Fin K, w k * δ i k = w ⟨i.1, by omega⟩ :=
    fun w i ↦ by
      rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin K)]
      · simp [δ]
      · intro k _ hk; have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [δ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have halg : ∀ y : Fin K → ℝ, (∀ m, 0 < y m) →
      ∑ k : Fin K, (y k * dψ k y + (β k - y k) * ψ k y) =
        2 * dirichletGenerator β f (gammaToSimplex y) := fun y hy ↦ by
    have hS_ne : ∑ m : Fin K, y m ≠ 0 :=
      (Finset.sum_pos (fun m _ ↦ hy m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'
    have hsum_y_δ : ∀ i : Fin (K - 1), ∑ k : Fin K, y k * (δ i k - gammaToSimplex y i) = 0 :=
      fun i ↦ by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_δ y i, gammaToSimplex]
        rw [mul_div_cancel₀ _ hS_ne, sub_self]
    have hsum_cov : ∀ i j : Fin (K - 1),
        ∑ k : Fin K, (y k / ∑ m : Fin K, y m) * (δ i k - gammaToSimplex y i) *
            (δ j k - gammaToSimplex y j) =
          gammaToSimplex y i * ((if i = j then (1 : ℝ) else 0) - gammaToSimplex y j) := fun i j ↦ by
      have hexp : ∀ k : Fin K, (y k / ∑ m : Fin K, y m) * (δ i k - gammaToSimplex y i) *
          (δ j k - gammaToSimplex y j) =
          ((y k / ∑ m : Fin K, y m) * δ j k) * δ i k -
          gammaToSimplex y j * ((y k / ∑ m : Fin K, y m) * δ i k) -
          gammaToSimplex y i * ((y k / ∑ m : Fin K, y m) * δ j k) +
          gammaToSimplex y i * gammaToSimplex y j * (y k / ∑ m : Fin K, y m) := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_δ (fun k ↦ (y k / ∑ m : Fin K, y m) * δ j k) i,
        hsum_δ (fun k ↦ y k / ∑ m : Fin K, y m) i, hsum_δ (fun k ↦ y k / ∑ m : Fin K, y m) j,
        ← Finset.sum_div, div_self hS_ne]
      have hδij : δ j ⟨i.1, by omega⟩ = if i = j then (1 : ℝ) else 0 := by
        dsimp only [δ]; by_cases hij : i = j
        · subst hij; simp
        · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); simp [hij, hne]
      rw [hδij]; simp only [gammaToSimplex]; ring
    have hdrift : ∑ k : Fin K, (β k - y k) * ψ k y =
        ∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - (∑ m : Fin K, β m) * gammaToSimplex y i) *
          partDeriv i f (gammaToSimplex y) := by
      simp_rw [ψ, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ∑ k : Fin K, (β k - y k) * ((δ i k - gammaToSimplex y i) *
          partDeriv i f (gammaToSimplex y)) =
          ((∑ k, β k * (δ i k - gammaToSimplex y i)) - ∑ k, y k * (δ i k - gammaToSimplex y i)) *
            partDeriv i f (gammaToSimplex y) := by
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsub, hsum_y_δ i, sub_zero]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_δ β i]
    have hdiff : ∑ k : Fin K, y k * dψ k y =
        ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          gammaToSimplex y i * ((if i = j then (1 : ℝ) else 0) - gammaToSimplex y j) *
            partDeriv i (partDeriv j f) (gammaToSimplex y) := by
      have hterm : ∀ k : Fin K, y k * dψ k y =
          (∑ i : Fin (K - 1), ∑ j : Fin (K - 1), (y k / ∑ m : Fin K, y m) *
            (δ i k - gammaToSimplex y i) * (δ j k - gammaToSimplex y j) *
            partDeriv i (partDeriv j f) (gammaToSimplex y)) -
          (1 / ∑ m : Fin K, y m) * ∑ i : Fin (K - 1),
            y k * (δ i k - gammaToSimplex y i) * partDeriv i f (gammaToSimplex y) := fun k ↦ by
        simp only [dψ, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [partDeriv_comm hf]; ring)
          (Finset.sum_congr rfl fun i _ ↦ by ring)
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hvanish : ∑ k : Fin K, ∑ i : Fin (K - 1),
          y k * (δ i k - gammaToSimplex y i) * partDeriv i f (gammaToSimplex y) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hsum_y_δ i, zero_mul]
      rw [hvanish, mul_zero, sub_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, hsum_cov i j]
    rw [Finset.sum_add_distrib, hdiff, hdrift, dirichletGenerator_def]; ring
  obtain ⟨M₁, hM₁⟩ := (isCompact_iUnion fun i : Fin (K - 1) ↦
    (isCompact_closedSimplex (K - 1)).image
      (contDiff_partDeriv_of_le (m := 0) (by norm_num) hf).continuous.abs).bddAbove
  obtain ⟨M₂, hM₂⟩ := (isCompact_iUnion fun p : Fin (K - 1) × Fin (K - 1) ↦
    (isCompact_closedSimplex (K - 1)).image (f := fun z ↦ |partDeriv p.2 (partDeriv p.1 f) z|)
      (contDiff_partDeriv (n := 0) (contDiff_partDeriv (n := 1) hf)).continuous.abs).bddAbove
  let M₁' := max M₁ 0; let M₂' := max M₂ 0
  have hM₁_bd : ∀ i, ∀ z ∈ closedSimplex (K - 1), |partDeriv i f z| ≤ M₁' := fun i z hz ↦
    (hM₁ (Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩)).trans (le_max_left _ _)
  have hM₂_bd : ∀ i j, ∀ z ∈ closedSimplex (K - 1), |partDeriv j (partDeriv i f) z| ≤ M₂' :=
    fun i j z hz ↦ (hM₂ (Set.mem_iUnion.mpr ⟨(i, j), z, hz, rfl⟩)).trans (le_max_left _ _)
  let M : ℝ := ((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) * M₂' + M₁')
  have hM0 : 0 ≤ M := by
    have : 0 ≤ M₁' := le_max_right _ _
    have : 0 ≤ M₂' := le_max_right _ _
    positivity
  have hcoeff : ∀ (k : Fin K) {y : Fin K → ℝ}, (∀ m, 0 < y m) → ∀ i : Fin (K - 1),
      |δ i k - gammaToSimplex y i| ≤ 1 := fun k y hy i ↦ by
    have hz := (mem_closedSimplex_iff).mp (openSimplex_subset_closedSimplex (K - 1)
      (gammaToSimplex_mem_openSimplex hK hy))
    have h1 : gammaToSimplex y i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)).trans hz.2
    dsimp only [δ]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hz.1 i]
  have hψ_bdd : ∀ (k : Fin K) (y : Fin K → ℝ), (∀ m, 0 < y m) → |ψ k y| ≤ M := fun k y hy ↦ by
    have hz := openSimplex_subset_closedSimplex (K - 1) (gammaToSimplex_mem_openSimplex hK hy)
    have hM20 : 0 ≤ M₂' := le_max_right _ _
    have hK0 : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc |ψ k y|
        ≤ ∑ i : Fin (K - 1), |(δ i k - gammaToSimplex y i) * partDeriv i f (gammaToSimplex y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (K - 1), M₁' := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            simpa using mul_le_mul (hcoeff k hy i) (hM₁_bd i _ hz) (abs_nonneg _) zero_le_one
      _ ≤ M := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hK0 hM20)) hK0
  have hdψ_bdd : ∀ (k : Fin K) (y : Fin K → ℝ), (∀ m, 0 < y m) → |y k * dψ k y| ≤ M :=
    fun k y hy ↦ by
      have hz := openSimplex_subset_closedSimplex (K - 1) (gammaToSimplex_mem_openSimplex hK hy)
      have hS : 0 < ∑ m : Fin K, y m := Finset.sum_pos (fun m _ ↦ hy m) ⟨k, Finset.mem_univ k⟩
      have hyS : y k / ∑ m : Fin K, y m ≤ 1 :=
        (div_le_one hS).mpr (Finset.single_le_sum (fun m _ ↦ (hy m).le) (Finset.mem_univ k))
      have hrew : y k * dψ k y = (y k / ∑ m : Fin K, y m) * ∑ i : Fin (K - 1),
          (δ i k - gammaToSimplex y i) * ((∑ j : Fin (K - 1), (δ j k - gammaToSimplex y j) *
            partDeriv j (partDeriv i f) (gammaToSimplex y)) -
              partDeriv i f (gammaToSimplex y)) := by
        dsimp only [dψ]; ring
      rw [hrew, abs_mul, abs_of_pos (div_pos (hy k) hS)]
      refine (mul_le_mul hyS ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
      calc |∑ i : Fin (K - 1), _|
          ≤ ∑ i : Fin (K - 1), |(δ i k - gammaToSimplex y i) * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (K - 1), (((K - 1 : ℕ) : ℝ) * M₂' + M₁') := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            refine (mul_le_mul (hcoeff k hy i) ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
              (hM₁_bd i _ hz))
            calc ∑ j : Fin (K - 1),
                  |(δ j k - gammaToSimplex y j) * partDeriv j (partDeriv i f) (gammaToSimplex y)|
                ≤ ∑ _j : Fin (K - 1), M₂' := Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul]
                  simpa using mul_le_mul (hcoeff k hy j) (hM₂_bd i j _ hz)
                    (abs_nonneg _) zero_le_one
              _ = ((K - 1 : ℕ) : ℝ) * M₂' := by simp
        _ = M := by simp [M]; ring
  have hP_pos : ∀ᵐ y ∂P, ∀ m : Fin K, 0 < y m :=
    TauCeti.Probability.ae_pos_pi_gammaMeasure β (fun _ ↦ 1)
  have hmeas_ψ : ∀ k : Fin K, Measurable (ψ k) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦
      (measurable_const.sub ((measurable_pi_apply i).comp hmeas_g)).mul
        ((contDiff_partDeriv_of_le (m := 0) (by norm_num) hf).continuous.measurable.comp hmeas_g)
  have hmeas_dψ : ∀ k : Fin K, Measurable (dψ k) := fun k ↦
    (measurable_const.div (Finset.measurable_sum _ fun m _ ↦ measurable_pi_apply m)).mul
      (Finset.measurable_sum _ fun i _ ↦
        (measurable_const.sub ((measurable_pi_apply i).comp hmeas_g)).mul
          ((Finset.measurable_sum _ fun j _ ↦
            (measurable_const.sub ((measurable_pi_apply j).comp hmeas_g)).mul
              ((contDiff_partDeriv (n := 0)
                (contDiff_partDeriv (n := 1) hf)).continuous.measurable.comp hmeas_g)).sub
            ((contDiff_partDeriv_of_le (m := 0) (by norm_num) hf).continuous.measurable.comp
              hmeas_g)))
  have hint_k : ∀ k : Fin K, Integrable (fun y ↦ y k * dψ k y + (β k - y k) * ψ k y) P :=
    fun k ↦ by
      have hcoord : Integrable (fun y : Fin K → ℝ ↦ y k) P := by
        have ht : Integrable (fun x : ℝ ↦ x) (gammaMeasure (β k) 1) := by
          simpa using TauCeti.Probability.integrable_pow_gammaMeasure (hβ k) one_pos 1
        exact (measurePreserving_eval (fun m ↦ gammaMeasure (β m) 1) k)
          |>.integrable_comp_of_integrable ht
      refine ((integrable_const (M + β k * M)).add (hcoord.const_mul M)).mono'
        ((((measurable_pi_apply k).mul (hmeas_dψ k)).add
          ((measurable_const.sub (measurable_pi_apply k)).mul (hmeas_ψ k))).aestronglyMeasurable) ?_
      filter_upwards [hP_pos] with y hy
      have hβk : 0 < β k := hβ k
      have hyk : 0 < y k := hy k
      rw [Real.norm_eq_abs]
      calc |y k * dψ k y + (β k - y k) * ψ k y|
          ≤ |y k * dψ k y| + |β k - y k| * |ψ k y| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + (β k + y k) * M := add_le_add (hdψ_bdd k y hy) (mul_le_mul
            ((abs_sub _ _).trans (by rw [abs_of_pos hβk, abs_of_pos hyk]))
            (hψ_bdd k y hy) (abs_nonneg _) (by positivity))
        _ = (M + β k * M) + M * y k := by ring
  have hzero_k : ∀ k : Fin K, ∫ y, (y k * dψ k y + (β k - y k) * ψ k y) ∂P = 0 := fun k ↦ by
    let F : (Fin K → ℝ) → ℝ := fun y ↦ y k * dψ k y + (β k - y k) * ψ k y
    have hF_int : Integrable F P := hint_k k
    have hmp : MeasurePreserving (fun q : (Fin K → ℝ) × ℝ ↦ Function.update q.1 k q.2)
        (P.prod (gammaMeasure (β k) 1)) P :=
      TauCeti.measurePreserving_update_prod_pi (fun m : Fin K ↦ gammaMeasure (β m) 1) k
    have hF_comp : Integrable (fun q : (Fin K → ℝ) × ℝ ↦ F (Function.update q.1 k q.2))
        (P.prod (gammaMeasure (β k) 1)) :=
      hmp.integrable_comp_of_integrable hF_int
    have hF_eq : ∫ y, F y ∂P =
        ∫ q, F (Function.update q.1 k q.2) ∂(P.prod (gammaMeasure (β k) 1)) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hF_int.aestronglyMeasurable)
    rw [hF_eq, integral_prod _ hF_comp]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hP_pos] with y hy
    have hy_upd : ∀ t > 0, ∀ m : Fin K, 0 < Function.update y k t m := fun t ht m ↦ by
      by_cases hm : m = k
      · subst hm; simpa using ht
      · simpa [Function.update_of_ne hm] using hy m
    have hupd_meas : Measurable (fun t : ℝ ↦ Function.update y k t) :=
      Measurable.of_eval fun m ↦ by
        by_cases hm : m = k
        · subst hm; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hm]; exact measurable_const
    simpa only [F, Function.update_self, Pi.zero_apply] using integral_gammaMeasure_ibp (hβ k) hM0
      (φ := fun t ↦ ψ k (Function.update y k t)) (φ' := fun t ↦ dψ k (Function.update y k t))
      (fun t ht ↦ by
        simpa [Function.update_idem, Function.update_self] using
          hψ_deriv k (Function.update y k t) (hy_upd t ht))
      ((hmeas_ψ k).comp hupd_meas).aestronglyMeasurable.restrict
      ((hmeas_dψ k).comp hupd_meas).aestronglyMeasurable.restrict
      (fun t ht ↦ hψ_bdd k (Function.update y k t) (hy_upd t ht))
      (fun t ht ↦ by
        simpa [Function.update_self] using
          hdψ_bdd k (Function.update y k t) (hy_upd t ht))
  have h2 : ∫ y, 2 * dirichletGenerator β f (gammaToSimplex y) ∂P = 0 := by
    rw [integral_congr_ae (hP_pos.mono fun y hy ↦ (halg y hy).symm),
      integral_finsetSum _ fun k _ ↦ hint_k k]
    exact Finset.sum_eq_zero fun k _ ↦ hzero_k k
  rw [integral_const_mul] at h2; linarith

/-! ### Backward direction (moment determinacy) and full Stein characterization -/

private def simplexMonom {d : ℕ} (n : Fin d → ℕ) (z : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, z i ^ n i

private lemma contDiff_simplexMonom {d : ℕ} (n : Fin d → ℕ) : ContDiff ℝ 3 (simplexMonom n) := by
  change ContDiff ℝ 3 (fun z : Fin d → ℝ ↦ ∏ i : Fin d, z i ^ n i)
  fun_prop

private lemma partDeriv_simplexMonom {d : ℕ} (i : Fin d) (n : Fin d → ℕ) (z : Fin d → ℝ) :
    partDeriv i (simplexMonom n) z =
      (n i : ℝ) * simplexMonom (Function.update n i (n i - 1)) z := by
  have hsplit : ∀ t : ℝ, simplexMonom n (Function.update z i t) =
      (∏ l ∈ Finset.univ.erase i, z l ^ n l) * t ^ n i := fun t ↦ by
    rw [simplexMonom, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, mul_comm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
  rw [partDeriv_def]; simp_rw [hsplit]
  have hrest : ∏ l ∈ Finset.univ.erase i, z l ^ Function.update n i (n i - 1) l =
      ∏ l ∈ Finset.univ.erase i, z l ^ n l :=
    Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [((hasDerivAt_pow (n i) (z i)).const_mul _).deriv, simplexMonom,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, hrest]
  ring

private lemma mul_simplexMonom_update_pred {d : ℕ} (i : Fin d) (n : Fin d → ℕ) (z : Fin d → ℝ) :
    (n i : ℝ) * z i * simplexMonom (Function.update n i (n i - 1)) z =
      (n i : ℝ) * simplexMonom n z := by
  by_cases hni : n i = 0
  · simp [hni]
  · rw [simplexMonom, simplexMonom,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ z l ^ n l) (Finset.mem_univ i),
      Function.update_self,
      Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
    have hpow : z i * z i ^ (n i - 1) = z i ^ n i := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hni)]
    linear_combination (n i : ℝ) * (∏ l ∈ Finset.univ.erase i, z l ^ n l) * hpow

private lemma two_mul_dirichletGenerator_simplexMonom {K : ℕ} (β : Fin K → ℝ)
    (n : Fin (K - 1) → ℕ) (z : Fin (K - 1) → ℝ) :
    2 * dirichletGenerator β (simplexMonom n) z =
      (∑ i : Fin (K - 1), (n i : ℝ) * (β ⟨i.1, by omega⟩ + (n i : ℝ) - 1) *
          simplexMonom (Function.update n i (n i - 1)) z) -
        (∑ i : Fin (K - 1), (n i : ℝ)) *
          ((∑ m : Fin K, β m) + (∑ i : Fin (K - 1), (n i : ℝ)) - 1) * simplexMonom n z := by
  have hpd2 : ∀ i j : Fin (K - 1), partDeriv i (partDeriv j (simplexMonom n)) z =
      (n j : ℝ) * ((Function.update n j (n j - 1) i : ℕ) : ℝ) *
        simplexMonom (Function.update (Function.update n j (n j - 1)) i
          (Function.update n j (n j - 1) i - 1)) z := fun i j ↦ by
    rw [show partDeriv j (simplexMonom n) = _ from funext (partDeriv_simplexMonom j n),
      partDeriv_const_mul, partDeriv_simplexMonom]; ring
  have hdiag : ∀ i : Fin (K - 1),
      z i * (1 - z i) * partDeriv i (partDeriv i (simplexMonom n)) z =
        (n i : ℝ) * ((n i : ℝ) - 1) * simplexMonom (Function.update n i (n i - 1)) z -
          (n i : ℝ) * ((n i : ℝ) - 1) * simplexMonom n z := fun i ↦ by
    rw [hpd2 i i, Function.update_self, Function.update_idem]
    by_cases h0 : n i = 0
    · simp [h0]
    by_cases h1 : n i = 1
    · simp [h1]
    have hcast : ((n i - 1 : ℕ) : ℝ) = (n i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n i), Nat.cast_one]
    have hs1 := mul_simplexMonom_update_pred i (Function.update n i (n i - 1)) z
    rw [Function.update_self, Function.update_idem, hcast] at hs1
    have hs2 := mul_simplexMonom_update_pred i n z
    rw [hcast]; linear_combination ((n i : ℝ) * (1 - z i)) * hs1 - ((n i : ℝ) - 1) * hs2
  have hoff : ∀ i j : Fin (K - 1), i ≠ j →
      z i * (0 - z j) * partDeriv i (partDeriv j (simplexMonom n)) z =
        -((n i : ℝ) * (n j : ℝ) * simplexMonom n z) := fun i j hij ↦ by
    rw [hpd2 i j, Function.update_of_ne hij]
    have hs1 := mul_simplexMonom_update_pred i (Function.update n j (n j - 1)) z
    rw [Function.update_of_ne hij] at hs1
    linear_combination (-(n j : ℝ) * z j) * hs1 - (n i : ℝ) * mul_simplexMonom_update_pred j n z
  have hdiff : ∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
      z i * ((if i = j then (1 : ℝ) else 0) - z j) * partDeriv i (partDeriv j (simplexMonom n)) z =
      (∑ i, (n i : ℝ) * ((n i : ℝ) - 1) * simplexMonom (Function.update n i (n i - 1)) z) -
        (∑ i, (n i : ℝ)) * ((∑ i, (n i : ℝ)) - 1) * simplexMonom n z := by
    have hrow : ∀ i : Fin (K - 1), ∑ j : Fin (K - 1), z i * ((if i = j then (1 : ℝ) else 0) - z j) *
        partDeriv i (partDeriv j (simplexMonom n)) z =
        (n i : ℝ) * ((n i : ℝ) - 1) * simplexMonom (Function.update n i (n i - 1)) z +
          (n i : ℝ) * simplexMonom n z -
          (n i : ℝ) * (∑ j : Fin (K - 1), (n j : ℝ)) * simplexMonom n z := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, hdiag i]
      have hrest : ∑ j ∈ Finset.univ.erase i, z i * ((if i = j then (1 : ℝ) else 0) - z j) *
          partDeriv i (partDeriv j (simplexMonom n)) z =
          -((n i : ℝ) * (∑ j ∈ Finset.univ.erase i, (n j : ℝ)) * simplexMonom n z) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          rw [ite_eq_right hij, hoff i j hij]
      have htot := (Finset.add_sum_erase Finset.univ (fun j ↦ (n j : ℝ)) (Finset.mem_univ i)).symm
      rw [hrest, htot]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  have hdrift : ∑ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - (∑ m : Fin K, β m) * z i) *
      partDeriv i (simplexMonom n) z =
      (∑ i, (n i : ℝ) * β ⟨i.1, by omega⟩ * simplexMonom (Function.update n i (n i - 1)) z) -
        (∑ m : Fin K, β m) * (∑ i : Fin (K - 1), (n i : ℝ)) * simplexMonom n z := by
    have hterm : ∀ i : Fin (K - 1), (β ⟨i.1, by omega⟩ - (∑ m : Fin K, β m) * z i) *
        partDeriv i (simplexMonom n) z =
        (n i : ℝ) * β ⟨i.1, by omega⟩ * simplexMonom (Function.update n i (n i - 1)) z -
          (∑ m : Fin K, β m) * ((n i : ℝ) * simplexMonom n z) := fun i ↦ by
      rw [partDeriv_simplexMonom]
      linear_combination -(∑ m : Fin K, β m) * mul_simplexMonom_update_pred i n z
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hcomb : (∑ i : Fin (K - 1), (n i : ℝ) * ((n i : ℝ) - 1) *
        simplexMonom (Function.update n i (n i - 1)) z) +
      (∑ i : Fin (K - 1), (n i : ℝ) * β ⟨i.1, by omega⟩ *
        simplexMonom (Function.update n i (n i - 1)) z) =
      ∑ i : Fin (K - 1), (n i : ℝ) * (β ⟨i.1, by omega⟩ + (n i : ℝ) - 1) *
        simplexMonom (Function.update n i (n i - 1)) z := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [dirichletGenerator_def, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    hdiff, hdrift]
  linear_combination hcomb

private lemma integrable_simplexMonom_of_support {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure μ] (hμ : μ (closedSimplex d)ᶜ = 0) (n : Fin d → ℕ) :
    Integrable (simplexMonom n) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (contDiff_simplexMonom n).continuous.aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr hμ] with x hx
  rw [mem_closedSimplex_iff] at hx
  rw [Real.norm_eq_abs, simplexMonom, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_of_nonneg (pow_nonneg (hx.1 i) _)]
  exact pow_le_one₀ (hx.1 i)
    ((Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2)

/-- Backward direction of the Dirichlet Stein characterization: any probability measure supported
on $\bar{\nabla}^K$ that annihilates $\mathcal{G}_{\bm{Z}} f$ for all
$f \in \mathrm{dirichletSteinClass}(K - 1)$ equals `dirichletSimplexLaw β`. -/
theorem eq_dirichletSimplexLaw_of_forall_integral_dirichletGenerator_eq_zero {K : ℕ} (hK : 1 ≤ K)
    {β : Fin K → ℝ} (hβ : ∀ m : Fin K, 0 < β m) {μ : Measure (Fin (K - 1) → ℝ)}
    [IsProbabilityMeasure μ] (hμ_supp : μ (closedSimplex (K - 1))ᶜ = 0)
    (hgen : ∀ f ∈ dirichletSteinClass (K - 1), ∫ z, dirichletGenerator β f z ∂μ = 0) :
    μ = dirichletSimplexLaw β := by
  have : IsProbabilityMeasure (dirichletSimplexLaw β) :=
    isProbabilityMeasure_dirichletSimplexLaw hK hβ
  have hν_supp := dirichletSimplexLaw_compl_closedSimplex hK β
  have hmom : ∀ m : ℕ, ∀ n : Fin (K - 1) → ℕ, (∑ i, n i) = m →
      ∫ z, simplexMonom n z ∂μ = ∫ z, simplexMonom n z ∂dirichletSimplexLaw β := fun m ↦ by
    induction m with
    | zero =>
      intro n hn
      have hn0 : ∀ i, n i = 0 := fun i ↦ (Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i)
      simp [show simplexMonom n = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [simplexMonom, hn0]]
    | succ m ih =>
      intro n hn
      have hrec : ∀ (ρ : Measure (Fin (K - 1) → ℝ)) [IsProbabilityMeasure ρ],
          ρ (closedSimplex (K - 1))ᶜ = 0 → (∫ z, dirichletGenerator β (simplexMonom n) z ∂ρ = 0) →
          (∑ i : Fin (K - 1), (n i : ℝ)) *
            ((∑ m' : Fin K, β m') + (∑ i : Fin (K - 1), (n i : ℝ)) - 1) *
            ∫ z, simplexMonom n z ∂ρ =
          ∑ i : Fin (K - 1), (n i : ℝ) * (β ⟨i.1, by omega⟩ + (n i : ℝ) - 1) *
            ∫ z, simplexMonom (Function.update n i (n i - 1)) z ∂ρ := fun ρ _ hρ h0 ↦ by
        have h2 : ∫ z, 2 * dirichletGenerator β (simplexMonom n) z ∂ρ = 0 := by
          rw [integral_const_mul, h0, mul_zero]
        simp_rw [two_mul_dirichletGenerator_simplexMonom] at h2
        rw [integral_sub (integrable_finsetSum _ fun i _ ↦
            (integrable_simplexMonom_of_support hρ _).const_mul _)
          ((integrable_simplexMonom_of_support hρ n).const_mul _),
          integral_finsetSum _ fun i _ ↦
            (integrable_simplexMonom_of_support hρ _).const_mul _] at h2
        simp_rw [integral_const_mul] at h2; linarith
      have hμ_eq := hrec μ hμ_supp
        (hgen _ (mem_dirichletSteinClass_of_contDiff_three (contDiff_simplexMonom n)))
      have hν_eq := hrec (dirichletSimplexLaw β) hν_supp
        (integral_dirichletGenerator_eq_zero hK hβ ((contDiff_simplexMonom n).of_le (by norm_num)))
      have hsum_eq :
          ∑ i : Fin (K - 1), (n i : ℝ) * (β ⟨i.1, by omega⟩ + (n i : ℝ) - 1) *
            ∫ z, simplexMonom (Function.update n i (n i - 1)) z ∂μ =
          ∑ i : Fin (K - 1), (n i : ℝ) * (β ⟨i.1, by omega⟩ + (n i : ℝ) - 1) *
            ∫ z, simplexMonom (Function.update n i (n i - 1)) z ∂dirichletSimplexLaw β := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hni : n i = 0
        · simp [hni]
        · have hord : ∑ j : Fin (K - 1), Function.update n i (n i - 1) j = m := by
            have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase Finset.univ (Function.update n i (n i - 1))
              (Finset.mem_univ i)
            rw [Function.update_self, Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _] at h2; omega
          rw [ih (Function.update n i (n i - 1)) hord]
      have hcoeff_pos : 0 < (∑ i : Fin (K - 1), (n i : ℝ)) *
          ((∑ m' : Fin K, β m') + (∑ i : Fin (K - 1), (n i : ℝ)) - 1) := by
        have hs : (∑ i : Fin (K - 1), (n i : ℝ)) = (m : ℝ) + 1 := by
          simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hn
        have hβs : 0 < ∑ m' : Fin K, β m' :=
          Finset.sum_pos (fun m' _ ↦ hβ m') ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        rw [hs]; exact mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact mul_left_cancel₀ hcoeff_pos.ne' (hμ_eq.trans (hsum_eq.trans hν_eq.symm))
  exact TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support
    (isCompact_closedSimplex (K - 1)) hμ_supp hν_supp fun n ↦ hmom (∑ i, n i) n rfl

/-- Stein's characterizing identity for the Dirichlet distribution: a random vector $\bm{Z}$
taking values almost surely in $\bar{\nabla}^K$ has law `dirichletSimplexLaw β` if and only if
$\mathbb{E}[\mathcal{G}_{\bm{Z}} f(\bm{Z})] = 0$ for all
$f \in \mathrm{dirichletSteinClass}(K - 1)$. -/
theorem hasLaw_dirichletSimplexLaw_iff {K : ℕ} (hK : 1 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m : Fin K, 0 < β m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Fin (K - 1) → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ_mem : ∀ᵐ ω ∂P, Z ω ∈ closedSimplex (K - 1)) :
    ProbabilityTheory.HasLaw Z (dirichletSimplexLaw β) P ↔
      ∀ f ∈ dirichletSteinClass (K - 1), ∫ ω, dirichletGenerator β f (Z ω) ∂P = 0 := by
  constructor
  · intro hZ f hf
    rw [← integral_map hZ.aemeasurable (continuous_dirichletGenerator β hf.1).aestronglyMeasurable,
      hZ.map_eq]
    exact integral_dirichletGenerator_eq_zero hK hβ hf.1
  · intro hgen
    have : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ_meas).mpr inferInstance
    have hsupp : (P.map Z) (closedSimplex (K - 1))ᶜ = 0 := by
      rw [Measure.map_apply_of_aemeasurable hZ_meas
        (isClosed_closedSimplex (K - 1)).measurableSet.compl]
      exact ae_iff.mp hZ_mem
    exact ⟨hZ_meas, eq_dirichletSimplexLaw_of_forall_integral_dirichletGenerator_eq_zero hK hβ hsupp
      fun f hf ↦ by
        rw [integral_map hZ_meas (continuous_dirichletGenerator β hf.1).aestronglyMeasurable]
        exact hgen f hf⟩

/-! ### Beta boundary tail bound for the trimmed simplex -/

/-- Explicit lower-tail upper bound for a $\mathrm{Beta}(a, b)$ distribution on $(-\infty, t]$
for $0 < t < 1$. -/
theorem betaMeasure_Iic_toReal_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 < t)
    (ht1 : t < 1) :
    (ProbabilityTheory.betaMeasure a b (Set.Iic t)).toReal ≤
      (Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a)) * (1 / a) * t ^ a *
        (1 + 1 / (1 - t) ^ |b - 1|) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hprob : (ProbabilityTheory.betaMeasure a b (Set.Iic t)).toReal =
      ∫ x, (Set.Iic t).indicator (1 : ℝ → ℝ) x ∂ProbabilityTheory.betaMeasure a b :=
    (integral_indicator_one measurableSet_Iic).symm
  rw [hprob, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb, smul_eq_mul]
  have hbeta : 1 / ProbabilityTheory.beta a b =
      Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a) := by
    rw [ProbabilityTheory.beta, one_div_div, mul_comm (Real.Gamma a)]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic t = Set.Ioc 0 t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt ht1⟩, h2⟩⟩
  have hset : ∫ x in Set.Ioo (0 : ℝ) 1,
      (x ^ (a - 1) * (1 - x) ^ (b - 1)) • (Set.Iic t).indicator (1 : ℝ → ℝ) x =
      ∫ x in Set.Ioc (0 : ℝ) t, x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    simp_rw [show ∀ x, (x ^ (a - 1) * (1 - x) ^ (b - 1)) • (Set.Iic t).indicator (1 : ℝ → ℝ) x =
      (Set.Iic t).indicator (fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) x from
      fun x ↦ by by_cases hx : x ∈ Set.Iic t <;> simp [hx]]
    rw [setIntegral_indicator measurableSet_Iic, hinter]
  rw [hbeta, hset]
  let Kconst : ℝ := 1 + 1 / (1 - t) ^ |b - 1|
  have hmono : ∫ x in Set.Ioc (0 : ℝ) t, x ^ (a - 1) * (1 - x) ^ (b - 1) ≤
      ∫ x in Set.Ioc (0 : ℝ) t, Kconst * x ^ (a - 1) := by
    have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) (Set.Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
          ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1.le⟩)
    have hint2 : IntegrableOn (fun x : ℝ ↦ Kconst * x ^ (a - 1)) (Set.Ioc 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1))).const_mul Kconst
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun x ⟨hx0, hxt⟩ ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hpow_le : (1 - x) ^ (b - 1) ≤ Kconst := by
      dsimp only [Kconst]
      by_cases hb1 : 0 ≤ b - 1
      · have hle1 : (1 - x) ^ (b - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hb1
        have hpos2 : 0 ≤ 1 / (1 - t) ^ |b - 1| := by positivity
        linarith
      · push Not at hb1
        have hneg : b - 1 = -|b - 1| := by rw [abs_of_neg hb1]; ring
        conv_lhs => rw [hneg]
        rw [Real.rpow_neg (by linarith : 0 ≤ 1 - x), ← one_div]
        have hdiv : 1 / (1 - x) ^ |b - 1| ≤ 1 / (1 - t) ^ |b - 1| :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1t _)
            (Real.rpow_le_rpow h1t.le (by linarith) (abs_nonneg _))
        linarith
    exact (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hx0 _).le).trans_eq
      (mul_comm _ _)
  have hint_rpow : ∫ x in Set.Ioc (0 : ℝ) t, Kconst * x ^ (a - 1) = Kconst * ((1 / a) * t ^ a) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht0.le,
      integral_rpow (Or.inl (by linarith : -1 < a - 1)), show a - 1 + 1 = a by ring,
      Real.zero_rpow ha.ne', sub_zero]; ring
  have hΓ0 : 0 ≤ Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a) :=
    div_nonneg (Real.Gamma_pos_of_pos (add_pos ha hb)).le
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos ha)).le
  exact (mul_le_mul_of_nonneg_left (hmono.trans_eq hint_rpow) hΓ0).trans_eq (by ring)

/-- Tail probability decay of `dirichletSimplexLaw β` outside $\bar{\nabla}^K_N$: there exists
$C(\bm{\beta}, K) > 0$ such that
$\mathbb{P}(\bm{Z} \notin \bar{\nabla}^K_N) \le C N^{-\beta_K / 2}$ for all $N \ge 1$. -/
theorem dirichletSimplexLaw_compl_closedTrimmedSimplex_le {K : ℕ} (hK : 1 ≤ K)
    {β : Fin K → ℝ} (hβ : ∀ m : Fin K, 0 < β m) :
    ∃ C > 0, ∀ N : ℕ, 0 < N →
      (dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ).toReal ≤
        C * (1 / (N : ℝ)) ^ (β ⟨K - 1, by omega⟩ / 2) := by
  have : IsProbabilityMeasure (dirichletSimplexLaw β) :=
    isProbabilityMeasure_dirichletSimplexLaw hK hβ
  let a : ℝ := β ⟨K - 1, by omega⟩
  have ha : 0 < a := hβ ⟨K - 1, by omega⟩
  have hsmall : ∀ (N₀ N : ℕ), 0 < N → N ≤ N₀ →
      (dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ).toReal ≤
        (N₀ : ℝ) ^ (a / 2) * (1 / (N : ℝ)) ^ (a / 2) := fun N₀ N hN hle ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN hle)
    have hprob1 : (dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := dirichletSimplexLaw β) (s := (closedTrimmedSimplex K N)ᶜ))
    refine hprob1.trans ?_
    rw [← Real.mul_rpow hN₀_pos.le (one_div_nonneg.mpr hN_pos.le)]
    exact Real.one_le_rpow
      (by rw [mul_one_div, one_le_div hN_pos]; exact_mod_cast hle) (by positivity)
  by_cases hK1 : K = 1
  · subst hK1
    refine ⟨(100 : ℝ) ^ (a / 2), Real.rpow_pos_of_pos (by norm_num) _, fun N hN ↦ ?_⟩
    by_cases hN100 : N ≤ 100
    · exact hsmall 100 N hN hN100
    · push Not at hN100
      have hsqrt : (10 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
        have h100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100.le
        linarith
      have h0_mem : (0 : Fin (1 - 1) → ℝ) ∈ wfTrimmedGrid 1 N := by
        rw [mem_wfTrimmedGrid_iff]
        refine ⟨zero_mem_wfSimplexGrid 1 N, ?_⟩
        have hsum0 : ∑ i : Fin (1 - 1), (0 : Fin (1 - 1) → ℝ) i = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ rfl
        have hdiv : 10 / Real.sqrt (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hsqrt
        rw [hsum0]; simp only [Nat.cast_one, mul_one]; linarith
      have huniv : closedTrimmedSimplex 1 N = Set.univ := by
        ext x
        have hx0 : x = 0 := by ext i; exact absurd i.2 (by omega)
        subst hx0; simpa [closedTrimmedSimplex_def] using subset_convexHull ℝ _ h0_mem
      rw [huniv, Set.compl_univ, measure_empty, ENNReal.toReal_zero]; positivity
  · have hK2 : 2 ≤ K := by omega
    let b : ℝ := ∑ i : Fin (K - 1), β ⟨i.1, by omega⟩
    have hb : 0 < b :=
      Finset.sum_pos (fun i _ ↦ hβ ⟨i.1, by omega⟩) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
      ProbabilityTheory.isProbabilityMeasureBeta ha hb
    let N₀ : ℕ := (22 * K) ^ 2
    have hΓ : 0 < Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a) :=
      div_pos (Real.Gamma_pos_of_pos (add_pos ha hb))
        (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos ha))
    let C₁ : ℝ := (Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a)) * (1 / a) *
      (11 * (K : ℝ)) ^ a * (1 + (2 : ℝ) ^ |b - 1|)
    have hC₁_pos : 0 < C₁ := by
      have : (0 : ℝ) < (K : ℝ) := by positivity
      dsimp only [C₁]; positivity
    refine ⟨max C₁ ((N₀ : ℝ) ^ (a / 2)), lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun N hN ↦ ?_⟩
    by_cases hNle : N ≤ N₀
    · exact (hsmall N₀ N hN hNle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · push Not at hNle
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hsqrt_gt : 22 * (K : ℝ) < Real.sqrt (N : ℝ) := by
        rw [Real.lt_sqrt (by positivity)]
        have hlt : ((22 * K) ^ 2 : ℝ) < (N : ℝ) := by exact_mod_cast hNle
        exact hlt
      let t : ℝ := 11 * (K : ℝ) / Real.sqrt (N : ℝ)
      have ht0 : 0 < t := by dsimp only [t]; positivity
      have ht_half : t < 1 / 2 := by dsimp only [t]; rw [div_lt_iff₀ hsqrt_pos]; linarith
      have hmargin : 10 * (K : ℝ) / Real.sqrt (N : ℝ) + 1 / (N : ℝ) ≤ t := by
        have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_left hN_pos.le]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith
        have hinv : 1 / (N : ℝ) ≤ (K : ℝ) / Real.sqrt (N : ℝ) :=
          (one_div_le_one_div_of_le hsqrt_pos hsqrt_le).trans
            (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ K)) hsqrt_pos.le)
        have hadd : 10 * (K : ℝ) / Real.sqrt (N : ℝ) + (K : ℝ) / Real.sqrt (N : ℝ) = t := by
          dsimp only [t]; ring
        linarith
      have hmeas_le : dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ ≤
          ProbabilityTheory.betaMeasure a b (Set.Iic t) := by
        have hfull : dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ =
            dirichletSimplexLaw β ((closedTrimmedSimplex K N)ᶜ ∩ closedSimplex (K - 1)) :=
          measure_congr ((ae_mem_closedSimplex_dirichletSimplexLaw hK β).mono fun _ hx ↦
            ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩)
        rw [hfull, ← map_one_sub_sum_dirichletSimplexLaw hK2 hβ,
          Measure.map_apply (by fun_prop) measurableSet_Iic]
        exact measure_mono fun x ⟨hx_not, hx_simp⟩ ↦
          (one_sub_sum_le_of_not_mem_closedTrimmedSimplex hN hx_simp hx_not).trans hmargin
      have hden_le : 1 / (1 - t) ^ |b - 1| ≤ (2 : ℝ) ^ |b - 1| := by
        have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - t)
          (abs_nonneg (b - 1))
        have hhalf : 1 / (1 / 2 : ℝ) ^ |b - 1| = (2 : ℝ) ^ |b - 1| := by
          rw [one_div, one_div, Real.inv_rpow (by norm_num), inv_inv]
        exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _) hpow).trans_eq hhalf
      have hta : t ^ a = (11 * (K : ℝ)) ^ a * (1 / (N : ℝ)) ^ (a / 2) := by
        dsimp only [t]
        rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (one_div_nonneg.mpr hsqrt_pos.le)]
        congr 1
        rw [Real.sqrt_eq_rpow, one_div, ← Real.inv_rpow hN_pos.le,
          ← Real.rpow_mul (inv_nonneg.mpr hN_pos.le), ← one_div]
        congr 1; ring
      have hC1_bd : (dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ).toReal ≤
          C₁ * (1 / (N : ℝ)) ^ (a / 2) := by
        calc (dirichletSimplexLaw β (closedTrimmedSimplex K N)ᶜ).toReal
            ≤ (Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a)) * (1 / a) * t ^ a *
                (1 + 1 / (1 - t) ^ |b - 1|) :=
              (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le).trans
                (betaMeasure_Iic_toReal_le ha hb ht0 (by linarith))
          _ ≤ (Real.Gamma (a + b) / (Real.Gamma b * Real.Gamma a)) * (1 / a) * t ^ a *
                (1 + (2 : ℝ) ^ |b - 1|) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = C₁ * (1 / (N : ℝ)) ^ (a / 2) := by dsimp only [C₁]; rw [hta]; ring
      exact hC1_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Papers.arxiv_2312_10831
