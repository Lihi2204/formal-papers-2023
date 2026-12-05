module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099,
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.GaussianSmartPath
public import Papers.arxiv_2308_09099.Model
public import Papers.arxiv_2308_09099.OverlapConcentration
public import Papers.arxiv_2308_09099.Perturbation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Smart-Path Overlap Concentration and Polynomial Overlap Moment Bounds

Formalization of Dey–Wu (`\cite{DW21a}*{Theorem 1.7}`, `\label{thm1}` in `arXiv:2308.09099`) via
Talagrand's Gaussian smart-path interpolation (`GaussianSmartPath`) and Hubbard–Stratonovich
decoupling, followed by the $2p$-th overlap moment bounds
$\mathbb{E}\langle ((\Delta^2 \Lambda (\mathbf{R}_{12} - \mathbf{q}))_s)^{2p} \rangle \le C N^{-p}$
used throughout Section 2 of `arXiv:2308.09099`.
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

section DisorderAndCovariances

/-- Centered independent Gaussian disorder $\{g_{i, j}\}_{1 \le i < j \le N}$ of an MSK model with
variance profile $\Delta^2_{s(i), s(j)}$ (`\eqref{hamilton}`). -/
def IsMskDisorder {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (g : Ω → Fin N → Fin N → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i j : Fin N, Measurable (fun ω ↦ g ω i j)) ∧
    iIndepFun (fun (p : {p : Fin N × Fin N // p.1 < p.2}) (ω : Ω) ↦ g ω p.1.1 p.1.2) P ∧
    (∀ (i j : Fin N) (_hij : i < j),
      HasLaw (fun ω ↦ g ω i j)
        (gaussianReal 0 (Real.toNNReal (Δ2 (species i) (species j)))) P)

/-- Definitional unfolding of `IsMskDisorder`. -/
theorem isMskDisorder_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ) (species : Fin N → Fin m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Fin N → Fin N → ℝ) :
    IsMskDisorder Δ2 species P g =
      (IsProbabilityMeasure P ∧
        (∀ i j : Fin N, Measurable (fun ω ↦ g ω i j)) ∧
        iIndepFun (fun (p : {p : Fin N × Fin N // p.1 < p.2}) (ω : Ω) ↦ g ω p.1.1 p.1.2) P ∧
        (∀ (i j : Fin N) (_hij : i < j),
          HasLaw (fun ω ↦ g ω i j)
            (gaussianReal 0 (Real.toNNReal (Δ2 (species i) (species j)))) P)) := by
  unfold IsMskDisorder; rfl

/-- Disorder-dependent zero-field part of the MSK Hamiltonian,
$u_g(\sigma) = \frac{\beta}{\sqrt{N}} \sum_{i < j} g_{i, j} \sigma_i \sigma_j$. -/
noncomputable def mskField (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (β / Real.sqrt N) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      g i j * isingSpin (σ i) * isingSpin (σ j)

/-- Definitional unfolding of `mskField`. -/
theorem mskField_def (β : ℝ) (N : ℕ) (g : Fin N → Fin N → ℝ) (σ : Fin N → Bool) :
    mskField β N g σ =
      (β / Real.sqrt N) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          g i j * isingSpin (σ i) * isingSpin (σ j) := by
  unfold mskField; rfl

private lemma sum_subtype_lt {N : ℕ} (f : Fin N × Fin N → ℝ) :
    (∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p.1) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f (i, j) := by
  have hbij : (∑ p : {p : Fin N × Fin N // p.1 < p.2}, f p.1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p :=
    Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

theorem mskField_hasGaussianLaw_and_mean {m N : ℕ} {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    {species : Fin N → Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g) (β : ℝ) :
    HasGaussianLaw (fun ω ↦ mskField β N (g ω)) P ∧
      ∀ σ : Fin N → Bool, ∫ ω, mskField β N (g ω) σ ∂P = 0 := by
  obtain ⟨hP, _hmeas, hind, hlaw⟩ := hg
  let Idx := {p : Fin N × Fin N // p.1 < p.2}
  let X : Ω → Idx → ℝ := fun ω p ↦ g ω p.1.1 p.1.2
  have hX_gauss : HasGaussianLaw X P :=
    hind.hasGaussianLaw fun p ↦ (hlaw p.1.1 p.1.2 p.2).hasGaussianLaw
  let L : (Idx → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
    { toLinearMap :=
        { toFun := fun x σ ↦
            (β / Real.sqrt N) *
              ∑ p : Idx, x p * isingSpin (σ p.1.1) * isingSpin (σ p.1.2)
          map_add' := fun x y ↦ by
            ext σ; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
          map_smul' := fun c x ↦ by
            ext σ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              ← Finset.mul_sum]; ring }
      cont := by
        refine continuous_pi fun σ ↦ continuous_const.mul ?_
        fun_prop }
  have hLX : ∀ ω : Ω, L (X ω) = mskField β N (g ω) := by
    intro ω; ext σ
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, X, mskField]
    congr 1
    exact sum_subtype_lt fun p ↦ g ω p.1 p.2 * isingSpin (σ p.1) * isingSpin (σ p.2)
  have hgauss : HasGaussianLaw (fun ω ↦ mskField β N (g ω)) P := by
    have heq : (fun ω ↦ mskField β N (g ω)) = L ∘ X := funext fun ω ↦ (hLX ω).symm
    rw [heq]; exact hX_gauss.map_fun L
  refine ⟨hgauss, fun σ ↦ ?_⟩
  have hmean_g : ∀ (i j : Fin N) (hij : i < j), ∫ ω, g ω i j ∂P = 0 := by
    intro i j hij
    rw [(hlaw i j hij).integral_eq, integral_id_gaussianReal]
  have hint_g : ∀ (i j : Fin N) (hij : i < j), Integrable (fun ω ↦ g ω i j) P := by
    intro i j hij
    exact (hlaw i j hij).hasGaussianLaw.integrable
  simp only [mskField]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j hj ↦
      ((hint_g i j (Finset.mem_filter.mp hj).2).mul_const _).mul_const _]
  simp_rw [integral_finsetSum _ fun j hj ↦
    ((hint_g _ j (Finset.mem_filter.mp hj).2).mul_const _).mul_const _]
  have hzero : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
      ∫ ω, g ω i j * isingSpin (σ i) * isingSpin (σ j) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [integral_mul_const, integral_mul_const, hmean_g i j (Finset.mem_filter.mp hj).2,
      zero_mul, zero_mul]
  rw [hzero, mul_zero]

private lemma mskField_cov {m N : ℕ} (hN : 0 < N) {Δ2 : Matrix (Fin m) (Fin m) ℝ}
    (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    (β : ℝ) (σ₁ σ₂ : Fin N → Bool) :
    ∫ ω, mskField β N (g ω) σ₁ * mskField β N (g ω) σ₂ ∂P =
      (β ^ 2 * (N : ℝ) / 2) *
        (∑ s : Fin m, ∑ t : Fin m,
          (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
            symmProfile Δ2 (lamN N species) s t *
            (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) -
      (β ^ 2 / (2 * (N : ℝ))) * ∑ i : Fin N, Δ2 (species i) (species i) := by
  obtain ⟨hP, _hmeas, hind, hlaw⟩ := hg
  let Idx := {p : Fin N × Fin N // p.1 < p.2}
  have hint_g : ∀ p : Idx, Integrable (fun ω ↦ g ω p.1.1 p.1.2) P := fun p ↦
    (hlaw p.1.1 p.1.2 p.2).hasGaussianLaw.integrable
  have hmean_g : ∀ p : Idx, ∫ ω, g ω p.1.1 p.1.2 ∂P = 0 := fun p ↦ by
    rw [(hlaw p.1.1 p.1.2 p.2).integral_eq, integral_id_gaussianReal]
  have hsq_g : ∀ p : Idx, ∫ ω, (g ω p.1.1 p.1.2) ^ 2 ∂P = Δ2 (species p.1.1) (species p.1.2) := by
    intro p
    have hmap : ∫ ω, (g ω p.1.1 p.1.2) ^ 2 ∂P =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Real.toNNReal (Δ2 (species p.1.1) (species p.1.2))) := by
      rw [← (hlaw p.1.1 p.1.2 p.2).map_eq,
        integral_map (hlaw p.1.1 p.1.2 p.2).aemeasurable (by fun_prop)]
    rw [hmap, integral_sq_gaussianReal_zero, Real.coe_toNNReal _ (hΔ2 _ _)]
  have hprod_g : ∀ p q : Idx,
      Integrable (fun ω ↦ g ω p.1.1 p.1.2 * g ω q.1.1 q.1.2) P := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      have heq : (fun ω ↦ g ω p.1.1 p.1.2 * g ω p.1.1 p.1.2) = fun ω ↦ (g ω p.1.1 p.1.2) ^ 2 := by
        ext ω; ring
      rw [heq]
      exact (((hlaw p.1.1 p.1.2 p.2).hasGaussianLaw).memLp (p := (2 : ℝ≥0∞))
        (by simp)).integrable_norm_pow' |>.congr (ae_of_all _ fun ω ↦ by simp)
    · exact (hind.indepFun hpq).integrable_mul (hint_g p) (hint_g q)
  have hcov_g : ∀ p q : Idx,
      ∫ ω, g ω p.1.1 p.1.2 * g ω q.1.1 q.1.2 ∂P =
        if p = q then Δ2 (species p.1.1) (species p.1.2) else 0 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, ← sq]; exact hsq_g p
    · simp only [hpq, ↓reduceIte]
      rw [(hind.indepFun hpq).integral_fun_mul_eq_mul_integral
        (hint_g p).aestronglyMeasurable (hint_g q).aestronglyMeasurable,
        hmean_g p, hmean_g q, mul_zero]
  have hexp_prod : ∀ ω : Ω,
      mskField β N (g ω) σ₁ * mskField β N (g ω) σ₂ =
        (β ^ 2 / (N : ℝ)) * ∑ p : Idx, ∑ q : Idx,
          (isingSpin (σ₁ p.1.1) * isingSpin (σ₁ p.1.2) *
            isingSpin (σ₂ q.1.1) * isingSpin (σ₂ q.1.2)) *
            (g ω p.1.1 p.1.2 * g ω q.1.1 q.1.2) := by
    intro ω
    have hsum_id : ∀ σ : Fin N → Bool,
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
          g ω i j * isingSpin (σ i) * isingSpin (σ j)) =
        ∑ p : Idx, g ω p.1.1 p.1.2 * isingSpin (σ p.1.1) * isingSpin (σ p.1.2) := fun σ ↦
      (sum_subtype_lt fun p ↦ g ω p.1 p.2 * isingSpin (σ p.1) * isingSpin (σ p.2)).symm
    simp only [mskField, hsum_id]
    have hsqrt_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    calc ((β / Real.sqrt N) *
            ∑ p : Idx, g ω p.1.1 p.1.2 * isingSpin (σ₁ p.1.1) * isingSpin (σ₁ p.1.2)) *
          ((β / Real.sqrt N) *
            ∑ q : Idx, g ω q.1.1 q.1.2 * isingSpin (σ₂ q.1.1) * isingSpin (σ₂ q.1.2))
        = ((β / Real.sqrt N) * (β / Real.sqrt N)) *
            ((∑ p : Idx, g ω p.1.1 p.1.2 * isingSpin (σ₁ p.1.1) * isingSpin (σ₁ p.1.2)) *
              (∑ q : Idx, g ω q.1.1 q.1.2 * isingSpin (σ₂ q.1.1) * isingSpin (σ₂ q.1.2))) := by
            ring
      _ = (β ^ 2 / (N : ℝ)) * ∑ p : Idx, ∑ q : Idx,
            (isingSpin (σ₁ p.1.1) * isingSpin (σ₁ p.1.2) *
              isingSpin (σ₂ q.1.1) * isingSpin (σ₂ q.1.2)) *
              (g ω p.1.1 p.1.2 * g ω q.1.1 q.1.2) := by
            rw [div_mul_div_comm, ← sq, hsqrt_sq, Finset.sum_mul_sum]
            congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hexp_prod]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ (hprod_g p q).const_mul _]
  simp_rw [integral_finsetSum _ fun q _ ↦ (hprod_g _ q).const_mul _]
  have hdiag :
      (∑ p : Idx, ∑ q : Idx,
        ∫ ω, (isingSpin (σ₁ p.1.1) * isingSpin (σ₁ p.1.2) *
          isingSpin (σ₂ q.1.1) * isingSpin (σ₂ q.1.2)) *
          (g ω p.1.1 p.1.2 * g ω q.1.1 q.1.2) ∂P) =
      ∑ p : Idx, Δ2 (species p.1.1) (species p.1.2) *
        (isingSpin (σ₁ p.1.1) * isingSpin (σ₂ p.1.1)) *
        (isingSpin (σ₁ p.1.2) * isingSpin (σ₂ p.1.2)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [integral_const_mul, hcov_g]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag]
  have hfull :
      2 * (∑ p : Idx, Δ2 (species p.1.1) (species p.1.2) *
        (isingSpin (σ₁ p.1.1) * isingSpin (σ₂ p.1.1)) *
        (isingSpin (σ₁ p.1.2) * isingSpin (σ₂ p.1.2))) =
      (∑ i : Fin N, ∑ j : Fin N, Δ2 (species i) (species j) *
        (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
        (isingSpin (σ₁ j) * isingSpin (σ₂ j))) -
      ∑ i : Fin N, Δ2 (species i) (species i) := by
    have hsub :
        (∑ p : Idx, Δ2 (species p.1.1) (species p.1.2) *
          (isingSpin (σ₁ p.1.1) * isingSpin (σ₂ p.1.1)) *
          (isingSpin (σ₁ p.1.2) * isingSpin (σ₂ p.1.2))) =
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0 := by
      rw [sum_subtype_lt fun p ↦ Δ2 (species p.1) (species p.2) *
        (isingSpin (σ₁ p.1) * isingSpin (σ₂ p.1)) *
        (isingSpin (σ₁ p.2) * isingSpin (σ₂ p.2))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    have hswap :
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          if j < i then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hji
      · have hsym : Δ2 (species j) (species i) = Δ2 (species i) (species j) :=
          congrFun (congrFun hΔ2_symm (species i)) (species j)
        rw [hsym]; ring
      · rfl
    rw [hsub]
    have h2 :
        2 * (∑ i : Fin N, ∑ j : Fin N,
          if i < j then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0) =
        (∑ i : Fin N, ∑ j : Fin N,
          if i < j then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0) +
        (∑ i : Fin N, ∑ j : Fin N,
          if j < i then Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) else 0) := by
      conv_lhs => rw [two_mul]
      congr 1
    rw [h2, ← Finset.sum_add_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hdiag_i : Δ2 (species i) (species i) =
        Δ2 (species i) (species i) *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
          (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := by
      cases σ₁ i <;> cases σ₂ i <;> simp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    conv_rhs => arg 1; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← hdiag_i]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · exact absurd rfl hne
    · simp [hji, lt_asymm hji]
  have hgroup :
      (∑ i : Fin N, ∑ j : Fin N, Δ2 (species i) (species j) *
        (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
        (isingSpin (σ₁ j) * isingSpin (σ₂ j))) =
      (N : ℝ) ^ 2 * ∑ s : Fin m, ∑ t : Fin m,
        (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
          symmProfile Δ2 (lamN N species) s t *
          (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t) := by
    have hpart_i : ∀ f : Fin N → ℝ,
        ∑ i : Fin N, f i = ∑ s : Fin m, ∑ i ∈ speciesSet species s, f i := by
      intro f
      rw [← Finset.sum_biUnion (fun s _ t _ hst ↦ speciesSet_disjoint species hst),
        biUnion_speciesSet]
    rw [hpart_i]
    simp_rw [hpart_i (fun j ↦ _)]
    have hblock : ∀ s t : Fin m,
        (∑ i ∈ speciesSet species s, ∑ j ∈ speciesSet species t,
          Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j))) =
        (N : ℝ) ^ 2 *
          ((Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
            symmProfile Δ2 (lamN N species) s t *
            (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) := by
      intro s t
      have hst_val :
          (∑ i ∈ speciesSet species s, ∑ j ∈ speciesSet species t,
            Δ2 (species i) (species j) *
              (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
              (isingSpin (σ₁ j) * isingSpin (σ₂ j))) =
          Δ2 s t *
            (∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (∑ j ∈ speciesSet species t, isingSpin (σ₁ j) * isingSpin (σ₂ j)) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mem_speciesSet_iff.mp hi, mem_speciesSet_iff.mp hj]
      rw [hst_val, symmProfile_eq_symmScaledMatrix, symmScaledMatrix_apply]
      have hsum_s : (∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i)) =
          (N : ℝ) * lamN N species s * speciesOverlap species σ₁ σ₂ s := by
        rcases eq_or_ne (speciesSet species s).card 0 with hc | hc
        · have hempty : speciesSet species s = ∅ := Finset.card_eq_zero.mp hc
          simp [hempty, lamN_def]
        · rw [lamN_def, speciesOverlap_def]
          have hc_ne : ((speciesSet species s).card : ℝ) ≠ 0 := by exact_mod_cast hc
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          field_simp [hc_ne, hN_ne]
      have hsum_t : (∑ j ∈ speciesSet species t, isingSpin (σ₁ j) * isingSpin (σ₂ j)) =
          (N : ℝ) * lamN N species t * speciesOverlap species σ₁ σ₂ t := by
        rcases eq_or_ne (speciesSet species t).card 0 with hc | hc
        · have hempty : speciesSet species t = ∅ := Finset.card_eq_zero.mp hc
          simp [hempty, lamN_def]
        · rw [lamN_def, speciesOverlap_def]
          have hc_ne : ((speciesSet species t).card : ℝ) ≠ 0 := by exact_mod_cast hc
          have hN_ne : (N : ℝ) ≠ 0 := by positivity
          field_simp [hc_ne, hN_ne]
      rw [hsum_s, hsum_t]
      have hsq_s : Real.sqrt (lamN N species s) * Real.sqrt (lamN N species s) =
          lamN N species s := Real.mul_self_sqrt (lamN_nonneg N species s)
      have hsq_t : Real.sqrt (lamN N species t) * Real.sqrt (lamN N species t) =
          lamN N species t := Real.mul_self_sqrt (lamN_nonneg N species t)
      calc Δ2 s t * ((N : ℝ) * lamN N species s * speciesOverlap species σ₁ σ₂ s) *
              ((N : ℝ) * lamN N species t * speciesOverlap species σ₁ σ₂ t)
          = (N : ℝ) ^ 2 * (Δ2 s t *
              ((Real.sqrt (lamN N species s) * Real.sqrt (lamN N species s)) *
                speciesOverlap species σ₁ σ₂ s) *
              ((Real.sqrt (lamN N species t) * Real.sqrt (lamN N species t)) *
                speciesOverlap species σ₁ σ₂ t)) := by
            rw [hsq_s, hsq_t]; ring
        _ = (N : ℝ) ^ 2 *
              ((Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
                (Real.sqrt (lamN N species s) * Δ2 s t * Real.sqrt (lamN N species t)) *
                (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) := by ring
    have hswap_st :
        (∑ s : Fin m, ∑ i ∈ speciesSet species s, ∑ t : Fin m, ∑ j ∈ speciesSet species t,
          Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j))) =
        ∑ s : Fin m, ∑ t : Fin m, ∑ i ∈ speciesSet species s, ∑ j ∈ speciesSet species t,
          Δ2 (species i) (species j) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
            (isingSpin (σ₁ j) * isingSpin (σ₂ j)) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    rw [hswap_st]
    calc ∑ s : Fin m, ∑ t : Fin m,
            ∑ i ∈ speciesSet species s, ∑ j ∈ speciesSet species t,
              Δ2 (species i) (species j) *
                (isingSpin (σ₁ i) * isingSpin (σ₂ i)) *
                (isingSpin (σ₁ j) * isingSpin (σ₂ j))
        = ∑ s : Fin m, ∑ t : Fin m, (N : ℝ) ^ 2 *
            ((Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
              symmProfile Δ2 (lamN N species) s t *
              (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ hblock s t
      _ = (N : ℝ) ^ 2 * ∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
              symmProfile Δ2 (lamN N species) s t *
              (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t) := by
          simp_rw [← Finset.mul_sum]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  calc (β ^ 2 / (N : ℝ)) * ∑ p : Idx, Δ2 (species p.1.1) (species p.1.2) *
          (isingSpin (σ₁ p.1.1) * isingSpin (σ₂ p.1.1)) *
          (isingSpin (σ₁ p.1.2) * isingSpin (σ₂ p.1.2))
      = (β ^ 2 / (2 * (N : ℝ))) *
          (2 * ∑ p : Idx, Δ2 (species p.1.1) (species p.1.2) *
            (isingSpin (σ₁ p.1.1) * isingSpin (σ₂ p.1.1)) *
            (isingSpin (σ₁ p.1.2) * isingSpin (σ₂ p.1.2))) := by ring
    _ = (β ^ 2 / (2 * (N : ℝ))) *
          ((N : ℝ) ^ 2 * (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
              symmProfile Δ2 (lamN N species) s t *
              (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) -
            ∑ i : Fin N, Δ2 (species i) (species i)) := by rw [hfull, hgroup]
    _ = (β ^ 2 * (N : ℝ) / 2) *
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
              symmProfile Δ2 (lamN N species) s t *
              (Real.sqrt (lamN N species t) * speciesOverlap species σ₁ σ₂ t)) -
        (β ^ 2 / (2 * (N : ℝ))) * ∑ i : Fin N, Δ2 (species i) (species i) := by
          field_simp [hN_ne]

/-- Decoupled Gaussian cavity field
$v_\xi(\sigma) = \sum_{i=1}^N \beta \sqrt{(\Delta^2 \Lambda \mathbf{q})_{s(i)}} \, \xi_i \sigma_i$
used at the $t = 0$ endpoint of Talagrand's smart-path interpolation. -/
noncomputable def cavityField {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (β : ℝ) (q : Fin m → ℝ)
    (ξ : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  ∑ i : Fin N,
    β * Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q (species i)) *
      ξ i * isingSpin (σ i)

/-- Definitional unfolding of `cavityField`. -/
theorem cavityField_def {m N : ℕ} (Δ2 : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (species : Fin N → Fin m) (β : ℝ) (q : Fin m → ℝ)
    (ξ : Fin N → ℝ) (σ : Fin N → Bool) :
    cavityField Δ2 lam species β q ξ σ =
      ∑ i : Fin N,
        β * Real.sqrt ((Δ2 * Matrix.diagonal lam).mulVec q (species i)) *
          ξ i * isingSpin (σ i) := by
  unfold cavityField; rfl

theorem cavityField_hasGaussianLaw_and_mean {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (β : ℝ) (q : Fin m → ℝ) :
    let P_ξ : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
    HasGaussianLaw (fun ξ : Fin N → ℝ ↦ cavityField Δ2 lam species β q ξ) P_ξ ∧
      ∀ σ : Fin N → Bool, ∫ ξ : Fin N → ℝ, cavityField Δ2 lam species β q ξ σ ∂P_ξ = 0 := by
  intro P_ξ
  have hind : iIndepFun (fun (i : Fin N) (ξ : Fin N → ℝ) ↦ ξ i) P_ξ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin N, HasLaw (fun ξ : Fin N → ℝ ↦ ξ i) (gaussianReal 0 1) P_ξ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq⟩
  have hid_gauss : HasGaussianLaw (id : (Fin N → ℝ) → (Fin N → ℝ)) P_ξ :=
    hind.hasGaussianLaw fun i ↦ (hlaw i).hasGaussianLaw
  let L : (Fin N → ℝ) →L[ℝ] ((Fin N → Bool) → ℝ) :=
    { toLinearMap :=
        { toFun := fun ξ σ ↦ cavityField Δ2 lam species β q ξ σ
          map_add' := fun x y ↦ by
            ext σ; simp only [cavityField, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            ext σ; simp only [cavityField, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring }
      cont := by
        refine continuous_pi fun σ ↦ ?_
        dsimp only [cavityField]; fun_prop }
  refine ⟨hid_gauss.map_fun L, fun σ ↦ ?_⟩
  simp only [cavityField]
  rw [integral_finsetSum _ fun i _ ↦
    ((hlaw i).hasGaussianLaw.integrable.const_mul _).mul_const _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, (hlaw i).integral_eq,
    integral_id_gaussianReal, mul_zero, zero_mul]

private lemma cavityField_cov {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t)
    {species : Fin N → Fin m} (β : ℝ) {q : Fin m → ℝ} (hq : ∀ s, 0 ≤ q s)
    (σ₁ σ₂ : Fin N → Bool) :
    let P_ξ : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
    ∫ ξ : Fin N → ℝ,
        cavityField Δ2 (lamN N species) species β q ξ σ₁ *
          cavityField Δ2 (lamN N species) species β q ξ σ₂ ∂P_ξ =
      β ^ 2 * (N : ℝ) *
        ∑ s : Fin m, ∑ t : Fin m,
          (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
            symmProfile Δ2 (lamN N species) s t *
            (Real.sqrt (lamN N species t) * q t) := by
  intro P_ξ
  have hind : iIndepFun (fun (i : Fin N) (ξ : Fin N → ℝ) ↦ ξ i) P_ξ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin N, HasLaw (fun ξ : Fin N → ℝ ↦ ξ i) (gaussianReal 0 1) P_ξ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).map_eq⟩
  have hint_ξ : ∀ i : Fin N, Integrable (fun ξ : Fin N → ℝ ↦ ξ i) P_ξ :=
    fun i ↦ (hlaw i).hasGaussianLaw.integrable
  have hmean_ξ : ∀ i : Fin N, ∫ ξ : Fin N → ℝ, ξ i ∂P_ξ = 0 := fun i ↦ by
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  have hsq_ξ : ∀ i : Fin N, ∫ ξ : Fin N → ℝ, (ξ i) ^ 2 ∂P_ξ = 1 := fun i ↦ by
    have hmap : ∫ ξ : Fin N → ℝ, (ξ i) ^ 2 ∂P_ξ = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
      rw [← (hlaw i).map_eq, integral_map (hlaw i).aemeasurable (by fun_prop)]
    rw [hmap, integral_sq_gaussianReal_zero]
    norm_num
  have hprod_ξ : ∀ i j : Fin N, Integrable (fun ξ : Fin N → ℝ ↦ ξ i * ξ j) P_ξ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have heq : (fun ξ : Fin N → ℝ ↦ ξ i * ξ i) = fun ξ ↦ (ξ i) ^ 2 := by ext ξ; ring
      rw [heq]
      exact (((hlaw i).hasGaussianLaw).memLp (p := (2 : ℝ≥0∞))
        (by simp)).integrable_norm_pow' |>.congr (ae_of_all _ fun ξ ↦ by simp)
    · exact (hind.indepFun hij).integrable_mul (hint_ξ i) (hint_ξ j)
  have hcov_ξ : ∀ i j : Fin N, ∫ ξ : Fin N → ℝ, ξ i * ξ j ∂P_ξ = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]; exact hsq_ξ i
    · simp only [hij, ↓reduceIte]
      rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
        (hint_ξ i).aestronglyMeasurable (hint_ξ j).aestronglyMeasurable,
        hmean_ξ i, hmean_ξ j, mul_zero]
  set c : Fin N → ℝ := fun i ↦
    β * Real.sqrt ((Δ2 * Matrix.diagonal (lamN N species)).mulVec q (species i))
  have hexp_prod : ∀ ξ : Fin N → ℝ,
      cavityField Δ2 (lamN N species) species β q ξ σ₁ *
        cavityField Δ2 (lamN N species) species β q ξ σ₂ =
      ∑ i : Fin N, ∑ j : Fin N,
        (c i * c j * isingSpin (σ₁ i) * isingSpin (σ₂ j)) * (ξ i * ξ j) := by
    intro ξ
    simp only [cavityField, c, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp_prod]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hprod_ξ i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hprod_ξ _ j).const_mul _]
  have hdiag :
      (∑ i : Fin N, ∑ j : Fin N,
        ∫ ξ : Fin N → ℝ, (c i * c j * isingSpin (σ₁ i) * isingSpin (σ₂ j)) * (ξ i * ξ j) ∂P_ξ) =
      ∑ i : Fin N, c i ^ 2 * (isingSpin (σ₁ i) * isingSpin (σ₂ i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [integral_const_mul, hcov_ξ]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring_nf
  rw [hdiag]
  have hmv_nn : ∀ s : Fin m, 0 ≤ (Δ2 * Matrix.diagonal (lamN N species)).mulVec q s := by
    intro s
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (hq t)
  have hci_sq : ∀ i : Fin N,
      c i ^ 2 = β ^ 2 * (Δ2 * Matrix.diagonal (lamN N species)).mulVec q (species i) := by
    intro i; dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (hmv_nn (species i))]
  simp_rw [hci_sq]
  have hpart_i : ∀ f : Fin N → ℝ,
      ∑ i : Fin N, f i = ∑ s : Fin m, ∑ i ∈ speciesSet species s, f i := by
    intro f
    rw [← Finset.sum_biUnion (fun s _ t _ hst ↦ speciesSet_disjoint species hst),
      biUnion_speciesSet]
  rw [hpart_i]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  calc ∑ s : Fin m, ∑ i ∈ speciesSet species s,
          β ^ 2 * (Δ2 * Matrix.diagonal (lamN N species)).mulVec q (species i) *
            (isingSpin (σ₁ i) * isingSpin (σ₂ i))
      = ∑ s : Fin m,
          β ^ 2 * (Δ2 * Matrix.diagonal (lamN N species)).mulVec q s *
            ∑ i ∈ speciesSet species s, isingSpin (σ₁ i) * isingSpin (σ₂ i) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mem_speciesSet_iff.mp hi]
    _ = ∑ s : Fin m,
          β ^ 2 * (Δ2 * Matrix.diagonal (lamN N species)).mulVec q s *
            ((N : ℝ) * lamN N species s * speciesOverlap species σ₁ σ₂ s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          congr 1
          rcases eq_or_ne (speciesSet species s).card 0 with hc | hc
          · have hempty : speciesSet species s = ∅ := Finset.card_eq_zero.mp hc
            simp [hempty, lamN_def]
          · rw [lamN_def, speciesOverlap_def]
            have hc_ne : ((speciesSet species s).card : ℝ) ≠ 0 := by exact_mod_cast hc
            field_simp [hc_ne, hN_ne]
    _ = β ^ 2 * (N : ℝ) *
          ∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
              symmProfile Δ2 (lamN N species) s t *
              (Real.sqrt (lamN N species t) * q t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            symmProfile_eq_symmScaledMatrix, symmScaledMatrix_apply, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hsq_s : Real.sqrt (lamN N species s) * Real.sqrt (lamN N species s) =
              lamN N species s := Real.mul_self_sqrt (lamN_nonneg N species s)
          have hsq_t : Real.sqrt (lamN N species t) * Real.sqrt (lamN N species t) =
              lamN N species t := Real.mul_self_sqrt (lamN_nonneg N species t)
          calc β ^ 2 * (Δ2 s t * lamN N species t * q t) *
                  ((N : ℝ) * lamN N species s * speciesOverlap species σ₁ σ₂ s)
              = β ^ 2 * (N : ℝ) * (Δ2 s t *
                  (Real.sqrt (lamN N species t) * Real.sqrt (lamN N species t) * q t) *
                  (Real.sqrt (lamN N species s) * Real.sqrt (lamN N species s) *
                    speciesOverlap species σ₁ σ₂ s)) := by
                rw [hsq_s, hsq_t]; ring
            _ = β ^ 2 * (N : ℝ) *
                  ((Real.sqrt (lamN N species s) * speciesOverlap species σ₁ σ₂ s) *
                    (Real.sqrt (lamN N species s) * Δ2 s t * Real.sqrt (lamN N species t)) *
                    (Real.sqrt (lamN N species t) * q t)) := by ring

end DisorderAndCovariances

section SmartPathComparison

private lemma replicaPartition_pos' {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    0 < replicaPartition h x := by
  rw [replicaPartition_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma replicaWeight_nonneg' {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    0 ≤ replicaWeight h x σ := by
  rw [replicaWeight_def]
  exact div_nonneg (Real.exp_pos _).le (replicaPartition_pos' h x).le

private lemma sum_replicaWeight' {N : ℕ} (h : ℝ) (x : (Fin N → Bool) → ℝ) :
    ∑ σ : Fin N → Bool, replicaWeight h x σ = 1 := by
  simp only [replicaWeight_def, ← Finset.sum_div, ← replicaPartition_def]
  exact div_self (replicaPartition_pos' h x).ne'

private lemma second_deriv_replicaOverlapMgf_eq {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ) (τ₁ τ₂ : Fin N → Bool) :
    fderiv ℝ (fun y ↦ fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η) y (Pi.single τ₂ 1))
        x (Pi.single τ₁ 1) =
      fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η))
        x (Pi.single τ₁ 1) (Pi.single τ₂ 1) := by
  have hcd := contDiff_replicaOverlapMgf Δ2 lam species q h η
  have h1 : HasFDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single τ₂ 1)) ∘
        fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single τ₂ 1)).comp
        (fderiv ℝ (fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single τ₂ 1)).hasFDerivAt.comp x
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single τ₂ 1)) ∘
    fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η)) x (Pi.single τ₁ 1) = _
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma sum_weighted_second_fderiv_replicaOverlapMgf {m N : ℕ}
    (Δ2 : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (species : Fin N → Fin m) (q : Fin m → ℝ) (h η : ℝ)
    (x : (Fin N → Bool) → ℝ)
    (A : (Fin N → Bool) → (Fin N → Bool) → ℝ) (c₀ : ℝ)
    (hA_symm : ∀ σ₁ σ₂ : Fin N → Bool, A σ₁ σ₂ = A σ₂ σ₁)
    (hA_diag : ∀ σ₁ σ₂ : Fin N → Bool, A σ₁ σ₁ = A σ₂ σ₂) :
    (1 / 2 : ℝ) * ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      (A τ₁ τ₂ + c₀) *
        fderiv ℝ (fun y ↦ fderiv ℝ (replicaOverlapMgf Δ2 lam species q h η) y (Pi.single τ₂ 1))
          x (Pi.single τ₁ 1) =
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
        replicaWeight h x σ₁ * replicaWeight h x σ₂ * A σ₁ σ₂ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂) -
      4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        replicaWeight h x σ₁ * replicaWeight h x σ₂ * replicaWeight h x σ₃ * A σ₁ σ₃ *
          mskOverlapWeight Δ2 lam species q η σ₁ σ₂) +
      3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool,
        replicaWeight h x σ₃ * replicaWeight h x σ₄ * A σ₃ σ₄) *
        replicaOverlapMgf Δ2 lam species q h η x := by
  let B : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun τ₁ τ₂ ↦ A τ₁ τ₂ + c₀
  have hB_symm : ∀ σ₁ σ₂, B σ₁ σ₂ = B σ₂ σ₁ := fun σ₁ σ₂ ↦ by simp [B, hA_symm σ₁ σ₂]
  have hB_diag : ∀ σ₁ σ₂, B σ₁ σ₁ = B σ₂ σ₂ := fun σ₁ σ₂ ↦ by simp [B, hA_diag σ₁ σ₂]
  let w : (Fin N → Bool) → ℝ := replicaWeight h x
  let W : (Fin N → Bool) → (Fin N → Bool) → ℝ := mskOverlapWeight Δ2 lam species q η
  let F0 : ℝ := replicaOverlapMgf Δ2 lam species q h η x
  have hw_sum : ∑ σ : Fin N → Bool, w σ = 1 := sum_replicaWeight' h x
  have hW_symm : ∀ σ₁ σ₂, W σ₁ σ₂ = W σ₂ σ₁ := fun σ₁ σ₂ ↦ by
    simp only [W, mskOverlapWeight_def, speciesOverlap_comm]
  have hF0_eq : F0 = ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * W σ₁ σ₂ :=
    replicaOverlapMgf_def Δ2 lam species q h η x
  simp_rw [second_deriv_replicaOverlapMgf_eq, second_fderiv_replicaOverlapMgf_single]
  have hsplit :
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, B τ₁ τ₂ *
        (2 * w τ₁ * w τ₂ * W τ₁ τ₂ +
          (if τ₁ = τ₂ then 2 * w τ₁ * ∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂ else 0) -
          4 * w τ₁ * w τ₂ * (∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂) -
          4 * w τ₁ * w τ₂ * (∑ σ₁ : Fin N → Bool, w σ₁ * W σ₁ τ₂) -
          (if τ₁ = τ₂ then 2 * w τ₁ * F0 else 0) +
          6 * w τ₁ * w τ₂ * F0)) =
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, 2 * w τ₁ * w τ₂ * B τ₁ τ₂ * W τ₁ τ₂) +
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
        if τ₁ = τ₂ then 2 * w τ₁ * B τ₁ τ₂ * ∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂ else 0) -
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
        4 * w τ₁ * w τ₂ * B τ₁ τ₂ * ∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂) -
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
        4 * w τ₁ * w τ₂ * B τ₁ τ₂ * ∑ σ₁ : Fin N → Bool, w σ₁ * W σ₁ τ₂) -
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
        if τ₁ = τ₂ then 2 * w τ₁ * B τ₁ τ₂ * F0 else 0) +
      (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, 6 * w τ₁ * w τ₂ * B τ₁ τ₂ * F0) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have ht1 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, 2 * w τ₁ * w τ₂ * B τ₁ τ₂ * W τ₁ τ₂) =
      2 * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * B σ₁ σ₂ * W σ₁ σ₂ := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let τ₀ : Fin N → Bool := fun _ ↦ false
  have ht2 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      if τ₁ = τ₂ then 2 * w τ₁ * B τ₁ τ₂ * ∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂ else 0) =
      2 * B τ₀ τ₀ * F0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hF0_eq]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [hB_diag τ₁ τ₀]; ring
  have ht3 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      4 * w τ₁ * w τ₂ * B τ₁ τ₂ * ∑ σ₂ : Fin N → Bool, w σ₂ * W τ₁ σ₂) =
      4 * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        w σ₁ * w σ₂ * w σ₃ * B σ₁ σ₃ * W σ₁ σ₂ := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦ by ring
  have ht4 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      4 * w τ₁ * w τ₂ * B τ₁ τ₂ * ∑ σ₁ : Fin N → Bool, w σ₁ * W σ₁ τ₂) =
      4 * ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        w σ₁ * w σ₂ * w σ₃ * B σ₁ σ₃ * W σ₁ σ₂ := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦ ?_
    rw [hB_symm σ₃ σ₁, hW_symm σ₂ σ₁]; ring
  have ht5 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
      if τ₁ = τ₂ then 2 * w τ₁ * B τ₁ τ₂ * F0 else 0) = 2 * B τ₀ τ₀ * F0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiag_sum : (∑ τ₁ : Fin N → Bool, 2 * w τ₁ * B τ₁ τ₁ * F0) =
        (2 * B τ₀ τ₀ * F0) * ∑ τ₁ : Fin N → Bool, w τ₁ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      rw [hB_diag τ₁ τ₀]; ring
    rw [hdiag_sum, hw_sum, mul_one]
  have ht6 : (∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool, 6 * w τ₁ * w τ₂ * B τ₁ τ₂ * F0) =
      6 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * B σ₃ σ₄) * F0 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  have hc₀_1 : (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * B σ₁ σ₂ * W σ₁ σ₂) =
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) + c₀ * F0 := by
    rw [hF0_eq]; simp_rw [B, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc₀_3 : (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
      w σ₁ * w σ₂ * w σ₃ * B σ₁ σ₃ * W σ₁ σ₂) =
      (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) + c₀ * F0 := by
    have h3 : (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        w σ₁ * w σ₂ * w σ₃ * c₀ * W σ₁ σ₂) = c₀ * F0 := by
      have hinner : ∀ σ₁ σ₂ : Fin N → Bool,
          (∑ σ₃ : Fin N → Bool, w σ₁ * w σ₂ * w σ₃ * c₀ * W σ₁ σ₂) =
          (c₀ * (w σ₁ * w σ₂ * W σ₁ σ₂)) * ∑ σ₃ : Fin N → Bool, w σ₃ := by
        intro σ₁ σ₂; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hinner, hw_sum, mul_one, ← Finset.mul_sum, hF0_eq]
    rw [← h3]; simp_rw [B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc₀_6 : (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * B σ₃ σ₄) =
      (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) + c₀ := by
    have h1 : (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * c₀) = c₀ := by
      have hinner : ∀ σ₃ : Fin N → Bool,
          (∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * c₀) = (c₀ * w σ₃) * ∑ σ₄ : Fin N → Bool, w σ₄ := by
        intro σ₃; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hinner, hw_sum, mul_one, ← Finset.mul_sum, hw_sum, mul_one]
    rw [← h1]; simp_rw [B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hc₀_1, hc₀_3, hc₀_6]; ring

theorem gaussianSmartPathOp_replicaOverlapMgf_ineq {m N : ℕ} (hN : 0 < N)
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ s t, 0 ≤ Δ2 s t) (hΔ2_symm : Δ2.IsSymm)
    {species : Fin N → Fin m} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → Fin N → Fin N → ℝ} (hg : IsMskDisorder Δ2 species P g)
    (β : ℝ) {q : Fin m → ℝ} (hq : ∀ s, 0 ≤ q s) (h : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (x : (Fin N → Bool) → ℝ) :
    let P_ξ : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
    let P' : Measure (Ω × (Fin N → ℝ)) := P.prod P_ξ
    let u : (Ω × (Fin N → ℝ)) → (Fin N → Bool) → ℝ := fun p ↦ mskField β N (g p.1)
    let v : (Ω × (Fin N → ℝ)) → (Fin N → Bool) → ℝ :=
      fun p ↦ cavityField Δ2 (lamN N species) species β q p.2
    gaussianSmartPathOp u v P' (replicaOverlapMgf Δ2 (lamN N species) species q h η) x -
      2 * indefiniteIndicator Δ2 * β ^ 2 * (N : ℝ) *
        (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          replicaWeight h x σ₁ * replicaWeight h x σ₂ *
            overlapQuadForm Δ2 (lamN N species)
              (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s) *
            mskOverlapWeight Δ2 (lamN N species) species q η σ₁ σ₂) ≤ 0 := by
  intro P_ξ P' u v
  have hP : IsProbabilityMeasure P := hg.1
  let lamN' := lamN N species
  let A : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
    ∑ s : Fin m, ∑ t : Fin m,
      (Real.sqrt (lamN' s) * (speciesOverlap species σ₁ σ₂ s - q s)) *
        symmProfile Δ2 lamN' s t *
        (Real.sqrt (lamN' t) * (speciesOverlap species σ₁ σ₂ t - q t))
  let Pform : (Fin N → Bool) → (Fin N → Bool) → ℝ := fun σ₁ σ₂ ↦
    overlapQuadForm Δ2 lamN' (fun s ↦ speciesOverlap species σ₁ σ₂ s - q s)
  let c₀ : ℝ :=
    -((∑ s : Fin m, ∑ t : Fin m,
        (Real.sqrt (lamN' s) * q s) * symmProfile Δ2 lamN' s t * (Real.sqrt (lamN' t) * q t)) +
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, Δ2 (species i) (species i))
  have hcov_u : ∀ σ₁ σ₂ : Fin N → Bool,
      ∫ p : Ω × (Fin N → ℝ), u p σ₁ * u p σ₂ ∂P' =
        ∫ ω, mskField β N (g ω) σ₁ * mskField β N (g ω) σ₂ ∂P := by
    intro σ₁ σ₂
    have hu_int : Integrable (fun ω : Ω ↦ mskField β N (g ω) σ₁ * mskField β N (g ω) σ₂) P := by
      have hu_g := (mskField_hasGaussianLaw_and_mean hg β).1
      have h1 : MemLp (fun ω : Ω ↦ mskField β N (g ω) σ₁) 2 P := (hu_g.eval σ₁).memLp (by simp)
      have h2 : MemLp (fun ω : Ω ↦ mskField β N (g ω) σ₂) 2 P := (hu_g.eval σ₂).memLp (by simp)
      exact h1.integrable_mul h2
    dsimp only [P', u]
    rw [MeasureTheory.integral_prod _ (hu_int.comp_fst P_ξ)]
    simp [integral_const]
  have hcov_v : ∀ σ₁ σ₂ : Fin N → Bool,
      ∫ p : Ω × (Fin N → ℝ), v p σ₁ * v p σ₂ ∂P' =
        ∫ ξ : Fin N → ℝ, cavityField Δ2 lamN' species β q ξ σ₁ *
          cavityField Δ2 lamN' species β q ξ σ₂ ∂P_ξ := by
    intro σ₁ σ₂
    have hv_int : Integrable (fun ξ : Fin N → ℝ ↦
        cavityField Δ2 lamN' species β q ξ σ₁ * cavityField Δ2 lamN' species β q ξ σ₂) P_ξ := by
      have hv_g := (cavityField_hasGaussianLaw_and_mean Δ2 lamN' species β q).1
      have h1 : MemLp (fun ξ ↦ cavityField Δ2 lamN' species β q ξ σ₁) 2 P_ξ :=
        (hv_g.eval σ₁).memLp (by simp)
      have h2 : MemLp (fun ξ ↦ cavityField Δ2 lamN' species β q ξ σ₂) 2 P_ξ :=
        (hv_g.eval σ₂).memLp (by simp)
      exact h1.integrable_mul h2
    dsimp only [P', v]
    rw [MeasureTheory.integral_prod _ (hv_int.comp_snd P)]
    simp [integral_const]
  have hcov_diff : ∀ σ₁ σ₂ : Fin N → Bool,
      (∫ p, u p σ₁ * u p σ₂ ∂P') - (∫ p, v p σ₁ * v p σ₂ ∂P') =
        (β ^ 2 * (N : ℝ) / 2) * (A σ₁ σ₂ + c₀) := by
    intro σ₁ σ₂
    rw [hcov_u, hcov_v, mskField_cov hN hΔ2 hΔ2_symm hg, cavityField_cov hN hΔ2 β hq]
    have hM_symm : (symmProfile Δ2 lamN').IsSymm := by
      rw [symmProfile_eq_symmScaledMatrix]; exact symmScaledMatrix_isSymm hΔ2_symm lamN'
    have hbilin : A σ₁ σ₂ =
        (∑ s : Fin m, ∑ t : Fin m,
          (Real.sqrt (lamN' s) * speciesOverlap species σ₁ σ₂ s) * symmProfile Δ2 lamN' s t *
            (Real.sqrt (lamN' t) * speciesOverlap species σ₁ σ₂ t)) -
        2 * (∑ s : Fin m, ∑ t : Fin m,
          (Real.sqrt (lamN' s) * speciesOverlap species σ₁ σ₂ s) * symmProfile Δ2 lamN' s t *
            (Real.sqrt (lamN' t) * q t)) +
        (∑ s : Fin m, ∑ t : Fin m,
          (Real.sqrt (lamN' s) * q s) * symmProfile Δ2 lamN' s t *
            (Real.sqrt (lamN' t) * q t)) := by
      have hcross :
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * q s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * speciesOverlap species σ₁ σ₂ t)) =
          ∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * speciesOverlap species σ₁ σ₂ s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * q t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        have hst : symmProfile Δ2 lamN' t s = symmProfile Δ2 lamN' s t :=
          congrFun (congrFun hM_symm s) t
        rw [hst]; ring
      dsimp only [A]
      have hexp :
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * (speciesOverlap species σ₁ σ₂ s - q s)) *
              symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * (speciesOverlap species σ₁ σ₂ t - q t))) =
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * speciesOverlap species σ₁ σ₂ s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * speciesOverlap species σ₁ σ₂ t)) -
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * speciesOverlap species σ₁ σ₂ s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * q t)) -
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * q s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * speciesOverlap species σ₁ σ₂ t)) +
          (∑ s : Fin m, ∑ t : Fin m,
            (Real.sqrt (lamN' s) * q s) * symmProfile Δ2 lamN' s t *
              (Real.sqrt (lamN' t) * q t)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hcross]; ring
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    dsimp only [c₀, lamN'] at hbilin ⊢
    rw [hbilin]; field_simp [hN_ne]; ring
  have hA_symm : ∀ σ₁ σ₂ : Fin N → Bool, A σ₁ σ₂ = A σ₂ σ₁ := fun σ₁ σ₂ ↦ by
    simp only [A, speciesOverlap_comm]
  have hA_diag : ∀ σ₁ σ₂ : Fin N → Bool, A σ₁ σ₁ = A σ₂ σ₂ := by
    intro σ₁ σ₂
    have hself : ∀ (σ : Fin N → Bool) (s : Fin m),
        speciesOverlap species σ σ s = if (speciesSet species s).Nonempty then 1 else 0 := by
      intro σ s; split_ifs with hs
      · exact speciesOverlap_self species σ hs
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; simp [speciesOverlap_def, hs]
    simp only [A, hself]
  let w : (Fin N → Bool) → ℝ := replicaWeight h x
  let W : (Fin N → Bool) → (Fin N → Bool) → ℝ := mskOverlapWeight Δ2 lamN' species q η
  have hw_nn : ∀ σ, 0 ≤ w σ := replicaWeight_nonneg' h x
  have hw_sum : ∑ σ : Fin N → Bool, w σ = 1 := sum_replicaWeight' h x
  have hW_nn : ∀ σ₁ σ₂, 0 ≤ W σ₁ σ₂ := fun σ₁ σ₂ ↦ by
    dsimp only [W]; rw [mskOverlapWeight_def]; exact (Real.exp_pos _).le
  have hP_nn : ∀ σ₁ σ₂, 0 ≤ Pform σ₁ σ₂ := fun σ₁ σ₂ ↦ overlapQuadForm_nonneg Δ2 lamN' _
  have hA_le_P : ∀ σ₁ σ₂, |A σ₁ σ₂| ≤ Pform σ₁ σ₂ := fun σ₁ σ₂ ↦
    symmProfile_quad_abs_le_overlapQuadForm hΔ2_symm lamN' _
  have hop_eq :
      gaussianSmartPathOp u v P' (replicaOverlapMgf Δ2 lamN' species q h η) x =
      (β ^ 2 * (N : ℝ) / 2) *
        ((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) -
          4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
            w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) +
          3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) *
            replicaOverlapMgf Δ2 lamN' species q h η x) := by
    rw [gaussianSmartPathOp_apply]
    simp_rw [hcov_diff]
    have hpull :
        (1 / 2 : ℝ) * ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
          (β ^ 2 * (N : ℝ) / 2) * (A τ₁ τ₂ + c₀) *
            fderiv ℝ (fun y ↦ fderiv ℝ (replicaOverlapMgf Δ2 lamN' species q h η) y
              (Pi.single τ₂ 1)) x (Pi.single τ₁ 1) =
        (β ^ 2 * (N : ℝ) / 2) *
          ((1 / 2 : ℝ) * ∑ τ₁ : Fin N → Bool, ∑ τ₂ : Fin N → Bool,
            (A τ₁ τ₂ + c₀) *
              fderiv ℝ (fun y ↦ fderiv ℝ (replicaOverlapMgf Δ2 lamN' species q h η) y
                (Pi.single τ₂ 1)) x (Pi.single τ₁ 1)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_weighted_second_fderiv_replicaOverlapMgf Δ2 lamN' species q h η x A c₀
      hA_symm hA_diag]
  have hcheb_global :
      (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄) *
        replicaOverlapMgf Δ2 lamN' species q h η x ≤
      ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂ := by
    let wp : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ w p.1 * w p.2
    let fp : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ Pform p.1 p.2
    let gp : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦ W p.1 p.2
    have hwp_nn : ∀ p, 0 ≤ wp p := fun p ↦ mul_nonneg (hw_nn p.1) (hw_nn p.2)
    have hwp_sum : ∑ p : (Fin N → Bool) × (Fin N → Bool), wp p = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [wp, ← Finset.mul_sum, hw_sum, mul_one, hw_sum]
    have hmono : ∀ a b : (Fin N → Bool) × (Fin N → Bool), 0 ≤ (fp a - fp b) * (gp a - gp b) := by
      intro a b
      rcases le_total (fp a) (fp b) with hab | hba
      · have hg : gp a ≤ gp b := by
          dsimp only [gp, W]; rw [mskOverlapWeight_def, mskOverlapWeight_def]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hab (mul_nonneg hη (Nat.cast_nonneg N)))
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr hg)
      · have hg : gp b ≤ gp a := by
          dsimp only [gp, W]; rw [mskOverlapWeight_def, mskOverlapWeight_def]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hba (mul_nonneg hη (Nat.cast_nonneg N)))
        exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hg)
    have hc := chebyshev_assoc_sum hwp_nn hwp_sum hmono
    rw [replicaOverlapMgf_def]
    simpa only [Fintype.sum_prod_type, wp, fp, gp, mul_assoc] using hc
  rw [hop_eq]
  have hpref_nn : 0 ≤ β ^ 2 * (N : ℝ) / 2 := by positivity
  by_cases hpsd : Δ2.PosSemidef
  · have hα : indefiniteIndicator Δ2 = 1 :=
      indefiniteIndicator_eq_one_of_posSemidef hpsd
    have hA_eq_P : ∀ σ₁ σ₂, A σ₁ σ₂ = Pform σ₁ σ₂ := by
      intro σ₁ σ₂; dsimp only [A, Pform]; rw [overlapQuadForm_def]
      rw [symmProfileAbs_eq_symmProfile_of_posSemidef hpsd]
    have h13_nn : 0 ≤ ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
        w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂ :=
      Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦ Finset.sum_nonneg fun σ₃ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂)) (hw_nn σ₃))
          (hP_nn σ₁ σ₃)) (hW_nn σ₁ σ₂)
    simp_rw [hA_eq_P, hα]
    have hbr :
        ((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) -
          4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
            w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂) +
          3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄) *
            replicaOverlapMgf Δ2 lamN' species q h η x) -
        4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) ≤ 0 := by linarith
    have hrew :
        (β ^ 2 * (N : ℝ) / 2) *
          ((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) -
            4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
              w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂) +
            3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄) *
              replicaOverlapMgf Δ2 lamN' species q h η x) -
        2 * 1 * β ^ 2 * (N : ℝ) *
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) =
        (β ^ 2 * (N : ℝ) / 2) *
          (((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) -
            4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
              w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂) +
            3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄) *
              replicaOverlapMgf Δ2 lamN' species q h η x) -
          4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂)) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hpref_nn hbr
  · have hα : indefiniteIndicator Δ2 = 2 :=
      indefiniteIndicator_eq_two_of_not_posSemidef hpsd
    have h12_le :
        (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) ≤
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂ := by
      refine Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_
      have h1 : A σ₁ σ₂ ≤ Pform σ₁ σ₂ := (le_abs_self _).trans (hA_le_P σ₁ σ₂)
      have hc : 0 ≤ w σ₁ * w σ₂ * W σ₁ σ₂ :=
        mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂)) (hW_nn σ₁ σ₂)
      nlinarith
    have h13_neg_le :
        -(∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
            w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) ≤
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
          w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun σ₂ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun σ₃ _ ↦ ?_
      have h1 : -A σ₁ σ₃ ≤ Pform σ₁ σ₃ := (neg_le_abs _).trans (hA_le_P σ₁ σ₃)
      have hc : 0 ≤ w σ₁ * w σ₂ * w σ₃ * W σ₁ σ₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂)) (hw_nn σ₃)) (hW_nn σ₁ σ₂)
      nlinarith
    have h34_le :
        (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) ≤
        ∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄ := by
      refine Finset.sum_le_sum fun σ₃ _ ↦ Finset.sum_le_sum fun σ₄ _ ↦ ?_
      have h1 : A σ₃ σ₄ ≤ Pform σ₃ σ₄ := (le_abs_self _).trans (hA_le_P σ₃ σ₄)
      have hc : 0 ≤ w σ₃ * w σ₄ := mul_nonneg (hw_nn σ₃) (hw_nn σ₄)
      nlinarith
    have h13_le_12 :
        (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
          w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂) ≤
        ∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂ := by
      refine Finset.sum_le_sum fun σ₁ _ ↦ ?_
      have hinner_eq :
          (∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
            w σ₁ * w σ₂ * w σ₃ * Pform σ₁ σ₃ * W σ₁ σ₂) =
          w σ₁ * ((∑ σ₃ : Fin N → Bool, w σ₃ * Pform σ₁ σ₃) *
            (∑ σ₂ : Fin N → Bool, w σ₂ * W σ₁ σ₂)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦ by ring
      have hrhs_eq :
          (∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) =
          w σ₁ * ∑ σ₂ : Fin N → Bool, w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ₂ _ ↦ by ring
      rw [hinner_eq, hrhs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn σ₁)
      refine chebyshev_assoc_sum hw_nn hw_sum fun a b ↦ ?_
      rcases le_total (Pform σ₁ a) (Pform σ₁ b) with hab | hba
      · have hg : W σ₁ a ≤ W σ₁ b := by
          dsimp only [W]; rw [mskOverlapWeight_def, mskOverlapWeight_def]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hab (mul_nonneg hη (Nat.cast_nonneg N)))
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr hg)
      · have hg : W σ₁ b ≤ W σ₁ a := by
          dsimp only [W]; rw [mskOverlapWeight_def, mskOverlapWeight_def]
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hba (mul_nonneg hη (Nat.cast_nonneg N)))
        exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hg)
    have hF0_nn : 0 ≤ replicaOverlapMgf Δ2 lamN' species q h η x := by
      rw [replicaOverlapMgf_def]
      exact Finset.sum_nonneg fun σ₁ _ ↦ Finset.sum_nonneg fun σ₂ _ ↦
        mul_nonneg (mul_nonneg (hw_nn σ₁) (hw_nn σ₂)) (hW_nn σ₁ σ₂)
    rw [hα]
    have hbr :
        ((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) -
          4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
            w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) +
          3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) *
            replicaOverlapMgf Δ2 lamN' species q h η x) -
        8 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
          w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) ≤ 0 := by
      have h34_mul :
          (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) *
            replicaOverlapMgf Δ2 lamN' species q h η x ≤
          (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * Pform σ₃ σ₄) *
            replicaOverlapMgf Δ2 lamN' species q h η x :=
        mul_le_mul_of_nonneg_right h34_le hF0_nn
      linarith
    have hrew :
        (β ^ 2 * (N : ℝ) / 2) *
          ((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) -
            4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
              w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) +
            3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) *
              replicaOverlapMgf Δ2 lamN' species q h η x) -
        2 * 2 * β ^ 2 * (N : ℝ) *
          (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂) =
        (β ^ 2 * (N : ℝ) / 2) *
          (((∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, w σ₁ * w σ₂ * A σ₁ σ₂ * W σ₁ σ₂) -
            4 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool, ∑ σ₃ : Fin N → Bool,
              w σ₁ * w σ₂ * w σ₃ * A σ₁ σ₃ * W σ₁ σ₂) +
            3 * (∑ σ₃ : Fin N → Bool, ∑ σ₄ : Fin N → Bool, w σ₃ * w σ₄ * A σ₃ σ₄) *
              replicaOverlapMgf Δ2 lamN' species q h η x) -
          8 * (∑ σ₁ : Fin N → Bool, ∑ σ₂ : Fin N → Bool,
            w σ₁ * w σ₂ * Pform σ₁ σ₂ * W σ₁ σ₂)) := by ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hpref_nn hbr

end SmartPathComparison

end Papers.arxiv_2308_09099
