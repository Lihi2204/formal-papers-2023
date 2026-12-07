module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Defant, D. Galicer, M. Mansilla, M.
   Mastyło, S. Muro, "Projection constants for spaces of Dirichlet polynomials",
   arXiv:2302.00231, https://arxiv.org/abs/2302.00231, DOI:
   https://doi.org/10.1007/s00208-023-02781-w. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DirichletGroup.BohrProjection
public import PaperLib.Analysis.DirichletGroup.Ergodic
public import PaperLib.Analysis.DirichletGroup.Polynomial
public import PaperLib.NumberTheory.SteinhausMultiplicative.AsymptoticPillars
public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.SteinhausMultiplicative.LandauShell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Projection Constants of Spaces of Dirichlet Polynomials

Formalization of Section 3 (and the half-plane norm identity of Section 1) of Defant, Galicer,
Mansilla, Mastyło, and Muro, *Projection constants for spaces of Dirichlet polynomials*
(`main.tex`, `arXiv:2302.00231`), built on shared carriers in
`PaperLib.Analysis.DirichletGroup`, `PaperLib.Analysis.CompactAbelianProjection`, and
`PaperLib.NumberTheory.SteinhausMultiplicative`. Ergodic and Haar projection-constant integral
formulas are proved for arbitrary index types `ι` under local frequency injectivity
`Set.InjOn ω (J : Set ι)`, and positive-cutoff theorems on `Finset.Icc 1 x` constrain `ω` solely on
`Set.Ici 1` / `{n : ℕ // 1 ≤ n}` (`ω 0` unconstrained).

## Main declarations

- **Section 1 & 3.0–3.1**: `Papers.arxiv_2302_00231.dirichletPoly_halfPlane_norm_eq`,
  `Papers.arxiv_2302_00231.dirichletGroup_ergodic_mean`,
  `Papers.arxiv_2302_00231.bohrMap_isometry`,
  `Papers.arxiv_2302_00231.projectionConstant_dirichletPoly_ergodic`,
  `Papers.arxiv_2302_00231.projectionConstant_dirichletPoly_haar`.
- **Section 3.2 Case I**: `Papers.arxiv_2302_00231.thm_inte2_remainder_not_littleO`,
  `Papers.arxiv_2302_00231.projectionConstant_integerFreq_le_exact_and_asymptotic`,
  `Papers.arxiv_2302_00231.projectionConstant_linearIndependent_torus_and_limit`,
  `Papers.arxiv_2302_00231.projectionConstant_dirichletPoly_lambdaTwo_and_b2`,
  `Papers.arxiv_2302_00231.projectionConstant_submodule_of_isAddSidon`,
  `Papers.arxiv_2302_00231.projectionConstant_dirichletPoly_addSidon`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinarySubmodule_eq_steinhausFirstMoment`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinaryLe_eq_steinhausIntervalMoment`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinaryLe_harper_bounds`,
  `Papers.arxiv_2302_00231.ordinaryLeBohrEquiv`,
  `Papers.arxiv_2302_00231.ordinaryLeBohrEquiv_def`,
  `Papers.arxiv_2302_00231.ordinaryLeBohrEquiv_apply_sum`,
  `Papers.arxiv_2302_00231.ordinaryLeSubmodule_bohr_cor`.
- **Section 3.2 Case II**: `Papers.arxiv_2302_00231.smoothBoundedMaxExpFinset`,
  `Papers.arxiv_2302_00231.smoothBoundedMaxExpFinset_def`,
  `Papers.arxiv_2302_00231.mem_smoothBoundedMaxExpFinset`,
  `Papers.arxiv_2302_00231.ordinaryDelta_smoothBoundedMaxExpFinset`,
  `Papers.arxiv_2302_00231.card_smoothBoundedMaxExpFinset`,
  `Papers.arxiv_2302_00231.smoothBoundedSumExpFinset`,
  `Papers.arxiv_2302_00231.smoothBoundedSumExpFinset_def`,
  `Papers.arxiv_2302_00231.mem_smoothBoundedSumExpFinset`,
  `Papers.arxiv_2302_00231.ordinaryDelta_smoothBoundedSumExpFinset`,
  `Papers.arxiv_2302_00231.card_smoothBoundedSumExpFinset`,
  `Papers.arxiv_2302_00231.primeCountingFinset`,
  `Papers.arxiv_2302_00231.primeCountingFinset_def`,
  `Papers.arxiv_2302_00231.le_primeCountingFinset`,
  `Papers.arxiv_2302_00231.omegaMaxFinset`,
  `Papers.arxiv_2302_00231.omegaMaxFinset_def`,
  `Papers.arxiv_2302_00231.cardFactors_le_omegaMaxFinset`,
  `Papers.arxiv_2302_00231.lessm_binomial_index_shift_counterexample`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinary_boundedSumExp_bounds`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinary_boundedMaxExp_equiv`,
  `Papers.arxiv_2302_00231.tendsto_projectionConstant_ordinary_boundedMaxExp_div_log_pow`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinarySubmodule_pi_torus_and_weissler`.
- **Section 3.2 Case III**:
  `Papers.arxiv_2302_00231.projectionConstant_ordinary_omegaShell_eq_steinhausFirstMoment`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinary_omegaShell_fixed_m`,
  `Papers.arxiv_2302_00231.projectionConstant_ordinary_omegaShell_uniform`,
  `Papers.arxiv_2302_00231.tendsto_projectionConstant_ordinary_omegaShell_one`.

## Source correspondence

`main.tex` (Introduction supremum-norm display, L277–280, and Section 3, L1132–1637): Theorem 3.1
through Theorem 3.15 (including Theorem 3.12 for $N_\infty(\le m, n)$, L1476–1494, and the $m = 1$
prime-shell limit display of Section 3.2.3, L1596–1601), in order across Sections 1–4 below.

## Formalization Notes

1. **Univariate analytic remainder (Theorem 3.7, L1355–1359; Note 3 in
   `README.md#formalization-notes`)**:
   Matches Eq. (18): $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le m}((n))) -
   \frac{4}{\pi^2}\log(m + 1)$ is bounded by $4$ and does not tend to $0$
   (`thm_inte2_remainder_not_littleO`, `projectionConstant_integerFreq_le_exact_and_asymptotic`).
2. **Binomial index-shift typo (Theorem 3.13, L1513–1525; Note 4 in
   `README.md#formalization-notes`)**: Uses
   $\sum_{k=0}^m \binom{n+k+1}{k}$ instead of $\sum_{k=0}^m \binom{n+k-1}{k} = \binom{n+m}{m}$; at
   $m = n = 1$, $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\{1, 2\}}) = 4 / \pi < \sqrt{2}$
   (`lessm_binomial_index_shift_counterexample`,
   `projectionConstant_ordinary_boundedSumExp_bounds`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open NormedSpace (projectionConstant)
open DirichletPolynomial (expChar submodule leSubmodule ordinarySubmodule ordinaryLeSubmodule
  evalHalfPlane posNatCutoffFinset ordinaryLeSubmodule_def posNatCutoffFinset_def
  mem_posNatCutoffFinset sum_smul_expChar_mem_submodule)
open DirichletGroup (IsDirichletMap IsAdaptedDirichletMap adaptedChar adaptedSpectrum bohrEquiv
  ordinaryDelta ordinaryPrimeExpTrunc ordinaryBohrTorusEquiv primeExpVec
  projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst
  projectionConstant_submodule_eq_torus_integral_of_linearIndependent
  tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent
  tendsto_toReal_projectionConstant_submodule_range_div_sqrt_of_linearIndependent)
open PaperLib
open PaperLib.PontryaginDual (trigPolySubmodule fourierProjection)
open PontryaginDual (torusSpectrum)
open SteinhausMultiplicative (nthPrime primeExpFinsupp omegaShell steinhausFirstMoment
  steinhausIntervalMoment prime_nthPrime nthPrime_strictMono primeExpFinsupp_apply
  steinhausFirstMoment_nonneg steinhausIntervalMoment_def mem_omegaShell)
open scoped BoundedContinuousFunction ENNReal Real

namespace Papers.arxiv_2302_00231

/-! ### 1. Half-Plane Norm, Ergodic Formula, Bohr Map, and Projection-Constant Integrals -/

/-- Phragmén–Lindelöf equality between the supremum norm on `iℝ`, `{s : ℂ | 0 < s.re}`, and
`ℝ →ᵇ ℂ` for nonnegative frequencies on `J`. -/
theorem dirichletPoly_halfPlane_norm_eq {ι : Type*} {ω : ι → ℝ} {J : Finset ι}
    (hω_nn : ∀ i ∈ J, 0 ≤ ω i) (a : ι → ℂ) :
    sSup (Set.range fun t : ℝ ↦ ‖evalHalfPlane ω J a ((t : ℂ) * Complex.I)‖) =
        sSup {‖evalHalfPlane ω J a s‖ | (s : ℂ) (_ : 0 < s.re)} ∧
      sSup {‖evalHalfPlane ω J a s‖ | (s : ℂ) (_ : 0 < s.re)} =
        ‖∑ j ∈ J, a j • expChar (ω j)‖ := by
  let D : ℝ →ᵇ ℂ := ∑ j ∈ J, a j • expChar (ω j)
  have hset : {‖evalHalfPlane ω J a s‖ | (s : ℂ) (_ : 0 < s.re)} =
      (fun s : ℂ ↦ ‖evalHalfPlane ω J a s‖) '' {s : ℂ | 0 < s.re} := by ext y; simp [Set.mem_image]
  have hpos := hset ▸ DirichletPolynomial.sSup_norm_evalHalfPlane_re_pos hω_nn a
  have himag : sSup (Set.range fun t : ℝ ↦ ‖evalHalfPlane ω J a ((t : ℂ) * Complex.I)‖) =
      ‖D‖ := by
    simp_rw [DirichletPolynomial.evalHalfPlane_mul_I]
    have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖D t‖) :=
      ⟨‖D‖, by rintro _ ⟨t, rfl⟩; exact D.norm_coe_le_norm t⟩
    exact le_antisymm
      (csSup_le ⟨‖D 0‖, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact D.norm_coe_le_norm t))
      ((BoundedContinuousFunction.norm_le
        ((norm_nonneg (D 0)).trans (le_csSup hbdd ⟨0, rfl⟩))).mpr fun t ↦ le_csSup hbdd ⟨t, rfl⟩)
  exact ⟨himag.trans hpos.symm, hpos⟩

/-- **Ergodic mean-value theorem on compact Dirichlet groups**: time averages
$\frac{1}{2T}\int_{-T}^T f(\beta(t))\,dt$ converge to $\int_G f\,d\mu_G$. -/
theorem dirichletGroup_ergodic_mean {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (β : ℝ → G) [IsDirichletMap β] (f : C(G, ℂ)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, f (β t))
      atTop (𝓝 (∫ x : G, f x ∂TauCeti.haarProb G)) :=
  (DirichletGroup.tendsto_ergodic_mean_complex (β := β) f).congr fun _ ↦ by
    rw [← Complex.ofReal_inv]

/-- **Bohr isometric linear bijection** between $\mathcal{H}_\infty^J(\omega)$ and
`trigPolySubmodule (adaptedSpectrum ω β J)`, preserving Bohr and Fourier coefficients when `ω` is
injective on `J`. -/
theorem bohrMap_isometry {ι G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (ω : ι → ℝ) (β : ℝ → G)
    [IsAdaptedDirichletMap ω β] (J : Finset ι) :
    let B := bohrEquiv ω β J
    Function.Bijective B ∧ (∀ D : submodule ω J, ‖B D‖ = ‖D‖) ∧
      (∀ a : ι → ℂ, ((B ⟨∑ j ∈ J, a j • expChar (ω j),
            sum_smul_expChar_mem_submodule ω J a⟩ :
            trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ)) =
          ∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j)) ∧
      (Set.InjOn ω (J : Set ι) → ∀ (a : ι → ℂ) {j : ι}, j ∈ J → PontryaginDual.fourierCoeff
          ((B ⟨∑ i ∈ J, a i • expChar (ω i), sum_smul_expChar_mem_submodule ω J a⟩ :
              trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ)) (adaptedChar ω β j) = a j) :=
  ⟨(bohrEquiv ω β J).bijective, (bohrEquiv ω β J).norm_map,
    DirichletGroup.bohrEquiv_apply_sum ω β J,
    fun hω a _ hj ↦ DirichletGroup.fourierCoeff_bohrEquiv_sum β hω a hj⟩

/-- **Intrinsic ergodic mean-value formula** for
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J(\omega))$ under `Set.InjOn ω (J : Set ι)`. -/
theorem projectionConstant_dirichletPoly_ergodic {ι : Type*} {ω : ι → ℝ} {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) :
    let avg : ℝ → ℝ := fun T ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
      ‖∑ j ∈ J, Complex.exp (-((ω j : ℂ) * (t : ℂ) * Complex.I))‖
    Tendsto avg atTop (𝓝 (projectionConstant ℂ (submodule ω J)).toReal) ∧
      (projectionConstant ℂ (submodule ω J)).toReal = limUnder atTop avg :=
  let hlim := DirichletGroup.tendsto_mean_norm_sum_cexp_projectionConstant hω
  ⟨hlim, hlim.limUnder_eq.symm⟩

/-- **Haar integral formula** for $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J(\omega))$ on any
$\omega$-adapted compact commutative Borel Dirichlet group `(G, β)` under `Set.InjOn ω (J : Set ι)`.
-/
theorem projectionConstant_dirichletPoly_haar {ι G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {ω : ι → ℝ}
    (β : ℝ → G) [IsAdaptedDirichletMap ω β] {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) :
    projectionConstant ℂ (submodule ω J) =
      ENNReal.ofReal (∫ x : G, ‖∑ j ∈ J, (adaptedChar ω β j x : ℂ)‖ ∂TauCeti.haarProb G) :=
  DirichletGroup.projectionConstant_submodule_eq_integral β hω

/-! ### 2. Case I: Integer, Linearly Independent, $\Lambda(2)$/$B_2$, and Ordinary Cutoffs -/

/-- **Counterexample to $o(1)$ remainder for integer frequencies**: for $\omega_n = n$,
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le m}(\omega)) - \frac{4}{\pi^2}\log(m + 1)$ does
not tend to $0$ (and is not $o(1)$) as $m \to \infty$. -/
theorem thm_inte2_remainder_not_littleO :
    let rem : ℕ → ℝ := fun m ↦ (projectionConstant ℂ
        (leSubmodule (fun n : ℕ ↦ (n : ℝ)) (m : ℝ))).toReal -
      4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)
    ¬ Tendsto rem atTop (𝓝 0) ∧ ¬ (rem =o[atTop] fun _ : ℕ ↦ (1 : ℝ)) := by
  intro rem
  have htoReal : ∀ m : ℕ, (projectionConstant ℂ
      (leSubmodule (fun n : ℕ ↦ (n : ℝ)) (m : ℝ))).toReal = Circle.analyticLebesgueConst m :=
    fun m ↦ by rw [projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst m,
      ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg m)]
  have hnt : ¬ Tendsto rem atTop (𝓝 0) := by
    simpa only [rem, htoReal] using Circle.not_tendsto_analyticLebesgueConst_sub_log_zero
  exact ⟨hnt, mt (Asymptotics.isLittleO_const_iff (one_ne_zero : (1 : ℝ) ≠ 0)).mp hnt⟩

/-- Exact analytic Lebesgue constant formula, uniform remainder bound `≤ 4`, and exact `4 / π²`
logarithmic ratio limit for $\mathcal{H}_\infty^{\le m}((n)_{n \in \mathbb{N}})$. -/
theorem projectionConstant_integerFreq_le_exact_and_asymptotic :
    let ω : ℕ → ℝ := fun n ↦ (n : ℝ)
    (∀ m : ℕ, projectionConstant ℂ (leSubmodule ω (m : ℝ)) =
        ENNReal.ofReal (Circle.analyticLebesgueConst m)) ∧
      (∀ m : ℕ, |(projectionConstant ℂ (leSubmodule ω (m : ℝ))).toReal -
          4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1)| ≤ 4) ∧
      Tendsto (fun m : ℕ ↦ (projectionConstant ℂ (leSubmodule ω (m : ℝ))).toReal /
          Real.log ((m : ℝ) + 1)) atTop (𝓝 (4 / Real.pi ^ 2)) := by
  intro ω
  have htoReal : ∀ m : ℕ, (projectionConstant ℂ (leSubmodule ω (m : ℝ))).toReal =
      Circle.analyticLebesgueConst m := fun m ↦ by
    rw [projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst m,
      ENNReal.toReal_ofReal (Circle.analyticLebesgueConst_nonneg m)]
  refine ⟨projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst, fun m ↦ by
    rw [htoReal m]; exact Circle.abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le m,
    by simp_rw [htoReal]; exact Circle.tendsto_analyticLebesgueConst_div_log⟩

/-- Torus-integral formula and $\frac{\sqrt{\pi}}{2}\sqrt{x}$ limit for $\mathbb{Q}$-linearly
independent frequencies: arbitrary finite index sets `J`, positive-index sequences on
`Finset.Icc 1 x` (with `ω 0` unconstrained), and prime logarithms $\log p_n$ in both $1$-indexed
form on `Finset.Icc 1 x` and $0$-indexed form on `Finset.range x`. -/
theorem projectionConstant_linearIndependent_torus_and_limit :
    (∀ {ι : Type*} {ω : ι → ℝ} {J : Finset ι}, LinearIndependent ℚ (fun j : J ↦ ω j.1) →
      projectionConstant ℂ (submodule ω J) = ENNReal.ofReal (∫ z : Fin J.card → Circle,
        ‖∑ k : Fin J.card, (z k : ℂ)‖ ∂TauCeti.haarProb (Fin J.card → Circle))) ∧
      (∀ {ω : ℕ → ℝ}, LinearIndependent ℚ (fun n : {n : ℕ // 1 ≤ n} ↦ ω n.1) →
        Tendsto (fun x : ℕ ↦
          (projectionConstant ℂ (submodule ω (Finset.Icc 1 x))).toReal / √(x : ℝ))
          atTop (𝓝 (√Real.pi / 2))) ∧
      (let pω₁ : ℕ → ℝ := fun n ↦ Real.log (Nat.nth Nat.Prime (n - 1) : ℝ)
       let pω₀ : ℕ → ℝ := fun k ↦ Real.log (Nat.nth Nat.Prime k : ℝ)
       LinearIndependent ℚ (fun n : {n : ℕ // 1 ≤ n} ↦ pω₁ n.1) ∧
         (∀ x : ℕ, submodule pω₁ (Finset.Icc 1 x) = submodule pω₀ (Finset.range x)) ∧
         Tendsto (fun x : ℕ ↦
           (projectionConstant ℂ (submodule pω₁ (Finset.Icc 1 x))).toReal / √(x : ℝ))
           atTop (𝓝 (√Real.pi / 2)) ∧
         (∀ J : Finset ℕ, projectionConstant ℂ (submodule pω₀ J) = ENNReal.ofReal
           (∫ z : Fin J.card → Circle, ‖∑ k : Fin J.card, (z k : ℂ)‖
             ∂TauCeti.haarProb (Fin J.card → Circle))) ∧
         Tendsto (fun x : ℕ ↦
           (projectionConstant ℂ (submodule pω₀ (Finset.range x))).toReal / √(x : ℝ))
           atTop (𝓝 (√Real.pi / 2))) := by
  have hp₀ : LinearIndependent ℚ (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) :=
    DirichletGroup.linearIndependent_rat_log_nth_prime
  have hp₁ : LinearIndependent ℚ
      (fun n : {n : ℕ // 1 ≤ n} ↦ Real.log (Nat.nth Nat.Prime (n.1 - 1) : ℝ)) :=
    hp₀.comp (fun n : {n : ℕ // 1 ≤ n} ↦ n.1 - 1) fun a b h ↦ by
      dsimp only at h; exact Subtype.ext (by have := a.2; have := b.2; omega)
  have hsub : ∀ x : ℕ, submodule (fun n : ℕ ↦ Real.log (Nat.nth Nat.Prime (n - 1) : ℝ))
      (Finset.Icc 1 x) =
      submodule (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) (Finset.range x) := fun x ↦ by
    rw [DirichletPolynomial.submodule_def, DirichletPolynomial.submodule_def]
    congr 1; ext f; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨n, ⟨hn1, hnx⟩, hf⟩ ↦ ⟨n - 1, by omega, hf⟩,
      fun ⟨k, hkx, hf⟩ ↦ ⟨k + 1, ⟨by omega, by omega⟩, by simpa using hf⟩⟩
  exact ⟨fun h ↦ projectionConstant_submodule_eq_torus_integral_of_linearIndependent h,
    fun h ↦ tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent h,
    hp₁, hsub,
    tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent hp₁,
    fun _ ↦ projectionConstant_submodule_eq_torus_integral_of_linearIndependent
      (hp₀.comp Subtype.val Subtype.val_injective),
    tendsto_toReal_projectionConstant_submodule_range_div_sqrt_of_linearIndependent hp₀⟩

private lemma projectionConstant_submodule_eq_trigPolySubmodule_of_injOn {ι G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) :
    projectionConstant ℂ (submodule ω J) =
      projectionConstant ℂ (trigPolySubmodule (adaptedSpectrum ω β J)) := by
  classical
  rw [DirichletGroup.projectionConstant_submodule_eq_integral β hω,
    PontryaginDual.projectionConstant_trigPolySubmodule]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only; congr 1
  rw [PontryaginDual.dirichletKernel_apply, DirichletGroup.adaptedSpectrum_def,
    Finset.sum_image (DirichletGroup.injOn_adaptedChar_of_injOn β hω)]

private lemma submodule_Icc_one_eq_subtype (ω : ℕ → ℝ) (x : ℕ) :
    submodule ω (Finset.Icc 1 x) =
      submodule (fun n : {n : ℕ // 1 ≤ n} ↦ ω n.1)
        ((Finset.Icc 1 x).subtype (fun n ↦ 1 ≤ n)) := by
  rw [DirichletPolynomial.submodule_def, DirichletPolynomial.submodule_def]
  congr 1; ext f
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subtype.exists]
  exact ⟨fun ⟨n, hn, hf⟩ ↦ ⟨n, (Finset.mem_Icc.mp hn).1, hn, hf⟩,
    fun ⟨n, _, hn, hf⟩ ↦ ⟨n, hn, hf⟩⟩

/-- Two-sided $\Lambda(2)$-set and multiplicative-$B_2$ character bounds on
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\{1,\dots,x\}}(\omega))$ (`dim = x`), depending only on
positive indices `{n : ℕ // 1 ≤ n}` (`ω 0` unconstrained). -/
theorem projectionConstant_dirichletPoly_lambdaTwo_and_b2 {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {ω : ℕ → ℝ} (β : ℝ → G)
    [IsAdaptedDirichletMap (fun n : {n : ℕ // 1 ≤ n} ↦ ω n.1) β]
    (hω : Set.InjOn ω (Set.Ici 1)) :
    let ωPos : {n : ℕ // 1 ≤ n} → ℝ := fun n ↦ ω n.1
    (∀ {C₂ : ℝ}, 0 < C₂ → (∀ (Λ : Finset (PontryaginDual G)), (Λ : Set (PontryaginDual G)) ⊆
        Set.range (adaptedChar ωPos β) → ∀ P : trigPolySubmodule Λ,
          √(∫ g : G, ‖(P : C(G, ℂ)) g‖ ^ 2 ∂TauCeti.haarProb G) ≤
            C₂ * ∫ g : G, ‖(P : C(G, ℂ)) g‖ ∂TauCeti.haarProb G) →
      ∀ x : ℕ, ENNReal.ofReal (√(x : ℝ) / C₂) ≤
          projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ∧
        projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ≤ ENNReal.ofReal √(x : ℝ) ∧
        Module.finrank ℂ (submodule ω (Finset.Icc 1 x)) = x) ∧
    (Set.IsMulSidon (Set.range (adaptedChar ωPos β)) → ∀ x : ℕ,
      ENNReal.ofReal (1 / √2 * √(x : ℝ)) ≤ projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ∧
        projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ≤ ENNReal.ofReal √(x : ℝ)) := by
  intro ωPos
  have hωPos : Function.Injective ωPos := fun a b hab ↦ Subtype.ext (hω a.2 b.2 hab)
  let JPos : ℕ → Finset {n : ℕ // 1 ≤ n} := fun x ↦ (Finset.Icc 1 x).subtype (fun n ↦ 1 ≤ n)
  have hJcard : ∀ x : ℕ, (JPos x).card = x := fun x ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun n hn ↦ (Finset.mem_Icc.mp hn).1,
      Nat.card_Icc]; omega
  have hsub : ∀ x : ℕ, (adaptedSpectrum ωPos β (JPos x) : Set (PontryaginDual G)) ⊆
      Set.range (adaptedChar ωPos β) := fun x γ hγ ↦
    let ⟨j, _, hj⟩ := DirichletGroup.mem_adaptedSpectrum_iff.mp (Finset.mem_coe.mp hγ); ⟨j, hj⟩
  have hcard : ∀ x : ℕ, (adaptedSpectrum ωPos β (JPos x)).card = x := fun x ↦ by
    rw [DirichletGroup.card_adaptedSpectrum β hωPos, hJcard x]
  refine ⟨fun hC₂ hΛ2 x ↦ ?_, fun hB2 x ↦ ?_⟩
  · rw [submodule_Icc_one_eq_subtype ω x,
      projectionConstant_submodule_eq_trigPolySubmodule_of_injOn β hωPos.injOn,
      DirichletPolynomial.finrank_submodule_of_injOn hωPos.injOn, hJcard x]
    refine ⟨?_, ?_, rfl⟩
    · have hl := PontryaginDual.ofReal_sqrt_card_div_le_projectionConstant_of_lambdaTwo (G := G)
        (Λ := adaptedSpectrum ωPos β (JPos x)) hC₂ fun c ↦ hΛ2 _ (hsub x)
        ⟨∑ γ ∈ adaptedSpectrum ωPos β (JPos x), c γ • PontryaginDual.toContinuousMap γ,
          PontryaginDual.sum_smul_toContinuousMap_mem_trigPolySubmodule _ c⟩
      rwa [hcard x] at hl
    · have hu := PontryaginDual.projectionConstant_trigPolySubmodule_le_sqrt_card
        (adaptedSpectrum ωPos β (JPos x)); rwa [hcard x] at hu
  · have hs := PontryaginDual.ofReal_sqrt_card_div_two_le_projectionConstant_of_isMulSidon
      (fun a ha b hb c hc d hd ↦ hB2 (hsub x ha) (hsub x hb) (hsub x hc) (hsub x hd) :
        Set.IsMulSidon (adaptedSpectrum ωPos β (JPos x) : Set (PontryaginDual G)))
    rw [hcard x, Real.sqrt_div (Nat.cast_nonneg x), div_eq_inv_mul, ← one_div] at hs
    rw [submodule_Icc_one_eq_subtype ω x,
      projectionConstant_submodule_eq_trigPolySubmodule_of_injOn β hωPos.injOn]
    exact hs

/-- Intrinsic additive-$B_2$ projection-constant bounds for arbitrary finite index sets: if `ω` is
injective on `J` and `ω '' J` is an additive Sidon ($B_2$) set in `ℝ`, then
$\sqrt{|J|} / \sqrt{2} \le \lambda_{\mathbb{C}}(\mathcal{H}_\infty^J(\omega)) \le \sqrt{|J|}$. -/
theorem projectionConstant_submodule_of_isAddSidon {ι : Type*} {ω : ι → ℝ} {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) (hB2 : Set.IsAddSidon (ω '' (J : Set ι))) :
    ENNReal.ofReal (√(J.card : ℝ) / √2) ≤ projectionConstant ℂ (submodule ω J) ∧
      projectionConstant ℂ (submodule ω J) ≤ ENNReal.ofReal √(J.card : ℝ) := by
  classical
  let E : Finset (PontryaginDual DirichletGroup.BohrReal) :=
    adaptedSpectrum ω DirichletGroup.bohrMap J
  have hcard : E.card = J.card := by
    dsimp only [E]; rw [DirichletGroup.adaptedSpectrum_def]
    exact Finset.card_image_of_injOn
      (DirichletGroup.injOn_adaptedChar_of_injOn DirichletGroup.bohrMap hω)
  have hmul : Set.IsMulSidon (E : Set (PontryaginDual DirichletGroup.BohrReal)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ γ₃ hγ₃ γ₄ hγ₄ heq
    obtain ⟨j₁, hj₁, rfl⟩ := DirichletGroup.mem_adaptedSpectrum_iff.mp (Finset.mem_coe.mp hγ₁)
    obtain ⟨j₂, hj₂, rfl⟩ := DirichletGroup.mem_adaptedSpectrum_iff.mp (Finset.mem_coe.mp hγ₂)
    obtain ⟨j₃, hj₃, rfl⟩ := DirichletGroup.mem_adaptedSpectrum_iff.mp (Finset.mem_coe.mp hγ₃)
    obtain ⟨j₄, hj₄, rfl⟩ := DirichletGroup.mem_adaptedSpectrum_iff.mp (Finset.mem_coe.mp hγ₄)
    have hfreq : ω j₁ + ω j₂ = ω j₃ + ω j₄ := by
      have hf := congrArg (DirichletGroup.freqOf DirichletGroup.bohrMap) heq
      simpa only [DirichletGroup.freqOf_mul, DirichletGroup.freqOf_adaptedChar] using hf
    rcases hB2 (Set.mem_image_of_mem ω hj₁) (Set.mem_image_of_mem ω hj₂)
        (Set.mem_image_of_mem ω hj₃) (Set.mem_image_of_mem ω hj₄) hfreq with
      ⟨h13, h24⟩ | ⟨h14, h23⟩
    · exact Or.inl ⟨congrArg _ (hω hj₁ hj₃ h13), congrArg _ (hω hj₂ hj₄ h24)⟩
    · exact Or.inr ⟨congrArg _ (hω hj₁ hj₄ h14), congrArg _ (hω hj₂ hj₃ h23)⟩
  have hs := PontryaginDual.ofReal_sqrt_card_div_two_le_projectionConstant_of_isMulSidon hmul
  rw [hcard, Real.sqrt_div (Nat.cast_nonneg J.card)] at hs
  simpa only [projectionConstant_submodule_eq_trigPolySubmodule_of_injOn
    DirichletGroup.bohrMap hω] using hs

/-- Intrinsic additive-$B_2$ projection-constant bounds on
$\mathcal{H}_\infty^{\{1,\dots,x\}}(\omega)$ with no ambient group parameter and no constraint on
`ω 0`: if `ω` is injective on `Set.Ici 1` and `ω '' Set.Ici 1` is an additive Sidon ($B_2$) set,
then $\sqrt{x} / \sqrt{2} \le \lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\{1,\dots,x\}}(\omega))
\le \sqrt{x}$ for every `x : ℕ`. -/
theorem projectionConstant_dirichletPoly_addSidon {ω : ℕ → ℝ}
    (hω : Set.InjOn ω (Set.Ici 1)) (hB2 : Set.IsAddSidon (ω '' Set.Ici 1)) (x : ℕ) :
    ENNReal.ofReal (√(x : ℝ) / √2) ≤ projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ∧
      projectionConstant ℂ (submodule ω (Finset.Icc 1 x)) ≤ ENNReal.ofReal √(x : ℝ) := by
  have hsub : (Finset.Icc 1 x : Set ℕ) ⊆ Set.Ici 1 := fun n hn ↦ (Finset.mem_Icc.mp hn).1
  have hcard : (Finset.Icc 1 x).card = x := by rw [Nat.card_Icc]; omega
  simpa only [hcard] using
    projectionConstant_submodule_of_isAddSidon (hω.mono hsub) (hB2.mono (Set.image_mono hsub))

private lemma primeExpVec_eq_primeExpFinsupp (n : ℕ) : primeExpVec n = primeExpFinsupp n := by
  ext k; rw [DirichletGroup.primeExpVec_apply, primeExpFinsupp_apply,
    SteinhausMultiplicative.nthPrime_def]

/-- Exact equality $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J((\log n))) = M_1(J)$ for every
finite $J \subseteq \mathbb{N}_+$. -/
theorem projectionConstant_ordinarySubmodule_eq_steinhausFirstMoment {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) :
    projectionConstant ℂ (ordinarySubmodule J) = ENNReal.ofReal (steinhausFirstMoment J) := by
  rw [DirichletGroup.projectionConstant_ordinarySubmodule_eq_countTorus_integral hJ,
    SteinhausMultiplicative.steinhausFirstMoment_def]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [SteinhausMultiplicative.steinhausChar_def, primeExpVec_eq_primeExpFinsupp]

private lemma toReal_ordinarySubmodule_eq_steinhausFirstMoment {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) :
    (projectionConstant ℂ (ordinarySubmodule J)).toReal = steinhausFirstMoment J := by
  rw [projectionConstant_ordinarySubmodule_eq_steinhausFirstMoment hJ,
    ENNReal.toReal_ofReal (steinhausFirstMoment_nonneg J)]

/-- Exact link $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le x}((\log n))) = M_1(x)$ for every
real `x`. -/
theorem projectionConstant_ordinaryLe_eq_steinhausIntervalMoment (x : ℝ) :
    projectionConstant ℂ (ordinaryLeSubmodule x) = ENNReal.ofReal (steinhausIntervalMoment x) := by
  rw [ordinaryLeSubmodule_def, projectionConstant_ordinarySubmodule_eq_steinhausFirstMoment
      fun _ hn ↦ (mem_posNatCutoffFinset.mp hn).1,
    steinhausIntervalMoment_def, posNatCutoffFinset_def]

/-- **Harper's projection-constant order for ordinary Dirichlet polynomials of length `x`**:
two-sided bounds on `16 ≤ x` and `Asymptotics.IsBigO Filter.atTop`. -/
theorem projectionConstant_ordinaryLe_harper_bounds :
    let f : ℝ → ℝ := fun x ↦ (projectionConstant ℂ (ordinaryLeSubmodule x)).toReal
    let g : ℝ → ℝ := fun x ↦ √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 16 ≤ x → c * g x ≤ f x ∧ f x ≤ C * g x) ∧
      (f =O[atTop] g) := by
  have htoReal : ∀ x : ℝ, (projectionConstant ℂ (ordinaryLeSubmodule x)).toReal =
      steinhausIntervalMoment x := fun x ↦ by
    rw [ordinaryLeSubmodule_def, toReal_ordinarySubmodule_eq_steinhausFirstMoment
        fun _ hn ↦ (mem_posNatCutoffFinset.mp hn).1,
      steinhausIntervalMoment_def, posNatCutoffFinset_def]
  simp_rw [htoReal]
  obtain ⟨c, C, hc, hcC, hb⟩ := SteinhausMultiplicative.harper_steinhaus_first_moment_bounds
  exact ⟨⟨c, C, hc, hcC, fun x hx ↦ by simpa only [← mul_div_assoc] using hb x hx⟩,
    SteinhausMultiplicative.steinhausIntervalMoment_isBigO⟩

private lemma primeExpVec_posNatCutoff_eq_zero {x : ℝ} {n : ℕ} (hn : n ∈ posNatCutoffFinset x)
    {k : ℕ} (hk : Nat.primeCounting ⌊x⌋₊ ≤ k) : primeExpVec n k = 0 := by
  rw [primeExpVec_eq_primeExpFinsupp, posNatCutoffFinset_def, Finset.mem_Icc] at *
  exact SteinhausMultiplicative.primeExpFinsupp_eq_zero_of_le hn.2 hk

/-- Bohr linear isometric isomorphism between $\mathcal{H}_\infty^{\le x}((\log n))$ and
$\mathrm{Trig}_{\Delta(x)}(\mathbb{T}^{\pi(\lfloor x \rfloor)})$. -/
def ordinaryLeBohrEquiv (x : ℝ) :
    ordinaryLeSubmodule x ≃ₗᵢ[ℂ] trigPolySubmodule (torusSpectrum
      (ordinaryDelta (Nat.primeCounting ⌊x⌋₊) (posNatCutoffFinset x))) :=
  (LinearIsometryEquiv.ofEq _ _ (ordinaryLeSubmodule_def x)).trans (ordinaryBohrTorusEquiv
    (fun _ hn ↦ (mem_posNatCutoffFinset.mp hn).1)
    fun _ hn _ hk ↦ primeExpVec_posNatCutoff_eq_zero hn hk)

/-- Definitional factorization of `ordinaryLeBohrEquiv` through `ordinaryBohrTorusEquiv`. -/
theorem ordinaryLeBohrEquiv_def (x : ℝ) (hJ : ∀ n ∈ posNatCutoffFinset x, 1 ≤ n)
    (hr : ∀ n ∈ posNatCutoffFinset x, ∀ k ≥ Nat.primeCounting ⌊x⌋₊, primeExpVec n k = 0) :
    ordinaryLeBohrEquiv x =
      (LinearIsometryEquiv.ofEq _ _ (ordinaryLeSubmodule_def x)).trans
        (ordinaryBohrTorusEquiv hJ hr) := by rw [ordinaryLeBohrEquiv]

/-- Action of `ordinaryLeBohrEquiv` on an ordinary Dirichlet polynomial sum. -/
@[simp] theorem ordinaryLeBohrEquiv_apply_sum (x : ℝ) (a : ℕ → ℂ) :
    ((ordinaryLeBohrEquiv x ⟨∑ n ∈ posNatCutoffFinset x, a n • expChar (Real.log (n : ℝ)), by
        rw [ordinaryLeSubmodule_def, DirichletPolynomial.ordinarySubmodule_def]
        exact sum_smul_expChar_mem_submodule _ _ a⟩ :
        trigPolySubmodule (torusSpectrum (ordinaryDelta (Nat.primeCounting ⌊x⌋₊)
          (posNatCutoffFinset x)))) : C(Fin (Nat.primeCounting ⌊x⌋₊) → Circle, ℂ)) =
      ∑ n ∈ posNatCutoffFinset x, a n • PontryaginDual.toContinuousMap (PontryaginDual.piChar
        (fun j : Fin (Nat.primeCounting ⌊x⌋₊) ↦
          PontryaginDual.zpowHom (ordinaryPrimeExpTrunc (Nat.primeCounting ⌊x⌋₊) n j))) := by
  have hJ : ∀ n ∈ posNatCutoffFinset x, 1 ≤ n := fun _ hn ↦ (mem_posNatCutoffFinset.mp hn).1
  have hr : ∀ n ∈ posNatCutoffFinset x, ∀ k ≥ Nat.primeCounting ⌊x⌋₊, primeExpVec n k = 0 :=
    fun _ hn _ hk ↦ primeExpVec_posNatCutoff_eq_zero hn hk
  rw [ordinaryLeBohrEquiv_def x hJ hr, LinearIsometryEquiv.trans_apply]
  exact DirichletGroup.ordinaryBohrTorusEquiv_apply_sum hJ hr a

/-- Finite-prime trigonometric reformulation of Harper's projection-constant estimate on
$\mathrm{Trig}_{\Delta(x)}(\mathbb{T}^{\pi(\lfloor x \rfloor)})$. -/
theorem ordinaryLeSubmodule_bohr_cor :
    let S : (x : ℝ) → Finset (PontryaginDual (Fin (Nat.primeCounting ⌊x⌋₊) → Circle)) :=
      fun x ↦ torusSpectrum (ordinaryDelta (Nat.primeCounting ⌊x⌋₊) (posNatCutoffFinset x))
    let g : ℝ → ℝ := fun x ↦ √x / (Real.log (Real.log x)) ^ ((1 : ℝ) / 4)
    (∀ x : ℝ, Nonempty (ordinaryLeSubmodule x ≃ₗᵢ[ℂ] trigPolySubmodule (S x)) ∧
      projectionConstant ℂ (trigPolySubmodule (S x)) =
        projectionConstant ℂ (ordinaryLeSubmodule x) ∧
      projectionConstant ℂ (trigPolySubmodule (S x)) = ‖fourierProjection (S x)‖ₑ ∧
      projectionConstant ℂ (trigPolySubmodule (S x)) = ENNReal.ofReal
        (∫ z : Fin (Nat.primeCounting ⌊x⌋₊) → Circle,
          ‖∑ α ∈ ordinaryDelta (Nat.primeCounting ⌊x⌋₊) (posNatCutoffFinset x),
            ∏ j : Fin (Nat.primeCounting ⌊x⌋₊), (z j : ℂ) ^ (α j)‖
            ∂TauCeti.haarProb (Fin (Nat.primeCounting ⌊x⌋₊) → Circle))) ∧
      (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : ℝ, 16 ≤ x →
        c * g x ≤ (projectionConstant ℂ (trigPolySubmodule (S x))).toReal ∧
          (projectionConstant ℂ (trigPolySubmodule (S x))).toReal ≤ C * g x) ∧
      ((fun x : ℝ ↦ (projectionConstant ℂ (trigPolySubmodule (S x))).toReal) =O[atTop] g) := by
  intro S g
  have hpeq : ∀ x : ℝ, projectionConstant ℂ (trigPolySubmodule (S x)) =
      projectionConstant ℂ (ordinaryLeSubmodule x) :=
    fun x ↦ (ordinaryLeBohrEquiv x).symm.projectionConstant_eq
  obtain ⟨hharper, hbigO⟩ := projectionConstant_ordinaryLe_harper_bounds
  exact ⟨fun x ↦ ⟨⟨ordinaryLeBohrEquiv x⟩, hpeq x,
      PontryaginDual.projectionConstant_trigPolySubmodule_eq_norm_fourierProjection _,
      PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum _⟩,
    by simpa only [hpeq] using hharper, by simpa only [hpeq] using hbigO⟩

/-! ### 3. Case II: Bounded-Complexity Prime Decompositions and General Finite Subsets -/

private lemma factorization_prod_fin_nthPrime_at {n : ℕ} (f : Fin n → ℕ) (j₀ : Fin n) :
    (∏ j : Fin n, nthPrime j.1 ^ f j).factorization (nthPrime j₀.1) = f j₀ := by
  rw [Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (prime_nthPrime j.1).ne_zero,
    Finset.sum_eq_single j₀]
  · simp [(prime_nthPrime j₀.1).factorization_pow]
  · intro j _ hj; have hne : nthPrime j.1 ≠ nthPrime j₀.1 := fun h ↦
      hj (Fin.ext (nthPrime_strictMono.injective h))
    simp [(prime_nthPrime j.1).factorization_pow, hne]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma primeFactors_prod_fin_nthPrime_subset {n : ℕ} (f : Fin n → ℕ) {p : ℕ}
    (hp : p ∈ (∏ j : Fin n, nthPrime j.1 ^ f j).primeFactors) : ∃ j : Fin n, nthPrime j.1 = p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_prod_apply
    fun j _ ↦ pow_ne_zero _ (prime_nthPrime j.1).ne_zero] at hp
  by_contra hnone; push Not at hnone
  exact hp (Finset.sum_eq_zero fun j _ ↦ by simp [(prime_nthPrime j.1).factorization_pow, hnone j])

private lemma mem_smoothBounded_iff_aux {n k : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j) :
    k ∈ S.image (fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat) ↔ 1 ≤ k ∧
      (∀ p ∈ k.primeFactors, ∃ j : Fin n, nthPrime j.1 = p) ∧
        (fun j : Fin n ↦ primeExpFinsupp k j.1) ∈ S := by
  have hpos : ∀ f : Fin n → ℕ, 1 ≤ ∏ j : Fin n, nthPrime j.1 ^ f j := fun f ↦
    Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ pow_pos (prime_nthPrime j.1).pos _)
  rw [Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨hpos _, fun _ hp ↦ primeFactors_prod_fin_nthPrime_subset _ hp, ?_⟩
    have hvec : (fun j : Fin n ↦ primeExpFinsupp (∏ i : Fin n, nthPrime i.1 ^ (α i).toNat) j.1) =
        α := by ext j; rw [primeExpFinsupp_apply, factorization_prod_fin_nthPrime_at,
      Int.toNat_of_nonneg (hS α hα j)]
    rwa [hvec]
  · rintro ⟨hk1, hp, hα⟩; refine ⟨_, hα, ?_⟩
    set lhs := ∏ j : Fin n, nthPrime j.1 ^ (primeExpFinsupp k j.1).toNat
    refine Nat.factorization_inj (Nat.pos_iff_ne_zero.mp (hpos _))
      (Nat.pos_iff_ne_zero.mp hk1) (Finsupp.ext fun p ↦ ?_)
    by_cases hpk : ∃ j : Fin n, nthPrime j.1 = p
    · obtain ⟨j, rfl⟩ := hpk
      rw [factorization_prod_fin_nthPrime_at, primeExpFinsupp_apply, Int.toNat_natCast]
    · have hnot_k : p ∉ k.primeFactors := fun hm ↦ hpk (hp p hm)
      have hnot_lhs : p ∉ lhs.primeFactors :=
        fun hm ↦ hpk (primeFactors_prod_fin_nthPrime_subset _ hm)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot_k hnot_lhs
      rw [hnot_lhs, hnot_k]

private lemma injOn_prod_fin_nthPrime {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j) : Set.InjOn (fun α : Fin n → ℤ ↦
      ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat) (S : Set (Fin n → ℤ)) := by
  intro α₁ hα₁ α₂ hα₂ heq; ext j
  have hfac := congrArg (fun m : ℕ ↦ m.factorization (nthPrime j.1)) heq
  rw [factorization_prod_fin_nthPrime_at, factorization_prod_fin_nthPrime_at] at hfac
  have h1 := Int.toNat_of_nonneg (hS α₁ hα₁ j); have h2 := Int.toNat_of_nonneg (hS α₂ hα₂ j); omega

private lemma ordinaryDelta_smoothBounded_aux {n : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j) :
    ordinaryDelta n (S.image fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat) = S := by
  ext α; rw [DirichletGroup.mem_ordinaryDelta_iff]; refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩; rw [mem_smoothBounded_iff_aux hS] at hk
    have heq : ordinaryPrimeExpTrunc n k = fun j : Fin n ↦ primeExpFinsupp k j.1 := by
      ext j; rw [DirichletGroup.ordinaryPrimeExpTrunc_apply, primeExpVec_eq_primeExpFinsupp]
    rw [heq]; exact hk.2.2
  · refine ⟨_, Finset.mem_image.mpr ⟨α, hα, rfl⟩, ?_⟩; ext j
    rw [DirichletGroup.ordinaryPrimeExpTrunc_apply, primeExpVec_eq_primeExpFinsupp,
      primeExpFinsupp_apply, factorization_prod_fin_nthPrime_at, Int.toNat_of_nonneg (hS α hα j)]

/-- Positive integers $k \ge 1$ whose prime factors lie among the first $n$ primes with each
exponent at most $m$ ($N_\infty(\le m, n)$). -/
def smoothBoundedMaxExpFinset (m n : ℕ) : Finset ℕ :=
  (torusAnalyticLInfBall m n).image fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat

/-- Definitional expansion of `smoothBoundedMaxExpFinset`. -/
theorem smoothBoundedMaxExpFinset_def (m n : ℕ) : smoothBoundedMaxExpFinset m n =
    (torusAnalyticLInfBall m n).image fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat := by
  rw [smoothBoundedMaxExpFinset]

/-- Membership characterization for `smoothBoundedMaxExpFinset m n` ($N_\infty(\le m, n)$). -/
@[simp, grind =] theorem mem_smoothBoundedMaxExpFinset {m n k : ℕ} :
    k ∈ smoothBoundedMaxExpFinset m n ↔
      1 ≤ k ∧ (∀ p, p ∈ k.primeFactors → ∃ j : Fin n, nthPrime j.1 = p) ∧
        (∀ j : Fin n, primeExpFinsupp k j.1 ≤ m) := by
  rw [smoothBoundedMaxExpFinset_def, mem_smoothBounded_iff_aux
    fun _ hα j ↦ (mem_torusAnalyticLInfBall.mp hα j).1, mem_torusAnalyticLInfBall]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ by simp

/-- Finite-prime exponent-vector image of `smoothBoundedMaxExpFinset m n` is
`torusAnalyticLInfBall m n`. -/
theorem ordinaryDelta_smoothBoundedMaxExpFinset (m n : ℕ) :
    ordinaryDelta n (smoothBoundedMaxExpFinset m n) = torusAnalyticLInfBall m n := by
  rw [smoothBoundedMaxExpFinset_def]
  exact ordinaryDelta_smoothBounded_aux fun _ hα j ↦ (mem_torusAnalyticLInfBall.mp hα j).1

/-- Exact cardinality $|N_\infty(\le m, n)| = (m + 1)^n$. -/
@[simp] theorem card_smoothBoundedMaxExpFinset (m n : ℕ) :
    (smoothBoundedMaxExpFinset m n).card = (m + 1) ^ n := by
  rw [smoothBoundedMaxExpFinset_def, Finset.card_image_of_injOn (injOn_prod_fin_nthPrime
    fun _ hα j ↦ (mem_torusAnalyticLInfBall.mp hα j).1), card_torusAnalyticLInfBall]

/-- Positive integers $k \ge 1$ whose prime factors lie among the first $n$ primes with total
multiplicity $\Omega(k) \le m$ ($N_1(\le m, n)$). -/
def smoothBoundedSumExpFinset (m n : ℕ) : Finset ℕ :=
  (torusAnalyticL1Ball m n).image fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat

/-- Definitional expansion of `smoothBoundedSumExpFinset`. -/
theorem smoothBoundedSumExpFinset_def (m n : ℕ) : smoothBoundedSumExpFinset m n =
    (torusAnalyticL1Ball m n).image fun α ↦ ∏ j : Fin n, nthPrime j.1 ^ (α j).toNat := by
  rw [smoothBoundedSumExpFinset]

/-- Membership characterization for `smoothBoundedSumExpFinset m n` ($N_1(\le m, n)$). -/
@[simp, grind =] theorem mem_smoothBoundedSumExpFinset {m n k : ℕ} :
    k ∈ smoothBoundedSumExpFinset m n ↔
      1 ≤ k ∧ (∀ p, p ∈ k.primeFactors → ∃ j : Fin n, nthPrime j.1 = p) ∧
        ArithmeticFunction.cardFactors k ≤ m := by
  rw [smoothBoundedSumExpFinset_def, mem_smoothBounded_iff_aux
    fun _ hα ↦ (mem_torusAnalyticL1Ball.mp hα).1, mem_torusAnalyticL1Ball_iff_natAbs]
  refine and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
  have hsum : (∑ j : Fin n, (primeExpFinsupp k j.1).natAbs) = ArithmeticFunction.cardFactors k := by
    have hsupp : (primeExpFinsupp k).support ⊆ Finset.range n := fun l hl ↦ by
      rw [Finsupp.mem_support_iff, primeExpFinsupp_apply, Int.natCast_ne_zero,
        ← Finsupp.mem_support_iff, Nat.support_factorization] at hl
      obtain ⟨j, hj⟩ := hp _ hl
      rw [Finset.mem_range, ← nthPrime_strictMono.injective hj]; exact j.2
    rw [Fin.sum_univ_eq_sum_range fun l ↦ (primeExpFinsupp k l).natAbs,
      ← SteinhausMultiplicative.sum_primeExpFinsupp_eq_cardFactors k]
    exact (Finset.sum_subset hsupp fun l _ hl ↦ by
      rw [Finsupp.notMem_support_iff.mp hl, Int.natAbs_zero]).symm
  simp only [SteinhausMultiplicative.primeExpFinsupp_nonneg, implies_true, true_and, hsum]

/-- Finite-prime exponent-vector image of `smoothBoundedSumExpFinset m n` equals
`torusAnalyticL1Ball m n`. -/
theorem ordinaryDelta_smoothBoundedSumExpFinset (m n : ℕ) :
    ordinaryDelta n (smoothBoundedSumExpFinset m n) = torusAnalyticL1Ball m n := by
  rw [smoothBoundedSumExpFinset_def]
  exact ordinaryDelta_smoothBounded_aux fun _ hα ↦ (mem_torusAnalyticL1Ball.mp hα).1

/-- Exact cardinality $|N_1(\le m, n)| = \binom{n + m}{m}$ (and $\sum_{k=0}^m \binom{n+k-1}{k}$
for `1 ≤ n`). -/
theorem card_smoothBoundedSumExpFinset (m n : ℕ) :
    (smoothBoundedSumExpFinset m n).card = Nat.choose (n + m) m ∧
      (1 ≤ n → (smoothBoundedSumExpFinset m n).card =
        ∑ k ∈ Finset.range (m + 1), Nat.choose (n + k - 1) k) := by
  have hcard : (smoothBoundedSumExpFinset m n).card = Nat.choose (n + m) m := by
    rw [smoothBoundedSumExpFinset_def, Finset.card_image_of_injOn (injOn_prod_fin_nthPrime
      fun _ hα ↦ (mem_torusAnalyticL1Ball.mp hα).1), card_torusAnalyticL1Ball]
  refine ⟨hcard, fun hn ↦ ?_⟩; rw [hcard]; clear hcard
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : n + (m + 1) - 1 = n + m := by omega
    rw [Finset.sum_range_succ, ← ih, hsub, ← Nat.add_assoc, Nat.choose_succ_succ]

/-- Maximum prime counting index $\pi(J) = \max_{n \in J} \pi(n)$ (`0` when `J = ∅`). -/
def primeCountingFinset (J : Finset ℕ) : ℕ := J.sup Nat.primeCounting

/-- Definitional expansion of `primeCountingFinset`. -/
theorem primeCountingFinset_def (J : Finset ℕ) :
    primeCountingFinset J = J.sup Nat.primeCounting := by rw [primeCountingFinset]

/-- Every member `n ∈ J` has prime-counting index at most `primeCountingFinset J`. -/
theorem le_primeCountingFinset {J : Finset ℕ} {n : ℕ} (hn : n ∈ J) :
    Nat.primeCounting n ≤ primeCountingFinset J := by
  rw [primeCountingFinset_def]; exact Finset.le_sup hn

/-- Maximum prime-factor multiplicity $\Omega(J) = \max_{n \in J} \Omega(n)$ (`0` when `J = ∅`). -/
def omegaMaxFinset (J : Finset ℕ) : ℕ := J.sup ArithmeticFunction.cardFactors

/-- Definitional expansion of `omegaMaxFinset`. -/
theorem omegaMaxFinset_def (J : Finset ℕ) :
    omegaMaxFinset J = J.sup ArithmeticFunction.cardFactors := by rw [omegaMaxFinset]

/-- Every member `n ∈ J` has total prime-factor multiplicity at most `omegaMaxFinset J`. -/
theorem cardFactors_le_omegaMaxFinset {J : Finset ℕ} {n : ℕ} (hn : n ∈ J) :
    ArithmeticFunction.cardFactors n ≤ omegaMaxFinset J := by
  rw [omegaMaxFinset_def]; exact Finset.le_sup hn

private lemma primeExpVec_eq_zero_of_smooth {n k : ℕ}
    (hp : ∀ p ∈ k.primeFactors, ∃ j : Fin n, nthPrime j.1 = p) {l : ℕ} (hl : n ≤ l) :
    primeExpVec k l = 0 := by
  rw [primeExpVec_eq_primeExpFinsupp, primeExpFinsupp_apply, Int.natCast_eq_zero]
  by_contra hne; change k.factorization (nthPrime l) ≠ 0 at hne
  rw [← Finsupp.mem_support_iff, Nat.support_factorization] at hne
  obtain ⟨j, hj⟩ := hp _ hne; have := nthPrime_strictMono.injective hj; omega

/-- **Counterexample to the shifted binomial index typo**: for every $m \ge 1$ and
$n \in \mathbb{N}$, $\sum_{k=0}^m \binom{n+k+1}{k}$ strictly exceeds $|N_1(\le m, n)|$, and at
$m = n = 1$, $N_1(\le 1, 1) = \{1, 2\}$ has $\lambda_{\mathbb{C}} = 4 / \pi < \sqrt{2}$. -/
theorem lessm_binomial_index_shift_counterexample :
    (∀ (m n : ℕ), 1 ≤ m → (smoothBoundedSumExpFinset m n).card <
        ∑ k ∈ Finset.range (m + 1), Nat.choose (n + k + 1) k) ∧
      (let J := smoothBoundedSumExpFinset 1 1
      J = {1, 2} ∧ Nontrivial (ordinarySubmodule J) ∧
        (projectionConstant ℂ (ordinarySubmodule J)).toReal = 4 / Real.pi ∧
        (projectionConstant ℂ (ordinarySubmodule J)).toReal < (2 : ℝ) ^ (-(1 : ℝ) / 2) *
          √((∑ k ∈ Finset.range (1 + 1), Nat.choose (1 + k + 1) k : ℕ) : ℝ)) := by
  have hgt : ∀ m n : ℕ, 1 ≤ m → (smoothBoundedSumExpFinset m n).card <
      ∑ k ∈ Finset.range (m + 1), Nat.choose (n + k + 1) k := fun m n hm ↦ by
    rw [(card_smoothBoundedSumExpFinset m n).1]
    have h0m : Nat.choose (n + 0 + 1) 0 + Nat.choose (n + m + 1) m ≤
        ∑ k ∈ Finset.range (m + 1), Nat.choose (n + k + 1) k := by
      have hpair : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      simpa only [Finset.sum_pair (by omega : 0 ≠ m)] using
        Finset.sum_le_sum_of_subset (f := fun k ↦ Nat.choose (n + k + 1) k) hpair
    have hch := Nat.choose_le_succ (n + m) m; rw [Nat.succ_eq_add_one] at hch
    have h0 : Nat.choose (n + 0 + 1) 0 = 1 := by simp
    omega
  have h11 : smoothBoundedSumExpFinset 1 1 = {1, 2} := by
    ext k; rw [mem_smoothBoundedSumExpFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hk1, hp, hΩ⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hΩ with h0 | h1
      · left; exact (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h0).resolve_left
          (by omega)
      · right; obtain ⟨j, hj⟩ := hp k (Nat.mem_primeFactors.mpr
          ⟨ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1, dvd_rfl, by omega⟩)
        rw [Fin.eq_zero j, Fin.val_zero, SteinhausMultiplicative.nthPrime_zero] at hj; exact hj.symm
    · rcases h with rfl | rfl
      · exact ⟨le_rfl, by simp, by simp⟩
      · refine ⟨by omega, fun p hp ↦ ?_,
          by simp [ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]⟩
        rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hp
        exact ⟨0, by rw [Fin.val_zero, SteinhausMultiplicative.nthPrime_zero, hp]⟩
  obtain ⟨hnt, hproj, _, _⟩ := DirichletGroup.ordinarySubmodule_one_two_witness
  have htoReal : (projectionConstant ℂ (ordinarySubmodule (smoothBoundedSumExpFinset 1 1))).toReal =
      4 / Real.pi := by rw [h11, hproj, ENNReal.toReal_ofReal (by positivity)]
  have hlt : 4 / Real.pi < (2 : ℝ) ^ (-(1 : ℝ) / 2) *
      √((∑ k ∈ Finset.range (1 + 1), Nat.choose (1 + k + 1) k : ℕ) : ℝ) := by
    rw [show (∑ k ∈ Finset.range (1 + 1), Nat.choose (1 + k + 1) k : ℕ) = 4 by decide]
    have hrpow : ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; norm_num
    have hsq_lt : (4 / Real.pi) ^ 2 < ((2 : ℝ) ^ (-(1 : ℝ) / 2) * √((4 : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.cast_ofNat, mul_pow, Real.sq_sqrt (by norm_num), hrpow, div_pow,
        div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_gt_three]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  exact ⟨hgt, h11, h11 ▸ hnt, htoReal, htoReal ▸ hlt⟩

/-- **Repaired Weissler–polytorus bounds for $N_1(\le m, n)$**:
$2^{-m/2}\sqrt{\binom{n+m}{m}} \le \lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_1(\le m, n)}
((\log n))) \le \sqrt{\binom{n+m}{m}}$, and $\sum_{k=0}^m \binom{n+k-1}{k}$ for `1 ≤ n`. -/
theorem projectionConstant_ordinary_boundedSumExp_bounds (m n : ℕ) :
    let P := projectionConstant ℂ (ordinarySubmodule (smoothBoundedSumExpFinset m n))
    ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / 2) * √(Nat.choose (n + m) m : ℝ)) ≤ P ∧
      P ≤ ENNReal.ofReal √(Nat.choose (n + m) m : ℝ) ∧
      (1 ≤ n → ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / 2) *
            √((∑ k ∈ Finset.range (m + 1), Nat.choose (n + k - 1) k : ℕ) : ℝ)) ≤ P ∧
          P ≤ ENNReal.ofReal
            √((∑ k ∈ Finset.range (m + 1), Nat.choose (n + k - 1) k : ℕ) : ℝ)) := by
  intro P
  have heq : P = ENNReal.ofReal (∫ z : Fin n → Circle,
      ‖∑ α ∈ torusAnalyticL1Ball m n, ∏ j : Fin n, (z j : ℂ) ^ (α j)‖
        ∂TauCeti.haarProb (Fin n → Circle)) := by
    dsimp only [P]
    rw [DirichletGroup.projectionConstant_ordinarySubmodule_eq_torus_integral
      (fun _ hk ↦ (mem_smoothBoundedSumExpFinset.mp hk).1)
      (fun _ hk _ hl ↦ primeExpVec_eq_zero_of_smooth (mem_smoothBoundedSumExpFinset.mp hk).2.1 hl),
      ordinaryDelta_smoothBoundedSumExpFinset]
  have hb := Circle.torusAnalyticL1Ball_norm_bounds m n
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / 2) * √(Nat.choose (n + m) m : ℝ)) ≤ P := by
    rw [heq]; exact ENNReal.ofReal_le_ofReal hb.1
  have h2 : P ≤ ENNReal.ofReal √(Nat.choose (n + m) m : ℝ) := by
    rw [heq]; exact ENNReal.ofReal_le_ofReal hb.2
  refine ⟨h1, h2, fun hn ↦ ?_⟩
  rw [← (card_smoothBoundedSumExpFinset m n).2 hn, (card_smoothBoundedSumExpFinset m n).1]
  exact ⟨h1, h2⟩

private lemma projectionConstant_ordinary_boundedMaxExp_eq (m n : ℕ) :
    projectionConstant ℂ (ordinarySubmodule (smoothBoundedMaxExpFinset m n)) =
      ENNReal.ofReal (Circle.analyticLebesgueConst m) ^ n := by
  rw [DirichletGroup.projectionConstant_ordinarySubmodule_eq_torus_integral
      (fun _ hk ↦ (mem_smoothBoundedMaxExpFinset.mp hk).1)
      (fun _ hk _ hl ↦ primeExpVec_eq_zero_of_smooth (mem_smoothBoundedMaxExpFinset.mp hk).2.1 hl),
    ordinaryDelta_smoothBoundedMaxExpFinset,
    ← PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum,
    PontryaginDual.projectionConstant_torusAnalyticLInfBall]

/-- Exact power formula $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_\infty(\le m, n)}((\log n))) =
(L_m^+)^n$ and universal hypercontractive equivalence $c_1^n (1 + \log m)^n \le
\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_\infty(\le m, n)}((\log n))) \le c_2^n (1 + \log m)^n$
for all $m \ge 1$ and $n \in \mathbb{N}$. -/
theorem projectionConstant_ordinary_boundedMaxExp_equiv :
    (∀ m n : ℕ, projectionConstant ℂ (ordinarySubmodule (smoothBoundedMaxExpFinset m n)) =
        ENNReal.ofReal (Circle.analyticLebesgueConst m) ^ n) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (m n : ℕ), 1 ≤ m →
        c₁ ^ n * (1 + Real.log (m : ℝ)) ^ n ≤
            (projectionConstant ℂ (ordinarySubmodule (smoothBoundedMaxExpFinset m n))).toReal ∧
          (projectionConstant ℂ (ordinarySubmodule (smoothBoundedMaxExpFinset m n))).toReal ≤
            c₂ ^ n * (1 + Real.log (m : ℝ)) ^ n := by
  refine ⟨projectionConstant_ordinary_boundedMaxExp_eq, 2 / (3 * Real.pi ^ 2), 5, by positivity,
    by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three], fun m n hm ↦ ?_⟩
  rw [projectionConstant_ordinary_boundedMaxExp_eq,
    ← ENNReal.ofReal_pow (Circle.analyticLebesgueConst_nonneg m),
    ENNReal.toReal_ofReal (pow_nonneg (Circle.analyticLebesgueConst_nonneg m) n),
    ← mul_pow, ← mul_pow]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hdisc := abs_le.mp (Circle.abs_analyticLebesgueConst_sub_four_div_pi_sq_mul_log_le m)
  have h1 : 1 ≤ Circle.analyticLebesgueConst m := by
    have : Nontrivial (trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1))) :=
      PontryaginDual.nontrivial_trigPolySubmodule_torusSpectrum_iff.mpr ⟨0, by simp⟩
    have hle := NormedSpace.one_le_projectionConstant (𝕜 := ℂ)
      (E := trigPolySubmodule (torusSpectrum (torusAnalyticLInfBall m 1)))
    rw [PontryaginDual.projectionConstant_torusAnalyticLInfBall, pow_one, ← ENNReal.ofReal_one]
      at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Circle.analyticLebesgueConst_nonneg m)).mp hle
  have hlb1 : 2 / (3 * Real.pi ^ 2) * (1 + Real.log (m : ℝ)) ≤ Circle.analyticLebesgueConst m := by
    have hc1 : 2 / (3 * Real.pi ^ 2) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_log hm_pos (by linarith : (m : ℝ) ≤ m + 1))
      (by positivity : 0 ≤ 2 / (3 * Real.pi ^ 2))
    have hlin : (5 / 6 : ℝ) * 1 + (1 / 6 : ℝ) * (4 / Real.pi ^ 2 * Real.log ((m : ℝ) + 1) - 4) =
        1 / 6 + 2 / (3 * Real.pi ^ 2) * Real.log ((m : ℝ) + 1) := by ring
    rw [mul_add, mul_one]; linarith [h1, hdisc.1, hlin, hc1, hmul]
  have hub1 : Circle.analyticLebesgueConst m ≤ 5 * (1 + Real.log (m : ℝ)) := by
    have h4pi : 4 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
    have hlog_ub : Real.log ((m : ℝ) + 1) ≤ 1 + Real.log (m : ℝ) := by
      have h := Real.log_le_log (by positivity) (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by linarith)
      rw [Real.log_mul two_ne_zero hm_pos.ne'] at h; linarith [Real.log_two_lt_d9]
    have hmul := (mul_le_of_le_one_left
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1)) h4pi).trans hlog_ub
    linarith [hdisc.2, Real.log_nonneg hm_ge1]
  exact ⟨pow_le_pow_left₀ (by positivity) hlb1 n,
    pow_le_pow_left₀ (Circle.analyticLebesgueConst_nonneg m) hub1 n⟩

/-- Exact $(4 / \pi^2)^n$ logarithmic limit formula for
$\mathcal{H}_\infty^{N_\infty(\le m, n)}((\log n))$ as $m \to \infty$. -/
theorem tendsto_projectionConstant_ordinary_boundedMaxExp_div_log_pow (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (projectionConstant ℂ
        (ordinarySubmodule (smoothBoundedMaxExpFinset m n))).toReal / (Real.log (m : ℝ)) ^ n)
      atTop (𝓝 ((4 / Real.pi ^ 2) ^ n)) := by
  simp_rw [projectionConstant_ordinary_boundedMaxExp_eq,
    ← ENNReal.ofReal_pow (Circle.analyticLebesgueConst_nonneg _),
    ENNReal.toReal_ofReal (pow_nonneg (Circle.analyticLebesgueConst_nonneg _) n), ← div_pow]
  have hub : Tendsto (fun m : ℕ ↦ 1 + Real.log 2 / Real.log (m : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hratio : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with m hm
      exact (one_le_div (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))).mpr
        (Real.log_le_log (by positivity) (by linarith))
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hlp : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hle : Real.log ((m : ℝ) + 1) ≤ Real.log (m : ℝ) + Real.log 2 := by
        have h := Real.log_le_log (by positivity) (show (m : ℝ) + 1 ≤ 2 * (m : ℝ) by linarith)
        rw [Real.log_mul two_ne_zero (by positivity)] at h; linarith
      calc Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)
          ≤ (Real.log (m : ℝ) + Real.log 2) / Real.log (m : ℝ) :=
            div_le_div_of_nonneg_right hle hlp.le
        _ = 1 + Real.log 2 / Real.log (m : ℝ) := by rw [add_div, div_self hlp.ne']
  have hmul : Tendsto (fun m : ℕ ↦ (Circle.analyticLebesgueConst m / Real.log ((m : ℝ) + 1)) *
      (Real.log ((m : ℝ) + 1) / Real.log (m : ℝ))) atTop (𝓝 (4 / Real.pi ^ 2)) := by
    simpa [mul_one] using Circle.tendsto_analyticLebesgueConst_div_log.mul hratio
  have h1d : Tendsto (fun m : ℕ ↦ Circle.analyticLebesgueConst m / Real.log (m : ℝ))
      atTop (𝓝 (4 / Real.pi ^ 2)) := hmul.congr' <| (eventually_ge_atTop 2).mono fun m hm ↦
    div_mul_div_cancel₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))).ne'
  exact h1d.pow n

/-- **General finite-subset torus integral and Weissler bounds** for ordinary Dirichlet
polynomials: for any finite $J \subseteq \mathbb{N}_+$,
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J((\log n))) = \int_{\mathbb{T}^{\pi(J)}}
|\sum_{\alpha \in \Delta(J)} z^\alpha|\,dz$ and
$2^{-\Omega(J)/2}\sqrt{|J|} \le \lambda_{\mathbb{C}}(\mathcal{H}_\infty^J((\log n))) \le
\sqrt{|J|}$. -/
theorem projectionConstant_ordinarySubmodule_pi_torus_and_weissler {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) :
    projectionConstant ℂ (ordinarySubmodule J) =
        ENNReal.ofReal (∫ z : Fin (primeCountingFinset J) → Circle,
          ‖∑ α ∈ ordinaryDelta (primeCountingFinset J) J,
            ∏ j : Fin (primeCountingFinset J), (z j : ℂ) ^ (α j)‖
            ∂TauCeti.haarProb (Fin (primeCountingFinset J) → Circle)) ∧
      (2 : ℝ) ^ (-(omegaMaxFinset J : ℝ) / 2) * √(J.card : ℝ) ≤
        (projectionConstant ℂ (ordinarySubmodule J)).toReal ∧
      (projectionConstant ℂ (ordinarySubmodule J)).toReal ≤ √(J.card : ℝ) := by
  have hr : ∀ n ∈ J, ∀ k ≥ primeCountingFinset J, primeExpVec n k = 0 := fun n hn k hk ↦ by
    rw [primeExpVec_eq_primeExpFinsupp]
    exact SteinhausMultiplicative.primeExpFinsupp_eq_zero_of_le le_rfl
      ((le_primeCountingFinset hn).trans hk)
  refine ⟨DirichletGroup.projectionConstant_ordinarySubmodule_eq_torus_integral hJ hr, ?_⟩
  rw [toReal_ordinarySubmodule_eq_steinhausFirstMoment hJ]
  exact SteinhausMultiplicative.steinhausFirstMoment_bounds_of_cardFactors_le hJ
    fun _ hn ↦ cardFactors_le_omegaMaxFinset hn

/-! ### 4. Case III: Homogeneous $\Omega$-Shells $N_\Omega(m, x)$ -/

/-- Exact Steinhaus first-moment identity for homogeneous $\Omega$-shells $N_\Omega(m, x)$:
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_\Omega(m, x)}((\log n))) = M_1(N_\Omega(m, x))$. -/
theorem projectionConstant_ordinary_omegaShell_eq_steinhausFirstMoment (m : ℕ) (x : ℝ) :
    projectionConstant ℂ (ordinarySubmodule (omegaShell m x)) =
      ENNReal.ofReal (steinhausFirstMoment (omegaShell m x)) :=
  projectionConstant_ordinarySubmodule_eq_steinhausFirstMoment fun _ hn ↦ (mem_omegaShell.mp hn).1

/-- **Fixed-$m$ projection-constant order for homogeneous $\Omega$-shells (under standard Lean
  axioms)**: for each
`m ≥ 1`, $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_\Omega(m, x)}((\log n))) \asymp_m
\sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}}$ as $x \to \infty$. -/
theorem projectionConstant_ordinary_omegaShell_fixed_m {m : ℕ} (hm : 1 ≤ m) :
    let f : ℝ → ℝ := fun x ↦ (projectionConstant ℂ (ordinarySubmodule (omegaShell m x))).toReal
    let g : ℝ → ℝ := fun x ↦
      √((x / Real.log x) * (Real.log (Real.log x)) ^ (m - 1) / ((m - 1).factorial : ℝ))
    (∃ x₀ c₁ c₂ : ℝ, 16 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
      c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x) ∧ (f =O[atTop] g) ∧ (g =O[atTop] f) := by
  simp_rw [toReal_ordinarySubmodule_eq_steinhausFirstMoment fun _ hn ↦ (mem_omegaShell.mp hn).1]
  exact ⟨SteinhausMultiplicative.steinhausFirstMoment_omegaShell_fixed_m_bounds hm,
    SteinhausMultiplicative.steinhausFirstMoment_omegaShell_isBigO hm,
    SteinhausMultiplicative.landau_sqrt_isBigO_steinhausFirstMoment_omegaShell hm⟩

/-- **Uniform Bondarenko–Seip–Selberg projection-constant order for homogeneous $\Omega$-shells**:
there exist universal constants $0 < c \le C$ independent of $m$ and $x$ such that for all
$x \ge 16$ and $1 \le m \le \frac{\log\log x}{2 e}$,
$c \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}} \le
\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{N_\Omega(m, x)}((\log n))) \le
C \sqrt{\frac{x}{\log x}\frac{(\log\log x)^{m-1}}{(m-1)!}}$. -/
theorem projectionConstant_ordinary_omegaShell_uniform :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (x : ℝ) (m : ℕ), 16 ≤ x → 1 ≤ m →
      (m : ℝ) ≤ Real.log (Real.log x) / (2 * Real.exp 1) →
        let S : ℝ := √(x / Real.log x * (Real.log (Real.log x)) ^ (m - 1) /
          ((m - 1).factorial : ℝ))
        let P : ℝ := (projectionConstant ℂ (ordinarySubmodule (omegaShell m x))).toReal
        c * S ≤ P ∧ P ≤ C * S := by
  simp_rw [toReal_ordinarySubmodule_eq_steinhausFirstMoment fun _ hn ↦ (mem_omegaShell.mp hn).1]
  exact SteinhausMultiplicative.uniform_steinhausFirstMoment_omegaShell_bounds

/-- Exact $\frac{\sqrt{\pi}}{2}$ limits for the prime shell $m = 1$ normalized by both
$\sqrt{\pi(\lfloor x \rfloor)}$ and $\sqrt{x / \log x}$. -/
theorem tendsto_projectionConstant_ordinary_omegaShell_one :
    let f : ℝ → ℝ := fun x ↦ (projectionConstant ℂ (ordinarySubmodule (omegaShell 1 x))).toReal
    Tendsto (fun x : ℝ ↦ f x / √(Nat.primeCounting ⌊x⌋₊ : ℝ)) atTop (𝓝 (√Real.pi / 2)) ∧
      Tendsto (fun x : ℝ ↦ f x / √(x / Real.log x)) atTop (𝓝 (√Real.pi / 2)) := by
  simp_rw [toReal_ordinarySubmodule_eq_steinhausFirstMoment fun _ hn ↦ (mem_omegaShell.mp hn).1]
  exact ⟨SteinhausMultiplicative.tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_primeCounting,
    SteinhausMultiplicative.tendsto_steinhausFirstMoment_omegaShell_one_div_sqrt_div_log⟩

end Papers.arxiv_2302_00231

end

end
