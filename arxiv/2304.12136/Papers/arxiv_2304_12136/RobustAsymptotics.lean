module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.Estimators
public import Papers.arxiv_2304_12136.MultivariateStein

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Asymptotic Convergence of Plain, Fragile, Paired, and StoSAG EnOpt Gradients

This module formalizes the almost-sure asymptotic limits of the robust ensemble gradient
estimators in Sections 3.2 and 4.1–4.3 (`eq:ensgrad_Loss_lim`, `eq:grad_fragile2`,
`eq:ensgrad_paired`, `eq:ensgrad_StoSAG`) of Raanes, Stordal, and Lorentzen (*Review of
ensemble gradients for robust optimisation*, `arXiv:2304.12136v1`):

- `tendsto_plainEnOptGrad_ae`: for Gaussian $u_n \sim \mathcal{N}(\mu, C_u)$ and bounded-gradient
  $\ell(x_m, \cdot)$, $\bar{\nabla}^{(N)} \mathcal{L} \xrightarrow{\mathrm{a.s.}}
  \mathbb{E}[\nabla \mathcal{L}(u)]$ (`eq:ensgrad_Loss_lim`).
- `tendsto_fragileGrad_ae`: $\bar{\nabla}^{(N)} \ell_{|\bar{x}} \xrightarrow{\mathrm{a.s.}}
  \mathbb{E}[\nabla \ell_{|\bar{x}}(u)]$ (`eq:grad_fragile2`).
- `tendsto_pairedGrad_ae`: for i.i.d. pairs $(x_n, u_n)$ with $x_n \perp u_n$ and
  $u_n \sim \mathcal{N}(\mu, C_u)$,
  $\bar{\nabla}^{(N)} \mathcal{L}_{\mathrm{Paired}} \xrightarrow{\mathrm{a.s.}}
  \mathbb{E}[\nabla_u \ell(x_0, u_0)]$ (`eq:ensgrad_paired`).
- `tendsto_stosagGrad_ae`: under the same hypotheses,
  $\bar{\nabla}^{(N)} \mathcal{L}_{\mathrm{StoSAG}} \xrightarrow{\mathrm{a.s.}}
  \mathbb{E}[\nabla_u \ell(x_0, u_0)]$ (`eq:ensgrad_StoSAG`).

## Main declarations

- `Papers.arxiv_2304_12136.tendsto_plainEnOptGrad_ae`,
  `Papers.arxiv_2304_12136.tendsto_fragileGrad_ae`,
  `Papers.arxiv_2304_12136.tendsto_pairedGrad_ae`,
  `Papers.arxiv_2304_12136.tendsto_stosagGrad_ae`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:ensgrad_Loss_lim}` (Section 3.2), `\label{eq:grad_fragile2}` (Section 4.1),
  `\label{eq:ensgrad_paired}` (Section 4.2, lines 939–941),
  `\label{eq:ensgrad_StoSAG}` (Section 4.3, line 965):
  `tendsto_plainEnOptGrad_ae`, `tendsto_fragileGrad_ae`, `tendsto_pairedGrad_ae`,
  `tendsto_stosagGrad_ae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix MatrixOrder Topology RealInnerProductSpace

/-! ### Asymptotics of plain, fragile, paired, and StoSAG gradients (Sections 3.2 & 4.1–4.3) -/

section RobustAsymptotics

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma norm_euclidean_single_one' (k : d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [PiLp.single_apply]
  nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]

/-- **Asymptotic limit of the plain (unpaired) EnOpt gradient** (`eq:ensgrad_Loss_lim`,
Section 3.2): for a fixed uncertain-parameter ensemble $X$ and i.i.d. Gaussian control realizations
$u_n \sim \mathcal{N}(\mu, C_u)$ with positive-definite $C_u$, if each conditional objective
$u \mapsto \ell(x_m, u)$ is differentiable with bounded Fréchet derivative, then
$\bar{\nabla}^{(N)} \mathcal{L} \xrightarrow{\mathrm{a.s.}} \mathbb{E}[\nabla \mathcal{L}(u)]$. -/
theorem tendsto_plainEnOptGrad_ae {dx M : Type*} [Fintype M]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Useq : ℕ → Ω → EuclideanSpace ℝ d} (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ}
    (hCu : C_u.PosDef)
    (hLaw : ∀ k : ℕ, HasLaw (Useq k) (multivariateGaussian μ C_u) P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    (loss : (dx → ℝ) → EuclideanSpace ℝ d → ℝ) (X : Matrix dx M ℝ) {L : M → ℝ}
    (hdiff : ∀ m : M, Differentiable ℝ fun u ↦ loss (fun i ↦ X i m) u)
    (hL : ∀ (m : M) (u : EuclideanSpace ℝ d),
      ‖fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u‖ ≤ L m) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦
          plainEnOptGrad (fun x u ↦ loss x (WithLp.toLp 2 u)) X
            (ensemblePrefix (fun k ω ↦ (Useq k ω).ofLp) N ω))
        atTop
        (𝓝 (Matrix.of fun (_ : Unit) (k : d) ↦
          ∫ u : EuclideanSpace ℝ d,
            fderiv ℝ (fun v ↦ robustObjective (fun x w ↦ loss x (WithLp.toLp 2 w)) X v.ofLp) u
              (EuclideanSpace.single k (1 : ℝ)) ∂(multivariateGaussian μ C_u))) := by
  let Lrob : EuclideanSpace ℝ d → ℝ :=
    fun v ↦ robustObjective (fun x w ↦ loss x (WithLp.toLp 2 w)) X v.ofLp
  have hLrob_eq : Lrob = fun v ↦ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, loss (fun i ↦ X i m) v := by
    ext v; simp [Lrob, robustObjective_apply]
  have hLrob_hasFDeriv : ∀ u : EuclideanSpace ℝ d,
      HasFDerivAt Lrob
        (((Fintype.card M : ℝ)⁻¹) • ∑ m : M, fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u) u := by
    intro u
    rw [hLrob_eq]
    have hsum : HasFDerivAt (fun v ↦ ∑ m : M, loss (fun i ↦ X i m) v)
        (∑ m : M, fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u) u := by
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ (hdiff m u).hasFDerivAt
    exact hsum.const_smul ((Fintype.card M : ℝ)⁻¹)
  have hLrob_diff : Differentiable ℝ Lrob := fun u ↦ (hLrob_hasFDeriv u).differentiableAt
  have hLrob_bdd : ∀ u : EuclideanSpace ℝ d,
      ‖fderiv ℝ Lrob u‖ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, L m := fun u ↦ by
    rw [(hLrob_hasFDeriv u).fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc
      (Fintype.card M : ℝ)⁻¹ * ‖∑ m : M, fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u‖
          ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ‖fderiv ℝ (fun v ↦ loss (fun i ↦ X i m) v) u‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, L m := by
            gcongr with m; exact hL m u
  exact tendsto_ensembleGrad_eq_integral_grad_ae (p := Unit) μ hCu hLaw hindep
    (f := fun u (_ : Unit) ↦ Lrob u) (L := fun _ ↦ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, L m)
    (fun _ ↦ hLrob_diff) (fun _ u ↦ hLrob_bdd u)

/-- **Asymptotic limit of the fragile (mean-model) EnOpt gradient** (`eq:grad_fragile2`,
Section 4.1): $\bar{\nabla}^{(N)} \ell_{|\bar{x}} \xrightarrow{\mathrm{a.s.}}
\mathbb{E}[\nabla \ell_{|\bar{x}}(u)]$. -/
theorem tendsto_fragileGrad_ae {dx M : Type*} [Fintype M]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Useq : ℕ → Ω → EuclideanSpace ℝ d} (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ}
    (hCu : C_u.PosDef)
    (hLaw : ∀ k : ℕ, HasLaw (Useq k) (multivariateGaussian μ C_u) P)
    (hindep : Pairwise fun k l : ℕ ↦ IndepFun (Useq k) (Useq l) P)
    (loss : (dx → ℝ) → EuclideanSpace ℝ d → ℝ) (X : Matrix dx M ℝ) {L : ℝ}
    (hdiff : Differentiable ℝ fun u ↦ loss (ensembleMean X) u)
    (hL : ∀ u : EuclideanSpace ℝ d, ‖fderiv ℝ (fun v ↦ loss (ensembleMean X) v) u‖ ≤ L) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦
          fragileGrad (fun x u ↦ loss x (WithLp.toLp 2 u)) X
            (ensemblePrefix (fun k ω ↦ (Useq k ω).ofLp) N ω))
        atTop
        (𝓝 (Matrix.of fun (_ : Unit) (k : d) ↦
          ∫ u : EuclideanSpace ℝ d,
            fderiv ℝ (fun v ↦ loss (ensembleMean X) v) u (EuclideanSpace.single k (1 : ℝ))
              ∂(multivariateGaussian μ C_u))) := by
  exact tendsto_ensembleGrad_eq_integral_grad_ae (p := Unit) μ hCu hLaw hindep
    (f := fun u (_ : Unit) ↦ loss (ensembleMean X) u) (L := fun _ ↦ L)
    (fun _ ↦ hdiff) (fun _ u ↦ hL u)

private lemma cov_eq_integral_mul_sub {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f g : Ω → ℝ} {c : ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hmean : ∫ ω, g ω ∂ν = c) :
    cov[f, g; ν] = ∫ ω, f ω * (g ω - c) ∂ν := by
  rw [covariance_eq_sub hf hg, hmean, ← integral_mul_const c f,
    ← integral_sub (hf.integrable_mul hg) ((hf.integrable one_le_two).mul_const c)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)

omit [Fintype d] [DecidableEq d] in
private lemma measurable_directional_fderiv {dx E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {loss : (dx → ℝ) → E → ℝ}
    (hloss_meas : Measurable (Function.uncurry loss))
    (hloss_diff : ∀ x : dx → ℝ, Differentiable ℝ (loss x)) (e : E) :
    Measurable fun p : (dx → ℝ) × E ↦ fderiv ℝ (loss p.1) p.2 e := by
  let seq : ℕ → (dx → ℝ) × E → ℝ :=
    fun n p ↦ ((n : ℝ) + 1) * (loss p.1 (p.2 + (((n : ℝ) + 1)⁻¹) • e) - loss p.1 p.2)
  have hseq_meas : ∀ n : ℕ, Measurable (seq n) := fun n ↦ by
    have h1 : Measurable fun p : (dx → ℝ) × E ↦
        loss p.1 (p.2 + (((n : ℝ) + 1)⁻¹) • e) :=
      hloss_meas.comp (measurable_fst.prodMk
        ((continuous_id.add continuous_const).measurable.comp measurable_snd))
    exact measurable_const.mul (h1.sub hloss_meas)
  have hseq_lim : ∀ p : (dx → ℝ) × E,
      Tendsto (fun n : ℕ ↦ seq n p) atTop (𝓝 (fderiv ℝ (loss p.1) p.2 e)) := fun p ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ p.2 + t • e) e (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p.2
    have hloss_p2 : HasFDerivAt (loss p.1) (fderiv ℝ (loss p.1) p.2) (p.2 + (0 : ℝ) • e) := by
      simpa using (hloss_diff p.1 p.2).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ loss p.1 (p.2 + t • e))
        (fderiv ℝ (loss p.1) p.2 e) (0 : ℝ) := by
      simpa [Function.comp_def] using hloss_p2.comp_hasDerivAt (0 : ℝ) hγ
    have hslope := hd.tendsto_slope_zero_right
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · exact Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity)
    have hcomp_lim := hslope.comp ht
    refine hcomp_lim.congr fun n ↦ ?_
    simp [seq, inv_inv]
  exact measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.mpr hseq_lim)

private lemma cov_loss_coord_eq_integral_fderiv {dx : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → (dx → ℝ)} {U : Ω → EuclideanSpace ℝ d}
    (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ} (hCu : C_u.PosSemidef)
    (hX_meas : AEMeasurable X P)
    (hLawU : HasLaw U (multivariateGaussian μ C_u) P)
    (hindep : IndepFun X U P)
    {loss : (dx → ℝ) → EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hloss_meas : Measurable (Function.uncurry loss))
    (hloss_diff : ∀ x : dx → ℝ, Differentiable ℝ (loss x))
    (hL : ∀ (x : dx → ℝ) (u : EuclideanSpace ℝ d), ‖fderiv ℝ (loss x) u‖ ≤ L)
    (hloss0_mem : MemLp (fun ω ↦ loss (X ω) 0) 2 P)
    (i : d) :
    cov[fun ω ↦ loss (X ω) (U ω), fun ω ↦ U ω i; P] =
      ∑ k : d, C_u i k *
        ∫ ω, fderiv ℝ (loss (X ω)) (U ω) (EuclideanSpace.single k (1 : ℝ)) ∂P := by
  let μX : Measure (dx → ℝ) := P.map X
  let μU : Measure (EuclideanSpace ℝ d) := multivariateGaussian μ C_u
  have hmap_prod : P.map (fun ω ↦ (X ω, U ω)) = μX.prod μU := by
    rw [hindep.map_prod_eq_prod_map_map hX_meas hLawU.aemeasurable, hLawU.map_eq]
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, U ω)) P := hX_meas.prodMk hLawU.aemeasurable
  have hlip : ∀ (x : dx → ℝ) (u : EuclideanSpace ℝ d), ‖loss x u‖ ≤ |loss x 0| + L * ‖u‖ :=
    fun x u ↦ by
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (fun v _ ↦ hloss_diff x v) (fun v _ ↦ hL x v) convex_univ (Set.mem_univ 0) (Set.mem_univ u)
      rw [sub_zero, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (loss x u) (loss x 0)]
  have hmem_loss0_μX : MemLp (fun x : dx → ℝ ↦ loss x 0) 2 μX := by
    have hm : AEStronglyMeasurable (fun x : dx → ℝ ↦ loss x 0) μX :=
      (hloss_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact (memLp_map_measure_iff hm hX_meas).mpr hloss0_mem
  have hfst_map : (μX.prod μU).map Prod.fst = μX := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd_map : (μX.prod μU).map Prod.snd = μU := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmem_loss0_prod : MemLp (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ loss p.1 0) 2
      (μX.prod μU) := by
    have h := hmem_loss0_μX
    rw [← hfst_map] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  have hmem_id_prod : MemLp (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ p.2) 2 (μX.prod μU) := by
    have h : MemLp (fun u : EuclideanSpace ℝ d ↦ u) 2 μU := IsGaussian.memLp_two_id (μ := μU)
    rw [← hsnd_map] at h
    exact h.comp_of_map measurable_snd.aemeasurable
  have hmem_loss_prod : MemLp (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ loss p.1 p.2) 2
      (μX.prod μU) :=
    (hmem_loss0_prod.norm.add (hmem_id_prod.norm.const_mul L)).mono'
      hloss_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ by
        simpa [Real.norm_eq_abs] using hlip p.1 p.2)
  have hmem_ui_prod : MemLp (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ p.2 i - μ i) 2
      (μX.prod μU) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem_id_prod).sub (memLp_const (μ i))
  have hint_prod : Integrable (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ loss p.1 p.2 * (p.2 i - μ i))
      (μX.prod μU) :=
    hmem_loss_prod.integrable_mul hmem_ui_prod
  have hmem_loss_P : MemLp (fun ω ↦ loss (X ω) (U ω)) 2 P := by
    have h := hmem_loss_prod
    rw [← hmap_prod] at h
    exact h.comp_of_map hpair_meas
  have hmem_ui_P : MemLp (fun ω ↦ U ω i) 2 P := by
    have h : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 (multivariateGaussian μ C_u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u))
    rw [← hLawU.map_eq] at h
    exact h.comp_of_map hLawU.aemeasurable
  have hmean_ui_P : ∫ ω, U ω i ∂P = μ i := by
    have h1 := integral_map (f := fun u : EuclideanSpace ℝ d ↦ u i) hLawU.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    rw [hLawU.map_eq, TauCeti.Probability.integral_eval_multivariateGaussian μ C_u i] at h1
    exact h1.symm
  have hcov_step1 :
      cov[fun ω ↦ loss (X ω) (U ω), fun ω ↦ U ω i; P] =
        ∫ x, (∫ u, loss x u * (u i - μ i) ∂μU) ∂μX := by
    rw [cov_eq_integral_mul_sub hmem_loss_P hmem_ui_P hmean_ui_P]
    have hmap_int := integral_map
      (f := fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ loss p.1 p.2 * (p.2 i - μ i))
      hpair_meas
      (hloss_meas.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        measurable_snd).sub measurable_const)).aestronglyMeasurable
    rw [hmap_prod] at hmap_int
    rw [← hmap_int, integral_prod _ hint_prod]
  have hinner_stein : ∀ x : dx → ℝ,
      ∫ u, loss x u * (u i - μ i) ∂μU =
        ∑ k : d, C_u i k * ∫ u, fderiv ℝ (loss x) u (EuclideanSpace.single k (1 : ℝ)) ∂μU := by
    intro x
    have hmem_lx : MemLp (loss x) 2 μU :=
      ((memLp_const |loss x 0|).add
        ((IsGaussian.memLp_two_id (μ := μU)).norm.const_mul L)).mono'
        (hloss_diff x).continuous.aestronglyMeasurable (ae_of_all _ fun u ↦ hlip x u)
    have hmem_u : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 μU :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := μU))
    rw [← cov_eq_integral_mul_sub hmem_lx hmem_u
      (TauCeti.Probability.integral_eval_multivariateGaussian μ C_u i)]
    exact multivariate_stein_lemma_cov μ hCu (hloss_diff x) (hL x) i
  have hder_int_prod : ∀ k : d,
      Integrable (fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦
        fderiv ℝ (loss p.1) p.2 (EuclideanSpace.single k (1 : ℝ))) (μX.prod μU) := fun k ↦ by
    refine Integrable.of_bound
      (measurable_directional_fderiv hloss_meas hloss_diff
        (EuclideanSpace.single k (1 : ℝ))).aestronglyMeasurable
      L (ae_of_all _ fun p ↦ ?_)
    calc
      ‖fderiv ℝ (loss p.1) p.2 (EuclideanSpace.single k (1 : ℝ))‖
          ≤ ‖fderiv ℝ (loss p.1) p.2‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by
        rw [norm_euclidean_single_one']
        exact mul_le_mul_of_nonneg_right (hL p.1 p.2) zero_le_one
      _ = L := mul_one L
  rw [hcov_step1]
  simp_rw [hinner_stein]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hder_int_prod k).integral_prod_left.const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← integral_prod _ (hder_int_prod k), ← hmap_prod,
    integral_map hpair_meas
      (measurable_directional_fderiv hloss_meas hloss_diff
        (EuclideanSpace.single k (1 : ℝ))).aestronglyMeasurable]

/-- **Asymptotic limit of the paired EnOpt gradient** (Section 4.2, lines 939–941):
for pairwise independent pairs $(x_n, u_n)$ with identically distributed $x_n$,
$u_n \sim \mathcal{N}(\mu, C_u)$ ($C_u$ positive definite), $x_n \perp u_n$, and jointly measurable
$\ell$ with uniformly bounded gradient in $u$ and square-integrable $\ell(x_0, 0)$,
$\bar{\nabla}^{(N)} \mathcal{L}_{\mathrm{Paired}} \xrightarrow{\mathrm{a.s.}}
\mathbb{E}[\nabla_u \ell(x_0, u_0)]$. -/
theorem tendsto_pairedGrad_ae {dx : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xseq : ℕ → Ω → (dx → ℝ)} {Useq : ℕ → Ω → EuclideanSpace ℝ d}
    (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ} (hCu : C_u.PosDef)
    (hidentX : ∀ k : ℕ, IdentDistrib (Xseq k) (Xseq 0) P P)
    (hLawU : ∀ k : ℕ, HasLaw (Useq k) (multivariateGaussian μ C_u) P)
    (hindepXU : ∀ k : ℕ, IndepFun (Xseq k) (Useq k) P)
    (hindepPair : Pairwise fun k l : ℕ ↦
      IndepFun (fun ω ↦ (Xseq k ω, Useq k ω)) (fun ω ↦ (Xseq l ω, Useq l ω)) P)
    {loss : (dx → ℝ) → EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hloss_meas : Measurable (Function.uncurry loss))
    (hloss_diff : ∀ x : dx → ℝ, Differentiable ℝ (loss x))
    (hL : ∀ (x : dx → ℝ) (u : EuclideanSpace ℝ d), ‖fderiv ℝ (loss x) u‖ ≤ L)
    (hloss0_mem : MemLp (fun ω ↦ loss (Xseq 0 ω) 0) 2 P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦
          pairedGrad (fun x u ↦ loss x (WithLp.toLp 2 u))
            (ensemblePrefix Xseq N ω)
            (ensemblePrefix (fun k ω ↦ (Useq k ω).ofLp) N ω))
        atTop
        (𝓝 (Matrix.of fun (_ : Unit) (k : d) ↦
          ∫ ω', fderiv ℝ (loss (Xseq 0 ω')) (Useq 0 ω') (EuclideanSpace.single k (1 : ℝ)) ∂P)) := by
  let U' : ℕ → Ω → (d → ℝ) := fun k ω ↦ (Useq k ω).ofLp
  let Yseq : ℕ → Ω → ℝ := fun k ω ↦ loss (Xseq k ω) (Useq k ω)
  have hof_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ d → (d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : d ↦ ℝ)).measurable
  have hidentPair : ∀ k : ℕ, IdentDistrib (fun ω ↦ (Xseq k ω, Useq k ω))
      (fun ω ↦ (Xseq 0 ω, Useq 0 ω)) P P := fun k ↦ by
    refine ⟨(hidentX k).aemeasurable_fst.prodMk (hLawU k).aemeasurable,
      (hidentX 0).aemeasurable_fst.prodMk (hLawU 0).aemeasurable, ?_⟩
    rw [(hindepXU k).map_prod_eq_prod_map_map (hidentX k).aemeasurable_fst (hLawU k).aemeasurable,
      (hindepXU 0).map_prod_eq_prod_map_map (hidentX 0).aemeasurable_fst (hLawU 0).aemeasurable,
      (hidentX k).map_eq, (hLawU k).map_eq, (hLawU 0).map_eq]
  have hmap_meas : Measurable fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ (loss p.1 p.2, p.2.ofLp) :=
    hloss_meas.prodMk (hof_meas.comp measurable_snd)
  have hU_mem : ∀ i : d, MemLp (fun ω ↦ U' 0 ω i) 2 P := fun i ↦ by
    have hmem_gauss : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 (multivariateGaussian μ C_u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u))
    rw [← (hLawU 0).map_eq] at hmem_gauss
    exact hmem_gauss.comp_of_map (hLawU 0).aemeasurable
  have hY_mem : MemLp (Yseq 0) 2 P := by
    have hnormU : MemLp (fun ω ↦ ‖Useq 0 ω‖) 2 P := by
      have h : MemLp (fun u : EuclideanSpace ℝ d ↦ ‖u‖) 2 (multivariateGaussian μ C_u) :=
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u)).norm
      rw [← (hLawU 0).map_eq] at h
      exact h.comp_of_map (hLawU 0).aemeasurable
    have hlip : ∀ ω, ‖Yseq 0 ω‖ ≤ ‖loss (Xseq 0 ω) 0‖ + L * ‖Useq 0 ω‖ := fun ω ↦ by
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (fun v _ ↦ hloss_diff (Xseq 0 ω) v) (fun v _ ↦ hL (Xseq 0 ω) v)
        convex_univ (Set.mem_univ 0) (Set.mem_univ (Useq 0 ω))
      rw [sub_zero, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (loss (Xseq 0 ω) (Useq 0 ω)) (loss (Xseq 0 ω) 0)]
    exact (hloss0_mem.norm.add (hnormU.const_mul L)).mono'
      (hloss_meas.comp_aemeasurable
        ((hidentX 0).aemeasurable_fst.prodMk (hLawU 0).aemeasurable)).aestronglyMeasurable
      (ae_of_all _ hlip)
  have hcov_coord : ∀ i j : d, cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P] = C_u i j := fun i j ↦ by
    have h1 := covariance_map (μ := P) (X := fun u : EuclideanSpace ℝ d ↦ u i)
      (Y := fun u : EuclideanSpace ℝ d ↦ u j) (Z := Useq 0)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      (hLawU 0).aemeasurable
    rw [(hLawU 0).map_eq, covariance_eval_multivariateGaussian hCu.posSemidef i j] at h1
    exact h1.symm
  have hCu_eq : (Matrix.of fun (i j : d) ↦ cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P]) = C_u := by
    ext i j; simp [hcov_coord i j]
  have hlim := tendsto_row_mul_pinv_ae (P := P) (Yseq := Yseq) (Useq := U') hY_mem hU_mem
    (fun k ↦ (hidentPair k).comp hmap_meas)
    (fun k l hkl ↦ (hindepPair hkl).comp hmap_meas hmap_meas)
    (hCu_eq.symm ▸ hCu)
  have hmat_eq :
      (Matrix.of fun (_ : Unit) (i : d) ↦ cov[Yseq 0, fun ω ↦ U' 0 ω i; P]) * C_u⁻¹ =
        Matrix.of fun (_ : Unit) (k : d) ↦
          ∫ ω', fderiv ℝ (loss (Xseq 0 ω')) (Useq 0 ω') (EuclideanSpace.single k (1 : ℝ)) ∂P := by
    have hCu_symm : C_u.IsSymm := hCu.isHermitian.eq
    have hmul :
        (Matrix.of fun (_ : Unit) (i : d) ↦ cov[Yseq 0, fun ω ↦ U' 0 ω i; P]) =
          (Matrix.of fun (_ : Unit) (k : d) ↦
            ∫ ω', fderiv ℝ (loss (Xseq 0 ω')) (Useq 0 ω') (EuclideanSpace.single k (1 : ℝ)) ∂P) *
            C_u := by
      ext _ i
      rw [Matrix.of_apply, Matrix.mul_apply,
        cov_loss_coord_eq_integral_fderiv μ hCu.posSemidef (hidentX 0).aemeasurable_fst (hLawU 0)
          (hindepXU 0) hloss_meas hloss_diff hL hloss0_mem i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.of_apply, mul_comm, hCu_symm.apply k i]
    rw [hmul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C_u (isUnit_iff_ne_zero.mpr hCu.det_pos.ne'), Matrix.mul_one]
  rw [hCu_eq, hmat_eq] at hlim
  exact hlim

/-- **Asymptotic limit of the StoSAG EnOpt gradient** (Section 4.3, line 965):
under the same hypotheses as `tendsto_pairedGrad_ae`, the base-term correction
$\ell(X_N, \mu) \tilde{U}_N^+$ converges almost surely to $0$ (by independence of $X_0$ and $U_0$),
and hence $\bar{\nabla}^{(N)} \mathcal{L}_{\mathrm{StoSAG}} \xrightarrow{\mathrm{a.s.}}
\mathbb{E}[\nabla_u \ell(x_0, u_0)]$. -/
theorem tendsto_stosagGrad_ae {dx : Type*}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xseq : ℕ → Ω → (dx → ℝ)} {Useq : ℕ → Ω → EuclideanSpace ℝ d}
    (μ : EuclideanSpace ℝ d) {C_u : Matrix d d ℝ} (hCu : C_u.PosDef)
    (hidentX : ∀ k : ℕ, IdentDistrib (Xseq k) (Xseq 0) P P)
    (hLawU : ∀ k : ℕ, HasLaw (Useq k) (multivariateGaussian μ C_u) P)
    (hindepXU : ∀ k : ℕ, IndepFun (Xseq k) (Useq k) P)
    (hindepPair : Pairwise fun k l : ℕ ↦
      IndepFun (fun ω ↦ (Xseq k ω, Useq k ω)) (fun ω ↦ (Xseq l ω, Useq l ω)) P)
    {loss : (dx → ℝ) → EuclideanSpace ℝ d → ℝ} {L : ℝ}
    (hloss_meas : Measurable (Function.uncurry loss))
    (hloss_diff : ∀ x : dx → ℝ, Differentiable ℝ (loss x))
    (hL : ∀ (x : dx → ℝ) (u : EuclideanSpace ℝ d), ‖fderiv ℝ (loss x) u‖ ≤ L)
    (hloss0_mem : MemLp (fun ω ↦ loss (Xseq 0 ω) 0) 2 P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦
          stosagGrad (fun x u ↦ loss x (WithLp.toLp 2 u))
            (ensemblePrefix Xseq N ω)
            (ensemblePrefix (fun k ω ↦ (Useq k ω).ofLp) N ω) μ.ofLp)
        atTop
        (𝓝 (Matrix.of fun (_ : Unit) (k : d) ↦
          ∫ ω', fderiv ℝ (loss (Xseq 0 ω')) (Useq 0 ω') (EuclideanSpace.single k (1 : ℝ)) ∂P)) := by
  let U' : ℕ → Ω → (d → ℝ) := fun k ω ↦ (Useq k ω).ofLp
  let Bseq : ℕ → Ω → ℝ := fun k ω ↦ loss (Xseq k ω) μ
  have hof_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ d → (d → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : d ↦ ℝ)).measurable
  have hlossμ_meas : Measurable fun x : dx → ℝ ↦ loss x μ :=
    hloss_meas.comp (measurable_id.prodMk measurable_const)
  have hidentPair : ∀ k : ℕ, IdentDistrib (fun ω ↦ (Xseq k ω, Useq k ω))
      (fun ω ↦ (Xseq 0 ω, Useq 0 ω)) P P := fun k ↦ by
    refine ⟨(hidentX k).aemeasurable_fst.prodMk (hLawU k).aemeasurable,
      (hidentX 0).aemeasurable_fst.prodMk (hLawU 0).aemeasurable, ?_⟩
    rw [(hindepXU k).map_prod_eq_prod_map_map (hidentX k).aemeasurable_fst (hLawU k).aemeasurable,
      (hindepXU 0).map_prod_eq_prod_map_map (hidentX 0).aemeasurable_fst (hLawU 0).aemeasurable,
      (hidentX k).map_eq, (hLawU k).map_eq, (hLawU 0).map_eq]
  have hmap_meas : Measurable fun p : (dx → ℝ) × EuclideanSpace ℝ d ↦ (loss p.1 μ, p.2.ofLp) :=
    (hlossμ_meas.comp measurable_fst).prodMk (hof_meas.comp measurable_snd)
  have hU_mem : ∀ i : d, MemLp (fun ω ↦ U' 0 ω i) 2 P := fun i ↦ by
    have hmem_gauss : MemLp (fun u : EuclideanSpace ℝ d ↦ u i) 2 (multivariateGaussian μ C_u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian μ C_u))
    rw [← (hLawU 0).map_eq] at hmem_gauss
    exact hmem_gauss.comp_of_map (hLawU 0).aemeasurable
  have hB_mem : MemLp (Bseq 0) 2 P := by
    have hlip : ∀ ω, ‖Bseq 0 ω‖ ≤ ‖loss (Xseq 0 ω) 0‖ + L * ‖μ‖ := fun ω ↦ by
      have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (fun v _ ↦ hloss_diff (Xseq 0 ω) v) (fun v _ ↦ hL (Xseq 0 ω) v)
        convex_univ (Set.mem_univ 0) (Set.mem_univ μ)
      rw [sub_zero, Real.norm_eq_abs] at hd
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (loss (Xseq 0 ω) μ) (loss (Xseq 0 ω) 0)]
    exact (hloss0_mem.norm.add (memLp_const (L * ‖μ‖))).mono'
      (hlossμ_meas.comp_aemeasurable (hidentX 0).aemeasurable_fst).aestronglyMeasurable
      (ae_of_all _ hlip)
  have hcov_coord : ∀ i j : d, cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P] = C_u i j := fun i j ↦ by
    have h1 := covariance_map (μ := P) (X := fun u : EuclideanSpace ℝ d ↦ u i)
      (Y := fun u : EuclideanSpace ℝ d ↦ u j) (Z := Useq 0)
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      (hLawU 0).aemeasurable
    rw [(hLawU 0).map_eq, covariance_eval_multivariateGaussian hCu.posSemidef i j] at h1
    exact h1.symm
  have hCu_eq : (Matrix.of fun (i j : d) ↦ cov[fun ω ↦ U' 0 ω i, fun ω ↦ U' 0 ω j; P]) = C_u := by
    ext i j; simp [hcov_coord i j]
  have hbase_zero : (Matrix.of fun (_ : Unit) (i : d) ↦ cov[Bseq 0, fun ω ↦ U' 0 ω i; P]) = 0 := by
    ext _ i
    simp only [Matrix.of_apply, Matrix.zero_apply]
    have hind : IndepFun (Bseq 0) (fun ω ↦ U' 0 ω i) P :=
      (hindepXU 0).comp hlossμ_meas (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    exact hind.covariance_eq_zero hB_mem (hU_mem i)
  have hbase_lim := tendsto_row_mul_pinv_ae (P := P) (Yseq := Bseq) (Useq := U') hB_mem hU_mem
    (fun k ↦ (hidentPair k).comp hmap_meas)
    (fun k l hkl ↦ (hindepPair hkl).comp hmap_meas hmap_meas)
    (hCu_eq.symm ▸ hCu)
  rw [hbase_zero, Matrix.zero_mul] at hbase_lim
  have hpaired_lim := tendsto_pairedGrad_ae μ hCu hidentX hLawU hindepXU hindepPair
    hloss_meas hloss_diff hL hloss0_mem
  filter_upwards [hpaired_lim, hbase_lim] with ω hω1 hω2
  have hsub := hω1.sub hω2
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [stosagGrad_eq_pairedGrad_sub]
  rfl

end RobustAsymptotics

end Papers.arxiv_2304_12136
