module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2311_09456.EllipticOperators
public import Papers.arxiv_2311_09456.MartingaleFormulation
public import Papers.arxiv_2311_09456.ReflectedIto
public import Papers.arxiv_2311_09456.StieltjesLocalTime

import PaperLib.Probability.BrownianMotion.Planar.Correlated
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.Topology.TietzeExtension
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Robin Boundary Value Problem Martingale Formulation and Eq. (3.10) Index Erratum

This module formalizes the probabilistic Robin martingale formulation from Section 3 of
`arXiv:2311.09456v2` (`DeepMartDirichlet.tex`, eqs. (3.10)--(3.12)):

1. **Robin martingale process `robinMartingaleProcess`**:
   $$M^u_t = u(\mathbf{X}^{\mathrm{ref}}_t) - u(\mathbf{X}^{\mathrm{ref}}_0) -
   \int_0^t \bigl(f(\mathbf{X}^{\mathrm{ref}}_s, u(\mathbf{X}^{\mathrm{ref}}_s)) -
   v(\mathbf{X}^{\mathrm{ref}}_s)\bigr)\,ds +
   \int_{(0, t]} \bigl(g(\mathbf{X}^{\mathrm{ref}}_s) -
   c(\mathbf{X}^{\mathrm{ref}}_s) u(\mathbf{X}^{\mathrm{ref}}_s)\bigr)\,L(ds),$$
   along with pathwise continuity (`continuous_robinMartingaleProcess`), strong adaptedness
   (`stronglyAdapted_robinMartingaleProcess`), and time-zero vanishing.
2. **Stochastic-integral representation and local/true martingale theorems**:
   for `u ∈ ContDiffOn ℝ 2 W` with `closure D ⊆ W` solving
   $\mathcal{L}u + V(x, u, \nabla u) = f(x, u)$ on `closure D` and
   $\langle \gamma, \nabla u \rangle + c u = g$ on `frontier D` (with `γ, c, g` continuous on
   `frontier D`), establishes `robinMartingaleProcess_eq_ae_multiLocalItoIntegral`, the native
   local martingale property `locally_martingale_robinMartingaleProcess`, and the global
   `Martingale` property `martingale_robinMartingaleProcess` with zero expectation on bounded
   domains `Bornology.IsBounded D` (as well as unbounded-domain variants under
   `BrownianIntegrable`).
3. **Section 3, eqs. (3.10)--(3.12) Brownian-differential index erratum**:
   formalizes the source's $dB_i(t)$ column-summed expression (`paperEq310BrownianSum`) and
   constructs a 2D half-space counterexample with unit outward normal (`‖n x‖ = 1`) and active
   boundary local time (`erratum_eq310_brownian_index_counterexample`) showing
   `paperEq310BrownianSum` fails to match $M^u_t$ when `σ` is anisotropic.

## Main declarations

* `Papers.arxiv_2311_09456.robinMartingaleProcess`,
  `Papers.arxiv_2311_09456.robinMartingaleProcess_eq_ae_multiLocalItoIntegral`,
  `Papers.arxiv_2311_09456.locally_martingale_robinMartingaleProcess`,
  `Papers.arxiv_2311_09456.martingale_robinMartingaleProcess`,
  `Papers.arxiv_2311_09456.integral_robinMartingaleProcess_eq_zero`,
  `Papers.arxiv_2311_09456.martingale_robinMartingaleProcess_of_brownianIntegrable`,
  `Papers.arxiv_2311_09456.integral_robinMartingaleProcess_eq_zero_of_brownianIntegrable`.
* `Papers.arxiv_2311_09456.paperEq310BrownianSum`,
  `Papers.arxiv_2311_09456.paperEq312BrownianDiff`,
  `Papers.arxiv_2311_09456.erratum_eq310_brownian_index_counterexample`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.10)--(3.12): Robin BVP martingale $M^u_t$, stochastic integral representation
  against $dB_j(s)$, local/true martingale theorems, and eq. (3.10)/(3.12) index counterexample.

## Formalization Notes

* Section 3, eqs. (3.10)--(3.12) (`DeepMartDirichlet.tex`, lines 404--423, `arXiv:2311.09456v2`):
  the stochastic differential and Itô integral are written with $dB_i(t)$ (matching the row
  index of $\sigma_{ij}$) instead of $dB_j(t)$ (the column index of $\sigma_{ij}$ in
  $dX_i = \mu_i\,dt + \sum_j \sigma_{ij}\,dB_j$). For anisotropic diffusion matrices
  ($\sigma_{ij} \ne \sigma_{ji}$), summing $\sum_{i,j} \sigma_{ij} \partial_i u \, dB_i$ yields a
  process whose difference from $M^u_t$ has nonzero quadratic variation and fails to be a
  martingale, as proved in `erratum_eq310_brownian_index_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Bornology Filter InnerProductSpace Matrix _root_.MeasureTheory Metric
  PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Robin Martingale Process and Basic Properties -/

section RobinMartingaleDefs

variable {d : ℕ} {Ω : Type*}

/-- Robin boundary value problem martingale process $M^u_t$ along a reflected diffusion
`(Xref, L)` for PDE data `(V, f)` and Robin boundary data `(c, g)`:
$$M^u_t(\omega) = u(\mathbf{X}^{\mathrm{ref}}_t(\omega)) - u(\mathbf{X}^{\mathrm{ref}}_0(\omega)) -
\int_0^t \bigl(f(\mathbf{X}^{\mathrm{ref}}_s(\omega), u(\mathbf{X}^{\mathrm{ref}}_s(\omega))) -
v(\mathbf{X}^{\mathrm{ref}}_s(\omega))\bigr)\,ds +
\int_{(0, t]} \bigl(g(\mathbf{X}^{\mathrm{ref}}_s(\omega)) -
c(\mathbf{X}^{\mathrm{ref}}_s(\omega)) u(\mathbf{X}^{\mathrm{ref}}_s(\omega))\bigr)\,L(ds).$$ -/
def robinMartingaleProcess
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  u (Xref t ω) - u (Xref 0 ω) -
    (∫ s in (0 : ℝ)..(t : ℝ),
      (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
        potentialShorthand V u (Xref s.toNNReal ω))) +
    stieltjesProcessIntegral
      (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω

/-- Function-level unfolding of `robinMartingaleProcess`. -/
theorem robinMartingaleProcess_def
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) :
    robinMartingaleProcess V f c g u Xref L = fun (t : ℝ≥0) ω ↦
      u (Xref t ω) - u (Xref 0 ω) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
            potentialShorthand V u (Xref s.toNNReal ω))) +
        stieltjesProcessIntegral
          (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω := rfl

/-- Pointwise evaluation of `robinMartingaleProcess`. -/
@[simp, grind =]
theorem robinMartingaleProcess_apply
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    robinMartingaleProcess V f c g u Xref L t ω =
      u (Xref t ω) - u (Xref 0 ω) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
            potentialShorthand V u (Xref s.toNNReal ω))) +
        stieltjesProcessIntegral
          (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω := rfl

/-- At `t = 0`, `robinMartingaleProcess` vanishes identically. -/
theorem robinMartingaleProcess_zero
    (V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (c g : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (L : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    robinMartingaleProcess V f c g u Xref L 0 ω = 0 := by
  simp [robinMartingaleProcess_apply]

end RobinMartingaleDefs

/-! ### Section 2: Stochastic Integral Representation and Martingale Properties -/

section RobinMartingaleTheorems

private lemma continuous_extend_real_of_continuousOn_frontier {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ContinuousOn h (frontier D)) :
    ∃ h_ext : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h_ext ∧ EqOn h_ext h (frontier D) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hne : (frontier D).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨fun _ ↦ h x₀, continuous_const, fun x _ ↦ ?_⟩
      rw [Subsingleton.elim x x₀]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨fun _ ↦ 0, continuous_const, fun x hx ↦ by rw [hne] at hx; exact hx.elim⟩
  · have hvec : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun _ : Fin d ↦ h x)) (frontier D) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ hh)
    obtain ⟨γ_ext, hγ_cont, hγ_eq⟩ := continuous_extend_of_continuousOn_frontier hvec
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨fun x ↦ γ_ext x i₀,
      (continuous_apply i₀).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp hγ_cont),
      fun x hx ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₀) (hγ_eq hx)⟩

private lemma continuousOn_rhs_of_pde_on_closure {d : ℕ}
    {D W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 2 u W)
    (hμ : ContinuousOn μ (closure D)) (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x)) :
    ContinuousOn (fun x ↦ f x (u x) - potentialShorthand V u x) (closure D) := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) W :=
    hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgrad : ContinuousOn (gradient u) W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hu1.continuousOn
  have hhess (i j : Fin d) : ContinuousOn
      (fun x ↦ fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) W :=
    (((hu1.fderiv_of_isOpen hW (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply
      continuousOn_const).clm_apply continuousOn_const)
  have hgen : ContinuousOn (ellipticGenerator μ σ u) (closure D) := by
    rw [ellipticGenerator_def, ellipticGeneratorWithMatrix_def]
    refine (hμ.inner (hgrad.mono hDW)).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_))
    have hA : ContinuousOn (fun x ↦ diffusionMatrix (σ x) i j) (closure D) := by
      simp_rw [diffusionMatrix_apply]
      exact continuousOn_finsetSum _ fun k _ ↦ (hσ i k).mul (hσ j k)
    exact hA.mul ((hhess i j).mono hDW)
  exact hgen.congr fun x hx ↦ ((ellipticPDE_add_potential_iff_sub μ σ V f u x).mp (hpde x hx)).symm

private lemma riemannSum_tendsto_intervalIntegral_nnreal {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
      g ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), g s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn g (Icc (0 : ℝ) (t : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc
    (ε / ((t : ℝ) + 1)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep_nn : 0 ≤ (t : ℝ) / ((n : ℝ) + 1) := div_nonneg t.coe_nonneg hn1_pos.le
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1_pos]
    have h1 : (t : ℝ) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    nlinarith
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hpts_mono : Monotone pts := fun a b hab ↦
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) t.coe_nonneg) hn1_pos.le
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsn : pts (n + 1) = (t : ℝ) := by
    dsimp only [pts]; push_cast; field_simp [hn1_pos.ne']
  have hsum_int : (∫ s in (0 : ℝ)..(t : ℝ), g s) =
      ∑ k ∈ Finset.range (n + 1), ∫ s in pts k..pts (k + 1), g s := by
    rw [← hpts0, ← hptsn]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg.intervalIntegrable _ _)).symm
  have hsum_riem : ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), g (pts k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _s in pts k..pts (k + 1), g (pts k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1; dsimp only [pts]; push_cast; ring
  rw [Real.dist_eq, hsum_int, hsum_riem, ← Finset.sum_sub_distrib]
  have hterm_le (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |∫ s in pts k..pts (k + 1), (g (pts k) - g s)| ≤
        (ε / ((t : ℝ) + 1)) * (pts (k + 1) - pts k) := by
    have hk_le : k + 1 ≤ n + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hsub_lt : pts (k + 1) - pts k < δ := by
      have hdiff : pts (k + 1) - pts k = (t : ℝ) / ((n : ℝ) + 1) := by
        dsimp only [pts]; push_cast; ring
      rw [hdiff]; exact hstep_lt
    have hint_diff : (∫ s in pts k..pts (k + 1), g (pts k)) -
        (∫ s in pts k..pts (k + 1), g s) =
        ∫ s in pts k..pts (k + 1), (g (pts k) - g s) :=
      (intervalIntegral.integral_sub intervalIntegrable_const
        (hg.intervalIntegrable _ _)).symm
    have hle_ab : pts k ≤ pts (k + 1) := hpts_mono (Nat.le_succ k)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (C := ε / ((t : ℝ) + 1)) (f := fun s ↦ g (pts k) - g s) fun s hs ↦ by
        rw [Set.uIoc_of_le hle_ab] at hs
        have hpk_mem : pts k ∈ Icc (0 : ℝ) (t : ℝ) :=
          ⟨hpts0 ▸ hpts_mono (Nat.zero_le k),
           hptsn ▸ hpts_mono (Finset.mem_range.mp hk).le⟩
        have hs_mem : s ∈ Icc (0 : ℝ) (t : ℝ) :=
          ⟨(hpts0 ▸ hpts_mono (Nat.zero_le k)).trans hs.1.le,
           hs.2.trans (hptsn ▸ hpts_mono hk_le)⟩
        have hd_s : |pts k - s| < δ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
          linarith [hs.2]
        simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
          (hδ (pts k) hpk_mem s hs_mem hd_s).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ab)] using hb
  calc |∑ k ∈ Finset.range (n + 1), ((∫ s in pts k..pts (k + 1), g (pts k)) -
          ∫ s in pts k..pts (k + 1), g s)|
      ≤ ∑ k ∈ Finset.range (n + 1),
          |(∫ s in pts k..pts (k + 1), g (pts k)) - ∫ s in pts k..pts (k + 1), g s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (ε / ((t : ℝ) + 1)) * (pts (k + 1) - pts k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← intervalIntegral.integral_sub intervalIntegrable_const
          (hg.intervalIntegrable _ _)]
        exact hterm_le k hk
    _ = (ε / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), (pts (k + 1) - pts k) := by
        rw [Finset.mul_sum]
    _ = (ε / ((t : ℝ) + 1)) * (t : ℝ) := by
        rw [Finset.sum_range_sub pts (n + 1), hptsn, hpts0, sub_zero]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [t.coe_nonneg]

/-- **Robin BVP stochastic-integral identity**: for a reflected elliptic diffusion `(Xref, L)` on
`D` with outward normal `n` and conormal $\gamma = \frac{1}{2}(\sigma\sigma^{\top})\mathbf{n}$,
if $u \in C^2(W)$ on an open neighborhood $W \supseteq \overline{D}$ solves
$\mathcal{L}u + V(x, u, \nabla u) = f(x, u)$ on $\overline{D}$ and
$\langle \gamma, \nabla u \rangle + c u = g$ on $\partial D$ with $\gamma, c, g$ continuous on
$\partial D$, then `P`-almost surely simultaneously for all $t \ge 0$,
$$M^u_t = \sum_{j=0}^{d-1} \int_0^t \sum_{i=0}^{d-1} \partial_i u(\mathbf{X}^{\mathrm{ref}}_s)
\sigma_{ij}(\mathbf{X}^{\mathrm{ref}}_s)\,dB_j(s).$$ -/
theorem robinMartingaleProcess_eq_ae_multiLocalItoIntegral {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      robinMartingaleProcess V f c g u Xref L t ω =
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  have hito := ito_formula_reflected_diffusion_on_all_time hRef hγ hW hDW hu
  filter_upwards [hito] with ω hω t
  rw [robinMartingaleProcess_apply, hω t]
  have hint_eq :
      (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
            potentialShorthand V u (Xref s.toNNReal ω)) :=
    intervalIntegral.integral_congr fun s _ ↦
      (ellipticPDE_add_potential_iff_sub μ σ V f u (Xref s.toNNReal ω)).mp
        (hpde _ (hRef.skorohod.mem_closure s.toNNReal ω))
  have hlt_eq :
      stieltjesProcessIntegral (fun s ω' ↦
          ⟪conormalVector (fun y ↦ diffusionMatrix (σ y)) n (Xref s ω'),
            gradient u (Xref s ω')⟫_ℝ) L t ω =
        stieltjesProcessIntegral
          (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω :=
    hRef.skorohod.stieltjesProcessIntegral_congr_frontier
      (Y₁ := fun x ↦ ⟪conormalVector (fun y ↦ diffusionMatrix (σ y)) n x, gradient u x⟫_ℝ)
      (Y₂ := fun x ↦ g x - c x * u x)
      (fun x hx ↦ by
        have hr := hrobin x hx
        rw [robinBoundaryOp_apply] at hr
        linarith) t ω
  rw [hint_eq, hlt_eq]
  ring

/-- Sample-path continuity of `robinMartingaleProcess` when `u, c, g` and `f(·, u(·)) - v(·)` are
continuous on `closure D` (or `frontier D`). -/
theorem continuous_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hu : ContinuousOn u (closure D))
    (hrhs : ContinuousOn (fun x ↦ f x (u x) - potentialShorthand V u x) (closure D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D)) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ robinMartingaleProcess V f c g u Xref L t ω) := by
  obtain ⟨c_ext, hc_cont, hc_eq⟩ := continuous_extend_real_of_continuousOn_frontier hc
  obtain ⟨g_ext, hg_cont, hg_eq⟩ := continuous_extend_real_of_continuousOn_frontier hg
  obtain ⟨u_ext, hu_cont, hu_eq⟩ := continuous_extend_real_of_continuousOn_frontier
    (hu.mono frontier_subset_closure)
  have hu_path : Continuous (fun t : ℝ≥0 ↦ u (Xref t ω)) :=
    hu.comp_continuous (hSk.continuous_Xref ω) fun s ↦ hSk.mem_closure s ω
  have hrhs_real : Continuous (fun s : ℝ ↦
      f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
        potentialShorthand V u (Xref s.toNNReal ω)) :=
    hrhs.comp_continuous ((hSk.continuous_Xref ω).comp continuous_real_toNNReal)
      fun s ↦ hSk.mem_closure s.toNNReal ω
  have hint_c : Continuous (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
        potentialShorthand V u (Xref s.toNNReal ω))) :=
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hrhs_real.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hbd_y : Continuous (fun s : ℝ≥0 ↦
      g_ext (Xref s ω) - c_ext (Xref s ω) * u_ext (Xref s ω)) :=
    (hg_cont.comp (hSk.continuous_Xref ω)).sub
      ((hc_cont.comp (hSk.continuous_Xref ω)).mul (hu_cont.comp (hSk.continuous_Xref ω)))
  have hst_c : Continuous (fun t : ℝ≥0 ↦ stieltjesProcessIntegral
      (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω) := by
    refine (continuous_stieltjesProcessIntegral
      (Y := fun s ω' ↦ g_ext (Xref s ω') - c_ext (Xref s ω') * u_ext (Xref s ω')) (A := L)
      hbd_y (hSk.continuous_L ω) (hSk.locallyBoundedVariationOn_L ω)).congr fun t ↦ ?_
    exact hSk.stieltjesProcessIntegral_congr_frontier
      (Y₁ := fun x ↦ g_ext x - c_ext x * u_ext x) (Y₂ := fun x ↦ g x - c x * u x)
      (fun x hx ↦ by simp [hg_eq hx, hc_eq hx, hu_eq hx]) t ω
  rw [robinMartingaleProcess_def]
  exact ((hu_path.sub continuous_const).sub hint_c).add hst_c

/-- Strong adaptedness of `robinMartingaleProcess` to `ℱ` on the raw filtration without
right-continuity or null-completion hypotheses. -/
theorem stronglyAdapted_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hSk : IsSkorohodReflectionSolution ℱ D γ X Xref L)
    (hu : ContinuousOn u (closure D))
    (hrhs : ContinuousOn (fun x ↦ f x (u x) - potentialShorthand V u x) (closure D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D)) :
    StronglyAdapted ℱ (robinMartingaleProcess V f c g u Xref L) := fun t ↦ by
  let _ : MeasurableSpace Ω := ℱ t
  obtain ⟨c_ext, hc_cont, hc_eq⟩ := continuous_extend_real_of_continuousOn_frontier hc
  obtain ⟨g_ext, hg_cont, hg_eq⟩ := continuous_extend_real_of_continuousOn_frontier hg
  obtain ⟨u_ext, hu_cont, hu_eq⟩ := continuous_extend_real_of_continuousOn_frontier
    (hu.mono frontier_subset_closure)
  have hu_at (s : ℝ≥0) (hs : s ≤ t) : StronglyMeasurable[ℱ t] (fun ω ↦ u (Xref s ω)) := by
    have hsub : Measurable[ℱ t] (fun ω ↦ (⟨Xref s ω, hSk.mem_closure s ω⟩ : closure D)) :=
      (((hSk.stronglyAdapted_Xref s).mono (ℱ.mono hs)).measurable).codRestrict
        (fun ω ↦ hSk.mem_closure s ω)
    exact ((continuousOn_iff_continuous_domRestrict.mp hu).measurable.comp hsub).stronglyMeasurable
  have hr_at (s : ℝ≥0) (hs : s ≤ t) : StronglyMeasurable[ℱ t]
      (fun ω ↦ f (Xref s ω) (u (Xref s ω)) - potentialShorthand V u (Xref s ω)) := by
    have hsub : Measurable[ℱ t] (fun ω ↦ (⟨Xref s ω, hSk.mem_closure s ω⟩ : closure D)) :=
      (((hSk.stronglyAdapted_Xref s).mono (ℱ.mono hs)).measurable).codRestrict
        (fun ω ↦ hSk.mem_closure s ω)
    exact ((continuousOn_iff_continuous_domRestrict.mp hrhs).measurable.comp
      hsub).stronglyMeasurable
  have hint_sm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
      (f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
        potentialShorthand V u (Xref s.toNNReal ω))) := by
    let rsum (n : ℕ) (ω : Ω) : ℝ :=
      ((t : ℝ) / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1),
        (f (Xref (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω)
            (u (Xref (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω)) -
          potentialShorthand V u (Xref (((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal) ω))
    have hrsum_sm (n : ℕ) : StronglyMeasurable[ℱ t] (rsum n) := by
      refine stronglyMeasurable_const.mul
        (Finset.stronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k hk ↦ ?_)
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hs_le : ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by positivity)]
        have h1 : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk_le
        nlinarith [t.coe_nonneg]
      exact hr_at _ hs_le
    refine stronglyMeasurable_of_tendsto atTop hrsum_sm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hrhs_real : Continuous (fun s : ℝ ↦
        f (Xref s.toNNReal ω) (u (Xref s.toNNReal ω)) -
          potentialShorthand V u (Xref s.toNNReal ω)) :=
      hrhs.comp_continuous ((hSk.continuous_Xref ω).comp continuous_real_toNNReal)
        fun s ↦ hSk.mem_closure s.toNNReal ω
    exact riemannSum_tendsto_intervalIntegral_nnreal hrhs_real t
  have hst_sm : StronglyMeasurable[ℱ t] (fun ω ↦ stieltjesProcessIntegral
      (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω) := by
    let Y_ext : ℝ≥0 → Ω → ℝ := fun s ω ↦ g_ext (Xref s ω) - c_ext (Xref s ω) * u_ext (Xref s ω)
    have heq_st : (fun ω ↦ stieltjesProcessIntegral
        (fun s ω' ↦ g (Xref s ω') - c (Xref s ω') * u (Xref s ω')) L t ω) =
        fun ω ↦ stieltjesProcessIntegral Y_ext L t ω := funext fun ω ↦
      hSk.stieltjesProcessIntegral_congr_frontier
        (Y₁ := fun x ↦ g x - c x * u x) (Y₂ := fun x ↦ g_ext x - c_ext x * u_ext x)
        (fun x hx ↦ by simp [hg_eq hx, hc_eq hx, hu_eq hx]) t ω
    rw [heq_st]
    have hY_sa : StronglyAdapted ℱ Y_ext := fun s ↦ by
      let _ : MeasurableSpace Ω := ℱ s
      have hXs : Measurable[ℱ s] (Xref s) := (hSk.stronglyAdapted_Xref s).measurable
      exact ((hg_cont.measurable.comp hXs).sub
        ((hc_cont.measurable.comp hXs).mul (hu_cont.measurable.comp hXs))).stronglyMeasurable
    have hY_cont : ∀ ω, Continuous (fun s ↦ Y_ext s ω) := fun ω ↦
      (hg_cont.comp (hSk.continuous_Xref ω)).sub
        ((hc_cont.comp (hSk.continuous_Xref ω)).mul (hu_cont.comp (hSk.continuous_Xref ω)))
    exact hY_sa.stieltjesProcessIntegral hSk.stronglyAdapted_L hY_cont hSk.continuous_L t
  rw [robinMartingaleProcess_def]
  exact ((hu_at t le_rfl).sub (hu_at 0 zero_le)).sub hint_sm |>.add hst_sm

/-- **Local martingale property of `robinMartingaleProcess`**: on any raw filtration `ℱ` (without
right-continuity or null-completion hypotheses), for a reflected elliptic diffusion `(Xref, L)`
with continuous drift/volatility on `closure D` and continuous Robin data `(c, g)` on `frontier D`,
any $u \in C^2(W)$ ($W \supseteq \overline{D}$ open) solving the elliptic PDE on `closure D` and
the Robin boundary condition on `frontier D` defines a native `(ℱ, P)`-local martingale
`robinMartingaleProcess V f c g u Xref L`. -/
theorem locally_martingale_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hμ : ContinuousOn μ (closure D))
    (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (robinMartingaleProcess V f c g u Xref L) P := by
  have := hB.isProbabilityMeasure
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j
  have hHu_lbi (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hu j) := by
    classical
    have hterm (i : Fin d) : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j) := by
      let g_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ u z (e i)
      have hcont_W : ContinuousOn g_fun W :=
        ((hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).clm_apply
          continuousOn_const
      have hm_ind : Measurable (W.indicator g_fun) := by
        refine measurable_of_isOpen fun U hU ↦ ?_
        have hpre : W.indicator g_fun ⁻¹' U =
            (W ∩ g_fun ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Wᶜ else ∅) := by
          ext x; by_cases hx : x ∈ W <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
        rw [hpre]
        refine (hcont_W.isOpen_inter_preimage hW hU).measurableSet.union ?_
        split_ifs
        · exact hW.isClosed_compl.measurableSet
        · exact MeasurableSet.empty
      have hg_sa : StronglyAdapted ℱ (fun s ω' ↦ g_fun (Xref s ω')) := fun s ↦ by
        have heq : (fun ω' ↦ g_fun (Xref s ω')) = fun ω' ↦ W.indicator g_fun (Xref s ω') :=
          funext fun ω' ↦ (Set.indicator_of_mem (hDW (hRef.skorohod.mem_closure s ω')) g_fun).symm
        let _ : MeasurableSpace Ω := ℱ s
        change StronglyMeasurable (fun ω' ↦ g_fun (Xref s ω'))
        rw [heq]
        exact (hm_ind.comp (hRef.skorohod.stronglyAdapted_Xref s).measurable).stronglyMeasurable
      have hg_cont : ∀ ω', Continuous (fun s ↦ g_fun (Xref s ω')) := fun ω' ↦
        hcont_W.comp_continuous (hRef.skorohod.continuous_Xref ω')
          fun s ↦ hDW (hRef.skorohod.mem_closure s ω')
      exact (hRef.locallyBrownianIntegrable_diff i j).mul_continuous_adapted hg_sa hg_cont
    have hsum_fn : ∀ (S : Finset (Fin d)), LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ ∑ i ∈ S, fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        change LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ))
        have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = fun _ ω ↦ (0 : Ω → ℝ) ω := rfl
        rw [h0]
        exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := 0)).mpr
          stronglyMeasurable_const
      | insert a S' ha ih =>
        have hsum : (fun s ω' ↦ ∑ i ∈ insert a S',
            fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j) =
            fun s ω' ↦ fderiv ℝ u (Xref s ω') (e a) * σ (Xref s ω') a j +
              ∑ i ∈ S', fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j := by
          ext s ω'; exact Finset.sum_insert ha
        rw [hsum]
        exact (hterm a).add ih
    exact hsum_fn Finset.univ
  have hrhs_cont := continuousOn_rhs_of_pde_on_closure hW hDW hu hμ hσ hpde
  have hM_prog : IsStronglyProgressive ℱ (robinMartingaleProcess V f c g u Xref L) :=
    (stronglyAdapted_robinMartingaleProcess hRef.skorohod (hu.continuousOn.mono hDW) hrhs_cont
      hc hg).isStronglyProgressive_of_continuous
      (continuous_robinMartingaleProcess hRef.skorohod (hu.continuousOn.mono hDW) hrhs_cont hc hg)
  have hindist : multiLocalItoIntegral hB Hu ≡ᵐ[P] robinMartingaleProcess V f c g u Xref L :=
    (robinMartingaleProcess_eq_ae_multiLocalItoIntegral hRef hγ hW hDW hu hpde hrobin).mono
      fun _ hω t ↦ (hω t).symm
  exact hM_prog.locally_martingale_of_indist
    (hB.locally_martingale_multiLocalItoIntegral hRef.ae_continuous_B hHu_lbi) hindist

/-- **Unbounded-domain global Martingale theorem for the Robin BVP**: when each column diffusion
integrand `j ↦ ∑ i, ∂_i u(Xref_s) σ_{ij}(Xref_s)` belongs to `BrownianIntegrable ℱ P`,
`robinMartingaleProcess` is a true `(ℱ, P)`-martingale. -/
theorem martingale_robinMartingaleProcess_of_brownianIntegrable {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hμ : ContinuousOn μ (closure D))
    (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x)
    (hbi : ∀ j : Fin d, BrownianIntegrable ℱ P (fun s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j)) :
    Martingale (robinMartingaleProcess V f c g u Xref L) ℱ P := by
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j
  have hrhs_cont := continuousOn_rhs_of_pde_on_closure hW hDW hu hμ hσ hpde
  have hM_sa := stronglyAdapted_robinMartingaleProcess hRef.skorohod (hu.continuousOn.mono hDW)
    hrhs_cont hc hg
  have hrep := robinMartingaleProcess_eq_ae_multiLocalItoIntegral
    hRef hγ hW hDW hu hpde hrobin
  have hloc_eq := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hRef.ae_continuous_B hbi
  refine (hB.martingale_indepMultiIto hRef.ae_continuous_B hbi).congr hM_sa fun t ↦ ?_
  filter_upwards [hrep, hloc_eq] with ω h1 h2
  exact ((h1 t).trans (h2 t)).symm

/-- **Unbounded-domain zero expectation of the Robin martingale**: under the hypotheses of
`martingale_robinMartingaleProcess_of_brownianIntegrable`, $\mathbb{E}[M^u_t] = 0$ for every
$t \ge 0$. -/
theorem integral_robinMartingaleProcess_eq_zero_of_brownianIntegrable {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ]
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hμ : ContinuousOn μ (closure D))
    (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x)
    (hbi : ∀ j : Fin d, BrownianIntegrable ℱ P (fun s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j))
    (t : ℝ≥0) :
    ∫ ω, robinMartingaleProcess V f c g u Xref L t ω ∂P = 0 := by
  have hmart :=
    martingale_robinMartingaleProcess_of_brownianIntegrable hRef hμ hσ hγ hc hg hW hDW hu hpde
      hrobin hbi
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ, robinMartingaleProcess_zero, integral_zero] at hset
  exact hset.symm

/-- **Global Martingale theorem for the Robin BVP on bounded domains**: on any bounded domain
`D ⊆ ℝ^d` (`Bornology.IsBounded D`), for a reflected elliptic diffusion `(Xref, L)` with continuous
drift/volatility on `closure D` and continuous Robin data `(c, g)` on `frontier D`, any
$u \in C^2(W)$ ($W \supseteq \overline{D}$ open) solving the elliptic PDE on `closure D` and the
Robin boundary condition on `frontier D` makes `robinMartingaleProcess V f c g u Xref L` a true
`(ℱ, P)`-martingale. -/
theorem martingale_robinMartingaleProcess {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_bdd : Bornology.IsBounded D)
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hμ : ContinuousOn μ (closure D))
    (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x) :
    Martingale (robinMartingaleProcess V f c g u Xref L) ℱ P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  refine martingale_robinMartingaleProcess_of_brownianIntegrable hRef hμ hσ hγ hc hg hW hDW hu
    hpde hrobin fun j ↦ ?_
  let qj : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ i : Fin d, fderiv ℝ u z (EuclideanSpace.single i 1) * σ z i j
  have hqj_cont : ContinuousOn qj (closure D) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((((hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).clm_apply
        continuousOn_const).mono hDW).mul (hσ i j)
  obtain ⟨qext, hqext_eq⟩ := ContinuousMap.exists_restrict_eq isClosed_closure
    ⟨(closure D).domRestrict qj, continuousOn_iff_continuous_domRestrict.mp hqj_cont⟩
  have hqext_val : ∀ z ∈ closure D, qext z = qj z := fun z hz ↦
    DFunLike.congr_fun hqext_eq ⟨z, hz⟩
  obtain ⟨M, hM⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hqj_cont
  let Hj : ℝ≥0 → Ω → ℝ := fun s ω' ↦ qj (Xref s ω')
  have hHj_eq : Hj = fun s ω' ↦ qext (Xref s ω') := funext fun s ↦ funext fun ω' ↦
    (hqext_val (Xref s ω') (hRef.skorohod.mem_closure s ω')).symm
  have hHj_sa : StronglyAdapted ℱ Hj := fun s ↦ by
    let _ : MeasurableSpace Ω := ℱ s
    rw [hHj_eq]
    exact (qext.continuous.measurable.comp
      (hRef.skorohod.stronglyAdapted_Xref s).measurable).stronglyMeasurable
  have hHj_cont : ∀ ω', Continuous (fun s ↦ Hj s ω') := fun ω' ↦ by
    rw [hHj_eq]
    exact qext.continuous.comp (hRef.skorohod.continuous_Xref ω')
  exact brownianIntegrable_of_isStronglyPredictable_bdd
    (hHj_sa.isStronglyPredictable_of_continuous hHj_cont) M
    fun t ω' ↦ hM (Xref t ω') (hRef.skorohod.mem_closure t ω')

/-- **Zero expectation of the Robin martingale on bounded domains**: under the hypotheses of
`martingale_robinMartingaleProcess`, $\mathbb{E}[M^u_t] = 0$ for every $t \ge 0$. -/
theorem integral_robinMartingaleProcess_eq_zero {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [SigmaFiniteFiltration P ℱ]
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_bdd : Bornology.IsBounded D)
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {c g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L)
    (hμ : ContinuousOn μ (closure D))
    (hσ : ∀ i k, ContinuousOn (fun x ↦ σ x i k) (closure D))
    (hγ : ContinuousOn (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) (frontier D))
    (hc : ContinuousOn c (frontier D)) (hg : ContinuousOn g (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    (hpde : ∀ x ∈ closure D,
      ellipticGenerator μ σ u x + V x (u x) (gradient u x) = f x (u x))
    (hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n c u x = g x)
    (t : ℝ≥0) :
    ∫ ω, robinMartingaleProcess V f c g u Xref L t ω ∂P = 0 := by
  have hmart :=
    martingale_robinMartingaleProcess hD_bdd hRef hμ hσ hγ hc hg hW hDW hu hpde hrobin
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ, robinMartingaleProcess_zero, integral_zero] at hset
  exact hset.symm

end RobinMartingaleTheorems

/-! ### Section 3: Eq. (3.10)/(3.12) Brownian-Differential Index Erratum Counterexample -/

section Eq310IndexErratum

/-- Stochastic integral written with row-indexed Brownian differential $dB_i(s)$:
$\sum_{i=0}^{d-1} \int_0^t \bigl(\sum_{j=0}^{d-1} \sigma_{ij}(\mathbf{X}^{\mathrm{ref}}_s)
\partial_i u(\mathbf{X}^{\mathrm{ref}}_s)\bigr)\,dB_i(s)$. -/
def paperEq310BrownianSum {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  multiLocalItoIntegral hB
    (fun i s ω' ↦ ∑ j : Fin d,
      σ (Xref s ω') i j * fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1)) t ω

/-- Process-level unfolding of `paperEq310BrownianSum`. -/
theorem paperEq310BrownianSum_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    paperEq310BrownianSum hB σ u Xref =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ ∑ j : Fin d,
          σ (Xref s ω') i j * fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1)) := rfl

/-- Pointwise evaluation of `paperEq310BrownianSum`. -/
@[simp, grind =]
theorem paperEq310BrownianSum_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    paperEq310BrownianSum hB σ u Xref t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ ∑ j : Fin d,
          σ (Xref s ω') i j * fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1)) t ω := rfl

/-- Difference between the true Robin martingale stochastic integral (integrated against $dB_j$)
and `paperEq310BrownianSum` (integrated against $dB_i$). -/
def paperEq312BrownianDiff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  multiLocalItoIntegral hB
    (fun j s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω -
    paperEq310BrownianSum hB σ u Xref t ω

/-- **Reflected Wiener counterexample to row-indexed Brownian differentials $dB_i(t)$**: on
$D = \{x \in \mathbb{R}^2 : x_0 > 0\}$ with unit outward normal $n(x) = -e_0$ ($\|n(x)\| = 1$),
canonical 2D Wiener space, $\mu = 0$, constant anisotropic volatility
$\sigma = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ (so
$A = \sigma\sigma^{\top} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and
$\gamma = \frac{1}{2} A n = (-1, -\frac{1}{2})^{\top}$), local time
$L_t = \frac{1}{2}\,\mathrm{halfSpaceLocalTime}_t$, and harmonic linear solution
$u(x) = x_0 - 2 x_1$ solving $\mathcal{L}u = 0$ on $\overline{D}$ and
$\langle \gamma, \nabla u \rangle = 0$ on $\partial D$, the true Robin martingale $M^u_t$ is a
global martingale with $\mathbb{E}[M^u_t] = 0$, whereas the discrepancy between $M^u_t$ and
`paperEq310BrownianSum` has strictly positive second moment $\mathbb{E}[(M^u_1 -
\mathrm{paperEq310BrownianSum}_1)^2] = 2 > 0$. -/
theorem erratum_eq310_brownian_index_counterexample :
    let d := 2
    let P := piGluedWienerMeasure (Fin d)
    let B := piGluedWienerProcess (Fin d)
    let ℱ := Filtration.natural (fun u ω (i : Fin d) ↦ B i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let hB := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
    let D := halfSpaceDomain d
    let n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ -EuclideanSpace.single 0 (1 : ℝ)
    let σ₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j : Fin d ↦
      if i = 0 then (1 : ℝ) else if j = 1 then (1 : ℝ) else (0 : ℝ)
    let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ σ₀
    let X := constCoeffDiffusion B 0 0 σ₀
    let L : ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ (1 / 2 : ℝ) * halfSpaceLocalTime X t ω
    let Xref : ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ X t ω + L t ω • WithLp.toLp 2 (fun i : Fin d ↦
        if i = 0 then (1 : ℝ) else 1 / 2)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x 0 - 2 * x 1
    (∀ x, ‖n x‖ = 1) ∧
      IsReflectedEllipticItoDiffusion hB D (fun _ ↦ 0) σ
        (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L ∧
      (∀ x ∈ closure D, ellipticGenerator (fun _ ↦ 0) σ u x = 0) ∧
      (∀ x ∈ frontier D,
        robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n 0 u x = 0) ∧
      Martingale (robinMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 u Xref L) ℱ P ∧
      (∀ t : ℝ≥0,
        ∫ ω, robinMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 u Xref L t ω ∂P = 0) ∧
      (∫ ω, (robinMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 u Xref L 1 ω -
        paperEq310BrownianSum hB σ u Xref 1 ω) ^ 2 ∂P = 2) := by
  intro d P B ℱ hB D n σ₀ σ X L Xref u
  have hP : IsProbabilityMeasure P := inferInstance
  have hn_unit : ∀ x, ‖n x‖ = 1 := fun x ↦ by
    dsimp only [n]
    rw [norm_neg, PiLp.norm_single, norm_one]
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := fun k ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω k)
  have hdiff := isEllipticItoDiffusion_constCoeff d 0 0 σ₀
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ by
    have hc : Continuous (fun t ↦ fun i : Fin d ↦ X t ω i) := continuous_pi fun i ↦ by
      simp_rw [X, constCoeffDiffusion_apply]
      exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
        (continuous_finsetSum Finset.univ fun k _ ↦
          continuous_const.mul (continuous_gluedWienerProcess (ω k)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hc
  have hX0 : ∀ ω, 0 ≤ X 0 ω 0 := fun ω ↦ by
    have hB0 (k : Fin d) : B k 0 ω = 0 := by simp [B, piGluedWienerProcess_apply]
    simp [X, constCoeffDiffusion_apply, hB0]
  have hSk0 := isSkorohodReflectionSolution_halfSpace d ℱ hdiff.stronglyAdapted_X hX_cont hX0
  have hconorm_eq : conormalVector (fun y ↦ diffusionMatrix (σ y)) n =
      fun _ ↦ WithLp.toLp 2 (fun i : Fin d ↦
        if i = 0 then -(1 : ℝ) else -(1 / 2 : ℝ)) := by
    ext x i
    fin_cases i <;> simp [conormalVector_apply, diffusionMatrix_apply, σ, σ₀, n]; norm_num
  have hL0_bv (ω) (t : ℝ≥0) : BoundedVariationOn (fun s ↦ halfSpaceLocalTime X s ω) (Icc 0 t) := by
    simpa only [Set.univ_inter] using
      hSk0.locallyBoundedVariationOn_L ω 0 t (mem_univ _) (mem_univ _)
  have hL_cont : ∀ ω, Continuous (fun t ↦ L t ω) := fun ω ↦
    continuous_const.mul (hSk0.continuous_L ω)
  have hL_mono : ∀ ω, Monotone (fun t ↦ L t ω) := fun ω a b hab ↦
    mul_le_mul_of_nonneg_left (hSk0.monotone_L ω hab) (by norm_num)
  have hL_zero : ∀ ω, L 0 ω = 0 := fun ω ↦ by
    change (1 / 2 : ℝ) * halfSpaceLocalTime X 0 ω = 0
    rw [hSk0.L_zero ω, mul_zero]
  have hL_bv (ω) (t : ℝ≥0) : BoundedVariationOn (fun s ↦ L s ω) (Icc 0 t) := by
    have hm : MonotoneOn (fun s ↦ L s ω) (Icc 0 t) := (hL_mono ω).monotoneOn (Icc 0 t)
    refine hm.boundedVariationOn (C := |L t ω|) fun s hs ↦ abs_le.mpr ?_
    have h0 : 0 ≤ L s ω := (hL_zero ω) ▸ hL_mono ω hs.1
    have ht : L s ω ≤ L t ω := hL_mono ω hs.2
    exact ⟨by linarith [abs_nonneg (L t ω)], ht.trans (le_abs_self _)⟩
  have hSk : IsSkorohodReflectionSolution ℱ D
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L := by
    refine ⟨?_, ?_, ?_, ?_, hL_cont, hL_mono, hL_zero, ?_, ?_⟩
    · intro t ω
      rw [closure_halfSpaceDomain]
      change 0 ≤ Xref t ω 0
      have h0 : Xref t ω 0 = halfSpaceReflectedProcess X t ω 0 := by
        simp only [Xref, halfSpaceReflectedProcess_def, L, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ↓reduceIte, PiLp.single_apply, mul_one]
      rw [h0]
      have hmem := hSk0.mem_closure t ω
      rwa [closure_halfSpaceDomain] at hmem
    · intro t
      let _ : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ)) := ℱ t
      have hL_sa : StronglyMeasurable (L t) :=
        stronglyMeasurable_const.mul (hSk0.stronglyAdapted_L t)
      exact (hdiff.stronglyAdapted_X t).add (hL_sa.smul_const _)
    · intro t
      let _ : MeasurableSpace (Fin d → ℕ → C(unitInterval, ℝ)) := ℱ t
      exact stronglyMeasurable_const.mul (hSk0.stronglyAdapted_L t)
    · intro ω
      exact (hX_cont ω).add ((hL_cont ω).smul continuous_const)
    · intro t ω
      have hfront_eq : ∀ (s : ℝ≥0) (ω'),
          (Xref s ω' ∈ frontier D) ↔ (halfSpaceReflectedProcess X s ω' ∈ frontier D) := by
        intro s ω'
        simp only [D, frontier_halfSpaceDomain, Set.mem_ofPred_eq]
        have h0 : Xref s ω' 0 = halfSpaceReflectedProcess X s ω' 0 := by
          simp only [Xref, halfSpaceReflectedProcess_def, L, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, ↓reduceIte, PiLp.single_apply, mul_one]
        rw [h0]
      have hcongr : (fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ)) (Xref s ω')) =
          fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ))
            (halfSpaceReflectedProcess X s ω') := by
        ext s ω'
        by_cases hs : Xref s ω' ∈ frontier D
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((hfront_eq s ω').mp hs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt (hfront_eq s ω').mpr hs)]
      have hL_smul : L = stieltjesProcessIntegral (fun _ _ ↦ (1 / 2 : ℝ))
          (halfSpaceLocalTime X) := funext fun s ↦ funext fun ω' ↦ by
        rw [stieltjesProcessIntegral_const_left _ (hSk0.continuous_L ω').continuousOn
          (hL0_bv ω' s), hSk0.L_zero ω', sub_zero]
      rw [hcongr]
      conv_lhs => rw [hL_smul]
      rw [stieltjesProcessIntegral_assoc
        (fun s ω' ↦ (frontier D).indicator (fun _ ↦ (1 : ℝ)) (halfSpaceReflectedProcess X s ω'))
        (fun _ _ ↦ (1 / 2 : ℝ)) (halfSpaceLocalTime X)
        continuousOn_const (hSk0.continuous_L ω).continuousOn (hL0_bv ω t)]
      have hmul_eq : (fun s (ω' : Fin d → ℕ → C(unitInterval, ℝ)) ↦
          (frontier D).indicator (fun _ ↦ (1 : ℝ)) (halfSpaceReflectedProcess X s ω') *
            (1 / 2 : ℝ)) =
          fun s ω' ↦ (1 / 2 : ℝ) *
            (frontier D).indicator (fun _ ↦ (1 : ℝ)) (halfSpaceReflectedProcess X s ω') := by
        ext; ring
      rw [hmul_eq, stieltjesProcessIntegral_const_mul_left, hSk0.localTime_on_frontier t ω]
    · intro t ω i
      rw [hconorm_eq]
      have hconst : stieltjesProcessIntegral (fun _ _ ↦
          (WithLp.toLp 2 (fun j : Fin d ↦
            if j = 0 then -(1 : ℝ) else -(1 / 2 : ℝ))) i) L t ω =
          (if i = 0 then -(1 : ℝ) else -(1 / 2 : ℝ)) * (L t ω - L 0 ω) :=
        stieltjesProcessIntegral_const_left _ (hL_cont ω).continuousOn (hL_bv ω t)
      rw [hconst, hL_zero ω, sub_zero]
      change Xref t ω i = X t ω i - (if i = 0 then -(1 : ℝ) else -(1 / 2 : ℝ)) * L t ω
      dsimp only [d] at i ⊢
      fin_cases i <;> simp [Xref]; ring
  have hRef : IsReflectedEllipticItoDiffusion hB D (fun _ ↦ 0) σ
      (conormalVector (fun y ↦ diffusionMatrix (σ y)) n) X Xref L := by
    refine ⟨hSk, hcB,
      fun i T ↦ .of_forall fun _ ↦ integrableOn_const (hs := measure_Ioc_lt_top.ne),
      fun i k ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
      fun t i ↦ ?_⟩
    filter_upwards [hdiff.eq_ae t i] with ω hω
    exact hω
  have hu_cd : ContDiff ℝ 2 u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d)).contDiff)
  have hfd_u (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      fderiv ℝ u x (EuclideanSpace.single i 1) = if i = 0 then (1 : ℝ) else -2 := by
    have hproj (k : Fin d) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y k)
        (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have hu_hd : HasFDerivAt u
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) -
          (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d))) x :=
      (hproj 0).sub ((hproj 1).const_mul 2)
    rw [hu_hd.fderiv]
    fin_cases i <;> simp
  have hgrad_u (x : EuclideanSpace ℝ (Fin d)) :
      gradient u x = WithLp.toLp 2 (fun i : Fin d ↦ if i = 0 then (1 : ℝ) else -2) := by
    ext i
    calc (gradient u x).ofLp i
        = ⟪gradient u x, EuclideanSpace.single i 1⟫_ℝ := by
          rw [PiLp.inner_apply]
          simp [PiLp.single_apply]
      _ = fderiv ℝ u x (EuclideanSpace.single i 1) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
      _ = if i = 0 then (1 : ℝ) else -2 := hfd_u x i
  have hpde : ∀ x ∈ closure D, ellipticGenerator (fun _ ↦ 0) σ u x = 0 := fun x _ ↦ by
    have hfd2 : fderiv ℝ (fderiv ℝ u) x = 0 := by
      have hfd_const : fderiv ℝ u = fun _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) -
            (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin d)) := funext fun y ↦ by
        have hproj (k : Fin d) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
            (EuclideanSpace.proj (𝕜 := ℝ) k) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
        exact ((hproj 0).sub ((hproj 1).const_mul 2)).fderiv
      rw [hfd_const, fderiv_const_apply]
    rw [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, hfd2]
    simp
  have hrobin : ∀ x ∈ frontier D,
      robinBoundaryOp (fun y ↦ diffusionMatrix (σ y)) n 0 u x = 0 := fun x _ ↦ by
    rw [robinBoundaryOp_apply, hconorm_eq, hgrad_u x, PiLp.inner_apply]
    dsimp only [d]
    simp [Fin.sum_univ_two]
  have hbi : ∀ j : Fin d, BrownianIntegrable ℱ P (fun s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) := fun j ↦ by
    have heq : (fun s ω' ↦ ∑ i : Fin d,
        fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) =
        fun _ _ ↦ ∑ i : Fin d, (if i = 0 then (1 : ℝ) else -2) * σ₀ i j := by
      ext s ω'; simp_rw [hfd_u]; rfl
    rw [heq]
    exact (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩
  have hmart := martingale_robinMartingaleProcess_of_brownianIntegrable
    (V := fun _ _ _ ↦ 0) (f := fun _ _ ↦ 0) (c := 0) (g := 0) hRef
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    isOpen_univ (subset_univ _) hu_cd.contDiffOn
    (fun x hx ↦ by rw [hpde x hx]; simp) hrobin hbi
  have hint0 := integral_robinMartingaleProcess_eq_zero_of_brownianIntegrable
    (V := fun _ _ _ ↦ 0) (f := fun _ _ ↦ 0) (c := 0) (g := 0) hRef
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    isOpen_univ (subset_univ _) hu_cd.contDiffOn
    (fun x hx ↦ by rw [hpde x hx]; simp) hrobin hbi
  have hrep := robinMartingaleProcess_eq_ae_multiLocalItoIntegral (V := fun _ _ _ ↦ 0)
    (f := fun _ _ ↦ 0) (c := 0) (g := 0) hRef
    (fun _ _ ↦ continuousAt_const.continuousWithinAt)
    isOpen_univ (subset_univ _) hu_cd.contDiffOn
    (fun x hx ↦ by rw [hpde x hx]; simp) hrobin
  let H_true : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun j _ _ ↦
    if j = 0 then (1 : ℝ) else -1
  let H_paper : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun i _ _ ↦
    if i = 0 then (2 : ℝ) else -2
  let H_diff : Fin d → ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ := fun k _ _ ↦
    if k = 0 then (-1 : ℝ) else 1
  have hH_true_eq : (fun j s ω' ↦ ∑ i : Fin d,
      fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) = H_true := by
    ext j s ω'
    simp_rw [hfd_u]
    dsimp only [d] at j ⊢
    fin_cases j <;> simp [Fin.sum_univ_two, H_true, σ, σ₀]; norm_num
  have hH_paper_eq : (fun i s ω' ↦ ∑ j : Fin d,
      σ (Xref s ω') i j * fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1)) = H_paper := by
    ext i s ω'
    simp_rw [hfd_u]
    dsimp only [d] at i ⊢
    fin_cases i <;> simp [H_paper, σ, σ₀]
  have hH_diff_bi (k : Fin d) : BrownianIntegrable ℱ P (H_diff k) :=
    (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const _⟩
  have hdiff_ae : ∀ᵐ ω ∂P,
      robinMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 u Xref L 1 ω -
        paperEq310BrownianSum hB σ u Xref 1 ω =
      indepMultiIto hB H_diff 1 ω := by
    have h1 := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB
      (fun j ↦ (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩ :
          ∀ j, BrownianIntegrable ℱ P (H_true j))).ae_eq_eval 1
    have h2 := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB
      (fun i ↦ (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩ :
          ∀ i, BrownianIntegrable ℱ P (H_paper i))).ae_eq_eval 1
    have hconst_bi (c : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ c) :=
      (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩
    have hcmul (k : Fin d) (c : ℝ) :
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ c) 1 =ᵐ[P]
          fun ω ↦ c * (hB.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ 1) 1 ω := by
      have h := ((hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
        (hcB k) (hconst_bi 1) c).ae_eq_eval 1
      have hfn : (fun (_ : ℝ≥0) (_ : Fin d → ℕ → C(unitInterval, ℝ)) ↦ c * (1 : ℝ)) =
          fun _ _ ↦ c := by ext; simp
      rwa [hfn] at h
    filter_upwards [hrep, h1, h2, hcmul 0 (-1), hcmul 0 2, hcmul 1 (-1), hcmul 1 (-2)] with
      ω hω h1ω h2ω hm1ω hm2ω hm3ω hm4ω
    rw [hω 1, paperEq310BrownianSum, hH_true_eq, hH_paper_eq, h1ω, h2ω]
    simp only [indepMultiIto_apply]
    have hsum2 : ∀ g : Fin d → ℝ, ∑ k : Fin d, g k = g 0 + g 1 := by
      intro g; dsimp only [d] at g; exact Fin.sum_univ_two g
    rw [hsum2, hsum2, hsum2]
    dsimp only [H_true, H_paper, H_diff]
    simp only [↓reduceIte, one_ne_zero]
    linear_combination -hm1ω - hm2ω + hm3ω - hm4ω
  have hsq_eq : (∫ ω, (robinMartingaleProcess (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 u Xref L 1 ω -
      paperEq310BrownianSum hB σ u Xref 1 ω) ^ 2 ∂P) = 2 := by
    have hvol : nnvolume.real (Ioc (0 : ℝ≥0) 1) = 1 := by
      have h := intervalIntegral_toNNReal_eq_nnvolume (f := fun _ ↦ (1 : ℝ)) 1
      simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const, sub_zero,
        NNReal.coe_one] at h
      rw [Measure.real_def, Measure.restrict_apply_univ] at h
      exact h.symm
    rw [integral_congr_ae (hdiff_ae.mono fun ω hω ↦ by rw [hω]),
      hB.integral_sq_indepMultiIto hcB hH_diff_bi 1]
    dsimp only [d]
    simp [multiItoQuadVar_apply, itoQuadVar_apply, H_diff, hvol]
  exact ⟨hn_unit, hRef, hpde, hrobin, hmart, hint0, hsq_eq⟩

end Eq310IndexErratum

end Papers.arxiv_2311_09456

end
