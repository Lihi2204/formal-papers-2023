module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Symmetric-Factor Gaussian Sampling and Autoregressive pCN Chains

Gaussian prior sampling by symmetric-factor pushforward `Lᵀ W ~ N(0, C)` for `C = Lᵀ L`,
autoregressive preconditioned Crank–Nicolson (pCN) Markov chains, exact inductive `N(0, C)` law
preservation, step-size mean-square outer-product and Euclidean trace identities, small-step
quadratic asymptotic, lag-1 cross-covariance, and pointwise Gaussian detailed balance cancelling the
prior density from the Metropolis–Hastings acceptance ratio.

## Main declarations

* `Papers.arxiv_2303_16988.stdGaussian_map_transpose_toEuclideanLin`,
  `Papers.arxiv_2303_16988.stdGaussian_map_eq_multivariateGaussian_of_eq_transpose_mul`,
  `Papers.arxiv_2303_16988.hasLaw_transpose_toEuclideanLin_stdGaussian`,
  `Papers.arxiv_2303_16988.hasLaw_multivariateGaussian_of_eq_transpose_mul`.
* `Papers.arxiv_2303_16988.pcnLinearStep` (`_def`, `_apply`),
  `Papers.arxiv_2303_16988.pcnChainSeq` (`_zero`, `_succ`),
  `Papers.arxiv_2303_16988.hasLaw_pcnLinearStep`,
  `Papers.arxiv_2303_16988.hasLaw_pcnChainSeq_of_step_indep`,
  `Papers.arxiv_2303_16988.hasLaw_pcnChainSeq`,
  `Papers.arxiv_2303_16988.hasLaw_pcnChainSeq_of_pos_of_lt_one`.
* `Papers.arxiv_2303_16988.pcnLinearStep_diff_outer_expectation`,
  `Papers.arxiv_2303_16988.pcnLinearStep_norm_sub_sq_eq_trace_outer`,
  `Papers.arxiv_2303_16988.pcnLinearStep_norm_sub_sq_expectation`,
  `Papers.arxiv_2303_16988.tendsto_pcnStepScale_div_sq`,
  `Papers.arxiv_2303_16988.pcnLinearStep_cross_covariance`,
  `Papers.arxiv_2303_16988.pcnGaussianDetailedBalance`,
  `Papers.arxiv_2303_16988.pcnHastingsRatio_eq_exp_sub`,
  `Papers.arxiv_2303_16988.mhAcceptProb_pcn_eq_gibbsAcceptProb`.

## Source correspondence

* Section 3.2 (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 293–323):
  * Symmetric-factor Gaussian draw `X = Lᵀ W`: `stdGaussian_map_transpose_toEuclideanLin`,
    `hasLaw_transpose_toEuclideanLin_stdGaussian`.
  * Autoregressive pCN sequence `X^j = √(1 - h^2) X^{j-1} + h Lᵀ W` and inductive `N(0, C)` law:
    `pcnLinearStep`, `pcnChainSeq`, `hasLaw_pcnLinearStep`, `hasLaw_pcnChainSeq_of_step_indep`,
    `hasLaw_pcnChainSeq`.
  * Step-size mean-square trace identity, small-`h` limit, and lag-1 cross-covariance:
    `pcnLinearStep_diff_outer_expectation`, `pcnLinearStep_norm_sub_sq_eq_trace_outer`,
    `pcnLinearStep_norm_sub_sq_expectation`, `tendsto_pcnStepScale_div_sq`,
    `pcnLinearStep_cross_covariance`.
  * Pointwise pCN detailed balance and Metropolis–Hastings ratio `exp(Φ(x) - Φ(y))`:
    `pcnGaussianDetailedBalance`, `pcnHastingsRatio_eq_exp_sub`,
    `mhAcceptProb_pcn_eq_gibbsAcceptProb`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Real MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_16988

private lemma compProd_map_id_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {F : α × β → α}
    (hF : Measurable F) :
    μ ⊗ₘ Kernel.map (Kernel.id ×ₖ Kernel.const α ν) F =
      (μ.prod ν).map (fun p ↦ (p.1, F p)) := by
  have hT : Measurable (fun p : α × β ↦ (p.1, F p)) := measurable_fst.prodMk hF
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hT hs, Measure.prod_apply (hT hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left,
    Measure.map_apply (hF.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
  rfl

private lemma bind_eq_map_of_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {F : α × β → α}
    (hF : Measurable F) :
    μ.bind (Kernel.map (Kernel.id ×ₖ Kernel.const α ν) F) = (μ.prod ν).map F := by
  rw [← Measure.snd_compProd, compProd_map_id_const μ ν hF, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk hF)]
  congr 1

/-- Pushing the standard Gaussian on $\mathbb{R}^n$ forward along $w \mapsto L^\top w$ yields the
centered multivariate Gaussian with covariance $L^\top L$. -/
theorem stdGaussian_map_transpose_toEuclideanLin {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map L.transpose.toEuclideanLin =
      multivariateGaussian 0 (L.transpose * L) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one L.transpose 0
  simpa only [multivariateGaussian_zero_one, add_zero, map_zero, mul_one,
    Matrix.transpose_transpose] using h

/-- Pushing the standard Gaussian forward along $L^\top$ yields `multivariateGaussian 0 C`
whenever $C = L^\top L$. -/
theorem stdGaussian_map_eq_multivariateGaussian_of_eq_transpose_mul {n : ℕ}
    {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map L.transpose.toEuclideanLin =
      multivariateGaussian 0 C := by
  rw [hC, stdGaussian_map_transpose_toEuclideanLin]

/-- Random-variable form of symmetric-factor Gaussian sampling: if $W \sim \mathcal{N}(0, I_n)$,
then $L^\top W \sim \mathcal{N}(0, L^\top L)$. -/
theorem hasLaw_transpose_toEuclideanLin_stdGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → EuclideanSpace ℝ (Fin n)} (L : Matrix (Fin n) (Fin n) ℝ)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ L.transpose.toEuclideanLin (W ω))
      (multivariateGaussian 0 (L.transpose * L)) P := by
  have hm : Measurable (L.transpose.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    L.transpose.toEuclideanLin.toContinuousLinearMap.measurable
  exact (HasLaw.mk hm.aemeasurable (stdGaussian_map_transpose_toEuclideanLin L)).fun_comp hW

/-- Random-variable form of symmetric-factor Gaussian sampling for an explicit covariance
matrix $C = L^\top L$. -/
theorem hasLaw_multivariateGaussian_of_eq_transpose_mul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {W : Ω → EuclideanSpace ℝ (Fin n)}
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ L.transpose.toEuclideanLin (W ω)) (multivariateGaussian 0 C) P := by
  rw [hC]
  exact hasLaw_transpose_toEuclideanLin_stdGaussian L hW

/-- Single autoregressive preconditioned Crank–Nicolson linear step
$(x, w) \mapsto \sqrt{1 - h^2}\,x + h\,L^\top w$. -/
def pcnLinearStep {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  √(1 - h ^ 2) • x + h • L.transpose.toEuclideanLin w

/-- Definitional unfolding of `pcnLinearStep`. -/
theorem pcnLinearStep_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    pcnLinearStep L h =
      fun x w ↦ √(1 - h ^ 2) • x + h • L.transpose.toEuclideanLin w := by rfl

@[simp, grind =]
theorem pcnLinearStep_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    pcnLinearStep L h x w = √(1 - h ^ 2) • x + h • L.transpose.toEuclideanLin w := by rfl

/-- Identification of `pcnLinearStep` with the centered `ProbabilityTheory.pcnProposalMap`
evaluated on $(x, L^\top w)$. -/
theorem pcnLinearStep_eq_pcnProposalMap {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x w : EuclideanSpace ℝ (Fin n)) :
    pcnLinearStep L h x w = pcnProposalMap h 0 x (L.transpose.toEuclideanLin w) := by
  rw [pcnProposalMap_zero_mean, pcnLinearStep_apply]

/-- Joint continuity of `pcnLinearStep`. -/
@[fun_prop]
theorem continuous_pcnLinearStep {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pcnLinearStep L h p.1 p.2) := by
  have hL : Continuous (L.transpose.toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    L.transpose.toEuclideanLin.toContinuousLinearMap.continuous
  simp_rw [pcnLinearStep_apply]
  fun_prop

/-- Joint measurability of `pcnLinearStep`. -/
@[fun_prop]
theorem measurable_pcnLinearStep {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pcnLinearStep L h p.1 p.2) :=
  (continuous_pcnLinearStep L h).measurable

/-- Autoregressive pCN sample sequence initialized at $x_0$ and driven by innovation sequence
`wSeq`: $x_0$ at index $0$ and `pcnLinearStep L h x_j (wSeq j)` at index $j + 1$. -/
def pcnChainSeq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | j + 1 => pcnLinearStep L h (pcnChainSeq L h x₀ wSeq j) (wSeq j)

@[simp, grind =]
theorem pcnChainSeq_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    pcnChainSeq L h x₀ wSeq 0 = x₀ := by rfl

@[simp, grind =]
theorem pcnChainSeq_succ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wSeq : ℕ → EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    pcnChainSeq L h x₀ wSeq (j + 1) =
      pcnLinearStep L h (pcnChainSeq L h x₀ wSeq j) (wSeq j) := by rfl

private lemma posSemidef_of_eq_transpose_mul {n : ℕ} {C L : Matrix (Fin n) (Fin n) ℝ}
    (hC : C = L.transpose * L) : C.PosSemidef := by
  rw [hC, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self L

/-- Single-step Gaussian law invariance of `pcnLinearStep`: if $h \in [-1, 1]$, $C = L^\top L$,
and $X_{\mathrm{prev}} \sim \mathcal{N}(0, C)$ is independent of $W \sim \mathcal{N}(0, I_n)$,
then `pcnLinearStep L h XPrev W` has law $\mathcal{N}(0, C)$. -/
theorem hasLaw_pcnLinearStep {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    {XPrev W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw XPrev (multivariateGaussian 0 C) P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : XPrev ⟂ᵢ[P] W) :
    HasLaw (fun ω ↦ pcnLinearStep L h (XPrev ω) (W ω)) (multivariateGaussian 0 C) P := by
  have := hX.isProbabilityMeasure
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 C
  have hinv : (pcnProposalKernel μ₀ h 0).Invariant μ₀ :=
    (isReversible_pcnProposalKernel_zero integral_id_multivariateGaussian (abs_le.mpr hh)).invariant
  have hξ_law : HasLaw (fun ω ↦ L.transpose.toEuclideanLin (W ω)) μ₀ P :=
    hasLaw_multivariateGaussian_of_eq_transpose_mul hC hW
  have hind_ξ : XPrev ⟂ᵢ[P] (fun ω ↦ L.transpose.toEuclideanLin (W ω)) :=
    hind.comp measurable_id L.transpose.toEuclideanLin.toContinuousLinearMap.measurable
  have hpair : HasLaw (fun ω ↦ (XPrev ω, L.transpose.toEuclideanLin (W ω))) (μ₀.prod μ₀) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hξ_law).mp hind_ξ
  have hbind : (μ₀.prod μ₀).map (fun p ↦ pcnProposalMap h 0 p.1 p.2) = μ₀ := by
    rw [← bind_eq_map_of_compProd μ₀ μ₀ (measurable_pcnProposalMap h 0), ← pcnProposalKernel_def,
      hinv.def]
  have hstep_law : HasLaw (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      pcnProposalMap h 0 p.1 p.2) μ₀ (μ₀.prod μ₀) :=
    ⟨(measurable_pcnProposalMap h 0).aemeasurable, hbind⟩
  simpa only [pcnLinearStep_eq_pcnProposalMap] using hstep_law.fun_comp hpair

/-- Stepwise inductive Gaussian law preservation of `pcnChainSeq`: if $X_0 \sim \mathcal{N}(0, C)$
and at each step $W_j \sim \mathcal{N}(0, I_n)$ is independent of the current iterate $X_j$, then
every iterate $X_j$ has law $\mathcal{N}(0, C)$. -/
theorem hasLaw_pcnChainSeq_of_step_indep {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 C) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : ∀ j, (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j) ⟂ᵢ[P] W j) (j : ℕ) :
    HasLaw (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j)
      (multivariateGaussian 0 C) P := by
  induction j with
  | zero => simpa only [pcnChainSeq_zero] using hX₀
  | succ j ih =>
    simpa only [pcnChainSeq_succ] using hasLaw_pcnLinearStep hC hh ih (hW j) (hind j)

private def prefixFinset (j : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.range j).map ⟨Option.some, Option.some_injective ℕ⟩)

private lemma none_mem_prefixFinset (j : ℕ) : none ∈ prefixFinset j :=
  Finset.mem_insert_self _ _

private lemma some_mem_prefixFinset_iff {k j : ℕ} :
    some k ∈ prefixFinset j ↔ k < j := by simp [prefixFinset]

private def pcnChainFromFinset {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    (j : ℕ) → (prefixFinset j → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)
  | 0, f => f ⟨none, none_mem_prefixFinset 0⟩
  | j + 1, f =>
    pcnLinearStep L h
      (pcnChainFromFinset L h j (fun u ↦
        f ⟨u.1, by
          rcases u with ⟨_ | m, hm⟩
          · exact none_mem_prefixFinset (j + 1)
          · exact some_mem_prefixFinset_iff.mpr
              (Nat.lt_succ_of_lt (some_mem_prefixFinset_iff.mp hm))⟩))
      (f ⟨some j, some_mem_prefixFinset_iff.mpr (Nat.lt_succ_self j)⟩)

private lemma measurable_pcnChainFromFinset {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    ∀ j : ℕ, Measurable (pcnChainFromFinset L h j)
  | 0 => measurable_pi_apply _
  | j + 1 => by
    have hm_proj : Measurable (fun (f : prefixFinset (j + 1) → EuclideanSpace ℝ (Fin n))
        (u : prefixFinset j) ↦ f ⟨u.1, by
          rcases u with ⟨_ | m, hm⟩
          · exact none_mem_prefixFinset (j + 1)
          · exact some_mem_prefixFinset_iff.mpr
              (Nat.lt_succ_of_lt (some_mem_prefixFinset_iff.mp hm))⟩) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.1, by
        rcases u with ⟨_ | m, hm⟩
        · exact none_mem_prefixFinset (j + 1)
        · exact some_mem_prefixFinset_iff.mpr
            (Nat.lt_succ_of_lt (some_mem_prefixFinset_iff.mp hm))⟩ : prefixFinset (j + 1))
    have hm_sub : Measurable (fun f : prefixFinset (j + 1) → EuclideanSpace ℝ (Fin n) ↦
        pcnChainFromFinset L h j (fun u ↦ f ⟨u.1, by
          rcases u with ⟨_ | m, hm⟩
          · exact none_mem_prefixFinset (j + 1)
          · exact some_mem_prefixFinset_iff.mpr
              (Nat.lt_succ_of_lt (some_mem_prefixFinset_iff.mp hm))⟩)) :=
      (measurable_pcnChainFromFinset L h j).comp hm_proj
    have hm_last : Measurable (fun f : prefixFinset (j + 1) → EuclideanSpace ℝ (Fin n) ↦
        f ⟨some j, some_mem_prefixFinset_iff.mpr (Nat.lt_succ_self j)⟩) :=
      measurable_pi_apply (⟨some j, some_mem_prefixFinset_iff.mpr (Nat.lt_succ_self j)⟩ :
        prefixFinset (j + 1))
    exact (measurable_pcnLinearStep L h).comp (hm_sub.prodMk hm_last)

private lemma pcnChainFromFinset_eq_pcnChainSeq {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (wSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∀ j : ℕ, pcnChainFromFinset L h j (fun u ↦ Option.elim u.1 x₀ wSeq) =
      pcnChainSeq L h x₀ wSeq j
  | 0 => rfl
  | j + 1 => by
    simp only [pcnChainFromFinset, pcnChainSeq_succ, Option.elim_some]
    rw [pcnChainFromFinset_eq_pcnChainSeq L h x₀ wSeq j]

private lemma indepFun_pcnChainSeq_step_of_iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (L : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : AEMeasurable X₀ P) (hW : ∀ j, AEMeasurable (W j) P)
    (hind : iIndepFun (fun i : Option ℕ ↦ Option.elim i X₀ W) P) (j : ℕ) :
    (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j) ⟂ᵢ[P] W j := by
  let S : Finset (Option ℕ) := prefixFinset j
  let T : Finset (Option ℕ) := {some j}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right, some_mem_prefixFinset_iff]
    exact Nat.lt_irrefl j
  have hmeas_all : ∀ i : Option ℕ, AEMeasurable (Option.elim i X₀ W) P := by
    rintro (_ | k)
    · exact hX₀
    · exact hW k
  have hind_ST := hind.indepFun_finset₀ S T hdisj hmeas_all
  have hcomp := hind_ST.comp (measurable_pcnChainFromFinset L h j)
    (measurable_pi_apply (⟨some j, Finset.mem_singleton_self _⟩ : T))
  have hfun : (pcnChainFromFinset L h j ∘ fun a (i : S) ↦ Option.elim i.1 X₀ W a) =
      fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j := by
    funext ω
    have heq : (fun u : S ↦ Option.elim u.1 X₀ W ω) =
        fun u : S ↦ Option.elim u.1 (X₀ ω) (fun k ↦ W k ω) := by
      funext u; cases u.1 <;> rfl
    change pcnChainFromFinset L h j (fun u : S ↦ Option.elim u.1 X₀ W ω) = _
    rw [heq]
    exact pcnChainFromFinset_eq_pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j
  have hrhs : ((fun g : T → EuclideanSpace ℝ (Fin n) ↦
      g ⟨some j, Finset.mem_singleton_self _⟩) ∘ fun a (i : T) ↦ Option.elim i.1 X₀ W a) = W j :=
    rfl
  simpa only [hfun, hrhs] using hcomp

/-- Full mutual-independence Gaussian law preservation of `pcnChainSeq` by induction: if
$X_0 \sim \mathcal{N}(0, C)$ and $(W_j)_{j \ge 0}$ are i.i.d. $\mathcal{N}(0, I_n)$ mutually
independent of $X_0$, then for every $h \in [-1, 1]$ and $j \in \mathbb{N}$, the iterate $X^j$
has law $\mathcal{N}(0, C)$ with mean $0$ and covariance matrix $C$. -/
theorem hasLaw_pcnChainSeq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 C) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : iIndepFun (fun i : Option ℕ ↦ Option.elim i X₀ W) P) (j : ℕ) :
    HasLaw (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j)
      (multivariateGaussian 0 C) P ∧
    ∫ ω, pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j ∂P = 0 ∧
    TauCeti.covMatrix (P.map (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j)) = C := by
  have hstep : ∀ m, (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) m) ⟂ᵢ[P] W m := fun m ↦
    indepFun_pcnChainSeq_step_of_iIndepFun L h hX₀.aemeasurable
      (fun m ↦ (hW m).aemeasurable) hind m
  have hlaw := hasLaw_pcnChainSeq_of_step_indep hC hh hX₀ hW hstep j
  have hPSD : C.PosSemidef := posSemidef_of_eq_transpose_mul hC
  refine ⟨hlaw, TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw, ?_⟩
  rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hPSD]

/-- Specialization of `hasLaw_pcnChainSeq` to open step-size interval $0 < h < 1$. -/
theorem hasLaw_pcnChainSeq_of_pos_of_lt_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {X₀ : Ω → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : HasLaw X₀ (multivariateGaussian 0 C) P)
    (hW : ∀ j, HasLaw (W j) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : iIndepFun (fun i : Option ℕ ↦ Option.elim i X₀ W) P) (j : ℕ) :
    HasLaw (fun ω ↦ pcnChainSeq L h (X₀ ω) (fun k ↦ W k ω) j)
      (multivariateGaussian 0 C) P :=
  (hasLaw_pcnChainSeq hC ⟨by linarith, hh1.le⟩ hX₀ hW hind j).1

private lemma coord_memLp_two_of_hasLaw_multivariateGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 C) P)
    (a : Fin n) : MemLp (fun ω ↦ X ω a) 2 P := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian 0 C) := IsGaussian.memLp_two_id
  have hproj : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) 2 (multivariateGaussian 0 C) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hid.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj a)
  exact hX.memLp_comp hproj

private lemma integral_coord_eq_zero_of_hasLaw_multivariateGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin n) (Fin n) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 C) P)
    (a : Fin n) : ∫ ω, X ω a ∂P = 0 := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x a)
      (multivariateGaussian 0 C) := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
  simpa only [Function.comp_def, TauCeti.Probability.integral_eval_multivariateGaussian,
    PiLp.zero_apply] using hX.integral_comp hmeas

private lemma integral_coord_mul_of_hasLaw_multivariateGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin n) (Fin n) ℝ} (hPSD : C.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 C) P)
    (a b : Fin n) : ∫ ω, X ω a * X ω b ∂P = C a b := by
  have := hX.isProbabilityMeasure
  have ha : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.aemeasurable
  have hb : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x b) (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.aemeasurable
  have hcov := hX.covariance_fun_comp ha hb
  rw [covariance_eval_multivariateGaussian hPSD a b, covariance] at hcov
  simpa only [Function.comp_def,
    integral_coord_eq_zero_of_hasLaw_multivariateGaussian hX a,
    integral_coord_eq_zero_of_hasLaw_multivariateGaussian hX b, sub_zero] using hcov

private lemma integral_indep_coord_mul_eq_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {C : Matrix (Fin n) (Fin n) ℝ}
    {X Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 C) P)
    (hY : HasLaw Y (multivariateGaussian 0 C) P)
    (hind : X ⟂ᵢ[P] Y) (a b : Fin n) :
    ∫ ω, X ω a * Y ω b ∂P = 0 := by
  have := hX.isProbabilityMeasure
  have ha : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable
  have hb : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable
  have hcov0 := (hind.comp ha hb).covariance_eq_zero
    (coord_memLp_two_of_hasLaw_multivariateGaussian hX a)
    (coord_memLp_two_of_hasLaw_multivariateGaussian hY b)
  rw [covariance] at hcov0
  simpa only [Function.comp_def,
    integral_coord_eq_zero_of_hasLaw_multivariateGaussian hX a,
    integral_coord_eq_zero_of_hasLaw_multivariateGaussian hY b, sub_zero] using hcov0

/-- Expected outer-product matrix of a pCN step increment: for $h \in [-1, 1]$, $C = L^\top L$,
$X_{\mathrm{prev}} \sim \mathcal{N}(0, C)$ independent of $W \sim \mathcal{N}(0, I_n)$, and
$X_{\mathrm{next}} = \mathrm{pcnLinearStep}(L, h, X_{\mathrm{prev}}, W)$,
$\mathbb{E}[(X_{\mathrm{next}} - X_{\mathrm{prev}})(X_{\mathrm{next}} - X_{\mathrm{prev}})^\top]
= 2\,(1 - \sqrt{1 - h^2})\,C$. -/
theorem pcnLinearStep_diff_outer_expectation {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    {XPrev W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw XPrev (multivariateGaussian 0 C) P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : XPrev ⟂ᵢ[P] W) :
    (Matrix.of fun a b ↦
      ∫ ω, (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
        (pcnLinearStep L h (XPrev ω) (W ω) b - XPrev ω b) ∂P) =
      (2 * (1 - √(1 - h ^ 2))) • C := by
  have hPSD : C.PosSemidef := posSemidef_of_eq_transpose_mul hC
  let ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L.transpose.toEuclideanLin (W ω)
  have hξ : HasLaw ξ (multivariateGaussian 0 C) P :=
    hasLaw_multivariateGaussian_of_eq_transpose_mul hC hW
  have hind_ξ : XPrev ⟂ᵢ[P] ξ :=
    hind.comp measurable_id L.transpose.toEuclideanLin.toContinuousLinearMap.measurable
  have hsq : h ^ 2 ≤ 1 := by
    have hp := pow_le_pow_left₀ (abs_nonneg h) (abs_le.mpr hh) 2
    rwa [sq_abs, one_pow] at hp
  set c : ℝ := √(1 - h ^ 2)
  have hc_sq : c ^ 2 + h ^ 2 = 1 := by
    dsimp [c]; rw [Real.sq_sqrt (sub_nonneg.mpr hsq)]; ring
  have hentry : ∀ a b : Fin n,
      (∫ ω, (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
        (pcnLinearStep L h (XPrev ω) (W ω) b - XPrev ω b) ∂P) =
        2 * (1 - c) * C a b := fun a b ↦ by
    have hXa := coord_memLp_two_of_hasLaw_multivariateGaussian hX a
    have hXb := coord_memLp_two_of_hasLaw_multivariateGaussian hX b
    have hξa := coord_memLp_two_of_hasLaw_multivariateGaussian hξ a
    have hξb := coord_memLp_two_of_hasLaw_multivariateGaussian hξ b
    let f1 : Ω → ℝ := fun ω ↦ (c - 1) ^ 2 * (XPrev ω a * XPrev ω b)
    let f2 : Ω → ℝ := fun ω ↦ (c - 1) * h * (XPrev ω a * ξ ω b)
    let f3 : Ω → ℝ := fun ω ↦ h * (c - 1) * (ξ ω a * XPrev ω b)
    let f4 : Ω → ℝ := fun ω ↦ h ^ 2 * (ξ ω a * ξ ω b)
    have hint1 : Integrable f1 P := (hXa.integrable_mul hXb).const_mul _
    have hint2 : Integrable f2 P := (hXa.integrable_mul hξb).const_mul _
    have hint3 : Integrable f3 P := (hξa.integrable_mul hXb).const_mul _
    have hint4 : Integrable f4 P := (hξa.integrable_mul hξb).const_mul _
    have hcongr : (fun ω ↦ (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
        (pcnLinearStep L h (XPrev ω) (W ω) b - XPrev ω b)) =
        fun ω ↦ (f1 ω + f2 ω) + (f3 ω + f4 ω) := by
      funext ω
      change ((c * XPrev ω a + h * ξ ω a) - XPrev ω a) *
        ((c * XPrev ω b + h * ξ ω b) - XPrev ω b) = _
      dsimp only [f1, f2, f3, f4]
      ring
    have hid1 : ∫ ω, f1 ω ∂P = (c - 1) ^ 2 * C a b := by
      dsimp only [f1]; rw [integral_const_mul,
        integral_coord_mul_of_hasLaw_multivariateGaussian hPSD hX a b]
    have hid2 : ∫ ω, f2 ω ∂P = 0 := by
      dsimp only [f2]; rw [integral_const_mul,
        integral_indep_coord_mul_eq_zero hX hξ hind_ξ a b, mul_zero]
    have hid3 : ∫ ω, f3 ω ∂P = 0 := by
      dsimp only [f3]; rw [integral_const_mul,
        integral_indep_coord_mul_eq_zero hξ hX hind_ξ.symm a b, mul_zero]
    have hid4 : ∫ ω, f4 ω ∂P = h ^ 2 * C a b := by
      dsimp only [f4]; rw [integral_const_mul,
        integral_coord_mul_of_hasLaw_multivariateGaussian hPSD hξ a b]
    have h12 : ∫ ω, (f1 ω + f2 ω) ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P :=
      integral_add hint1 hint2
    have h34 : ∫ ω, (f3 ω + f4 ω) ∂P = ∫ ω, f3 ω ∂P + ∫ ω, f4 ω ∂P :=
      integral_add hint3 hint4
    have h1234 : ∫ ω, (f1 ω + f2 ω) + (f3 ω + f4 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω) ∂P + ∫ ω, (f3 ω + f4 ω) ∂P :=
      integral_add (hint1.add hint2) (hint3.add hint4)
    rw [hcongr, h1234, h12, h34, hid1, hid2, hid3, hid4]
    linear_combination C a b * hc_sq
  ext a b
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact hentry a b

/-- Trace representation of the expected squared Euclidean pCN step norm:
$\mathbb{E}\|X_{\mathrm{next}} - X_{\mathrm{prev}}\|^2 =
\mathrm{trace}\bigl(\mathbb{E}[(X_{\mathrm{next}} - X_{\mathrm{prev}})
(X_{\mathrm{next}} - X_{\mathrm{prev}})^\top]\bigr)$. -/
theorem pcnLinearStep_norm_sub_sq_eq_trace_outer {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L) (h : ℝ)
    {XPrev W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw XPrev (multivariateGaussian 0 C) P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    ∫ ω, ‖pcnLinearStep L h (XPrev ω) (W ω) - XPrev ω‖ ^ 2 ∂P =
      (Matrix.of fun a b ↦
        ∫ ω, (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
          (pcnLinearStep L h (XPrev ω) (W ω) b - XPrev ω b) ∂P).trace := by
  let ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L.transpose.toEuclideanLin (W ω)
  have hξ : HasLaw ξ (multivariateGaussian 0 C) P :=
    hasLaw_multivariateGaussian_of_eq_transpose_mul hC hW
  have hnorm : ∀ ω, ‖pcnLinearStep L h (XPrev ω) (W ω) - XPrev ω‖ ^ 2 =
      ∑ a : Fin n, (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
        (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [PiLp.sub_apply, sq]
  have hint_diag : ∀ a : Fin n, Integrable (fun ω ↦
      (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) *
        (pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a)) P := fun a ↦ by
    have hXa := coord_memLp_two_of_hasLaw_multivariateGaussian hX a
    have hξa := coord_memLp_two_of_hasLaw_multivariateGaussian hξ a
    have hdiff : MemLp (fun ω ↦ pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) 2 P := by
      have heq : (fun ω ↦ pcnLinearStep L h (XPrev ω) (W ω) a - XPrev ω a) =
          fun ω ↦ (√(1 - h ^ 2) * XPrev ω a + h * ξ ω a) - XPrev ω a := rfl
      rw [heq]
      exact ((hXa.const_mul _).add (hξa.const_mul _)).sub hXa
    exact hdiff.integrable_mul hdiff
  simp_rw [hnorm]
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_diag a]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]

/-- Closed-form expected squared Euclidean pCN step norm: for $h \in [-1, 1]$, $C = L^\top L$,
and $X_{\mathrm{prev}} \sim \mathcal{N}(0, C)$ independent of $W \sim \mathcal{N}(0, I_n)$,
$\mathbb{E}\|X_{\mathrm{next}} - X_{\mathrm{prev}}\|^2 = 2\,(1 - \sqrt{1 - h^2})\,
\mathrm{trace}(C)$. -/
theorem pcnLinearStep_norm_sub_sq_expectation {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L)
    {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    {XPrev W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw XPrev (multivariateGaussian 0 C) P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : XPrev ⟂ᵢ[P] W) :
    ∫ ω, ‖pcnLinearStep L h (XPrev ω) (W ω) - XPrev ω‖ ^ 2 ∂P =
      2 * (1 - √(1 - h ^ 2)) * C.trace := by
  rw [pcnLinearStep_norm_sub_sq_eq_trace_outer hC h hX hW,
    pcnLinearStep_diff_outer_expectation hC hh hX hW hind, Matrix.trace_smul, smul_eq_mul]

/-- Small-step asymptotic of the pCN step-size scale factor:
$\lim_{h \to 0,\,h \neq 0} \frac{2\,(1 - \sqrt{1 - h^2})}{h^2} = 1$. -/
theorem tendsto_pcnStepScale_div_sq :
    Tendsto (fun h : ℝ ↦ (2 * (1 - √(1 - h ^ 2))) / h ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
  let g : ℝ → ℝ := fun h ↦ 2 / (1 + √(1 - h ^ 2))
  have hg_cont : ContinuousAt g 0 := by
    have hdenom : (1 : ℝ) + √(1 - (0 : ℝ) ^ 2) ≠ 0 := by norm_num
    exact continuousAt_const.div
      (continuousAt_const.add
        (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_id.pow 2)))) hdenom
  have hg0 : g 0 = 1 := by norm_num [g]
  have htend : Tendsto g (nhdsWithin 0 {0}ᶜ) (𝓝 1) :=
    hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hmem : Ioo (-1 : ℝ) 1 \ {0} ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by norm_num) (by norm_num)) {0}
  filter_upwards [hmem] with h ⟨hh_Ioo, hh_ne⟩
  have hh0 : h ≠ 0 := Set.mem_singleton_iff.not.mp hh_ne
  have hsq_lt : h ^ 2 < 1 := by
    have hp := pow_lt_pow_left₀ (abs_lt.mpr hh_Ioo) (abs_nonneg h) two_ne_zero
    rwa [sq_abs, one_pow] at hp
  have hpos : 0 < 1 + √(1 - h ^ 2) := by positivity
  have hnum : (1 - √(1 - h ^ 2)) * (1 + √(1 - h ^ 2)) = h ^ 2 := by
    calc (1 - √(1 - h ^ 2)) * (1 + √(1 - h ^ 2))
        = 1 - (√(1 - h ^ 2)) ^ 2 := by ring
      _ = h ^ 2 := by rw [Real.sq_sqrt (sub_nonneg.mpr hsq_lt.le)]; ring
  dsimp [g]
  rw [div_eq_div_iff hpos.ne' (pow_ne_zero 2 hh0)]
  linear_combination -2 * hnum

/-- Lag-1 cross-covariance matrix of a pCN transition: for $C = L^\top L$ and
$X_{\mathrm{prev}} \sim \mathcal{N}(0, C)$ independent of $W \sim \mathcal{N}(0, I_n)$,
$\mathbb{E}[X_{\mathrm{prev}}\,X_{\mathrm{next}}^\top] = \sqrt{1 - h^2}\,C$. -/
theorem pcnLinearStep_cross_covariance {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C L : Matrix (Fin n) (Fin n) ℝ} (hC : C = L.transpose * L) (h : ℝ)
    {XPrev W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw XPrev (multivariateGaussian 0 C) P)
    (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hind : XPrev ⟂ᵢ[P] W) :
    (Matrix.of fun a b ↦ ∫ ω, XPrev ω a * pcnLinearStep L h (XPrev ω) (W ω) b ∂P) =
      √(1 - h ^ 2) • C := by
  have hPSD : C.PosSemidef := posSemidef_of_eq_transpose_mul hC
  let ξ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ L.transpose.toEuclideanLin (W ω)
  have hξ : HasLaw ξ (multivariateGaussian 0 C) P :=
    hasLaw_multivariateGaussian_of_eq_transpose_mul hC hW
  have hind_ξ : XPrev ⟂ᵢ[P] ξ :=
    hind.comp measurable_id L.transpose.toEuclideanLin.toContinuousLinearMap.measurable
  have hentry : ∀ a b : Fin n,
      (∫ ω, XPrev ω a * pcnLinearStep L h (XPrev ω) (W ω) b ∂P) =
        √(1 - h ^ 2) * C a b := fun a b ↦ by
    have hXa := coord_memLp_two_of_hasLaw_multivariateGaussian hX a
    have hXb := coord_memLp_two_of_hasLaw_multivariateGaussian hX b
    have hξb := coord_memLp_two_of_hasLaw_multivariateGaussian hξ b
    let f1 : Ω → ℝ := fun ω ↦ √(1 - h ^ 2) * (XPrev ω a * XPrev ω b)
    let f2 : Ω → ℝ := fun ω ↦ h * (XPrev ω a * ξ ω b)
    have hint1 : Integrable f1 P := (hXa.integrable_mul hXb).const_mul _
    have hint2 : Integrable f2 P := (hXa.integrable_mul hξb).const_mul _
    have hexp : (fun ω ↦ XPrev ω a * pcnLinearStep L h (XPrev ω) (W ω) b) =
        fun ω ↦ f1 ω + f2 ω := by
      funext ω
      change XPrev ω a * (√(1 - h ^ 2) * XPrev ω b + h * ξ ω b) = _
      dsimp only [f1, f2]
      ring
    rw [hexp, integral_add hint1 hint2]
    dsimp only [f1, f2]
    rw [integral_const_mul, integral_const_mul,
      integral_coord_mul_of_hasLaw_multivariateGaussian hPSD hX a b,
      integral_indep_coord_mul_eq_zero hX hξ hind_ξ a b]
    ring
  ext a b
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact hentry a b

private lemma smul_matrix_inv {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {r : ℝ} (hr : r ≠ 0) : (r • C)⁻¹ = r⁻¹ • C⁻¹ := by
  have hdetC : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hr, Matrix.mul_nonsing_inv C hdetC, one_smul]

private lemma mul_pcnGaussianPDF_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {h : ℝ} (hh0 : 0 < h) (u v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 C u *
      TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • u) (h ^ 2 • C) v =
      ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (h ^ 2 • C).det ^ (-(1 : ℝ) / 2))) *
        Real.exp ((-⟪u, C⁻¹.toEuclideanLin u⟫ -
          (h ^ 2)⁻¹ * ⟪v - √(1 - h ^ 2) • u,
            C⁻¹.toEuclideanLin (v - √(1 - h ^ 2) • u)⟫) / 2) := by
  have hinv : (h ^ 2 • C)⁻¹ = (h ^ 2)⁻¹ • C⁻¹ := smul_matrix_inv hC (pow_ne_zero 2 hh0.ne')
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hinv, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  set K := (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
    ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (h ^ 2 • C).det ^ (-(1 : ℝ) / 2))
  calc ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪u, C⁻¹.toEuclideanLin u⟫ / 2)) *
      ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * (h ^ 2 • C).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-((h ^ 2)⁻¹ * ⟪v - √(1 - h ^ 2) • u,
          C⁻¹.toEuclideanLin (v - √(1 - h ^ 2) • u)⟫) / 2))
      = K * (Real.exp (-⟪u, C⁻¹.toEuclideanLin u⟫ / 2) *
          Real.exp (-((h ^ 2)⁻¹ * ⟪v - √(1 - h ^ 2) • u,
            C⁻¹.toEuclideanLin (v - √(1 - h ^ 2) • u)⟫) / 2)) := by dsimp [K]; ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Pointwise detailed balance of the Gaussian prior density $\mathcal{N}(0, C)$ and the pCN
proposal transition density $q(x, y) = \mathcal{N}\bigl(y \mid \sqrt{1 - h^2}\,x,\,h^2 C\bigr)$
for positive-definite $C$ and $0 < h < 1$. -/
theorem pcnGaussianDetailedBalance {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 C y *
        TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • y) (h ^ 2 • C) x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 C x *
        TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • x) (h ^ 2 • C) y := by
  have hh_sq_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 hh0.ne'
  have hc_sq : (√(1 - h ^ 2)) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have hinner_symm : ⟪x, C⁻¹.toEuclideanLin y⟫ = ⟪y, C⁻¹.toEuclideanLin x⟫ := by
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian.inv) x y
    rw [real_inner_comm] at hsym
    exact hsym.symm
  rw [mul_pcnGaussianPDF_eq hC hh0 y x, mul_pcnGaussianPDF_eq hC hh0 x y]
  congr 2
  set c := √(1 - h ^ 2)
  have hquad1 : ⟪x - c • y, C⁻¹.toEuclideanLin (x - c • y)⟫ =
      ⟪x, C⁻¹.toEuclideanLin x⟫ - 2 * c * ⟪x, C⁻¹.toEuclideanLin y⟫ +
        c ^ 2 * ⟪y, C⁻¹.toEuclideanLin y⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hinner_symm]
    ring
  have hquad2 : ⟪y - c • x, C⁻¹.toEuclideanLin (y - c • x)⟫ =
      ⟪y, C⁻¹.toEuclideanLin y⟫ - 2 * c * ⟪x, C⁻¹.toEuclideanLin y⟫ +
        c ^ 2 * ⟪x, C⁻¹.toEuclideanLin x⟫ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hinner_symm]
    ring
  rw [hquad1, hquad2, hc_sq]
  field_simp [hh_sq_ne]
  ring

/-- Cancellation of the Gaussian prior and proposal densities in the pCN Hastings ratio: for
$\pi(x) = e^{-\Phi(x)}\,\mathcal{N}(x \mid 0, C)$ and
$q(x, y) = \mathcal{N}(y \mid \sqrt{1 - h^2}\,x, h^2 C)$ with $C$ positive definite and
$0 < h < 1$, $(\pi(y)\,q(y, x)) / (\pi(x)\,q(x, y)) = \exp(\Phi(x) - \Phi(y))$. -/
theorem pcnHastingsRatio_eq_exp_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    let pi := fun z ↦ Real.exp (-Φ z) * TauCeti.Probability.multivariateGaussianPDFReal 0 C z
    let q := fun u v ↦
      TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • u) (h ^ 2 • C) v
    (pi y * q y x) / (pi x * q x y) = Real.exp (Φ x - Φ y) := by
  intro pi q
  have hp_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 C x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hC.det_pos 0 x
  have hq_pos : 0 < q x y :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (hC.smul (sq_pos_of_pos hh0)).det_pos (√(1 - h ^ 2) • x) y
  have hprod_ne : TauCeti.Probability.multivariateGaussianPDFReal 0 C x * q x y ≠ 0 :=
    (mul_pos hp_pos hq_pos).ne'
  dsimp only [pi]
  rw [mul_assoc (Real.exp (-Φ y)), pcnGaussianDetailedBalance hC hh0 hh1 x y,
    mul_assoc (Real.exp (-Φ x)), mul_div_mul_right _ _ hprod_ne, ← Real.exp_sub]
  congr 1
  ring

/-- Pointwise identification of the Metropolis–Hastings acceptance probability for the Gaussian
pCN proposal with `ProbabilityTheory.gibbsAcceptProb Φ`. -/
theorem mhAcceptProb_pcn_eq_gibbsAcceptProb {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosDef) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    let pi := fun z ↦ Real.exp (-Φ z) * TauCeti.Probability.multivariateGaussianPDFReal 0 C z
    let q := fun u v ↦
      TauCeti.Probability.multivariateGaussianPDFReal (√(1 - h ^ 2) • u) (h ^ 2 • C) v
    mhAcceptProb (fun z ↦ ENNReal.ofReal (pi z)) (fun u v ↦ ENNReal.ofReal (q u v)) x y =
      gibbsAcceptProb Φ x y := by
  intro pi q
  have hp_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 C x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hC.det_pos 0 x
  have hq_pos : 0 < q x y :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos
      (hC.smul (sq_pos_of_pos hh0)).det_pos (√(1 - h ^ 2) • x) y
  have hpi_x_pos : 0 < pi x := mul_pos (Real.exp_pos _) hp_pos
  have hpi_y_nn : 0 ≤ pi y := mul_nonneg (Real.exp_nonneg _)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 C y)
  have hden_pos : 0 < pi x * q x y := mul_pos hpi_x_pos hq_pos
  have hmul_ne : ENNReal.ofReal (pi x) * ENNReal.ofReal (q x y) ≠ 0 := by
    rw [← ENNReal.ofReal_mul hpi_x_pos.le]
    exact (ENNReal.ofReal_pos.mpr hden_pos).ne'
  rw [mhAcceptProb_of_mul_ne_zero hmul_ne, ← ENNReal.ofReal_mul hpi_y_nn,
    ← ENNReal.ofReal_mul hpi_x_pos.le, ← ENNReal.ofReal_div_of_pos hden_pos,
    pcnHastingsRatio_eq_exp_sub hC hh0 hh1 Φ x y, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    gibbsAcceptProb_apply]

end Papers.arxiv_2303_16988
