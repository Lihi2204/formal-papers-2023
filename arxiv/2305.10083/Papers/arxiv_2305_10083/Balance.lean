module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.ProductKernel
public import Papers.arxiv_2305_10083.TwoStepIdentity

import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Balance Dichotomy, Markov-Kernel Reformulation, and Kernel Symmetry Identities

This module establishes the balance theory and Markov-kernel symmetry identities in Sariev and
Savov (`arXiv:2305.10083v4`) for measure-valued Pólya urn sequences (MVPS) on standard Borel spaces:

1. **Rescaling and base-kernel reformulation**: for any $m > 0$, $\mathrm{MVPS}(\theta, \nu, R)$ is
   unconditionally equivalent to $\mathrm{MVPS}(\theta / m, \nu, m^{-1} R)$ (`scaleKernel
   (ENNReal.ofReal m⁻¹) R`), so any balanced MVPS with $(R_x(\mathbb{X}))_{\mathbb{R}} = m > 0$
   ($\nu$-a.e.) is equivalently an MVPS with $\tilde{\theta} = \theta / m$ and $\tilde{R} = m^{-1}
   R$ satisfying $(\tilde{R}_x(\mathbb{X}))_{\mathbb{R}} = 1$ ($\nu$-a.e.) (and with
   `normalizeKernel R` when coordinate marginals equal $\nu$), while any i.i.d. MVPS is also an
   MVPS with constant Markov replacement kernel `Kernel.const 𝕏 ν`.
2. **Unbalanced exchangeable MVPSs are i.i.d.**: for a single fixed initial weight $\theta > 0$,
   any exchangeable MVPS whose replacement kernel is not balanced with respect to $\nu$ is
   necessarily i.i.d. with marginal distribution $\nu$, and any unbalanced exchangeable MVPS with
   normalized kernel $\nu(\cdot \mid \mathcal{G})$ has $\nu$-trivial $\sigma$-algebra $\mathcal{G}$.
   Consequently, every exchangeable MVPS can be reformulated with a Markov replacement kernel.
3. **Balanced Markov-kernel symmetry and fiber self-equality**: for an exchangeable MVPS whose
   replacement kernel $R$ is a Markov kernel, $\nu \otimes_{\mathrm{m}} R$ and $\nu$-almost every
   $R_x \otimes_{\mathrm{m}} R$ are symmetric under coordinate swap, and there exists a measurable
   $\nu$-conull set $C$ on which $R_x \otimes_{\mathrm{m}} R = R_x \times R_x$ and $R_y = R_x$ for
   $R_x$-almost every $y$.

## Main declarations

- `Papers.arxiv_2305_10083.isMVPS_iff_div_scaleKernel`,
  `Papers.arxiv_2305_10083.IsMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one`,
  `Papers.arxiv_2305_10083.IsBalancedMVPS.exists_div_scaleKernel_and_ae_measureReal_univ_eq_one`,
  `Papers.arxiv_2305_10083.IsMVPS.map_coord_eq_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.of_forall_measureReal_univ_eq`,
  `Papers.arxiv_2305_10083.IsMVPS.of_isBalancedKernel_normalize`,
  `Papers.arxiv_2305_10083.IsMVPS.normalize_of_exchangeable_of_ae_measureReal_univ_eq`,
  `Papers.arxiv_2305_10083.IsMVPS.of_iIndepFun_baseKernel`:
  unconditional scalar parameter rescaling, balanced unit-mass reformulation, marginal stationarity,
  and constant-kernel reformulation of i.i.d. MVPSs.
- `IsMVPS.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel`:
  proof that every unbalanced exchangeable MVPS is i.i.d.
- `Papers.arxiv_2305_10083.IsMVPS.isBalancedKernel_or_iIndepFun_of_exchangeable`:
  balance-or-i.i.d. dichotomy for exchangeable MVPSs.
- `Papers.arxiv_2305_10083.IsMVPS.trivial_and_iIndepFun_of_exchangeable_of_isRegularCondDist`:
  regular-conditional-distribution specialization showing $\mathcal{G}$ is $\nu$-trivial and the
  sequence is i.i.d. when unbalanced.
- `Papers.arxiv_2305_10083.IsMVPS.exists_isMarkovKernel_of_exchangeable` and
  `IsMVPS.exists_isMarkovKernel_and_ae_eq_normalizeKernel_of_exchangeable`:
  Markov-kernel reformulation of arbitrary exchangeable MVPSs.
- `Papers.arxiv_2305_10083.IsMVPS.compProd_symm_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.ae_iter_compProd_symm_of_exchangeable`,
  `Papers.arxiv_2305_10083.IsMVPS.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable`:
  reversible joint symmetry, iterated symmetry, and fiberwise self-equality for Markov replacement
  kernels.

## Source correspondence

- Section 3.1, Remark 3.3 (lines 214–216) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `isMVPS_iff_div_scaleKernel`, `IsMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one`,
  `IsBalancedMVPS.exists_div_scaleKernel_and_ae_measureReal_univ_eq_one`,
  `IsMVPS.of_forall_measureReal_univ_eq`, `IsMVPS.of_isBalancedKernel_normalize`,
  `IsMVPS.normalize_of_exchangeable_of_ae_measureReal_univ_eq`, `IsMVPS.of_iIndepFun_baseKernel`.
- Section 3.1, Theorem 3.2 (lines 210–212) and Remark 3.6 (lines 228–230) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel`,
  `IsMVPS.isBalancedKernel_or_iIndepFun_of_exchangeable`,
  `IsMVPS.trivial_and_iIndepFun_of_exchangeable_of_isRegularCondDist`.
- Section 3.1, Corollary 3.4 (lines 218–220) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.exists_isMarkovKernel_of_exchangeable`,
  `IsMVPS.exists_isMarkovKernel_and_ae_eq_normalizeKernel_of_exchangeable`.
- Section 4, Equations (4.6) and (4.28) (lines 468 and 734) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.compProd_symm_of_exchangeable`, `IsMVPS.ae_iter_compProd_symm_of_exchangeable`,
  `IsMVPS.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Marginal Preservation, Balanced Rescaling, and I.I.D. Base-Kernel Reformulation -/

section RescalingAndBaseKernel

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- **Balanced MVPS parameter rescaling**: if an $\mathrm{MVPS}(\theta, \nu, R)$ satisfies
$(R_x(\mathbb{X}))_{\mathbb{R}} = m$ for $\nu$-almost every $x$ with $m > 0$, then it is
equivalently an $\mathrm{MVPS}(\theta / m, \nu, m^{-1} R)$ (`scaleKernel (ENNReal.ofReal m⁻¹) R`),
and the rescaled kernel $\tilde{R} = m^{-1} R$ satisfies $(\tilde{R}_x(\mathbb{X}))_{\mathbb{R}} =
1$ and $\tilde{R}_x = \mathrm{normalizeKernel}\,R\,x$ for $\nu$-almost every $x$. -/
theorem IsMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m) :
    (IsMVPS P X θ ν R ↔ IsMVPS P X (θ / m) ν (scaleKernel (ENNReal.ofReal m⁻¹) R)) ∧
      IsMVPS P X (θ / m) ν (scaleKernel (ENNReal.ofReal m⁻¹) R) ∧
      (∀ᵐ x ∂ν, (scaleKernel (ENNReal.ofReal m⁻¹) R x).real Set.univ = 1) ∧
      (∀ᵐ x ∂ν, scaleKernel (ENNReal.ofReal m⁻¹) R x = normalizeKernel R x) := by
  refine ⟨isMVPS_iff_div_scaleKernel hm_pos, h.div_scaleKernel hm_pos, ?_, ?_⟩
  · filter_upwards [hm] with x hx
    rw [scaleKernel_apply, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hm_pos.le), ← measureReal_def, hx,
      inv_mul_cancel₀ hm_pos.ne']
  · filter_upwards [hm] with x hx
    rw [scaleKernel_apply, normalizeKernel_apply, ← hx,
      ENNReal.ofReal_inv_of_pos (h.isReplacementKernel.measureReal_univ_pos x), measureReal_def,
      ENNReal.ofReal_toReal (h.isReplacementKernel.measure_univ_ne_top x)]

/-- Existential balanced-MVPS companion to
`IsMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one`. -/
theorem IsBalancedMVPS.exists_div_scaleKernel_and_ae_measureReal_univ_eq_one
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsBalancedMVPS P X θ ν R) :
    ∃ m : ℝ, 0 < m ∧
      (IsMVPS P X θ ν R ↔ IsMVPS P X (θ / m) ν (scaleKernel (ENNReal.ofReal m⁻¹) R)) ∧
      IsMVPS P X (θ / m) ν (scaleKernel (ENNReal.ofReal m⁻¹) R) ∧
      (∀ᵐ x ∂ν, (scaleKernel (ENNReal.ofReal m⁻¹) R x).real Set.univ = 1) ∧
      (∀ᵐ x ∂ν, scaleKernel (ENNReal.ofReal m⁻¹) R x = normalizeKernel R x) := by
  rcases isBalancedMVPS_iff.mp h with ⟨hMVPS, hbal⟩
  rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm⟩
  exact ⟨m, hm_pos, hMVPS.div_scaleKernel_iff_and_ae_measureReal_univ_eq_one hm_pos hm⟩

/-- Every coordinate $X_n$ of an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ has marginal
distribution $\nu$ under $P$. -/
theorem IsMVPS.map_coord_eq_of_exchangeable
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) (n : ℕ) :
    P.map (X n) = ν :=
  ((hexch.contractable fun i ↦ (h.measurable_coord i).aemeasurable).identDistrib_coord
    (h.measurable_coord n).aemeasurable (h.measurable_coord 0).aemeasurable).map_eq.trans
    h.hasLaw_zero.map_eq

private lemma mvpsPredictiveKernel_real_eq_of_measureReal_univ_eq {θ m : ℝ} (hθ : 0 < θ)
    (hm_pos : 0 < m) (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) {n : ℕ} {xs : Fin n → 𝕏}
    (hxs : ∀ i : Fin n, (R (xs i)).real Set.univ = m) (B : Set 𝕏) :
    (mvpsPredictiveKernel (θ / m) ν (normalizeKernel R) n xs).real B =
      (mvpsPredictiveKernel θ ν R n xs).real B := by
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  rw [mvpsPredictiveKernel_real_apply (div_pos hθ hm_pos) ν (fun _ ↦ inferInstance) n xs B,
    mvpsPredictiveKernel_real_apply hθ ν hR.isFiniteMeasure n xs B]
  have hsum_num : (∑ i : Fin n, (normalizeKernel R (xs i)).real B) =
      (∑ i : Fin n, (R (xs i)).real B) / m := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [normalizeKernel_real_apply, hxs i]
  have hsum_den1 : (∑ i : Fin n, (normalizeKernel R (xs i)).real Set.univ) = (n : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [normalizeKernel_real_apply, hxs i, div_self hm_pos.ne']]
    simp
  have hsum_den2 : (∑ i : Fin n, (R (xs i)).real Set.univ) = (n : ℝ) * m := by
    rw [Finset.sum_congr rfl fun i _ ↦ hxs i]; simp
  rw [hsum_num, hsum_den1, hsum_den2]
  have hden_pos : 0 < θ + (n : ℝ) * m := by positivity
  have hden_div_pos : 0 < θ / m + (n : ℝ) := by positivity
  field_simp [hm_pos.ne', hden_pos.ne', hden_div_pos.ne']

/-- If an $\mathrm{MVPS}(\theta, \nu, R)$ satisfies $(R_x(\mathbb{X}))_{\mathbb{R}} = m$ for every
$x \in \mathbb{X}$ with $m > 0$, then $X$ is also an $\mathrm{MVPS}(\theta / m, \nu,
\mathrm{normalizeKernel}\,R)$. -/
theorem IsMVPS.of_forall_measureReal_univ_eq
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ x, (R x).real Set.univ = m) :
    IsMVPS P X (θ / m) ν (normalizeKernel R) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel R) := h.isReplacementKernel.isMarkovKernel_normalizeKernel
  rw [isMVPS_iff]
  refine ⟨h.isProbabilityMeasure_P, div_pos h.theta_pos hm_pos, ‹_›,
    isReplacementKernel_of_isMarkovKernel _, h.measurable_coord, h.hasLaw_zero, fun n hn B hB ↦ ?_⟩
  filter_upwards [h.condExp_eq hn hB] with ω hω
  rw [hω, (mvpsPredictiveKernel_real_eq_of_measureReal_univ_eq h.theta_pos hm_pos ν
    h.isReplacementKernel (fun _ ↦ hm _) B).symm]

/-- If an $\mathrm{MVPS}(\theta, \nu, R)$ has $\nu$-almost-everywhere constant total reinforcement
mass $m > 0$ and stationary coordinate marginals $P \circ X_n^{-1} = \nu$, then $X$ is also an
$\mathrm{MVPS}(\theta / m, \nu, \mathrm{normalizeKernel}\,R)$. -/
theorem IsMVPS.of_isBalancedKernel_normalize
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    (hmarg : ∀ n, P.map (X n) = ν) :
    IsMVPS P X (θ / m) ν (normalizeKernel R) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : IsMarkovKernel (normalizeKernel R) := h.isReplacementKernel.isMarkovKernel_normalizeKernel
  rw [isMVPS_iff]
  refine ⟨h.isProbabilityMeasure_P, div_pos h.theta_pos hm_pos, ‹_›,
    isReplacementKernel_of_isMarkovKernel _, h.measurable_coord, h.hasLaw_zero, fun n hn B hB ↦ ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, (R (prefixTuple X n ω i)).real Set.univ = m := by
    simp_rw [prefixTuple_apply]
    exact ae_all_iff.mpr fun i ↦ ae_of_ae_map (h.measurable_coord i).aemeasurable (by rwa [hmarg i])
  filter_upwards [h.condExp_eq hn hB, hae_all] with ω hω hall
  rw [hω, (mvpsPredictiveKernel_real_eq_of_measureReal_univ_eq h.theta_pos hm_pos ν
    h.isReplacementKernel hall B).symm]

/-- Any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ with $\nu$-almost-everywhere constant total
reinforcement mass $m > 0$ is also an $\mathrm{MVPS}(\theta / m, \nu,
\mathrm{normalizeKernel}\,R)$. -/
theorem IsMVPS.normalize_of_exchangeable_of_ae_measureReal_univ_eq
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m) :
    IsMVPS P X (θ / m) ν (normalizeKernel R) :=
  h.of_isBalancedKernel_normalize hm_pos hm (h.map_coord_eq_of_exchangeable hexch)

private lemma mvpsPredictiveKernel_const_eq {θ : ℝ} (hθ : 0 < θ) (ν : Measure 𝕏)
    [IsProbabilityMeasure ν] (n : ℕ) :
    mvpsPredictiveKernel θ ν (Kernel.const 𝕏 ν) n = Kernel.const (Fin n → 𝕏) ν := by
  ext xs B _
  have hne0 : ENNReal.ofReal θ + (n : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hθ) le_self_add)
  have hne_top : ENNReal.ofReal θ + (n : ℝ≥0∞) ≠ ∞ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top n⟩).ne
  rw [mvpsPredictiveKernel_apply]
  simp only [Kernel.const_apply, measure_univ, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← add_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]

/-- If `normalizeKernel R` agrees $\nu$-almost everywhere with $\nu$, then $X$ is also an
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.const}\,\mathbb{X}\,\nu)$. -/
theorem IsMVPS.of_normalizeKernel_ae_eq_baseKernel [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν) :
    IsMVPS P X θ ν (Kernel.const 𝕏 ν) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hmarg : ∀ k, P.map (X k) = ν := (h.iIndepFun_and_map_eq_of_normalizeKernel_ae_eq hRν).2
  rw [IsMVPS.isMVPS_iff_hasCondDistrib]
  refine ⟨‹_›, h.theta_pos, ‹_›, isReplacementKernel_of_isMarkovKernel _,
    h.measurable_coord, h.hasLaw_zero, fun n ↦ ?_⟩
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
    h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
  have hae_all : ∀ᵐ xs ∂P.map (prefixTuple X n), ∀ i : Fin n, normalizeKernel R (xs i) = ν := by
    rw [ae_all_iff]; intro i
    have hmap_i : (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs i) = ν := by
      rw [Measure.map_map (measurable_pi_apply i) (h.measurable_prefixTuple n)]
      have hcomp : (fun xs : Fin n → 𝕏 ↦ xs i) ∘ prefixTuple X n = X i.1 :=
        funext fun ω ↦ prefixTuple_apply X n ω i
      rw [hcomp]
      exact hmarg i
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rwa [hmap_i])
  have hk_ae : mvpsPredictiveKernel θ ν R n =ᵐ[P.map (prefixTuple X n)]
      mvpsPredictiveKernel θ ν (Kernel.const 𝕏 ν) n := by
    rw [mvpsPredictiveKernel_const_eq h.theta_pos ν n]
    filter_upwards [hae_all] with xs hxs
    ext B _
    have hsum : (∑ i : Fin n, R (xs i) B) = (∑ i : Fin n, R (xs i) Set.univ) * ν B := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrArg (fun μ : Measure 𝕏 ↦ μ B)
        (h.isReplacementKernel.smul_normalizeKernel (xs i))
      simpa [hxs i] using hi.symm
    have hne0 : ENNReal.ofReal θ + ∑ i : Fin n, R (xs i) Set.univ ≠ 0 := by
      simpa [mvpsUrnMeasure_apply, measure_univ] using
        mvpsUrnMeasure_univ_ne_zero h.theta_pos ν R xs
    have hne_top : ENNReal.ofReal θ + ∑ i : Fin n, R (xs i) Set.univ ≠ ∞ := by
      simpa [mvpsUrnMeasure_apply, measure_univ] using
        mvpsUrnMeasure_univ_ne_top θ ν h.isReplacementKernel.isFiniteMeasure xs
    rw [mvpsPredictiveKernel_apply, Kernel.const_apply, measure_univ, mul_one, hsum,
      ← add_mul, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
  have : IsMarkovKernel (mvpsPredictiveKernel θ ν (Kernel.const 𝕏 ν) n) := by
    rw [mvpsPredictiveKernel_const_eq h.theta_pos ν n]; infer_instance
  refine ⟨((h.measurable_prefixTuple n).prodMk (h.measurable_coord n)).aemeasurable, ?_⟩
  rw [(h.hasCondDistrib n).map_eq]; exact Measure.compProd_congr hk_ae

/-- Any i.i.d. $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ is also an
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.const}\,\mathbb{X}\,\nu)$ with constant Markov
replacement kernel $\nu$. -/
theorem IsMVPS.of_iIndepFun_baseKernel [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R)
    (hiid : iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P) :
    IsMVPS P X θ ν (Kernel.const 𝕏 ν) :=
  h.of_normalizeKernel_ae_eq_baseKernel (h.iIndepFun_and_identDistrib_iff.mp hiid)

end RescalingAndBaseKernel

/-! ### 2. Unbalanced Exchangeable MVPSs Are I.I.D. -/

section BalanceDichotomy

variable {Ω 𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

private lemma integrableOn_measureReal_univ_of_bdd {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {K : ℝ} (hK : 0 ≤ K) {D : Set 𝕏} (hD : MeasurableSet D)
    (hDK : ∀ z ∈ D, (R z).real Set.univ ≤ K) (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    IntegrableOn (fun z : 𝕏 ↦ (R z).real Set.univ) D μ := by
  rw [← integrable_indicator_iff hD]
  refine Integrable.of_mem_Icc 0 K (((R.measurable_coe .univ).ennreal_toReal.indicator
    hD).aemeasurable) (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ D
  · simp only [Set.indicator_of_mem hz]; exact ⟨(hR.measureReal_univ_pos z).le, hDK z hz⟩
  · simp [hz, hK]

private lemma integrableOn_kernel_real_of_bdd {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {K : ℝ} (hK : 0 ≤ K) {D E : Set 𝕏} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDK : ∀ z ∈ D, (R z).real Set.univ ≤ K) (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    IntegrableOn (fun u : 𝕏 ↦ (R u).real E) D μ := by
  rw [← integrable_indicator_iff hD]
  refine Integrable.of_mem_Icc 0 K (((R.measurable_coe hE).ennreal_toReal.indicator
    hD).aemeasurable) (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ D
  · have := hR.isFiniteMeasure u; simp only [Set.indicator_of_mem hu]
    exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans (hDK u hu)⟩
  · simp [hu, hK]

private lemma integrableOn_setIntegral_kernel_of_bdd {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {K : ℝ} (hK : 0 ≤ K) {D E : Set 𝕏} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDK : ∀ z ∈ D, (R z).real Set.univ ≤ K) (hEK : ∀ z ∈ E, (R z).real Set.univ ≤ K)
    (μ : Measure 𝕏) [IsFiniteMeasure μ] :
    IntegrableOn (fun u : 𝕏 ↦ ∫ v in E, (R v).real Set.univ ∂(R u)) D μ := by
  have hm_Rf : Measurable fun u : 𝕏 ↦ ∫ v in E, (R v).real Set.univ ∂(R u) :=
    measurable_setIntegral_replacement hR hE (R.measurable_coe .univ).ennreal_toReal
      fun v ↦ (hR.measureReal_univ_pos v).le
  rw [← integrable_indicator_iff hD]
  refine Integrable.of_mem_Icc 0 (K * K) (hm_Rf.indicator hD).aemeasurable
    (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ D
  · have := hR.isFiniteMeasure u; simp only [Set.indicator_of_mem hu]
    refine ⟨setIntegral_nonneg hE fun v _ ↦ (hR.measureReal_univ_pos v).le, ?_⟩
    exact (setIntegral_mono_on (integrableOn_measureReal_univ_of_bdd hR hK hE hEK (R u))
      (integrableOn_const (by simp)) hE hEK).trans_eq
      (by rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]) |>.trans
      (mul_le_mul_of_nonneg_left ((measureReal_mono (Set.subset_univ E)).trans (hDK u hu)) hK)
  · simp [hu, mul_nonneg hK hK]

private lemma setIntegral_pos_of_measureReal_pos {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {K : ℝ} (hK : 0 ≤ K) {D : Set 𝕏} (hD : MeasurableSet D)
    (hDK : ∀ z ∈ D, (R z).real Set.univ ≤ K) (μ : Measure 𝕏) [IsFiniteMeasure μ]
    (hμ_pos : μ D ≠ 0) : 0 < ∫ v in D, (R v).real Set.univ ∂μ := by
  let f : 𝕏 → ℝ := fun z ↦ (R z).real Set.univ
  refine lt_of_le_of_ne (setIntegral_nonneg hD fun v _ ↦ (hR.measureReal_univ_pos v).le)
    (Ne.symm fun h0 ↦ ?_)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun v ↦ (hR.measureReal_univ_pos v).le)
    (integrableOn_measureReal_univ_of_bdd hR hK hD hDK μ)).mp h0
  have hae_false : ∀ᵐ _ ∂(μ.restrict D), False :=
    hae0.mono fun v hv0 ↦ (hR.measureReal_univ_pos v).ne' hv0
  have hD0 : μ.restrict D Set.univ = 0 :=
    measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hae_false)
  rw [Measure.restrict_apply .univ, Set.univ_inter] at hD0; exact hμ_pos hD0

private lemma measure_eq_of_bdd_real_eq (R : Kernel 𝕏 𝕏)
    {G : Set 𝕏} (hG : MeasurableSet G) (μ₁ μ₂ : Measure 𝕏) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (h₁Gc : μ₁ Gᶜ = 0) (h₂Gc : μ₂ Gᶜ = 0)
    (h_all : ∀ (K : ℕ) (D : Set 𝕏), MeasurableSet D →
      D ⊆ G ∩ {z | (R z).real Set.univ ≤ (K : ℝ)} → μ₁.real D = μ₂.real D) : μ₁ = μ₂ := by
  have hm_f : Measurable fun z : 𝕏 ↦ (R z).real Set.univ := (R.measurable_coe .univ).ennreal_toReal
  ext S hS
  have hSG : ∀ (μ : Measure 𝕏), μ Gᶜ = 0 → μ S = μ (S ∩ G) := fun μ hGc ↦ by
    conv_lhs => rw [(Set.inter_union_compl S G).symm]
    rw [measure_union ((Set.disjoint_left (s := S ∩ G) (t := S ∩ Gᶜ)).mpr
        fun _ ha hb ↦ hb.2 ha.2) (hS.inter hG.compl),
      measure_mono_null Set.inter_subset_right hGc, add_zero]
  let s : ℕ → Set 𝕏 := fun K ↦ S ∩ G ∩ {z | (R z).real Set.univ ≤ (K : ℝ)}
  have h_iUnion : S ∩ G = ⋃ K : ℕ, s K := by
    ext z; simp only [s, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hzS, hzG⟩ ↦ let ⟨K, hK⟩ := exists_nat_ge ((R z).real Set.univ);
      ⟨K, ⟨hzS, hzG⟩, hK⟩, fun ⟨_, ⟨hzS, hzG⟩, _⟩ ↦ ⟨hzS, hzG⟩⟩
  have h_mono : Monotone s := fun _ _ hab _ ⟨hz, hza⟩ ↦
    ⟨hz, le_trans (show (R _).real Set.univ ≤ _ from hza) (Nat.cast_le.mpr hab)⟩
  have h_step : ∀ K : ℕ, μ₁ (s K) = μ₂ (s K) := fun K ↦ by
    have h_real := h_all K _ ((hS.inter hG).inter (hm_f measurableSet_Iic))
      fun _ hz ↦ ⟨hz.1.2, hz.2⟩
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h_real
  have h1_tend' : Tendsto (fun K ↦ μ₂ (s K)) atTop (𝓝 (μ₁ (⋃ K, s K))) := by
    simpa only [Function.comp_def, h_step] using tendsto_measure_iUnion_atTop (μ := μ₁) h_mono
  rw [hSG μ₁ h₁Gc, hSG μ₂ h₂Gc, h_iUnion]
  exact tendsto_nhds_unique h1_tend' (tendsto_measure_iUnion_atTop (μ := μ₂) h_mono)

private lemma eval_two_smul_master {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {n : ℕ} {xs : Fin n → 𝕏}
    (hsymm : twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : ∀ z ∈ A, (R z).real Set.univ ≤ K) (hBK : ∀ z ∈ B, (R z).real Set.univ ≤ K)
    {x y : 𝕏} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM_eq : mvpsUrnMeasure θ ν R xs =
      ENNReal.ofReal θ • ν + ENNReal.ofReal c₁ • R x + ENNReal.ofReal c₂ • R y)
    (hS_eq : θ + ∑ i : Fin n, (R (xs i)).real Set.univ =
      θ + c₁ * (R x).real Set.univ + c₂ * (R y).real Set.univ) :
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    let L0 := (ν.real A * (∫ v in B, f v ∂ν) + ∫ u in A, (R u).real B ∂ν) -
      (ν.real B * (∫ u in A, f u ∂ν) + ∫ v in B, (R v).real A ∂ν)
    let Q0 := (∫ u in A, (∫ v in B, f v ∂(R u)) ∂ν) - (∫ v in B, (∫ u in A, f u ∂(R v)) ∂ν)
    let L := fun z : 𝕏 ↦
      (ν.real A * (∫ v in B, f v ∂(R z)) + (R z).real A * (∫ v in B, f v ∂ν) +
        f z * (∫ u in A, (R u).real B ∂ν) + ∫ u in A, (R u).real B ∂(R z)) -
      (ν.real B * (∫ u in A, f u ∂(R z)) + (R z).real B * (∫ u in A, f u ∂ν) +
        f z * (∫ v in B, (R v).real A ∂ν) + ∫ v in B, (R v).real A ∂(R z))
    let Q := fun z : 𝕏 ↦
      (∫ u in A, (∫ v in B, f v ∂(R u)) ∂(R z)) - (∫ v in B, (∫ u in A, f u ∂(R v)) ∂(R z))
    let Qself := fun z : 𝕏 ↦
      ((R z).real A * (∫ v in B, f v ∂(R z)) + f z * (∫ u in A, (R u).real B ∂(R z))) -
        ((R z).real B * (∫ u in A, f u ∂(R z)) + f z * (∫ v in B, (R v).real A ∂(R z)))
    let Qxy := ((R x).real A * (∫ v in B, f v ∂(R y)) + (R y).real A * (∫ v in B, f v ∂(R x)) +
        f x * (∫ u in A, (R u).real B ∂(R y)) + f y * (∫ u in A, (R u).real B ∂(R x))) -
      ((R x).real B * (∫ u in A, f u ∂(R y)) + (R y).real B * (∫ u in A, f u ∂(R x)) +
        f x * (∫ v in B, (R v).real A ∂(R y)) + f y * (∫ v in B, (R v).real A ∂(R x)))
    θ * (θ * L0 + Q0) + c₁ * (θ * L x + Q x) + c₂ * (θ * L y + Q y) +
      c₁ ^ 2 * Qself x + c₂ ^ 2 * Qself y + c₁ * c₂ * Qxy = 0 := by
  intro f L0 Q0 L Q Qself Qxy
  have hx_fin := hR.isFiniteMeasure x; have hy_fin := hR.isFiniteMeasure y
  have hraw := master_symm_eq hθ hK ν hR hsymm hA hB hAK hBK; dsimp only at hraw
  have hM_real : ∀ D : Set 𝕏,
      (mvpsUrnMeasure θ ν R xs).real D = θ * ν.real D + c₁ * (R x).real D + c₂ * (R y).real D :=
    fun D ↦ by
      have hnt : ∀ (c : ℝ) (μ : Measure 𝕏) [IsFiniteMeasure μ], (ENNReal.ofReal c • μ) D ≠ ∞ :=
        fun c μ _ ↦ by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hnt12 : (ENNReal.ofReal θ • ν + ENNReal.ofReal c₁ • R x) D ≠ ∞ := by
        rw [add_apply]; exact ENNReal.add_ne_top.mpr ⟨by simpa using hnt θ ν,
          by simpa using hnt c₁ (R x)⟩
      rw [hM_eq, measureReal_add_apply hnt12 (hnt c₂ (R y)),
        measureReal_add_apply (hnt θ ν) (hnt c₁ (R x)),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
        measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hθ.le,
        ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂]
  have hM_int : ∀ (D : Set 𝕏) (g : 𝕏 → ℝ),
      IntegrableOn g D ν → IntegrableOn g D (R x) → IntegrableOn g D (R y) →
      ∫ z in D, g z ∂(mvpsUrnMeasure θ ν R xs) =
        θ * (∫ z in D, g z ∂ν) + c₁ * (∫ z in D, g z ∂(R x)) + c₂ * (∫ z in D, g z ∂(R y)) :=
    fun D g hgν hgx hgy ↦ by
      rw [hM_eq, Measure.restrict_add, Measure.restrict_add, Measure.restrict_smul,
        Measure.restrict_smul, Measure.restrict_smul,
        integral_add_measure ((hgν.smul_measure ENNReal.ofReal_lt_top.ne).add_measure
          (hgx.smul_measure ENNReal.ofReal_lt_top.ne)) (hgy.smul_measure ENNReal.ofReal_lt_top.ne),
        integral_add_measure (hgν.smul_measure ENNReal.ofReal_lt_top.ne)
          (hgx.smul_measure ENNReal.ofReal_lt_top.ne),
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hi : ∀ (g : 𝕏 → ℝ) (D : Set 𝕏)
      (_ : ∀ μ : Measure 𝕏, IsFiniteMeasure μ → IntegrableOn g D μ),
      IntegrableOn g D ν ∧ IntegrableOn g D (R x) ∧ IntegrableOn g D (R y) :=
    fun _ _ hg ↦ ⟨hg ν inferInstance, hg (R x) hx_fin, hg (R y) hy_fin⟩
  have hB1 := hi f B fun μ _ ↦ integrableOn_measureReal_univ_of_bdd hR hK hB hBK μ
  have hA1 := hi f A fun μ _ ↦ integrableOn_measureReal_univ_of_bdd hR hK hA hAK μ
  have hK1 := hi (fun u ↦ (R u).real B) A
    fun μ _ ↦ integrableOn_kernel_real_of_bdd hR hK hA hB hAK μ
  have hK2 := hi (fun v ↦ (R v).real A) B
    fun μ _ ↦ integrableOn_kernel_real_of_bdd hR hK hB hA hBK μ
  have hS1 := hi (fun u ↦ ∫ v in B, f v ∂(R u)) A
    fun μ _ ↦ integrableOn_setIntegral_kernel_of_bdd hR hK hA hB hAK hBK μ
  have hS2 := hi (fun v ↦ ∫ u in A, f u ∂(R v)) B
    fun μ _ ↦ integrableOn_setIntegral_kernel_of_bdd hR hK hB hA hBK hAK μ
  rw [hM_real A, hM_real B, hS_eq, hM_int B f hB1.1 hB1.2.1 hB1.2.2,
    hM_int A f hA1.1 hA1.2.1 hA1.2.2, hM_int A (fun u ↦ (R u).real B) hK1.1 hK1.2.1 hK1.2.2,
    hM_int B (fun v ↦ (R v).real A) hK2.1 hK2.2.1 hK2.2.2,
    hM_int A (fun u ↦ ∫ v in B, f v ∂(R u)) hS1.1 hS1.2.1 hS1.2.2,
    hM_int B (fun v ↦ ∫ u in A, f u ∂(R v)) hS2.1 hS2.2.1 hS2.2.2] at hraw
  dsimp only [L0, Q0, L, Q, Qself, Qxy, f] at hraw ⊢; linarith

private lemma eval_const_prefix_master {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G : Set 𝕏} (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : ∀ z ∈ A, (R z).real Set.univ ≤ K) (hBK : ∀ z ∈ B, (R z).real Set.univ ≤ K)
    {x : 𝕏} (hxG : x ∈ G) :
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    let L0 := (ν.real A * (∫ v in B, f v ∂ν) + ∫ u in A, (R u).real B ∂ν) -
      (ν.real B * (∫ u in A, f u ∂ν) + ∫ v in B, (R v).real A ∂ν)
    let Q0 := (∫ u in A, (∫ v in B, f v ∂(R u)) ∂ν) - (∫ v in B, (∫ u in A, f u ∂(R v)) ∂ν)
    let L1 := (ν.real A * (∫ v in B, f v ∂(R x)) + (R x).real A * (∫ v in B, f v ∂ν) +
        f x * (∫ u in A, (R u).real B ∂ν) + ∫ u in A, (R u).real B ∂(R x)) -
      (ν.real B * (∫ u in A, f u ∂(R x)) + (R x).real B * (∫ u in A, f u ∂ν) +
        f x * (∫ v in B, (R v).real A ∂ν) + ∫ v in B, (R v).real A ∂(R x))
    let Q1 := (∫ u in A, (∫ v in B, f v ∂(R u)) ∂(R x)) -
      (∫ v in B, (∫ u in A, f u ∂(R v)) ∂(R x))
    let Q2 := ((R x).real A * (∫ v in B, f v ∂(R x)) + f x * (∫ u in A, (R u).real B ∂(R x))) -
      ((R x).real B * (∫ u in A, f u ∂(R x)) + f x * (∫ v in B, (R v).real A ∂(R x)))
    θ * L0 + Q0 = 0 ∧ θ * L1 + Q1 = 0 ∧ Q2 = 0 := by
  intro f L0 Q0 L1 Q1 Q2
  have h_for_m : ∀ (m : ℕ),
      θ * (θ * L0 + Q0) + (m : ℝ) * (θ * L1 + Q1) + (m : ℝ) ^ 2 * Q2 = 0 := fun m ↦ by
    let xs : Fin m → 𝕏 := fun _ ↦ x
    have hM_eq : mvpsUrnMeasure θ ν R xs =
        ENNReal.ofReal θ • ν + ENNReal.ofReal (m : ℝ) • R x + ENNReal.ofReal 0 • R x := by
      ext E _; simp only [mvpsUrnMeasure_apply, add_apply, smul_apply, smul_eq_mul, xs,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_natCast, ENNReal.ofReal_zero, zero_mul, add_zero]
    have hm_eq := eval_two_smul_master hθ hK ν hR (hsymm m xs fun _ ↦ hxG) hA hB hAK hBK
      (Nat.cast_nonneg m) le_rfl hM_eq (by simp [xs])
    dsimp only [L0, Q0, L1, Q1, Q2, f] at hm_eq ⊢; linarith
  have h0_raw := h_for_m 0; norm_num at h0_raw
  have h_L0 : θ * L0 + Q0 = 0 := h0_raw.resolve_left hθ.ne'
  have h1 := h_for_m 1; have h2 := h_for_m 2; norm_num [h_L0] at h1 h2
  exact ⟨h_L0, by linarith, by linarith⟩

private lemma eval_two_coord_prefix_master {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G : Set 𝕏} (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : ∀ z ∈ A, (R z).real Set.univ ≤ K) (hBK : ∀ z ∈ B, (R z).real Set.univ ≤ K)
    {x y : 𝕏} (hxG : x ∈ G) (hyG : y ∈ G) :
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    ((R x).real A * (∫ v in B, f v ∂(R y)) + (R y).real A * (∫ v in B, f v ∂(R x)) +
        f x * (∫ u in A, (R u).real B ∂(R y)) + f y * (∫ u in A, (R u).real B ∂(R x))) -
      ((R x).real B * (∫ u in A, f u ∂(R y)) + (R y).real B * (∫ u in A, f u ∂(R x)) +
        f x * (∫ v in B, (R v).real A ∂(R y)) + f y * (∫ v in B, (R v).real A ∂(R x))) = 0 := by
  intro f
  have hx_m := eval_const_prefix_master hθ hK ν hR hsymm hA hB hAK hBK hxG
  have hy_m := eval_const_prefix_master hθ hK ν hR hsymm hA hB hAK hBK hyG
  dsimp only at hx_m hy_m
  let xs : Fin 2 → 𝕏 := ![x, y]
  have hM_eq : mvpsUrnMeasure θ ν R xs =
      ENNReal.ofReal θ • ν + ENNReal.ofReal 1 • R x + ENNReal.ofReal 1 • R y := by
    ext E _; simp only [mvpsUrnMeasure_apply, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two,
      xs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ENNReal.ofReal_one,
      one_mul]; ring
  have h2_eq := eval_two_smul_master hθ hK ν hR (hsymm 2 xs fun i ↦ by fin_cases i <;> assumption)
    hA hB hAK hBK zero_le_one zero_le_one hM_eq (by simp [Fin.sum_univ_two, xs]; ring)
  dsimp only [f] at h2_eq ⊢
  linear_combination h2_eq - θ * hx_m.1 - hx_m.2.1 - hy_m.2.1 - hx_m.2.2 - hy_m.2.2

private lemma B0_norm_diff_eq_zero {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G : Set 𝕏}
    (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : ∀ z ∈ A, (R z).real Set.univ ≤ K) (hBK : ∀ z ∈ B, (R z).real Set.univ ≤ K)
    {x y : 𝕏} (hxG : x ∈ G) (hyG : y ∈ G) :
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    ((normalizeKernel R x).real A - (normalizeKernel R y).real A) *
        (∫ v in B, f v ∂(normalizeKernel R x) - ∫ v in B, f v ∂(normalizeKernel R y)) =
      ((normalizeKernel R x).real B - (normalizeKernel R y).real B) *
        (∫ u in A, f u ∂(normalizeKernel R x) - ∫ u in A, f u ∂(normalizeKernel R y)) := by
  intro f
  have hfx := hR.measureReal_univ_pos x; have hfy := hR.measureReal_univ_pos y
  have hqxx := (eval_const_prefix_master hθ hK ν hR hsymm hA hB hAK hBK hxG).2.2
  have hqyy := (eval_const_prefix_master hθ hK ν hR hsymm hA hB hAK hBK hyG).2.2
  have hqxy := eval_two_coord_prefix_master hθ hK ν hR hsymm hA hB hAK hBK hxG hyG
  have hsmul_int : ∀ (z : 𝕏) (D : Set 𝕏) (g : 𝕏 → ℝ),
      ∫ w in D, g w ∂(normalizeKernel R z) = ((R z).real Set.univ)⁻¹ * ∫ w in D, g w ∂(R z) :=
    fun z D g ↦ by
      have hz_fin := hR.isFiniteMeasure z; have hfz := hR.measureReal_univ_pos z
      rw [show normalizeKernel R z = ENNReal.ofReal ((R z).real Set.univ)⁻¹ • R z from by
          rw [normalizeKernel_apply, ENNReal.ofReal_inv_of_pos hfz, measureReal_def,
            ENNReal.ofReal_toReal (hR.measure_univ_ne_top z)],
        Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hfz.le), smul_eq_mul]
  rw [normalizeKernel_real_apply, normalizeKernel_real_apply,
    normalizeKernel_real_apply, normalizeKernel_real_apply,
    hsmul_int x B f, hsmul_int y B f, hsmul_int x A f, hsmul_int y A f]
  dsimp only [f] at hqxx hqyy hqxy ⊢; field_simp [hfx.ne', hfy.ne']
  linear_combination ((R y).real Set.univ) ^ 2 * hqxx + ((R x).real Set.univ) ^ 2 * hqyy -
    (R x).real Set.univ * (R y).real Set.univ * hqxy

private lemma withDensity_sub_const_eq_imp_measureReal_eq {R : Kernel 𝕏 𝕏}
    (hR : IsReplacementKernel R) {x y : 𝕏} {D : Set 𝕏} (hD : MeasurableSet D)
    {g : 𝕏 → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ z ∈ D, 0 < g z)
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D, g z ≤ M)
    (h_eq : ∀ {S : Set 𝕏}, MeasurableSet S →
      ∫ v in S ∩ D, g v ∂(normalizeKernel R x) = ∫ v in S ∩ D, g v ∂(normalizeKernel R y)) :
    (normalizeKernel R x).real D = (normalizeKernel R y).real D := by
  classical
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  rcases hg_bdd with ⟨M, hM0, hM⟩
  let g₀ : 𝕏 → ℝ := D.indicator g
  have hg₀_meas : Measurable g₀ := hg_meas.indicator hD
  have hg₀_int : ∀ z : 𝕏, Integrable g₀ (normalizeKernel R z) := fun z ↦
    Integrable.of_mem_Icc 0 M hg₀_meas.aemeasurable (Eventually.of_forall fun w ↦ by
      by_cases hw : w ∈ D
      · simp only [g₀, Set.indicator_of_mem hw]; exact ⟨(hg_pos w hw).le, hM w hw⟩
      · simp [g₀, Set.indicator_of_notMem hw, hM0])
  let μx : Measure 𝕏 := (normalizeKernel R x).withDensity (ENNReal.ofReal ∘ g₀)
  let μy : Measure 𝕏 := (normalizeKernel R y).withDensity (ENNReal.ofReal ∘ g₀)
  have hμ_eq : μx = μy := by
    ext S hS
    have hreal_z : ∀ z : 𝕏,
        ∫⁻ w in S, (ENNReal.ofReal ∘ g₀) w ∂(normalizeKernel R z) =
          ENNReal.ofReal (∫ w in S ∩ D, g w ∂(normalizeKernel R z)) := fun z ↦ by
      have h_int_eq : ∫ w in S, g₀ w ∂(normalizeKernel R z) =
          ∫ w in S ∩ D, g w ∂(normalizeKernel R z) := by
        rw [← integral_indicator hS, ← integral_indicator (hS.inter hD)]
        congr 1; ext w; by_cases hwS : w ∈ S <;> by_cases hwD : w ∈ D <;> simp [g₀, hwS, hwD]
      have h_nonneg_ae : (0 : 𝕏 → ℝ) ≤ᵐ[(normalizeKernel R z).restrict S] g₀ :=
        Eventually.of_forall fun w ↦ by
          by_cases hw : w ∈ D
          · simp only [g₀, Set.indicator_of_mem hw]; exact (hg_pos w hw).le
          · simp [g₀, Set.indicator_of_notMem hw]
      dsimp only [Function.comp_apply]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg₀_int z).integrableOn h_nonneg_ae, h_int_eq]
    rw [withDensity_apply _ hS, withDensity_apply _ hS, hreal_z x, hreal_z y, h_eq hS]
  let invg : 𝕏 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (D.indicator (fun w ↦ (g w)⁻¹) z)
  have h_eval_D : ∀ z : 𝕏,
      ∫⁻ w in D, (ENNReal.ofReal ∘ g₀) w * invg w ∂(normalizeKernel R z) =
        normalizeKernel R z D := fun z ↦ by
    rw [setLIntegral_congr_fun hD fun w hw ↦ by
        have hgw := hg_pos w hw; change ENNReal.ofReal (g₀ w) * invg w = 1
        simp only [invg, g₀, Set.indicator_of_mem hw]
        rw [← ENNReal.ofReal_mul (hg_pos w hw).le, mul_inv_cancel₀ hgw.ne', ENNReal.ofReal_one],
      setLIntegral_one]
  have hD_eq : normalizeKernel R x D = normalizeKernel R y D := by
    have hinvg : Measurable invg := ENNReal.measurable_ofReal.comp ((hg_meas.inv).indicator hD)
    have h_lx : ∫⁻ w in D, invg w ∂μx = normalizeKernel R x D := by
      dsimp only [μx]
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _
          (ENNReal.measurable_ofReal.comp hg₀_meas) hinvg hD]; exact h_eval_D x
    have h_ly : ∫⁻ w in D, invg w ∂μy = normalizeKernel R y D := by
      dsimp only [μy]
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _
          (ENNReal.measurable_ofReal.comp hg₀_meas) hinvg hD]; exact h_eval_D y
    rw [← h_lx, ← h_ly, hμ_eq]
  rw [measureReal_def, measureReal_def, hD_eq]

private lemma restrict_normalizeKernel_eq_on_level_compl {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G : Set 𝕏} (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {x y : 𝕏} (hxG : x ∈ G) (hyG : y ∈ G) {K₀ : ℝ} {A₀ : Set 𝕏} (hA₀ : MeasurableSet A₀)
    (hA₀K : ∀ z ∈ A₀, (R z).real Set.univ ≤ K₀)
    (hA₀_ne : (normalizeKernel R x).real A₀ ≠ (normalizeKernel R y).real A₀)
    {K : ℝ} (hK : 0 ≤ K) :
    let f := fun z : 𝕏 ↦ (R z).real Set.univ
    let c := (∫ u in A₀, f u ∂(normalizeKernel R x) - ∫ u in A₀, f u ∂(normalizeKernel R y)) /
      ((normalizeKernel R x).real A₀ - (normalizeKernel R y).real A₀)
    ∀ {B : Set 𝕏}, MeasurableSet B → B ⊆ G ∩ {z | f z ≤ K} ∩ {z | f z ≠ c} →
      (normalizeKernel R x).real B = (normalizeKernel R y).real B := by
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  have hm_f : Measurable fun z : 𝕏 ↦ (R z).real Set.univ :=
    (R.measurable_coe .univ).ennreal_toReal
  intro f c B hB hB_sub
  have h_lin : ∀ {D : Set 𝕏}, MeasurableSet D → D ⊆ G ∩ {z | f z ≤ K} →
      ∫ v in D, f v ∂(normalizeKernel R x) - ∫ v in D, f v ∂(normalizeKernel R y) =
        c * ((normalizeKernel R x).real D - (normalizeKernel R y).real D) := fun {D} hD hD_sub ↦ by
    have hB0 := B0_norm_diff_eq_zero hθ (le_max_of_le_left hK) ν hR hsymm hA₀ hD
      (fun z hz ↦ (hA₀K z hz).trans (le_max_right K K₀))
      (fun z hz ↦ (hD_sub hz).2.trans (le_max_left K K₀)) hxG hyG
    have hdiff_ne : (normalizeKernel R x).real A₀ - (normalizeKernel R y).real A₀ ≠ 0 :=
      sub_ne_zero.mpr hA₀_ne
    dsimp only [c, f] at hB0 ⊢; field_simp [hdiff_ne]; linarith
  let Bp : Set 𝕏 := B ∩ {z | c < f z}; let Bm : Set 𝕏 := B ∩ {z | f z < c}
  have hBm_meas : MeasurableSet Bm := hB.inter (hm_f measurableSet_Iio)
  have hB_eq : B = Bp ∪ Bm := by
    ext z; simp only [Bp, Bm, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ (lt_or_gt_of_ne (hB_sub hz).2).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      (fun h ↦ Or.inl ⟨hz, h⟩), fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
  have hB_disj : Disjoint Bp Bm := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
    lt_asymm (show c < f _ from h1) (show f _ < c from h2)
  have h_pm : ∀ (D : Set 𝕏) (hD : MeasurableSet D) (s : ℝ), D ⊆ B →
      (∀ z ∈ D, 0 < s * (f z - c)) → (∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D, s * (f z - c) ≤ M) →
      (normalizeKernel R x).real D = (normalizeKernel R y).real D := fun D hD s hDB hpos hbdd ↦ by
    refine withDensity_sub_const_eq_imp_measureReal_eq hR hD
      (measurable_const.mul (hm_f.sub measurable_const)) hpos hbdd fun {S} hS ↦ ?_
    change ∫ v in S ∩ D, s * (f v - c) ∂(normalizeKernel R x) =
      ∫ v in S ∩ D, s * (f v - c) ∂(normalizeKernel R y)
    have hSD_sub : S ∩ D ⊆ G ∩ {z | f z ≤ K} := fun _ hz ↦ (hB_sub (hDB hz.2)).1
    have hlin := h_lin (hS.inter hD) hSD_sub
    have hfx := integrableOn_measureReal_univ_of_bdd hR hK (hS.inter hD)
      (fun z hz ↦ (hSD_sub hz).2) (normalizeKernel R x)
    have hfy := integrableOn_measureReal_univ_of_bdd hR hK (hS.inter hD)
      (fun z hz ↦ (hSD_sub hz).2) (normalizeKernel R y)
    rw [integral_const_mul, integral_const_mul,
      integral_sub hfx (integrableOn_const (measure_ne_top _ _)),
      integral_sub hfy (integrableOn_const (measure_ne_top _ _)),
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul]
    exact congrArg (s * ·) (by dsimp only [f] at hlin; linarith)
  have hBp_eq := h_pm Bp (hB.inter (hm_f measurableSet_Ioi)) 1 (fun _ hz ↦ hz.1)
    (fun _ hz ↦ by simpa using sub_pos.mpr hz.2)
    ⟨max 0 (K - c), le_max_left _ _, fun z hz ↦ by
      simpa using le_max_of_le_right (sub_le_sub_right (hB_sub hz.1).1.2 c)⟩
  have hBm_eq := h_pm Bm hBm_meas (-1) (fun _ hz ↦ hz.1)
    (fun _ hz ↦ by have h := sub_pos.mpr (show f _ < c from hz.2); linarith)
    ⟨max 0 c, le_max_left _ _, fun z _ ↦ by
      have hp := (hR.measureReal_univ_pos z).le
      rw [show -1 * (f z - c) = c - f z from by ring]; exact le_max_of_le_right (sub_le_self c hp)⟩
  rw [hB_eq, measureReal_union hB_disj hBm_meas, measureReal_union hB_disj hBm_meas, hBp_eq, hBm_eq]

private lemma exists_level_agree_compl_of_ne {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G : Set 𝕏} (hG : MeasurableSet G)
    (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {x y : 𝕏} (hxG : x ∈ G) (hyG : y ∈ G) (hRGx : R x Gᶜ = 0) (hRGy : R y Gᶜ = 0)
    (hne : normalizeKernel R x ≠ normalizeKernel R y) :
    ∃ c : ℝ,
      (∀ B : Set 𝕏, MeasurableSet B → B ⊆ G ∩ {z | (R z).real Set.univ ≠ c} →
        (normalizeKernel R x).real B = (normalizeKernel R y).real B) ∧
      (∃ A : Set 𝕏, MeasurableSet A ∧ A ⊆ G ∩ {z | (R z).real Set.univ = c} ∧
        (normalizeKernel R x).real A ≠ (normalizeKernel R y).real A) := by
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  have hm_f : Measurable fun z : 𝕏 ↦ (R z).real Set.univ :=
    (R.measurable_coe .univ).ennreal_toReal
  have hxGc : normalizeKernel R x Gᶜ = 0 := by rw [normalizeKernel_apply]; simp [hRGx]
  have hyGc : normalizeKernel R y Gᶜ = 0 := by rw [normalizeKernel_apply]; simp [hRGy]
  have hexists_A : ∃ (K₀ : ℕ) (A₀ : Set 𝕏), MeasurableSet A₀ ∧
      A₀ ⊆ G ∩ {z | (R z).real Set.univ ≤ (K₀ : ℝ)} ∧
      (normalizeKernel R x).real A₀ ≠ (normalizeKernel R y).real A₀ := by
    by_contra h_all; push Not at h_all
    exact hne (measure_eq_of_bdd_real_eq R hG _ _ hxGc hyGc h_all)
  rcases hexists_A with ⟨K₀, A₀, hA₀_meas, hA₀_sub, hA₀_ne⟩
  let c : ℝ :=
    (∫ u in A₀, (R u).real Set.univ ∂(normalizeKernel R x) -
      ∫ u in A₀, (R u).real Set.univ ∂(normalizeKernel R y)) /
    ((normalizeKernel R x).real A₀ - (normalizeKernel R y).real A₀)
  have hc_all : ∀ B : Set 𝕏, MeasurableSet B → B ⊆ G ∩ {z | (R z).real Set.univ ≠ c} →
      (normalizeKernel R x).real B = (normalizeKernel R y).real B := by
    intro B hB hB_sub
    let s : ℕ → Set 𝕏 := fun K ↦ B ∩ {z | (R z).real Set.univ ≤ (K : ℝ)}
    have h_iUnion : B = ⋃ K : ℕ, s K := by
      ext z; simp only [s, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hz ↦ let ⟨K, hK⟩ := exists_nat_ge ((R z).real Set.univ); ⟨K, hz, hK⟩,
        fun ⟨_, hz, _⟩ ↦ hz⟩
    have h_mono : Monotone s := fun _ _ hab _ ⟨hz, hza⟩ ↦
      ⟨hz, le_trans (show (R _).real Set.univ ≤ _ from hza) (Nat.cast_le.mpr hab)⟩
    have hx_tend := tendsto_measure_iUnion_atTop (μ := normalizeKernel R x) h_mono
    have hy_tend := tendsto_measure_iUnion_atTop (μ := normalizeKernel R y) h_mono
    have h_step : ∀ K : ℕ, normalizeKernel R x (s K) = normalizeKernel R y (s K) := fun K ↦ by
      have hm_set : MeasurableSet (s K) := hB.inter (hm_f measurableSet_Iic)
      have h_real := restrict_normalizeKernel_eq_on_level_compl hθ ν hR hsymm hxG hyG
        hA₀_meas (fun z hz ↦ (hA₀_sub hz).2) hA₀_ne (Nat.cast_nonneg K)
        hm_set (fun _ ⟨hzB, hzK⟩ ↦ ⟨⟨(hB_sub hzB).1, hzK⟩, (hB_sub hzB).2⟩)
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at h_real
    have hx_tend' : Tendsto (fun K ↦ normalizeKernel R y (s K)) atTop
        (𝓝 (normalizeKernel R x (⋃ K, s K))) := by
      simpa only [Function.comp_def, h_step] using hx_tend
    rw [measureReal_def, measureReal_def, h_iUnion, tendsto_nhds_unique hx_tend' hy_tend]
  have hm_eq : MeasurableSet {z | (R z).real Set.univ = c} := hm_f (measurableSet_singleton c)
  have hm_ne : MeasurableSet {z | (R z).real Set.univ ≠ c} := hm_eq.compl
  refine ⟨c, hc_all, A₀ ∩ {z | (R z).real Set.univ = c}, hA₀_meas.inter hm_eq,
    fun z ⟨hzA, hzc⟩ ↦ ⟨(hA₀_sub hzA).1, hzc⟩, fun heq_on_c ↦ ?_⟩
  have heq_on_compl :
      (normalizeKernel R x).real (A₀ ∩ {z | (R z).real Set.univ ≠ c}) =
        (normalizeKernel R y).real (A₀ ∩ {z | (R z).real Set.univ ≠ c}) :=
    hc_all _ (hA₀_meas.inter hm_ne) fun z ⟨hzA, hzc⟩ ↦ ⟨(hA₀_sub hzA).1, hzc⟩
  have h_split : A₀ = (A₀ ∩ {z | (R z).real Set.univ = c}) ∪
      (A₀ ∩ {z | (R z).real Set.univ ≠ c}) := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have h_disj : Disjoint (A₀ ∩ {z | (R z).real Set.univ = c})
      (A₀ ∩ {z | (R z).real Set.univ ≠ c}) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h2 h1
  rw [h_split, measureReal_union h_disj (hA₀_meas.inter hm_ne),
    measureReal_union h_disj (hA₀_meas.inter hm_ne), heq_on_c, heq_on_compl] at hA₀_ne
  exact hA₀_ne rfl

private lemma const_norm_case_q_eq_base {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G G₁ G₂ : Set 𝕏} (hG : MeasurableSet G) (hG_null : ν Gᶜ = 0)
    (hG₁_null : ν G₁ᶜ = 0)
    (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    {x₀ : 𝕏} (hx₀G₂ : x₀ ∈ G₂) (hG₂_sub : G₂ ⊆ G₁) (hG₁_sub : G₁ ⊆ G)
    (hx₀G_null : R x₀ Gᶜ = 0) (hx₀G₁_null : R x₀ G₁ᶜ = 0)
    (hconst : ∀ x ∈ G₁, ∀ y ∈ G₁, normalizeKernel R x = normalizeKernel R y) :
    normalizeKernel R x₀ = ν := by
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  let f : 𝕏 → ℝ := fun z ↦ (R z).real Set.univ
  have hm_f : Measurable f := (R.measurable_coe .univ).ennreal_toReal
  let q : Measure 𝕏 := normalizeKernel R x₀
  have : IsProbabilityMeasure q := inferInstance
  have hx₀G₁ : x₀ ∈ G₁ := hG₂_sub hx₀G₂; have hx₀G : x₀ ∈ G := hG₁_sub hx₀G₁
  have hq_Gc : q Gᶜ = 0 := by dsimp only [q]; rw [normalizeKernel_apply]; simp [hx₀G_null]
  have hq_G₁c : q G₁ᶜ = 0 := by dsimp only [q]; rw [normalizeKernel_apply]; simp [hx₀G₁_null]
  have hsmul_int : ∀ (z : 𝕏) (D : Set 𝕏) (g : 𝕏 → ℝ),
      ∫ w in D, g w ∂(R z) = f z * ∫ w in D, g w ∂(normalizeKernel R z) := fun z D g ↦ by
    have hz_fin := hR.isFiniteMeasure z; have hfz := hR.measureReal_univ_pos z
    have heq : R z = ENNReal.ofReal (f z) • normalizeKernel R z := by
      dsimp only [f]; rw [measureReal_def, ENNReal.ofReal_toReal (hR.measure_univ_ne_top z),
        hR.smul_normalizeKernel z]
    rw [heq, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hfz.le, smul_eq_mul]
  by_contra hq_ne
  have hexists_A : ∃ (K₀ : ℕ) (A : Set 𝕏), MeasurableSet A ∧
      A ⊆ G ∩ {z | f z ≤ (K₀ : ℝ)} ∧ ν.real A ≠ q.real A := by
    by_contra h_all; push Not at h_all
    exact hq_ne (measure_eq_of_bdd_real_eq R hG q ν hq_Gc hG_null fun K D hD hDK ↦
      (h_all K D hD hDK).symm)
  rcases hexists_A with ⟨K₀, A, hA_meas, hA_sub, hA_ne⟩
  have h_lin_E1 : ∀ (K : ℕ), K₀ ≤ K →
      let B := G ∩ {z | f z ≤ (K : ℝ)}
      (ν.real A - q.real A) * (∫ v in B, f v ∂q) =
        (ν.real B - q.real B) * (∫ u in A, f u ∂q) := by
    intro K hKK₀ B
    have hB_meas : MeasurableSet B := hG.inter (hm_f measurableSet_Iic)
    have h_eq1 := (eval_const_prefix_master hθ (Nat.cast_nonneg K) ν hR hsymm
      hA_meas hB_meas (fun z hz ↦ (hA_sub hz).2.trans (Nat.cast_le.mpr hKK₀))
      (fun _ hz ↦ hz.2) hx₀G).2.1
    have hfx₀ := hR.measureReal_univ_pos x₀; have hx₀_fin := hR.isFiniteMeasure x₀
    have hRx₀_real : ∀ D : Set 𝕏, (R x₀).real D = f x₀ * q.real D := fun D ↦ by
      dsimp only [q, f]; rw [normalizeKernel_real_apply]; field_simp [hfx₀.ne']
    have hRu_ae : ∀ (μ : Measure 𝕏) (hμ : μ G₁ᶜ = 0) (D E : Set 𝕏),
        (fun u : 𝕏 ↦ (R u).real E) =ᵐ[μ.restrict D] fun u ↦ f u * q.real E := by
      intro μ hμ D E; refine ae_restrict_of_ae ?_
      filter_upwards [mem_ae_iff.mpr hμ] with u hu
      have huG₁ : u ∈ G₁ := by simpa using hu
      have hfu := hR.measureReal_univ_pos u
      have hq_u : q.real E = (normalizeKernel R u).real E := by
        rw [show q = normalizeKernel R x₀ from rfl, hconst u huG₁ x₀ hx₀G₁]
      rw [hq_u]; dsimp only [f]; rw [normalizeKernel_real_apply]; field_simp [hfu.ne']
    have hRfu_ae_q : ∀ (D E : Set 𝕏),
        (fun u : 𝕏 ↦ ∫ v in E, f v ∂(R u)) =ᵐ[q.restrict D] fun u ↦ f u * ∫ v in E, f v ∂q := by
      intro D E; refine ae_restrict_of_ae ?_
      filter_upwards [mem_ae_iff.mpr hq_G₁c] with u hu
      have huG₁ : u ∈ G₁ := by simpa using hu
      rw [hsmul_int u E f, hconst u huG₁ x₀ hx₀G₁]
    dsimp only at h_eq1
    rw [hsmul_int x₀ B f, hsmul_int x₀ A f, hRx₀_real A, hRx₀_real B,
      hsmul_int x₀ A (fun u ↦ (R u).real B), hsmul_int x₀ B (fun v ↦ (R v).real A),
      hsmul_int x₀ A (fun u ↦ ∫ v in B, f v ∂(R u)),
      hsmul_int x₀ B (fun v ↦ ∫ u in A, f u ∂(R v)),
      integral_congr_ae (hRu_ae ν hG₁_null A B), integral_congr_ae (hRu_ae ν hG₁_null B A),
      integral_congr_ae (hRu_ae q hq_G₁c A B), integral_congr_ae (hRu_ae q hq_G₁c B A),
      integral_congr_ae (hRfu_ae_q A B), integral_congr_ae (hRfu_ae_q B A)] at h_eq1
    simp only [integral_mul_const] at h_eq1
    have hmul : θ * f x₀ * ((ν.real A - q.real A) * (∫ v in B, f v ∂q) -
        (ν.real B - q.real B) * (∫ u in A, f u ∂q)) = 0 := by
      dsimp only [q] at h_eq1 ⊢; linarith
    have h_diff := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hθ.ne' hfx₀.ne')
    linarith
  have h_B_iUnion : G = ⋃ K : ℕ, G ∩ {z | f z ≤ (K : ℝ)} := by
    ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ let ⟨K, hK⟩ := exists_nat_ge (f z); ⟨K, hz, hK⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  have h_B_mono : Monotone fun K : ℕ ↦ G ∩ {z | f z ≤ (K : ℝ)} :=
    fun _ _ hab _ ⟨hz, hza⟩ ↦ ⟨hz, le_trans (show f _ ≤ _ from hza) (Nat.cast_le.mpr hab)⟩
  have h_tend_real : ∀ (μ : Measure 𝕏) [IsProbabilityMeasure μ], μ Gᶜ = 0 →
      Tendsto (fun K : ℕ ↦ μ.real (G ∩ {z | f z ≤ (K : ℝ)})) atTop (𝓝 1) := fun μ _ hGc ↦ by
    have h_t := (ENNReal.tendsto_toReal (by rw [← h_B_iUnion]; exact measure_ne_top μ G)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) h_B_mono)
    have hμG : μ.real G = 1 := by
      have hsum : μ G + μ Gᶜ = μ Set.univ := measure_add_measure_compl hG
      rw [hGc, add_zero, measure_univ] at hsum; simp [measureReal_def, hsum]
    simpa only [Function.comp_def, ← h_B_iUnion, ← measureReal_def, hμG] using h_t
  have hν_B := h_tend_real ν hG_null; have hq_B := h_tend_real q hq_Gc
  obtain ⟨N, hN⟩ :=
    (hq_B.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
  let K₁ : ℕ := max N K₀
  let B₁ : Set 𝕏 := G ∩ {z | f z ≤ (K₁ : ℝ)}
  have hqB₁_ne0 : q B₁ ≠ 0 := fun h0 ↦ by
    have hpos := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hN K₁ (le_max_left _ _))
    change 0 < q.real B₁ at hpos; rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  have hc₀_pos : 0 < ∫ v in B₁, f v ∂q := setIntegral_pos_of_measureReal_pos hR
    (Nat.cast_nonneg K₁) (hG.inter (hm_f measurableSet_Iic)) (fun _ hz ↦ hz.2) q hqB₁_ne0
  have h_rhs_tend : Tendsto (fun K : ℕ ↦
      |(ν.real (G ∩ {z | f z ≤ (K : ℝ)}) - q.real (G ∩ {z | f z ≤ (K : ℝ)})) *
        (∫ u in A, f u ∂q)|) atTop (𝓝 0) := by
    simpa [sub_self, zero_mul] using ((hν_B.sub hq_B).mul_const (∫ u in A, f u ∂q)).abs
  have h_bound : ∀ K : ℕ, K₁ ≤ K →
      |ν.real A - q.real A| * (∫ v in B₁, f v ∂q) ≤
        |(ν.real (G ∩ {z | f z ≤ (K : ℝ)}) - q.real (G ∩ {z | f z ≤ (K : ℝ)})) *
          (∫ u in A, f u ∂q)| := fun K hK_ge ↦ by
    let B_K : Set 𝕏 := G ∩ {z | f z ≤ (K : ℝ)}
    have h_mono_int : ∫ v in B₁, f v ∂q ≤ ∫ v in B_K, f v ∂q :=
      setIntegral_mono_set
        (integrableOn_measureReal_univ_of_bdd hR (Nat.cast_nonneg K)
          (hG.inter (hm_f measurableSet_Iic)) (fun _ hz ↦ hz.2) q)
        (Eventually.of_forall fun v ↦ (hR.measureReal_univ_pos v).le)
        (Eventually.of_forall fun _ ⟨hz1, hz2⟩ ↦ ⟨hz1, le_trans (show f _ ≤ _ from hz2)
          (Nat.cast_le.mpr hK_ge)⟩)
    calc |ν.real A - q.real A| * (∫ v in B₁, f v ∂q)
        ≤ |ν.real A - q.real A| * (∫ v in B_K, f v ∂q) :=
          mul_le_mul_of_nonneg_left h_mono_int (abs_nonneg _)
      _ = |(ν.real A - q.real A) * (∫ v in B_K, f v ∂q)| := by
          rw [abs_mul, abs_of_nonneg (hc₀_pos.le.trans h_mono_int)]
      _ = |(ν.real B_K - q.real B_K) * (∫ u in A, f u ∂q)| := by
          rw [h_lin_E1 K ((le_max_right N K₀).trans hK_ge)]
  have h_zero : |ν.real A - q.real A| * (∫ v in B₁, f v ∂q) = 0 :=
    le_antisymm (ge_of_tendsto h_rhs_tend (eventually_atTop.mpr ⟨K₁, h_bound⟩))
      (mul_nonneg (abs_nonneg _) hc₀_pos.le)
  rcases mul_eq_zero.mp h_zero with hA0 | hc0
  · exact absurd (sub_eq_zero.mp (abs_eq_zero.mp hA0)) hA_ne
  · exact absurd hc0 hc₀_pos.ne'

private lemma unbalanced_nonconst_absurd {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure 𝕏) [IsProbabilityMeasure ν] {R : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R)
    {G G₀ G₁ : Set 𝕏} (hG : MeasurableSet G) (hG₀ : MeasurableSet G₀)
    (hG_null : ν Gᶜ = 0) (hG₀_null : ν G₀ᶜ = 0)
    (hsymm : ∀ (n : ℕ) (xs : Fin n → 𝕏), (∀ i, xs i ∈ G) →
      twoStepMeasure θ ν R xs = (twoStepMeasure θ ν R xs).map Prod.swap)
    (hG₀_sub_null : ∀ u ∈ G₀, R u Gᶜ = 0)
    {x y : 𝕏} (hxG₁ : x ∈ G₁) (hyG₁ : y ∈ G₁) (hG₁_sub : G₁ ⊆ G₀) (hG₀_sub : G₀ ⊆ G)
    (hxG₀_null : R x G₀ᶜ = 0) (hyG₀_null : R y G₀ᶜ = 0)
    (hxy_ne : normalizeKernel R x ≠ normalizeKernel R y) :
    IsBalancedKernel ν R := by
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  let f : 𝕏 → ℝ := fun z ↦ (R z).real Set.univ
  have hm_f : Measurable f := (R.measurable_coe .univ).ennreal_toReal
  have hxG₀ := hG₁_sub hxG₁; have hyG₀ := hG₁_sub hyG₁
  have hxG := hG₀_sub hxG₀; have hyG := hG₀_sub hyG₀
  have hxG_null := hG₀_sub_null x hxG₀; have hyG_null := hG₀_sub_null y hyG₀
  obtain ⟨c, hxy_compl, A, hA_meas, hA_sub, hA_ne⟩ :=
    exists_level_agree_compl_of_ne hθ ν hR hG hsymm hxG hyG hxG_null hyG_null hxy_ne
  have hc_pos : 0 < c := by
    by_contra hc_le
    have h_empty : A = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      intro hz; have hp := hR.measureReal_univ_pos z
      have he : (R z).real Set.univ = c := (hA_sub hz).2
      linarith
    rw [h_empty, measureReal_empty, measureReal_empty] at hA_ne; exact hA_ne rfl
  have hu_eq_x : ∀ u ∈ G₀, ∀ B : Set 𝕏, MeasurableSet B →
      B ⊆ G ∩ {z | f z ≠ c} → (normalizeKernel R u).real B = (normalizeKernel R x).real B := by
    intro u huG₀ B hB hB_sub
    have huG := hG₀_sub huG₀
    by_contra hu_ne
    have hux_ne : normalizeKernel R u ≠ normalizeKernel R x := fun h_eq ↦ hu_ne (by rw [h_eq])
    obtain ⟨c₁, hux_compl, E, hE_meas, hE_sub, hE_ne⟩ :=
      exists_level_agree_compl_of_ne hθ ν hR hG hsymm huG hxG (hG₀_sub_null u huG₀) hxG_null hux_ne
    have hc₁_ne : c₁ ≠ c := fun hc_eq ↦ by
      rw [hc_eq] at hux_compl; exact hu_ne (hux_compl B hB hB_sub)
    have huy_ne : normalizeKernel R u ≠ normalizeKernel R y := fun h_eq ↦
      hA_ne ((hux_compl A hA_meas fun z hz ↦ ⟨(hA_sub hz).1, by
        change (R z).real Set.univ ≠ c₁; rw [(hA_sub hz).2]; exact hc₁_ne.symm⟩).symm.trans
        (by rw [h_eq]))
    obtain ⟨c₂, huy_compl, _⟩ :=
      exists_level_agree_compl_of_ne hθ ν hR hG hsymm huG hyG (hG₀_sub_null u huG₀) hyG_null huy_ne
    have hc₂_eq_c : c₂ = c := by
      by_contra h2c
      exact hA_ne ((hux_compl A hA_meas fun z hz ↦ ⟨(hA_sub hz).1, by
          change (R z).real Set.univ ≠ c₁; rw [(hA_sub hz).2]; exact hc₁_ne.symm⟩).symm.trans
        (huy_compl A hA_meas fun z hz ↦ ⟨(hA_sub hz).1, by
          change (R z).real Set.univ ≠ c₂; rw [(hA_sub hz).2]; exact Ne.symm h2c⟩))
    have hc₂_eq_c₁ : c₂ = c₁ := by
      by_contra h2c₁
      exact hE_ne ((huy_compl E hE_meas fun z hz ↦ ⟨(hE_sub hz).1, by
          change (R z).real Set.univ ≠ c₂; rw [(hE_sub hz).2]; exact Ne.symm h2c₁⟩).trans
        (hxy_compl E hE_meas fun z hz ↦ ⟨(hE_sub hz).1, by
          change (R z).real Set.univ ≠ c; rw [(hE_sub hz).2]; exact hc₁_ne⟩).symm)
    exact hc₁_ne (hc₂_eq_c₁.symm.trans hc₂_eq_c)
  have h_norm_x_zero : ∀ K : ℕ, c ≤ (K : ℝ) →
      ∀ B : Set 𝕏, MeasurableSet B → B ⊆ G ∩ {z | f z ≤ (K : ℝ)} ∩ {z | f z ≠ c} →
      (normalizeKernel R x).real B = 0 := fun K hKc B hB hB_sub ↦ by
    have hA'_meas : MeasurableSet (A ∩ G₀) := hA_meas.inter hG₀
    have hA'_ne : (normalizeKernel R x).real (A ∩ G₀) ≠ (normalizeKernel R y).real (A ∩ G₀) := by
      have h_diff_zero : ∀ z : 𝕏, R z G₀ᶜ = 0 →
          (normalizeKernel R z).real (A ∩ G₀) = (normalizeKernel R z).real A := fun z hz ↦ by
        have hz0 : normalizeKernel R z G₀ᶜ = 0 := by rw [normalizeKernel_apply]; simp [hz]
        rw [measureReal_def, measureReal_def]; conv_rhs => rw [(Set.inter_union_compl A G₀).symm]
        rw [measure_union ((Set.disjoint_left (s := A ∩ G₀) (t := A ∩ G₀ᶜ)).mpr
            fun _ h1 h2 ↦ h2.2 h1.2) (hA_meas.inter hG₀.compl),
          measure_mono_null Set.inter_subset_right hz0, add_zero]
      rw [h_diff_zero x hxG₀_null, h_diff_zero y hyG₀_null]; exact hA_ne
    have hBK : ∀ z ∈ B, f z ≤ (K : ℝ) := fun z hz ↦ (hB_sub hz).1.2
    have hA'K : ∀ z ∈ A ∩ G₀, f z ≤ (K : ℝ) := fun z hz ↦ by
      have : (R z).real Set.univ = c := (hA_sub hz.1).2; change (R z).real Set.univ ≤ _; linarith
    have hqxx := (eval_const_prefix_master hθ (Nat.cast_nonneg K)
      ν hR hsymm hA'_meas hB hA'K hBK hxG).2.2
    have hqyy := (eval_const_prefix_master hθ (Nat.cast_nonneg K)
      ν hR hsymm hA'_meas hB hA'K hBK hyG).2.2
    have hnorm_q : ∀ z ∈ ({x, y} : Set 𝕏),
        (normalizeKernel R z).real (A ∩ G₀) * (∫ v in B, f v ∂(normalizeKernel R z)) +
            (∫ u in A ∩ G₀, f u * (normalizeKernel R u).real B ∂(normalizeKernel R z)) =
          (normalizeKernel R z).real B * (∫ u in A ∩ G₀, f u ∂(normalizeKernel R z)) +
            (∫ v in B, f v * (normalizeKernel R v).real (A ∩ G₀) ∂(normalizeKernel R z)) := by
      intro z hz; have hfz := hR.measureReal_univ_pos z
      have hqz : ((R z).real (A ∩ G₀) * (∫ v in B, f v ∂(R z)) +
            f z * (∫ u in A ∩ G₀, (R u).real B ∂(R z))) -
          ((R z).real B * (∫ u in A ∩ G₀, f u ∂(R z)) +
            f z * (∫ v in B, (R v).real (A ∩ G₀) ∂(R z))) = 0 := by
        rcases hz with rfl | rfl <;> [exact hqxx; exact hqyy]
      have hsmul_norm : ∀ (D : Set 𝕏) (g : 𝕏 → ℝ),
          ∫ w in D, g w ∂(normalizeKernel R z) = (f z)⁻¹ * ∫ w in D, g w ∂(R z) := fun D g ↦ by
        have hz_fin := hR.isFiniteMeasure z
        have heq : normalizeKernel R z = ENNReal.ofReal (f z)⁻¹ • R z := by
          rw [normalizeKernel_apply, ENNReal.ofReal_inv_of_pos hfz, measureReal_def,
            ENNReal.ofReal_toReal (hR.measure_univ_ne_top z)]
        rw [heq, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hfz.le), smul_eq_mul]
      have h_int_prod : ∀ (D E : Set 𝕏) (hD : MeasurableSet D),
          ∫ w in D, (R w).real E ∂(R z) =
            ∫ w in D, f w * (normalizeKernel R w).real E ∂(R z) := fun D E hD ↦
        setIntegral_congr_fun hD fun w _ ↦ by
          have hfw := hR.measureReal_univ_pos w; dsimp only [f]
          rw [normalizeKernel_real_apply]; field_simp [hfw.ne']
      rw [h_int_prod (A ∩ G₀) B hA'_meas, h_int_prod B (A ∩ G₀) hB] at hqz
      rw [normalizeKernel_real_apply, normalizeKernel_real_apply, hsmul_norm B f,
        hsmul_norm (A ∩ G₀) f, hsmul_norm (A ∩ G₀) (fun u ↦ f u * (normalizeKernel R u).real B),
        hsmul_norm B (fun v ↦ f v * (normalizeKernel R v).real (A ∩ G₀))]
      dsimp only [f] at hqz ⊢; field_simp [hfz.ne']; linear_combination hqz
    have hx_q := hnorm_q x (Or.inl rfl); have hy_q := hnorm_q y (Or.inr rfl)
    have hB_in_compl : B ⊆ G ∩ {z | f z ≠ c} := fun z hz ↦ ⟨(hB_sub hz).1.1, (hB_sub hz).2⟩
    have hB_xy : (normalizeKernel R y).real B = (normalizeKernel R x).real B :=
      (hxy_compl B hB hB_in_compl).symm
    have h_restr_eq : (normalizeKernel R y).restrict B = (normalizeKernel R x).restrict B := by
      ext S hS; rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
      have hSB := (hxy_compl (S ∩ B) (hS.inter hB)
        (Set.inter_subset_right.trans hB_in_compl)).symm
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hSB
    have hfA'_eq : ∀ z : 𝕏,
        ∫ u in A ∩ G₀, f u ∂(normalizeKernel R z) = c * (normalizeKernel R z).real (A ∩ G₀) :=
      fun z ↦ by
        rw [integral_congr_ae ((ae_restrict_iff' hA'_meas).mpr
            (Eventually.of_forall fun u hu ↦ (hA_sub hu.1).2)),
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    have h_int_uB : ∀ z : 𝕏,
        ∫ u in A ∩ G₀, f u * (normalizeKernel R u).real B ∂(normalizeKernel R z) =
          c * (normalizeKernel R x).real B * (normalizeKernel R z).real (A ∩ G₀) := fun z ↦ by
      have h_ae : (fun u ↦ f u * (normalizeKernel R u).real B)
          =ᵐ[(normalizeKernel R z).restrict (A ∩ G₀)] fun _ ↦ c * (normalizeKernel R x).real B :=
        (ae_restrict_iff' hA'_meas).mpr (Eventually.of_forall fun u hu ↦ by
          change f u * (normalizeKernel R u).real B = c * (normalizeKernel R x).real B
          rw [show f u = (R u).real Set.univ from rfl, (hA_sub hu.1).2,
            hu_eq_x u hu.2 B hB hB_in_compl])
      rw [integral_congr_ae h_ae, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [hfA'_eq x, h_int_uB x] at hx_q
    rw [hB_xy, h_restr_eq, hfA'_eq y, h_int_uB y] at hy_q
    have h_sub : ((normalizeKernel R x).real (A ∩ G₀) - (normalizeKernel R y).real (A ∩ G₀)) *
        (∫ v in B, f v ∂(normalizeKernel R x)) = 0 := by linarith
    rcases mul_eq_zero.mp h_sub with h_A_zero | h_int_zero
    · exact False.elim (hA'_ne (sub_eq_zero.mp h_A_zero))
    · by_contra hxB_ne0
      have hxB_meas0 : normalizeKernel R x B ≠ 0 := fun h0 ↦
        hxB_ne0 (by rw [measureReal_def, h0, ENNReal.toReal_zero])
      have := setIntegral_pos_of_measureReal_pos hR (Nat.cast_nonneg K) hB hBK
        (normalizeKernel R x) hxB_meas0
      linarith
  have h_norm_x_all : ∀ B : Set 𝕏, MeasurableSet B → B ⊆ G ∩ {z | f z ≠ c} →
      (normalizeKernel R x).real B = 0 := fun B hB hB_sub ↦ by
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge c
    let s : ℕ → Set 𝕏 := fun K ↦ B ∩ {z | f z ≤ ((K + K₀ : ℕ) : ℝ)}
    have h_iUnion : B = ⋃ K : ℕ, s K := by
      ext z; simp only [s, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hz ↦ let ⟨K, hK⟩ := exists_nat_ge (f z);
        ⟨K, hz, hK.trans (Nat.cast_le.mpr (Nat.le_add_right K K₀))⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
    have h_mono : Monotone s := fun _ _ hab _ ⟨hz, hza⟩ ↦
      ⟨hz, le_trans (show f _ ≤ _ from hza) (Nat.cast_le.mpr (Nat.add_le_add_right hab K₀))⟩
    have h_step : ∀ K : ℕ, normalizeKernel R x (s K) = 0 := fun K ↦ by
      have h_real := h_norm_x_zero (K + K₀)
        (hK₀.trans (Nat.cast_le.mpr (Nat.le_add_left K₀ K))) (s K)
        (hB.inter (hm_f measurableSet_Iic))
        (fun _ ⟨hzB, hzK⟩ ↦ ⟨⟨(hB_sub hzB).1, hzK⟩, (hB_sub hzB).2⟩)
      simpa only [measureReal_def, ENNReal.toReal_eq_zero_iff,
        measure_ne_top (normalizeKernel R x) _, or_false] using h_real
    have hx_tend' : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop
        (𝓝 (normalizeKernel R x (⋃ K, s K))) := by
      simpa only [Function.comp_def, h_step] using
        tendsto_measure_iUnion_atTop (μ := normalizeKernel R x) h_mono
    rw [measureReal_def, h_iUnion, tendsto_nhds_unique hx_tend' tendsto_const_nhds,
      ENNReal.toReal_zero]
  let A_c : Set 𝕏 := G ∩ {z | f z = c}
  have hA_c_meas : MeasurableSet A_c := hG.inter (hm_f (measurableSet_singleton c))
  have hm_ne_c : MeasurableSet {z | f z ≠ c} := (hm_f (measurableSet_singleton c)).compl
  have hν_compl_zero : ∀ (K : ℕ), c ≤ (K : ℝ) →
      ν (G ∩ {z | f z ≤ (K : ℝ)} ∩ {z | f z ≠ c}) = 0 := fun K hKc ↦ by
    let B_K : Set 𝕏 := G ∩ {z | f z ≤ (K : ℝ)} ∩ {z | f z ≠ c}
    have hBK_meas : MeasurableSet B_K := (hG.inter (hm_f measurableSet_Iic)).inter hm_ne_c
    by_contra hν_pos
    have h0 := (eval_const_prefix_master hθ (Nat.cast_nonneg K) ν hR hsymm hA_c_meas hBK_meas
      (fun z hz ↦ by have : f z = c := hz.2; linarith) (fun _ hz ↦ hz.1.2) hxG).1
    have h_u_B_zero : ∀ u ∈ G₀, (normalizeKernel R u).real B_K = 0 := fun u huG₀ ↦
      (hu_eq_x u huG₀ B_K hBK_meas fun z hz ↦ ⟨hz.1.1, hz.2⟩).trans
        (h_norm_x_all B_K hBK_meas fun z hz ↦ ⟨hz.1.1, hz.2⟩)
    have hG₀_ae : ∀ᵐ u ∂ν, u ∈ G₀ := mem_ae_iff.mpr hG₀_null
    have hRu_B_ae : (fun u : 𝕏 ↦ (R u).real B_K) =ᵐ[ν.restrict A_c] fun _ ↦ 0 :=
      ae_restrict_of_ae (hG₀_ae.mono fun u huG₀ ↦ by
        have hfu := hR.measureReal_univ_pos u
        have hnorm0 := h_u_B_zero u huG₀
        rw [normalizeKernel_real_apply, div_eq_zero_iff] at hnorm0
        exact hnorm0.resolve_right hfu.ne')
    have hRv_Ac_ae : (fun v : 𝕏 ↦ (R v).real A_c) =ᵐ[ν.restrict B_K] f :=
      ae_restrict_of_ae (hG₀_ae.mono fun v hvG₀ ↦ by
        have hfv := hR.measureReal_univ_pos v
        have h_norm_compl := (hu_eq_x v hvG₀ _ (hG.inter hm_ne_c) Subset.rfl).trans
          (h_norm_x_all _ (hG.inter hm_ne_c) Subset.rfl)
        have h_split : G = A_c ∪ (G ∩ {z | f z ≠ c}) := by
          ext z; simp only [A_c, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        have h_disj : Disjoint A_c (G ∩ {z | f z ≠ c}) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        have h_norm_G : (normalizeKernel R v).real G = 1 := by
          have h_Gc : normalizeKernel R v Gᶜ = 0 := by
            rw [normalizeKernel_apply]; simp [hG₀_sub_null v hvG₀]
          have hsum := measure_add_measure_compl (μ := normalizeKernel R v) hG
          rw [h_Gc, add_zero, measure_univ] at hsum; rw [measureReal_def, hsum, ENNReal.toReal_one]
        rw [h_split, measureReal_union h_disj (hG.inter hm_ne_c), h_norm_compl, add_zero]
          at h_norm_G
        dsimp only [f]; rw [normalizeKernel_real_apply] at h_norm_G
        field_simp [hfv.ne'] at h_norm_G; linarith)
    have hRfu_B_ae : (fun u : 𝕏 ↦ ∫ v in B_K, f v ∂(R u)) =ᵐ[ν.restrict A_c] fun _ ↦ 0 :=
      ae_restrict_of_ae (hG₀_ae.mono fun u huG₀ ↦ by
        have hfu := hR.measureReal_univ_pos u; have hu_fin := hR.isFiniteMeasure u
        have h_norm0 := h_u_B_zero u huG₀
        rw [normalizeKernel_real_apply, div_eq_zero_iff] at h_norm0
        have h_u0 : R u B_K = 0 := by
          simpa only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top (R u) B_K,
            or_false] using h_norm0.resolve_right hfu.ne'
        simp [Measure.restrict_eq_zero.mpr h_u0])
    have hRfv_Ac_ae : (fun v : 𝕏 ↦ ∫ u in A_c, f u ∂(R v)) =ᵐ[ν.restrict B_K]
        fun v ↦ c * f v := by
      filter_upwards [hRv_Ac_ae] with v hv
      have h_ae : f =ᵐ[(R v).restrict A_c] fun _ ↦ c :=
        (ae_restrict_iff' hA_c_meas).mpr (Eventually.of_forall fun _ hu ↦ hu.2)
      rw [integral_congr_ae h_ae, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, hv]
    have hfA_c_eq : ∫ u in A_c, f u ∂ν = c * ν.real A_c := by
      have h_ae : f =ᵐ[ν.restrict A_c] fun _ ↦ c :=
        (ae_restrict_iff' hA_c_meas).mpr (Eventually.of_forall fun _ hu ↦ hu.2)
      rw [integral_congr_ae h_ae, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    dsimp only [f] at h0 hfA_c_eq hRu_B_ae hRfu_B_ae hRv_Ac_ae hRfv_Ac_ae
    rw [integral_congr_ae hRu_B_ae, integral_congr_ae hRfu_B_ae, integral_congr_ae hRv_Ac_ae,
      integral_congr_ae hRfv_Ac_ae, integral_zero, integral_const_mul, hfA_c_eq] at h0
    have h_int_pos := setIntegral_pos_of_measureReal_pos hR (Nat.cast_nonneg K) hBK_meas
      (fun _ hz ↦ hz.1.2) ν hν_pos
    have h_t1 : θ * ((ν.real A_c - 1) * ∫ v in B_K, (R v).real Set.univ ∂ν) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ.le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr measureReal_le_one) h_int_pos.le)
    have h_t2 : 0 ≤ θ * (c * ν.real A_c * ν.real B_K) :=
      mul_nonneg hθ.le (mul_nonneg (mul_nonneg hc_pos.le measureReal_nonneg) measureReal_nonneg)
    have h_t3 := mul_pos hc_pos h_int_pos
    linarith
  have hν_compl_all : ν (G ∩ {z | f z ≠ c}) = 0 := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge c
    have h_iUnion : G ∩ {z | f z ≠ c} =
        ⋃ K : ℕ, G ∩ {z | f z ≤ ((K + K₀ : ℕ) : ℝ)} ∩ {z | f z ≠ c} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hzG, hzc⟩ ↦ let ⟨K, hK⟩ := exists_nat_ge (f z);
        ⟨K, ⟨hzG, hK.trans (Nat.cast_le.mpr (Nat.le_add_right K K₀))⟩, hzc⟩,
        fun ⟨_, ⟨hzG, _⟩, hzc⟩ ↦ ⟨hzG, hzc⟩⟩
    rw [h_iUnion, measure_iUnion_null_iff]
    exact fun K ↦ hν_compl_zero (K + K₀) (hK₀.trans (Nat.cast_le.mpr (Nat.le_add_left K₀ K)))
  exact isBalancedKernel_iff.mpr ⟨c, hc_pos, mem_ae_iff.mpr (measure_mono_null (fun z hzc ↦ by
    by_cases hzG : z ∈ G
    · exact Or.inl ⟨hzG, hzc⟩
    · exact Or.inr hzG) (measure_union_null hν_compl_all hG_null))⟩

/-- Any exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ whose
replacement kernel is not balanced with respect to $\nu$ is necessarily an i.i.d. sequence with
marginal distribution $\nu$. -/
theorem IsMVPS.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hunbal : ¬ IsBalancedKernel ν R) :
    iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR := h.isReplacementKernel
  have : IsMarkovKernel (normalizeKernel R) := hR.isMarkovKernel_normalizeKernel
  obtain ⟨G, hG_meas, hG_null, hsymm⟩ := exists_conull_twoStepMeasure_symm h hexch
  let mkSub : ∀ {S : Set 𝕏}, MeasurableSet S → ν Sᶜ = 0 →
      {T : Set 𝕏 // MeasurableSet T ∧ ν Tᶜ = 0 ∧ T ⊆ S ∧ ∀ x ∈ T, R x Sᶜ = 0} :=
    fun {S} hS hS0 ↦
      ⟨S ∩ {x | R x Sᶜ = 0}, hS.inter ((R.measurable_coe hS.compl) (measurableSet_singleton 0)),
        (by rw [Set.compl_inter]; exact measure_union_null hS0
              (h.ae_apply_eq_zero_of_measure_eq_zero hexch hS.compl hS0)),
        Set.inter_subset_left, fun _ hx ↦ hx.2⟩
  obtain ⟨G₀, hG₀_meas, hG₀_null, hG₀_sub, hG₀_sub_null⟩ := mkSub hG_meas hG_null
  obtain ⟨G₁, hG₁_meas, hG₁_null, hG₁_sub, hG₁_sub_null⟩ := mkSub hG₀_meas hG₀_null
  obtain ⟨G₂, _, hG₂_null, hG₂_sub, hG₂_sub_null⟩ := mkSub hG₁_meas hG₁_null
  have hG₂_nonempty : G₂.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h1 : ν Set.univ = 0 := by rw [← Set.compl_empty, ← h_empty]; exact hG₂_null
    simp at h1
  by_cases hconst_norm : ∀ x ∈ G₁, ∀ y ∈ G₁, normalizeKernel R x = normalizeKernel R y
  · obtain ⟨x₀, hx₀G₂⟩ := hG₂_nonempty
    have hq_eq_nu := const_norm_case_q_eq_base h.theta_pos ν hR hG_meas hG_null hG₁_null
      hsymm hx₀G₂ hG₂_sub (hG₁_sub.trans hG₀_sub) (hG₀_sub_null x₀ (hG₁_sub (hG₂_sub hx₀G₂)))
      (hG₂_sub_null x₀ hx₀G₂) hconst_norm
    have hae_norm : ∀ᵐ x ∂ν, normalizeKernel R x = ν := by
      filter_upwards [mem_ae_iff.mpr hG₁_null] with x hx
      have hxG₁ : x ∈ G₁ := by simpa using hx
      rw [hconst_norm x hxG₁ x₀ (hG₂_sub hx₀G₂), hq_eq_nu]
    exact h.iIndepFun_and_identDistrib_iff.mpr hae_norm
  · push Not at hconst_norm
    rcases hconst_norm with ⟨x, hxG₁, y, hyG₁, hxy_ne⟩
    exact absurd (unbalanced_nonconst_absurd h.theta_pos ν hR hG_meas hG₀_meas hG_null hG₀_null
      hsymm hG₀_sub_null hxG₁ hyG₁ hG₁_sub hG₀_sub (hG₁_sub_null x hxG₁) (hG₁_sub_null y hyG₁)
      hxy_ne) hunbal

/-- Balance-or-i.i.d. dichotomy: every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard
Borel space is either balanced with respect to $\nu$ or i.i.d. with common distribution $\nu$. -/
theorem IsMVPS.isBalancedKernel_or_iIndepFun_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    IsBalancedKernel ν R ∨ (iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P) :=
  by_cases (fun hbal : IsBalancedKernel ν R ↦ Or.inl hbal)
    (fun hunbal ↦ Or.inr (h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel
      hexch hunbal))

/-- Specialization when the normalized replacement kernel is a regular conditional distribution
$\nu(\cdot \mid \mathcal{G})$: if $(X_n)$ is exchangeable and $R$ is not balanced, then every
$A \in \mathcal{G}$ has $\nu(A) \in \{0, 1\}$ and $(X_n)$ is i.i.d. -/
theorem IsMVPS.trivial_and_iIndepFun_of_exchangeable_of_isRegularCondDist [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x)
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X)
    (hunbal : ¬ IsBalancedKernel ν R) :
    (∀ A, MeasurableSet[𝒢] A → ν A = 0 ∨ ν A = 1) ∧
      (iIndepFun X P ∧ ∀ m n, IdentDistrib (X m) (X n) P P) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hiid := h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hunbal
  have hae_κ : ∀ᵐ x ∂ν, κ x = ν := by
    filter_upwards [h.iIndepFun_and_identDistrib_iff.mp hiid, hRκ] with x hx1 hx2; rw [← hx2, hx1]
  refine ⟨fun A hA ↦ ?_, hiid⟩
  have h_lhs : ∫ x in A, (κ x).real A ∂ν = ν.real A * ν.real A := by
    have hae_real : (fun x : 𝕏 ↦ (κ x).real A) =ᵐ[ν.restrict A] fun _ ↦ ν.real A :=
      ae_restrict_of_ae (hae_κ.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [integral_congr_ae hae_real, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have h_rhs : ∫ x in A, (κ x).real A ∂ν = ν.real A := by
    have hAm : MeasurableSet A := h𝒢 _ hA
    have hint_eq : ∫ x in A, (κ x).real A ∂ν =
        ∫ x in A, ν[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ∂ν :=
      setIntegral_congr_ae hAm ((hκ.2 A hAm).mono fun x hx _ ↦ hx)
    rw [hint_eq, setIntegral_condExp h𝒢 (Integrable.indicator (integrable_const 1) hAm) hA,
      ← integral_indicator hAm, Set.indicator_indicator, Set.inter_self, integral_indicator hAm,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have h01 : ν.real A = 0 ∨ ν.real A = 1 := by
    have hfac : ν.real A * (ν.real A - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).elim Or.inl fun h1 ↦ Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · exact Or.inl (by
      simpa only [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top ν A, or_false]
        using h0)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff (ν A)).mp (by simpa [measureReal_def] using h1))

/-- Markov-kernel reformulation: every exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ on a standard
Borel space $\mathbb{X}$ can be equivalently represented as an $\mathrm{MVPS}(\theta^*, \nu, R^*)$
whose replacement kernel $R^*$ is a Markov kernel. -/
theorem IsMVPS.exists_isMarkovKernel_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ (θ' : ℝ) (R' : Kernel 𝕏 𝕏), IsMarkovKernel R' ∧ IsMVPS P X θ' ν R' := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  by_cases hbal : IsBalancedKernel ν R
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    exact ⟨θ / m, normalizeKernel R, h.isReplacementKernel.isMarkovKernel_normalizeKernel,
      h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae⟩
  · exact ⟨θ, Kernel.const 𝕏 ν, inferInstance, h.of_iIndepFun_baseKernel
      (h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hbal)⟩

/-- Explicit witness version of Markov-kernel reformulation: every exchangeable
$\mathrm{MVPS}(\theta, \nu, R)$ admits a Markov replacement kernel $R^*$ that either equals
`normalizeKernel R` (in the balanced case with $\theta^* = \theta / m$) or equals
`Kernel.const 𝕏 ν` (in the i.i.d. case with $\theta^* = \theta$). -/
theorem IsMVPS.exists_isMarkovKernel_and_ae_eq_normalizeKernel_of_exchangeable
    [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ (θ' : ℝ) (R' : Kernel 𝕏 𝕏), IsMarkovKernel R' ∧ IsMVPS P X θ' ν R' ∧
      ∀ᵐ x ∂ν, R' x = normalizeKernel R x := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  by_cases hbal : IsBalancedKernel ν R
  · rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
    exact ⟨θ / m, normalizeKernel R, h.isReplacementKernel.isMarkovKernel_normalizeKernel,
      h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae,
      Eventually.of_forall fun _ ↦ rfl⟩
  · have hiid := h.iIndepFun_and_identDistrib_of_exchangeable_of_not_isBalancedKernel hexch hbal
    refine ⟨θ, Kernel.const 𝕏 ν, inferInstance, h.of_iIndepFun_baseKernel hiid, ?_⟩
    filter_upwards [h.iIndepFun_and_identDistrib_iff.mp hiid] with x hx; simp [hx]

end BalanceDichotomy

/-! ### 3. Balanced Markov-Kernel Symmetry and Fiber Self-Equality Identities -/

section MarkovKernelSymmetry

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- Joint symmetry: for an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ with a Markov replacement
kernel $R$, the composition-product $\nu \otimes_{\mathrm{m}} R$ is symmetric under `Prod.swap`. -/
theorem IsMVPS.compProd_symm_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    [IsMarkovKernel R] (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ν ⊗ₘ R = (ν ⊗ₘ R).map Prod.swap := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : Nonempty 𝕏 := nonempty_of_isProbabilityMeasure ν
  have : IsProbabilityMeasure (ν ⊗ₘ R) := inferInstance
  have : IsProbabilityMeasure ((ν ⊗ₘ R).map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap .univ]; simp⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext ⟨u, v⟩; simp [and_comm],
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA]
  have h_pair := ((exchangeable_iff_predictive_characterization h.measurable_coord).mp hexch).1
  have h_lhs : P.map (fun ω ↦ (X 0 ω, X 1 ω)) (A ×ˢ B) =
      P.map (fun ω ↦ (X 0 ω, X 1 ω)) (B ×ˢ A) := by
    rw [Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1)) (hB.prod hA),
      show (fun ω ↦ (X 0 ω, X 1 ω)) ⁻¹' (B ×ˢ A) = (fun ω ↦ (X 1 ω, X 0 ω)) ⁻¹' (A ×ˢ B)
        from by ext ω; simp [and_comm],
      ← Measure.map_apply ((h.measurable_coord 1).prodMk (h.measurable_coord 0))
        (hA.prod hB), ← h_pair]
  have h_lint : ∫⁻ x in A, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) B ∂ν =
      ∫⁻ x in B, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) A ∂ν := by
    rw [← prefixLaw_two_prod_apply h hA hB, ← prefixLaw_two_prod_apply h hB hA, h_lhs]
  have h_eval : ∀ (E : Set 𝕏),
      (fun x : 𝕏 ↦ mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) E) =
        fun x ↦ (ENNReal.ofReal θ + 1)⁻¹ * (ENNReal.ofReal θ * ν E + R x E) := fun E ↦ by
    ext x; rw [mvpsPredictiveKernel_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, measure_univ,
      mul_one]
  have h_c_ne0 : (ENNReal.ofReal θ + 1)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩).ne
  have h_c_ne_top : (ENNReal.ofReal θ + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr h.theta_pos) le_self_add))
  rw [h_eval B, h_eval A, lintegral_const_mul' _ _ h_c_ne_top, lintegral_const_mul' _ _ h_c_ne_top,
    lintegral_add_left measurable_const _, lintegral_add_left measurable_const _,
    setLIntegral_const, setLIntegral_const] at h_lint
  have h_cancel := (ENNReal.mul_right_inj h_c_ne0 h_c_ne_top).mp h_lint
  have h_term_lt_top : ENNReal.ofReal θ * ν B * ν A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top _ _)
  rw [show ENNReal.ofReal θ * ν A * ν B = ENNReal.ofReal θ * ν B * ν A by ring] at h_cancel
  exact ((ENNReal.add_right_inj h_term_lt_top).mp h_cancel.symm).symm

/-- Iterated fiber symmetry: for an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ with a Markov
replacement kernel $R$, for $\nu$-almost every $x \in \mathbb{X}$, the iterated measure
$R_x \otimes_{\mathrm{m}} R$ is symmetric under `Prod.swap`. -/
theorem IsMVPS.ae_iter_compProd_symm_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    [IsMarkovKernel R] (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∀ᵐ x ∂ν, R x ⊗ₘ R = (R x ⊗ₘ R).map Prod.swap := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  obtain ⟨G, hG_meas, hG_null, hsymm⟩ := exists_conull_twoStepMeasure_symm h hexch
  filter_upwards [mem_ae_iff.mpr hG_null] with x hx
  have hxG : x ∈ G := by simpa using hx
  have : IsProbabilityMeasure (R x ⊗ₘ R) := inferInstance
  have : IsProbabilityMeasure ((R x ⊗ₘ R).map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap .univ]; simp⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A from by ext ⟨u, v⟩; simp [and_comm],
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA]
  have hAK : ∀ z ∈ A, (R z).real Set.univ ≤ 1 := fun z _ ↦ by simp [probReal_univ]
  have hBK : ∀ z ∈ B, (R z).real Set.univ ≤ 1 := fun z _ ↦ by simp [probReal_univ]
  have hqxx := (eval_const_prefix_master h.theta_pos zero_le_one ν h.isReplacementKernel
    hsymm hA hB hAK hBK hxG).2.2
  have h_const_one : ∀ D : Set 𝕏, ∫ v in D, (R v).real Set.univ ∂(R x) = (R x).real D := fun D ↦ by
    rw [show (fun v : 𝕏 ↦ (R v).real Set.univ) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ probReal_univ,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  dsimp only at hqxx; rw [h_const_one B, h_const_one A, probReal_univ, one_mul] at hqxx
  have h_real_eq : ∫ u in A, (R u).real B ∂(R x) = ∫ v in B, (R v).real A ∂(R x) := by linarith
  have h_lint_real : ∀ (D E : Set 𝕏), MeasurableSet E →
      (∫ u in D, (R u).real E ∂(R x)) = (∫⁻ u in D, R u E ∂(R x)).toReal := fun D E hE ↦ by
    rw [← integral_toReal (R.measurable_coe hE).aemeasurable.restrict
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]; rfl
  have h_ne_top : ∀ D E : Set 𝕏, ∫⁻ u in D, R u E ∂(R x) ≠ ∞ := fun D E ↦
    ne_of_lt (lt_of_le_of_lt (setLIntegral_mono_ae aemeasurable_const
      (Eventually.of_forall fun _ _ ↦ prob_le_one)) (by simp [measure_lt_top]))
  rw [h_lint_real A B hB, h_lint_real B A hA] at h_real_eq
  exact (ENNReal.toReal_eq_toReal_iff' (h_ne_top A B) (h_ne_top B A)).mp h_real_eq

/-- Fiberwise self-equality: for an exchangeable $\mathrm{MVPS}(\theta, \nu, R)$ with a Markov
replacement kernel $R$, there exists a measurable $\nu$-conull set $C \subseteq \mathbb{X}$ such
that for every $x \in C$, $R_x \otimes_{\mathrm{m}} R = R_x \times R_x$ and $R_y = R_x$ for
$R_x$-almost every $y$. -/
theorem IsMVPS.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    [IsMarkovKernel R] (h : IsMVPS P X θ ν R) (hexch : TauCeti.Probability.Exchangeable P X) :
    ∃ C : Set 𝕏, MeasurableSet C ∧ ν Cᶜ = 0 ∧
      ∀ x ∈ C, R x ⊗ₘ R = (R x).prod (R x) ∧ ∀ᵐ y ∂(R x), R y = R x := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have h_joint := h.compProd_symm_of_exchangeable hexch
  have h_iter := h.ae_iter_compProd_symm_of_exchangeable hexch
  have h_rect_symm : ∀ (A B C : Set 𝕏), MeasurableSet A → MeasurableSet B → MeasurableSet C →
      ∫⁻ x in A, (R x ⊗ₘ R) (B ×ˢ C) ∂ν = ∫⁻ x in A, (R x).prod (R x) (B ×ˢ C) ∂ν := by
    intro A B C hA hB hC
    have h_iter_eval : ∀ (D E : Set 𝕏), MeasurableSet D → MeasurableSet E →
        (fun x : 𝕏 ↦ ∫⁻ y in D, R y E ∂(R x)) =ᵐ[ν] fun x ↦ ∫⁻ z in E, R z D ∂(R x) :=
      fun D E hD hE ↦ h_iter.mono fun x hx ↦ by
        have h_eq := congrArg (fun μ : Measure (𝕏 × 𝕏) ↦ μ (D ×ˢ E)) hx
        rwa [Measure.map_apply measurable_swap (hD.prod hE),
          show Prod.swap ⁻¹' (D ×ˢ E) = E ×ˢ D from by ext ⟨u, v⟩; simp [and_comm],
          Measure.compProd_apply_prod hD hE, Measure.compProd_apply_prod hE hD] at h_eq
    have h_swap_xz : ∀ (D E F : Set 𝕏), MeasurableSet D → MeasurableSet E → MeasurableSet F →
        ∫⁻ x in D, (∫⁻ z in F, R z E ∂(R x)) ∂ν = ∫⁻ z in F, R z E * R z D ∂ν :=
      fun D E F hD hE hF ↦ by
        let g : 𝕏 × 𝕏 → ℝ≥0∞ := fun p ↦
          (D.indicator (fun _ ↦ 1) p.1) * (F.indicator (fun _ ↦ 1) p.2) * R p.2 E
        have hg : Measurable g := ((measurable_const.indicator hD).comp measurable_fst).mul
          ((measurable_const.indicator hF).comp measurable_snd) |>.mul
          ((R.measurable_coe hE).comp measurable_snd)
        have hlhs : ∫⁻ p, g p ∂(ν ⊗ₘ R) = ∫⁻ x in D, (∫⁻ z in F, R z E ∂(R x)) ∂ν := by
          rw [Measure.lintegral_compProd hg]
          simp_rw [show ∀ x : 𝕏, ∫⁻ z, g (x, z) ∂(R x) =
              D.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ∫⁻ z in F, R z E ∂(R x) from fun x ↦ by
            dsimp only [g]; simp_rw [mul_assoc]
            rw [lintegral_const_mul' _ _ (by by_cases hx : x ∈ D <;> simp [hx]),
              ← lintegral_indicator hF]; congr 2; ext z; by_cases hz : z ∈ F <;> simp [hz]]
          rw [← lintegral_indicator hD]; congr 1; ext x; by_cases hx : x ∈ D <;> simp [hx]
        have hrhs : ∫⁻ p, g p.swap ∂(ν ⊗ₘ R) = ∫⁻ z in F, R z E * R z D ∂ν := by
          change ∫⁻ p, (g ∘ Prod.swap) p ∂(ν ⊗ₘ R) = _
          rw [Measure.lintegral_compProd (hg.comp measurable_swap)]
          simp_rw [show ∀ z : 𝕏, ∫⁻ x, (g ∘ Prod.swap) (z, x) ∂(R z) =
              F.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * (R z E * R z D) from fun z ↦ by
            dsimp only [Function.comp_apply, g, Prod.swap]
            have hc : F.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * R z E ≠ ∞ :=
              ENNReal.mul_ne_top (by by_cases hz : z ∈ F <;> simp [hz]) (measure_ne_top _ _)
            rw [show (fun x ↦ D.indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
                  F.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * R z E) =
                fun x ↦ (F.indicator (fun _ ↦ 1) z * R z E) * D.indicator (fun _ ↦ 1) x
                from by ext x; ring,
              lintegral_const_mul' _ _ hc, lintegral_indicator hD, setLIntegral_one]; ring]
          rw [← lintegral_indicator hF]; congr 1; ext z; by_cases hz : z ∈ F <;> simp [hz]
        rw [← hlhs, ← hrhs]; conv_lhs => rw [h_joint]; rw [lintegral_map hg measurable_swap]
    exact (setLIntegral_congr_fun hA fun x _ ↦ Measure.compProd_apply_prod hB hC).trans
      ((setLIntegral_congr_fun_ae hA ((h_iter_eval B C hB hC).mono fun _ h _ ↦ h)).trans
      ((h_swap_xz A B C hA hB hC).trans ((setLIntegral_congr_fun hC fun z _ ↦ mul_comm _ _).trans
      ((h_swap_xz B A C hB hA hC).symm.trans
      ((setLIntegral_congr_fun_ae hB ((h_iter_eval C A hC hA).mono fun _ h _ ↦ h)).trans
      ((h_swap_xz B C A hB hC hA).trans
      (setLIntegral_congr_fun hA fun x _ ↦ by rw [Measure.prod_prod, mul_comm])))))))
  have h_comp_meas : ∀ (B C : Set 𝕏), MeasurableSet B → MeasurableSet C →
      Measurable fun x : 𝕏 ↦ (R x ⊗ₘ R) (B ×ˢ C) := fun B C hB hC ↦ by
    rw [show (fun x : 𝕏 ↦ (R x ⊗ₘ R) (B ×ˢ C)) =
        fun x ↦ ∫⁻ y, (Set.univ ×ˢ B).indicator (fun p : 𝕏 × 𝕏 ↦ R p.2 C) (x, y) ∂(R x) from by
      ext x; rw [Measure.compProd_apply_prod hB hC, ← lintegral_indicator hB]
      congr 1; ext y; by_cases hy : y ∈ B <;> simp [hy]]
    exact Measurable.lintegral_kernel_prod_right'
      (((R.measurable_coe hC).comp measurable_snd).indicator (MeasurableSet.univ.prod hB))
  have h_ae_rect : ∀ (B C : Set 𝕏), MeasurableSet B → MeasurableSet C →
      ∀ᵐ x ∂ν, (R x ⊗ₘ R) (B ×ˢ C) = (R x).prod (R x) (B ×ˢ C) := fun B C hB hC ↦
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h_comp_meas B C hB hC)
      (by simp_rw [Measure.prod_prod]; exact (R.measurable_coe hB).mul (R.measurable_coe hC))
      fun A hA _ ↦ h_rect_symm A B C hA hB hC
  let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
  have hC₁_gen : MeasurableSpace.generateFrom C₁ = (inferInstance : MeasurableSpace 𝕏) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
    · rintro A (rfl | hA); · exact MeasurableSet.univ
      · exact measurableSet_countableGeneratingSet hA
    · rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
  let 𝒜 := generateSetAlgebra C₁
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra (countable_countableGeneratingSet.insert Set.univ)).to_subtype
  have h𝒜_meas : ∀ A : 𝒜, MeasurableSet A.1 := fun A ↦ by
    change MeasurableSet[(inferInstance : MeasurableSpace 𝕏)] A.1
    rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  let C_alg : Set 𝕏 := ⋂ p : 𝒜 × 𝒜,
    {x | (R x ⊗ₘ R) (p.1.1 ×ˢ p.2.1) = (R x).prod (R x) (p.1.1 ×ˢ p.2.1)}
  have hC_alg_null : ν C_algᶜ = 0 := by
    have hae_all := ae_all_iff.mpr fun p : 𝒜 × 𝒜 ↦ h_ae_rect p.1.1 p.2.1 (h𝒜_meas p.1) (h𝒜_meas p.2)
    rwa [show C_algᶜ = {x | ¬ ∀ p : 𝒜 × 𝒜,
      (R x ⊗ₘ R) (p.1.1 ×ˢ p.2.1) = (R x).prod (R x) (p.1.1 ×ˢ p.2.1)} by ext x; simp [C_alg]]
  have hgen_rect : MeasurableSpace.generateFrom {S : Set (𝕏 × 𝕏) | ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, S = A ×ˢ B} =
      (inferInstance : MeasurableSpace (𝕏 × 𝕏)) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (sup_le ?_ ?_)
    · rintro _ ⟨A, hA, B, hB, rfl⟩; exact (h𝒜_meas ⟨A, hA⟩).prod (h𝒜_meas ⟨B, hB⟩)
    · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace 𝕏) ≤ _
      rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
      exact MeasurableSpace.generateFrom_le fun A hA ↦
        MeasurableSpace.measurableSet_generateFrom ⟨A, hA, Set.univ,
          self_subset_generateSetAlgebra (Set.mem_insert _ _), by ext ⟨x, y⟩; simp⟩
    · change MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace 𝕏) ≤ _
      rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
      exact MeasurableSpace.generateFrom_le fun B hB ↦
        MeasurableSpace.measurableSet_generateFrom ⟨Set.univ,
          self_subset_generateSetAlgebra (Set.mem_insert _ _), B, hB, by ext ⟨x, y⟩; simp⟩
  refine ⟨C_alg, MeasurableSet.iInter fun p ↦ measurableSet_eq_fun
      (h_comp_meas p.1.1 p.2.1 (h𝒜_meas p.1) (h𝒜_meas p.2))
      (by simp_rw [Measure.prod_prod]
          exact (R.measurable_coe (h𝒜_meas p.1)).mul (R.measurable_coe (h𝒜_meas p.2))),
    hC_alg_null, fun x hx ↦ ?_⟩
  have h_comp_eq : R x ⊗ₘ R = (R x).prod (R x) := by
    have : IsProbabilityMeasure (R x ⊗ₘ R) := inferInstance
    have : IsProbabilityMeasure ((R x).prod (R x)) := inferInstance
    refine ext_of_generate_finite _ hgen_rect.symm ?_ ?_ (by simp [measure_univ])
    · rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
      exact ⟨A1 ∩ A2, isSetAlgebra_generateSetAlgebra.inter_mem hA1 hA2,
        B1 ∩ B2, isSetAlgebra_generateSetAlgebra.inter_mem hB1 hB2, Set.prod_inter_prod⟩
    · rintro _ ⟨A, hA, B, hB, rfl⟩; exact Set.mem_iInter.mp hx (⟨A, hA⟩, ⟨B, hB⟩)
  refine ⟨h_comp_eq, ?_⟩
  rw [(Measure.compProd_const (μ := R x) (ν := R x)).symm] at h_comp_eq
  filter_upwards [(Kernel.compProd_eq_iff (μ := R x) (κ := R) (η := Kernel.const 𝕏 (R x))).mp
    h_comp_eq] with y hy; simpa using hy

end MarkovKernelSymmetry

end Papers.arxiv_2305_10083
