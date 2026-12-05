module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Bergqvist, "Necessary conditions on
   the support of RP-measures", arXiv:2304.03072 (v1), https://arxiv.org/abs/2304.03072v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.DecreasingGraph
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.RPMeasure
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# $L^2$ and Uniform Density of $A_{\vec{0}}(\mathbb{T}^n)$ on Supports Avoiding RP-Measures

This module formalizes Section 3 of Linus Bergqvist, *Necessary conditions on the support of
RP-measures* (`arXiv:2304.03072v1`):
* the Helson--Lowdenslager orthogonal-projection construction producing a non-zero positive
  annihilating measure $\nu = |g - F|^2 \, d\mu \in A_{\vec{0}}(\mathbb{T}^n)^\perp$ supported in
  $S$ whenever some $g \in A(\mathbb{T}^n)$ fails to lie in the $L^2(\mu)$-closure of
  $A_{\vec{0}}(\mathbb{T}^n)$, together with its $n = 2$ positive RP-measure pushforward
  counterpart;
* equality of the $L^2(\mu)$-closures of $A_{\vec{0}}(\mathbb{T}^n)$ and $A(\mathbb{T}^n)$ and
  full $L^2(\mu)$-density of $A_{\vec{0}}(\mathbb{T}^n)$ for every finite Borel measure $\mu$
  supported in a subset $S \subseteq \mathbb{T}^n$ that contains the support of no non-zero
  positive measure in $A_{\vec{0}}(\mathbb{T}^n)^\perp$;
* vanishing of every complex annihilating measure $\mu \in A_{\vec{0}}(\mathbb{T}^n)^\perp$ whose
  total variation is supported in such a set $S$, and the resulting uniform density of
  $A_{\vec{0}}(\mathbb{T}^n)|_S$ in $C(S, \mathbb{C})$ for compact $S \subseteq \mathbb{T}^n$;
* uniform density of $A_{\vec{0}}(\mathbb{T}^2)|_{T_2(S)}$ in $C(T_2(S), \mathbb{C})$ for every
  compact subset $S \subseteq \mathbb{T}^2$ containing the support of no non-zero positive
  RP-measure, together with intended-domain non-vacuity witnesses on the infinite diagonal curve
  $K_+ = \{(\zeta, \zeta) : \zeta \in \mathbb{T}\}$ and its anti-diagonal image $T_2(K_+)$.

As noted in `main.tex` (lines 416--417), all results preceding the final $n = 2$ RP-measure
corollary hold in arbitrary dimension $n \in \mathbb{N}$ and are formalized at that generality.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2304_03072` (`Papers.arxiv_2304_03072.*`):
* `exists_posAnnihilatingMeasure_of_toLp_notMem_closure`,
  `exists_posRPMeasure_two_of_toLp_notMem_closure`: constructive sharpness remarks generating
  non-zero positive $A_{\vec{0}}$-annihilating measures (and, for $n = 2$, positive RP-measures)
  from $L^2(\mu)$-separation.
* `topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_polydiscBoundaryAlg`: $L^2(\mu)$ closure
  equality between $A_{\vec{0}}(\mathbb{T}^n)$ and $A(\mathbb{T}^n)$.
* `topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_top`,
  `dense_toLp_polydiscZeroAxesSubmodule`: density of $A_{\vec{0}}(\mathbb{T}^n)$ in $L^2(\mu)$.
* `eq_zero_of_isAnnihilatingMeasure_polydiscZeroAxesSubmodule_of_support_subset`: uniqueness of
  complex annihilating measures of $A_{\vec{0}}(\mathbb{T}^n)$ supported in $S$.
* `dense_restrict_polydiscZeroAxesSubmodule`, `exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt`:
  uniform density of $A_{\vec{0}}(\mathbb{T}^n)|_S$ in $C(S, \mathbb{C})$.
* `dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure`,
  `exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt_of_no_posRPMeasure`: uniform density of
  $A_{\vec{0}}(\mathbb{T}^2)|_{T_2(S)}$ in $C(T_2(S), \mathbb{C})$ when $S \subseteq \mathbb{T}^2$
  supports no non-zero positive RP-measure.
* `infinite_polytorusDiagTwo`, `not_support_subset_polytorusDiagTwo_of_isPosRPMeasure`,
  `dense_restrict_polytorusLastConj_polytorusDiagTwo`,
  `isCompact_and_infinite_and_no_posAnnihilatingMeasure_polytorusAntiDiag`: intended-domain
  non-vacuity witnesses on `Complex.polytorusDiagTwo` and its anti-diagonal image.

## Source correspondence

In `main.tex` (`arXiv:2304.03072v1`, Section 3, lines 406--508),
all inside `namespace Papers.arxiv_2304_03072`:
* `\label{A_00 closure contains A}` (Lemma 7, lines 420--435):
  `topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_polydiscBoundaryAlg`.
* Sharpness remark after Lemma 7 (lines 437--444):
  `exists_posAnnihilatingMeasure_of_toLp_notMem_closure`,
  `exists_posRPMeasure_two_of_toLp_notMem_closure`.
* `\label{A_00 dense L^2(mu)}` (Lemma 8, lines 446--465):
  `topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_top`,
  `dense_toLp_polydiscZeroAxesSubmodule`.
* `\label{A_00 uniformly dense}` (Theorem 5 and complex-annihilator step, lines 477--501):
  `eq_zero_of_isAnnihilatingMeasure_polydiscZeroAxesSubmodule_of_support_subset`,
  `dense_restrict_polydiscZeroAxesSubmodule`, `exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt`.
* Theorem 6 (lines 504--506):
  `dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure`,
  `exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt_of_no_posRPMeasure`.

## Formalization Notes

In `main.tex` (`arXiv:2304.03072v1`, line 505, Theorem 6), the prose
omits the qualifier "non-zero" when writing "no positive RP-measure has support contained in $S$";
because the zero measure satisfies $\mathrm{supp}(0) = \emptyset \subseteq S$ for every set $S$,
the intended hypothesis excludes $\mu = 0$, matching Theorem 5 (line 478) and Lemma 2 (line 258).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_03072

open Complex Filter MeasureTheory Metric PaperLib.PolydiscBoundary Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Bounded Multiplication Operators and Measure-Support Pushforwards -/

section Helpers

private lemma memLp_mul_continuousMap {n : ℕ} (μ : Measure (Fin n → Circle))
    (f : C(Fin n → Circle, ℂ)) (h : Lp ℂ 2 μ) :
    MemLp (fun ζ ↦ f ζ * h ζ) 2 μ :=
  (Lp.memLp h).of_le_mul (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (ae_of_all _ fun ζ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm ζ) (norm_nonneg _))

private def mulContinuousLM {n : ℕ} (μ : Measure (Fin n → Circle))
    (f : C(Fin n → Circle, ℂ)) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun h := (memLp_mul_continuousMap μ f h).toLp (fun ζ ↦ f ζ * h ζ)
  map_add' h₁ h₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_mul_continuousMap μ f (h₁ + h₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_continuousMap μ f h₁).toLp _)
        ((memLp_mul_continuousMap μ f h₂).toLp _),
      (memLp_mul_continuousMap μ f h₁).coeFn_toLp,
      (memLp_mul_continuousMap μ f h₂).coeFn_toLp,
      Lp.coeFn_add h₁ h₂] with ζ ha hadd h1 h2 h12
    rw [ha, hadd, Pi.add_apply, h1, h2, h12, Pi.add_apply, mul_add]
  map_smul' c h := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_mul_continuousMap μ f (c • h)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_continuousMap μ f h).toLp _),
      (memLp_mul_continuousMap μ f h).coeFn_toLp,
      Lp.coeFn_smul c h] with ζ hc hsmul hh hch
    simp only [RingHom.id_apply]
    rw [hc, hsmul, Pi.smul_apply, hh, hch, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private def mulContinuousCLM {n : ℕ} (μ : Measure (Fin n → Circle))
    (f : C(Fin n → Circle, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (mulContinuousLM μ f).mkContinuous ‖f‖ fun h ↦ by
    change ‖(memLp_mul_continuousMap μ f h).toLp (fun ζ ↦ f ζ * h ζ)‖ ≤ ‖f‖ * ‖h‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle : eLpNorm (fun ζ ↦ f ζ * h ζ) 2 μ ≤ ENNReal.ofReal ‖f‖ * eLpNorm h 2 μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
        (ae_of_all _ fun ζ ↦ by
          dsimp only [Pi.mul_apply]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm ζ) (norm_nonneg _)) 2
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f)] at hreal

private lemma coeFn_mulContinuousCLM {n : ℕ} (μ : Measure (Fin n → Circle))
    (f : C(Fin n → Circle, ℂ)) (h : Lp ℂ 2 μ) :
    mulContinuousCLM μ f h =ᵐ[μ] fun ζ ↦ f ζ * h ζ :=
  (memLp_mul_continuousMap μ f h).coeFn_toLp

private lemma mulContinuousCLM_toLp {n : ℕ} (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ]
    (f g : C(Fin n → Circle, ℂ)) :
    mulContinuousCLM μ f (ContinuousMap.toLp 2 μ ℂ g) = ContinuousMap.toLp 2 μ ℂ (f * g) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_mulContinuousCLM μ f (ContinuousMap.toLp 2 μ ℂ g),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (f * g)] with ζ hm hg hfg
  rw [hm, hg, hfg, ContinuousMap.mul_apply]

private lemma star_mul_polytorusDiagChar_eq_one (n : ℕ) :
    star (polytorusDiagChar n) * polytorusDiagChar n = 1 := by
  ext ζ
  change star (polytorusDiagChar n ζ) * polytorusDiagChar n ζ = 1
  rw [Complex.star_def, Complex.conj_mul', norm_polytorusDiagChar_apply]
  norm_num

private lemma map_polytorusLastConj_involutive {n : ℕ} (ν : Measure (Fin n → Circle)) :
    Measure.map (polytorusLastConj n)
      (Measure.map (polytorusLastConj n) ν) = ν := by
  have hm : Measurable (polytorusLastConj n) :=
    (polytorusLastConj n).continuous.measurable
  rw [Measure.map_map hm hm,
    show (polytorusLastConj n) ∘ (polytorusLastConj n) = id from
      funext (polytorusLastConj_apply_polytorusLastConj n),
    Measure.map_id]

private lemma support_map_polytorusLastConj {n : ℕ} (ν : Measure (Fin n → Circle)) :
    (Measure.map (polytorusLastConj n) ν).support =
      polytorusLastConj n ⁻¹' ν.support := by
  have hm : Measurable (polytorusLastConj n) :=
    (polytorusLastConj n).continuous.measurable
  ext ζ
  simp only [Measure.support_eq_forall_isOpen, mem_ofPred_eq, mem_preimage]
  refine ⟨fun h U hU_mem hU_open ↦ ?_, fun h U hU_mem hU_open ↦ ?_⟩
  · have hopen' : IsOpen (polytorusLastConj n ⁻¹' U) :=
      hU_open.preimage (polytorusLastConj n).continuous
    have hmem' : ζ ∈ polytorusLastConj n ⁻¹' U := hU_mem
    have hpos := h (polytorusLastConj n ⁻¹' U) hmem' hopen'
    rw [Measure.map_apply hm hopen'.measurableSet] at hpos
    convert hpos using 2
    ext η
    simp
  · rw [Measure.map_apply hm hU_open.measurableSet]
    exact h (polytorusLastConj n ⁻¹' U) (by simpa using hU_mem)
      (hU_open.preimage (polytorusLastConj n).continuous)

end Helpers

/-! ### Helson--Lowdenslager Projection Construction and Sharpness -/

/-- If $\mu$ is a finite positive Borel measure on $\mathbb{T}^n$ with $\mathrm{supp}(\mu) \subseteq
S$ and $g \in A(\mathbb{T}^n)$ does not lie in the $L^2(\mu)$-closure of
$A_{\vec{0}}(\mathbb{T}^n)$, then $|g - F|^2 \, d\mu$ (where $F$ is the orthogonal projection of
$g$ onto that closure) is a non-zero positive Borel measure supported in $S$ that annihilates
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem exists_posAnnihilatingMeasure_of_toLp_notMem_closure {n : ℕ}
    {S : Set (Fin n → Circle)} {μ : Measure (Fin n → Circle)} [IsFiniteMeasure μ]
    (hμS : μ.support ⊆ S) {g : C(Fin n → Circle, ℂ)} (hg : g ∈ polydiscBoundaryAlg n)
    (hnot : ContinuousMap.toLp 2 μ ℂ g ∉
      ((polydiscZeroAxesSubmodule n).map
        (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure) :
    ∃ ν : Measure (Fin n → Circle), ν ≠ 0 ∧ ν.support ⊆ S ∧
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν := by
  let M₀ : Submodule ℂ (Lp ℂ 2 μ) :=
    (polydiscZeroAxesSubmodule n).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let B : Submodule ℂ (Lp ℂ 2 μ) := M₀.topologicalClosure
  have hB_closed : IsClosed (B : Set (Lp ℂ 2 μ)) := M₀.isClosed_topologicalClosure
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let g₂ : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ g
  let F : Lp ℂ 2 μ := B.starProjection g₂
  let h : Lp ℂ 2 μ := g₂ - F
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr fun heq ↦ hnot (by
    change g₂ ∈ B
    rw [heq]
    exact B.starProjection_apply_mem g₂)
  have hh_sq_int : Integrable (fun ζ ↦ ‖h ζ‖ ^ 2) μ := (Lp.memLp h).norm.integrable_sq
  let w : (Fin n → Circle) → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (‖h ζ‖ ^ 2)
  let ν : Measure (Fin n → Circle) := μ.withDensity w
  have hν_univ : ν Set.univ = ENNReal.ofReal (∫ ζ, ‖h ζ‖ ^ 2 ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hh_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have hint_pos : 0 < ∫ ζ, ‖h ζ‖ ^ 2 ∂μ := by
    have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh_ne)
    have hcongr : (fun ζ ↦ ⟪h ζ, h ζ⟫_ℂ) = fun ζ ↦ Complex.ofRealCLM (‖h ζ‖ ^ 2) := by
      ext ζ
      change ⟪h ζ, h ζ⟫_ℂ = ((‖h ζ‖ ^ 2 : ℝ) : ℂ)
      rw [inner_self_eq_norm_sq_to_K]
      simp
    have hinner_eq : ⟪h, h⟫_ℂ = ((∫ ζ, ‖h ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [L2.inner_def, hcongr, Complex.ofRealCLM.integral_comp_comm hh_sq_int]
      rfl
    have hre := congrArg RCLike.re hinner_eq
    simp only [inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re] at hre
    linarith
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ν Set.univ := hν_univ ▸ ENNReal.ofReal_pos.mpr hint_pos
    simp [h0] at hpos
  have hν_supp : ν.support ⊆ S := (withDensity_absolutelyContinuous μ w).support_mono.trans hμS
  refine ⟨ν, hν_ne, hν_supp, hν_fin, fun f hf ↦ ?_⟩
  let M_f : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulContinuousCLM μ f
  have hMf_B : ∀ u ∈ B, M_f u ∈ B := by
    change B ≤ B.comap M_f.toLinearMap
    refine M₀.topologicalClosure_minimal ?_ (hB_closed.preimage M_f.continuous)
    rintro _ ⟨k, hk, rfl⟩
    change M_f (ContinuousMap.toLp 2 μ ℂ k) ∈ B
    rw [mulContinuousCLM_toLp]
    exact M₀.le_topologicalClosure
      ⟨f * k, mul_mem_polydiscZeroAxesSubmodule hf
        (polydiscZeroAxesSubmodule_le_polydiscBoundaryAlg n hk), rfl⟩
  have hMf_g₂ : M_f g₂ ∈ B := by
    change M_f (ContinuousMap.toLp 2 μ ℂ g) ∈ B
    rw [mulContinuousCLM_toLp]
    exact M₀.le_topologicalClosure ⟨f * g, mul_mem_polydiscZeroAxesSubmodule hf hg, rfl⟩
  have hMf_h : M_f h ∈ B := by
    change M_f (g₂ - F) ∈ B
    rw [map_sub]
    exact B.sub_mem hMf_g₂ (hMf_B F (B.starProjection_apply_mem g₂))
  have horth : ⟪h, M_f h⟫_ℂ = 0 := B.starProjection_inner_eq_zero g₂ (M_f h) hMf_h
  have hw_meas : AEMeasurable w μ := hh_sq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [L2.inner_def] at horth
  rw [← horth]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulContinuousCLM μ f h] with ζ hζ
  simp only [w, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
  rw [hζ, RCLike.inner_apply', ← mul_assoc, mul_comm (starRingEnd ℂ (h ζ)) (f ζ),
    mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, mul_comm]

/-- In dimension $n = 2$, if $\mu$ is a finite positive Borel measure on $\mathbb{T}^2$ with
$\mathrm{supp}(\mu) \subseteq S$ and some $g \in A(\mathbb{T}^2)$ does not lie in the
$L^2(\mu)$-closure of $A_{\vec{0}}(\mathbb{T}^2)$, then there exists a non-zero positive RP-measure
$\rho$ on $\mathbb{T}^2$ with $\mathrm{supp}(\rho) \subseteq T_2^{-1}(S)$. -/
theorem exists_posRPMeasure_two_of_toLp_notMem_closure
    {S : Set (Fin 2 → Circle)} {μ : Measure (Fin 2 → Circle)} [IsFiniteMeasure μ]
    (hμS : μ.support ⊆ S) {g : C(Fin 2 → Circle, ℂ)} (hg : g ∈ polydiscBoundaryAlg 2)
    (hnot : ContinuousMap.toLp 2 μ ℂ g ∉
      ((polydiscZeroAxesSubmodule 2).map
        (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure) :
    ∃ ρ : Measure (Fin 2 → Circle), ρ ≠ 0 ∧
      ρ.support ⊆ polytorusLastConj 2 ⁻¹' S ∧ IsPosRPMeasure ρ := by
  obtain ⟨ν, hν0, hνS, hν_ann⟩ :=
    exists_posAnnihilatingMeasure_of_toLp_notMem_closure hμS hg hnot
  let ρ : Measure (Fin 2 → Circle) := Measure.map (polytorusLastConj 2) ν
  have hmap_ρ : Measure.map (polytorusLastConj 2) ρ = ν :=
    map_polytorusLastConj_involutive ν
  refine ⟨ρ, fun h0 ↦ hν0 (by rw [← hmap_ρ, h0, Measure.map_zero]), ?_, ?_⟩
  · rw [support_map_polytorusLastConj]
    exact preimage_mono hνS
  · rw [isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map, hmap_ρ]
    exact hν_ann

/-! ### $L^2(\mu)$ Closure Equality and Density of $A_{\vec{0}}(\mathbb{T}^n)$ -/

/-- If a subset $S \subseteq \mathbb{T}^n$ contains the support of no non-zero positive Borel
measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then for every finite positive Borel measure
$\mu$ with $\mathrm{supp}(\mu) \subseteq S$, the $L^2(\mu)$-closure of $A_{\vec{0}}(\mathbb{T}^n)$
coincides with the $L^2(\mu)$-closure of $A(\mathbb{T}^n)$. -/
theorem topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_polydiscBoundaryAlg
    {n : ℕ} {S : Set (Fin n → Circle)}
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S)
    (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] (hμS : μ.support ⊆ S) :
    ((polydiscZeroAxesSubmodule n).map
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure =
      ((polydiscBoundaryAlg n).toSubmodule.map
        (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure := by
  let M₀ := (polydiscZeroAxesSubmodule n).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let M_A := (polydiscBoundaryAlg n).toSubmodule.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  refine le_antisymm
    (Submodule.topologicalClosure_mono
      (Submodule.map_mono (polydiscZeroAxesSubmodule_le_polydiscBoundaryAlg n)))
    (M_A.topologicalClosure_minimal ?_ M₀.isClosed_topologicalClosure)
  rintro _ ⟨g, hg, rfl⟩
  by_contra hnot
  obtain ⟨ν, hν0, hνS, hν_ann⟩ :=
    exists_posAnnihilatingMeasure_of_toLp_notMem_closure hμS hg hnot
  exact hno ν hν0 hν_ann hνS

private lemma star_polytorusMonomial {n : ℕ} (k : Fin n → ℤ) :
    star (polytorusMonomial k) = polytorusMonomial (-k) := by
  ext ζ
  symm
  change polytorusMonomial (-k) ζ = star (polytorusMonomial k ζ)
  simp only [polytorusMonomial_apply, Pi.neg_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Circle.coe_zpow, zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow]

private lemma topologicalClosure_span_polytorusMonomial (n : ℕ) :
    (Submodule.span ℂ (Set.range (polytorusMonomial (n := n)))).topologicalClosure = ⊤ := by
  classical
  let G : Set C(Fin n → Circle, ℂ) := Set.range (polytorusMonomial (n := n))
  let M : Submodule ℂ C(Fin n → Circle, ℂ) := Submodule.span ℂ G
  have hone : (1 : C(Fin n → Circle, ℂ)) ∈ M :=
    polytorusMonomial_zero n ▸ Submodule.subset_span ⟨0, rfl⟩
  have hmul : ∀ {f g : C(Fin n → Circle, ℂ)}, f ∈ M → g ∈ M → f * g ∈ M := by
    intro f g hf hg
    refine Submodule.span_induction (p := fun f _ ↦ f * g ∈ M) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hx) hf
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_induction (p := fun g _ ↦ polytorusMonomial k * g ∈ M) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [mul_smul_comm]; exact M.smul_mem c hx) hg
    rintro _ ⟨l, rfl⟩
    rw [← polytorusMonomial_add]
    exact Submodule.subset_span ⟨k + l, rfl⟩
  have hstar : ∀ {f : C(Fin n → Circle, ℂ)}, f ∈ M → star f ∈ M := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ ↦ star f ∈ M) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [star_add]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [star_smul]; exact M.smul_mem (star c) hx) hf
    rintro _ ⟨k, rfl⟩
    rw [star_polytorusMonomial]
    exact Submodule.subset_span ⟨-k, rfl⟩
  let L : StarSubalgebra ℂ C(Fin n → Circle, ℂ) :=
    { carrier := M
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem c hone
      star_mem' := hstar }
  have hsep : L.SeparatesPoints := by
    intro ζ₁ ζ₂ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    let k : Fin n → ℤ := Pi.single j 1
    refine ⟨polytorusMonomial k, ⟨polytorusMonomial k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩, ?_⟩
    have heval (ζ : Fin n → Circle) : polytorusMonomial k ζ = (ζ j : ℂ) := by
      rw [polytorusMonomial_apply, Finset.prod_eq_single j]
      · simp [k]
      · intro i _ hij; simp [k, Pi.single_eq_of_ne hij]
      · intro hj_mem; exact (hj_mem (Finset.mem_univ j)).elim
    rw [heval ζ₁, heval ζ₂]
    exact Subtype.coe_ne_coe.mpr hj
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints L hsep
  rw [Submodule.eq_top_iff']
  intro f
  have hf : f ∈ L.topologicalClosure := by rw [htop]; trivial
  exact hf

/-- If a subset $S \subseteq \mathbb{T}^n$ contains the support of no non-zero positive Borel
measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then for every finite positive Borel measure
$\mu$ with $\mathrm{supp}(\mu) \subseteq S$, the image of $A_{\vec{0}}(\mathbb{T}^n)$ spans a dense
subspace of $L^2(\mu)$ (`topologicalClosure = ⊤`). -/
theorem topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_top
    {n : ℕ} {S : Set (Fin n → Circle)}
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S)
    (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] (hμS : μ.support ⊆ S) :
    ((polydiscZeroAxesSubmodule n).map
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure = ⊤ := by
  let M₀ : Submodule ℂ (Lp ℂ 2 μ) :=
    (polydiscZeroAxesSubmodule n).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let B : Submodule ℂ (Lp ℂ 2 μ) := M₀.topologicalClosure
  have hB_closed : IsClosed (B : Set (Lp ℂ 2 μ)) := M₀.isClosed_topologicalClosure
  have hBA : ((polydiscBoundaryAlg n).toSubmodule.map
      (ContinuousMap.toLp 2 μ ℂ).toLinearMap).topologicalClosure = B :=
    (topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_polydiscBoundaryAlg hno μ hμS).symm
  have hA_mem : ∀ {g : C(Fin n → Circle, ℂ)}, g ∈ polydiscBoundaryAlg n →
      ContinuousMap.toLp 2 μ ℂ g ∈ B := fun hg ↦
    hBA ▸ Submodule.le_topologicalClosure _ ⟨_, hg, rfl⟩
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulContinuousCLM μ (star (polytorusDiagChar n))
  have hU_B : ∀ u ∈ B, U u ∈ B := by
    change B ≤ B.comap U.toLinearMap
    refine M₀.topologicalClosure_minimal ?_ (hB_closed.preimage U.continuous)
    rintro _ ⟨h, ⟨g, hg, rfl⟩, rfl⟩
    change U (ContinuousMap.toLp 2 μ ℂ (polytorusDiagChar n * g)) ∈ B
    rw [mulContinuousCLM_toLp, ← mul_assoc, star_mul_polytorusDiagChar_eq_one, one_mul]
    exact hA_mem hg
  have hU_iter_B : ∀ (m : ℕ), ∀ u ∈ B, U^[m] u ∈ B := by
    intro m; induction m with
    | zero => intro u hu; simpa using hu
    | succ m ih => intro u hu; rw [Function.iterate_succ_apply']; exact hU_B _ (ih u hu)
  have hU_iter_cancel : ∀ (m : ℕ) (f : C(Fin n → Circle, ℂ)),
      U^[m] (ContinuousMap.toLp 2 μ ℂ (polytorusDiagChar n ^ m * f)) =
        ContinuousMap.toLp 2 μ ℂ f := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      rw [Function.iterate_succ_apply]
      have hpow : polytorusDiagChar n ^ (m + 1) * f =
          polytorusDiagChar n * (polytorusDiagChar n ^ m * f) := by rw [pow_succ', mul_assoc]
      have hstep : U (ContinuousMap.toLp 2 μ ℂ (polytorusDiagChar n ^ (m + 1) * f)) =
          ContinuousMap.toLp 2 μ ℂ (polytorusDiagChar n ^ m * f) := by
        rw [hpow, mulContinuousCLM_toLp, ← mul_assoc, star_mul_polytorusDiagChar_eq_one, one_mul]
      rw [hstep, ih]
  have hmon_B : ∀ k : Fin n → ℤ, ContinuousMap.toLp 2 μ ℂ (polytorusMonomial k) ∈ B := by
    intro k
    let m : ℕ := ∑ i : Fin n, (k i).natAbs
    have hnonneg : ∀ i : Fin n, 0 ≤ (m : ℤ) + k i := fun i ↦ by
      have hle : (k i).natAbs ≤ m :=
        Finset.single_le_sum (f := fun j : Fin n ↦ (k j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    let α : Fin n → ℕ := fun i ↦ ((m : ℤ) + k i).toNat
    have hshift : polytorusDiagChar n ^ m * polytorusMonomial k =
        polytorusMonomial (fun i ↦ (α i : ℤ)) := by
      ext ζ
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, polytorusDiagChar_apply,
        polytorusMonomial_apply, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast (ζ i : ℂ) m, ← zpow_add₀ (Circle.coe_ne_zero (ζ i)),
        Int.toNat_of_nonneg (hnonneg i)]
    rw [← hU_iter_cancel m (polytorusMonomial k), hshift]
    exact hU_iter_B m _ (hA_mem (polytorusNatMonomial_mem_polydiscBoundaryAlg α))
  have hcont_B : ∀ f : C(Fin n → Circle, ℂ), ContinuousMap.toLp 2 μ ℂ f ∈ B := by
    let S_mon := Submodule.span ℂ (Set.range (polytorusMonomial (n := n)))
    have hle : S_mon.topologicalClosure ≤ B.comap (ContinuousMap.toLp 2 μ ℂ).toLinearMap :=
      S_mon.topologicalClosure_minimal
        (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmon_B k))
        (hB_closed.preimage (ContinuousMap.toLp 2 μ ℂ).continuous)
    rw [topologicalClosure_span_polytorusMonomial] at hle
    intro f
    exact hle trivial
  rw [Submodule.eq_top_iff']
  intro u
  have hd := ContinuousMap.toLp_denseRange (E := ℂ) (α := Fin n → Circle) (p := 2) (μ := μ)
    (𝕜 := ℂ) (by norm_num)
  have hsub : Set.range (ContinuousMap.toLp 2 μ ℂ) ⊆ (B : Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨f, rfl⟩; exact hcont_B f
  have hu_cl : u ∈ closure (B : Set (Lp ℂ 2 μ)) :=
    closure_mono hsub (hd.closure_range ▸ mem_univ u)
  rwa [hB_closed.closure_eq] at hu_cl

/-- Topological `Dense` formulation of $L^2(\mu)$-density of $A_{\vec{0}}(\mathbb{T}^n)$ for finite
positive Borel measures $\mu$ supported in $S$. -/
theorem dense_toLp_polydiscZeroAxesSubmodule
    {n : ℕ} {S : Set (Fin n → Circle)}
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S)
    (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] (hμS : μ.support ⊆ S) :
    Dense (ContinuousMap.toLp 2 μ ℂ ''
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))) := by
  have htop := topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_top hno μ hμS
  rw [dense_iff_closure_eq]
  exact congrArg (fun M : Submodule ℂ (Lp ℂ 2 μ) ↦ (M : Set (Lp ℂ 2 μ))) htop

/-! ### Complex-Annihilator Uniqueness and Uniform Density on $S$ and $T_2(S)$ -/

/-- If a subset $S \subseteq \mathbb{T}^n$ contains the support of no non-zero positive Borel
measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then the zero measure is the only complex Borel
measure in $A_{\vec{0}}(\mathbb{T}^n)^\perp$ whose total variation has support contained in $S$. -/
theorem eq_zero_of_isAnnihilatingMeasure_polydiscZeroAxesSubmodule_of_support_subset
    {n : ℕ} {S : Set (Fin n → Circle)}
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S)
    {μ : ComplexMeasure (Fin n → Circle)}
    (hμ : IsAnnihilatingMeasure
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ)
    (hsupp : μ.variation.support ⊆ S) :
    μ = 0 := by
  set ρ : Measure (Fin n → Circle) := μ.variation
  set u : (Fin n → Circle) → ℂ := VectorMeasure.scalarRNDeriv μ ρ
  have hu_int : Integrable u ρ := VectorMeasure.integrable_scalarRNDeriv μ ρ
  have hu_ae : ∀ᵐ ζ ∂ρ, ‖u ζ‖ = 1 := VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ
  have hdens : ρ.withDensityᵥ u = μ :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv μ ρ Measure.AbsolutelyContinuous.rfl
  have hu_lp : MemLp (fun ζ ↦ star (u ζ)) 2 ρ :=
    MemLp.of_bound (continuous_star.comp_aestronglyMeasurable hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun ζ hζ ↦ by simp [hζ])
  let w : Lp ℂ 2 ρ := hu_lp.toLp (fun ζ ↦ star (u ζ))
  let K_w : Submodule ℂ (Lp ℂ 2 ρ) := LinearMap.ker (innerSL ℂ w).toLinearMap
  let M₀ := (polydiscZeroAxesSubmodule n).map (ContinuousMap.toLp 2 ρ ℂ).toLinearMap
  have hle_ker : M₀.topologicalClosure ≤ K_w := by
    refine M₀.topologicalClosure_minimal ?_ (innerSL ℂ w).isClosed_ker
    rintro _ ⟨f, hf, rfl⟩
    change ⟪w, ContinuousMap.toLp 2 ρ ℂ f⟫_ℂ = 0
    rw [L2.inner_def]
    have hcongr : (fun ζ ↦ ⟪w ζ, (ContinuousMap.toLp 2 ρ ℂ f) ζ⟫_ℂ) =ᵐ[ρ]
        fun ζ ↦ f ζ * u ζ := by
      filter_upwards [hu_lp.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ρ f] with ζ hw hfζ
      rw [hw, hfζ, RCLike.inner_apply', ← Complex.star_def, star_star, mul_comm]
    rw [integral_congr_ae hcongr, ← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens]
    exact hμ f hf
  rw [topologicalClosure_toLp_polydiscZeroAxesSubmodule_eq_top hno ρ hsupp] at hle_ker
  have hw_inner : ⟪w, w⟫_ℂ = 0 := hle_ker (Submodule.mem_top : w ∈ ⊤)
  have hw_zero : w = 0 := inner_self_eq_zero.mp hw_inner
  have hae_false : ∀ᵐ _ ∂ρ, False := by
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hw_zero, hu_lp.coeFn_toLp, hu_ae]
      with ζ hw0 hwζ hu1
    rw [hw0, Pi.zero_apply] at hwζ
    have h0 : ‖star (u ζ)‖ = 0 := by rw [← hwζ, norm_zero]
    rw [norm_star, hu1] at h0
    exact one_ne_zero h0
  have hρ_univ : ρ Set.univ = 0 := by simpa using ae_iff.mp hae_false
  have hρ_zero : ρ = 0 := Measure.measure_univ_eq_zero.mp hρ_univ
  exact VectorMeasure.variation_eq_zero.mp hρ_zero

/-- If $S \subseteq \mathbb{T}^n$ is a compact subset such that no non-zero positive Borel measure
annihilating $A_{\vec{0}}(\mathbb{T}^n)$ has support contained in $S$, then the restrictions
$A_{\vec{0}}(\mathbb{T}^n)|_S$ form a uniformly dense subspace of $C(S, \mathbb{C})$. -/
theorem dense_restrict_polydiscZeroAxesSubmodule {n : ℕ} {S : Set (Fin n → Circle)}
    (hS : IsCompact S)
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S) :
    Dense ((fun f : C(Fin n → Circle, ℂ) ↦ f.restrict S) ''
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let resLM : C(Fin n → Circle, ℂ) →ₗ[ℂ] C(S, ℂ) :=
    { toFun := fun f ↦ f.restrict S
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℂ C(S, ℂ) := (polydiscZeroAxesSubmodule n).map resLM
  rw [dense_iff_closure_eq]
  change closure (W : Set C(S, ℂ)) = Set.univ
  rw [Set.eq_univ_iff_forall]
  intro φ
  by_contra hnot
  have hconv : Convex ℝ (closure (W : Set C(S, ℂ))) :=
    (W.restrictScalars ℝ).convex.closure
  obtain ⟨Λ, u, hΛW, huφ⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hnot
  have hu_pos : 0 < u := by
    simpa using hΛW 0 (subset_closure W.zero_mem)
  have hΛ_vanish : ∀ f ∈ polydiscZeroAxesSubmodule n, Λ (f.restrict S) = 0 := by
    intro f hf
    have hmem : f.restrict S ∈ W := ⟨f, hf, rfl⟩
    by_contra hne
    let c : ℂ := (u : ℂ) * (Λ (f.restrict S))⁻¹
    have hc_mem : c • f.restrict S ∈ closure (W : Set C(S, ℂ)) :=
      subset_closure (W.smul_mem c hmem)
    have hlt := hΛW (c • f.restrict S) hc_mem
    have heval : Λ (c • f.restrict S) = (u : ℂ) := by
      rw [map_smul, smul_eq_mul]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [heval] at hlt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hlt
    exact hlt.false
  let eqv := MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv (X := S)
  let ν_reg := eqv.symm Λ
  let ν : ComplexMeasure S := (ν_reg : ComplexMeasure S)
  have hemb : Topology.IsClosedEmbedding (Subtype.val : S → Fin n → Circle) :=
    hS.isClosed.isClosedEmbedding_subtypeVal
  let μ : ComplexMeasure (Fin n → Circle) := ν.map Subtype.val
  have hμ_ann : IsAnnihilatingMeasure
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ := by
    rw [isAnnihilatingMeasure_iff]
    intro f hf
    rw [hemb.integral_map_vectorMeasure]
    change ∫ᵛ x : S, (f.restrict S) x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = 0
    rw [← MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv_apply ν_reg (f.restrict S),
      show eqv ν_reg = Λ from eqv.apply_symm_apply Λ]
    exact hΛ_vanish f hf
  have hμ_supp : μ.variation.support ⊆ S := by
    rw [hemb.measurableEmbedding.variation_map]
    refine Measure.support_subset_of_isClosed hS.isClosed ?_
    rw [mem_ae_iff, Measure.map_apply hemb.continuous.measurable
      hS.isClosed.isOpen_compl.measurableSet,
      show Subtype.val ⁻¹' Sᶜ = (∅ : Set S) by ext x; simp, measure_empty]
  have hμ_zero : μ = 0 :=
    eq_zero_of_isAnnihilatingMeasure_polydiscZeroAxesSubmodule_of_support_subset hno hμ_ann hμ_supp
  have hν_zero : ν = 0 := by
    ext A hA
    have hA_im : MeasurableSet (Subtype.val '' A) :=
      hemb.measurableEmbedding.measurableSet_image.mpr hA
    have hmap := VectorMeasure.map_apply ν hemb.continuous.measurable hA_im
    rw [Subtype.val_injective.preimage_image] at hmap
    change ν A = 0
    rw [← hmap]
    change μ (Subtype.val '' A) = 0
    simp [hμ_zero]
  have hν_reg_zero : ν_reg = 0 := Subtype.ext hν_zero
  have hΛ_zero : Λ = 0 := by
    rw [← eqv.apply_symm_apply Λ, show eqv.symm Λ = ν_reg from rfl, hν_reg_zero, map_zero]
  simp [hΛ_zero] at hu_pos huφ
  linarith

/-- Explicit uniform $\varepsilon$-approximation form of uniform density of
$A_{\vec{0}}(\mathbb{T}^n)|_S$ in $C(S, \mathbb{C})$: for every compact $S \subseteq \mathbb{T}^n$
supporting no non-zero positive measure in $A_{\vec{0}}(\mathbb{T}^n)^\perp$, every
$\varphi \in C(S, \mathbb{C})$, and every $\varepsilon > 0$, there exists
$f \in A_{\vec{0}}(\mathbb{T}^n)$ with $\sup_{x \in S} \|f(x) - \varphi(x)\| < \varepsilon$. -/
theorem exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt {n : ℕ} {S : Set (Fin n → Circle)}
    (hS : IsCompact S)
    (hno : ∀ ν : Measure (Fin n → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) ν → ¬ ν.support ⊆ S)
    (φ : C(S, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ polydiscZeroAxesSubmodule n, ∀ x : S, ‖f x.1 - φ x‖ < ε := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hd := dense_restrict_polydiscZeroAxesSubmodule hS hno
  obtain ⟨_, ⟨f, hf, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ mem_univ φ) ε hε
  rw [dist_comm, ContinuousMap.dist_lt_iff hε] at hdist
  exact ⟨f, hf, fun x ↦ by simpa [dist_eq_norm] using hdist x⟩

/-- If $S \subseteq \mathbb{T}^2$ is a compact subset such that no non-zero positive RP-measure on
$\mathbb{T}^2$ has support contained in $S$, then $A_{\vec{0}}(\mathbb{T}^2)|_{T_2(S)}$ is
uniformly dense in $C(T_2(S), \mathbb{C})$. -/
theorem dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure
    {S : Set (Fin 2 → Circle)} (hS : IsCompact S)
    (hno : ∀ μ : Measure (Fin 2 → Circle), μ ≠ 0 →
      IsPosRPMeasure μ → ¬ μ.support ⊆ S) :
    Dense ((fun f : C(Fin 2 → Circle, ℂ) ↦ f.restrict (polytorusLastConj 2 '' S)) ''
      (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))) := by
  refine dense_restrict_polydiscZeroAxesSubmodule
    (hS.image (polytorusLastConj 2).continuous) fun ν hν0 hν_ann hν_supp ↦ ?_
  let μ : Measure (Fin 2 → Circle) := Measure.map (polytorusLastConj 2) ν
  have hmap_μ : Measure.map (polytorusLastConj 2) μ = ν := map_polytorusLastConj_involutive ν
  have hμ0 : μ ≠ 0 := fun h0 ↦ hν0 (by rw [← hmap_μ, h0, Measure.map_zero])
  have hμ_rp : IsPosRPMeasure μ := by
    rw [isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map, hmap_μ]
    exact hν_ann
  have hμ_supp : μ.support ⊆ S := by
    rw [support_map_polytorusLastConj]
    exact (preimage_mono hν_supp).trans_eq ((polytorusLastConj 2).injective.preimage_image S)
  exact hno μ hμ0 hμ_rp hμ_supp

/-- Explicit uniform $\varepsilon$-approximation on $T_2(S)$ when a compact subset
$S \subseteq \mathbb{T}^2$ contains the support of no non-zero positive RP-measure. -/
theorem exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt_of_no_posRPMeasure
    {S : Set (Fin 2 → Circle)} (hS : IsCompact S)
    (hno : ∀ μ : Measure (Fin 2 → Circle), μ ≠ 0 →
      IsPosRPMeasure μ → ¬ μ.support ⊆ S)
    (φ : C(polytorusLastConj 2 '' S, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ polydiscZeroAxesSubmodule 2,
      ∀ x : polytorusLastConj 2 '' S, ‖f x.1 - φ x‖ < ε := by
  have : CompactSpace (polytorusLastConj 2 '' S) :=
    isCompact_iff_compactSpace.mp (hS.image (polytorusLastConj 2).continuous)
  have hd := dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure hS hno
  obtain ⟨_, ⟨f, hf, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ mem_univ φ) ε hε
  rw [dist_comm, ContinuousMap.dist_lt_iff hε] at hdist
  exact ⟨f, hf, fun x ↦ by simpa [dist_eq_norm] using hdist x⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness on $\mathbb{T}^2$ -/

/-- The diagonal curve `polytorusDiagTwo` is infinite. -/
theorem infinite_polytorusDiagTwo : polytorusDiagTwo.Infinite := by
  have hcircle_inf : Infinite Circle := by
    refine Infinite.of_injective (fun k : ℕ ↦ Circle.exp (1 / ((k : ℝ) + 1))) fun j k hjk ↦ ?_
    have hre : (Circle.exp (1 / ((j : ℝ) + 1)) : ℂ).re =
        (Circle.exp (1 / ((k : ℝ) + 1)) : ℂ).re := congrArg Complex.re (congrArg Subtype.val hjk)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
    have hmem (m : ℕ) : (1 / ((m : ℝ) + 1)) ∈ Icc 0 Real.pi :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith) |>.trans
        (by linarith [Real.two_le_pi])⟩
    have heq := Real.strictAntiOn_cos.injOn (hmem j) (hmem k) hre
    have hj_pos : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hk_pos : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (j : ℝ) + 1 = (k : ℝ) + 1 := by field_simp at heq; linarith
    exact Nat.cast_injective (add_right_cancel h1)
  rw [polytorusDiagTwo_def]
  refine Set.infinite_range_of_injective fun ζ₁ ζ₂ h ↦ ?_
  simpa using congr_fun h 0

/-- No non-zero positive RP-measure on $\mathbb{T}^2$ has support contained in the diagonal curve
`polytorusDiagTwo`. -/
theorem not_support_subset_polytorusDiagTwo_of_isPosRPMeasure
    {μ : Measure (Fin 2 → Circle)} (hμ0 : μ ≠ 0) (hμ : IsPosRPMeasure μ) :
    ¬ μ.support ⊆ polytorusDiagTwo := by
  intro hsub
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let ν : Measure (Fin 2 → Circle) := Measure.map (polytorusLastConj 2) μ
  have hν_ann : IsPosAnnihilatingMeasure
      (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) ν :=
    isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure (by decide) hμ
  have hdiag_mem : polytorusDiagChar 2 ∈ polydiscZeroAxesSubmodule 2 :=
    ⟨1, (polydiscBoundaryAlg 2).one_mem, (mul_one _).symm⟩
  have hzero := hν_ann.2 (polytorusDiagChar 2) hdiag_mem
  rw [integral_map (polytorusLastConj 2).continuous.aemeasurable
    (polytorusDiagChar 2).continuous.aestronglyMeasurable] at hzero
  have hae_one : (fun η ↦ polytorusDiagChar 2 (polytorusLastConj 2 η)) =ᵐ[μ]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with η hη
    have hη_eq := mem_polytorusDiagTwo_iff.mp (hsub hη)
    rw [polytorusDiagChar_apply, Fin.prod_univ_two]
    simp [hη_eq, Circle.coe_inv]
  rw [integral_congr_ae hae_one, integral_const, Complex.real_smul, mul_one,
    Complex.ofReal_eq_zero, measureReal_def,
    ENNReal.toReal_eq_zero_iff] at hzero
  exact hμ0 (Measure.measure_univ_eq_zero.mp (hzero.resolve_right (measure_ne_top μ Set.univ)))

/-- Non-vacuous specialization to the compact infinite curve `polytorusDiagTwo`:
$A_{\vec{0}}(\mathbb{T}^2)|_{T_2(K_+)}$ is uniformly dense in $C(T_2(K_+), \mathbb{C})$. -/
theorem dense_restrict_polytorusLastConj_polytorusDiagTwo :
    Dense ((fun f : C(Fin 2 → Circle, ℂ) ↦
      f.restrict (polytorusLastConj 2 '' polytorusDiagTwo)) ''
      (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))) :=
  dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure
    isCompact_polytorusDiagTwo fun _ ↦
      not_support_subset_polytorusDiagTwo_of_isPosRPMeasure

/-- Intended-domain joint non-vacuity witness on the anti-diagonal curve
$T_2(K_+) = \{(\zeta, \bar{\zeta}) : \zeta \in \mathbb{T}\} \subseteq \mathbb{T}^2$: this set is
compact, infinite, and contains the support of no non-zero positive Borel measure annihilating
$A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem isCompact_and_infinite_and_no_posAnnihilatingMeasure_polytorusAntiDiag :
    IsCompact (polytorusLastConj 2 '' polytorusDiagTwo) ∧
    (polytorusLastConj 2 '' polytorusDiagTwo).Infinite ∧
    (∀ ν : Measure (Fin 2 → Circle), ν ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) ν →
      ¬ ν.support ⊆ polytorusLastConj 2 '' polytorusDiagTwo) := by
  refine ⟨isCompact_polytorusDiagTwo.image (polytorusLastConj 2).continuous,
    infinite_polytorusDiagTwo.image (polytorusLastConj 2).injective.injOn,
    fun ν hν0 hν_ann hν_supp ↦ ?_⟩
  let μ : Measure (Fin 2 → Circle) := Measure.map (polytorusLastConj 2) ν
  have hmap_μ : Measure.map (polytorusLastConj 2) μ = ν := map_polytorusLastConj_involutive ν
  have hμ0 : μ ≠ 0 := fun h0 ↦ hν0 (by rw [← hmap_μ, h0, Measure.map_zero])
  have hμ_rp : IsPosRPMeasure μ := by
    rw [isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map, hmap_μ]
    exact hν_ann
  have hμ_supp : μ.support ⊆ polytorusDiagTwo := by
    rw [support_map_polytorusLastConj]
    exact (preimage_mono hν_supp).trans_eq ((polytorusLastConj 2).injective.preimage_image _)
  exact not_support_subset_polytorusDiagTwo_of_isPosRPMeasure hμ0 hμ_rp hμ_supp

end Papers.arxiv_2304_03072
