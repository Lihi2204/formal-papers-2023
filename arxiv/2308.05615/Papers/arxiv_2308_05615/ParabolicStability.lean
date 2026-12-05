module

public import Papers.arxiv_2308_05615.ParabolicLyapunov

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Section 5 Parabolic Semigroup Restriction, Proposition 1, and Numerical Example

Formalizes the remaining Section 5 results (`revision.tex:480-610`) of Bivziuk–Dashkovskiy–Slynko
(`arXiv:2308.05615`) on the real state space `ParabolicL2Space n ℓ = L²((0, ℓ); ℝⁿ)`:
- Real invariance of `semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)` via `conjL2` symmetry and
  Cauchy-problem uniqueness, defining `parabolicRealSemigroup` with generator
  `parabolicRealOp A_mat ℓ μ` (`parabolicRealSemigroup_generator_eq`).
- Complexified (`proposition1_complex`) and real `L²((0, ℓ); ℝⁿ)` (**Proposition 1**,
  `proposition1`) asymptotic stability of `\eqref{PEq-1}`–`\eqref{PEq-2}` under `IsADTSchedule`
  and `repairedMIneq`.
- End-to-end verification of the `2 × 2` numerical example (`parabolicNumericalExample_asympStable`,
  `parabolicNumericalExample_unstable_subsystems`, `parabolicNumericalExample_nonvacuous`) where
  both continuous (`\mathbf{A} - \frac{\pi^2 \mu^2}{\ell^2} \mathrm{id}` not Hurwitz) and discrete
  (`\mathbf{B}` not Schur) dynamics are unstable yet the impulsive PDE is asymptotically stable.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.Semigroups
open scoped ENNReal Matrix NNReal Real

/-! ### 1. Real Invariance and Restriction of the Parabolic Analytic Semigroup -/

section RealSemigroup

private lemma parabolicComplexOp_realEmbL2 {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    (ℓ μ : ℝ) (x : (parabolicRealOp A_mat ℓ μ).domain) :
    realEmbL2 n ℓ (x : ParabolicL2Space n ℓ) ∈ (parabolicComplexOp A_mat ℓ μ).domain ∧
      parabolicComplexOp A_mat ℓ μ ⟨realEmbL2 n ℓ (x : ParabolicL2Space n ℓ), by
          rw [parabolicComplexOp_def, LinearPMap.mem_complexifyL2_domain, realEmbL2_apply,
            Complexification.ofReal_re, Complexification.ofReal_im]
          exact ⟨x.2, (parabolicRealOp A_mat ℓ μ).domain.zero_mem⟩⟩ =
        realEmbL2 n ℓ (parabolicRealOp A_mat ℓ μ x) := by
  have hmem : realEmbL2 n ℓ (x : ParabolicL2Space n ℓ) ∈
      (parabolicRealOp A_mat ℓ μ).complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, realEmbL2_apply,
      Complexification.ofReal_re, Complexification.ofReal_im]
    exact ⟨x.2, (parabolicRealOp A_mat ℓ μ).domain.zero_mem⟩
  refine ⟨(parabolicComplexOp_def A_mat ℓ μ).symm ▸ hmem, ?_⟩
  rw [LinearPMap.congr_fun (parabolicComplexOp_def A_mat ℓ μ) _ hmem]
  have hsub : (⟨realEmbL2 n ℓ (x : ParabolicL2Space n ℓ), hmem⟩ :
      (parabolicRealOp A_mat ℓ μ).complexifyL2.domain) =
      ⟨WithLp.toLp 2 (Complexification.ofReal (x : ParabolicL2Space n ℓ)), by
        simp [x.property]⟩ :=
    Subtype.ext (realEmbL2_apply n ℓ x)
  rw [hsub, LinearPMap.complexifyL2_ofReal, realEmbL2_apply]

private lemma conjL2_semigroupOfPazy_realEmbL2 {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (x₀ : (parabolicRealOp A_mat ℓ μ).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    conjL2 n ℓ ((semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)).realOperator t
        (realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ))) =
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)).realOperator t
        (realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ)) := by
  let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  let S := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  let hx₀_A : realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ) ∈
      (parabolicComplexOp A_mat ℓ μ).domain :=
    (parabolicComplexOp_realEmbL2 A_mat ℓ μ x₀).1
  let hx₀_S : realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ) ∈ S.domain :=
    (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr hx₀_A
  let x₀_S : S.domain := ⟨realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ), hx₀_S⟩
  have hcl := S.isClassicalSolution_realOperator x₀_S
  let u : ℝ → ParabolicComplexL2 n ℓ :=
    fun s ↦ S.realOperator s (x₀_S : ParabolicComplexL2 n ℓ)
  obtain ⟨hu0, u', hu'_cont, hu'_eq⟩ := isClassicalSolution_iff.mp hcl
  have hv_cl : IsClassicalSolution S.generator (x₀_S : ParabolicComplexL2 n ℓ)
      (fun s ↦ conjL2 n ℓ (u s)) := by
    refine isClassicalSolution_iff.mpr ⟨?_, fun s ↦ conjL2 n ℓ (u' s),
      (conjL2 n ℓ).continuous.comp_continuousOn hu'_cont, fun s hs ↦ ?_⟩
    · dsimp only [u]
      rw [hu0]
      exact conjL2_realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ)
    · obtain ⟨hus, hderiv, heq⟩ := hu'_eq s hs
      have hus_A : u s ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
        (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mp
          (S.generator_domain ▸ hus)
      obtain ⟨hconj_A, hconj_apply⟩ := parabolicComplexOp_conjL2 A_mat ℓ μ hus_A
      have hconj_S : conjL2 n ℓ (u s) ∈ S.generator.domain := by
        rw [S.generator_domain]
        exact (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr hconj_A
      refine ⟨hconj_S, (conjL2 n ℓ).hasFDerivAt.comp_hasDerivWithinAt s hderiv, ?_⟩
      have hgen1 := LinearPMap.congr_fun_restrictScalars ℝ
        (generator_semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA) hus hus_A
      have hgen2 := LinearPMap.congr_fun_restrictScalars ℝ
        (generator_semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA) hconj_S hconj_A
      dsimp only
      have heq' : u' s = (parabolicComplexOp A_mat ℓ μ) ⟨u s, hus_A⟩ := by
        rw [heq]
        exact hgen1
      rw [heq', hgen2, hconj_apply]
  exact hv_cl.eq_realOperator ht

lemma im_semigroupOfPazy_realEmbL2_eq_zero {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (t : ℝ≥0) (x : ParabolicL2Space n ℓ) :
    ((semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)) t
      (realEmbL2 n ℓ x)).ofLp.im = 0 := by
  let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  let S := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  let f : ParabolicL2Space n ℓ → ParabolicL2Space n ℓ :=
    fun y ↦ imPartL2 n ℓ (S t (realEmbL2 n ℓ y))
  have hf_cont : Continuous f :=
    (imPartL2 n ℓ).continuous.comp ((S t).continuous.comp (realEmbL2 n ℓ).continuous)
  have hfun : f = fun _ ↦ 0 := by
    refine Continuous.ext_on (dense_vecDirichletLaplacianL2_domain n ℓ) hf_cont continuous_const
      fun y hy ↦ ?_
    have hy_real : y ∈ (parabolicRealOp A_mat ℓ μ).domain :=
      (parabolicRealOp_domain A_mat ℓ μ).symm ▸ hy
    have hconj := conjL2_semigroupOfPazy_realEmbL2 A_mat hℓ hμ ⟨y, hy_real⟩ t.2
    change conjL2 n ℓ (S.realOperator t (realEmbL2 n ℓ y)) = S.realOperator t (realEmbL2 n ℓ y)
      at hconj
    rw [S.realOperator_coe] at hconj
    have him := congrArg (fun z : ParabolicComplexL2 n ℓ ↦ z.ofLp.im) hconj
    rw [conjL2_apply_im] at him
    have hadd : (S t (realEmbL2 n ℓ y)).ofLp.im + (S t (realEmbL2 n ℓ y)).ofLp.im = 0 :=
      add_eq_zero_iff_eq_neg.mpr him.symm
    rw [← two_smul ℝ] at hadd
    simpa only [f, imPartL2_apply] using (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  simpa only [f, S, hA, imPartL2_apply] using congrFun hfun x

/-- Real analytic semigroup generated by `parabolicRealOp A_mat ℓ μ` on `ParabolicL2Space n ℓ`,
obtained by restricting `semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)` to the real subspace. -/
def parabolicRealSemigroup {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    StronglyContinuousSemigroup (ParabolicL2Space n ℓ) where
  toFun t :=
    (rePartL2 n ℓ).comp
      (((semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)) t).comp
        (realEmbL2 n ℓ).toContinuousLinearMap)
  map_zero' := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      StronglyContinuousSemigroup.map_zero_apply, LinearIsometry.coe_toContinuousLinearMap,
      rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re,
      ContinuousLinearMap.id_apply]
  map_add' s t := by
    ext1 x
    let S := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
    have him : (S t (realEmbL2 n ℓ x)).ofLp.im = 0 :=
      im_semigroupOfPazy_realEmbL2_eq_zero A_mat hℓ hμ t x
    have hre : realEmbL2 n ℓ (rePartL2 n ℓ (S t (realEmbL2 n ℓ x))) = S t (realEmbL2 n ℓ x) := by
      rw [rePartL2_apply]
      exact (eq_realEmbL2_of_im_eq_zero him).symm
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    change rePartL2 n ℓ (S (s + t) (realEmbL2 n ℓ x)) =
      rePartL2 n ℓ (S s (realEmbL2 n ℓ (rePartL2 n ℓ (S t (realEmbL2 n ℓ x)))))
    rw [hre, S.map_add_apply]
  continuousAt_zero' x := by
    let S := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)
    have h0 : (rePartL2 n ℓ) (S 0 (realEmbL2 n ℓ x)) = x := by
      rw [S.map_zero_apply, rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp,
        Complexification.ofReal_re]
    have hcont : ContinuousAt (fun t : ℝ≥0 ↦ (rePartL2 n ℓ) (S t (realEmbL2 n ℓ x))) 0 :=
      (rePartL2 n ℓ).continuous.continuousAt.comp (S.continuousAt_zero (realEmbL2 n ℓ x))
    simpa [ContinuousLinearMap.comp_apply, h0] using hcont

lemma parabolicRealSemigroup_apply {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (t : ℝ≥0) (x : ParabolicL2Space n ℓ) :
    parabolicRealSemigroup A_mat hℓ hμ t x =
      rePartL2 n ℓ ((semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)) t (realEmbL2 n ℓ x)) := by
  rfl

lemma realEmbL2_parabolicRealSemigroup {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (t : ℝ≥0) (x : ParabolicL2Space n ℓ) :
    realEmbL2 n ℓ (parabolicRealSemigroup A_mat hℓ hμ t x) =
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)) t (realEmbL2 n ℓ x) := by
  rw [parabolicRealSemigroup_apply, rePartL2_apply]
  exact (eq_realEmbL2_of_im_eq_zero (im_semigroupOfPazy_realEmbL2_eq_zero A_mat hℓ hμ t x)).symm

lemma realEmbL2_parabolicRealSemigroup_realOperator {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (t : ℝ) (x : ParabolicL2Space n ℓ) :
    realEmbL2 n ℓ ((parabolicRealSemigroup A_mat hℓ hμ).realOperator t x) =
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)).realOperator t (realEmbL2 n ℓ x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def]
  exact realEmbL2_parabolicRealSemigroup A_mat hℓ hμ t.toNNReal x

lemma parabolicRealSemigroup_domain {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    (parabolicRealSemigroup A_mat hℓ hμ).domain = (vecDirichletLaplacianL2 n ℓ).domain := by
  let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  let S_real := parabolicRealSemigroup A_mat hℓ hμ
  let S_c := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  ext x
  rw [S_real.mem_domain_iff_tendsto, ← parabolicRealOp_domain A_mat ℓ μ]
  constructor
  · rintro ⟨y, hy⟩
    have htend : Tendsto (fun t : ℝ ↦
        (1 / t) • (S_c.realOperator t (realEmbL2 n ℓ x) - realEmbL2 n ℓ x))
        (𝓝[>] 0) (𝓝 (realEmbL2 n ℓ y)) := by
      have hcomp := (realEmbL2 n ℓ).continuous.continuousAt.tendsto.comp hy
      refine hcomp.congr fun t ↦ ?_
      dsimp only [Function.comp_def]
      rw [(realEmbL2 n ℓ).map_smul, (realEmbL2 n ℓ).map_sub,
        realEmbL2_parabolicRealSemigroup_realOperator]
    have hmemS : realEmbL2 n ℓ x ∈ S_c.domain := (S_c.mem_domain_iff_tendsto _).mpr ⟨_, htend⟩
    have hmemC : realEmbL2 n ℓ x ∈ (parabolicRealOp A_mat ℓ μ).complexifyL2.domain :=
      (parabolicComplexOp_def A_mat ℓ μ) ▸
        ((mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mp hmemS)
    have hre := ((LinearPMap.mem_complexifyL2_domain _ _).mp hmemC).1
    simpa [realEmbL2_apply, Complexification.ofReal_re] using hre
  · intro hx
    have hxC : realEmbL2 n ℓ x ∈ S_c.domain :=
      (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr
        (parabolicComplexOp_realEmbL2 A_mat ℓ μ ⟨x, hx⟩).1
    have htend := S_c.generator_tendsto ⟨realEmbL2 n ℓ x, hxC⟩
    have hcomp := (rePartL2 n ℓ).continuous.continuousAt.tendsto.comp htend
    refine ⟨rePartL2 n ℓ (S_c.generator ⟨realEmbL2 n ℓ x, by
      rw [S_c.generator_domain]; exact hxC⟩), hcomp.congr fun t ↦ ?_⟩
    dsimp only [Function.comp_def]
    rw [map_smul, map_sub, ← realEmbL2_parabolicRealSemigroup_realOperator A_mat hℓ hμ t x,
      rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re,
      rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re]

theorem parabolicRealSemigroup_generator_eq {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    (parabolicRealSemigroup A_mat hℓ hμ).generator = parabolicRealOp A_mat ℓ μ := by
  let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  let S_real := parabolicRealSemigroup A_mat hℓ hμ
  let S_c := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  have hdom : S_real.generator.domain = (parabolicRealOp A_mat ℓ μ).domain := by
    rw [S_real.generator_domain, parabolicRealSemigroup_domain, parabolicRealOp_domain]
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  have hxS : x ∈ S_real.domain := S_real.generator_domain ▸ hx1
  have hxC_A : realEmbL2 n ℓ x ∈ (parabolicComplexOp A_mat ℓ μ).domain :=
    (parabolicComplexOp_realEmbL2 A_mat ℓ μ ⟨x, hx2⟩).1
  have hxC_S : realEmbL2 n ℓ x ∈ S_c.domain :=
    (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr hxC_A
  have hxC_gen : realEmbL2 n ℓ x ∈ S_c.generator.domain := by
    rw [S_c.generator_domain]; exact hxC_S
  have htend := (rePartL2 n ℓ).continuous.continuousAt.tendsto.comp
    (S_c.generator_tendsto ⟨realEmbL2 n ℓ x, hxC_S⟩)
  have htend' : Tendsto (fun t : ℝ ↦ (1 / t) • (S_real.realOperator t x - x))
      (𝓝[>] 0) (𝓝 (parabolicRealOp A_mat ℓ μ ⟨x, hx2⟩)) := by
    have hgen := LinearPMap.congr_fun_restrictScalars ℝ
      (generator_semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA) hxC_gen hxC_A
    have hlim : rePartL2 n ℓ (S_c.generator ⟨realEmbL2 n ℓ x, hxC_gen⟩) =
        parabolicRealOp A_mat ℓ μ ⟨x, hx2⟩ := by
      rw [hgen, (parabolicComplexOp_realEmbL2 A_mat ℓ μ ⟨x, hx2⟩).2, rePartL2_apply,
        realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re]
    rw [← hlim]
    refine htend.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_smul, map_sub, ← realEmbL2_parabolicRealSemigroup_realOperator A_mat hℓ hμ t x,
      rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re,
      rePartL2_apply, realEmbL2_apply, WithLp.ofLp_toLp, Complexification.ofReal_re]
  exact S_real.generator_eq_of_tendsto hxS htend'

end RealSemigroup

/-! ### 2. Parabolic Stability: Complex and Real Proposition 1 and Numerical Example -/

section ParabolicStabilityResults

private lemma clm_toPMap_top_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : E →L[𝕜] E)
    {x : E} (hx : x ∈ (f.toLinearMap.toPMap ⊤).domain) :
    (f.toLinearMap.toPMap ⊤) ⟨x, hx⟩ = f x :=
  LinearMap.toPMap_apply f.toLinearMap ⊤ ⟨x, Submodule.mem_top⟩

lemma parabolicReal_jump_preserves_domain {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) :
    ∀ x ∈ (parabolicRealSemigroup A_mat hℓ hμ).domain,
      ∃ hx : x ∈ ((matLpOp ℓ B_mat).toLinearMap.toPMap ⊤).domain,
        ((matLpOp ℓ B_mat).toLinearMap.toPMap ⊤) ⟨x, hx⟩ ∈
          (parabolicRealSemigroup A_mat hℓ hμ).domain := by
  intro x hx
  rw [parabolicRealSemigroup_domain] at hx ⊢
  have hx_top : x ∈ ((matLpOp ℓ B_mat).toLinearMap.toPMap ⊤).domain :=
    (LinearMap.toPMap_domain (matLpOp ℓ B_mat).toLinearMap ⊤).symm ▸ Submodule.mem_top
  refine ⟨hx_top, ?_⟩
  rw [clm_toPMap_top_apply]
  exact matLpOp_mem_vecDirichletLaplacianL2_domain ℓ B_mat hx

private lemma parabolicJumpComplexOp_apply {n : ℕ} (B_mat : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : ℝ) {z : ParabolicComplexL2 n ℓ} (hz : z ∈ (parabolicJumpComplexOp B_mat ℓ).domain) :
    parabolicJumpComplexOp B_mat ℓ ⟨z, hz⟩ = matComplexLpOp ℓ B_mat z := by
  have hz' : z ∈ ((matComplexLpOp ℓ B_mat).toLinearMap.toPMap ⊤).domain :=
    (LinearMap.toPMap_domain (matComplexLpOp ℓ B_mat).toLinearMap ⊤).symm ▸ Submodule.mem_top
  exact (LinearPMap.congr_fun (parabolicJumpComplexOp_def B_mat ℓ) hz hz').trans
    (clm_toPMap_top_apply (matComplexLpOp ℓ B_mat) hz')

private lemma realEmbL2_tvImpulsivePostJump {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hB_real : JumpPreservesDomain (parabolicRealSemigroup A_mat hℓ hμ)
      (fun _ ↦ (matLpOp ℓ B_mat).toLinearMap.toPMap ⊤))
    (hB_c : JumpPreservesDomain
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ))
      (fun _ ↦ (parabolicJumpComplexOp B_mat ℓ).restrictScalars ℝ))
    (τ : ℕ → ℝ) (x₀ : (parabolicRealSemigroup A_mat hℓ hμ).domain)
    (z₀ : (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)).domain)
    (hz₀ : (z₀ : ParabolicComplexL2 n ℓ) = realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ))
    (k : ℕ) :
    realEmbL2 n ℓ
        (tvImpulsivePostJump (parabolicRealSemigroup A_mat hℓ hμ)
          (fun _ ↦ (matLpOp ℓ B_mat).toLinearMap.toPMap ⊤) hB_real τ x₀ k :
          ParabolicL2Space n ℓ) =
      (tvImpulsivePostJump
        (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
          (isPazySectorial_parabolicComplexOp A_mat hℓ hμ))
        (fun _ ↦ (parabolicJumpComplexOp B_mat ℓ).restrictScalars ℝ) hB_c τ z₀ k :
        ParabolicComplexL2 n ℓ) := by
  induction k with
  | zero =>
    rw [tvImpulsivePostJump_zero, tvImpulsivePostJump_zero, hz₀]
  | succ k ih =>
    rw [tvImpulsivePostJump_succ, tvImpulsivePostJump_succ,
      clm_toPMap_top_apply (matLpOp ℓ B_mat),
      LinearPMap.restrictScalars_apply,
      parabolicJumpComplexOp_apply B_mat ℓ,
      ← matComplexLpOp_realEmbL2 ℓ B_mat,
      realEmbL2_parabolicRealSemigroup_realOperator A_mat hℓ hμ, ih]

private lemma realEmbL2_tvImpulsiveSol {n : ℕ}
    (A_mat B_mat : Matrix (Fin n) (Fin n) ℝ) {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hB_real : JumpPreservesDomain (parabolicRealSemigroup A_mat hℓ hμ)
      (fun _ ↦ (matLpOp ℓ B_mat).toLinearMap.toPMap ⊤))
    (hB_c : JumpPreservesDomain
      (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
        (isPazySectorial_parabolicComplexOp A_mat hℓ hμ))
      (fun _ ↦ (parabolicJumpComplexOp B_mat ℓ).restrictScalars ℝ))
    {τ : ℕ → ℝ} (hτ : StrictMono τ) (hτ_top : Tendsto τ atTop atTop)
    (x₀ : (parabolicRealSemigroup A_mat hℓ hμ).domain)
    (z₀ : (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
      (isPazySectorial_parabolicComplexOp A_mat hℓ hμ)).domain)
    (hz₀ : (z₀ : ParabolicComplexL2 n ℓ) = realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ))
    {t : ℝ} (ht : τ 0 ≤ t) :
    realEmbL2 n ℓ
        (tvImpulsiveSol (parabolicRealSemigroup A_mat hℓ hμ)
          (fun _ ↦ (matLpOp ℓ B_mat).toLinearMap.toPMap ⊤) hB_real τ hτ_top x₀ t) =
      tvImpulsiveSol
        (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ)
          (isPazySectorial_parabolicComplexOp A_mat hℓ hμ))
        (fun _ ↦ (parabolicJumpComplexOp B_mat ℓ).restrictScalars ℝ) hB_c τ hτ_top z₀ t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [tvImpulsiveSol_apply_tau_zero, tvImpulsiveSol_apply_tau_zero, hz₀]
  · let k := impulseIdx hτ_top t
    have hlt : τ k < t := tau_impulseIdx_lt hτ_top ht_pos
    have hle : t ≤ τ (k + 1) := le_tau_impulseIdx_succ hτ_top t
    rw [tvImpulsiveSol_apply_Ioc _ _ _ hτ hτ_top x₀ hlt hle,
      tvImpulsiveSol_apply_Ioc _ _ _ hτ hτ_top z₀ hlt hle,
      realEmbL2_parabolicRealSemigroup_realOperator A_mat hℓ hμ,
      realEmbL2_tvImpulsivePostJump A_mat B_mat hℓ hμ hB_real hB_c τ x₀ z₀ hz₀ k]

/-- Complexified **Proposition 1** (`revision.tex:589-592`): under `IsADTSchedule τ θ χmax` and
`repairedMIneq`, the complexified parabolic impulsive system `\eqref{PEq-1}`–`\eqref{PEq-2}` on
`ParabolicComplexL2 n ℓ` is asymptotically stable. -/
theorem proposition1_complex {n : ℕ} (A_mat B_mat P₀ : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ θ χmax : ℝ} {τ : ℕ → ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (hτ : IsADTSchedule τ θ χmax)
    (hP₀ : P₀.PosDef)
    (hM : repairedMIneq A_mat B_mat P₀ ℓ μ θ (matOmega B_mat A_mat χmax)) :
    let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
    let hAB := hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ
    IsImpulsiveAsympStable (semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA)
      (fun _ ↦ (parabolicJumpComplexOp B_mat ℓ).restrictScalars ℝ)
      (jumpPreservesDomain_const (jumpPreservesDomain_of_hasNestedCommutators hA hAB))
      τ hτ.tendsto_atTop := by
  intro hA hAB
  exact comparisonTheorem (parabolicComplexOp A_mat ℓ μ) (parabolicJumpComplexOp B_mat ℓ)
    hA hAB (hasNestedCommutatorBound_parabolicComplexOp A_mat B_mat hℓ hμ) hτ
    (comparisonConvergenceCond_parabolicComplexOp A_mat B_mat hℓ hμ (sub_pos.mpr hτ.chiMax_lt))
    (comparison_asympStable_of_repairedMIneq A_mat B_mat P₀ hℓ hμ hτ hP₀ hM)

/-- **Proposition 1** (`revision.tex:589-592`): under `IsADTSchedule τ θ χmax` and the repaired
matrix inequality `repairedMIneq` (which also implies the spectral-radius bound
`r_σ(B exp(θ A)) < exp(π² μ² θ / ℓ²)` via `repairedMIneq_implies_spectralRadius_lt`), the real
parabolic linear impulsive system `\eqref{PEq-1}`–`\eqref{PEq-2}` on
`ParabolicL2Space n ℓ = L²((0, ℓ); ℝⁿ)` is asymptotically stable. -/
theorem proposition1 {n : ℕ} (A_mat B_mat P₀ : Matrix (Fin n) (Fin n) ℝ)
    {ℓ μ θ χmax : ℝ} {τ : ℕ → ℝ} (hℓ : 0 < ℓ) (hμ : 0 < μ) (hτ : IsADTSchedule τ θ χmax)
    (hP₀ : P₀.PosDef)
    (hM : repairedMIneq A_mat B_mat P₀ ℓ μ θ (matOmega B_mat A_mat χmax)) :
    IsImpulsiveAsympStable (parabolicRealSemigroup A_mat hℓ hμ)
      (fun _ ↦ (matLpOp ℓ B_mat).toLinearMap.toPMap ⊤)
      (jumpPreservesDomain_const (parabolicReal_jump_preserves_domain A_mat B_mat hℓ hμ))
      τ hτ.tendsto_atTop := by
  let hA := isPazySectorial_parabolicComplexOp A_mat hℓ hμ
  let hAB := hasNestedCommutators_parabolicComplexOp A_mat B_mat ℓ μ
  let S_real := parabolicRealSemigroup A_mat hℓ hμ
  let S_c := semigroupOfPazy (parabolicComplexOp A_mat ℓ μ) hA
  have hc := proposition1_complex A_mat B_mat P₀ hℓ hμ hτ hP₀ hM
  rw [isImpulsiveAsympStable_iff, isImpulsiveLyapStable_iff, isImpulsiveAttractive_iff] at hc ⊢
  let mkZ₀ : S_real.domain → S_c.domain := fun x₀ ↦
    ⟨realEmbL2 n ℓ (x₀ : ParabolicL2Space n ℓ), by
      have hx₀ : (x₀ : ParabolicL2Space n ℓ) ∈ (parabolicRealOp A_mat ℓ μ).domain := by
        rw [parabolicRealOp_domain, ← parabolicRealSemigroup_domain A_mat hℓ hμ]
        exact x₀.2
      exact (mem_semigroupOfPazy_domain_iff (parabolicComplexOp A_mat ℓ μ) hA _).mpr
        (parabolicComplexOp_realEmbL2 A_mat ℓ μ ⟨(x₀ : ParabolicL2Space n ℓ), hx₀⟩).1⟩
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hstab⟩ := hc.1 ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ t ht ↦ ?_⟩
    have hz₀ : ‖(mkZ₀ x₀ : ParabolicComplexL2 n ℓ)‖ < δ := by
      simpa [mkZ₀, (realEmbL2 n ℓ).norm_map] using hx₀
    have hsol := hstab (mkZ₀ x₀) hz₀ t ht
    rw [← (realEmbL2 n ℓ).norm_map,
      realEmbL2_tvImpulsiveSol A_mat B_mat hℓ hμ _ _ hτ.strictMono hτ.tendsto_atTop x₀ (mkZ₀ x₀)
        rfl ht]
    exact hsol
  · intro x₀
    have hatt := hc.2 (mkZ₀ x₀)
    rw [Metric.tendsto_atTop] at hatt ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hatt ε hε
    refine ⟨max T (τ 0), fun t ht ↦ ?_⟩
    have hsol := hT t ((le_max_left T (τ 0)).trans ht)
    rw [dist_zero_right] at hsol ⊢
    rw [← (realEmbL2 n ℓ).norm_map,
      realEmbL2_tvImpulsiveSol A_mat B_mat hℓ hμ _ _ hτ.strictMono hτ.tendsto_atTop x₀ (mkZ₀ x₀)
        rfl ((le_max_right T (τ 0)).trans ht)]
    exact hsol

/-- Positivity of `exEll = π` in the numerical example. -/
lemma exEll_pos : 0 < exEll := by
  rw [exEll_def]
  exact Real.pi_pos

/-- Positivity of `exMu = 1` in the numerical example. -/
lemma exMu_pos : 0 < exMu := by
  rw [exMu_def]
  exact one_pos

private lemma exists_nonzero_parabolicRealDomain :
    ∃ x₀ : (parabolicRealSemigroup exA exEll_pos exMu_pos).domain,
      (x₀ : ParabolicL2Space 2 exEll) ≠ 0 := by
  have hne : (intervalDomain 0 exEll : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_intervalDomain_iff.mpr exEll_pos
  have hmeas_pos : 0 < volume (intervalDomain 0 exEll : Set (EuclideanSpace ℝ (Fin 1))) :=
    (intervalDomain 0 exEll).isOpen.measure_pos volume hne
  have hmeas_lt : volume (intervalDomain 0 exEll : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    isBounded_intervalDomain.measure_lt_top
  let μm := volume.restrict (intervalDomain 0 exEll : Set (EuclideanSpace ℝ (Fin 1)))
  have : IsFiniteMeasure μm := ⟨by
    simpa only [μm, Measure.restrict_apply_univ] using hmeas_lt⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    simpa [v₀] using congrFun (congrArg WithLp.ofLp h) 0
  let y : ParabolicL2Space 2 exEll := (memLp_const (μ := μm) v₀).toLp _
  have hy0 : y ≠ 0 := by
    intro hy
    have hae : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ v₀) =ᵐ[μm] 0 :=
      (MemLp.coeFn_toLp (memLp_const (μ := μm) v₀)).symm.trans
        (hy ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 μm)
    have h0 : μm {x | v₀ ≠ 0} = 0 := by
      simpa only [Filter.EventuallyEq, ae_iff, Pi.zero_apply] using hae
    have hset : {x : EuclideanSpace ℝ (Fin 1) | v₀ ≠ 0} = Set.univ :=
      Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hv₀⟩
    dsimp only [μm] at h0
    rw [hset, Measure.restrict_apply_univ] at h0
    exact hmeas_pos.ne' h0
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨x, hx_ball, hx_dom⟩ :=
    Metric.dense_iff.mp (dense_vecDirichletLaplacianL2_domain 2 exEll) y (‖y‖ / 2)
      (half_pos hy_norm)
  have hx0 : x ≠ 0 := by
    intro h0
    have hd : dist x y < ‖y‖ / 2 := Metric.mem_ball.mp hx_ball
    rw [h0, dist_zero_left] at hd
    linarith
  exact ⟨⟨x, (parabolicRealSemigroup_domain exA exEll_pos exMu_pos).symm ▸ hx_dom⟩, hx0⟩

/-- End-to-end asymptotic stability of the `2 × 2` parabolic impulsive PDE in Section 5
(`revision.tex:593-609`, parameters `exEll = π`, `exMu = 1`, `exTheta = 1`, `exChiMax = 0.1`,
`exA`, `exB`) for every impulse sequence `τ` satisfying `IsADTSchedule τ exTheta exChiMax`. -/
theorem parabolicNumericalExample_asympStable {τ : ℕ → ℝ}
    (hτ : IsADTSchedule τ exTheta exChiMax) :
    IsImpulsiveAsympStable
      (parabolicRealSemigroup exA exEll_pos exMu_pos)
      (fun _ ↦ (matLpOp exEll exB).toLinearMap.toPMap ⊤)
      (jumpPreservesDomain_const
        (parabolicReal_jump_preserves_domain exA exB exEll_pos exMu_pos))
      τ hτ.tendsto_atTop :=
  proposition1 exA exB exP₀ exEll_pos exMu_pos hτ
    (by simpa [exP₀_def] using Matrix.PosDef.one (n := Fin 2) (R := ℝ)) ex_repairedMIneq

/-- Combined Section 5 properties of the `2 × 2` numerical example (`revision.tex:593-609`):
(1) `exA - (π² exMu² / exEll²) I` is not Hurwitz, (2) `exB` is not Schur,
(3) `matOmega exB exA exChiMax < 9/50`, (4) the spectral-radius inequality of Proposition 1 holds,
and (5) the impulsive parabolic system is asymptotically stable for every `IsADTSchedule`. -/
theorem parabolicNumericalExample_unstable_subsystems :
    (∃ (lam : ℝ) (v : Fin 2 → ℝ), 0 < lam ∧ v ≠ 0 ∧
        (exA - (Real.pi ^ 2 * exMu ^ 2 / exEll ^ 2) • 1) *ᵥ v = lam • v) ∧
      (∃ (lam : ℝ) (v : Fin 2 → ℝ), 1 < lam ∧ v ≠ 0 ∧ exB *ᵥ v = lam • v) ∧
      matOmega exB exA exChiMax < 9 / 50 ∧
      spectralRadius ℂ ((exB * NormedSpace.exp (exTheta • exA)).map Complex.ofReal) <
        ENNReal.ofReal (Real.exp (Real.pi ^ 2 * exMu ^ 2 * exTheta / exEll ^ 2)) ∧
      ∀ {τ : ℕ → ℝ} (hτ : IsADTSchedule τ exTheta exChiMax),
        IsImpulsiveAsympStable
          (parabolicRealSemigroup exA exEll_pos exMu_pos)
          (fun _ ↦ (matLpOp exEll exB).toLinearMap.toPMap ⊤)
          (jumpPreservesDomain_const
            (parabolicReal_jump_preserves_domain exA exB exEll_pos exMu_pos))
          τ hτ.tendsto_atTop :=
  ⟨exA_not_hurwitz, exB_not_schur, ex_matOmega_lt,
    repairedMIneq_implies_spectralRadius_lt
      (by simpa [exP₀_def] using Matrix.PosDef.one (n := Fin 2) (R := ℝ))
      (matOmega_nonneg exB exA (by norm_num [exChiMax_def])) ex_repairedMIneq,
    fun hτ ↦ parabolicNumericalExample_asympStable hτ⟩

/-- Non-vacuity witness for `proposition1`: an explicit non-constant-dwell-time schedule
`τ k = k + (if k = 0 then 0 else if k % 2 = 0 then 1/20 else -1/20)` satisfying
`IsADTSchedule τ exTheta exChiMax`, yielding concrete asymptotic stability together with a nonzero
initial state in `dom(A)`. -/
theorem parabolicNumericalExample_nonvacuous :
    ∃ (τ : ℕ → ℝ) (hτ : IsADTSchedule τ exTheta exChiMax)
      (x₀ : (parabolicRealSemigroup exA exEll_pos exMu_pos).domain),
      (τ 2 - τ 1 ≠ τ 1 - τ 0) ∧ (x₀ : ParabolicL2Space 2 exEll) ≠ 0 ∧
      IsImpulsiveAsympStable
        (parabolicRealSemigroup exA exEll_pos exMu_pos)
        (fun _ ↦ (matLpOp exEll exB).toLinearMap.toPMap ⊤)
        (jumpPreservesDomain_const
          (parabolicReal_jump_preserves_domain exA exB exEll_pos exMu_pos))
        τ hτ.tendsto_atTop := by
  let δ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k % 2 = 0 then (1 / 20 : ℝ) else -(1 / 20 : ℝ)
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) + δ k
  have hδ_bd (k : ℕ) : |δ k| ≤ 1 / 10 := by
    dsimp only [δ]
    split_ifs <;> norm_num
  have hδ_lt (k : ℕ) : δ k - δ (k + 1) < 1 := by
    have hk := abs_le.mp (hδ_bd k)
    have hk1 := abs_le.mp (hδ_bd (k + 1))
    linarith
  have hτ_mono : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [τ]
    push_cast
    linarith [hδ_lt k]
  have hτ0 : τ 0 = 0 := by simp [τ, δ]
  have hτ_adt : IsADTSchedule τ exTheta exChiMax := by
    refine (isADTSchedule_iff τ exTheta exChiMax).mpr
      ⟨by norm_num [exTheta_def], by norm_num [exChiMax_def],
      by norm_num [exTheta_def, exChiMax_def], hτ_mono, fun k ↦ ?_⟩
    rw [exTheta_def, exChiMax_def, hτ0, sub_zero, mul_one]
    simpa [τ] using hδ_bd k
  obtain ⟨x₀, hx₀⟩ := exists_nonzero_parabolicRealDomain
  refine ⟨τ, hτ_adt, x₀, ?_, hx₀, parabolicNumericalExample_asympStable hτ_adt⟩
  norm_num [τ, δ]

end ParabolicStabilityResults

end Papers.arxiv_2308_05615
end
