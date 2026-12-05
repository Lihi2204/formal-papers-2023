module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Basic

import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros

/-!
# Uncompleted Dirichlet $L$-Function Helpers for Section 4.2

Internal analytic helpers establishing the normal-form uncompleted $L$-function identification,
asymmetric functional equation, and nonpositive-half-plane trivial-zero structure for nonprincipal
primitive Dirichlet characters, used in `DirichletBounds`, `DirichletLogDeriv`, and
`DirichletExplicit`.
-/

public section

namespace Papers.arxiv_2304_13605

open Complex ComplexConjugate Filter Topology TauCeti.LFunctions

private lemma meromorphicNFAt_conj_conj {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicNFAt f (conj x)) :
    MeromorphicNFAt (conj ∘ f ∘ conj) x := by
  rw [meromorphicNFAt_iff_analyticAt_or] at hf ⊢
  rcases hf with ha | ⟨hm, ho, hz⟩
  · exact Or.inl (TauCeti.analyticAt_conj_conj_iff.mpr ha)
  · exact Or.inr ⟨TauCeti.meromorphicAt_conj_conj_iff.mpr hm,
      by simpa only [TauCeti.meromorphicOrderAt_conj_conj] using ho,
      by simp [Function.comp_apply, hz]⟩

private lemma toMeromorphicNFOn_univ_conj_conj (f : ℂ → ℂ) (s : ℂ) :
    toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ s =
      conj (toMeromorphicNFOn f Set.univ (conj s)) := by
  by_cases hf : Meromorphic f
  · have hfc : Meromorphic (conj ∘ f ∘ conj) := hf.conj_conj
    have hnf1 : MeromorphicNFOn (toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ) Set.univ :=
      meromorphicNFOn_toMeromorphicNFOn _ _
    have hnf2 : MeromorphicNFOn (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) Set.univ :=
      fun z _ ↦ meromorphicNFAt_conj_conj
        (meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ _))
    have hev1 : toMeromorphicNFOn (conj ∘ f ∘ conj) Set.univ =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) :=
      hfc.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)
    have hconj : Tendsto conj (𝓝[≠] s) (𝓝[≠] (conj s)) :=
      Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin fun z hz ↦
        (starRingEnd ℂ).injective.ne hz
    have hev2 : (conj ∘ toMeromorphicNFOn f Set.univ ∘ conj) =ᶠ[𝓝[≠] s] (conj ∘ f ∘ conj) := by
      filter_upwards [hconj.eventually
          (hf.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (conj s)))]
        with z hz
      simp [Function.comp_apply, hz]
    exact (((hnf1 (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hnf2 (Set.mem_univ s))).mp (hev1.trans hev2.symm)).eq_of_nhds
  · have hnf : ¬ MeromorphicOn f Set.univ := fun h ↦ hf (meromorphicOn_univ.mp h)
    have hnfc : ¬ MeromorphicOn (conj ∘ f ∘ conj) Set.univ := by
      intro hc
      apply hf
      intro z
      simpa only [Complex.conj_conj] using
        TauCeti.meromorphicAt_conj_conj_iff.mp (meromorphicOn_univ.mp hc (conj z))
    simp [toMeromorphicNFOn_of_not_meromorphicOn hnf, toMeromorphicNFOn_of_not_meromorphicOn hnfc]

private lemma analyticAt_conductor_cpow_neg_div_two (d : AnalyticLFunctionData) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s := by
  have hpos : 0 < (((d.conductor : ℕ) : ℂ).re) := by exact_mod_cast d.conductor.pos
  fun_prop (disch := exact Or.inl hpos)

/-- Normal-form uncompleted $L$-function associated to a completed $L$-function record `d`. -/
noncomputable def uncompletedLFunction (d : AnalyticLFunctionData) : ℂ → ℂ :=
  toMeromorphicNFOn
    (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) Set.univ

private lemma meromorphicNFOn_uncompletedLFunction (d : AnalyticLFunctionData) :
    MeromorphicNFOn (uncompletedLFunction d) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ _

private lemma meromorphic_raw_uncompleted {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) :
    Meromorphic (fun s ↦ ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
      d.completed s) :=
  fun s ↦ (((analyticAt_conductor_cpow_neg_div_two d s).mul
    (d.analyticAt_invGammaFactor s)).meromorphicAt).mul (hM.meromorphic s)

private lemma uncompletedLFunction_eventuallyEq {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    uncompletedLFunction d =ᶠ[𝓝[≠] s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z :=
  (meromorphic_raw_uncompleted hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ s)

private lemma analyticAt_uncompletedLFunction_of_polarOrder_eq_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    AnalyticAt ℂ (uncompletedLFunction d) s := by
  have ha : AnalyticAt ℂ
      (fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z) s :=
    ((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs)
  have heq : uncompletedLFunction d =ᶠ[𝓝 s]
      fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) * d.invGammaFactor z * d.completed z :=
    ((meromorphicNFOn_uncompletedLFunction d
        (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp (uncompletedLFunction_eventuallyEq hM s)
  exact ha.congr heq.symm

private lemma uncompletedLFunction_apply_of_polarOrder_eq_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0) :
    uncompletedLFunction d s =
      ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s :=
  TauCeti.toMeromorphicNFOn_apply_of_analyticAt (meromorphic_raw_uncompleted hM)
    (((analyticAt_conductor_cpow_neg_div_two d s).mul (d.analyticAt_invGammaFactor s)).mul
      (hM.analyticAt s hs))

private lemma completed_eq_mul_uncompletedLFunction {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hγ : d.gammaFactor s ≠ 0) :
    d.completed s =
      ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * uncompletedLFunction d s := by
  rw [uncompletedLFunction_apply_of_polarOrder_eq_zero hM hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.gammaFactor s * d.invGammaFactor s = 1 := by
    rw [mul_comm]
    exact d.invGammaFactor_mul_gammaFactor hγ
  calc
    d.completed s = 1 * 1 * d.completed s := by ring
    _ = (((d.conductor : ℕ) : ℂ) ^ (s / 2) * ((d.conductor : ℕ) : ℂ) ^ (-s / 2)) *
          (d.gammaFactor s * d.invGammaFactor s) * d.completed s := by rw [hpow, hγinv]
    _ = ((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s *
          (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s * d.completed s) := by ring

private lemma uncompletedLFunction_eq_LSeries {d : AnalyticLFunctionData}
    (hD : d.HasDirichletAgreement) (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : 1 < s.re)
    (hp : d.polarOrder s = 0) (hγ : d.gammaFactor s ≠ 0) :
    uncompletedLFunction d s = LSeries d.coeff s := by
  rw [uncompletedLFunction_apply_of_polarOrder_eq_zero hM hp, hD.completed_eq s hs]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2) = 1 := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    ring_nf
    exact cpow_zero _
  have hγinv : d.invGammaFactor s * d.gammaFactor s = 1 := d.invGammaFactor_mul_gammaFactor hγ
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (((d.conductor : ℕ) : ℂ) ^ (s / 2) * d.gammaFactor s * LSeries d.coeff s) =
      (((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ (s / 2)) *
        (d.invGammaFactor s * d.gammaFactor s) * LSeries d.coeff s := by ring
    _ = LSeries d.coeff s := by rw [hpow, hγinv, one_mul, one_mul]

private lemma meromorphicOrderAt_uncompletedLFunction {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) (s : ℂ) :
    meromorphicOrderAt (uncompletedLFunction d) s =
      meromorphicOrderAt d.invGammaFactor s + meromorphicOrderAt d.completed s := by
  have hc : AnalyticAt ℂ (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s :=
    analyticAt_conductor_cpow_neg_div_two d s
  have hc0 : meromorphicOrderAt (fun z : ℂ ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2)) s = 0 :=
    hc.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero)))
  rw [meromorphicOrderAt_congr (uncompletedLFunction_eventuallyEq hM s),
    fun_meromorphicOrderAt_mul (f := fun z ↦ ((d.conductor : ℕ) : ℂ) ^ (-z / 2) *
      d.invGammaFactor z) (g := d.completed)
      ((hc.mul (d.analyticAt_invGammaFactor s)).meromorphicAt) (hM.meromorphic s),
    fun_meromorphicOrderAt_mul hc.meromorphicAt (d.analyticAt_invGammaFactor s).meromorphicAt,
    hc0, zero_add]

private lemma analyticOrderAt_uncompletedLFunction_of_completed_ne_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    analyticOrderAt (uncompletedLFunction d) s = analyticOrderAt d.invGammaFactor s := by
  have haL := analyticAt_uncompletedLFunction_of_polarOrder_eq_zero hM hs
  have hac := hM.analyticAt s hs
  have hord := meromorphicOrderAt_uncompletedLFunction hM s
  rw [haL.meromorphicOrderAt_eq, (d.analyticAt_invGammaFactor s).meromorphicOrderAt_eq,
    hac.meromorphicOrderAt_eq, hac.analyticOrderAt_eq_zero.mpr hne] at hord
  simp only [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero, add_zero] at hord
  exact ENat.map_natCast_injective hord

private lemma uncompletedLFunction_eq_zero_iff_of_completed_ne_zero {d : AnalyticLFunctionData}
    (hM : d.HasMeromorphicContinuation) {s : ℂ} (hs : d.polarOrder s = 0)
    (hne : d.completed s ≠ 0) :
    uncompletedLFunction d s = 0 ↔
      (∃ μ ∈ d.gammaR, ∃ n : ℕ, s + μ = -(2 * (n : ℂ))) ∨
        (∃ ν ∈ d.gammaC, ∃ n : ℕ, s + ν = -(n : ℂ)) := by
  rw [uncompletedLFunction_apply_of_polarOrder_eq_zero hM hs, mul_eq_zero, or_iff_left hne,
    mul_eq_zero,
    or_iff_right (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))),
    d.invGammaFactor_eq_zero_iff_exists]

/-- Asymmetric functional equation for the normal-form uncompleted $L$-function of a completed
$L$-function record satisfying `HasFunctionalEquation`. -/
theorem uncompletedLFunction_eq_mul_dual_one_sub {d : AnalyticLFunctionData}
    (hF : d.HasFunctionalEquation) (hM : d.HasMeromorphicContinuation) {s : ℂ}
    (hs : d.polarOrder s = 0) (hγ : d.dual.gammaFactor (1 - s) ≠ 0) :
    uncompletedLFunction d s =
      d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * uncompletedLFunction d.dual (1 - s) := by
  have hs' : d.polarOrder (1 - conj s) = 0 := by rw [hF.polarOrder_one_sub_conj, hs]
  have hdual_pole : d.dual.polarOrder (1 - s) = 0 := by
    rw [AnalyticLFunctionData.dual_polarOrder_apply, map_sub, map_one]
    exact hs'
  rw [uncompletedLFunction_apply_of_polarOrder_eq_zero hM hs, hF.completed_eq s hs hs',
    completed_eq_mul_uncompletedLFunction hM.dual hdual_pole hγ,
    AnalyticLFunctionData.dual_conductor]
  have hpow : ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) =
      ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr d.conductor.ne_zero)]
    congr 1
    ring
  calc
    ((d.conductor : ℕ) : ℂ) ^ (-s / 2) * d.invGammaFactor s *
        (d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2) * d.dual.gammaFactor (1 - s) *
          uncompletedLFunction d.dual (1 - s))) =
      d.rootNumber * (((d.conductor : ℕ) : ℂ) ^ (-s / 2) *
        ((d.conductor : ℕ) : ℂ) ^ ((1 - s) / 2)) * d.invGammaFactor s *
        d.dual.gammaFactor (1 - s) * uncompletedLFunction d.dual (1 - s) := by ring
    _ = d.rootNumber * ((d.conductor : ℕ) : ℂ) ^ ((1 : ℂ) / 2 - s) * d.invGammaFactor s *
          d.dual.gammaFactor (1 - s) * uncompletedLFunction d.dual (1 - s) := by rw [hpow]

/-- Identification of `uncompletedLFunction (dirichletData χ hχ)` with `χ.LFunction` for a
nonprincipal primitive Dirichlet character `χ ≠ 1`. -/
theorem dirichletData_uncompletedLFunction_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    uncompletedLFunction (dirichletData χ hχ) = χ.LFunction := by
  have hp0 : ∀ s : ℂ, (dirichletData χ hχ).polarOrder s = 0 := fun s ↦ by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have haL : AnalyticOnNhd ℂ (uncompletedLFunction (dirichletData χ hχ)) Set.univ := fun s _ ↦
    analyticAt_uncompletedLFunction_of_polarOrder_eq_zero
      (dirichletData_hasMeromorphicContinuation χ hχ) (hp0 s)
  have haχ : AnalyticOnNhd ℂ χ.LFunction Set.univ := fun s _ ↦
    (DirichletCharacter.differentiable_LFunction hne).analyticAt s
  refine TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane haL.meromorphicNFOn haχ.meromorphicNFOn
    (σ := 1) fun s hs ↦ ?_
  have hγ : (dirichletData χ hχ).gammaFactor s ≠ 0 := by
    rw [dirichletData_gammaFactor]
    exact χ.gammaFactor_ne_zero_of_re_pos (by linarith [Set.mem_ofPred_eq.mp hs])
  rw [uncompletedLFunction_eq_LSeries (dirichletData_hasDirichletAgreement χ hχ)
    (dirichletData_hasMeromorphicContinuation χ hχ) hs (hp0 s) hγ,
    χ.LFunction_eq_LSeries hs]
  exact LSeries_congr (fun hn ↦ dirichletData_coeff_of_ne_zero χ hχ hn) s

private lemma subsingleton_subtype_eq_neg_two_mul (z : ℂ) :
    Subsingleton {m : ℕ // z = -(2 * (m : ℂ))} :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    have hre := congrArg Complex.re (ha.symm.trans hb)
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at hre
    exact_mod_cast (by linarith : (a : ℝ) = b)⟩

private lemma analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      analyticOrderAt (dirichletData χ hχ).invGammaFactor s := by
  rw [← dirichletData_uncompletedLFunction_eq χ hχ hne]
  have hp : (dirichletData χ hχ).polarOrder s = 0 := by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have hc : (dirichletData χ hχ).completed s ≠ 0 := by
    rw [← congrFun (dirichletData_entireCompletion_of_ne_one χ hχ hne) s]
    exact dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ hs
  exact analyticOrderAt_uncompletedLFunction_of_completed_ne_zero
    (dirichletData_hasMeromorphicContinuation χ hχ) hp hc

/-- Analytic vanishing order of `χ.LFunction` on `Re(s) ≤ 0` for an even primitive character. -/
theorem dirichlet_analyticOrderAt_LFunction_of_even_of_re_nonpos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {s : ℂ}
    (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      (Nat.card {n : ℕ // s = -(2 * (n : ℂ))} : ℕ∞) := by
  classical
  rw [analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos hχ hne hs,
    (dirichletData χ hχ).analyticOrderAt_invGammaFactor_eq_count]
  have hC : ((dirichletData χ hχ).gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ)) = 0 := by simp
  rw [hC, add_zero, dirichletData_gammaR, ite_eq_left he, ← Multiset.cons_zero]
  by_cases hex : ∃ n : ℕ, s = -(2 * (n : ℂ))
  · obtain ⟨n, rfl⟩ := hex
    have hne_sub : Nonempty {m : ℕ // -(2 * (n : ℂ)) = -(2 * (m : ℂ))} := ⟨⟨n, rfl⟩⟩
    rw [Multiset.countP_cons_of_pos _ ⟨n, by simp⟩, Multiset.countP_zero,
      @Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _)]
  · have hex' : ¬ ∃ m : ℕ, s + 0 = -(2 * (m : ℂ)) := by simpa using hex
    have hempty : IsEmpty {m : ℕ // s = -(2 * (m : ℂ))} := ⟨fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩⟩
    rw [Multiset.countP_cons_of_neg (a := (0 : ℂ)) _ hex', Multiset.countP_zero,
      @Nat.card_of_isEmpty _ hempty]

/-- Analytic vanishing order of `χ.LFunction` on `Re(s) ≤ 0` for an odd primitive character. -/
theorem dirichlet_analyticOrderAt_LFunction_of_odd_of_re_nonpos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {s : ℂ}
    (hs : s.re ≤ 0) :
    analyticOrderAt χ.LFunction s =
      (Nat.card {n : ℕ // s + 1 = -(2 * (n : ℂ))} : ℕ∞) := by
  classical
  rw [analyticOrderAt_LFunction_eq_invGammaFactor_of_re_nonpos hχ hne hs,
    (dirichletData χ hχ).analyticOrderAt_invGammaFactor_eq_count]
  have hC : ((dirichletData χ hχ).gammaC.countP fun ν ↦ ∃ n : ℕ, s + ν = -(n : ℂ)) = 0 := by simp
  rw [hC, add_zero, dirichletData_gammaR, ite_eq_right (DirichletCharacter.Odd.not_even χ ho),
    ← Multiset.cons_zero]
  by_cases hex : ∃ n : ℕ, s + 1 = -(2 * (n : ℂ))
  · rcases hex with ⟨n, hn⟩
    have hne_sub : Nonempty {m : ℕ // s + 1 = -(2 * (m : ℂ))} := ⟨⟨n, hn⟩⟩
    rw [Multiset.countP_cons_of_pos _ ⟨n, hn⟩, Multiset.countP_zero,
      @Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _)]
  · have hempty : IsEmpty {m : ℕ // s + 1 = -(2 * (m : ℂ))} := ⟨fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩⟩
    rw [Multiset.countP_cons_of_neg (a := (1 : ℂ)) _ hex, Multiset.countP_zero,
      @Nat.card_of_isEmpty _ hempty]

/-- Characterization of trivial zeros of `χ.LFunction` on `Re(s) ≤ 0`. -/
theorem dirichlet_LFunction_eq_zero_iff_exists_of_re_nonpos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0) :
    χ.LFunction s = 0 ↔
      (χ.Even ∧ ∃ n : ℕ, s = -(2 * (n : ℂ))) ∨
        (χ.Odd ∧ ∃ n : ℕ, s + 1 = -(2 * (n : ℂ))) := by
  rw [← congrFun (dirichletData_uncompletedLFunction_eq χ hχ hne) s]
  have hp : (dirichletData χ hχ).polarOrder s = 0 := by
    rw [dirichletData_polarOrder_eq_zero χ hχ hne]
    rfl
  have hc : (dirichletData χ hχ).completed s ≠ 0 := by
    rw [← congrFun (dirichletData_entireCompletion_of_ne_one χ hχ hne) s]
    exact dirichletData_entireCompletion_ne_zero_of_re_nonpos χ hχ hs
  rw [uncompletedLFunction_eq_zero_iff_of_completed_ne_zero
    (dirichletData_hasMeromorphicContinuation χ hχ) hp hc]
  classical
  rcases χ.even_or_odd with he | ho
  · simp [he, DirichletCharacter.Even.not_odd χ he]
  · simp [ho, DirichletCharacter.Odd.not_even χ ho]

/-- Simple trivial zero at `s = 0` for an even nonprincipal primitive Dirichlet character. -/
theorem dirichlet_analyticOrderAt_LFunction_zero_of_even {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) :
    analyticOrderAt χ.LFunction 0 = 1 := by
  rw [dirichlet_analyticOrderAt_LFunction_of_even_of_re_nonpos hχ hne he (by simp)]
  have hne_sub : Nonempty {n : ℕ // (0 : ℂ) = -(2 * (n : ℂ))} := ⟨⟨0, by simp⟩⟩
  rw [@Nat.card_unique _ hne_sub (subsingleton_subtype_eq_neg_two_mul _), Nat.cast_one]

/-- Nonvanishing at `s = 0` for an odd nonprincipal primitive Dirichlet character. -/
theorem dirichlet_analyticOrderAt_LFunction_zero_of_odd {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) :
    analyticOrderAt χ.LFunction 0 = 0 := by
  rw [dirichlet_analyticOrderAt_LFunction_of_odd_of_re_nonpos hχ hne ho (by simp)]
  have hempty : IsEmpty {n : ℕ // (0 : ℂ) + 1 = -(2 * (n : ℂ))} :=
    ⟨fun ⟨n, hn⟩ ↦ by
      have hre := congrArg Complex.re hn
      simp only [zero_add, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
        mul_zero, sub_zero] at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith⟩
  rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero]

/-- Parity criterion at `s = 0` for a nonprincipal primitive Dirichlet character. -/
theorem dirichlet_LFunction_zero_eq_zero_iff_even {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 0 = 0 ↔ χ.Even := by
  have ha := (DirichletCharacter.differentiable_LFunction hne).analyticAt 0
  rw [← ha.analyticOrderAt_ne_zero]
  rcases χ.even_or_odd with he | ho
  · simp [he, dirichlet_analyticOrderAt_LFunction_zero_of_even hχ hne he]
  · simp [DirichletCharacter.Odd.not_even χ ho,
      dirichlet_analyticOrderAt_LFunction_zero_of_odd hχ hne ho]

end Papers.arxiv_2304_13605
