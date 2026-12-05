module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2303_00267.Errata
public import Papers.arxiv_2303_00267.Locus

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Counterexamples on Genuine Carriers for Linear Pullback Errata (Part II)

This module formalizes genuine-carrier counterexamples demonstrating the exact boundary conditions
where three pullback claims in `sass.tex` (`arXiv:2303.00267v1`)
require additional hypotheses:

1. **Pullback homeomorphism onto `vLocus (ker φ)`** (Proposition `\label{conmap}` part `(2)`):
   over the semiring `ℕ`, the canonical surjection `φ : ℕ →ₗ[ℕ] ZMod 2` satisfies contraction and
   has nonempty domain space, yet `SubsemimoduleSpace (properSubmodules ℕ (ZMod 2))` is not
   homeomorphic to `vLocus (properSubmodules ℕ ℕ) (LinearMap.ker φ)`
   (`surjective_contraction_nonempty_not_homeomorph_properSubmodules_nat_zmod2`).
2. **Dense range of `pullbackMap`** (Proposition `\label{conmap}` part `(3)`): for the canonical
   inclusion `ℤ →ₗ[ℤ] ℤ_{(2)}`, `maximalSubmodules` satisfies contraction, nonemptiness of the
   domain space, and `LinearMap.ker φ ≤ sInf (maximalSubmodules ℤ ℤ)`, yet the range of
   `pullbackMap` is not dense
   (`contraction_maximalSubmodules_int_localization_two`,
   `ker_le_sInf_and_not_denseRange_pullbackMap_maximalSubmodules`).
3. **Quotient projection homeomorphism** (Corollary following Proposition `\label{conmap}`):
   over `ℚ`, for `M = ℚ × ℚ` and `N = span ℚ {(1, 0)}`, the quotient projection `N.mkQ` satisfies
   contraction for `minimalPrimeSubmodules` and `vLocus` of `N` is nonempty, yet
   `SubsemimoduleSpace (minimalPrimeSubmodules ℚ (M ⧸ N))` is not homeomorphic to `vLocus`
   (`contraction_nonempty_not_homeomorph_quotient_minimalPrime_rat_prod`).

## Main declarations

- `surjective_contraction_nonempty_not_homeomorph_properSubmodules_nat_zmod2`
- `contraction_maximalSubmodules_int_localization_two`
- `ker_le_sInf_and_not_denseRange_pullbackMap_maximalSubmodules`
- `contraction_nonempty_not_homeomorph_quotient_minimalPrime_rat_prod`

## Source correspondence

- `sass.tex` (`arXiv:2303.00267v1`):
  - Counterexamples to Proposition `\label{conmap}` parts `(2)` and `(3)` and its quotient
    corollary.

All results are proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00267

/-! ### Counterexamples 5a, 5b, 5c: Linear pullback map boundaries -/

section CounterexampleFive

/-- Over the semiring `ℕ`, the canonical surjection `φ : ℕ →ₗ[ℕ] ZMod 2` satisfies the contraction
property for `properSubmodules`, and `SubsemimoduleSpace (properSubmodules ℕ (ZMod 2))` is
nonempty, yet it is not homeomorphic to `vLocus (properSubmodules ℕ ℕ) (LinearMap.ker φ)`. -/
theorem surjective_contraction_nonempty_not_homeomorph_properSubmodules_nat_zmod2 :
    let φ : ℕ →ₗ[ℕ] ZMod 2 :=
      { toFun := (↑), map_add' := Nat.cast_add, map_smul' := fun r x ↦ by simp }
    let D := properSubmodules ℕ ℕ
    let D' := properSubmodules ℕ (ZMod 2)
    Function.Surjective φ ∧
      (∀ N' ∈ D', N'.comap φ ∈ D) ∧
      Nonempty (SubsemimoduleSpace D') ∧
      ¬ Nonempty (SubsemimoduleSpace D' ≃ₜ vLocus D (LinearMap.ker φ)) := by
  intro φ D D'
  have hsurj : Function.Surjective φ := fun y ↦ by
    fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hcon : ∀ N' ∈ D', N'.comap φ ∈ D := by
    intro N' hN'
    rw [mem_properSubmodules_iff] at hN' ⊢
    intro htop
    apply hN'
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact Submodule.mem_comap.mp (htop.symm ▸ Submodule.mem_top)
  have hbot_ne : (⊥ : Submodule ℕ (ZMod 2)) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ZMod 2) ∈ (⊥ : Submodule ℕ (ZMod 2)) := htop.symm ▸ Submodule.mem_top
    exact one_ne_zero ((Submodule.mem_bot ℕ).mp h1)
  have hne : Nonempty (SubsemimoduleSpace D') :=
    ⟨⟨⊥, mem_properSubmodules_iff.mpr hbot_ne⟩⟩
  refine ⟨hsurj, hcon, hne, ?_⟩
  rintro ⟨e⟩
  have hsub_dom : Subsingleton (SubsemimoduleSpace D') := by
    refine ⟨fun L₁ L₂ ↦ SubsemimoduleSpace.ext ?_⟩
    have hzero : ∀ L : SubsemimoduleSpace D', L.toSubmodule = ⊥ := fun L ↦ by
      refine eq_bot_iff.mpr fun y hy ↦ ?_
      fin_cases y
      · exact Submodule.zero_mem _
      · exfalso
        apply mem_properSubmodules_iff.mp L.mem
        refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
        fin_cases z
        · exact L.toSubmodule.zero_mem
        · exact hy
    rw [hzero L₁, hzero L₂]
  have hsub_cod : Subsingleton (vLocus D (LinearMap.ker φ)) := e.symm.injective.subsingleton
  let K₁ : Submodule ℕ ℕ := Submodule.span ℕ {(2 : ℕ)}
  let K₂ : Submodule ℕ ℕ := Submodule.span ℕ {(2 : ℕ), (3 : ℕ)}
  have hge2_sub : ∀ n ∈ K₂, n = 0 ∨ 2 ≤ n := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | hx <;> rcases ihy with rfl | hy <;> omega
    | smul r x _ ihx =>
      rw [smul_eq_mul]
      rcases eq_or_ne r 0 with rfl | hr0
      · exact Or.inl (zero_mul x)
      · rcases ihx with rfl | hx
        · exact Or.inl (mul_zero r)
        · right
          have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          exact le_trans hx (Nat.le_mul_of_pos_left x hr1)
  have hK₂_ne : K₂ ≠ ⊤ := fun htop ↦ by
    rcases hge2_sub 1 (htop.symm ▸ Submodule.mem_top) with h0 | h2 <;> omega
  have hK₁_le_K₂ : K₁ ≤ K₂ := Submodule.span_mono (by simp)
  have hK₁_ne : K₁ ≠ ⊤ := fun htop ↦ hK₂_ne (top_unique (htop ▸ hK₁_le_K₂))
  have hker_le_K₁ : LinearMap.ker φ ≤ K₁ := by
    intro x hx
    have hcast : (x : ZMod 2) = 0 := LinearMap.mem_ker.mp hx
    have hdvd : 2 ∣ x := (ZMod.natCast_eq_zero_iff x 2).mp hcast
    obtain ⟨k, rfl⟩ := hdvd
    exact Submodule.mem_span_singleton.mpr ⟨k, by simp [smul_eq_mul, mul_comm]⟩
  let x₁ : vLocus D (LinearMap.ker φ) :=
    ⟨⟨K₁, mem_properSubmodules_iff.mpr hK₁_ne⟩, mem_vLocus_iff.mpr hker_le_K₁⟩
  let x₂ : vLocus D (LinearMap.ker φ) :=
    ⟨⟨K₂, mem_properSubmodules_iff.mpr hK₂_ne⟩, mem_vLocus_iff.mpr (hker_le_K₁.trans hK₁_le_K₂)⟩
  have hx12 : x₁ = x₂ := Subsingleton.elim x₁ x₂
  have hK12 : K₁ = K₂ := congrArg (fun x ↦ x.1.toSubmodule) hx12
  have h3_in_K₁ : (3 : ℕ) ∈ K₁ := hK12 ▸ Submodule.subset_span (by simp)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h3_in_K₁
  rw [smul_eq_mul] at hk
  omega

private lemma zsmul_two_mul_div_sub_in_locTwo (a : ℤ)
    (s : @Ideal.primeCompl ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int) :
    let M' := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int
    (2 : ℤ) • IsLocalization.mk' M' (((s : ℤ) + 1) / 2 * a) s - a • (1 : M') =
      IsLocalization.mk' M' a s := by
  intro M'
  have : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  have hs_not_dvd : ¬ (2 : ℤ) ∣ (s : ℤ) := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
  have hk_eq : 2 * (((s : ℤ) + 1) / 2) = (s : ℤ) + 1 := by omega
  have hunit : IsUnit (algebraMap ℤ M' (s : ℤ)) := IsLocalization.map_units M' s
  apply hunit.mul_left_cancel
  have hspec1 : algebraMap ℤ M' (s : ℤ) * IsLocalization.mk' M' (((s : ℤ) + 1) / 2 * a) s =
      algebraMap ℤ M' (((s : ℤ) + 1) / 2 * a) :=
    IsLocalization.mk'_spec' M' (((s : ℤ) + 1) / 2 * a) s
  have hspec2 : algebraMap ℤ M' (s : ℤ) * IsLocalization.mk' M' a s = algebraMap ℤ M' a :=
    IsLocalization.mk'_spec' M' a s
  rw [mul_sub, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  calc algebraMap ℤ M' (s : ℤ) * ((2 : M') * IsLocalization.mk' M' (((s : ℤ) + 1) / 2 * a) s) -
        algebraMap ℤ M' (s : ℤ) * (a : M')
    _ = (2 : M') * (algebraMap ℤ M' (s : ℤ) * IsLocalization.mk' M' (((s : ℤ) + 1) / 2 * a) s) -
        algebraMap ℤ M' ((s : ℤ) * a) := by
          rw [map_mul]
          simp only [eq_intCast]
          ring
    _ = algebraMap ℤ M' (2 * (((s : ℤ) + 1) / 2 * a) - (s : ℤ) * a) := by
          rw [hspec1, map_sub, map_mul]
          simp only [eq_intCast]
          push_cast
          rfl
    _ = algebraMap ℤ M' a := by
          congr 1
          calc 2 * (((s : ℤ) + 1) / 2 * a) - (s : ℤ) * a
            _ = (2 * (((s : ℤ) + 1) / 2) - (s : ℤ)) * a := by ring
            _ = ((s : ℤ) + 1 - (s : ℤ)) * a := by rw [hk_eq]
            _ = a := by ring
    _ = algebraMap ℤ M' (s : ℤ) * IsLocalization.mk' M' a s := hspec2.symm

private lemma eq_top_of_two_smul_le_of_one_mem_locTwo
    {K : Submodule ℤ (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int)}
    (h2 : ∀ x : @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int,
      (2 : ℤ) • x ∈ K)
    (h1 : (1 : @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int) ∈ K) :
    K = ⊤ := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : P.IsPrime := isPrime_span_two_int
  let M' := Localization.AtPrime P
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
  rw [← zsmul_two_mul_div_sub_in_locTwo a s]
  exact K.sub_mem (h2 _) (K.smul_mem a h1)

private lemma comap_eq_span_two_of_mem_maximalSubmodules
    {N' : Submodule ℤ (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int)}
    (hN' : N' ∈
      maximalSubmodules ℤ (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int)) :
    N'.comap
        (algebraMap ℤ
          (@Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)})
            isPrime_span_two_int)).toAddMonoidHom.toIntLinearMap =
      Submodule.span ℤ {(2 : ℤ)} := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : P.IsPrime := isPrime_span_two_int
  let M' := Localization.AtPrime P
  let φ : ℤ →ₗ[ℤ] M' := (algebraMap ℤ M').toAddMonoidHom.toIntLinearMap
  have hcoat : IsCoatom N' := mem_maximalSubmodules_iff.mp hN'
  have hy_ex : ∃ y : M', y ∉ N' := by
    by_contra hy
    push Not at hy
    exact hcoat.1 (Submodule.eq_top_iff'.mpr hy)
  obtain ⟨y, hyN'⟩ := hy_ex
  have hy_top : N' ⊔ Submodule.span ℤ {y} = ⊤ := by
    refine hcoat.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦ ?_)
    exact hyN' (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  let J : Ideal ℤ :=
    { carrier := {k : ℤ | k • y ∈ N'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) • y ∈ N'
        rw [add_zsmul]
        exact N'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change (c * a) • y ∈ N'
        rw [mul_zsmul]
        exact N'.smul_mem c ha }
  have hJ_max : J.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hyN' (by simpa [J] using h1), fun K k hJK hkJ hkK ↦ ?_⟩
    have hky : k • y ∉ N' := hkJ
    have hky_top : N' ⊔ Submodule.span ℤ {k • y} = ⊤ := by
      refine hcoat.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦ ?_)
      exact hky (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (k • y)))
    have hy_in : y ∈ N' ⊔ Submodule.span ℤ {k • y} := hky_top.symm ▸ Submodule.mem_top
    obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp hy_in
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hmemJ : 1 - c * k ∈ J := by
      change (1 - c * k) • y ∈ N'
      have heq : (1 - c * k) • y = n := by
        rw [sub_zsmul, one_zsmul, mul_zsmul]
        nth_rw 1 [← hnz]
        exact add_neg_cancel_right n (c • (k • y))
      rwa [heq]
    simpa only [sub_add_cancel] using K.add_mem (hJK hmemJ) (K.mul_mem_left c hkK)
  have hJ_le_P : J ≤ P := by
    intro d hd
    by_contra hdP
    have hdmul : ∀ w : M', d • w ∈ N' := by
      intro w
      have hw_in : w ∈ N' ⊔ Submodule.span ℤ {y} := hy_top.symm ▸ Submodule.mem_top
      obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp hw_in
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hcomm : d • (c • y) = c • (d • y) := by
        rw [← mul_zsmul, mul_comm d c, mul_zsmul]
      rw [← hnz, zsmul_add, hcomm]
      exact N'.add_mem (N'.smul_mem d hn) (N'.smul_mem c hd)
    have hN'_top : N' = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun u ↦ ?_
      let s : P.primeCompl := ⟨d, hdP⟩
      let w : M' := IsLocalization.mk' M' 1 s * u
      have hdw : d • w = u := by
        have hspec : algebraMap ℤ M' d * IsLocalization.mk' M' 1 s = 1 := by
          simpa using IsLocalization.mk'_spec' M' 1 s
        calc d • w = (algebraMap ℤ M' d * IsLocalization.mk' M' 1 s) * u := by
              rw [zsmul_eq_mul, eq_intCast]
              dsimp [w]
              ring
          _ = 1 * u := by rw [hspec]
          _ = u := one_mul u
      exact hdw ▸ hdmul w
    exact hcoat.1 hN'_top
  have hP_ne_top : P ≠ ⊤ := isPrime_span_two_int.ne_top
  have hJ_eq_P : J = P := hJ_max.eq_of_le hP_ne_top hJ_le_P
  have h2y : (2 : ℤ) • y ∈ N' := by
    have h2J : (2 : ℤ) ∈ J := hJ_eq_P ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    exact h2J
  have h2M' : ∀ w : M', (2 : ℤ) • w ∈ N' := by
    intro w
    have hw_in : w ∈ N' ⊔ Submodule.span ℤ {y} := hy_top.symm ▸ Submodule.mem_top
    obtain ⟨n, hn, z, hz, hnz⟩ := Submodule.mem_sup.mp hw_in
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hcomm : (2 : ℤ) • (c • y) = c • ((2 : ℤ) • y) := by
      rw [← mul_zsmul, mul_comm (2 : ℤ) c, mul_zsmul]
    rw [← hnz, zsmul_add, hcomm]
    exact N'.add_mem (N'.smul_mem 2 hn) (N'.smul_mem c h2y)
  have h1_not : (1 : M') ∉ N' := fun h1 ↦
    hcoat.1 (eq_top_of_two_smul_le_of_one_mem_locTwo h2M' h1)
  have hcomap_ne : N'.comap φ ≠ ⊤ := fun htop ↦ by
    have h1mem : (1 : ℤ) ∈ N'.comap φ := htop.symm ▸ Submodule.mem_top
    exact h1_not (by simpa [φ] using h1mem)
  have hP_le_comap : (P : Submodule ℤ ℤ) ≤ N'.comap φ := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change φ 2 ∈ N'
    have h2eq : φ 2 = (2 : ℤ) • (1 : M') := by
      simp [φ, zsmul_eq_mul]
    rw [h2eq]
    exact h2M' 1
  have hP_max : P.IsMaximal := IsPrime.to_maximal_ideal (by simp [P])
  exact (hP_max.eq_of_le hcomap_ne hP_le_comap).symm

/-- Every maximal `ℤ`-submodule of `ℤ_{(2)}` contracts to `(2)` in `ℤ`. -/
theorem contraction_maximalSubmodules_int_localization_two :
    let M' := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int
    let φ : ℤ →ₗ[ℤ] M' := (algebraMap ℤ M').toAddMonoidHom.toIntLinearMap
    ∀ N' ∈ maximalSubmodules ℤ M', N'.comap φ ∈ maximalSubmodules ℤ ℤ := by
  intro M' φ N' hN'
  have : (Ideal.span {(2 : ℤ)}).IsPrime := isPrime_span_two_int
  rw [mem_maximalSubmodules_iff, comap_eq_span_two_of_mem_maximalSubmodules hN']
  have hP_max : (Ideal.span {(2 : ℤ)}).IsMaximal := IsPrime.to_maximal_ideal (by simp)
  exact Ideal.isMaximal_def.mp hP_max

/-- For the inclusion `φ : ℤ →ₗ[ℤ] ℤ_{(2)}`, `maximalSubmodules` satisfies contraction,
nonemptiness of the domain space, and `LinearMap.ker φ ≤ sInf (maximalSubmodules ℤ ℤ)`, yet the
range of `pullbackMap` is not dense. -/
theorem ker_le_sInf_and_not_denseRange_pullbackMap_maximalSubmodules :
    let M' := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) isPrime_span_two_int
    let φ : ℤ →ₗ[ℤ] M' := (algebraMap ℤ M').toAddMonoidHom.toIntLinearMap
    let D := maximalSubmodules ℤ ℤ
    let D' := maximalSubmodules ℤ M'
    (∀ N' ∈ D', N'.comap φ ∈ D) ∧
      Nonempty (SubsemimoduleSpace D') ∧
      LinearMap.ker φ ≤ sInf D ∧
      ∀ hcon : ∀ N' ∈ D', N'.comap φ ∈ D, ¬ DenseRange (pullbackMap φ hcon) := by
  intro M' φ D D'
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have : P.IsPrime := isPrime_span_two_int
  have hcon : ∀ N' ∈ D', N'.comap φ ∈ D := contraction_maximalSubmodules_int_localization_two
  let m' : Submodule ℤ M' :=
    { carrier := (IsLocalRing.maximalIdeal M' : Set M')
      zero_mem' := (IsLocalRing.maximalIdeal M').zero_mem
      add_mem' := fun hx hy ↦ (IsLocalRing.maximalIdeal M').add_mem hx hy
      smul_mem' := fun r {x} hx ↦ by
        change r • x ∈ IsLocalRing.maximalIdeal M'
        rw [zsmul_eq_mul]
        exact (IsLocalRing.maximalIdeal M').mul_mem_left (r : M') hx }
  have hm'_coat : IsCoatom m' := by
    have hm'_ne : m' ≠ ⊤ := by
      intro htop
      have h1 : (1 : M') ∈ m' := htop.symm ▸ Submodule.mem_top
      exact (IsLocalRing.maximalIdeal.isMaximal M').ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have h2_mem_m' : ∀ w : M', (2 : ℤ) • w ∈ m' := by
      intro w
      change (2 : ℤ) • w ∈ IsLocalRing.maximalIdeal M'
      have h2_in : algebraMap ℤ M' 2 ∈ IsLocalRing.maximalIdeal M' := by
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ P]
        exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
      rw [zsmul_eq_mul, ← eq_intCast (algebraMap ℤ M') 2]
      exact (IsLocalRing.maximalIdeal M').mul_mem_right w h2_in
    refine ⟨hm'_ne, fun K hK ↦ ?_⟩
    have hx_ex : ∃ x ∈ K, x ∉ m' := by
      by_contra hx
      push Not at hx
      exact hK.ne' (le_antisymm hx hK.le)
    obtain ⟨x, hxK, hxm'⟩ := hx_ex
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
    have ha_not_dvd : ¬ (2 : ℤ) ∣ a := by
      intro hd
      obtain ⟨b, rfl⟩ := hd
      apply hxm'
      change IsLocalization.mk' M' (2 * b) s ∈ IsLocalRing.maximalIdeal M'
      have heq : IsLocalization.mk' M' (2 * b) s = (2 : ℤ) • IsLocalization.mk' M' b s := by
        apply (IsLocalization.map_units M' s).mul_left_cancel
        rw [IsLocalization.mk'_spec', zsmul_eq_mul, mul_left_comm, IsLocalization.mk'_spec',
          map_mul]
        simp only [eq_intCast, Int.cast_ofNat]
      rw [heq]
      exact h2_mem_m' _
    have hs_not_dvd : ¬ (2 : ℤ) ∣ (s : ℤ) := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
    have hsub_eq : IsLocalization.mk' M' a s - 1 =
        (2 : ℤ) • IsLocalization.mk' M' ((a - (s : ℤ)) / 2) s := by
      have hk : 2 * ((a - (s : ℤ)) / 2) = a - (s : ℤ) := by omega
      apply (IsLocalization.map_units M' s).mul_left_cancel
      rw [mul_sub, mul_one, IsLocalization.mk'_spec', zsmul_eq_mul, mul_left_comm,
        IsLocalization.mk'_spec']
      calc algebraMap ℤ M' a - algebraMap ℤ M' (s : ℤ)
        _ = algebraMap ℤ M' (a - (s : ℤ)) := (map_sub _ _ _).symm
        _ = algebraMap ℤ M' (2 * ((a - (s : ℤ)) / 2)) := by rw [hk]
        _ = (2 : M') * algebraMap ℤ M' ((a - (s : ℤ)) / 2) := by simp
    have hsub_in : IsLocalization.mk' M' a s - 1 ∈ K := by
      rw [hsub_eq]
      exact hK.le (h2_mem_m' _)
    have h1K : (1 : M') ∈ K := by
      have heq : (1 : M') = IsLocalization.mk' M' a s - (IsLocalization.mk' M' a s - 1) := by
        ring
      rw [heq]
      exact K.sub_mem hxK hsub_in
    exact eq_top_of_two_smul_le_of_one_mem_locTwo (fun w ↦ hK.le (h2_mem_m' w)) h1K
  have hne : Nonempty (SubsemimoduleSpace D') := ⟨⟨m', mem_maximalSubmodules_iff.mpr hm'_coat⟩⟩
  have hker : LinearMap.ker φ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hinj : Function.Injective (algebraMap ℤ M') :=
      IsLocalization.injective M' P.primeCompl_le_nonZeroDivisors
    have hz0 : algebraMap ℤ M' z = algebraMap ℤ M' 0 := by
      simpa [φ] using LinearMap.mem_ker.mp hz
    exact (Submodule.mem_bot ℤ).mpr (hinj hz0)
  refine ⟨hcon, hne, hker ▸ bot_le, fun hcon' hd ↦ ?_⟩
  have hsub_vloc : Set.range (pullbackMap φ hcon') ⊆ vLocus D (P : Submodule ℤ ℤ) := by
    rintro _ ⟨L', rfl⟩
    rw [mem_vLocus_iff, pullbackMap_toSubmodule,
      comap_eq_span_two_of_mem_maximalSubmodules L'.mem]
  have hclosed_vloc : IsClosed (vLocus D (P : Submodule ℤ ℤ)) :=
    isClosed_vLocus D (P : Submodule ℤ ℤ)
  have hcl_sub : closure (Set.range (pullbackMap φ hcon')) ⊆ vLocus D (P : Submodule ℤ ℤ) :=
    hclosed_vloc.closure_subset_iff.mpr hsub_vloc
  have h3_prime : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_three)
  have h3_max : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    IsPrime.to_maximal_ideal (by simp)
  let x₃ : SubsemimoduleSpace D :=
    ⟨Ideal.span {(3 : ℤ)}, mem_maximalSubmodules_iff.mpr (Ideal.isMaximal_def.mp h3_max)⟩
  have hx₃_cl : x₃ ∈ closure (Set.range (pullbackMap φ hcon')) := by
    rw [hd.closure_range]
    trivial
  have hx₃_vloc : (P : Submodule ℤ ℤ) ≤ Ideal.span {(3 : ℤ)} :=
    mem_vLocus_iff.mp (hcl_sub hx₃_cl)
  have h2_in_3 : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    hx₃_vloc (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  exact absurd (Ideal.mem_span_singleton.mp h2_in_3) (by decide)

/-- Over the field `ℚ`, for `M = ℚ × ℚ` and `N = span ℚ {(1, 0)}`, the quotient projection
`N.mkQ` satisfies contraction for `minimalPrimeSubmodules` and `vLocus` of `N` is nonempty, yet
`SubsemimoduleSpace (minimalPrimeSubmodules ℚ (M ⧸ N))` is not homeomorphic to `vLocus`. -/
theorem contraction_nonempty_not_homeomorph_quotient_minimalPrime_rat_prod :
    let N : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}
    let D := minimalPrimeSubmodules ℚ (ℚ × ℚ)
    let D' := minimalPrimeSubmodules ℚ ((ℚ × ℚ) ⧸ N)
    (∀ L' ∈ D', L'.comap N.mkQ ∈ D) ∧
      (vLocus D N).Nonempty ∧
      ¬ Nonempty (SubsemimoduleSpace D' ≃ₜ vLocus D N) := by
  intro N D D'
  have hmk_eq : ∀ a b : ℚ, N.mkQ (a, b) = b • N.mkQ (0, 1) := by
    intro a b
    have hdecomp : (a, b) = a • ((1 : ℚ), (0 : ℚ)) + b • ((0 : ℚ), (1 : ℚ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul]
    have hker : N.mkQ ((1 : ℚ), (0 : ℚ)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self _
    rw [hker, smul_zero, zero_add]
  have hD'_empty : ∀ L' : Submodule ℚ ((ℚ × ℚ) ⧸ N), L' ∉ D' := by
    intro L' hL'
    obtain ⟨hAtom, hPrime⟩ := mem_minimalPrimeSubmodules_iff.mp hL'
    have hne : ∃ w ∈ L', w ≠ 0 := by
      by_contra hw
      push Not at hw
      exact hAtom.ne_bot (eq_bot_iff.mpr fun w hwL ↦ (Submodule.mem_bot ℚ).mpr (hw w hwL))
    obtain ⟨w, hwL', hw0⟩ := hne
    obtain ⟨⟨a, b⟩, hab⟩ := Submodule.Quotient.mk_surjective N w
    have hw_eq : w = b • N.mkQ (0, 1) := by
      calc w = N.mkQ (a, b) := hab.symm
        _ = b • N.mkQ (0, 1) := hmk_eq a b
    have hb0 : b ≠ 0 := fun h0 ↦ hw0 (by simpa [h0] using hw_eq)
    have hv0_mem : N.mkQ (0, 1) ∈ L' := by
      have hmem := L'.smul_mem b⁻¹ hwL'
      rwa [hw_eq, inv_smul_smul₀ hb0] at hmem
    have hL'_top : L' = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
      obtain ⟨⟨c, d⟩, rfl⟩ := Submodule.Quotient.mk_surjective N y
      change N.mkQ (c, d) ∈ L'
      rw [hmk_eq c d]
      exact L'.smul_mem d hv0_mem
    exact hPrime.ne_top hL'_top
  have hcon : ∀ L' ∈ D', L'.comap N.mkQ ∈ D := fun L' hL' ↦ False.elim (hD'_empty L' hL')
  have hN_mem : N ∈ D := ratProd_line_mem_minimalPrime 0
  have hvloc_ne : (vLocus D N).Nonempty := ⟨⟨N, hN_mem⟩, mem_vLocus_iff.mpr le_rfl⟩
  refine ⟨hcon, hvloc_ne, ?_⟩
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := hvloc_ne
  have y := e.symm ⟨x, hx⟩
  exact hD'_empty y.toSubmodule y.mem

end CounterexampleFive

end Papers.arxiv_2303_00267
