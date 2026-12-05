module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "A Brief Introduction To
   Splitting Of Primes Over Number Fields", arXiv:2307.12175 (v1),
   https://arxiv.org/abs/2307.12175v1, DOI: https://doi.org/10.33140/JMTCM.02.09.02. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Papers.arxiv_2307_12175.DirichletSeries
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic

import Mathlib.Topology.Algebra.Monoid
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus

/-!
# The Dedekind Zeta Function of a Number Field

This file formalizes Section 3 of `arXiv:2307.12175v1` on the Dedekind zeta function
`NumberField.dedekindZeta K` under standard Lean axioms.

## Main declarations

- `dedekindZetaCoeff_eq_ncard_nonzero` and `dedekindZeta_eq_LSeries_coeff`: the Dirichlet series
  representation `ζ_K(s) = ∑_{n=1}^∞ j_n / n^s` where `j_n` counts nonzero integral ideals of
  `𝓞 K` of absolute norm `n`.
- `idealNormCount`, `idealClassNormCount`, `idealNormCount_eq_sum_idealClassNormCount`, and
  `idealClassNormCount_isBigO`: Weber's ideal-class counting theorem
  `i_C(t) = κ t + O(t ^ (1 - 1 / [K : ℚ]))` with `κ` independent of the ideal class `C`.
- `idealNormCount_isBigO` and `dedekindZeta_tendsto_and_analyticOnNhd`: half-plane convergence and
  analyticity of `NumberField.dedekindZeta K` on `{s : ℂ | 1 < s.re}`.
- `altZetaCoeff`, `altZeta₃Coeff`, `altZeta_eq_one_sub_two_pow_mul_riemannZeta`,
  `altZeta₃_eq_one_sub_three_pow_mul_riemannZeta`, `disjoint_zeroSet_one_sub_two_three_cpow`,
  `dedekindZeta_sub_residue_mul_riemannZeta_analyticOnNhd`, and
  `dedekindZeta_meromorphicOn_and_simplePole`: meromorphic continuation of `ζ_K(s)` to
  `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` with a simple pole at `s = 1`, and analyticity of
  `(s - 1) ζ_K(s)` on `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`.
- `dedekindZetaIdealSum`, `dedekindZetaEulerProd`, `one_lt_absNorm_heightOneSpectrum`, and
  `dedekindZeta_definitions_equiv`: equivalence of the Dirichlet-series, ideal-sum, and
  Euler-product definitions of `ζ_K(s)` on `{s : ℂ | 1 < s.re}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_12175

open Asymptotics Complex Filter Finset IsDedekindDomain Module NumberField Set
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

section Basic

variable (K : Type*) [Field K] [NumberField K]

/-- For every `n ≠ 0`, `TauCeti.dedekindZetaCoeff K n` equals the number of nonzero integral
ideals of `𝓞 K` of absolute norm `n`. -/
theorem dedekindZetaCoeff_eq_ncard_nonzero {n : ℕ} (hn : n ≠ 0) :
    TauCeti.dedekindZetaCoeff K n =
      {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.ncard := by
  rw [← TauCeti.card_normFiber_eq_dedekindZetaCoeff K hn, ← Set.ncard_coe_finset]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (fun x ↦ ⟨(x.1 : Ideal (𝓞 K)),
    ⟨mem_nonZeroDivisors_iff_ne_zero.mp x.1.2,
      (TauCeti.mem_normFiber (K := K)).mp (Finset.mem_coe.mp x.2)⟩⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  · rintro ⟨I, hI0, hIn⟩
    let I0 : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
    exact ⟨⟨I0, Finset.mem_coe.mpr ((TauCeti.mem_normFiber (K := K)).mpr hIn)⟩, rfl⟩

/-- On `ℂ`, `NumberField.dedekindZeta K s` is the `LSeries` with coefficients
`TauCeti.dedekindZetaCoeff K`. -/
theorem dedekindZeta_eq_LSeries_coeff (s : ℂ) :
    NumberField.dedekindZeta K s =
      LSeries (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s :=
  TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K s

/-- The total number `i(t)` of nonzero integral ideals `I` of `𝓞 K` with `Ideal.absNorm I ≤ t`. -/
noncomputable def idealNormCount (t : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}

/-- The number `i_C(t)` of nonzero integral ideals `I` of `𝓞 K` in ideal class
`C : ClassGroup (𝓞 K)` with `Ideal.absNorm I ≤ t`. -/
noncomputable def idealClassNormCount (C : ClassGroup (𝓞 K)) (t : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C ∧
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}

private lemma oneEquivClassGroup_idealClass_symm (I : (Ideal (𝓞 K))⁰) :
    oneEquivClassGroup (idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm I)) =
      ClassGroup.mk0 I := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk, ← ClassGroup.mk_mk0 (K := K) I]
  congr 1
  ext
  rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
  simp

/-- Identification of `idealClassNormCount K C t` with TauCeti's
`rayClassIdealCountingFunction (Modulus.one K)` via `oneEquivClassGroup`. -/
theorem idealClassNormCount_eq_rayClassIdealCountingFunction
    (C : ClassGroup (𝓞 K)) (t : ℝ) :
    idealClassNormCount K C t =
      rayClassIdealCountingFunction (Modulus.one K) (oneEquivClassGroup.symm C) t := by
  rw [idealClassNormCount, rayClassIdealCountingFunction_def]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv integralIdealsPrimeToOneEquiv.symm fun I ↦ ?_
  simp only [integralIdealsPrimeToOneEquiv_symm_apply_coe, and_congr_left_iff]
  intro _
  constructor
  · intro h
    apply oneEquivClassGroup.injective
    rw [MulEquiv.apply_symm_apply, ← h]
    exact oneEquivClassGroup_idealClass_symm K I
  · intro h
    have h' := congrArg oneEquivClassGroup h
    rw [MulEquiv.apply_symm_apply, oneEquivClassGroup_idealClass_symm] at h'
    exact h'

/-- Decomposition of the total ideal norm count `i(t)` as the finite sum `∑ C, i_C(t)` over all
ideal classes `C : ClassGroup (𝓞 K)`. -/
theorem idealNormCount_eq_sum_idealClassNormCount (t : ℝ) :
    idealNormCount K t = ∑ C : ClassGroup (𝓞 K), idealClassNormCount K C t := by
  classical
  let _inst : Fintype (RayClassGroup (Modulus.one K)) :=
    Fintype.ofEquiv _ oneEquivClassGroup.symm.toEquiv
  have hsum := sum_rayClassIdealCountingFunction_one (K := K) t
  rw [idealNormCount, ← hsum]
  refine Fintype.sum_equiv (oneEquivClassGroup (K := K)).toEquiv
    (fun c ↦ rayClassIdealCountingFunction (Modulus.one K) c t)
    (fun C ↦ idealClassNormCount K C t) fun c ↦ ?_
  rw [idealClassNormCount_eq_rayClassIdealCountingFunction]
  exact congrArg (fun x ↦ rayClassIdealCountingFunction (Modulus.one K) x t)
    (MulEquiv.symm_apply_apply oneEquivClassGroup c).symm

/-- **Ideal-class counting asymptotic**: there exists `κ > 0` depending on `K` and independent
of the ideal class `C : ClassGroup (𝓞 K)` such that
`i_C(t) = κ * t + O(t ^ (1 - 1 / [K : ℚ]))` as `t → ∞`. -/
theorem idealClassNormCount_isBigO :
    ∃ κ : ℝ, 0 < κ ∧ ∀ C : ClassGroup (𝓞 K),
      (fun t : ℝ ↦ (idealClassNormCount K C t : ℝ) - κ * t) =O[Filter.atTop]
        fun t : ℝ ↦ t ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  refine ⟨rayClassIdealMainTerm (Modulus.one K),
    rayClassIdealMainTerm_pos (Modulus.one K), fun C ↦ ?_⟩
  have hbig := isBigO_rayClassIdealCountingFunction_sub
    (Modulus.one K) (oneEquivClassGroup.symm C)
  simpa only [idealClassNormCount_eq_rayClassIdealCountingFunction, one_div] using hbig

/-- The total ideal norm count `i(t)` satisfies `i(t) = O(t)` as `t → ∞`. -/
theorem idealNormCount_isBigO :
    (fun t : ℝ ↦ (idealNormCount K t : ℝ)) =O[Filter.atTop] fun t : ℝ ↦ t := by
  obtain ⟨κ, _, hC⟩ := idealClassNormCount_isBigO K
  have hsum_big :
      (fun t : ℝ ↦ (idealNormCount K t : ℝ) - (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * κ * t) =O[
        Filter.atTop] fun t : ℝ ↦ t ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
    have hfun :
        (fun t : ℝ ↦ (idealNormCount K t : ℝ) - (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * κ * t) =
          ∑ C : ClassGroup (𝓞 K), fun t : ℝ ↦ ((idealClassNormCount K C t : ℝ) - κ * t) := by
      ext t
      rw [Finset.sum_apply, idealNormCount_eq_sum_idealClassNormCount, Nat.cast_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    rw [hfun]
    exact IsBigO.sum fun C _ ↦ hC C
  have hpow_le :
      (fun t : ℝ ↦ t ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) =O[Filter.atTop] fun t : ℝ ↦ t := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.norm_of_nonneg ht0, one_mul]
    calc
      t ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by
          have : 0 ≤ 1 / (Module.finrank ℚ K : ℝ) := by positivity
          linarith)
      _ = t := Real.rpow_one t
  have hdiff_t :
      (fun t : ℝ ↦ (idealNormCount K t : ℝ) - (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * κ * t) =O[
        Filter.atTop] fun t : ℝ ↦ t :=
    hsum_big.trans hpow_le
  have hmain : (fun t : ℝ ↦ (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * κ * t) =O[Filter.atTop]
      fun t : ℝ ↦ t :=
    (isBigO_refl (fun t : ℝ ↦ t) Filter.atTop).const_mul_left _
  simpa using hdiff_t.add hmain

/-- For every `N : ℕ`, the partial sum `∑ k ∈ Finset.Icc 1 N, dedekindZetaCoeff K k` equals
`idealNormCount K N`. -/
theorem sum_dedekindZetaCoeff_eq_idealNormCount (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, TauCeti.dedekindZetaCoeff K k = idealNormCount K N := by
  classical
  rw [idealNormCount]
  let S : Finset (Ideal (𝓞 K))⁰ := (Finset.Icc 1 N).biUnion (TauCeti.normFiber K)
  have hmemS : ∀ I : (Ideal (𝓞 K))⁰,
      I ∈ S ↔ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ) := by
    intro I
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, TauCeti.mem_normFiber]
    constructor
    · rintro ⟨k, ⟨_, hkN⟩, hIk⟩
      exact_mod_cast hIk.le.trans hkN
    · intro hle
      have hpos : 1 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
        Ideal.absNorm_pos_of_nonZeroDivisors I
      have hle' : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := by exact_mod_cast hle
      exact ⟨Ideal.absNorm (I : Ideal (𝓞 K)), ⟨hpos, hle'⟩, rfl⟩
  have hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (TauCeti.normFiber K) := by
    intro a _ b _ hab
    change Disjoint (TauCeti.normFiber K a) (TauCeti.normFiber K b)
    rw [Finset.disjoint_left]
    intro I hIa hIb
    rw [TauCeti.mem_normFiber] at hIa hIb
    exact hab (hIa.symm.trans hIb)
  have hS_card :
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
        S.card := by
    have hset :
        {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
          (S : Set (Ideal (𝓞 K))⁰) := by
      ext I
      exact (hmemS I).symm
    change Nat.card {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ)} =
      S.card
    rw [hset, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  rw [hS_card, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  exact (TauCeti.card_normFiber_eq_dedekindZetaCoeff K hk0).symm

/-- **Half-plane convergence and analyticity of `NumberField.dedekindZeta K`**: the Dirichlet
series partial sums of `ζ_K` converge locally uniformly on `{s : ℂ | 1 < s.re}` to
`NumberField.dedekindZeta K`, and `NumberField.dedekindZeta K` is complex-analytic on
`{s : ℂ | 1 < s.re}`. -/
theorem dedekindZeta_tendsto_and_analyticOnNhd :
    (∀ U ⊆ {s : ℂ | 1 < s.re}, IsCompact U →
      TendstoUniformlyOn
        (partialDirichletSum fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ))
        (NumberField.dedekindZeta K) Filter.atTop U) ∧
    (∀ s : ℂ, 1 < s.re →
      Tendsto (fun N ↦ partialDirichletSum (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) N s)
        Filter.atTop (𝓝 (NumberField.dedekindZeta K s))) ∧
    AnalyticOnNhd ℂ (NumberField.dedekindZeta K) {s : ℂ | 1 < s.re} := by
  have hO :
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff K k : ℂ)) =O[Filter.atTop]
        fun N : ℕ ↦ (N : ℝ) ^ (1 : ℝ) := by
    have hcomp := (idealNormCount_isBigO K).comp_tendsto tendsto_natCast_atTop_atTop
    obtain ⟨C, hC⟩ := hcomp.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with N hN
    have hsum := congrArg (Nat.cast (R := ℂ)) (sum_dedekindZetaCoeff_eq_idealNormCount K N)
    simp only [Nat.cast_sum, Function.comp_apply, Real.norm_eq_abs] at hsum hN
    rw [hsum, Complex.norm_natCast]
    simpa [Real.rpow_one] using hN
  obtain ⟨f, hunif, hpt, hgan⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO
  have hfeq : Set.EqOn f (NumberField.dedekindZeta K) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hsum : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s := by
      have hid : Summable (TauCeti.idealTerm (K := K) 1 s) :=
        TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := (1 : ℝ)) (fun _ ↦ by simp) hs
      have hnorm := TauCeti.LSeriesSummable_normCoeff K hid
      refine hnorm.congr fun n ↦ ?_
      simp only [LSeries.term, TauCeti.normCoeff_one_apply]
      split_ifs <;> rfl
    rw [eq_LSeries_of_tendsto_partialDirichletSum hsum (hpt s hs),
      dedekindZeta_eq_LSeries_coeff]
  refine ⟨fun U hUΩ hU ↦ (hunif U hUΩ hU).congr_right fun s hsU ↦ hfeq (hUΩ hsU), ?_, ?_⟩
  · intro s hs
    rw [← hfeq hs]
    exact hpt s hs
  · exact hgan.congr (isOpen_lt continuous_const Complex.continuous_re) fun s hs ↦ hfeq hs

end Basic

/-! ### Alternating Dirichlet series and meromorphic continuation across `Re(s) = 1` -/

/-- Coefficients of the alternating Riemann zeta Dirichlet series
`f(s) = 1 - 2^(-s) + 3^(-s) - 4^(-s) + ...`. -/
def altZetaCoeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else if Even n then -1 else 1

/-- Coefficients of the `3`-periodic Dirichlet series
`g(s) = 1 + 2^(-s) - 2 * 3^(-s) + 4^(-s) + 5^(-s) - 2 * 6^(-s) + ...`. -/
def altZeta₃Coeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else if 3 ∣ n then -2 else 1

private lemma norm_sum_Icc_altZetaCoeff_le (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, altZetaCoeff k‖ ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N, altZetaCoeff k = if Even N then 0 else 1 := by
      clear ih
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
        by_cases hN : Even N
        · have hN1 : ¬ Even (N + 1) := by simpa [Nat.even_add_one] using hN
          simp [altZetaCoeff, hN, hN1]
        · have hN1 : Even (N + 1) := by simpa [Nat.even_add_one] using hN
          simp [altZetaCoeff, hN, hN1]
    rw [hsum_eq]
    by_cases hN : Even N
    · have hN1 : ¬ Even (N + 1) := by simpa [Nat.even_add_one] using hN
      simp [altZetaCoeff, hN, hN1]
    · have hN1 : Even (N + 1) := by simpa [Nat.even_add_one] using hN
      simp [altZetaCoeff, hN, hN1]

private lemma norm_sum_Icc_altZeta₃Coeff_le (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, altZeta₃Coeff k‖ ≤ 2 := by
  have hsum_eq : ∑ k ∈ Finset.Icc 1 N, altZeta₃Coeff k =
      if N % 3 = 0 then 0 else if N % 3 = 1 then 1 else 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
      have hmod : (N + 1) % 3 = (N % 3 + 1) % 3 := Nat.add_mod N 1 3
      have hdvd : 3 ∣ N + 1 ↔ (N + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero
      have hlt : N % 3 < 3 := Nat.mod_lt N (by decide)
      interval_cases h : N % 3
      · simp [altZeta₃Coeff, hdvd, hmod]
      · simp [altZeta₃Coeff, hdvd, hmod]
        norm_num
      · simp [altZeta₃Coeff, hdvd, hmod]
  rw [hsum_eq]
  split_ifs <;> norm_num

/-- Both `altZetaCoeff` and `altZeta₃Coeff` generate Dirichlet series converging locally uniformly
to complex-analytic functions on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem altZeta_and_altZeta₃_analyticOnNhd :
    (∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        Tendsto (fun N ↦ partialDirichletSum altZetaCoeff N s) Filter.atTop (𝓝 (f s))) ∧
      AnalyticOnNhd ℂ f {s : ℂ | 0 < s.re}) ∧
    (∃ g : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        Tendsto (fun N ↦ partialDirichletSum altZeta₃Coeff N s) Filter.atTop (𝓝 (g s))) ∧
      AnalyticOnNhd ℂ g {s : ℂ | 0 < s.re}) := by
  have hO1 : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, altZetaCoeff k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun N ↦ ?_)
    simpa using norm_sum_Icc_altZetaCoeff_le N
  have hO3 : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, altZeta₃Coeff k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun N ↦ ?_)
    simpa using norm_sum_Icc_altZeta₃Coeff_le N
  obtain ⟨f, -, hpt1, hgan1⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO1
  obtain ⟨g, -, hpt3, hgan3⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO3
  exact ⟨⟨f, hpt1, hgan1⟩, ⟨g, hpt3, hgan3⟩⟩

/-- Disjointness of the spurious zero sets `{s : ℂ | (2 : ℂ) ^ (1 - s) = 1 ∧ s ≠ 1}` and
`{s : ℂ | (3 : ℂ) ^ (1 - s) = 1 ∧ s ≠ 1}` used in the elementary analytic continuation of
`riemannZeta` to `{s : ℂ | 0 < s.re}`. -/
theorem disjoint_zeroSet_one_sub_two_three_cpow :
    Disjoint {s : ℂ | (2 : ℂ) ^ (1 - s) = 1 ∧ s ≠ 1}
      {s : ℂ | (3 : ℂ) ^ (1 - s) = 1 ∧ s ≠ 1} := by
  rw [Set.disjoint_left]
  rintro s ⟨h2, hs1⟩ ⟨h3, _⟩
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_eq_one_iff] at h2
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), Complex.exp_eq_one_iff] at h3
  obtain ⟨k, hk⟩ := h2
  obtain ⟨m, hm⟩ := h3
  have hlog2_eq : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log zero_le_two]
  have hlog3_eq : Complex.log 3 = ((Real.log 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
  have hlog2_ne : Complex.log 2 ≠ 0 := by
    rw [hlog2_eq, Complex.ofReal_ne_zero]
    exact (Real.log_pos one_lt_two).ne'
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [h1s, hlog2_ne] at hk
  have hrel : (k : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : ((k : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 3 =
        ((m : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 2 := by
      calc
        ((k : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 3
          = (Complex.log 2 * (1 - s)) * Complex.log 3 := by rw [← hk]
        _ = (Complex.log 3 * (1 - s)) * Complex.log 2 := by ring
        _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 2 := by rw [hm]
    have hcancel : (k : ℂ) * Complex.log 3 = (m : ℂ) * Complex.log 2 := by
      apply mul_right_cancel₀ h2pi
      calc
        (k : ℂ) * Complex.log 3 * (2 * Real.pi * Complex.I)
          = ((k : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 3 := by ring
        _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * Complex.log 2 := hmul
        _ = (m : ℂ) * Complex.log 2 * (2 * Real.pi * Complex.I) := by ring
    rw [hlog3_eq, hlog2_eq] at hcancel
    have hre := congrArg Complex.re hcancel
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact hre
  have hexp : (3 : ℝ) ^ k = (2 : ℝ) ^ m := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h2 : (0 : ℝ) < 2 := zero_lt_two
    calc
      (3 : ℝ) ^ k = Real.exp (Real.log 3 * (k : ℝ)) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos h3]
      _ = Real.exp (Real.log 2 * (m : ℝ)) := by
        congr 1
        linarith
      _ = (2 : ℝ) ^ m := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos h2]
  have hpow_absurd : ∀ (a b : ℤ), a ≠ 0 → 0 ≤ a → (3 : ℝ) ^ a = (2 : ℝ) ^ b → False := by
    intro a b ha ha0 hab
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 ha.symm
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ b := by
      rw [← hab]
      exact one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) ha_pos
    have hb_pos : 0 < b := by
      by_contra hb_le
      push Not at hb_le
      have : (2 : ℝ) ^ b ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hb_le
      linarith
    lift a to ℕ using ha0
    lift b to ℕ using hb_pos.le
    norm_cast at hab hb_pos
    have hdvd2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    rw [← hab] at hdvd2
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
    omega
  rcases le_or_gt 0 k with hk_nonneg | hk_neg
  · exact hpow_absurd k m hk0 hk_nonneg hexp
  · refine hpow_absurd (-k) (-m) (neg_ne_zero.mpr hk0) (by omega) ?_
    rw [zpow_neg, zpow_neg, hexp]

/-- For `1 < s.re`, the alternating Dirichlet series with coefficients `altZetaCoeff` sums to
`(1 - 2 ^ (1 - s)) * riemannZeta s`. -/
theorem altZeta_eq_one_sub_two_pow_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N ↦ partialDirichletSum altZetaCoeff N s) Filter.atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
  obtain ⟨⟨f, hpt1, _⟩, -⟩ := altZeta_and_altZeta₃_analyticOnNhd
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun N ↦ partialDirichletSum altZetaCoeff (2 * N) s) Filter.atTop (𝓝 (f s)) :=
    (hpt1 s hs0).comp hmul2
  have hpart : ∀ N : ℕ, partialDirichletSum altZetaCoeff (2 * N) s =
      partialDirichletSum (fun _ ↦ (1 : ℂ)) (2 * N) s -
        (2 : ℂ) ^ (1 - s) * partialDirichletSum (fun _ ↦ (1 : ℂ)) N s := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h2N : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      rw [h2N, partialDirichletSum_succ, partialDirichletSum_succ, ih,
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) (2 * N + 1),
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) (2 * N),
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) N]
      have hodd : ¬ Even (2 * N + 1) := by simp
      have heven : Even (2 * N + 1 + 1) := ⟨N + 1, by ring⟩
      have hpow_eq : (2 : ℂ) ^ (1 - s) * (1 / ((N + 1 : ℕ) : ℂ) ^ s) =
          2 / (((2 * N + 1 + 1 : ℕ) : ℂ) ^ s) := by
        have h2s : (2 : ℂ) ^ (1 - s) = 2 * ((2 : ℂ) ^ s)⁻¹ := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
            Complex.cpow_one, Complex.cpow_neg]
        have hmul_pow : (2 : ℂ) ^ s * ((N + 1 : ℕ) : ℂ) ^ s =
            (((2 * N + 1 + 1 : ℕ) : ℂ) ^ s) := by
          have hcast2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          have hcastN : ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
          have hcast2N : (((2 * N + 1 + 1 : ℕ) : ℂ)) = (((2 : ℝ) * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast2, hcastN, hcast2N, ← Complex.mul_cpow_ofReal_nonneg zero_le_two
            (Nat.cast_nonneg _), Complex.ofReal_mul]
        rw [h2s, mul_assoc, one_div, ← mul_inv, hmul_pow, div_eq_mul_inv]
      have hc1 : altZetaCoeff (2 * N + 1) = 1 := by simp [altZetaCoeff, hodd]
      have hc2 : altZetaCoeff (2 * N + 1 + 1) = -1 := by
        simp [altZetaCoeff, heven]
      rw [hc1, hc2, mul_add, hpow_eq]
      ring
  have hzeta := riemannZeta_tendsto_and_analyticOnNhd.2.1 s hs
  have hzeta2N : Tendsto (fun N ↦ partialDirichletSum (fun _ ↦ (1 : ℂ)) (2 * N) s)
      Filter.atTop (𝓝 (riemannZeta s)) :=
    hzeta.comp hmul2
  have hrhs : Tendsto (fun N ↦ partialDirichletSum (fun _ ↦ (1 : ℂ)) (2 * N) s -
      (2 : ℂ) ^ (1 - s) * partialDirichletSum (fun _ ↦ (1 : ℂ)) N s)
      Filter.atTop (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
    simpa [sub_mul, one_mul] using hzeta2N.sub (hzeta.const_mul ((2 : ℂ) ^ (1 - s)))
  have hlim' : Tendsto (fun N ↦ partialDirichletSum altZetaCoeff (2 * N) s) Filter.atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
    simpa only [hpart] using hrhs
  have hfeq : f s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := tendsto_nhds_unique hlim hlim'
  rw [← hfeq]
  exact hpt1 s hs0

/-- For `1 < s.re`, the `3`-periodic Dirichlet series with coefficients `altZeta₃Coeff` sums to
`(1 - 3 ^ (1 - s)) * riemannZeta s`. -/
theorem altZeta₃_eq_one_sub_three_pow_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N ↦ partialDirichletSum altZeta₃Coeff N s) Filter.atTop
      (𝓝 ((1 - (3 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
  obtain ⟨-, ⟨g, hpt3, _⟩⟩ := altZeta_and_altZeta₃_analyticOnNhd
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hmul3 : Tendsto (fun N : ℕ ↦ 3 * N) Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun N ↦ partialDirichletSum altZeta₃Coeff (3 * N) s)
      Filter.atTop (𝓝 (g s)) :=
    (hpt3 s hs0).comp hmul3
  have hpart : ∀ N : ℕ, partialDirichletSum altZeta₃Coeff (3 * N) s =
      partialDirichletSum (fun _ ↦ (1 : ℂ)) (3 * N) s -
        (3 : ℂ) ^ (1 - s) * partialDirichletSum (fun _ ↦ (1 : ℂ)) N s := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h3N : 3 * (N + 1) = ((3 * N + 1) + 1) + 1 := by omega
      rw [h3N, partialDirichletSum_succ, partialDirichletSum_succ, partialDirichletSum_succ, ih,
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) ((3 * N + 1) + 1),
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) (3 * N + 1),
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) (3 * N),
        partialDirichletSum_succ (a := fun _ ↦ (1 : ℂ)) N]
      have hd1 : ¬ 3 ∣ (3 * N + 1) := by omega
      have hd2 : ¬ 3 ∣ (3 * N + 1 + 1) := by omega
      have hd3 : 3 ∣ (3 * N + 1 + 1 + 1) := ⟨N + 1, by ring⟩
      have hpow_eq : (3 : ℂ) ^ (1 - s) * (1 / ((N + 1 : ℕ) : ℂ) ^ s) =
          3 / (((3 * N + 1 + 1 + 1 : ℕ) : ℂ) ^ s) := by
        have h3s : (3 : ℂ) ^ (1 - s) = 3 * ((3 : ℂ) ^ s)⁻¹ := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0),
            Complex.cpow_one, Complex.cpow_neg]
        have hmul_pow : (3 : ℂ) ^ s * ((N + 1 : ℕ) : ℂ) ^ s =
            (((3 * N + 1 + 1 + 1 : ℕ) : ℂ) ^ s) := by
          have hcast3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
          have hcastN : ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
          have hcast3N : (((3 * N + 1 + 1 + 1 : ℕ) : ℂ)) =
              (((3 : ℝ) * ((N + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast3, hcastN, hcast3N, ← Complex.mul_cpow_ofReal_nonneg (by norm_num)
            (Nat.cast_nonneg _), Complex.ofReal_mul]
        rw [h3s, mul_assoc, one_div, ← mul_inv, hmul_pow, div_eq_mul_inv]
      have hc1 : altZeta₃Coeff (3 * N + 1) = 1 := by simp [altZeta₃Coeff, hd1]
      have hc2 : altZeta₃Coeff (3 * N + 1 + 1) = 1 := by simp [altZeta₃Coeff, hd2]
      have hc3 : altZeta₃Coeff (3 * N + 1 + 1 + 1) = -2 := by simp [altZeta₃Coeff, hd3]
      rw [hc1, hc2, hc3, mul_add, hpow_eq]
      ring
  have hzeta := riemannZeta_tendsto_and_analyticOnNhd.2.1 s hs
  have hzeta3N : Tendsto (fun N ↦ partialDirichletSum (fun _ ↦ (1 : ℂ)) (3 * N) s)
      Filter.atTop (𝓝 (riemannZeta s)) :=
    hzeta.comp hmul3
  have hrhs : Tendsto (fun N ↦ partialDirichletSum (fun _ ↦ (1 : ℂ)) (3 * N) s -
      (3 : ℂ) ^ (1 - s) * partialDirichletSum (fun _ ↦ (1 : ℂ)) N s)
      Filter.atTop (𝓝 ((1 - (3 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
    simpa [sub_mul, one_mul] using hzeta3N.sub (hzeta.const_mul ((3 : ℂ) ^ (1 - s)))
  have hlim' : Tendsto (fun N ↦ partialDirichletSum altZeta₃Coeff (3 * N) s) Filter.atTop
      (𝓝 ((1 - (3 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
    simpa only [hpart] using hrhs
  have hgeq : g s = (1 - (3 : ℂ) ^ (1 - s)) * riemannZeta s := tendsto_nhds_unique hlim hlim'
  rw [← hgeq]
  exact hpt3 s hs0

section ContinuationAndDefinitions

variable (K : Type*) [Field K] [NumberField K]

private lemma card_classGroup_mul_rayClassIdealMainTerm_eq_residue :
    (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * rayClassIdealMainTerm (Modulus.one K) =
      NumberField.dedekindZeta_residue K := by
  classical
  let _inst : Fintype (RayClassGroup (Modulus.one K)) :=
    Fintype.ofEquiv _ oneEquivClassGroup.symm.toEquiv
  have hlim1 := tendsto_rayClassIdealCountingFunction_one (K := K)
  have hlim2 :
      Tendsto (fun x : ℝ ↦
          (∑ c : RayClassGroup (Modulus.one K),
            (rayClassIdealCountingFunction (Modulus.one K) c x : ℝ)) / x)
        Filter.atTop
        (𝓝 (∑ _c : RayClassGroup (Modulus.one K), rayClassIdealMainTerm (Modulus.one K))) := by
    have hsum :
        (fun x : ℝ ↦
            (∑ c : RayClassGroup (Modulus.one K),
              (rayClassIdealCountingFunction (Modulus.one K) c x : ℝ)) / x) =
          fun x : ℝ ↦ ∑ c : RayClassGroup (Modulus.one K),
            ((rayClassIdealCountingFunction (Modulus.one K) c x : ℝ) / x) := by
      ext x
      rw [Finset.sum_div]
    rw [hsum]
    refine Finset.induction_on Finset.univ (by simp) fun c s hc ih ↦ ?_
    simp only [Finset.sum_insert hc]
    exact (tendsto_rayClassIdealCountingFunction_div (Modulus.one K) c).add ih
  have heq := tendsto_nhds_unique hlim2 hlim1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_congr oneEquivClassGroup.toEquiv] at heq
  exact heq

/-- **Subtracted Dirichlet series across `Re(s) = 1`**: the Dirichlet series with coefficients
`j_n - dedekindZeta_residue K` converges locally uniformly on
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}` to a complex-analytic function `h` satisfying
`ζ_K(s) = h(s) + dedekindZeta_residue K * ζ(s)` for `1 < s.re`. -/
theorem dedekindZeta_sub_residue_mul_riemannZeta_analyticOnNhd :
    ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta K s =
          h s + (NumberField.dedekindZeta_residue K : ℂ) * riemannZeta s := by
  classical
  set a : ℕ → ℂ := fun n ↦
    (TauCeti.dedekindZetaCoeff K n : ℂ) - (NumberField.dedekindZeta_residue K : ℂ)
  obtain ⟨κ, -, hC⟩ := idealClassNormCount_isBigO K
  have hsum_big :
      (fun t : ℝ ↦ (idealNormCount K t : ℝ) - NumberField.dedekindZeta_residue K * t) =O[
        Filter.atTop] fun t : ℝ ↦ t ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
    have hcard_eq : (Fintype.card (ClassGroup (𝓞 K)) : ℝ) * κ =
        NumberField.dedekindZeta_residue K := by
      have hκ_eq : κ = rayClassIdealMainTerm (Modulus.one K) := by
        have h1 := hC 1
        have h2 := isBigO_rayClassIdealCountingFunction_sub
          (Modulus.one K) (oneEquivClassGroup.symm 1)
        simp only [idealClassNormCount_eq_rayClassIdealCountingFunction, one_div] at h1
        have hsub := h2.sub h1
        have hlittle : (fun t : ℝ ↦ t ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) =o[Filter.atTop]
            fun t : ℝ ↦ t := by
          refine (isLittleO_iff_tendsto' ?_).mpr ?_
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
            exact absurd h0 ht.ne'
          · have hinv : 0 < (Module.finrank ℚ K : ℝ)⁻¹ :=
              inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
            refine (tendsto_rpow_neg_atTop hinv).congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [Real.rpow_sub ht, Real.rpow_one, Real.rpow_neg ht.le]
            field_simp
        have hlin : (fun t : ℝ ↦ (κ - rayClassIdealMainTerm (Modulus.one K)) * t) =o[Filter.atTop]
            fun t : ℝ ↦ t := by
          simpa [sub_mul] using hsub.trans_isLittleO hlittle
        by_contra hne
        have hne' : κ - rayClassIdealMainTerm (Modulus.one K) ≠ 0 := sub_ne_zero.mpr hne
        have h1_o : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
          refine (isLittleO_iff_tendsto' (by simp)).mpr ?_
          have ht := hlin.tendsto_div_nhds_zero
          have ht' : Tendsto (fun t : ℝ ↦ κ - rayClassIdealMainTerm (Modulus.one K))
              Filter.atTop (𝓝 0) := by
            refine ht.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
            rw [mul_div_cancel_right₀ _ ht0.ne']
          have h0 := tendsto_nhds_unique ht' tendsto_const_nhds
          exact absurd h0.symm hne'
        rw [isLittleO_iff] at h1_o
        have hev := h1_o (by norm_num : (0 : ℝ) < 1 / 2)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
        have hN' := hN N le_rfl
        norm_num at hN'
      rw [hκ_eq]
      exact card_classGroup_mul_rayClassIdealMainTerm_eq_residue K
    have hfun :
        (fun t : ℝ ↦ (idealNormCount K t : ℝ) - NumberField.dedekindZeta_residue K * t) =
          ∑ C : ClassGroup (𝓞 K), fun t : ℝ ↦ ((idealClassNormCount K C t : ℝ) - κ * t) := by
      ext t
      rw [Finset.sum_apply, ← hcard_eq, idealNormCount_eq_sum_idealClassNormCount, Nat.cast_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    rw [hfun]
    exact IsBigO.sum fun C _ ↦ hC C
  have hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, a k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
    have hcomp := hsum_big.comp_tendsto tendsto_natCast_atTop_atTop
    obtain ⟨C, hC⟩ := hcomp.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with N hN
    have hfun : ∑ k ∈ Finset.Icc 1 N, a k =
        (((idealNormCount K N : ℝ) - NumberField.dedekindZeta_residue K * N : ℝ) : ℂ) := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
      have hsum := congrArg (Nat.cast (R := ℂ)) (sum_dedekindZetaCoeff_eq_idealNormCount K N)
      push_cast at hsum ⊢
      rw [hsum]
      ring
    rw [hfun, Complex.norm_real]
    exact hN
  obtain ⟨h, -, hpt, hgan⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO
  refine ⟨h, hgan, fun s hs ↦ ?_⟩
  have hlt : 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re := by
    have : 0 < 1 / (Module.finrank ℚ K : ℝ) :=
      div_pos zero_lt_one (Nat.cast_pos.mpr Module.finrank_pos)
    linarith
  have hlim_a := hpt s hlt
  have hlim_ζK := (dedekindZeta_tendsto_and_analyticOnNhd K).2.1 s hs
  have hlim_ζ := riemannZeta_tendsto_and_analyticOnNhd.2.1 s hs
  have hsplit : ∀ N : ℕ, partialDirichletSum a N s =
      partialDirichletSum (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) N s -
        (NumberField.dedekindZeta_residue K : ℂ) *
          partialDirichletSum (fun _ ↦ (1 : ℂ)) N s := by
    intro N
    have hconst : partialDirichletSum (fun _ ↦ (NumberField.dedekindZeta_residue K : ℂ)) N s =
        (NumberField.dedekindZeta_residue K : ℂ) * partialDirichletSum (fun _ ↦ (1 : ℂ)) N s := by
      rw [← partialDirichletSum_const_mul]
      simp
    rw [← hconst]
    exact partialDirichletSum_sub _ _ N s
  exact tendsto_nhds_unique hlim_ζK
    (by
      have := hlim_a.add (hlim_ζ.const_mul (NumberField.dedekindZeta_residue K : ℂ))
      simpa only [hsplit, sub_add_cancel] using this)

/-- **Meromorphic extension of `ζ_K(s)` across `Re(s) = 1`**: `NumberField.Hecke.dedekindZetaCont K`
agrees with `NumberField.dedekindZeta K` on `{s : ℂ | 1 < s.re}`, extends meromorphically to
`{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`, is complex-analytic away from `s = 1`, has a simple pole of
order `1` at `s = 1`, and `(s - 1) ζ_K(s)` extends to `NumberField.Hecke.dedekindZetaMulSubOne K`,
which is complex-analytic on `{s : ℂ | 1 - 1 / [K : ℚ] < s.re}`. -/
theorem dedekindZeta_meromorphicOn_and_simplePole :
    Set.EqOn (NumberField.Hecke.dedekindZetaCont K) (NumberField.dedekindZeta K)
      {s : ℂ | 1 < s.re} ∧
    MeromorphicOn (NumberField.Hecke.dedekindZetaCont K)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
    AnalyticOnNhd ℂ (NumberField.Hecke.dedekindZetaCont K)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re ∧ s ≠ 1} ∧
    meromorphicOrderAt (NumberField.Hecke.dedekindZetaCont K) 1 = -1 ∧
    AnalyticOnNhd ℂ (NumberField.Hecke.dedekindZetaMulSubOne K)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
    ∀ s : ℂ, 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re → s ≠ 1 →
      NumberField.Hecke.dedekindZetaMulSubOne K s =
        (s - 1) * NumberField.Hecke.dedekindZetaCont K s := by
  have hsub_pos : ∀ s : ℂ, 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re → 0 < s.re := by
    intro s hs
    have hle1 : 1 / (Module.finrank ℚ K : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr Module.finrank_pos)]
      exact_mod_cast (Nat.succ_le_of_lt Module.finrank_pos)
    linarith
  have hord : meromorphicOrderAt (NumberField.Hecke.dedekindZetaCont K) 1 = -1 := by
    have h1_open : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    have hmul_an : AnalyticAt ℂ (NumberField.Hecke.dedekindZetaMulSubOne K) 1 :=
      NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne 1 (by simp)
    have hmul_ne : NumberField.Hecke.dedekindZetaMulSubOne K 1 ≠ 0 := by
      rw [NumberField.Hecke.dedekindZetaMulSubOne_one]
      exact Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    have hmul_ord : meromorphicOrderAt (NumberField.Hecke.dedekindZetaMulSubOne K) 1 = 0 := by
      rw [hmul_an.meromorphicOrderAt_eq, hmul_an.analyticOrderAt_eq_zero.mpr hmul_ne]
      rfl
    have hev : NumberField.Hecke.dedekindZetaCont K =ᶠ[𝓝[≠] (1 : ℂ)]
        (NumberField.Hecke.dedekindZetaMulSubOne K) / fun x : ℂ ↦ x - 1 := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [h1_open] with z hz hz1
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
      simp only [Pi.div_apply]
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1)]
    have hden_mer : MeromorphicAt (fun x : ℂ ↦ x - 1) 1 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    rw [meromorphicOrderAt_congr hev,
      meromorphicOrderAt_div hmul_an.meromorphicAt hden_mer,
      hmul_ord, meromorphicOrderAt_id_sub_const]
    rfl
  refine ⟨fun s hs ↦ NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
    fun s _ ↦ NumberField.Hecke.meromorphic_dedekindZetaCont s,
    fun s hs ↦ NumberField.Hecke.analyticOnNhd_dedekindZetaCont_re_pos_ne_one s
      ⟨hsub_pos s hs.1, hs.2⟩,
    hord,
    fun s hs ↦ NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne s (hsub_pos s hs),
    fun s hs hs1 ↦ NumberField.Hecke.dedekindZetaMulSubOne_eq_mul
      (fun h ↦ by
        have h0 := hsub_pos s hs
        simp [h] at h0) hs1⟩

/-- The unordered ideal-sum expression `∑' I : (Ideal (𝓞 K))⁰, N(I)^(-s)` for `ζ_K(s)`. -/
noncomputable def dedekindZetaIdealSum (s : ℂ) : ℂ :=
  ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)

/-- The Euler-product expression `∏' P : HeightOneSpectrum (𝓞 K), (1 - N(P)^(-s))⁻¹` for
`ζ_K(s)`. -/
noncomputable def dedekindZetaEulerProd (s : ℂ) : ℂ :=
  ∏' P : HeightOneSpectrum (𝓞 K), (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹

/-- Definitional equation for `dedekindZetaEulerProd`. -/
theorem dedekindZetaEulerProd_def (s : ℂ) :
    dedekindZetaEulerProd K s =
      ∏' P : HeightOneSpectrum (𝓞 K), (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ := rfl

/-- Every prime ideal `P : HeightOneSpectrum (𝓞 K)` satisfies `1 < Ideal.absNorm P.asIdeal`. -/
theorem one_lt_absNorm_heightOneSpectrum (P : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm P.asIdeal := by
  refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨?_, ?_⟩
  · exact mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
  · exact mt Ideal.absNorm_eq_one_iff.mp P.isPrime.ne_top

/-- **Equivalence of the three definitions of `ζ_K(s)`**: for `1 < s.re`, the Dirichlet series
`∑_{n=1}^∞ j_n / n^s`, Mathlib's `NumberField.dedekindZeta K s`, the ideal sum
`dedekindZetaIdealSum K s`, and the Euler product `dedekindZetaEulerProd K s` all agree. -/
theorem dedekindZeta_definitions_equiv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s = NumberField.dedekindZeta K s ∧
    NumberField.dedekindZeta K s = dedekindZetaIdealSum K s ∧
    dedekindZetaIdealSum K s = dedekindZetaEulerProd K s := by
  have h1 : LSeries (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s =
      NumberField.dedekindZeta K s :=
    (dedekindZeta_eq_LSeries_coeff K s).symm
  have h2 : NumberField.dedekindZeta K s = dedekindZetaIdealSum K s := by
    have hid : Summable (TauCeti.idealTerm (K := K) 1 s) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := (1 : ℝ)) (fun _ ↦ by simp) hs
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s,
      TauCeti.LSeries_normCoeff K hid,
      dedekindZetaIdealSum]
    refine tsum_congr fun I ↦ ?_
    simp [TauCeti.idealTerm_def, Complex.cpow_neg, div_eq_mul_inv]
  have h3 : NumberField.dedekindZeta K s = dedekindZetaEulerProd K s :=
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs).tprod_eq.symm
  exact ⟨h1, h2, h2.symm.trans h3⟩

end ContinuationAndDefinitions

end Papers.arxiv_2307_12175
