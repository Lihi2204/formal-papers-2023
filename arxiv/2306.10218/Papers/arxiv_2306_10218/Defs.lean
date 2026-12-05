module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Independence
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ModularForms.Cusps.Codimension

/-!
# Core Definitions for Eisenstein Series Zero Bounds and Dual Pairs of Eta Quotients

Core definitions and basic APIs for the formalization of Akbary–Aygin (`arXiv:2306.10218`),
stated directly on canonical `Mathlib` and `TauCeti` modular-form carriers.

## Main declarations

- `eisensteinSeries`: the Stein-normalized classical Eisenstein series
  `E_k(z) = -B_k / (2k) + ∑_{n ≥ 1} σ_{k-1}(n) q^n` for even `k ≥ 2`.
- `eisensteinDiffMF`, `eisensteinScaleMF`: modular-form elements `E_2(z) - d E_2(dz)` and
  `E_k(dz)` in `ModularForm ((Gamma0 N).map (mapGL ℝ)) k`.
- `eisensteinSpace`, `oldSpace`, `primitiveSpace`: the spaces `ℰ_k(N)`, `𝒪_k(N)`, and `𝒫_k(N)`.
- `gamma0CuspTranslationOrbitEquiv`, `card_cuspTranslationOrbit_Gamma0_prime_pow`: bijection
  between `CuspTranslationOrbit` and `CuspOrbit` for `Γ₀(N)` and the prime-power cusp count.
- `cuspQParam`, `cuspExpMult`, `cuspEisensteinCoeff`: local cusp-expansion parameters.
- `IsTrivialEisensteinExt`, `IsTrivialDerivExt`, `IsTrivialSecondDerivExt`: trivial extension
  relations.

## Source correspondence

- `main.tex` (`arXiv:2306.10218`, Section 1, Eq. (1.1), and definitions of
  `ℰ_k(N)`, `𝒪_k(N)`, `𝒫_k(N)`, `R(N)`, and trivial extensions).
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### Auxiliary upper-half-plane scaling and Bernoulli nonvanishing -/

/-- The scaled point `t * z` in the upper half-plane for a positive natural number `t`. -/
noncomputable def scaleUHP (t : ℕ) (ht : 0 < t) (z : ℍ) : ℍ :=
  @TauCeti.scaleGL t ⟨ht.ne'⟩ • z

theorem scaleUHP_def (t : ℕ) (ht : 0 < t) (z : ℍ) :
    scaleUHP t ht z = @TauCeti.scaleGL t ⟨ht.ne'⟩ • z := by rfl

@[simp]
theorem coe_scaleUHP (t : ℕ) (ht : 0 < t) (z : ℍ) :
    ((scaleUHP t ht z : ℍ) : ℂ) = (t : ℂ) * (z : ℂ) := by
  have : NeZero t := ⟨ht.ne'⟩
  simp [scaleUHP]

@[simp]
theorem scaleUHP_one (z : ℍ) : scaleUHP 1 Nat.one_pos z = z := by
  ext
  simp

theorem scaleUHP_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (z : ℍ) :
    scaleUHP (a * b) (Nat.mul_pos ha hb) z = scaleUHP a ha (scaleUHP b hb z) := by
  ext
  simp [mul_assoc]

/-- Even-index Bernoulli numbers `B_k` are nonzero for all even `k ≥ 2`. -/
theorem bernoulli_ne_zero_of_even_pos {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    bernoulli k ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  have hm : m ≠ 0 := by omega
  have hzeta : riemannZeta (2 * (m : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp only [mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    linarith
  have hval := riemannZeta_two_mul_nat hm
  intro hzero
  rw [show m + m = 2 * m by ring] at hzero
  rw [hzero] at hval
  simp only [Rat.cast_zero, mul_zero, zero_div] at hval
  exact hzeta (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hval)

/-! ### Classical Stein-normalized Eisenstein series `E_k(z)` -/

/-- The classical Stein-normalized Eisenstein series
`E_k(z) = -B_k / (2k) + ∑_{n ≥ 1} σ_{k-1}(n) q^n` for even `k ≥ 2` (and `0` otherwise). -/
noncomputable def eisensteinSeries (k : ℕ) (z : ℍ) : ℂ :=
  if k = 2 then
    (-1 / 24 : ℂ) * EisensteinSeries.E2 z
  else if h : 3 ≤ k then
    (-(bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E h z
  else
    0

theorem eisensteinSeries_def (k : ℕ) (z : ℍ) :
    eisensteinSeries k z =
      if k = 2 then (-1 / 24 : ℂ) * EisensteinSeries.E2 z
      else if h : 3 ≤ k then (-(bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E h z
      else 0 := by rfl

@[simp]
theorem eisensteinSeries_two_apply (z : ℍ) :
    eisensteinSeries 2 z = (-1 / 24 : ℂ) * EisensteinSeries.E2 z := by
  simp [eisensteinSeries]

theorem eisensteinSeries_ge_three_apply {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    eisensteinSeries k z = (-(bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E hk z := by
  have hk2 : k ≠ 2 := by omega
  simp [eisensteinSeries, hk2, hk]

/-- The `n`-th Fourier coefficient of `E_k(z)`: `-B_k / (2k)` at `n = 0` and `σ_{k-1}(n)` for
`n ≥ 1`. -/
def eisensteinSeriesCoeff (k n : ℕ) : ℚ :=
  if n = 0 then -bernoulli k / (2 * (k : ℚ)) else (σ (k - 1) n : ℚ)

theorem eisensteinSeriesCoeff_def (k n : ℕ) :
    eisensteinSeriesCoeff k n =
      if n = 0 then -bernoulli k / (2 * (k : ℚ)) else (σ (k - 1) n : ℚ) := by rfl

@[simp]
theorem eisensteinSeriesCoeff_zero (k : ℕ) :
    eisensteinSeriesCoeff k 0 = -bernoulli k / (2 * (k : ℚ)) := by
  simp [eisensteinSeriesCoeff]

@[simp]
theorem eisensteinSeriesCoeff_of_ne_zero {k n : ℕ} (hn : n ≠ 0) :
    eisensteinSeriesCoeff k n = (σ (k - 1) n : ℚ) := by
  simp [eisensteinSeriesCoeff, hn]

/-- Every Fourier coefficient of `E_k(z)` is nonzero for even `k ≥ 2`. -/
theorem eisensteinSeriesCoeff_ne_zero {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (n : ℕ) :
    eisensteinSeriesCoeff k n ≠ 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [eisensteinSeriesCoeff_zero, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, Nat.cast_eq_zero, false_or]
    push Not
    exact ⟨bernoulli_ne_zero_of_even_pos hk hk2, by omega⟩
  · rw [eisensteinSeriesCoeff_of_ne_zero hn]
    have hpos : 0 < σ (k - 1) n := by
      have hmem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn
      rw [ArithmeticFunction.sigma_apply]
      calc 0 < 1 ^ (k - 1) := by positivity
        _ ≤ ∑ d ∈ n.divisors, d ^ (k - 1) :=
            Finset.single_le_sum (f := fun d ↦ d ^ (k - 1)) (fun d _ ↦ Nat.zero_le _) hmem
    exact_mod_cast hpos.ne'

/-- Convergent `q`-expansion of `E_k(z)` for every even `k ≥ 2` (eq. `exp6`). -/
theorem hasSum_eisensteinSeries {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (eisensteinSeriesCoeff k n : ℂ) * Function.Periodic.qParam 1 z ^ n)
      (eisensteinSeries k z) := by
  by_cases hk_eq : k = 2
  · subst hk_eq
    have hE2 := EisensteinSeries.hasSum_qExpansion_E2 (z := z)
    have hmul := hE2.const_smul (-1 / 24 : ℂ)
    rw [eisensteinSeries_two_apply]
    refine hmul.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp [eisensteinSeriesCoeff, bernoulli_two]
      norm_num
    · simp only [eisensteinSeriesCoeff_of_ne_zero hn, smul_eq_mul, Function.Periodic.qParam,
        ite_eq_right hn, Rat.cast_natCast, Complex.ofReal_one, div_one]
      ring
  · have hk3 : 3 ≤ k := by omega
    rw [eisensteinSeries_ge_three_apply hk3]
    have hbdd : IsBoundedAtImInfty (ModularForm.E hk3) := by
      have hcusp : IsCusp OnePoint.infty 𝒮ℒ :=
        TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex (𝒢 := 𝒮ℒ)
      simpa using (ModularForm.E hk3).bdd_at_cusps' hcusp 1 (by simp)
    have hE := UpperHalfPlane.hasSum_qExpansion (f := ModularForm.E hk3) (h := 1) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E hk3)
        one_mem_strictPeriods_SL)
      (ModularForm.E hk3).holo' hbdd z
    have hmul := hE.const_smul (-(bernoulli k : ℂ) / (2 * (k : ℂ)))
    refine hmul.congr_fun fun n ↦ ?_
    rw [EisensteinSeries.E_qExpansion_coeff hk3 hk n]
    have hBk : (bernoulli k : ℂ) ≠ 0 := by
      exact_mod_cast bernoulli_ne_zero_of_even_pos hk hk2
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    by_cases hn : n = 0
    · subst hn
      simp [eisensteinSeriesCoeff]
    · simp only [eisensteinSeriesCoeff_of_ne_zero hn, smul_eq_mul, ite_eq_right hn,
        Rat.cast_natCast]
      field_simp [hBk, hk0]

/-- `E_k` is holomorphic on the upper half-plane for all even `k ≥ 2`. -/
theorem eisensteinSeries_mdifferentiable {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    MDiff (eisensteinSeries k) := by
  by_cases h2 : k = 2
  · subst h2
    have : eisensteinSeries 2 = fun z ↦ (-1 / 24 : ℂ) * EisensteinSeries.E2 z :=
      funext eisensteinSeries_two_apply
    rw [this]
    exact (mdifferentiable_const).mul E2_mdifferentiable
  · have hk3 : 3 ≤ k := by omega
    have : eisensteinSeries k =
        fun z ↦ (-(bernoulli k : ℂ) / (2 * (k : ℂ))) * ModularForm.E hk3 z :=
      funext (eisensteinSeries_ge_three_apply hk3)
    rw [this]
    exact (mdifferentiable_const).mul (ModularForm.E hk3).holo'

/-- `E_k` is `1`-periodic on `ℍ` for all even `k ≥ 2`. -/
theorem eisensteinSeries_periodic {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    Function.Periodic (eisensteinSeries k ∘ UpperHalfPlane.ofComplex) 1 := by
  by_cases h2 : k = 2
  · subst h2
    intro z
    simp only [Function.comp_apply, eisensteinSeries_two_apply]
    have := EisensteinSeries.E2_periodic z
    simpa [Function.comp_apply] using congrArg ((-1 / 24 : ℂ) * ·) this
  · have hk3 : 3 ≤ k := by omega
    have hper := SlashInvariantFormClass.periodic_comp_ofComplex (ModularForm.E hk3)
      one_mem_strictPeriods_SL
    intro z
    simp only [Function.comp_apply, eisensteinSeries_ge_three_apply hk3]
    exact congrArg _ (hper z)

/-- `E_k` is invariant under `T = [1, 1; 0, 1]` for all even `k ≥ 2`. -/
theorem eisensteinSeries_T_smul {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (z : ℍ) :
    eisensteinSeries k (ModularGroup.T • z) = eisensteinSeries k z := by
  by_cases h2 : k = 2
  · subst h2
    rw [eisensteinSeries_two_apply, eisensteinSeries_two_apply, EisensteinSeries.E2_T_smul]
  · have hk3 : 3 ≤ k := by omega
    have hslash := (ModularForm.E hk3).slash_action_eq' (mapGL ℝ ModularGroup.T)
      (Set.mem_range_self _)
    have hval := congrFun hslash z
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at hval
    have hden : denom ModularGroup.T z = 1 := by
      change (((ModularGroup.T 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) +
          (((ModularGroup.T 1 1 : ℤ) : ℝ) : ℂ) = 1
      simp [ModularGroup.T]
    rw [hden] at hval
    simp only [eisensteinSeries_ge_three_apply hk3]
    simpa using congrArg ((-(bernoulli k : ℂ) / (2 * (k : ℂ))) * ·) hval

/-- Transformation law of `E_k` under `SL(2, ℤ)` (eq. `exp4` of Section 2):
`E_k(Mz) = (cz + d)^k E_k(z) + ι_k * (i c / (4π)) * (cz + d)`. -/
theorem eisensteinSeries_SL_smul {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (M : SL(2, ℤ)) (z : ℍ) :
    eisensteinSeries k (M • z) =
      denom M z ^ k * eisensteinSeries k z +
        if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi) * denom M z else 0 := by
  by_cases h2 : k = 2
  · subst h2
    simp only [ite_true, eisensteinSeries_two_apply]
    have hE2 := congrFun (EisensteinSeries.E2_slash_action M) z
    rw [ModularForm.SL_slash_apply] at hE2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2] at hE2
    have hzeta2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
      simpa using riemannZeta_two
    have hden : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hE2_smul : EisensteinSeries.E2 (M • z) =
        denom M z ^ 2 * (EisensteinSeries.E2 z -
          (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) *
            (2 * Real.pi * Complex.I * (M 1 0 : ℂ) / denom M z)) := by
      rw [hzeta2] at hE2
      have hmul := congrArg (denom M z ^ 2 * ·) hE2
      have hcancel : denom M z ^ 2 * (EisensteinSeries.E2 (M • z) * denom M z ^ (-2 : ℤ)) =
          EisensteinSeries.E2 (M • z) := by
        rw [_root_.zpow_neg, zpow_ofNat]
        field_simp [hden]
      rw [hcancel] at hmul
      exact hmul
    rw [hE2_smul]
    field_simp [hden, hpi]
    ring
  · have hk3 : 3 ≤ k := by omega
    simp only [ite_eq_right h2, add_zero, eisensteinSeries_ge_three_apply hk3]
    have hslash := (ModularForm.E hk3).slash_action_eq' (mapGL ℝ M) (Set.mem_range_self _)
    have hval := congrFun hslash z
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at hval
    change ModularForm.E hk3 (M • z) * denom M z ^ (-(k : ℤ)) = ModularForm.E hk3 z at hval
    have hden : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
    have hE_smul : ModularForm.E hk3 (M • z) = denom M z ^ k * ModularForm.E hk3 z := by
      have hmul := congrArg (denom M z ^ k * ·) hval
      have hcancel : denom M z ^ k * (ModularForm.E hk3 (M • z) * denom M z ^ (-(k : ℤ))) =
          ModularForm.E hk3 (M • z) := by
        rw [_root_.zpow_neg, zpow_natCast]
        field_simp [hden]
      rw [hcancel] at hmul
      exact hmul
    rw [hE_smul]
    ring

/-! ### Modular forms in `ℰ_k(N)`, `𝒪_k(N)`, and `𝒫_k(N)` -/

/-- The weight-2 Eisenstein generator `E_2(z) - d E_2(dz)` as a modular form on `Γ₀(N)`. -/
noncomputable def eisensteinDiffMF (N d : ℕ) (hd1 : 1 < d) (hdN : d ∣ N) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  (-1 / 24 : ℂ) • TauCeti.EisensteinSeries.correctedE2AtLevel N ⟨d, hd1, hdN⟩

theorem eisensteinDiffMF_def (N d : ℕ) (hd1 : 1 < d) (hdN : d ∣ N) :
    eisensteinDiffMF N d hd1 hdN =
      (-1 / 24 : ℂ) • TauCeti.EisensteinSeries.correctedE2AtLevel N ⟨d, hd1, hdN⟩ := by rfl

@[simp]
theorem eisensteinDiffMF_apply (N d : ℕ) (hd1 : 1 < d) (hdN : d ∣ N) (z : ℍ) :
    eisensteinDiffMF N d hd1 hdN z =
      eisensteinSeries 2 z - (d : ℂ) * eisensteinSeries 2 (scaleUHP d (by omega) z) := by
  have : NeZero d := ⟨by omega⟩
  rw [eisensteinDiffMF, smul_apply,
    TauCeti.EisensteinSeries.correctedE2AtLevel_apply,
    TauCeti.EisensteinSeries.correctedE2_apply]
  simp only [smul_eq_mul, eisensteinSeries_two_apply, scaleUHP]
  ring

/-- The weight-`k` (`k ≥ 3`) Eisenstein generator `E_k(dz)` as a modular form on `Γ₀(N)`. -/
noncomputable def eisensteinScaleMF (N k : ℕ) (hk : 3 ≤ k) (d : ℕ) (hd0 : 0 < d) (hdN : d ∣ N) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
  have : NeZero d := ⟨hd0.ne'⟩
  have hle : ((Gamma0 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL d)⁻¹ • 𝒮ℒ := by
    have h1 := TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := d) (N := N)
      (by simpa using hdN)
    simpa [CongruenceSubgroup.Gamma0_one_top, Subgroup.map_top] using h1
  (-(bernoulli k : ℂ) / (2 * (k : ℂ))) •
    TauCeti.ModularForm.levelRaise d hle (ModularForm.E hk)

@[simp]
theorem eisensteinScaleMF_apply (N k : ℕ) (hk : 3 ≤ k) (d : ℕ) (hd0 : 0 < d) (hdN : d ∣ N)
    (z : ℍ) :
    eisensteinScaleMF N k hk d hd0 hdN z = eisensteinSeries k (scaleUHP d hd0 z) := by
  have : NeZero d := ⟨hd0.ne'⟩
  rw [eisensteinScaleMF, smul_apply, TauCeti.ModularForm.levelRaise_apply,
    eisensteinSeries_ge_three_apply hk, scaleUHP, smul_eq_mul]

/-- The `ℚ`-linear Eisenstein space `ℰ_k(N) ⊆ M_k(Γ₀(N))`:
- for `k = 2`, `ℚ`-linear combinations of `E_2(z) - d E_2(dz)` (`1 < d ∣ N`);
- for `k ≥ 3` even, `ℚ`-linear combinations of `E_k(dz)` (`1 ≤ d ∣ N`). -/
def eisensteinSpace (k N : ℕ) : Set (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  {f | ∃ r : ℕ → ℚ,
    (k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0) ∧
    ∀ z : ℍ, f z = ∑ t ∈ N.divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z)}

theorem mem_eisensteinSpace_iff {k N : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ eisensteinSpace k N ↔
      ∃ r : ℕ → ℚ,
        (k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0) ∧
        ∀ z : ℍ, f z = ∑ t ∈ N.divisors.attach,
          (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := by
  rfl

/-- Every `E_2(z) - d E_2(dz)` (`1 < d ∣ N`) belongs to `ℰ_2(N)`. -/
theorem eisensteinDiffMF_mem_eisensteinSpace {N d : ℕ} [NeZero N] (hd1 : 1 < d) (hdN : d ∣ N) :
    eisensteinDiffMF N d hd1 hdN ∈ eisensteinSpace 2 N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hN0
  have hdmem : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨hdN, hN0⟩
  have h1ne : (1 : ℕ) ≠ d := by omega
  refine ⟨fun t ↦ if t = 1 then 1 else if t = d then -(d : ℚ) else 0, ?_, ?_⟩
  · intro _
    have hsub : ({1, d} : Finset ℕ) ⊆ N.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair h1ne]
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      simp only [ite_true, Nat.cast_one, div_one, h1ne.symm, ite_false]
      rw [neg_div, div_self hd0, add_neg_cancel]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2]
  · intro z
    rw [eisensteinDiffMF_apply]
    let p1 : {x // x ∈ N.divisors} := ⟨1, h1mem⟩
    let pd : {x // x ∈ N.divisors} := ⟨d, hdmem⟩
    have hpne : p1 ≠ pd := fun h ↦ h1ne (congrArg Subtype.val h)
    have hsub : ({p1, pd} : Finset {x // x ∈ N.divisors}) ⊆ N.divisors.attach :=
      fun x _ ↦ Finset.mem_attach _ x
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hpne]
      simp [p1, pd, h1ne.symm, sub_eq_add_neg]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hx1 : x.1 ≠ 1 := fun h ↦ hx.1 (Subtype.ext h)
      have hxd : x.1 ≠ d := fun h ↦ hx.2 (Subtype.ext h)
      simp [hx1, hxd]

/-- Every `E_k(dz)` (`k ≥ 3`, `1 ≤ d ∣ N`) belongs to `ℰ_k(N)`. -/
theorem eisensteinScaleMF_mem_eisensteinSpace {N k : ℕ} [NeZero N] (hk : 3 ≤ k) {d : ℕ}
    (hd0 : 0 < d) (hdN : d ∣ N) :
    eisensteinScaleMF N k hk d hd0 hdN ∈ eisensteinSpace k N := by
  have hdmem : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨hdN, NeZero.ne N⟩
  refine ⟨fun t ↦ if t = d then 1 else 0, fun hk2 ↦ by omega, fun z ↦ ?_⟩
  rw [eisensteinScaleMF_apply]
  let pd : {x // x ∈ N.divisors} := ⟨d, hdmem⟩
  rw [Finset.sum_eq_single pd]
  · simp [pd]
  · intro x _ hne
    have hxd : x.1 ≠ d := fun h ↦ hne (Subtype.ext h)
    simp [hxd]
  · intro h; exact absurd (Finset.mem_attach _ pd) h

/-- The old-form subset `𝒪_k(N)` of `M_k(Γ₀(N))`: elements coming from `ℰ_k(N / d)` either
directly or via `z ↦ g(dz)` for some divisor `1 < d ∣ N`. -/
def oldSpace (k N : ℕ) : Set (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  {f | ∃ d : ℕ, ∃ hd : 1 < d, d ∣ N ∧
    ∃ g ∈ eisensteinSpace k (N / d),
      (∀ z : ℍ, f z = g z) ∨ (∀ z : ℍ, f z = g (scaleUHP d (by omega) z))}

theorem mem_oldSpace_iff {k N : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ oldSpace k N ↔
      ∃ d : ℕ, ∃ hd : 1 < d, d ∣ N ∧
        ∃ g ∈ eisensteinSpace k (N / d),
          (∀ z : ℍ, f z = g z) ∨ (∀ z : ℍ, f z = g (scaleUHP d (by omega) z)) := by
  rfl

/-- The primitive Eisenstein set `𝒫_k(N) := ℰ_k(N) \ 𝒪_k(N)`. -/
def primitiveSpace (k N : ℕ) : Set (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  eisensteinSpace k N \ oldSpace k N

theorem mem_primitiveSpace_iff {k N : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} :
    f ∈ primitiveSpace k N ↔ f ∈ eisensteinSpace k N ∧ f ∉ oldSpace k N := by
  rfl

/-- Zero belongs to `ℰ_k(N)` for all `k, N`. -/
theorem zero_mem_eisensteinSpace (k N : ℕ) :
    (0 : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) ∈ eisensteinSpace k N :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- `ℰ_k(N)` is closed under addition. -/
theorem add_mem_eisensteinSpace {k N : ℕ} {f g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ eisensteinSpace k N) (hg : g ∈ eisensteinSpace k N) :
    f + g ∈ eisensteinSpace k N := by
  obtain ⟨rf, hrf2, hrf⟩ := hf
  obtain ⟨rg, hrg2, hrg⟩ := hg
  refine ⟨fun t ↦ rf t + rg t, fun hk2 ↦ ?_, fun z ↦ ?_⟩
  · simp [add_div, Finset.sum_add_distrib, hrf2 hk2, hrg2 hk2]
  · simp [hrf z, hrg z, add_mul, Finset.sum_add_distrib]

/-- `ℰ_k(N)` is closed under `ℚ`-scalar multiplication. -/
theorem rat_smul_mem_eisensteinSpace {k N : ℕ} (c : ℚ)
    {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} (hf : f ∈ eisensteinSpace k N) :
    (c : ℂ) • f ∈ eisensteinSpace k N := by
  obtain ⟨r, hr2, hr⟩ := hf
  refine ⟨fun t ↦ c * r t, fun hk2 ↦ ?_, fun z ↦ ?_⟩
  · simp [mul_div_assoc, ← Finset.mul_sum, hr2 hk2]
  · simp [hr z, Finset.mul_sum, mul_assoc]

/-! ### Cusps of `Γ₀(N)`: bijection between `CuspTranslationOrbit` and `CuspOrbit` -/

/-- Canonical cusp translation orbit attached to a matrix `M ∈ SL(2, ℤ)` representing the cusp
`M • ∞` of `Γ₀(N)` (matching `quotientFunc f (mk M⁻¹) = f ∣[k] M`). -/
noncomputable def gamma0CuspOfSL2Z (N : ℕ) (M : SL(2, ℤ)) :
    TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ)) :=
  ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)⟧

theorem gamma0CuspOfSL2Z_def (N : ℕ) (M : SL(2, ℤ)) :
    gamma0CuspOfSL2Z N M = ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)⟧ := by rfl

theorem gamma0CuspOfSL2Z_surjective (N : ℕ) :
    Function.Surjective (gamma0CuspOfSL2Z N) := fun c' ↦ by
  induction c' using TauCeti.ModularForm.CuspTranslationOrbit.induction_on with
  | h γ => exact ⟨γ⁻¹, by simp [gamma0CuspOfSL2Z_def]⟩

/-- Two matrices `M, M' ∈ SL(2, ℤ)` define the same `Γ₀(N)` cusp translation orbit if and only if
they define the same `Γ₀(N)` cusp orbit (since `-I ∈ Γ₀(N)` is central). -/
theorem gamma0CuspOfSL2Z_eq_iff (N : ℕ) [NeZero N] (M M' : SL(2, ℤ)) :
    gamma0CuspOfSL2Z N M = gamma0CuspOfSL2Z N M' ↔
      (Gamma0 N).cuspOrbitOfSL2Z M = (Gamma0 N).cuspOrbitOfSL2Z M' := by
  constructor
  · intro h
    have hinv := TauCeti.ModularForm.cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq
      (H := Gamma0 N) h
    simp only [inv_inv] at hinv
    exact hinv
  · intro h
    rw [TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h
    obtain ⟨j, hj⟩ := h
    rw [gamma0CuspOfSL2Z_def, gamma0CuspOfSL2Z_def]
    apply Quotient.sound
    change MulAction.orbitRel (Subgroup.zpowers TauCeti.ModularForm.TSL)
      (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) _ _
    rw [MulAction.orbitRel_apply]
    refine ⟨⟨TauCeti.ModularForm.TSL ^ (-j), Subgroup.mem_zpowers_iff.mpr ⟨-j, rfl⟩⟩, ?_⟩
    change TauCeti.ModularForm.TSL ^ (-j) •
        (QuotientGroup.mk ((mapGL ℝ).rangeRestrict M'⁻¹) :
          𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) =
      QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have hprod : ((((TauCeti.ModularForm.TSL ^ (-j) * (mapGL ℝ).rangeRestrict M'⁻¹)⁻¹ *
        (mapGL ℝ).rangeRestrict M⁻¹) : 𝒮ℒ) : GL (Fin 2) ℝ) =
        mapGL ℝ (M' * ModularGroup.T ^ j * M⁻¹) := by
      have hT : (((TauCeti.ModularForm.TSL ^ (-j))⁻¹ : 𝒮ℒ) : GL (Fin 2) ℝ) =
          mapGL ℝ (ModularGroup.T ^ j) := by
        rw [show (TauCeti.ModularForm.TSL ^ (-j))⁻¹ = TauCeti.ModularForm.TSL ^ j by
            rw [_root_.zpow_neg, inv_inv],
          TauCeti.ModularForm.coe_TSL_zpow, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
      rw [_root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        MonoidHom.coe_rangeRestrict, ← map_inv, inv_inv, hT, MonoidHom.coe_rangeRestrict,
        map_mul, map_mul]
    change ((((TauCeti.ModularForm.TSL ^ (-j) * (mapGL ℝ).rangeRestrict M'⁻¹)⁻¹ *
        (mapGL ℝ).rangeRestrict M⁻¹) : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ (Gamma0 N).map (mapGL ℝ)
    rw [hprod]
    apply Subgroup.mem_map_of_mem
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    have hTpow : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, j; 0, 1] := by
      simpa using ModularGroup.coe_T_zpow j
    have hMinv : ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
      ext i j'
      fin_cases i <;> fin_cases j' <;> simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
    have hentry : (M' * ModularGroup.T ^ j * M⁻¹ : SL(2, ℤ)) 1 0 =
        -(M 1 0 * M' 1 1 - M' 1 0 * M 1 1 + j * M 1 0 * M' 1 0) := by
      change ((M' : Matrix (Fin 2) (Fin 2) ℤ) * ((ModularGroup.T ^ j : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) * ((M⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
      rw [hTpow, hMinv]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hentry, dvd_neg]
    exact hj

/-- Canonical bijection between `CuspTranslationOrbit` and `CuspOrbit` for `Γ₀(N)`. -/
noncomputable def gamma0CuspTranslationOrbitEquiv (N : ℕ) [NeZero N] :
    TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ)) ≃
      ((Gamma0 N).map sl2zToPSL2R).CuspOrbit :=
  Equiv.ofBijective
    (fun c ↦ (Gamma0 N).cuspOrbitOfSL2Z (Function.surjInv (gamma0CuspOfSL2Z_surjective N) c))
    ⟨fun c₁ c₂ h ↦ by
      have heq := (gamma0CuspOfSL2Z_eq_iff N _ _).mpr h
      simpa only [Function.surjInv_eq (gamma0CuspOfSL2Z_surjective N)] using heq,
    fun x ↦ by
      obtain ⟨M, rfl⟩ := (Gamma0 N).cuspOrbitOfSL2Z_surjective x
      refine ⟨gamma0CuspOfSL2Z N M, ?_⟩
      exact (gamma0CuspOfSL2Z_eq_iff N _ _).mp
        (Function.surjInv_eq (gamma0CuspOfSL2Z_surjective N) _)⟩

@[simp]
theorem gamma0CuspTranslationOrbitEquiv_apply (N : ℕ) [NeZero N] (M : SL(2, ℤ)) :
    gamma0CuspTranslationOrbitEquiv N (gamma0CuspOfSL2Z N M) = (Gamma0 N).cuspOrbitOfSL2Z M := by
  exact (gamma0CuspOfSL2Z_eq_iff N _ _).mp
    (Function.surjInv_eq (gamma0CuspOfSL2Z_surjective N) _)

/-- The number of cusp translation orbits of `Γ₀(N)` equals `∑_{g ∣ N} φ(gcd(g, N / g))`. -/
theorem card_cuspTranslationOrbit_Gamma0 (N : ℕ) [NeZero N] :
    Fintype.card (TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) =
      ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (gamma0CuspTranslationOrbitEquiv N),
    TauCeti.card_cuspOrbit_Gamma0]

/-- Explicit prime-power cusp count `#R(p^m)` (Cohen–Strömberg, Corollary 6.3.24(b)):
for `m ≥ 1`, `#R(p^m) = p^⌊(m-1)/2⌋ * (p^(m - 1 - 2⌊(m-1)/2⌋) + 1)`. -/
theorem card_cuspTranslationOrbit_Gamma0_prime_pow {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ))) =
      p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, card_cuspTranslationOrbit_Gamma0, Nat.divisors_prime_pow hp,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hrew : ∑ i ∈ Finset.range (m + 1), Nat.totient (Nat.gcd (p ^ i) (p ^ m / p ^ i)) =
      ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ min i (m - i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div him hp.pos]
    rcases le_total i (m - i) with hle | hle
    · rw [Nat.min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]
    · rw [Nat.min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]
  rw [hrew]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    subst hk
    have hrem : k + k - 1 - 2 * ((k + k - 1) / 2) = 1 := by omega
    have hidx : (k + k - 1) / 2 = k - 1 := by omega
    rw [hrem, hidx, pow_one]
    have hsplit : ∑ i ∈ Finset.range (k + k + 1), Nat.totient (p ^ min i (k + k - i)) =
        (∑ i ∈ Finset.range k, Nat.totient (p ^ i)) +
        Nat.totient (p ^ k) +
        (∑ i ∈ Finset.range k, Nat.totient (p ^ (k - 1 - i))) := by
      rw [show k + k + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          rw [Nat.min_eq_left (by omega)]
        · rw [show k + k - k = k by omega, min_self]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [show min (k + 1 + i) (k + k - (k + 1 + i)) = k - 1 - i by omega]
    have hrev : ∑ i ∈ Finset.range k, Nat.totient (p ^ (k - 1 - i)) =
        ∑ i ∈ Finset.range k, Nat.totient (p ^ i) := by
      simpa using Finset.sum_range_reflect (fun i ↦ Nat.totient (p ^ i)) k
    have hgeo : ∀ r : ℕ, 1 ≤ r → ∑ i ∈ Finset.range r, Nat.totient (p ^ i) = p ^ (r - 1) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        rcases r with _ | r
        · simp
        · rw [Finset.sum_range_succ, ih (by omega), Nat.totient_prime_pow hp (Nat.succ_pos r)]
          have hpow : p ^ r * (p - 1) = p ^ (r + 1) - p ^ r := by
            rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
          simp only [Nat.succ_sub_one]
          rw [hpow]
          have hle : p ^ r ≤ p ^ (r + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ r)
          omega
    rw [hsplit, hrev, hgeo k hk1, Nat.totient_prime_pow hp (by omega)]
    have hpow : p ^ (k - 1) * (p - 1) = p ^ (k - 1) * p - p ^ (k - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hle : p ^ (k - 1) ≤ p ^ (k - 1) * p := Nat.le_mul_of_pos_right _ hp.pos
    rw [hpow, Nat.mul_add, mul_one]
    omega
  · subst hk
    have hrem : 2 * k + 1 - 1 - 2 * ((2 * k + 1 - 1) / 2) = 0 := by omega
    have hidx : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hrem, hidx, pow_zero]
    have hsplit : ∑ i ∈ Finset.range (2 * k + 1 + 1),
          Nat.totient (p ^ min i (2 * k + 1 - i)) =
        (∑ i ∈ Finset.range (k + 1), Nat.totient (p ^ i)) +
        (∑ i ∈ Finset.range (k + 1), Nat.totient (p ^ (k - i))) := by
      rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.min_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show min (k + 1 + i) (2 * k + 1 - (k + 1 + i)) = k - i by omega]
    have hrev : ∑ i ∈ Finset.range (k + 1), Nat.totient (p ^ (k - i)) =
        ∑ i ∈ Finset.range (k + 1), Nat.totient (p ^ i) := by
      simpa using Finset.sum_range_reflect (fun i ↦ Nat.totient (p ^ i)) (k + 1)
    have hgeo : ∀ r : ℕ, ∑ i ∈ Finset.range (r + 1), Nat.totient (p ^ i) = p ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hp (Nat.succ_pos r)]
        have hpow : p ^ r * (p - 1) = p ^ (r + 1) - p ^ r := by
          rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
        rw [Nat.succ_sub_one, hpow]
        have hle : p ^ r ≤ p ^ (r + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ r)
        omega
    rw [hsplit, hrev, hgeo k]
    ring

/-- At level `1`, `Γ₀(1) = SL(2, ℤ)` has exactly `1` cusp translation orbit. -/
theorem card_cuspTranslationOrbit_Gamma0_one :
    Fintype.card (TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 1).map (mapGL ℝ))) = 1 := by
  rw [card_cuspTranslationOrbit_Gamma0]
  simp

/-! ### Cusp expansion parameters (Section 2) -/

/-- The local cusp uniformizer `q_{c, N}(z) = exp(2πi gcd(c^2, N) z / N)`. -/
noncomputable def cuspQParam (c : ℤ) (N : ℕ) (z : ℍ) : ℂ :=
  Function.Periodic.qParam ((N / Nat.gcd (c.natAbs ^ 2) N : ℕ) : ℝ) z

theorem cuspQParam_def (c : ℤ) (N : ℕ) (z : ℍ) :
    cuspQParam c N z = Function.Periodic.qParam ((N / Nat.gcd (c.natAbs ^ 2) N : ℕ) : ℝ) z := by
  rfl

/-- The positive integer exponent multiplier `gcd(t, c)^2 * N / (t * gcd(c^2, N))` appearing in
the cusp expansion of `E_k(tz)` at `a/c` for `t ∣ N`. -/
def cuspExpMult (t : ℕ) (c : ℤ) (N : ℕ) : ℕ :=
  (Int.gcd c t ^ 2 * N) / (t * Nat.gcd (c.natAbs ^ 2) N)

theorem cuspExpMult_def (t : ℕ) (c : ℤ) (N : ℕ) :
    cuspExpMult t c N = (Int.gcd c t ^ 2 * N) / (t * Nat.gcd (c.natAbs ^ 2) N) := by rfl

/-- The rational cusp-expansion coefficient `a_n(c, t)` (eq. `anval`):
`(gcd(t, c) / t)^k * (-B_k / (2k))` for `n = 0`, and `(gcd(t, c) / t)^k * σ_{k-1}(n)` for
`n > 0`. -/
def cuspEisensteinCoeff (k : ℕ) (c : ℤ) (t n : ℕ) : ℚ :=
  ((Int.gcd c t : ℚ) / (t : ℚ)) ^ k * eisensteinSeriesCoeff k n

theorem cuspEisensteinCoeff_def (k : ℕ) (c : ℤ) (t n : ℕ) :
    cuspEisensteinCoeff k c t n =
      ((Int.gcd c t : ℚ) / (t : ℚ)) ^ k * eisensteinSeriesCoeff k n := by rfl

theorem cuspEisensteinCoeff_ne_zero {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (c : ℤ)
    {t : ℕ} (ht : 0 < t) (n : ℕ) :
    cuspEisensteinCoeff k c t n ≠ 0 := by
  rw [cuspEisensteinCoeff_def]
  refine mul_ne_zero (pow_ne_zero k (div_ne_zero ?_ ?_)) (eisensteinSeriesCoeff_ne_zero hk hk2 n)
  · exact_mod_cast (Int.gcd_pos_of_ne_zero_right c (by exact_mod_cast ht.ne')).ne'
  · exact_mod_cast ht.ne'

/-! ### Trivial extension relations (Section 1) -/

/-- `f` is a trivial Eisenstein extension of `g ∈ ℰ_k(N₀)` (line 265):
`f(z) = c * g(t₁ z)` for some `t₁ ∣ t₂`, `N = t₂ * N₀`, and `c ∈ ℚ` (`c ≠ 0` for eta quotients). -/
def IsTrivialEisensteinExt (g : ℍ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (c : ℚ) (t : ℕ) (ht : 0 < t), c ≠ 0 ∧ ∀ z : ℍ, f z = (c : ℂ) * g (scaleUHP t ht z)

theorem isTrivialEisensteinExt_iff (g f : ℍ → ℂ) :
    IsTrivialEisensteinExt g f ↔
      ∃ (c : ℚ) (t : ℕ) (ht : 0 < t), c ≠ 0 ∧ ∀ z : ℍ, f z = (c : ℂ) * g (scaleUHP t ht z) := by
  rfl

/-- `f` is a trivial derivative extension of `g` (line 408, with `ℓ ∈ ℤ \ {0}`):
`f(z) = g(t z)^ℓ` for some `t ≥ 1` and nonzero integer `ℓ`. -/
def IsTrivialDerivExt (g : ℍ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (t : ℕ) (ht : 0 < t) (ℓ : ℤ), ℓ ≠ 0 ∧ ∀ z : ℍ, f z = g (scaleUHP t ht z) ^ ℓ

theorem isTrivialDerivExt_iff (g f : ℍ → ℂ) :
    IsTrivialDerivExt g f ↔
      ∃ (t : ℕ) (ht : 0 < t) (ℓ : ℤ), ℓ ≠ 0 ∧ ∀ z : ℍ, f z = g (scaleUHP t ht z) ^ ℓ := by
  rfl

/-- `f` is a trivial second-derivative extension of `g` (line 441):
`f(z) = g(t z)` for some `t ≥ 1`. -/
def IsTrivialSecondDerivExt (g : ℍ → ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (t : ℕ) (ht : 0 < t), ∀ z : ℍ, f z = g (scaleUHP t ht z)

theorem isTrivialSecondDerivExt_iff (g f : ℍ → ℂ) :
    IsTrivialSecondDerivExt g f ↔ ∃ (t : ℕ) (ht : 0 < t), ∀ z : ℍ, f z = g (scaleUHP t ht z) := by
  rfl

end Papers.arxiv_2306_10218
