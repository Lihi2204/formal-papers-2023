module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2303_00368.NormalizedRemainder

/-!
# Guilt Criteria and Suspicious Polynomials for Radical Towers

This module develops two criteria for non-guiltiness of polynomials over a radical tower
`T : RadicalTower m` (`main.tex`, Section 4):

- **Single-radical guilt characterization** (`\label{lma:culpa_facil}`): for a height-`1` tower
  `T : RadicalTower 1` and a reduced polynomial `f` (`T.normalForm f = f`), we decompose
  `f = ∑ i < T.e 0, liftTPoly 1 (singleCoeff f i) * X (.delta 0) ^ i`, define the top-degree
  index set `T.topDeltaIndices f` (`J`) and leading radical polynomial `T.leadingDeltaPoly f`
  (`f_l(Δ)`), and prove for `f ≠ 0` the three-way equivalence (`not_isGuilty_single_tfae`)
  between non-guiltiness, non-vanishing of `f_l` on all `e`-th roots of `g`'s leading
  coefficient, and non-vanishing of the resultant `Res(f_l(Δ), Δ^e - a_k)`.
- **Suspicious polynomials** (`\label{def-sup}`): `RadicalTower.isSuspiciousVar` (by recursion on
  `i : Fin m`) and `RadicalTower.IsSuspicious`, together with characterization lemmas, Remark
  L685–687 (`not_isSuspicious_g_of_unnested`), and Example `\label{ej:sospechoso}`
  (`sospechosoTower`, `sospechosoF`).
- **Non-suspicious implies non-guilty** (`\label{thm-sus-guilty}`): descending induction on the
  stages `T.normRemStage k hk f` (`not_isSuspicious_normRemStage_and_towerDeg`) yielding
  `not_isGuilty_of_not_isSuspicious`.

## Main declarations

* `Papers.«arxiv-2303.00368».singleCoeff`,
  `Papers.«arxiv-2303.00368».eq_sum_singleCoeff_of_normalForm`.
* `Papers.«arxiv-2303.00368».RadicalTower.topDeltaIndices`,
  `Papers.«arxiv-2303.00368».RadicalTower.leadingDeltaPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isGuilty_single_tfae`.
* `Papers.«arxiv-2303.00368».RadicalTower.isSuspiciousVar`,
  `Papers.«arxiv-2303.00368».RadicalTower.IsSuspicious`,
  `Papers.«arxiv-2303.00368».RadicalTower.isSuspicious_g_iff_isSuspiciousVar`,
  `Papers.«arxiv-2303.00368».RadicalTower.isSuspicious_iff`,
  `Papers.«arxiv-2303.00368».RadicalTower.isSuspicious_X_delta_of_isSuspicious_g`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isSuspicious_zero`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isSuspicious_liftTPoly`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isSuspicious_iff_exists_monomial`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isSuspicious_g_of_unnested`.
* `Papers.«arxiv-2303.00368».RadicalTower.sospechosoTower`,
  `Papers.«arxiv-2303.00368».RadicalTower.sospechosoF`,
  `Papers.«arxiv-2303.00368».RadicalTower.sospechosoF_towerDeg`,
  `Papers.«arxiv-2303.00368».RadicalTower.sospechosoF_isSuspicious`,
  `Papers.«arxiv-2303.00368».RadicalTower.sospechosoF_add_t_sq_towerDeg`,
  `Papers.«arxiv-2303.00368».RadicalTower.sospechosoF_add_t_sq_not_isSuspicious`.
* `Papers.«arxiv-2303.00368».RadicalTower.not_isSuspicious_normRemStage_and_towerDeg`,
  `Papers.«arxiv-2303.00368».RadicalTower.not_isGuilty_of_not_isSuspicious`.

## Source correspondence

* Section 4 (`\label{sec-hypo}`): Lemma `\label{lma:culpa_facil}` (`singleCoeff`,
  `topDeltaIndices`, `leadingDeltaPoly`, `not_isGuilty_single_tfae`), Definition
  `\label{def-sup}` (`isSuspiciousVar`, `IsSuspicious`, `isSuspicious_iff`,
  `isSuspicious_X_delta_of_isSuspicious_g`), Example `\label{ej:sospechoso}`
  (`sospechosoTower`, `sospechosoF`), Remark L685–687 (`not_isSuspicious_g_of_unnested`),
  Theorem `\label{thm-sus-guilty}` (`not_isSuspicious_normRemStage_and_towerDeg`,
  `not_isGuilty_of_not_isSuspicious`).
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

/-! ### 1. Single-radical `m = 1` decomposition (`\label{lma:culpa_facil}`) -/

/-- The coefficient polynomial `c_i(t) ∈ ℂ[t]` of `Δ₀^i` in `f ∈ ℂ[t, Δ₀]`. -/
@[expose]
noncomputable def singleCoeff (f : MvPolynomial (TowerVar 1) ℂ) (i : ℕ) : Polynomial ℂ :=
  (RadicalTower.splitPolyEquiv 1 f).coeff (Finsupp.single (0 : Fin 1) i)

theorem singleCoeff_def (f : MvPolynomial (TowerVar 1) ℂ) (i : ℕ) :
    singleCoeff f i = (RadicalTower.splitPolyEquiv 1 f).coeff (Finsupp.single (0 : Fin 1) i) :=
  rfl

@[simp]
theorem singleCoeff_zero (i : ℕ) : singleCoeff 0 i = 0 := by simp [singleCoeff_def]

theorem singleCoeff_add (f h : MvPolynomial (TowerVar 1) ℂ) (i : ℕ) :
    singleCoeff (f + h) i = singleCoeff f i + singleCoeff h i := by simp [singleCoeff_def]

theorem singleCoeff_C_mul (c : ℂ) (f : MvPolynomial (TowerVar 1) ℂ) (i : ℕ) :
    singleCoeff (C c * f) i = Polynomial.C c * singleCoeff f i := by
  rw [singleCoeff_def, singleCoeff_def, map_mul, RadicalTower.splitPolyEquiv_C, coeff_C_mul]

private lemma fin1_finsupp_eq_single (d : Fin 1 →₀ ℕ) : d = Finsupp.single (0 : Fin 1) (d 0) :=
  Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0]; simp

private lemma towerVar1_finsupp_eq (d : TowerVar 1 →₀ ℕ) :
    d = Finsupp.single (.t : TowerVar 1) (d .t) + Finsupp.single (.delta 0) (d (.delta 0)) :=
  Finsupp.ext fun v ↦ by cases v with | t => simp | delta j => rw [Subsingleton.elim j 0]; simp

private lemma erase_delta0_eq_single_t (d : TowerVar 1 →₀ ℕ) :
    d.erase (.delta 0) = Finsupp.single (.t : TowerVar 1) (d .t) :=
  Finsupp.ext fun v ↦ by cases v with | t => simp | delta j => rw [Subsingleton.elim j 0]; simp

theorem coeff_singleCoeff (f : MvPolynomial (TowerVar 1) ℂ) (i k : ℕ) :
    (singleCoeff f i).coeff k =
      f.coeff (Finsupp.single (.t : TowerVar 1) k + Finsupp.single (.delta 0 : TowerVar 1) i) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [singleCoeff_add, hp, hq]
  | monomial d a =>
    have hd : monomial d a = liftTPoly 1 (Polynomial.monomial (d .t) a) *
        X (.delta 0 : TowerVar 1) ^ (d (.delta 0)) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X,
        C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
        ← towerVar1_finsupp_eq d]
    rw [hd, singleCoeff_def, map_mul, map_pow, RadicalTower.splitPolyEquiv_liftTPoly,
      RadicalTower.splitPolyEquiv_X_delta, C_mul_X_pow_eq_monomial, coeff_monomial,
      ← hd, coeff_monomial]
    by_cases hi : d (.delta 0) = i
    · rw [ite_eq_left (by rw [hi])]
      by_cases hkt : d .t = k
      · have hde : d = Finsupp.single (.t : TowerVar 1) k +
            Finsupp.single (.delta 0 : TowerVar 1) i := by
          rw [towerVar1_finsupp_eq d, hkt, hi]
        rw [ite_eq_left hde, ← hkt]
        simp [Polynomial.coeff_monomial]
      · have hde : d ≠ Finsupp.single (.t : TowerVar 1) k +
            Finsupp.single (.delta 0 : TowerVar 1) i :=
          fun h ↦ hkt (by simpa using congrArg (fun g : TowerVar 1 →₀ ℕ ↦ g .t) h)
        rw [ite_eq_right hde]
        simp [Polynomial.coeff_monomial, hkt]
    · have h1 : Finsupp.single (0 : Fin 1) (d (.delta 0)) ≠ Finsupp.single (0 : Fin 1) i :=
        fun h ↦ hi (by simpa using congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h)
      have h2 : d ≠ Finsupp.single (.t : TowerVar 1) k +
          Finsupp.single (.delta 0 : TowerVar 1) i :=
        fun h ↦ hi (by simpa using congrArg (fun g : TowerVar 1 →₀ ℕ ↦ g (.delta 0)) h)
      rw [ite_eq_right h1, Polynomial.coeff_zero, ite_eq_right h2]

@[simp]
theorem singleCoeff_liftTPoly_mul_X_delta_pow (p : Polynomial ℂ) (j i : ℕ) :
    singleCoeff (liftTPoly 1 p * X (.delta 0 : TowerVar 1) ^ j) i = if j = i then p else 0 := by
  rw [singleCoeff_def, map_mul, map_pow, RadicalTower.splitPolyEquiv_liftTPoly,
    RadicalTower.splitPolyEquiv_X_delta, C_mul_X_pow_eq_monomial, coeff_monomial]
  by_cases h : j = i
  · rw [ite_eq_left (by rw [h]), ite_eq_left h]
  · have hne : Finsupp.single (0 : Fin 1) j ≠ Finsupp.single (0 : Fin 1) i :=
      fun heq ↦ h (by simpa using congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) heq)
    rw [ite_eq_right hne, ite_eq_right h]

theorem singleCoeff_eq_zero_of_degreeOf_lt {f : MvPolynomial (TowerVar 1) ℂ} {i : ℕ}
    (hi : f.degreeOf (.delta 0) < i) : singleCoeff f i = 0 := by
  ext k
  rw [coeff_singleCoeff, Polynomial.coeff_zero, ← notMem_support_iff]
  intro hmem
  have hle := le_degreeOf_of_mem_support (.delta 0) hmem
  have htd : (Finsupp.single (.t : TowerVar 1) k) (.delta 0) = 0 :=
    Finsupp.single_eq_of_ne (by simp)
  simp only [Finsupp.add_apply, htd, Finsupp.single_eq_same, zero_add] at hle; omega

/-- Decomposition of any polynomial `f ∈ ℂ[t, Δ₀]` by `Δ₀`-degree up to any bound `N` with
`f.degreeOf (.delta 0) < N`. -/
theorem eq_sum_singleCoeff_of_degreeOf_lt {f : MvPolynomial (TowerVar 1) ℂ} {N : ℕ}
    (hN : f.degreeOf (.delta 0) < N) :
    f = ∑ i ∈ Finset.range N, liftTPoly 1 (singleCoeff f i) * X (.delta 0 : TowerVar 1) ^ i := by
  apply (RadicalTower.splitPolyEquiv 1).injective
  rw [map_sum]
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  rw [coeff_sum]
  have hd : d = Finsupp.single (0 : Fin 1) (d 0) := fin1_finsupp_eq_single d
  have hterm (i : ℕ) :
      (RadicalTower.splitPolyEquiv 1
        (liftTPoly 1 (singleCoeff f i) * X (.delta 0 : TowerVar 1) ^ i)).coeff d =
        if d 0 = i then singleCoeff f i else 0 := by
    rw [map_mul, map_pow, RadicalTower.splitPolyEquiv_liftTPoly,
      RadicalTower.splitPolyEquiv_X_delta, C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases hdi : d 0 = i
    · rw [ite_eq_left (by rw [hd, hdi]), ite_eq_left hdi]
    · have hne : Finsupp.single (0 : Fin 1) i ≠ d :=
        fun h ↦ hdi (by simpa using (congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h).symm)
      rw [ite_eq_right hne, ite_eq_right hdi]
  simp_rw [hterm]
  by_cases hlt : d 0 < N
  · rw [Finset.sum_eq_single (d 0) (fun _ _ hi ↦ ite_eq_right hi.symm)
      (fun hnt ↦ absurd (Finset.mem_range.mpr hlt) hnt), ite_eq_left rfl, singleCoeff_def, ← hd]
  · rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega),
      ← notMem_support_iff]
    intro hmem
    have hdeg_split : (RadicalTower.splitPolyEquiv 1 f).degreeOf 0 < N := by
      rw [RadicalTower.degreeOf_splitPolyEquiv]; exact hN
    have := le_degreeOf_of_mem_support (0 : Fin 1) hmem; omega

/-- Decomposition of a reduced polynomial `f ∈ ℂ[t, Δ₀]` (`T.normalForm f = f`) as
`∑ i < T.e 0, liftTPoly 1 (singleCoeff f i) * Δ₀^i` (L471). -/
theorem eq_sum_singleCoeff_of_normalForm (T : RadicalTower 1) {f : MvPolynomial (TowerVar 1) ℂ}
    (hf : T.normalForm f = f) : f = ∑ i ∈ Finset.range (T.e 0),
      liftTPoly 1 (singleCoeff f i) * X (.delta 0 : TowerVar 1) ^ i :=
  eq_sum_singleCoeff_of_degreeOf_lt (hf ▸ T.degreeOf_normalForm_lt f 0)

namespace RadicalTower

/-! ### 2. `topDeltaIndices`, `leadingDeltaPoly`, and Lemma `\label{lma:culpa_facil}` -/

section SingleRadical

variable (T : RadicalTower 1)

/-- For a height-`1` tower, `T.g 0` lies in the image of `liftTPoly 1`. -/
theorem g0_eq_liftTPoly : T.g 0 = liftTPoly 1 (toTPoly 1 (T.g 0)) := by
  have hmem : T.g 0 ∈ Set.range (liftTPoly 1) :=
    mem_range_liftTPoly_iff.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact T.g_vars 0 0 le_rfl
  obtain ⟨p, hp⟩ := hmem; rw [← hp, toTPoly_liftTPoly]

/-- For a height-`1` tower, the univariate radicand `toTPoly 1 (T.g 0)` is nonzero. -/
theorem toTPoly_g0_ne_zero : toTPoly 1 (T.g 0) ≠ 0 :=
  fun h0 ↦ T.g_ne_zero 0 (by rw [T.g0_eq_liftTPoly, h0, map_zero])

/-- Weighted degree of `T.g 0` equals the `t`-degree of `toTPoly 1 (T.g 0)`. -/
theorem towerDeg_g0 : T.towerDeg (T.g 0) = ((toTPoly 1 (T.g 0)).natDegree : ℝ) := by
  conv_lhs => rw [T.g0_eq_liftTPoly]; exact T.towerDeg_liftTPoly T.toTPoly_g0_ne_zero

/-- Weight of `Δ₀` in a height-`1` tower: `deg(g₀) / e₀`. -/
theorem towerWeight_delta0 :
    T.towerWeight (.delta 0) = ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) := by
  rw [T.towerWeight_delta 0, ← T.towerDeg_def, T.towerDeg_g0]

/-- Indices `J ⊆ {0, …, e - 1}` of nonzero coefficients attaining the maximum weighted degree
`T.towerDeg f` (L484). -/
@[expose]
noncomputable def topDeltaIndices (f : MvPolynomial (TowerVar 1) ℂ) : Finset (Fin (T.e 0)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i : Fin (T.e 0) ↦
    singleCoeff f i.1 ≠ 0 ∧
      ((singleCoeff f i.1).natDegree : ℝ) +
        ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) * (i.1 : ℝ) = T.towerDeg f

theorem topDeltaIndices_def (f : MvPolynomial (TowerVar 1) ℂ) :
    T.topDeltaIndices f =
      let _ := Classical.propDecidable
      Finset.univ.filter fun i : Fin (T.e 0) ↦
        singleCoeff f i.1 ≠ 0 ∧
          ((singleCoeff f i.1).natDegree : ℝ) +
            ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) * (i.1 : ℝ) = T.towerDeg f :=
  rfl

@[simp]
theorem mem_topDeltaIndices_iff (f : MvPolynomial (TowerVar 1) ℂ) (i : Fin (T.e 0)) :
    i ∈ T.topDeltaIndices f ↔
      singleCoeff f i.1 ≠ 0 ∧
        ((singleCoeff f i.1).natDegree : ℝ) +
          ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) * (i.1 : ℝ) = T.towerDeg f := by
  classical
  simp [topDeltaIndices_def]

@[simp]
theorem topDeltaIndices_zero : T.topDeltaIndices 0 = ∅ := by ext i; simp

/-- Leading radical polynomial `f_l(Δ) = ∑_{i ∈ J} lc(c_i) · Δ^i ∈ ℂ[Δ]` (L488). -/
@[expose]
noncomputable def leadingDeltaPoly (f : MvPolynomial (TowerVar 1) ℂ) : Polynomial ℂ :=
  ∑ i ∈ T.topDeltaIndices f, Polynomial.C (singleCoeff f i.1).leadingCoeff * Polynomial.X ^ i.1

theorem leadingDeltaPoly_def (f : MvPolynomial (TowerVar 1) ℂ) :
    T.leadingDeltaPoly f =
      ∑ i ∈ T.topDeltaIndices f,
        Polynomial.C (singleCoeff f i.1).leadingCoeff * Polynomial.X ^ i.1 := rfl

@[simp]
theorem leadingDeltaPoly_zero : T.leadingDeltaPoly 0 = 0 := by simp [leadingDeltaPoly_def]

theorem coeff_leadingDeltaPoly (f : MvPolynomial (TowerVar 1) ℂ) (j : ℕ) :
    (T.leadingDeltaPoly f).coeff j =
      if hj : j < T.e 0 then
        if (⟨j, hj⟩ : Fin (T.e 0)) ∈ T.topDeltaIndices f then (singleCoeff f j).leadingCoeff else 0
      else 0 := by
  rw [leadingDeltaPoly_def]
  change (Polynomial.lcoeff ℂ j) (∑ i ∈ T.topDeltaIndices f,
      Polynomial.C (singleCoeff f i.1).leadingCoeff * Polynomial.X ^ i.1) = _
  rw [map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < T.e 0
  · simp only [hj, ↓reduceDIte]
    by_cases hmem : (⟨j, hj⟩ : Fin (T.e 0)) ∈ T.topDeltaIndices f
    · rw [ite_eq_left hmem, Finset.sum_eq_single ⟨j, hj⟩
        (fun i _ hi ↦ by simp [show j ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)])
        (fun hnt ↦ absurd hmem hnt)]
      simp
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [show j ≠ i.1 from fun h ↦ hmem ((show (⟨j, hj⟩ : Fin (T.e 0)) = i from Fin.ext h) ▸ hi)]
  · simp only [hj, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show j ≠ i.1 by omega]

theorem eval_leadingDeltaPoly (f : MvPolynomial (TowerVar 1) ℂ) (z : ℂ) :
    (T.leadingDeltaPoly f).eval z =
      ∑ i ∈ T.topDeltaIndices f, (singleCoeff f i.1).leadingCoeff * z ^ i.1 := by
  rw [leadingDeltaPoly_def]
  change (Polynomial.evalRingHom z) (∑ i ∈ T.topDeltaIndices f,
      Polynomial.C (singleCoeff f i.1).leadingCoeff * Polynomial.X ^ i.1) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma weight_single_add_single (k i : ℕ) :
    Finsupp.weight T.towerWeight
        (Finsupp.single (.t : TowerVar 1) k + Finsupp.single (.delta 0 : TowerVar 1) i) =
      (k : ℝ) + ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) * (i : ℝ) := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single, nsmul_eq_mul, nsmul_eq_mul,
    T.towerWeight_t, mul_one, T.towerWeight_delta0, mul_comm]

/-- Upper bound on the weighted degree of each nonzero `Δ₀`-slice `c_i(t) Δ₀^i` of `f` (L475). -/
theorem towerDeg_liftTPoly_singleCoeff_mul_le {f : MvPolynomial (TowerVar 1) ℂ} (i : ℕ)
    (hi : singleCoeff f i ≠ 0) :
    ((singleCoeff f i).natDegree : ℝ) +
      ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) * (i : ℝ) ≤ T.towerDeg f := by
  have hc : f.coeff (Finsupp.single (.t : TowerVar 1) (singleCoeff f i).natDegree +
      Finsupp.single (.delta 0 : TowerVar 1) i) ≠ 0 := by
    rw [← coeff_singleCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hi
  simpa [T.weight_single_add_single] using T.weight_le_towerDeg (mem_support_iff.mpr hc)

private lemma mem_topDeltaIndices_of_top_support {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) {d : TowerVar 1 →₀ ℕ} (hd : d ∈ f.support)
    (hwt : Finsupp.weight T.towerWeight d = T.towerDeg f) :
    ∃ hlt : d (.delta 0) < T.e 0,
      (⟨d (.delta 0), hlt⟩ : Fin (T.e 0)) ∈ T.topDeltaIndices f ∧
        d .t = (singleCoeff f (d (.delta 0))).natDegree := by
  have hlt : d (.delta 0) < T.e 0 :=
    (le_degreeOf_of_mem_support (.delta 0) hd).trans_lt (hred ▸ T.degreeOf_normalForm_lt f 0)
  have hfd : f.coeff d ≠ 0 := mem_support_iff.mp hd
  have hci : singleCoeff f (d (.delta 0)) ≠ 0 := fun h0 ↦
    hfd (by rw [towerVar1_finsupp_eq d, ← coeff_singleCoeff, h0, Polynomial.coeff_zero])
  have hdt_le : d .t ≤ (singleCoeff f (d (.delta 0))).natDegree :=
    Polynomial.le_natDegree_of_ne_zero
      (by rw [coeff_singleCoeff, ← towerVar1_finsupp_eq d]; exact hfd)
  have hle := T.towerDeg_liftTPoly_singleCoeff_mul_le (d (.delta 0)) hci
  have hwt_d : (d .t : ℝ) + ((toTPoly 1 (T.g 0)).natDegree : ℝ) / (T.e 0 : ℝ) *
      (d (.delta 0) : ℝ) = T.towerDeg f := by
    have h1 := T.weight_single_add_single (d .t) (d (.delta 0))
    rw [← towerVar1_finsupp_eq d] at h1; exact h1.symm.trans hwt
  have hle_real : ((singleCoeff f (d (.delta 0))).natDegree : ℝ) ≤ (d .t : ℝ) := by linarith
  have hdt_eq : d .t = (singleCoeff f (d (.delta 0))).natDegree :=
    le_antisymm hdt_le (Nat.cast_le.mp hle_real)
  exact ⟨hlt, (T.mem_topDeltaIndices_iff f ⟨d (.delta 0), hlt⟩).mpr ⟨hci, hdt_eq ▸ hwt_d⟩, hdt_eq⟩

/-- Every reduced nonzero polynomial `f` has a nonempty top-degree index set `J`. -/
theorem topDeltaIndices_nonempty {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) (hf0 : f ≠ 0) : (T.topDeltaIndices f).Nonempty := by
  obtain ⟨d, hd, hwt⟩ := T.exists_mem_support_weight_eq_towerDeg hf0
  obtain ⟨hlt, hmem, -⟩ := T.mem_topDeltaIndices_of_top_support hred hd hwt
  exact ⟨⟨d (.delta 0), hlt⟩, hmem⟩

/-- For reduced nonzero `f`, the leading radical polynomial `f_l(Δ)` is nonzero. -/
theorem leadingDeltaPoly_ne_zero {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) (hf0 : f ≠ 0) : T.leadingDeltaPoly f ≠ 0 := by
  obtain ⟨i, hi⟩ := T.topDeltaIndices_nonempty hred hf0
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff i.1) h0
  rw [T.coeff_leadingDeltaPoly, dite_eq_left i.2, ite_eq_left hi, Polynomial.coeff_zero] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr ((T.mem_topDeltaIndices_iff f i).mp hi).1 hc

/-- Explicit decomposition of `T.topComp f` over `T.topDeltaIndices f` for reduced `f` (L517). -/
theorem topComp_eq_sum_topDeltaIndices {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) :
    T.topComp f = ∑ i ∈ T.topDeltaIndices f,
      C (singleCoeff f i.1).leadingCoeff * X (.t : TowerVar 1) ^ (singleCoeff f i.1).natDegree *
        X (.delta 0 : TowerVar 1) ^ i.1 := by
  ext d; rw [coeff_topComp, coeff_sum]
  have hterm (i : Fin (T.e 0)) :
      (C (singleCoeff f i.1).leadingCoeff * X (.t : TowerVar 1) ^ (singleCoeff f i.1).natDegree *
        X (.delta 0 : TowerVar 1) ^ i.1).coeff d =
        if Finsupp.single (.t : TowerVar 1) (singleCoeff f i.1).natDegree +
            Finsupp.single (.delta 0 : TowerVar 1) i.1 = d
        then (singleCoeff f i.1).leadingCoeff else 0 := by
    rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
  simp_rw [hterm]
  by_cases hwf : Finsupp.weight T.towerWeight d = T.towerDeg f
  · rw [ite_eq_left hwf]
    by_cases hfd : f.coeff d = 0
    · rw [hfd]; symm; refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hdeq ↦ ?_
      rw [← hdeq, ← coeff_singleCoeff] at hfd
      exact Polynomial.leadingCoeff_ne_zero.mpr ((T.mem_topDeltaIndices_iff f i).mp hi).1 hfd
    · obtain ⟨hlt, hi_mem, hdt_eq⟩ :=
        T.mem_topDeltaIndices_of_top_support hred (mem_support_iff.mpr hfd) hwf
      symm
      rw [Finset.sum_eq_single ⟨d (.delta 0), hlt⟩
        (fun j _ hji ↦ ite_eq_right fun hdeq ↦ hji (Fin.ext (by
          simpa using congrArg (fun g : TowerVar 1 →₀ ℕ ↦ g (.delta 0)) hdeq)))
        (fun hnt ↦ absurd hi_mem hnt)]
      rw [ite_eq_left (by rw [← hdt_eq, ← towerVar1_finsupp_eq d]), Polynomial.leadingCoeff,
        ← hdt_eq, coeff_singleCoeff, ← towerVar1_finsupp_eq d]
  · rw [ite_eq_right hwf]; symm
    refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hdeq ↦ hwf ?_
    rw [← hdeq, T.weight_single_add_single]; exact ((T.mem_topDeltaIndices_iff f i).mp hi).2

private lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hlin : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
      -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [map_mul, map_sub]; ring
  rw [hlin, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]

private lemma X_pow_sub_C_eq_prod_roots (e : ℕ) (he : 0 < e) (a α : ℂ) (hα : α ^ e = a) :
    (Polynomial.X ^ e - Polynomial.C a : Polynomial ℂ) =
      ∏ r : Fin e, (Polynomial.X - Polynomial.C (rootOfUnity e ^ r.1 * α)) := by
  by_cases hα0 : α = 0
  · subst hα0; rw [← hα, zero_pow he.ne']; simp
  · set P : Polynomial ℂ := Polynomial.X ^ e - Polynomial.C a
    set Q : Polynomial ℂ := ∏ r : Fin e, (Polynomial.X - Polynomial.C (rootOfUnity e ^ r.1 * α))
    have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C a he.ne'
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = e := Polynomial.natDegree_X_pow_sub_C (n := e) (a := a)
    have hQ_deg : Q.natDegree = e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      exact (Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _).trans (by simp)
    have hroot (r : Fin e) : P.IsRoot (rootOfUnity e ^ r.1 * α) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, mul_pow, ← pow_mul, mul_comm r.1 e, pow_mul,
        rootOfUnity_pow_self he.ne', one_pow, one_mul, hα, sub_self]
    have hinj : Function.Injective fun r : Fin e ↦ rootOfUnity e ^ r.1 * α := by
      intro r₁ r₂ heq
      have hpow : rootOfUnity e ^ r₁.1 = rootOfUnity e ^ r₂.1 := mul_right_cancel₀ hα0 heq
      wlog hle : r₁.1 ≤ r₂.1 generalizing r₁ r₂
      · exact (this heq.symm hpow.symm (le_of_not_ge hle)).symm
      have hdiff : rootOfUnity e ^ (r₂.1 - r₁.1) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ (rootOfUnity_ne_zero e))
          (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow])
      have hzero : r₂.1 - r₁.1 = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((rootOfUnity_pow_eq_one_iff he _).mp hdiff) (by omega)
      exact Fin.ext (by omega)
    obtain ⟨u, hu⟩ : Q ∣ P :=
      Finset.prod_dvd_of_coprime
        (fun _ _ _ _ hne ↦ isCoprime_X_sub_C_of_ne fun h ↦ hne (hinj h))
        fun r _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot r)
    have hu_ne : u ≠ 0 := fun h0 ↦ hP_mon.ne_zero (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hu
      rw [hP_deg, Polynomial.natDegree_mul hQ_mon.ne_zero hu_ne, hQ_deg] at this; omega
    have hu_lc : u.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hu
      rwa [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul,
        eq_comm] at this
    rw [hu, Polynomial.eq_C_of_natDegree_eq_zero hu_deg,
      show u.coeff 0 = 1 by simpa [Polynomial.leadingCoeff, hu_deg] using hu_lc, map_one, mul_one]

/-- Exact formula for the resultant `Res(f_l(Δ), Δ^e - a_k)` in terms of `e`-th roots of `a_k`. -/
theorem resultant_leadingDeltaPoly_eq_prod (f : MvPolynomial (TowerVar 1) ℂ)
    {α : ℂ} (hα : α ^ T.e 0 = (toTPoly 1 (T.g 0)).leadingCoeff) :
    (T.leadingDeltaPoly f).resultant
        (Polynomial.X ^ T.e 0 - Polynomial.C (toTPoly 1 (T.g 0)).leadingCoeff) =
      (-1) ^ ((T.leadingDeltaPoly f).natDegree * T.e 0) *
        ∏ r : Fin (T.e 0),
          ∑ i ∈ T.topDeltaIndices f,
            (singleCoeff f i.1).leadingCoeff * (rootOfUnity (T.e 0) ^ r.1 * α) ^ i.1 := by
  set p := T.leadingDeltaPoly f
  set q := Polynomial.X ^ T.e 0 - Polynomial.C (toTPoly 1 (T.g 0)).leadingCoeff
  have hq_fac : q = ∏ r : Fin (T.e 0),
      (Polynomial.X - Polynomial.C (rootOfUnity (T.e 0) ^ r.1 * α)) :=
    X_pow_sub_C_eq_prod_roots (T.e 0) (T.e_pos 0) _ α hα
  have hlc_ne : (∏ r : Fin (T.e 0),
      (Polynomial.X - Polynomial.C (rootOfUnity (T.e 0) ^ r.1 * α)).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
      rw [(Polynomial.monic_X_sub_C _).leadingCoeff]; exact one_ne_zero
  change p.resultant q p.natDegree q.natDegree = _
  rw [hq_fac, Polynomial.resultant_prod_right Finset.univ p _ p.natDegree le_rfl hlc_ne]
  have hterm (r : Fin (T.e 0)) :
      p.resultant (Polynomial.X - Polynomial.C (rootOfUnity (T.e 0) ^ r.1 * α)) p.natDegree
        (Polynomial.X - Polynomial.C (rootOfUnity (T.e 0) ^ r.1 * α)).natDegree =
        (-1) ^ p.natDegree * p.eval (rootOfUnity (T.e 0) ^ r.1 * α) := by
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_right p p.natDegree _ le_rfl]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ T.eval_leadingDeltaPoly f _

private lemma towerDeg_sub_topComp_lt {m : ℕ} (S : RadicalTower m)
    {p : MvPolynomial (TowerVar m) ℂ} (hp : p ≠ 0) :
    S.towerDeg (p - S.topComp p) < S.towerDeg p := by
  by_cases h0 : p - S.topComp p = 0
  · rw [h0, S.towerDeg_zero]; linarith [S.towerDeg_nonneg hp]
  · exact (S.towerDeg_lt_iff h0).mpr fun _ hd ↦
      MvPolynomial.weight_lt_of_mem_support_sub_realWeightInitialForm S.towerWeight hd

private lemma towerDeg_sum_lt {m : ℕ} {ι : Type*} (S : RadicalTower m) (s : Finset ι)
    (h : ι → MvPolynomial (TowerVar m) ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hlt : ∀ x ∈ s, S.towerDeg (h x) < r) : S.towerDeg (∑ x ∈ s, h x) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, S.towerDeg_zero]; linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hsum0 : h a + ∑ x ∈ s, h x = 0
    · rw [hsum0, S.towerDeg_zero]; linarith
    · exact (S.towerDeg_add_le hsum0).trans_lt (max_lt (hlt a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hlt x (Finset.mem_insert_of_mem hx)))

private lemma remStep_conjProd_sub_leading_lt {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) (hf0 : f ≠ 0)
    {α : ℂ} (hα : α ^ T.e 0 = (toTPoly 1 (T.g 0)).leadingCoeff) :
    let L := ∏ r : Fin (T.e 0), ∑ i ∈ T.topDeltaIndices f,
      (singleCoeff f i.1).leadingCoeff * (rootOfUnity (T.e 0) ^ r.1 * α) ^ i.1
    ∃ N : ℕ, (N : ℝ) = (T.e 0 : ℝ) * T.towerDeg f ∧
      T.towerDeg (T.remStep 0 (T.conjProd 0 f) - C L * X (.t : TowerVar 1) ^ N) < (N : ℝ) := by
  set e := T.e 0; set k := (toTPoly 1 (T.g 0)).natDegree
  set ak := (toTPoly 1 (T.g 0)).leadingCoeff
  set F := T.conjProd 0 f; set A := T.topComp F
  set L := ∏ r : Fin e, ∑ i ∈ T.topDeltaIndices f,
    (singleCoeff f i.1).leadingCoeff * (rootOfUnity e ^ r.1 * α) ^ i.1
  have hF0 : F ≠ 0 := (T.conjProd_eq_zero_iff 0 f).not.mpr hf0
  have hA0 : A ≠ 0 := (T.topComp_eq_zero_iff F).not.mpr hF0
  have hdegF : T.towerDeg F = (e : ℝ) * T.towerDeg f := T.towerDeg_conjProd 0 hf0
  have hdvdA : ∀ d ∈ A.support, e ∣ d (.delta 0) := fun d hd ↦
    T.dvd_of_mem_support_conjProd 0 f d (T.support_topComp_subset F hd)
  have hwt_d (d : TowerVar 1 →₀ ℕ) (hd : d ∈ A.support) :
      ((d .t + k * (d (.delta 0) / e) : ℕ) : ℝ) = (e : ℝ) * T.towerDeg f := by
    have hwt : Finsupp.weight T.towerWeight d = T.towerDeg F :=
      T.isWeightedHomogeneous_topComp F (mem_support_iff.mp hd)
    have h1 := T.weight_single_add_single (d .t) (d (.delta 0))
    rw [← towerVar1_finsupp_eq d, hwt, hdegF] at h1
    have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (T.e_pos 0).ne'
    have hd_cast : (d (.delta 0) : ℝ) = (e : ℝ) * (d (.delta 0) / e : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdvdA d hd)).symm
    rw [hd_cast] at h1; push_cast
    have : (k : ℝ) / (e : ℝ) * ((e : ℝ) * (d (.delta 0) / e : ℕ)) =
        (k : ℝ) * (d (.delta 0) / e : ℕ) := by field_simp [heR]
    linarith
  obtain ⟨d₀, hd₀⟩ := support_nonempty.mpr hA0
  set N : ℕ := d₀ .t + k * (d₀ (.delta 0) / e)
  have hN_eq : (N : ℝ) = (e : ℝ) * T.towerDeg f := hwt_d d₀ hd₀
  have hN_d (d : TowerVar 1 →₀ ℕ) (hd : d ∈ A.support) :
      d .t + k * (d (.delta 0) / e) = N := Nat.cast_injective ((hwt_d d hd).trans hN_eq.symm)
  have hL_eq : ∑ d ∈ A.support, A.coeff d * ak ^ (d (.delta 0) / e) = L := by
    let φ : MvPolynomial (TowerVar 1) ℂ →ₐ[ℂ] ℂ := aeval (TowerVar.elim 1 fun _ ↦ α)
    have hφA_lhs : φ A = ∑ d ∈ A.support, A.coeff d * ak ^ (d (.delta 0) / e) := by
      conv_lhs => rw [A.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm : monomial d (A.coeff d) = C (A.coeff d) * X (.t : TowerVar 1) ^ (d .t) *
          X (.delta 0 : TowerVar 1) ^ (d (.delta 0)) := by
        rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
          ← towerVar1_finsupp_eq d]
      rw [hdm, map_mul, map_mul, map_pow, map_pow]
      simp only [φ, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X, TowerVar.elim_t,
        TowerVar.elim_delta, one_pow, mul_one]
      congr 1; conv_lhs => rw [← Nat.mul_div_cancel' (hdvdA d hd)]
      rw [pow_mul, hα]
    refine hφA_lhs.symm.trans ?_
    rw [show A = ∏ r : Fin e, T.conjVar 0 r.1 (T.topComp f) by
      rw [show A = T.topComp (T.conjProd 0 f) from rfl, T.topComp_conjProd, T.conjProd_eq_prod_fin],
      map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [T.topComp_eq_sum_topDeltaIndices hred, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [φ, map_mul, map_pow, T.conjVar_C, T.conjVar_X_t, T.conjVar_X_delta_self,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X, TowerVar.elim_t,
      TowerVar.elim_delta, one_pow, mul_one]; rfl
  have htop_g0 : T.topComp (T.g 0) = C ak * X (.t : TowerVar 1) ^ k := by
    rw [T.g0_eq_liftTPoly, T.topComp_liftTPoly]
  have hA_diff : T.towerDeg (T.remStep 0 A - C L * X (.t : TowerVar 1) ^ N) < (N : ℝ) := by
    have hsum_eq : T.remStep 0 A - C L * X (.t : TowerVar 1) ^ N =
        ∑ d ∈ A.support, monomial (d.erase (.delta 0)) (A.coeff d) *
          ((T.g 0) ^ (d (.delta 0) / e) - T.topComp ((T.g 0) ^ (d (.delta 0) / e))) := by
      rw [T.remStep_eq_subst_of_dvd 0 hdvdA, ← hL_eq, map_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [mul_sub]; congr 1
      rw [T.topComp_pow, htop_g0, erase_delta0_eq_single_t d, mul_pow, ← map_pow, ← pow_mul,
        ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm (X (.t : TowerVar 1) ^ d .t),
        ← pow_add, ← mul_assoc, ← map_mul, hN_d d hd]
    rw [hsum_eq]
    refine towerDeg_sum_lt T A.support _ (Nat.cast_nonneg N) fun d hd ↦ ?_
    set q := d (.delta 0) / e
    have hmon0 : (monomial (d.erase (.delta 0)) (A.coeff d) : MvPolynomial (TowerVar 1) ℂ) ≠ 0 :=
      mt monomial_eq_zero.mp (mem_support_iff.mp hd)
    by_cases hsub0 : (T.g 0) ^ q - T.topComp ((T.g 0) ^ q) = 0
    · rw [hsub0, mul_zero, T.towerDeg_zero]; linarith [Nat.cast_nonneg (α := ℝ) N]
    · have hsub_lt := towerDeg_sub_topComp_lt T (pow_ne_zero q (T.g_ne_zero 0))
      rw [T.towerDeg_mul hmon0 hsub0, erase_delta0_eq_single_t d,
        T.towerDeg_monomial _ (mem_support_iff.mp hd), Finsupp.weight_single, nsmul_eq_mul,
        T.towerWeight_t, mul_one]
      have := congrArg (Nat.cast (R := ℝ)) (hN_d d hd); push_cast at this
      linarith [show T.towerDeg ((T.g 0) ^ q) = (q : ℝ) * (k : ℝ) by
        rw [T.towerDeg_pow (T.g_ne_zero 0), T.towerDeg_g0]]
  have hFA_lt : T.towerDeg (T.remStep 0 (F - A)) < (N : ℝ) :=
    (T.towerDeg_remStep_le 0 _).trans_lt
      ((towerDeg_sub_topComp_lt T hF0).trans_eq (by rw [hdegF, hN_eq]))
  have hsplit : T.remStep 0 F - C L * X (.t : TowerVar 1) ^ N =
      (T.remStep 0 A - C L * X (.t : TowerVar 1) ^ N) + T.remStep 0 (F - A) := by
    have hadd := T.remStep_add 0 A (F - A); rw [add_sub_cancel] at hadd; rw [hadd]; abel
  refine ⟨N, hN_eq, ?_⟩; rw [hsplit]
  by_cases htot0 : (T.remStep 0 A - C L * X (.t : TowerVar 1) ^ N) + T.remStep 0 (F - A) = 0
  · rw [htot0, T.towerDeg_zero]; linarith [Nat.cast_nonneg (α := ℝ) N]
  · exact (T.towerDeg_add_le htot0).trans_lt (max_lt hA_diff hFA_lt)

/-- **Lemma `\label{lma:culpa_facil}`**: for a height-`1` radical tower `T`, a reduced nonzero
polynomial `f` (`T.normalForm f = f`, `f ≠ 0`), and any `e`-th root `α` of the leading
coefficient of `g₀(t)`, non-guiltiness of `f`, non-vanishing of `f_l` at every conjugate root
`γ^r α`, and non-vanishing of `Res(f_l(Δ), Δ^e - a_k)` are equivalent. -/
theorem not_isGuilty_single_tfae {f : MvPolynomial (TowerVar 1) ℂ}
    (hred : T.normalForm f = f) (hf0 : f ≠ 0)
    {α : ℂ} (hα : α ^ T.e 0 = (toTPoly 1 (T.g 0)).leadingCoeff) :
    List.TFAE
      [¬ T.IsGuilty f,
       ∀ r : Fin (T.e 0),
         ∑ i ∈ T.topDeltaIndices f,
           (singleCoeff f i.1).leadingCoeff * (rootOfUnity (T.e 0) ^ r.1 * α) ^ i.1 ≠ 0,
       (T.leadingDeltaPoly f).resultant
         (Polynomial.X ^ T.e 0 - Polynomial.C (toTPoly 1 (T.g 0)).leadingCoeff) ≠ 0] := by
  set L := ∏ r : Fin (T.e 0), ∑ i ∈ T.topDeltaIndices f,
    (singleCoeff f i.1).leadingCoeff * (rootOfUnity (T.e 0) ^ r.1 * α) ^ i.1
  have h12 : ¬ T.IsGuilty f ↔ L ≠ 0 := by
    obtain ⟨N, hN_eq, hdiff_lt⟩ := T.remStep_conjProd_sub_leading_lt hred hf0 hα
    have heProd : T.eProd = T.e 0 := by rw [T.eProd_def]; simp
    have hrem : liftTPoly 1 (T.normRem f) = T.remStep 0 (T.conjProd 0 f) := by
      rw [T.liftTPoly_normRem, T.normRemStage_step (show 0 < 1 by norm_num), T.normRemStage_self]
      rfl
    have hguilt_iff : ¬ T.IsGuilty f ↔ T.towerDeg (T.remStep 0 (T.conjProd 0 f)) = (N : ℝ) := by
      rw [T.isGuilty_def, heProd, ← hN_eq, hrem, not_lt]
      exact ⟨fun hge ↦ le_antisymm
        ((T.towerDeg_remStep_le 0 _).trans_eq (by rw [T.towerDeg_conjProd 0 hf0, hN_eq])) hge,
        fun heq ↦ heq.ge⟩
    rw [hguilt_iff]
    change T.towerDeg (T.remStep 0 (T.conjProd 0 f) - C L * X (.t : TowerVar 1) ^ N) < (N : ℝ)
      at hdiff_lt
    refine ⟨fun hdeg hL0 ↦ ?_, fun hLne ↦ ?_⟩
    · rw [hL0, map_zero, zero_mul, sub_zero] at hdiff_lt; linarith
    · have hterm_deg : T.towerDeg (C L * X (.t : TowerVar 1) ^ N) = (N : ℝ) := by
        rw [C_mul_X_pow_eq_monomial, T.towerDeg_monomial _ hLne, Finsupp.weight_single,
          nsmul_eq_mul, T.towerWeight_t, mul_one]
      rw [← sub_add_cancel (T.remStep 0 (T.conjProd 0 f)) (C L * X (.t : TowerVar 1) ^ N),
        T.towerDeg_add_of_lt (by rw [hterm_deg]; exact hdiff_lt), hterm_deg]
  have h2_iff : (∀ r : Fin (T.e 0),
      ∑ i ∈ T.topDeltaIndices f,
        (singleCoeff f i.1).leadingCoeff * (rootOfUnity (T.e 0) ^ r.1 * α) ^ i.1 ≠ 0) ↔ L ≠ 0 := by
    simp only [L, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  have h3_iff : (T.leadingDeltaPoly f).resultant
      (Polynomial.X ^ T.e 0 - Polynomial.C (toTPoly 1 (T.g 0)).leadingCoeff) ≠ 0 ↔ L ≠ 0 := by
    rw [T.resultant_leadingDeltaPoly_eq_prod f hα, mul_ne_zero_iff]
    simp [pow_ne_zero ((T.leadingDeltaPoly f).natDegree * T.e 0) (by norm_num : (-1 : ℂ) ≠ 0), L]
  tfae_have 1 ↔ 2 := h12.trans h2_iff.symm
  tfae_have 2 ↔ 3 := h2_iff.trans h3_iff.symm
  tfae_finish

end SingleRadical

/-! ### 3. Suspicious polynomials (`\label{def-sup}`) and Example `\label{ej:sospechoso}` -/

section Suspicious

variable {m : ℕ} (T : RadicalTower m)

/-- Recursive predicate expressing that the `i`-th radical generator `Δ_i` (equivalently, its
radicand `T.g i`) is suspicious (`\label{def-sup}`). -/
@[expose]
def isSuspiciousVar (i : Fin m) : Prop :=
  2 ≤ (T.topComp (T.g i)).support.card ∨
    ∃ (j : Fin m) (_ : j.1 < i.1),
      (T.topComp (T.g i)).degreeOf (.delta j) ≠ 0 ∧ isSuspiciousVar j
termination_by i.1

theorem isSuspiciousVar_def (i : Fin m) :
    T.isSuspiciousVar i ↔
      2 ≤ (T.topComp (T.g i)).support.card ∨
        ∃ j : Fin m, j.1 < i.1 ∧
          (T.topComp (T.g i)).degreeOf (.delta j) ≠ 0 ∧ T.isSuspiciousVar j := by
  rw [isSuspiciousVar]
  simp only [exists_prop]

/-- A polynomial `f ∈ ℂ[t, Δ]` is **suspicious** (Definition `\label{def-sup}`) when either its
highest-degree homogeneous component `T.topComp f` has at least two terms, or some radical
variable `Δ_i` with suspicious radicand `T.g i` appears in `T.topComp f`. -/
@[expose]
def IsSuspicious (f : MvPolynomial (TowerVar m) ℂ) : Prop :=
  2 ≤ (T.topComp f).support.card ∨
    ∃ i : Fin m, (T.topComp f).degreeOf (.delta i) ≠ 0 ∧ T.isSuspiciousVar i

theorem isSuspicious_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.IsSuspicious f ↔
      2 ≤ (T.topComp f).support.card ∨
        ∃ i : Fin m, (T.topComp f).degreeOf (.delta i) ≠ 0 ∧ T.isSuspiciousVar i :=
  Iff.rfl

private lemma degreeOf_topComp_le (f : MvPolynomial (TowerVar m) ℂ) (v : TowerVar m) :
    (T.topComp f).degreeOf v ≤ f.degreeOf v :=
  degreeOf_le_iff.mpr fun _ hd ↦ le_degreeOf_of_mem_support v (T.support_topComp_subset f hd)

/-- `T.g i` is suspicious if and only if `T.isSuspiciousVar i` holds. -/
theorem isSuspicious_g_iff_isSuspiciousVar (i : Fin m) :
    T.IsSuspicious (T.g i) ↔ T.isSuspiciousVar i := by
  rw [T.isSuspicious_def, T.isSuspiciousVar_def]
  refine or_congr_right ⟨?_, fun h ↦ by rcases h with ⟨j, -, hdeg, hvar⟩; exact ⟨j, hdeg, hvar⟩⟩
  rintro ⟨j, hdeg, hvar⟩
  refine ⟨j, by_contra fun hij ↦ hdeg (Nat.eq_zero_of_le_zero
    ((T.degreeOf_topComp_le (T.g i) (.delta j)).trans (T.g_vars i j (not_lt.mp hij)).le)),
    hdeg, hvar⟩

/-- Unfolded characterization matching Definition `\label{def-sup}`. -/
theorem isSuspicious_iff (f : MvPolynomial (TowerVar m) ℂ) :
    T.IsSuspicious f ↔
      2 ≤ (T.topComp f).support.card ∨
        ∃ i : Fin m, (T.topComp f).degreeOf (.delta i) ≠ 0 ∧ T.IsSuspicious (T.g i) :=
  (T.isSuspicious_def f).trans (or_congr_right (exists_congr fun i ↦
    and_congr_right fun _ ↦ (T.isSuspicious_g_iff_isSuspiciousVar i).symm))

/-- When `T.g i` is suspicious, the variable `X (.delta i)` is also suspicious (L666). -/
theorem isSuspicious_X_delta_of_isSuspicious_g (i : Fin m) (h : T.IsSuspicious (T.g i)) :
    T.IsSuspicious (X (.delta i : TowerVar m)) :=
  (T.isSuspicious_iff _).mpr
    (Or.inr ⟨i, by rw [T.topComp_X, degreeOf_X_self]; exact one_ne_zero, h⟩)

/-- The zero polynomial is not suspicious. -/
theorem not_isSuspicious_zero : ¬ T.IsSuspicious 0 := by
  rw [T.isSuspicious_def, T.topComp_zero, support_zero, Finset.card_empty]; simp

/-- No univariate polynomial in `ℂ[t]` is suspicious. -/
theorem not_isSuspicious_liftTPoly (p : Polynomial ℂ) : ¬ T.IsSuspicious (liftTPoly m p) := by
  classical
  rw [T.isSuspicious_def, T.topComp_liftTPoly, C_mul_X_pow_eq_monomial]
  rintro (hcard | ⟨i, hdeg, -⟩)
  · have hle : (monomial (Finsupp.single (.t : TowerVar m) p.natDegree) p.leadingCoeff).support.card
        ≤ 1 := by rw [support_monomial]; split_ifs <;> simp
    omega
  · refine hdeg (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun d hd ↦ ?_))
    rw [support_monomial] at hd; split_ifs at hd
    · simp at hd
    · rw [Finset.mem_singleton.mp hd]; simp

/-- Monomial characterization of non-suspicious polynomials (L697): `f` is not suspicious iff
`T.topComp f` is a single monomial (possibly `0`) whose support avoids all suspicious radical
variables. -/
theorem not_isSuspicious_iff_exists_monomial (f : MvPolynomial (TowerVar m) ℂ) :
    ¬ T.IsSuspicious f ↔
      ∃ (d : TowerVar m →₀ ℕ) (a : ℂ),
        T.topComp f = monomial d a ∧ ∀ i : Fin m, T.IsSuspicious (T.g i) → d (.delta i) = 0 := by
  classical
  rw [T.isSuspicious_iff]; push Not; refine ⟨?_, ?_⟩
  · rintro ⟨hcard, hvars⟩
    by_cases hf0 : f = 0
    · exact ⟨0, 0, by simp [hf0], fun _ _ ↦ rfl⟩
    · have hpos : 0 < (T.topComp f).support.card :=
        Finset.card_pos.mpr (support_nonempty.mpr ((T.topComp_eq_zero_iff f).not.mpr hf0))
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (show (T.topComp f).support.card = 1 by omega)
      refine ⟨d, (T.topComp f).coeff d, by
        conv_lhs => rw [(T.topComp f).as_sum, hd_eq, Finset.sum_singleton], fun i hi ↦ ?_⟩
      have hdeg0 : (T.topComp f).degreeOf (.delta i) = 0 := by_contra fun hne0 ↦ hvars i hne0 hi
      exact Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hdeg0.le) d
        (by rw [hd_eq]; exact Finset.mem_singleton_self d))
  · rintro ⟨d, a, htop, hvars⟩
    refine ⟨?_, fun i hdeg hgi ↦ hdeg (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun e he ↦ ?_))⟩
    · have hle : (T.topComp f).support.card ≤ 1 := by
        rw [htop, support_monomial]; split_ifs <;> simp
      omega
    · rw [htop, support_monomial] at he; split_ifs at he
      · simp at he
      · rw [Finset.mem_singleton.mp he]; exact (hvars i hgi).le

/-- **Remark (L685–687)**: in an unnested radical tower (`g_i ∈ ℂ[t]` for all `i`), no radicand
`T.g i` is suspicious. -/
theorem not_isSuspicious_g_of_unnested
    (hunn : ∀ i j : Fin m, (T.g i).degreeOf (.delta j) = 0) (i : Fin m) :
    ¬ T.IsSuspicious (T.g i) := by
  obtain ⟨p, hp⟩ := mem_range_liftTPoly_iff.mpr (hunn i)
  exact hp ▸ T.not_isSuspicious_liftTPoly p

/-- Special case of Remark L685–687 for a single radical (`m = 1`): `T.g 0` is never suspicious. -/
theorem not_isSuspicious_g_single (T₁ : RadicalTower 1) : ¬ T₁.IsSuspicious (T₁.g 0) := by
  rw [T₁.g0_eq_liftTPoly]; exact T₁.not_isSuspicious_liftTPoly _

end Suspicious

section SospechosoExample

private lemma t_sub_delta0_ne_zero_2 :
    (X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2) : MvPolynomial (TowerVar 2) ℂ) ≠ 0 :=
  fun h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (1 : ℂ) fun _ ↦ 0)) h0

private lemma degreeOf_delta_t_sub_delta0_2 (j : Fin 2) :
    (X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2) : MvPolynomial (TowerVar 2) ℂ).degreeOf
        (.delta j) ≤ if j = 0 then 1 else 0 := by
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le _ _ _).trans
    (max_le (by rw [degreeOf_X_of_ne (by simp)]; exact Nat.zero_le _) ?_)
  rw [degreeOf_neg]
  by_cases hj : j = 0
  · subst hj; simp [degreeOf_X_self]
  · simp only [hj, ↓reduceIte, degreeOf_X_of_ne (fun h ↦ hj (TowerVar.delta.inj h)), le_refl]

/-- Radical tower for Example `\label{ej:sospechoso}`: `e = ![2, 2]`, `g₀ = t² - 1`,
`g₁ = t - Δ₀`. -/
@[expose]
noncomputable def sospechosoTower : RadicalTower 2 :=
  RadicalTower.mk ![2, 2]
    ![X (.t : TowerVar 2) ^ 2 - 1, X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2)]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by
      fin_cases i
      · exact fun h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) fun _ ↦ 0)) h0
      · exact t_sub_delta0_ne_zero_2)
    (fun i j hij ↦ by
      fin_cases i
      · change (X (.t : TowerVar 2) ^ 2 - 1 : MvPolynomial (TowerVar 2) ℂ).degreeOf (.delta j) = 0
        rw [show (X (.t : TowerVar 2) ^ 2 - 1 : MvPolynomial (TowerVar 2) ℂ) =
          liftTPoly 2 (Polynomial.X ^ 2 - 1) by simp, degreeOf_delta_liftTPoly]
      · fin_cases j
        · exact absurd hij (by decide)
        · exact Nat.eq_zero_of_le_zero (by simpa using degreeOf_delta_t_sub_delta0_2 1))
    (fun i j hij ↦ by
      fin_cases i
      · exact absurd hij (by fin_cases j <;> decide)
      · fin_cases j
        · exact lt_of_le_of_lt (by simpa using degreeOf_delta_t_sub_delta0_2 0) (by norm_num)
        · exact absurd hij (by decide))

/-- Polynomial `f(t, Δ₁, Δ₂) = Δ₁ Δ₂ + 3` from Example `\label{ej:sospechoso}` (L674). -/
@[expose]
noncomputable def sospechosoF : MvPolynomial (TowerVar 2) ℂ :=
  X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) + 3

theorem sospechosoF_def :
    sospechosoF = X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) + 3 := rfl

private lemma sospechosoTower_deg_delta0 :
    sospechosoTower.towerDeg (X (.delta 0 : TowerVar 2)) = 1 := by
  have hg0 : sospechosoTower.g 0 = liftTPoly 2 (Polynomial.X ^ 2 - 1) := by
    change X (.t : TowerVar 2) ^ 2 - 1 = _; simp
  have hp_ne : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  rw [sospechosoTower.towerDeg_X_delta 0, hg0, sospechosoTower.towerDeg_liftTPoly hp_ne,
    show (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 by compute_degree!,
    show sospechosoTower.e 0 = 2 from rfl]; norm_num

private lemma sospechosoTower_g1_eq_and_topComp_ne_zero :
    sospechosoTower.towerDeg (X (.t : TowerVar 2)) =
      sospechosoTower.towerDeg (-X (.delta 0 : TowerVar 2)) ∧
    sospechosoTower.topComp (X (.t : TowerVar 2)) +
      sospechosoTower.topComp (-X (.delta 0 : TowerVar 2)) ≠ 0 :=
  ⟨by rw [sospechosoTower.towerDeg_X_t, sospechosoTower.towerDeg_neg, sospechosoTower_deg_delta0],
   by rw [sospechosoTower.topComp_X, sospechosoTower.topComp_neg, sospechosoTower.topComp_X,
        ← sub_eq_add_neg]; exact t_sub_delta0_ne_zero_2⟩

private lemma sospechosoTower_topComp_g1 :
    sospechosoTower.topComp (sospechosoTower.g 1) =
      X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2) := by
  obtain ⟨hdeg, hne⟩ := sospechosoTower_g1_eq_and_topComp_ne_zero
  rw [show sospechosoTower.g 1 = X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2) from rfl,
    sub_eq_add_neg, sospechosoTower.topComp_add_of_eq hdeg hne, sospechosoTower.topComp_X,
    sospechosoTower.topComp_neg, sospechosoTower.topComp_X]

private lemma sospechosoTower_deg_delta1 :
    sospechosoTower.towerDeg (X (.delta 1 : TowerVar 2)) = 1 / 2 := by
  obtain ⟨hdeg, hne⟩ := sospechosoTower_g1_eq_and_topComp_ne_zero
  rw [sospechosoTower.towerDeg_X_delta 1, ← sospechosoTower.towerDeg_topComp (sospechosoTower.g 1),
    sospechosoTower_topComp_g1, sub_eq_add_neg, sospechosoTower.towerDeg_add_of_eq hdeg hne,
    sospechosoTower.towerDeg_X_t, show sospechosoTower.e 1 = 2 from rfl]
  norm_num

private lemma sospechosoF_deg_prod :
    sospechosoTower.towerDeg (X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2)) = 3 / 2 := by
  rw [sospechosoTower.towerDeg_mul (X_ne_zero _) (X_ne_zero _), sospechosoTower_deg_delta0,
    sospechosoTower_deg_delta1]; norm_num

private lemma sospechosoF_deg_three :
    sospechosoTower.towerDeg (3 : MvPolynomial (TowerVar 2) ℂ) = 0 := by
  rw [(map_ofNat C 3).symm, sospechosoTower.towerDeg_C (by norm_num)]

/-- Example `\label{ej:sospechoso}`: `deg(Δ₁ Δ₂ + 3) = 3/2`. -/
theorem sospechosoF_towerDeg : sospechosoTower.towerDeg sospechosoF = 3 / 2 := by
  rw [sospechosoF_def, sospechosoTower.towerDeg_add_of_gt
    (by rw [sospechosoF_deg_prod, sospechosoF_deg_three]; norm_num), sospechosoF_deg_prod]

/-- Example `\label{ej:sospechoso}`: `Δ₁ Δ₂ + 3` is suspicious because `g₁ = t - Δ₀` is
suspicious and `Δ₁` appears in the leading term `Δ₀ Δ₁`. -/
theorem sospechosoF_isSuspicious : sospechosoTower.IsSuspicious sospechosoF := by
  rw [sospechosoTower.isSuspicious_iff]
  refine Or.inr ⟨1, ?_, (sospechosoTower.isSuspicious_iff _).mpr (Or.inl ?_)⟩
  · rw [sospechosoF_def, sospechosoTower.topComp_add_of_gt
      (by rw [sospechosoF_deg_prod, sospechosoF_deg_three]; norm_num),
      sospechosoTower.topComp_mul, sospechosoTower.topComp_X, sospechosoTower.topComp_X]
    have hmem : Finsupp.single (.delta 0 : TowerVar 2) 1 +
        Finsupp.single (.delta 1 : TowerVar 2) 1 ∈
        (X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) :
          MvPolynomial (TowerVar 2) ℂ).support := by
      classical
      rw [X, X, monomial_mul_monomial, mul_one, support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    have hge := le_degreeOf_of_mem_support (.delta 1 : TowerVar 2) hmem
    have h0 : (Finsupp.single (.delta 0 : TowerVar 2) 1) (.delta 1) = 0 :=
      Finsupp.single_eq_of_ne (fun h ↦ absurd (TowerVar.delta.inj h.symm) (by decide))
    simp only [Finsupp.add_apply, h0, Finsupp.single_eq_same, zero_add] at hge; omega
  · rw [sospechosoTower_topComp_g1]
    set p : MvPolynomial (TowerVar 2) ℂ := X (.t : TowerVar 2) - X (.delta 0 : TowerVar 2)
    have hne_td : Finsupp.single (.t : TowerVar 2) 1 ≠
        Finsupp.single (.delta 0 : TowerVar 2) 1 := fun h ↦ by
      have := congrArg (fun g : TowerVar 2 →₀ ℕ ↦ g .t) h; simp at this
    have hmem_t : Finsupp.single (.t : TowerVar 2) 1 ∈ p.support := by
      rw [mem_support_iff, coeff_sub, X, X, coeff_monomial, coeff_monomial, ite_eq_left rfl,
        ite_eq_right hne_td.symm, sub_zero]; exact one_ne_zero
    have hmem_d : Finsupp.single (.delta 0 : TowerVar 2) 1 ∈ p.support := by
      rw [mem_support_iff, coeff_sub, X, X, coeff_monomial, coeff_monomial, ite_eq_left rfl,
        ite_eq_right hne_td, zero_sub]; norm_num
    exact (Finset.card_pair hne_td).symm.trans_le (Finset.card_le_card fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact hmem_t
      · rw [Finset.mem_singleton.mp hd']; exact hmem_d)

/-- Example `\label{ej:sospechoso}`: `deg(Δ₁ Δ₂ + 3 + t²) = 2`. -/
theorem sospechosoF_add_t_sq_towerDeg :
    sospechosoTower.towerDeg (sospechosoF + X (.t : TowerVar 2) ^ 2) = 2 := by
  have htsq : sospechosoTower.towerDeg (X (.t : TowerVar 2) ^ 2) = 2 := by
    rw [sospechosoTower.towerDeg_pow (X_ne_zero _) 2, sospechosoTower.towerDeg_X_t]; norm_num
  rw [sospechosoTower.towerDeg_add_of_lt (by rw [sospechosoF_towerDeg, htsq]; norm_num), htsq]

/-- Example `\label{ej:sospechoso}`: `Δ₁ Δ₂ + 3 + t²` is not suspicious because its highest-degree
homogeneous component is the single monomial `t²`. -/
theorem sospechosoF_add_t_sq_not_isSuspicious :
    ¬ sospechosoTower.IsSuspicious (sospechosoF + X (.t : TowerVar 2) ^ 2) := by
  have htsq : sospechosoTower.towerDeg (X (.t : TowerVar 2) ^ 2) = 2 := by
    rw [sospechosoTower.towerDeg_pow (X_ne_zero _) 2, sospechosoTower.towerDeg_X_t]; norm_num
  rw [sospechosoTower.not_isSuspicious_iff_exists_monomial]
  refine ⟨Finsupp.single (.t : TowerVar 2) 2, 1, ?_, fun _ _ ↦ by simp⟩
  rw [sospechosoTower.topComp_add_of_lt (by rw [sospechosoF_towerDeg, htsq]; norm_num),
    sospechosoTower.topComp_pow, sospechosoTower.topComp_X, X_pow_eq_monomial]

end SospechosoExample

/-! ### 4. Theorem `\label{thm-sus-guilty}`: non-suspicious implies non-guilty -/

section NotSuspiciousNotGuilty

variable {m : ℕ} (T : RadicalTower m)

private lemma conjVar_monomial (k : Fin m) (j : ℕ) (d : TowerVar m →₀ ℕ) (a : ℂ) :
    T.conjVar k j (monomial d a) = monomial d (a * (rootOfUnity (T.e k) ^ j) ^ d (.delta k)) := by
  ext e; rw [T.coeff_conjVar, coeff_monomial, coeff_monomial]
  split_ifs with hde
  · subst hde; rfl
  · simp

private lemma conjProd_monomial (k : Fin m) (d : TowerVar m →₀ ℕ) (a : ℂ) :
    T.conjProd k (monomial d a) =
      monomial (T.e k • d)
        (a ^ T.e k * (∏ j ∈ Finset.Icc 1 (T.e k), rootOfUnity (T.e k) ^ j) ^ d (.delta k)) := by
  rw [T.conjProd_def]
  have hprod_mon : ∀ s : Finset ℕ, ∀ c : ℕ → ℂ,
      ∏ j ∈ s, (monomial d (c j) : MvPolynomial (TowerVar m) ℂ) =
        monomial (s.card • d) (∏ j ∈ s, c j) := fun s c ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert j s hjs ih =>
      rw [Finset.prod_insert hjs, ih, monomial_mul_monomial, Finset.card_insert_of_notMem hjs,
        Finset.prod_insert hjs, add_smul, one_smul, add_comm]
  simp_rw [T.conjVar_monomial]
  rw [hprod_mon, Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_pow]

private lemma monomial_pow_eq {σ : Type*} (d : σ →₀ ℕ) (a : ℂ) (n : ℕ) :
    (monomial d a : MvPolynomial σ ℂ) ^ n = monomial (n • d) (a ^ n) := by
  induction n with
  | zero => simp [monomial_zero']
  | succ n ih => rw [pow_succ, ih, monomial_mul_monomial, pow_succ, add_smul, one_smul]

private lemma not_isSuspicious_remStep_conjProd_step (k : Fin m)
    {h : MvPolynomial (TowerVar m) ℂ} (hh : ¬ T.IsSuspicious h) (hh0 : h ≠ 0) :
    ¬ T.IsSuspicious (T.remStep k (T.conjProd k h)) ∧
      T.remStep k (T.conjProd k h) ≠ 0 ∧
      T.towerDeg (T.remStep k (T.conjProd k h)) = (T.e k : ℝ) * T.towerDeg h := by
  obtain ⟨d, a, htop_h, hvars_h⟩ := (T.not_isSuspicious_iff_exists_monomial h).mp hh
  have ha0 : a ≠ 0 := fun h0 ↦
    (T.topComp_eq_zero_iff h).not.mpr hh0 (by rw [htop_h, h0, monomial_zero])
  set F := T.conjProd k h
  have hF0 : F ≠ 0 := (T.conjProd_eq_zero_iff k h).not.mpr hh0
  have hdegF : T.towerDeg F = (T.e k : ℝ) * T.towerDeg h := T.towerDeg_conjProd k hh0
  set c : ℂ := a ^ T.e k * (∏ j ∈ Finset.Icc 1 (T.e k), rootOfUnity (T.e k) ^ j) ^ d (.delta k)
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0)
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (rootOfUnity_ne_zero _)))
  have htop_F : T.topComp F = monomial (T.e k • d) c := by
    rw [show F = T.conjProd k h from rfl, T.topComp_conjProd, htop_h, T.conjProd_monomial]
  have hdvd_top : ∀ e ∈ (T.topComp F).support, T.e k ∣ e (.delta k) := fun e he ↦ by
    classical
    rw [htop_F, support_monomial, ite_eq_right hc0, Finset.mem_singleton] at he
    rw [he, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _
  have hrem_top : T.remStep k (T.topComp F) =
      monomial ((T.e k • d).erase (.delta k)) c * (T.g k) ^ (d (.delta k)) := by
    classical
    rw [T.remStep_eq_subst_of_dvd k hdvd_top, htop_F, support_monomial, ite_eq_right hc0,
      Finset.sum_singleton, coeff_monomial, ite_eq_left rfl, Finsupp.smul_apply, smul_eq_mul,
      Nat.mul_div_cancel_left _ (T.e_pos k)]
  set B := T.remStep k (T.topComp F)
  have hdegB : T.towerDeg B = T.towerDeg F := by
    rw [hrem_top, T.towerDeg_mul (mt monomial_eq_zero.mp hc0) (pow_ne_zero _ (T.g_ne_zero k)),
      T.towerDeg_monomial _ hc0, T.towerDeg_pow (T.g_ne_zero k)]
    have hdecomp : (T.e k • d).erase (.delta k) +
        Finsupp.single (.delta k : TowerVar m) (T.e k * d (.delta k)) = T.e k • d :=
      Finsupp.ext fun v ↦ by by_cases hv : v = .delta k <;> simp [hv]
    have hwt_add : Finsupp.weight T.towerWeight ((T.e k • d).erase (.delta k)) +
        (d (.delta k) : ℝ) * T.towerDeg (T.g k) = Finsupp.weight T.towerWeight (T.e k • d) := by
      have heR : (T.e k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (T.e_pos k).ne'
      have hsingle : Finsupp.weight T.towerWeight
          (Finsupp.single (.delta k : TowerVar m) (T.e k * d (.delta k))) =
          (d (.delta k) : ℝ) * T.towerDeg (T.g k) := by
        rw [Finsupp.weight_single, nsmul_eq_mul, T.towerWeight_delta k, ← T.towerDeg_def]
        push_cast; field_simp [heR]
      rw [← hsingle, ← map_add, hdecomp]
    rw [hwt_add, ← T.towerDeg_monomial (T.e k • d) hc0, ← htop_F, T.towerDeg_topComp]
  have hrem_low : T.towerDeg (T.remStep k (F - T.topComp F)) < T.towerDeg B :=
    hdegB ▸ (T.towerDeg_remStep_le k _).trans_lt (towerDeg_sub_topComp_lt T hF0)
  have hF_split : T.remStep k F = B + T.remStep k (F - T.topComp F) := by
    conv_lhs => rw [(add_sub_cancel (T.topComp F) F).symm, T.remStep_add]
  have hdeg_out : T.towerDeg (T.remStep k F) = (T.e k : ℝ) * T.towerDeg h := by
    rw [hF_split, T.towerDeg_add_of_gt hrem_low, hdegB, hdegF]
  have hne_out : T.remStep k F ≠ 0 := fun h0 ↦ by
    rw [h0, T.towerDeg_zero] at hdeg_out
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (T.e k)) (T.towerDeg_nonneg hh0)]
  have htop_out : T.topComp (T.remStep k F) =
      monomial ((T.e k • d).erase (.delta k)) c * (T.topComp (T.g k)) ^ (d (.delta k)) := by
    rw [hF_split, T.topComp_add_of_gt hrem_low, hrem_top, T.topComp_mul, T.topComp_monomial,
      T.topComp_pow]
  have herase_zero (i : Fin m) (hi : T.IsSuspicious (T.g i)) :
      ((T.e k • d).erase (.delta k)) (.delta i) = 0 := by
    by_cases hik : i = k
    · subst hik; simp
    · rw [Finsupp.erase_ne (fun heq ↦ hik (TowerVar.delta.inj heq)), Finsupp.smul_apply,
        smul_eq_mul, hvars_h i hi, mul_zero]
  refine ⟨(T.not_isSuspicious_iff_exists_monomial _).mpr ?_, hne_out, hdeg_out⟩
  by_cases hgk : T.IsSuspicious (T.g k)
  · exact ⟨(T.e k • d).erase (.delta k), c, by rw [htop_out, hvars_h k hgk, pow_zero, mul_one],
      herase_zero⟩
  · obtain ⟨dg, ag, htop_g, hvars_g⟩ := (T.not_isSuspicious_iff_exists_monomial (T.g k)).mp hgk
    exact ⟨(T.e k • d).erase (.delta k) + d (.delta k) • dg, c * ag ^ d (.delta k),
      by rw [htop_out, htop_g, monomial_pow_eq, monomial_mul_monomial], fun i hi ↦ by
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hvars_g i hi, mul_zero, add_zero,
          herase_zero i hi]⟩

private lemma normRemStage_desc_induction {P : ∀ k : ℕ, k ≤ m → Prop}
    (hbase : P m le_rfl) (hstep : ∀ k (hk : k < m), P (k + 1) hk → P k hk.le) :
    ∀ k (hk : k ≤ m), P k hk := by
  suffices h : ∀ d (hd : d ≤ m), P (m - d) (Nat.sub_le m d) from fun k hk ↦ by
    simpa [Nat.sub_sub_self hk] using h (m - k) (Nat.sub_le m k)
  intro d; induction d with
  | zero => intro _; simpa using hbase
  | succ d ih =>
    intro hd
    have hlt : m - (d + 1) < m := by omega
    have hsucc : m - (d + 1) + 1 = m - d := by omega
    exact hstep (m - (d + 1)) hlt (by simpa [hsucc] using ih (Nat.le_of_succ_le hd))

/-- Descending induction for Theorem `\label{thm-sus-guilty}` (L695–721): if `f` is not suspicious,
then every normalized-remainder stage `T.normRemStage k hk f` is not suspicious, and when `f ≠ 0`
it is nonzero with exact weighted degree `T.tailEProd k * T.towerDeg f`. -/
theorem not_isSuspicious_normRemStage_and_towerDeg {f : MvPolynomial (TowerVar m) ℂ}
    (hf : ¬ T.IsSuspicious f) (k : ℕ) (hk : k ≤ m) :
    ¬ T.IsSuspicious (T.normRemStage k hk f) ∧
      (f ≠ 0 → T.normRemStage k hk f ≠ 0 ∧
        T.towerDeg (T.normRemStage k hk f) = (T.tailEProd k : ℝ) * T.towerDeg f) := by
  induction k, hk using normRemStage_desc_induction with
  | hbase => exact ⟨by simpa using hf, fun hf0 ↦ by simp [hf0]⟩
  | hstep k hk ih =>
    rw [T.normRemStage_step hk]
    by_cases hf0 : f = 0
    · subst hf0; rw [T.normRemStage_zero, T.conjProd_zero, T.remStep_zero]
      exact ⟨T.not_isSuspicious_zero, fun h ↦ absurd rfl h⟩
    · obtain ⟨hfk1_ne, hfk1_deg⟩ := ih.2 hf0
      obtain ⟨hns, hne, hdeg⟩ := T.not_isSuspicious_remStep_conjProd_step ⟨k, hk⟩ ih.1 hfk1_ne
      exact ⟨hns, fun _ ↦ ⟨hne, by rw [hdeg, hfk1_deg, ← mul_assoc, ← Nat.cast_mul,
        ← T.tailEProd_step hk]⟩⟩

/-- **Theorem `\label{thm-sus-guilty}`**: if a polynomial `f ∈ ℂ[t, Δ]` is not suspicious, then it
is not guilty. -/
theorem not_isGuilty_of_not_isSuspicious {f : MvPolynomial (TowerVar m) ℂ}
    (hf : ¬ T.IsSuspicious f) : ¬ T.IsGuilty f := by
  by_cases hf0 : f = 0
  · subst hf0; exact T.not_isGuilty_zero
  · have hdeg := ((T.not_isSuspicious_normRemStage_and_towerDeg hf 0 (Nat.zero_le m)).2 hf0).2
    rw [← T.liftTPoly_normRem, T.tailEProd_zero] at hdeg
    rw [T.isGuilty_def, hdeg]; exact lt_irrefl _

end NotSuspiciousNotGuilty

end RadicalTower

end

end Papers.arxiv_2303_00368
