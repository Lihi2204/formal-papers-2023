module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.TitchmarshRoots

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Cartwright–McMullen Theorem on $L^p[a, b]$

Formalizes Theorem 2.1 (`\label{TheoO}`) of Daniel Cao Labora, *"An extension of the
Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case"*,
`arXiv:2309.07148v1`, following the two-step proof architecture of Section 2:

1. **Polynomial span & $L^1[a, b]$ density**: shifted monomials $(t - a)^k = k! \, g_{a, k + 1}(t)$
   map under $C_a$ to multiples of $(I_{a^+}^1)^{k+1}$; by Taylor shifting at $a$ and Weierstrass'
   approximation theorem, polynomials are norm-dense in $L^1[a, b]$, so any operator commuting with
   $I_{a^+}^1$ commutes with $C_a(g)$ for every $g \in L^1[a, b]$.
2. **Convolution-operator reduction**: for $h_\alpha := J(\alpha)(1) \in L^1[a, b]$,
   $I_{a^+}^1 \circ J(\alpha) = C_a(h_\alpha)$ on $L^p[a, b]$ ($1 \le p \le \infty$).
3. **Rational uniqueness & continuous extension**: applying $m$-th root uniqueness
   (`eq_or_eq_neg_of_intervalConvPow_eq`) and injectivity of $I_{a^+}^1$ gives
   $J(1/m) = \pm I_{a^+}^{1/m}$, squaring via $J(r) = J(r/2) \circ J(r/2)$ removes the sign for
   every $r \in \mathbb{Q}^+$, and continuity on $(0, \infty)$ gives $J(\alpha) = I_{a^+}^\alpha$.

## Main declarations

* `Papers.«arxiv-2309.07148».polyToLp`,
  `Papers.«arxiv-2309.07148».coeFn_polyToLp`,
  `Papers.«arxiv-2309.07148».exists_polyToLp_norm_sub_lt`
* `Papers.«arxiv-2309.07148».commute_intervalConvCLM_of_commute_riemannLiouville_one`,
  `Papers.«arxiv-2309.07148».cartwright_mcmullen_unique`,
  `Papers.«arxiv-2309.07148».existsUnique_cartwright_mcmullen`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 2):
  * Theorem 2.1 (`\label{TheoO}`, ll. 151–165): `cartwright_mcmullen_unique`,
    `existsUnique_cartwright_mcmullen`.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Interval Topology

/-! ### Polynomial Embedding and $L^1[a, b]$ Density -/

section PolynomialDensity

private lemma memLp_polynomial_eval (p : ℝ≥0∞) (a b : ℝ) (P : ℝ[X]) :
    MemLp (fun t ↦ P.eval t) p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ P.eval t) (s := Icc a b) P.continuous.continuousOn
  exact (memLp_const C).mono' P.continuous.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- Canonical embedding of a real polynomial $P \in \mathbb{R}[X]$ into $L^p[a, b]$. -/
noncomputable def polyToLp (p : ℝ≥0∞) (a b : ℝ) (P : ℝ[X]) :
    Lp ℝ p (volume.restrict (Icc a b)) :=
  (memLp_polynomial_eval p a b P).toLp (fun t ↦ P.eval t)

/-- Almost-everywhere evaluation formula for `polyToLp` on $[a, b]$. -/
theorem coeFn_polyToLp (p : ℝ≥0∞) (a b : ℝ) (P : ℝ[X]) :
    (polyToLp p a b P : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] fun t ↦ P.eval t :=
  (memLp_polynomial_eval p a b P).coeFn_toLp

private noncomputable def polyToLpLM (p : ℝ≥0∞) (a b : ℝ) :
    ℝ[X] →ₗ[ℝ] Lp ℝ p (volume.restrict (Icc a b)) where
  toFun := polyToLp p a b
  map_add' P Q := by
    refine Lp.ext ?_
    filter_upwards [coeFn_polyToLp p a b (P + Q), Lp.coeFn_add (polyToLp p a b P)
      (polyToLp p a b Q), coeFn_polyToLp p a b P, coeFn_polyToLp p a b Q] with t hPQ hadd hP hQ
    rw [hPQ, eval_add, hadd, Pi.add_apply, hP, hQ]
  map_smul' c P := by
    refine Lp.ext ?_
    filter_upwards [coeFn_polyToLp p a b (c • P), Lp.coeFn_smul c (polyToLp p a b P),
      coeFn_polyToLp p a b P] with t hcP hsmul hP
    rw [RingHom.id_apply, hcP, eval_smul, smul_eq_mul, hsmul, Pi.smul_apply, smul_eq_mul, hP]

private lemma polyToLp_X_sub_pow (a b : ℝ) (k : ℕ) :
    polyToLp 1 a b ((X - C a) ^ k) =
      (k.factorial : ℝ) • riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_polyToLp 1 a b ((X - C a) ^ k),
    Lp.coeFn_smul (k.factorial : ℝ)
      (riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ))),
    coeFn_riemannLiouvilleKernelL1 a b (by positivity : 0 < (k + 1 : ℝ))] with t ht hsmul hk
  rw [ht, eval_pow, eval_sub, eval_X, eval_C, hsmul, Pi.smul_apply, smul_eq_mul, hk,
    riemannLiouvilleKernel_apply, show (k + 1 : ℝ) - 1 = (k : ℝ) by ring, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial k]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

private lemma riemannLiouvilleLpCLM_nat_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (k : ℕ) :
    riemannLiouvilleLpCLM p a b (k + 1 : ℝ) = (riemannLiouvilleLpCLM p a b 1) ^ (k + 1) := by
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = 1 + (k + 1 : ℝ) by push_cast; ring,
      riemannLiouvilleLpCLM_add p a b zero_lt_one (by positivity), pow_succ',
      ContinuousLinearMap.mul_def, ← ih]

private lemma intervalConvCLM_polyToLp_X_sub_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) (k : ℕ) :
    intervalConvCLM p a b (polyToLp 1 a b ((X - C a) ^ k)) =
      (k.factorial : ℝ) • (riemannLiouvilleLpCLM p a b 1) ^ (k + 1) := by
  rw [polyToLp_X_sub_pow a b k, map_smul,
    intervalConvCLM_riemannLiouvilleKernelL1 p a b (by positivity : 0 < (k + 1 : ℝ)),
    riemannLiouvilleLpCLM_nat_succ]

private lemma polynomial_eq_sum_X_sub (a : ℝ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], P = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • (X - C a) ^ k := by
  let Q := P.comp (X + C a)
  refine ⟨Q, ?_⟩
  have hcomp : Q.comp (X - C a) = P := by
    dsimp only [Q]; rw [Polynomial.comp_assoc]; simp
  conv_lhs => rw [← hcomp]
  nth_rw 1 [Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self Q.natDegree)]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmon : (monomial k (Q.coeff k)).comp (X - C a) = C (Q.coeff k) * (X - C a) ^ k := by
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
  rw [hmon, Algebra.smul_def, Polynomial.algebraMap_eq]

/-- Density of polynomial functions in $L^1[a, b]$ via `Integrable.exists_hasCompactSupport` and
Weierstrass' approximation theorem on $[a, b]$. -/
theorem exists_polyToLp_norm_sub_lt (a b : ℝ) (g : Lp ℝ 1 (volume.restrict (Icc a b)))
    {ε : ℝ} (hε : 0 < ε) : ∃ P : ℝ[X], ‖g - polyToLp 1 a b P‖ < ε := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨0, ?_⟩
    have hmeas0 : (volume.restrict (Icc a b) : Measure ℝ) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    have hz : g - polyToLp 1 a b 0 = 0 := Lp.ext (eventuallyEq_of_measure_eq_zero hmeas0 _ _)
    simpa [hz]
  · let gInd : ℝ → ℝ := (Icc a b).indicator (g : ℝ → ℝ)
    have hg_int : Integrable gInd volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (show IntegrableOn (g : ℝ → ℝ) (Icc a b) volume from (Lp.memLp g).integrable Fact.out)
    obtain ⟨φ, _, hφ_bound, hφ_cont, hφ_int⟩ :=
      hg_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 3)
    let δ : ℝ := ε / (3 * (b - a))
    have hδ : 0 < δ := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b φ hφ_cont.continuousOn δ hδ
    refine ⟨P, ?_⟩
    have h_step1 : ∫ t in Icc a b, ‖(g : ℝ → ℝ) t - φ t‖ ≤ ε / 3 := by
      have hcongr : ∫ t in Icc a b, ‖(g : ℝ → ℝ) t - φ t‖ = ∫ t in Icc a b, ‖gInd t - φ t‖ :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
          simp only [gInd, indicator_of_mem ht]
      rw [hcongr]
      exact (setIntegral_le_integral (hg_int.sub hφ_int).norm
        (.of_forall fun _ ↦ norm_nonneg _)).trans hφ_bound
    have h_step2 : ∫ t in Icc a b, ‖φ t - P.eval t‖ ≤ ε / 3 := by
      refine (setIntegral_mono_on
        (hφ_cont.continuousOn.sub P.continuous.continuousOn).norm.integrableOn_Icc
        (integrableOn_const (C := δ) (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun t ht ↦ ?_).trans_eq ?_
      · dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hP t ht).le
      · simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), δ]
        field_simp [(sub_pos.mpr hab).ne']
    have h_tri : ∫ t in Icc a b, ‖(g : ℝ → ℝ) t - P.eval t‖ ≤
        (∫ t in Icc a b, ‖(g : ℝ → ℝ) t - φ t‖) + ∫ t in Icc a b, ‖φ t - P.eval t‖ := by
      have hi1 : IntegrableOn (fun t ↦ ‖(g : ℝ → ℝ) t - φ t‖) (Icc a b) volume :=
        ((show IntegrableOn (g : ℝ → ℝ) (Icc a b) volume from
          (Lp.memLp g).integrable Fact.out).sub hφ_int.integrableOn).norm
      have hi2 : IntegrableOn (fun t ↦ ‖φ t - P.eval t‖) (Icc a b) volume :=
        (hφ_cont.continuousOn.sub P.continuous.continuousOn).norm.integrableOn_Icc
      rw [← integral_add hi1 hi2]
      refine setIntegral_mono_on
        ((show IntegrableOn (g : ℝ → ℝ) (Icc a b) volume from
          (Lp.memLp g).integrable Fact.out).sub
          P.continuous.continuousOn.integrableOn_Icc).norm
        (hi1.add hi2) measurableSet_Icc fun t _ ↦ ?_
      exact norm_sub_le_norm_sub_add_norm_sub _ (φ t) _
    have hnorm : ‖g - polyToLp 1 a b P‖ = ∫ t in Icc a b, ‖(g : ℝ → ℝ) t - P.eval t‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (polyToLp 1 a b P), coeFn_polyToLp 1 a b P] with t ht1 ht2
      rw [ht1, Pi.sub_apply, ht2]
    rw [hnorm]
    linarith

end PolynomialDensity

/-! ### Commutation with $C_a(g)$ and Convolution Reduction -/

section ConvolutionReduction

private lemma commute_pow_of_commute {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T A : X →L[ℝ] X} (hTA : T.comp A = A.comp T) (n : ℕ) :
    T.comp (A ^ n) = (A ^ n).comp T := by
  induction n with
  | zero => simp [pow_zero, ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hTA,
      ContinuousLinearMap.comp_assoc, ih, ← ContinuousLinearMap.comp_assoc]

private lemma comp_sum_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    (s : Finset ι) (T : X →L[ℝ] X) (f : ι → X →L[ℝ] X) :
    T.comp (∑ k ∈ s, f k) = ∑ k ∈ s, T.comp (f k) := by
  ext x; simp

private lemma sum_comp_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    (s : Finset ι) (T : X →L[ℝ] X) (f : ι → X →L[ℝ] X) :
    (∑ k ∈ s, f k).comp T = ∑ k ∈ s, (f k).comp T := by
  ext x; simp

/-- Any bounded linear operator `T` on $L^p[a, b]$ ($1 \le p \le \infty$) commuting with
$I_{a^+}^1$ commutes with $C_a(g)$ for every $g \in L^1[a, b]$. -/
theorem commute_intervalConvCLM_of_commute_riemannLiouville_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ℝ) (T : Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (hT : T.comp (riemannLiouvilleLpCLM p a b 1) = (riemannLiouvilleLpCLM p a b 1).comp T)
    (g : Lp ℝ 1 (volume.restrict (Icc a b))) :
    T.comp (intervalConvCLM p a b g) = (intervalConvCLM p a b g).comp T := by
  have hpoly (P : ℝ[X]) : T.comp (intervalConvCLM p a b (polyToLp 1 a b P)) =
      (intervalConvCLM p a b (polyToLp 1 a b P)).comp T := by
    obtain ⟨Q, hQ⟩ := polynomial_eq_sum_X_sub a P
    rw [hQ]
    change T.comp (intervalConvCLM p a b (polyToLpLM 1 a b _)) =
      (intervalConvCLM p a b (polyToLpLM 1 a b _)).comp T
    simp only [map_sum, map_smul, comp_sum_eq, sum_comp_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    refine congrArg (Q.coeff k • ·) ?_
    change T.comp (intervalConvCLM p a b (polyToLp 1 a b ((X - C a) ^ k))) =
      (intervalConvCLM p a b (polyToLp 1 a b ((X - C a) ^ k))).comp T
    rw [intervalConvCLM_polyToLp_X_sub_pow, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, commute_pow_of_commute hT (k + 1)]
  by_contra hne
  let D := T.comp (intervalConvCLM p a b g) - (intervalConvCLM p a b g).comp T
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε : ℝ := ‖D‖ / (2 * (‖T‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨P, hP⟩ := exists_polyToLp_norm_sub_lt a b g hε
  have hdiff : D = T.comp (intervalConvCLM p a b (g - polyToLp 1 a b P)) -
      (intervalConvCLM p a b (g - polyToLp 1 a b P)).comp T := by
    simp only [D, map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    rw [hpoly P]
    abel
  have hle1 : ‖T.comp (intervalConvCLM p a b (g - polyToLp 1 a b P))‖ ≤
      ‖T‖ * ‖g - polyToLp 1 a b P‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_intervalConvCLM_apply_le p _) (norm_nonneg T))
  have hle2 : ‖(intervalConvCLM p a b (g - polyToLp 1 a b P)).comp T‖ ≤
      ‖g - polyToLp 1 a b P‖ * ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_intervalConvCLM_apply_le p _) (norm_nonneg T))
  have hbound : ‖D‖ ≤ 2 * (‖T‖ + 1) * ‖g - polyToLp 1 a b P‖ := by
    rw [hdiff]
    calc ‖T.comp (intervalConvCLM p a b (g - polyToLp 1 a b P)) -
            (intervalConvCLM p a b (g - polyToLp 1 a b P)).comp T‖
        ≤ ‖T.comp (intervalConvCLM p a b (g - polyToLp 1 a b P))‖ +
            ‖(intervalConvCLM p a b (g - polyToLp 1 a b P)).comp T‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖g - polyToLp 1 a b P‖ + ‖g - polyToLp 1 a b P‖ * ‖T‖ := add_le_add hle1 hle2
      _ ≤ 2 * (‖T‖ + 1) * ‖g - polyToLp 1 a b P‖ := by
          nlinarith [norm_nonneg (g - polyToLp 1 a b P)]
  have hlt : ‖D‖ < ‖D‖ :=
    hbound.trans_lt ((mul_lt_mul_of_pos_left hP (by positivity)).trans_eq (by
      dsimp only [ε]; field_simp [(by positivity : (2 * (‖T‖ + 1) : ℝ) ≠ 0)]))
  exact lt_irrefl _ hlt

private lemma intervalConvCLM_LpToL1CLM_comm (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (u v : Lp ℝ p (volume.restrict (Icc a b))) :
    intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) v =
      intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) v) u := by
  refine Lp.ext ?_
  have hu1 : (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      (u : ℝ → ℝ) :=
    EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL (Fact.out : 1 ≤ p) u)
  have hv1 : (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      (v : ℝ → ℝ) :=
    EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL (Fact.out : 1 ≤ p) v)
  have hc1 := intervalConv_congr_left_Icc (v : ℝ → ℝ) hu1
  have hc2 := intervalConv_congr_left_Icc (u : ℝ → ℝ) hv1
  filter_upwards [coeFn_intervalConvCLM (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) v,
    coeFn_intervalConvCLM (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) v) u,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht1 ht2 ht
  rw [ht1, ht2, hc1 ht, hc2 ht, intervalConv_eq_posConvolution ht.1,
    intervalConv_eq_posConvolution ht.1, posConvolution_mul_comm]

private lemma riemannLiouvilleLpCLM_one_eq_intervalConvCLM_const_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ℝ) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    riemannLiouvilleLpCLM p a b 1 f =
      intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f)
        (Lp.const p (volume.restrict (Icc a b)) 1) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_riemannLiouvilleLpCLM_one f,
    coeFn_intervalConvCLM_const_one p (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f),
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht1 ht2 ht
  rw [ht1, ht2]
  refine intervalIntegral.integral_congr_ae ?_
  have hsub : Ι a t ⊆ Icc a b := by
    rw [uIoc_of_le ht.1]
    intro s hs
    rw [mem_Ioc] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact ae_restrict_of_ae_restrict_of_subset hsub
    (EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL (Fact.out : 1 ≤ p) f)).symm

private lemma comp_riemannLiouville_one_eq_intervalConvCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (T : Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (hT : T.comp (riemannLiouvilleLpCLM p a b 1) = (riemannLiouvilleLpCLM p a b 1).comp T) :
    (riemannLiouvilleLpCLM p a b 1).comp T =
      intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p)
        (T (Lp.const p (volume.restrict (Icc a b)) 1))) := by
  let μ := volume.restrict (Icc a b)
  let oneLp := Lp.const p μ (1 : ℝ)
  ext1 f
  rw [← hT, ContinuousLinearMap.comp_apply, riemannLiouvilleLpCLM_one_eq_intervalConvCLM_const_one]
  have hcomm := commute_intervalConvCLM_of_commute_riemannLiouville_one p a b T hT
    (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f)
  calc T (intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f) oneLp)
      = (T.comp (intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f))) oneLp := rfl
    _ = ((intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f)).comp T) oneLp := by
          rw [hcomm]
    _ = intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f) (T oneLp) := rfl
    _ = intervalConvCLM p a b (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) (T oneLp)) f :=
        intervalConvCLM_LpToL1CLM_comm p a b f (T oneLp)

private lemma intervalConvCLM_eq_zero_of_apply_const_one {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (hab : a < b) {w : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hw : intervalConvCLM p a b w (Lp.const p (volume.restrict (Icc a b)) 1) = 0) : w = 0 := by
  let μ := volume.restrict (Icc a b)
  let W : ℝ → ℝ := fun t ↦ ∫ s in a..t, (w : ℝ → ℝ) s
  have hw_int : IntegrableOn (w : ℝ → ℝ) (Icc a b) volume := (Lp.memLp w).integrable Fact.out
  have hW_cont : ContinuousOn W (Icc a b) := by
    have hw_int' : IntegrableOn (w : ℝ → ℝ) [[a, b]] volume := by rwa [uIcc_of_le hab.le]
    simpa only [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval hw_int'
  have hW_ae : W =ᵐ[μ] 0 := by
    have h1 := coeFn_intervalConvCLM_const_one p w
    rw [hw] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ p μ)
  have hW_zero : ∀ t ∈ Ioo a b, W t = 0 := fun t ht ↦ by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp
      (hW_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) |W t| (abs_pos.mpr hne)
    have hpos : 0 < μ (Metric.ball t ε ∩ Ioo a b) := by
      rw [Measure.restrict_apply (Metric.isOpen_ball.inter isOpen_Ioo).measurableSet,
        inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Icc_self)]
      exact (Metric.isOpen_ball.inter isOpen_Ioo).measure_pos volume
        ⟨t, Metric.mem_ball_self hε, ht⟩
    have hfalse : ∀ᵐ x ∂μ.restrict (Metric.ball t ε ∩ Ioo a b), False := by
      filter_upwards [ae_restrict_of_ae hW_ae, ae_restrict_mem
        (Metric.isOpen_ball.inter isOpen_Ioo).measurableSet] with x hx1 hx2
      have hdist := hball hx2.1
      rw [Pi.zero_apply] at hx1
      rw [Real.dist_eq, hx1, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at hfalse
    exact hpos.ne' hfalse
  have hw_ii : IntervalIntegrable (w : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hw_int.mono_set Ioc_subset_Icc_self)
  have hderiv := hw_ii.ae_hasDerivAt_integral
  have hae_ioo : (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with x hx hx_mem
    have hdx := hx (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hx_mem) a
      (uIcc_of_le hab.le ▸ ⟨le_rfl, hab.le⟩)
    have hev : W =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with y hy; exact hW_zero y hy
    exact (hdx.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_ioo
  exact Lp.ext (hae_ioo.trans (Lp.coeFn_zero ℝ 1 μ).symm)

private lemma intervalConvCLM_inj_L1 (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) :
    Function.Injective (intervalConvCLM p a b) := by
  intro w₁ w₂ h
  rw [← sub_eq_zero]
  refine intervalConvCLM_eq_zero_of_apply_const_one (p := p) hab ?_
  rw [map_sub, sub_apply, sub_eq_zero]
  exact congrArg (fun T ↦ T (Lp.const p (volume.restrict (Icc a b)) 1)) h

end ConvolutionReduction

/-! ### Cartwright–McMullen Theorem on $L^p[a, b]$ (Theorem 2.1 / `\label{TheoO}`) -/

section MainTheorem

private lemma J_pow_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (J : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : (J α) ^ n = J ((n : ℝ) * α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ih (Nat.succ_pos k), hadd hα (by positivity)]
    congr 1; push_cast; ring

private lemma riemannLiouvilleLpCLM_pow_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (riemannLiouvilleLpCLM p a b α) ^ n = riemannLiouvilleLpCLM p a b ((n : ℝ) * α) :=
  J_pow_eq (riemannLiouvilleLpCLM p a b)
    (fun h1 h2 ↦ (riemannLiouvilleLpCLM_add p a b h1 h2).symm) hα hn

private lemma riemannLiouvilleKernelL1_not_ae_eq_zero {a b : ℝ} {α : ℝ} (hα : 0 < α)
    (δ : ℝ) (hδ : δ ∈ Ioc 0 (b - a)) :
    ¬ ((riemannLiouvilleKernelL1 a b hα : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0) := by
  intro hzero
  have hsub : Ioo a (a + δ) ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans (by linarith [hδ.2])⟩
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo a (a + δ)), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (coeFn_riemannLiouvilleKernelL1 a b hα),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hzero,
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht1 ht2 ht
    have hpos : 0 < riemannLiouvilleKernel a α t := by
      rw [riemannLiouvilleKernel_apply]
      exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) (Real.Gamma_pos_of_pos hα)
    exact hpos.ne' (ht1.symm.trans ht2)
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, add_sub_cancel_left] at hfalse
  exact (ENNReal.ofReal_pos.mpr hδ.1).ne' hfalse

private lemma unit_fraction_pm {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    (J : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (h1 : J 1 = riemannLiouvilleLpCLM p a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {m : ℕ} (hm : 1 ≤ m) :
    J (1 / (m : ℝ)) = riemannLiouvilleLpCLM p a b (1 / (m : ℝ)) ∨
      J (1 / (m : ℝ)) = -riemannLiouvilleLpCLM p a b (1 / (m : ℝ)) := by
  let μ := volume.restrict (Icc a b)
  let oneLp := Lp.const p μ (1 : ℝ)
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
  have hcomm : (J (1 / (m : ℝ))).comp (riemannLiouvilleLpCLM p a b 1) =
      (riemannLiouvilleLpCLM p a b 1).comp (J (1 / (m : ℝ))) := by
    rw [← h1, hadd hm_pos zero_lt_one, hadd zero_lt_one hm_pos, add_comm]
  let u : Lp ℝ 1 μ := Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) (J (1 / (m : ℝ)) oneLp)
  let v : Lp ℝ 1 μ := riemannLiouvilleKernelL1 a b hm1_pos
  have hCu : intervalConvCLM p a b u = (riemannLiouvilleLpCLM p a b 1).comp (J (1 / (m : ℝ))) :=
    (comp_riemannLiouville_one_eq_intervalConvCLM p a b (J (1 / (m : ℝ))) hcomm).symm
  have hCv : intervalConvCLM p a b v =
      (riemannLiouvilleLpCLM p a b 1).comp (riemannLiouvilleLpCLM p a b (1 / (m : ℝ))) := by
    rw [intervalConvCLM_riemannLiouvilleKernelL1 p a b hm1_pos,
      riemannLiouvilleLpCLM_add p a b zero_lt_one hm_pos]
  have h_pow_comm {A B : Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hAB : A.comp B = B.comp A) (n : ℕ) :
      (A.comp B) ^ n = (A ^ n).comp (B ^ n) := by
    induction n with
    | zero => simp [pow_zero, ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih]
      calc (A.comp B).comp ((A ^ n).comp (B ^ n))
          = A.comp ((B.comp (A ^ n)).comp (B ^ n)) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = A.comp (((A ^ n).comp B).comp (B ^ n)) := by
            rw [← commute_pow_of_commute hAB.symm n]
        _ = (A.comp (A ^ n)).comp (B.comp (B ^ n)) := by
            simp only [ContinuousLinearMap.comp_assoc]
  have hI1_comm : (riemannLiouvilleLpCLM p a b 1).comp (riemannLiouvilleLpCLM p a b (1 / (m : ℝ))) =
      (riemannLiouvilleLpCLM p a b (1 / (m : ℝ))).comp (riemannLiouvilleLpCLM p a b 1) := by
    rw [← riemannLiouvilleLpCLM_add p a b zero_lt_one hm_pos,
      ← riemannLiouvilleLpCLM_add p a b hm_pos zero_lt_one, add_comm]
  have hp_op : intervalConvCLM p a b (intervalConvPow a b u m) =
      intervalConvCLM p a b (intervalConvPow a b v m) := by
    rw [← intervalConvCLM_comp_pow p a b u hm, ← intervalConvCLM_comp_pow p a b v hm, hCu, hCv,
      h_pow_comm hcomm.symm m, h_pow_comm hI1_comm m, J_pow_eq J hadd hm_pos hm,
      riemannLiouvilleLpCLM_pow_eq p a b hm_pos hm,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), h1]
  have hp_L1 : intervalConvPow a b u m = intervalConvPow a b v m :=
    intervalConvCLM_inj_L1 p hab hp_op
  have huv := eq_or_eq_neg_of_intervalConvPow_eq hab hm
    (riemannLiouvilleKernelL1_not_ae_eq_zero hm1_pos) hp_L1
  rcases huv with huv_eq | hneg
  · left
    have hcomp : (riemannLiouvilleLpCLM p a b 1).comp (J (1 / (m : ℝ))) =
        (riemannLiouvilleLpCLM p a b 1).comp (riemannLiouvilleLpCLM p a b (1 / (m : ℝ))) := by
      rw [← hCu, huv_eq, ← hCv]
    ext1 f
    exact injective_riemannLiouvilleLpCLM p a b zero_lt_one (congrArg (· f) hcomp)
  · right
    have hcomp : (riemannLiouvilleLpCLM p a b 1).comp (J (1 / (m : ℝ))) =
        (riemannLiouvilleLpCLM p a b 1).comp (-riemannLiouvilleLpCLM p a b (1 / (m : ℝ))) := by
      rw [← hCu, hneg, map_neg, hCv, ContinuousLinearMap.comp_neg]
    ext1 f
    exact injective_riemannLiouvilleLpCLM p a b zero_lt_one (congrArg (· f) hcomp)

private lemma rat_pos_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b)
    (J : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (h1 : J 1 = riemannLiouvilleLpCLM p a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    {q : ℚ} (hq : 0 < q) : J q = riemannLiouvilleLpCLM p a b q := by
  let num : ℕ := q.num.natAbs
  let den : ℕ := q.den
  have hnum : 1 ≤ num := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hden : 1 ≤ den := q.pos
  have hq_eq : (q : ℝ) = ((num : ℝ) / (den : ℝ)) := by
    have hnum_z : (num : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    have hnum_eq : (num : ℝ) = (q.num : ℝ) := by exact_mod_cast hnum_z
    rw [hnum_eq, ← Rat.cast_def]
  have hhalf : (q : ℝ) / 2 = (num : ℝ) * (1 / ((2 * den : ℕ) : ℝ)) := by
    rw [hq_eq]; push_cast; ring
  have h2den : 1 ≤ 2 * den := by omega
  have hunit_pos : (0 : ℝ) < 1 / ((2 * den : ℕ) : ℝ) := by positivity
  have hpm := unit_fraction_pm hab J h1 hadd h2den
  have h_half_pm : J ((q : ℝ) / 2) = riemannLiouvilleLpCLM p a b ((q : ℝ) / 2) ∨
      J ((q : ℝ) / 2) = -riemannLiouvilleLpCLM p a b ((q : ℝ) / 2) := by
    rw [hhalf, ← J_pow_eq J hadd hunit_pos hnum,
      ← riemannLiouvilleLpCLM_pow_eq p a b hunit_pos hnum]
    rcases hpm with hpos | hneg
    · exact Or.inl (by rw [hpos])
    · rw [hneg, neg_pow]
      rcases neg_one_pow_eq_or (Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ]
          Lp ℝ p (volume.restrict (Icc a b))) num with hone | hmone
      · exact Or.inl (by rw [hone, one_mul])
      · exact Or.inr (by rw [hmone, neg_one_mul])
  have hq2 : (0 : ℝ) < (q : ℝ) / 2 := half_pos (Rat.cast_pos.mpr hq)
  rw [← add_halves (q : ℝ), ← hadd hq2 hq2, riemannLiouvilleLpCLM_add p a b hq2 hq2]
  rcases h_half_pm with hpos | hneg
  · rw [hpos]
  · rw [hneg]; ext1 f; simp

/-- **Cartwright–McMullen Theorem (real $L^p$ version)**:
for any $1 \le p \le \infty$ and $a, b \in \mathbb{R}$, if a family of operators
$J : \mathbb{R} \to \mathcal{B}(L^p[a, b])$ satisfies the interpolation property
$J(1) = I_{a^+}^1$, the semigroup Index Law $J(\alpha) \circ J(\beta) = J(\alpha + \beta)$ for
all $\alpha, \beta > 0$, and operator-norm continuity on $(0, \infty)$, then
$J(\alpha) = I_{a^+}^\alpha$ for every $\alpha > 0$. -/
theorem cartwright_mcmullen_unique (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    (J : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)))
    (h1 : J 1 = riemannLiouvilleLpCLM p a b 1)
    (hadd : ∀ {α β : ℝ}, 0 < α → 0 < β → (J α).comp (J β) = J (α + β))
    (hcont : ContinuousOn J (Ioi 0)) :
    ∀ {α : ℝ}, 0 < α → J α = riemannLiouvilleLpCLM p a b α := by
  intro α hα
  rcases le_or_gt b a with hba | hab
  · have hmeas0 : (volume.restrict (Icc a b) : Measure ℝ) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    ext1 f
    exact Lp.ext (eventuallyEq_of_measure_eq_zero hmeas0 _ _)
  · choose q hq using fun n : ℕ ↦
      exists_rat_btwn (show max (α / 2) (α - 1 / ((n : ℝ) + 1)) < α from
        max_lt (half_lt_self hα) (sub_lt_self α (by positivity)))
    have hq_pos : ∀ n : ℕ, 0 < (q n : ℝ) := fun n ↦
      lt_trans (lt_of_lt_of_le (half_pos hα) (le_max_left _ _)) (hq n).1
    have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 α) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (lt_of_le_of_lt (le_max_right _ _) (hq n).1).le) (fun n ↦ (hq n).2.le)
      have h0 : Tendsto (fun n : ℕ ↦ α - 1 / ((n : ℝ) + 1)) atTop (𝓝 (α - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0
    have hq_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Ioi 0] α) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tendsto
        (.of_forall fun n ↦ hq_pos n)
    have hTJ : Tendsto (fun n : ℕ ↦ J (q n)) atTop (𝓝 (J α)) :=
      (hcont α hα).tendsto.comp hq_within
    have hTI : Tendsto (fun n : ℕ ↦ riemannLiouvilleLpCLM p a b (q n)) atTop
        (𝓝 (riemannLiouvilleLpCLM p a b α)) :=
      ((continuousOn_riemannLiouvilleLpCLM p a b α hα).tendsto).comp hq_within
    have heq : (fun n : ℕ ↦ J (q n)) = fun n : ℕ ↦ riemannLiouvilleLpCLM p a b (q n) :=
      funext fun n ↦ rat_pos_eq hab J h1 hadd (Rat.cast_pos.mp (hq_pos n))
    exact tendsto_nhds_unique (heq ▸ hTJ) hTI

/-- Existence-and-uniqueness formulation of the real $L^p$ Cartwright–McMullen theorem over
$\mathbb{R}^+ = (0, \infty)$. -/
theorem existsUnique_cartwright_mcmullen (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    ∃! J : Ioi (0 : ℝ) →
        (Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b))),
      J ⟨1, zero_lt_one⟩ = riemannLiouvilleLpCLM p a b 1 ∧
        (∀ α β : Ioi (0 : ℝ), (J α).comp (J β) = J ⟨α.1 + β.1, add_pos α.2 β.2⟩) ∧
        Continuous J := by
  refine ⟨fun α ↦ riemannLiouvilleLpCLM p a b α.1,
    ⟨rfl, fun α β ↦ (riemannLiouvilleLpCLM_add p a b α.2 β.2).symm,
      continuous_riemannLiouvilleLpCLM p a b⟩, fun J ⟨hJ1, hJadd, hJcont⟩ ↦ ?_⟩
  classical
  let J_ext : ℝ → Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) :=
    fun α ↦ if h : 0 < α then J ⟨α, h⟩ else 0
  have h1' : J_ext 1 = riemannLiouvilleLpCLM p a b 1 := by
    dsimp [J_ext]; split_ifs with h
    · exact hJ1
    · exact False.elim (h zero_lt_one)
  have hadd' : ∀ {α β : ℝ}, 0 < α → 0 < β → (J_ext α).comp (J_ext β) = J_ext (α + β) :=
    fun {α β} hα hβ ↦ by
      dsimp [J_ext]; split_ifs <;> first | exact hJadd ⟨α, hα⟩ ⟨β, hβ⟩ | linarith
  have hcont' : ContinuousOn J_ext (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr <| by
      have hdom : (Ioi (0 : ℝ)).domRestrict J_ext = J := funext fun x ↦ by
        dsimp [Set.domRestrict, J_ext]
        split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      rw [hdom]
      exact hJcont
  ext1 ⟨α, hα⟩
  have hres := cartwright_mcmullen_unique p a b J_ext h1' (fun {α β} ↦ hadd') hcont' hα
  dsimp [J_ext] at hres
  split_ifs at hres with h
  · exact hres
  · exact False.elim (h hα)

end MainTheorem

end Papers.arxiv_2309_07148
