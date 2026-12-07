module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02899.Defs
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import PaperLib.Probability.LargeDeviations.Basic

import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Data.EReal.Operations

/-!
# Finite-Dimensional Essentially-Smooth Gärtner–Ellis Theorem

Formalization of the finite-dimensional Gärtner–Ellis large deviation principle for essentially
smooth cumulant generating functions, following Section 3.3 (`sec:Large deviations and weak
convergence`, `main.tex:911-975`) of `arXiv:2310.02899v2`.

All results are proved under standard Lean axioms.

## Main declarations

- Rate function & scaled CGF: `legendreRate`, `scaledLogMGF`, `cgf_zero_eq_zero`,
  `nonneg_fenchelConjugate_of_zero`, `coe_legendreRate`, `lowerSemicontinuous_legendreRate`,
  `isGoodRateFunction_legendreRate`.
- Exponential tightness & compact upper bound: `isExponentiallyTight_of_zero_mem_interior_cgf`,
  `limsup_isCompact_le_of_tendsto_cgf`.
- Lower bound & full LDP: `liminf_isOpen_ge_of_subdifferential_eq_singleton`,
  `liminf_isOpen_ge_of_isEssentiallySmooth`, `hasLDP_gartnerEllis`,
  `hasLDP_gartnerEllis_of_isRockafellarEssentiallySmooth`.
- Source discrepancy counterexamples: `legendreRate_literal_917_counterexample`,
  `cgf_zero_eq_zero_not_pos`, `legendre_type_literal_971_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `sec:Large deviations and weak convergence` (`main.tex:915-974`): canonical LDP structures
  (`TauCeti.Probability.IsGoodRateFunction`, `TauCeti.Probability.HasLDP`), Legendre transform
  (`legendreRate`, `isGoodRateFunction_legendreRate`), essential smoothness
  (`VariationalAnalysis.IsEssentiallySmooth`,
  `VariationalAnalysis.IsRockafellarEssentiallySmooth`), and the essentially-smooth
  Gärtner–Ellis theorem (`hasLDP_gartnerEllis`).

## Formalization Notes

- At `main.tex:917`, the definition of rate function wrote `I(x) < ∞` for all `x ∈ X` instead of
  allowing `I : X → [0, ∞]`; we use canonical `TauCeti.Probability.IsGoodRateFunction`, and
  `legendreRate_literal_917_counterexample` exhibits a good rate function taking `⊤`.
- At `main.tex:964`, the codomain of `Λ` was written `(0, ∞]` instead of `(-∞, ∞]`
  (`cgf_zero_eq_zero_not_pos` proves `Λ 0 ∉ Set.Ioi (0 : EReal)`), and at `main.tex:971`,
  Legendre-type functions were described as "strictly concave" instead of strictly convex
  (`legendre_type_literal_971_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_02899

/-! ### Rate Function and Scaled Cumulant Generating Function -/

section RateFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Legendre rate function `Λ*(x) = (sup_t (⟪t, x⟫ - Λ(t)))_+` valued in `ℝ≥0∞`. -/
noncomputable def legendreRate (Λ : H → EReal) (x : H) : ℝ≥0∞ :=
  (TauCeti.fenchelConjugate (innerₗ H) Λ x).toENNReal

/-- Definitional expansion of `legendreRate`. -/
theorem legendreRate_def (Λ : H → EReal) :
    legendreRate Λ = fun x ↦ (TauCeti.fenchelConjugate (innerₗ H) Λ x).toENNReal := by rfl

/-- Evaluation of `legendreRate` at a point `x`. -/
@[simp]
theorem legendreRate_apply (Λ : H → EReal) (x : H) :
    legendreRate Λ x = (TauCeti.fenchelConjugate (innerₗ H) Λ x).toENNReal := by rfl

/-- Scaled logarithmic moment generating function `ε_n log ∫ exp(⟪t, x⟫ / ε_n) dP_n`. -/
noncomputable def scaledLogMGF [MeasurableSpace H] (P : ℕ → Measure H) (ε : ℕ → ℝ≥0)
    (t : H) (n : ℕ) : EReal :=
  ((ε n : ℝ) : EReal) *
    ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n))

/-- Definitional expansion of `scaledLogMGF`. -/
theorem scaledLogMGF_def [MeasurableSpace H] (P : ℕ → Measure H) (ε : ℕ → ℝ≥0) (t : H) :
    scaledLogMGF P ε t = fun n ↦
      ((ε n : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n)) := by rfl

/-- Evaluation of `scaledLogMGF` at index `n`. -/
@[simp]
theorem scaledLogMGF_apply [MeasurableSpace H] (P : ℕ → Measure H) (ε : ℕ → ℝ≥0)
    (t : H) (n : ℕ) :
    scaledLogMGF P ε t n =
      ((ε n : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n)) := by rfl

/-- At `t = 0`, the scaled logarithmic MGF of a sequence of probability measures vanishes. -/
theorem scaledLogMGF_zero [MeasurableSpace H] (P : ℕ → Measure H)
    [∀ n, IsProbabilityMeasure (P n)] (ε : ℕ → ℝ≥0) (n : ℕ) : scaledLogMGF P ε 0 n = 0 := by
  simp [scaledLogMGF_apply]

/-- The limiting cumulant generating function of probability measures vanishes at `0`. -/
theorem cgf_zero_eq_zero [MeasurableSpace H] {P : ℕ → Measure H}
    [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0} {Λ : H → EReal}
    (hΛ0 : Tendsto (scaledLogMGF P ε 0) atTop (𝓝 (Λ 0))) : Λ 0 = 0 :=
  tendsto_nhds_unique hΛ0 <| by
    rw [show scaledLogMGF P ε 0 = fun _ ↦ (0 : EReal) from funext (scaledLogMGF_zero P ε)]
    exact tendsto_const_nhds

/-- When `Λ 0 = 0`, the Fenchel conjugate of `Λ` is everywhere nonnegative. -/
theorem nonneg_fenchelConjugate_of_zero {Λ : H → EReal} (hΛ0 : Λ 0 = 0) (x : H) :
    0 ≤ TauCeti.fenchelConjugate (innerₗ H) Λ x := by
  simpa [innerₗ_apply_apply, hΛ0] using TauCeti.sub_le_fenchelConjugate (innerₗ H) Λ 0 x

/-- When `Λ 0 = 0`, casting `legendreRate Λ x` back to `EReal` recovers the Fenchel conjugate. -/
theorem coe_legendreRate {Λ : H → EReal} (hΛ0 : Λ 0 = 0) (x : H) :
    (legendreRate Λ x : EReal) = TauCeti.fenchelConjugate (innerₗ H) Λ x := by
  rw [legendreRate_apply, EReal.coe_toENNReal (nonneg_fenchelConjugate_of_zero hΛ0 x)]

private lemma toENNReal_le_iff_le_coe (a : EReal) (α : ℝ≥0∞) :
    a.toENNReal ≤ α ↔ a ≤ (α : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe r =>
    by_cases hr : 0 ≤ r
    · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal (EReal.coe_nonneg.mpr hr)]
    · have hr' : r ≤ 0 := le_of_not_ge hr
      rw [EReal.toENNReal_of_nonpos (EReal.coe_nonpos.mpr hr')]
      exact ⟨fun _ ↦ (EReal.coe_nonpos.mpr hr').trans (EReal.coe_ennreal_nonneg α),
        fun _ ↦ zero_le⟩

private lemma exists_basis_upper_bound [FiniteDimensional ℝ H] {Λ : H → EReal}
    (h0 : (0 : H) ∈ interior {t : H | Λ t ≠ ⊤}) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : Fin (Module.finrank ℝ H) × Bool),
      Λ ((if p.2 then r else -r) • stdOrthonormalBasis ℝ H p.1) ≤ (B : EReal) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  let b := stdOrthonormalBasis ℝ H
  let vec : Fin (Module.finrank ℝ H) × Bool → H := fun p ↦ (if p.2 then r else -r) • b p.1
  have hfin : ∀ p, Λ (vec p) ≠ ⊤ := fun ⟨i, s⟩ ↦ interior_subset <| hball <| by
    cases s <;> simp only [vec, Bool.false_eq_true, ↓reduceIte, mem_ball_zero_iff, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr, b.orthonormal.1 i, mul_one] <;>
      (dsimp only [r]; linarith)
  refine ⟨r, hr, ∑ p, |(Λ (vec p)).toReal|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun p ↦ ?_⟩
  exact (EReal.le_coe_toReal (hfin p)).trans <| EReal.coe_le_coe_iff.mpr <|
    (le_abs_self _).trans <| Finset.single_le_sum (f := fun q ↦ |(Λ (vec q)).toReal|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)

/-- `legendreRate Λ` is always lower semicontinuous. -/
theorem lowerSemicontinuous_legendreRate (Λ : H → EReal) :
    LowerSemicontinuous (legendreRate Λ) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ by
    have hpre : legendreRate Λ ⁻¹' Iic α =
        TauCeti.fenchelConjugate (innerₗ H) Λ ⁻¹' Iic (α : EReal) := by
      ext x; simp only [mem_preimage, mem_Iic, legendreRate_apply, toENNReal_le_iff_le_coe]
    rw [hpre]
    exact (lowerSemicontinuous_iff_isClosed_preimage.mp
      (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ Λ)) (α : EReal)

/-- On a finite-dimensional real inner product space, if `0 ∈ interior {t | Λ t ≠ ⊤}`, then
`legendreRate Λ` is a good rate function (lower semicontinuous with compact sublevel sets). -/
theorem isGoodRateFunction_legendreRate [FiniteDimensional ℝ H] {Λ : H → EReal}
    (h0 : (0 : H) ∈ interior {t : H | Λ t ≠ ⊤}) :
    TauCeti.Probability.IsGoodRateFunction (legendreRate Λ) where
  lowerSemicontinuous := lowerSemicontinuous_legendreRate Λ
  isCompact_sublevel α hα := by
    have hcl :=
      lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_legendreRate Λ) α
    obtain ⟨r, hr, B, -, hB⟩ := exists_basis_upper_bound h0
    let b := stdOrthonormalBasis ℝ H; let M : ℝ := (α.toReal + B) / r
    refine (isCompact_closedBall (0 : H)
      (Real.sqrt (∑ _i : Fin (Module.finrank ℝ H), M ^ 2))).of_isClosed_subset hcl fun x hx ↦ ?_
    have hconj_le : TauCeti.fenchelConjugate (innerₗ H) Λ x ≤ (α.toReal : EReal) := by
      have h1 := (toENNReal_le_iff_le_coe (TauCeti.fenchelConjugate (innerₗ H) Λ x) α).mp hx
      rwa [← EReal.coe_ennreal_toReal hα] at h1
    have hcoord : ∀ i, |⟪b i, x⟫_ℝ| ≤ M := fun i ↦ by
      have hs : ∀ s : Bool, (if s then r else -r) * ⟪b i, x⟫_ℝ ≤ α.toReal + B := fun s ↦ by
        have h1 : (⟪(if s then r else -r) • b i, x⟫_ℝ : EReal) - (B : EReal) ≤
            (α.toReal : EReal) := (EReal.sub_le_sub le_rfl (hB (i, s))).trans <|
          (TauCeti.sub_le_fenchelConjugate (innerₗ H) Λ _ x).trans hconj_le
        rw [real_inner_smul_left, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1; linarith
      have hpos := by simpa using hs true
      have hneg := by simpa using hs false
      rw [abs_le]; have hMr : M * r = α.toReal + B := div_mul_cancel₀ _ hr.ne'
      constructor <;> nlinarith
    rw [mem_closedBall_zero_iff]; refine Real.le_sqrt_of_sq_le ?_
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [b.repr_apply_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2

end RateFunction

/-! ### Exponential Tightness and Compact Upper Bound -/

section UpperBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

private lemma log_ofReal_exp (r : ℝ) :
    ENNReal.log (ENNReal.ofReal (Real.exp r)) = (r : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos r), Real.log_exp]

private lemma log_half_eq :
    ENNReal.log (1 / 2 : ℝ≥0∞) = (Real.log (1 / 2 : ℝ) : EReal) := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h12, ENNReal.log_ofReal_of_pos (by norm_num)]

private lemma coe_mul_add_ereal {c : ℝ} (hc : 0 < c) (a : ℝ) (b : EReal) :
    (c : EReal) * ((a : EReal) + b) = ((c * a : ℝ) : EReal) + (c : EReal) * b := by
  induction b with
  | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
  | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc), -EReal.coe_mul]
  | coe r => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

private lemma coe_mul_sub_ereal {c : ℝ} (hc : 0 < c) (a : EReal) (b : ℝ) :
    (c : EReal) * (a - (b : EReal)) = (c : EReal) * a - ((c * b : ℝ) : EReal) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg, add_comm a,
    add_comm ((c : EReal) * a), coe_mul_add_ereal hc (-b) a, mul_neg]

private lemma tendsto_add_ereal {u v : ℕ → EReal} {a b : EReal}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (h1 : a ≠ ⊤ ∨ b ≠ ⊥) (h2 : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun n ↦ u n + v n) atTop (𝓝 (a + b)) :=
  (EReal.continuousAt_add h1 h2).tendsto.comp (hu.prodMk_nhds hv)

omit [MeasurableSpace H] [BorelSpace H] in
private lemma inner_ball_bounds (t x y : H) {δ : ℝ} (hy : y ∈ ball x δ) :
    ⟪t, x⟫_ℝ - ‖t‖ * δ ≤ ⟪t, y⟫_ℝ ∧ ⟪t, y⟫_ℝ ≤ ⟪t, x⟫_ℝ + ‖t‖ * δ := by
  have hdist : ‖y - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
  have heq : ⟪t, y⟫_ℝ = ⟪t, x⟫_ℝ + ⟪t, y - x⟫_ℝ := by rw [← inner_add_right]; congr 1; abel
  have hcs := abs_le.mp (abs_real_inner_le_norm t (y - x))
  constructor <;> nlinarith [norm_nonneg t]

private lemma lintegral_exp_pos (μ : Measure H) [IsProbabilityMeasure μ] (t : H) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / c)) ∂μ ≠ 0 := by
  intro h0
  have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
  rw [ae_iff] at hfalse; simp at hfalse

omit [BorelSpace H] in
private lemma limsup_mul_log_measure_le_of_forall_le
    {P : ℕ → Measure H} {ε : ℕ → ℝ≥0} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} {t : H} (hΛt : Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    {c : ℝ} {A : Set H} (hAm : MeasurableSet A) (hA : ∀ x ∈ A, c ≤ ⟪t, x⟫_ℝ) :
    limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n A)) atTop ≤ Λ t - (c : EReal) := by
  have hev : ∀ᶠ n in atTop,
      ((ε n : ℝ) : EReal) * ENNReal.log (P n A) ≤ scaledLogMGF P ε t n - (c : EReal) := by
    filter_upwards [hε_pos] with n hn
    have hεn : (0 : ℝ) < (ε n : ℝ) := hn
    let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c / (ε n : ℝ)))
    have hmarkov : e * P n A ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n) := by
      calc e * P n A = ∫⁻ _ in A, e ∂(P n) := (setLIntegral_const A e).symm
        _ ≤ ∫⁻ x in A, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n) :=
          setLIntegral_mono' hAm fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (hA x hx) hεn.le))
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n) :=
          setLIntegral_le_lintegral A _
    have hlog := ENNReal.log_monotone hmarkov
    rw [ENNReal.log_mul_add, log_ofReal_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr hεn.le)
    rw [coe_mul_add_ereal hεn (c / (ε n : ℝ)), mul_div_cancel₀ c hεn.ne'] at hmul
    rw [scaledLogMGF_apply]
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c))
      (Or.inl (EReal.coe_ne_top c))).mpr (by rwa [add_comm])
  have hlim : Tendsto (fun n ↦ scaledLogMGF P ε t n - (c : EReal)) atTop
      (𝓝 (Λ t - (c : EReal))) := by
    simpa [sub_eq_add_neg, EReal.coe_neg] using
      tendsto_add_ereal hΛt (tendsto_const_nhds (x := ((-c : ℝ) : EReal)))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  exact (limsup_le_limsup hev).trans_eq hlim.limsup_eq

/-- Exponential tightness of `P` from `0 ∈ interior {t | Λ t ≠ ⊤}` on finite-dimensional `H`. -/
theorem isExponentiallyTight_of_zero_mem_interior_cgf [FiniteDimensional ℝ H]
    {P : ℕ → Measure H} {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    (h0 : (0 : H) ∈ interior {t : H | Λ t ≠ ⊤}) :
    TauCeti.Probability.IsExponentiallyTight atTop ε P := by
  rw [TauCeti.Probability.isExponentiallyTight_def]
  intro M
  obtain ⟨r, hr, B, hB0, hB_ge⟩ := exists_basis_upper_bound h0
  let d : ℕ := Module.finrank ℝ H; let b := stdOrthonormalBasis ℝ H
  let vec : Fin d × Bool → H := fun p ↦ (if p.2 then r else -r) • b p.1
  let L : ℝ := (B + (M : ℝ) + 1) / r
  have hL_pos : 0 < L := by have hM0 : (0 : ℝ) ≤ (M : ℝ) := M.2; positivity
  let K : Set H := closedBall (0 : H) (Real.sqrt d * L)
  refine ⟨K, isCompact_closedBall 0 _, ?_⟩
  let A : Fin d × Bool → Set H := fun p ↦ {x : H | r * L ≤ ⟪vec p, x⟫_ℝ}
  have hA_meas : ∀ p, MeasurableSet (A p) := fun p ↦
    (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hsub : Kᶜ ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin d × Bool)), A p := by
    intro x hx
    have hgt : Real.sqrt d * L < ‖x‖ := by
      simpa [K, mem_compl_iff, mem_closedBall_zero_iff] using hx
    have hsq : (d : ℝ) * L ^ 2 < ‖x‖ ^ 2 := by
      have h1 : (Real.sqrt d * L) ^ 2 < ‖x‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h1
    have hex : ∃ i : Fin d, L < |⟪b i, x⟫_ℝ| := by
      by_contra hall; push Not at hall
      have hle : ‖x‖ ^ 2 ≤ (d : ℝ) * L ^ 2 := by
        rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖b.repr x i‖ ^ 2
            ≤ ∑ _i : Fin d, L ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [b.repr_apply_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hall i) 2
          _ = (d : ℝ) * L ^ 2 := by simp [d]
      linarith
    obtain ⟨i, hi⟩ := hex
    rcases le_or_gt 0 ⟪b i, x⟫_ℝ with hnn | hneg
    · refine mem_iUnion₂.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      change r * L ≤ ⟪r • b i, x⟫_ℝ
      rw [real_inner_smul_left]; rw [abs_of_nonneg hnn] at hi
      exact mul_le_mul_of_nonneg_left hi.le hr.le
    · refine mem_iUnion₂.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      change r * L ≤ ⟪(-r) • b i, x⟫_ℝ
      rw [real_inner_smul_left]; rw [abs_of_neg hneg] at hi; nlinarith
  have hle_sup := (limsup_le_limsup (Eventually.of_forall fun n ↦
    mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (μ := P n) hsub))
      (EReal.coe_nonneg.mpr (ε n).2))).trans_eq
    (TauCeti.Probability.limsup_mul_log_measure_biUnion_finset hε hε_pos P Finset.univ A)
  refine lt_of_le_of_lt (b := (B : EReal) - ((r * L : ℝ) : EReal))
    (hle_sup.trans (Finset.sup_le fun p _ ↦
      (limsup_mul_log_measure_le_of_forall_le hε_pos (hΛ (vec p)) (hA_meas p)
        fun _ hx ↦ hx).trans (EReal.sub_le_sub (hB_ge p) le_rfl))) ?_
  rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
  have hrL : r * L = B + (M : ℝ) + 1 := mul_div_cancel₀ _ hr.ne'
  linarith

/-- Compact-set large deviation upper bound from convergence of scaled log-MGFs. -/
theorem limsup_isCompact_le_of_tendsto_cgf
    {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    {K : Set H} (hK : IsCompact K) :
    limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n K)) atTop ≤
      -((sInf (legendreRate Λ '' K) : ℝ≥0∞) : EReal) := by
  set α : ℝ≥0∞ := sInf (legendreRate Λ '' K)
  have hle_zero : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n K)) atTop ≤ 0 :=
    (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (ε n).2)
        (ENNReal.log_le_zero_iff.mpr prob_le_one))).trans_eq (limsup_const (0 : EReal))
  rcases eq_or_ne α 0 with hα0 | hα_pos
  · simpa [hα0] using hle_zero
  have hbound : ∀ r : ℝ, 0 < r → (r : EReal) < (α : EReal) →
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n K)) atTop ≤ -(r : EReal) := by
    intro r hr hralpha
    have hball_ex : ∀ x ∈ K, ∃ δ > 0,
        limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (ball x δ))) atTop ≤
          -(r : EReal) := by
      intro x hxK
      have hx_gt : (r : EReal) < TauCeti.fenchelConjugate (innerₗ H) Λ x := by
        have hlt_x : (r : EReal) < (legendreRate Λ x : EReal) :=
          hralpha.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (sInf_le ⟨x, hxK, rfl⟩))
        by_cases hneg : TauCeti.fenchelConjugate (innerₗ H) Λ x ≤ 0
        · rw [legendreRate_apply, EReal.toENNReal_of_nonpos hneg] at hlt_x
          exact absurd hlt_x (not_lt_of_ge (EReal.coe_nonneg.mpr hr.le))
        · push Not at hneg; rwa [legendreRate_apply, EReal.coe_toENNReal hneg.le] at hlt_x
      rw [TauCeti.fenchelConjugate_apply] at hx_gt
      obtain ⟨t, ht⟩ := lt_iSup_iff.mp hx_gt
      rw [innerₗ_apply_apply] at ht
      have ht_top : Λ t ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.sub_top] at ht; exact not_lt_of_ge bot_le ht
      by_cases ht_bot : Λ t = ⊥
      · refine ⟨1, zero_lt_one, ?_⟩
        refine (limsup_mul_log_measure_le_of_forall_le hε_pos (hΛ t) (c := ⟪t, x⟫_ℝ - ‖t‖)
          isOpen_ball.measurableSet fun y hy ↦ by
            linarith [(inner_ball_bounds t x y hy).1]).trans ?_
        rw [ht_bot, sub_eq_add_neg, ← EReal.coe_neg]; simp
      · set rt : ℝ := (Λ t).toReal
        have hΛt_eq : Λ t = (rt : EReal) := (EReal.coe_toReal ht_top ht_bot).symm
        rw [hΛt_eq, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at ht
        let η : ℝ := ⟪t, x⟫_ℝ - rt - r; have hη : 0 < η := sub_pos.mpr ht
        let δ : ℝ := η / (‖t‖ + 1); have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, ?_⟩
        have hball_le : ∀ y ∈ ball x δ, rt + r ≤ ⟪t, y⟫_ℝ := fun y hy ↦ by
          have hprod : ‖t‖ * δ ≤ η := by
            dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          linarith [(inner_ball_bounds t x y hy).1]
        refine (limsup_mul_log_measure_le_of_forall_le hε_pos (hΛ t) isOpen_ball.measurableSet
          hball_le).trans ?_
        rw [hΛt_eq, ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
    choose δ hδ_pos hδ_le using fun x : K ↦ hball_ex x.1 x.2
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (δ x)) (fun _ ↦ isOpen_ball)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩
    have hmono := limsup_le_limsup (f := atTop) (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (μ := P n) hs))
        (EReal.coe_nonneg.mpr (ε n).2))
    have hbi := TauCeti.Probability.limsup_mul_log_measure_biUnion_finset hε hε_pos P s
      (fun x : K ↦ ball x.1 (δ x))
    exact (hmono.trans_eq hbi).trans (Finset.sup_le fun x _ ↦ hδ_le x)
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · exact hle_zero.trans (EReal.coe_nonneg.mpr hz0)
  · have hlt : ((-z : ℝ) : EReal) < (α : EReal) := by
      have h1 := EReal.neg_lt_neg_iff.mpr hz; rwa [neg_neg, ← EReal.coe_neg] at h1
    simpa [EReal.coe_neg] using hbound (-z) (neg_pos.mpr hzn) hlt

end UpperBound

/-! ### Exponential Tilting, Moreau Regularization, and Gärtner–Ellis LDP -/

section LowerBoundAndLDP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

private lemma eventually_half_le_ball_of_unique_zero
    {Q : ℕ → Measure H} [∀ n, IsProbabilityMeasure (Q n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λt : H → EReal} (hΛt_lim : ∀ s : H, Tendsto (scaledLogMGF Q ε s) atTop (𝓝 (Λt s)))
    (hΛt_0int : (0 : H) ∈ interior {s : H | Λt s ≠ ⊤})
    {y : H} (hunique : ∀ x : H, legendreRate Λt x = 0 ↔ x = y) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ Q n (ball y δ) := by
  let F : Set H := (ball y δ)ᶜ
  have hc_pos : 0 < sInf (legendreRate Λt '' F) :=
    TauCeti.Probability.sInf_compl_ball_pos_of_unique_zero
      (isGoodRateFunction_legendreRate hΛt_0int) hunique hδ
  have ht := isExponentiallyTight_of_zero_mem_interior_cgf hε hε_pos hΛt_lim hΛt_0int
  obtain ⟨K, hK, hKc⟩ := (TauCeti.Probability.isExponentiallyTight_def _ _ _).mp ht 1
  have hsub : F ⊆ (F ∩ K) ∪ Kᶜ := fun x hx ↦ (em (x ∈ K)).imp (fun hxK ↦ ⟨hx, hxK⟩) id
  have hinf : sInf (legendreRate Λt '' F) ≤ sInf (legendreRate Λt '' (F ∩ K)) :=
    sInf_le_sInf (Set.image_mono Set.inter_subset_left)
  have hlt0 : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (Q n F)) atTop < 0 := by
    have hle := ((limsup_le_limsup (f := atTop) (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono (μ := Q n) hsub))
        (EReal.coe_nonneg.mpr (ε n).2))).trans_eq
      (TauCeti.Probability.limsup_mul_log_measure_union hε Q _ _)).trans <|
      max_le_max (limsup_isCompact_le_of_tendsto_cgf hε hε_pos hΛt_lim
        (hK.inter_left isOpen_ball.isClosed_compl)) hKc.le
    refine lt_of_le_of_lt hle (max_lt ?_ ?_)
    · exact lt_of_le_of_lt
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf))
        (by simpa using EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_pos.mpr hc_pos))
    · norm_num
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧
      limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (Q n F)) atTop < -(η : EReal) := by
    set L : EReal := limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (Q n F)) atTop
    rcases eq_or_ne L ⊥ with hbot | hnbot
    · exact ⟨1, zero_lt_one, by rw [hbot, ← EReal.coe_neg]; exact EReal.bot_lt_coe _⟩
    · set v : ℝ := L.toReal
      have hv_eq : L = (v : EReal) := (EReal.coe_toReal (ne_top_of_lt hlt0) hnbot).symm
      rw [hv_eq] at hlt0 ⊢
      exact ⟨-v / 2, by linarith [EReal.coe_lt_coe_iff.mp hlt0], by
        rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith [EReal.coe_lt_coe_iff.mp hlt0]⟩
  have hev1 := eventually_lt_of_limsup_lt hη_lt
  have hev2 : ∀ᶠ n in atTop, -(η : EReal) < ((ε n : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) := by
    have hlim0 : Tendsto (fun n ↦ (ε n : ℝ) * Real.log (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using (NNReal.continuous_coe.continuousAt.tendsto.comp hε).mul_const
        (Real.log (1 / 2 : ℝ))
    filter_upwards [hlim0.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hη_pos))] with n hn
    rw [log_half_eq, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; exact hn
  filter_upwards [hε_pos, hev1, hev2] with n hn h1 h2
  have hlt_log : ENNReal.log (Q n F) < ENNReal.log (1 / 2 : ℝ≥0∞) := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge (EReal.coe_nonneg.mpr hn.le)) (h1.trans h2)
  have hcompl_le : Q n F ≤ (1 / 2 : ℝ≥0∞) := (ENNReal.log_lt_log_iff.mp hlt_log).le
  have hadd : Q n (ball y δ) + Q n F = 1 := by
    rw [measure_add_measure_compl isOpen_ball.measurableSet, measure_univ]
  have hhalf_add : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  by_contra hlt_ball; push Not at hlt_ball
  exact (lt_of_lt_of_eq (ENNReal.add_lt_add_of_lt_of_le (by norm_num) hlt_ball hcompl_le)
    hhalf_add).ne hadd

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private lemma fenchelConjugate_shift {Λ : H → EReal} {t : H} (ht_top : Λ t ≠ ⊤)
    (ht_bot : Λ t ≠ ⊥) (x : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun s ↦ Λ (t + s) - Λ t) x =
      TauCeti.fenchelConjugate (innerₗ H) Λ x + Λ t - (⟪t, x⟫_ℝ : EReal) := by
  set rt : ℝ := (Λ t).toReal
  have hΛt_eq : Λ t = (rt : EReal) := (EReal.coe_toReal ht_top ht_bot).symm
  rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
  calc ⨆ s, ((innerₗ H s x : EReal) - (Λ (t + s) - Λ t))
      = ⨆ s, (((innerₗ H (t + s) x : EReal) - Λ (t + s)) + ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal)) := by
        refine iSup_congr fun s ↦ ?_
        simp only [innerₗ_apply_apply, inner_add_left, hΛt_eq]
        rcases eq_or_ne (Λ (t + s)) ⊤ with htop | hntop
        · simp [htop]
        · rcases eq_or_ne (Λ (t + s)) ⊥ with hbot | hnbot
          · rw [hbot]; simp [-EReal.coe_sub]
          · set rts : ℝ := (Λ (t + s)).toReal
            have hts : Λ (t + s) = (rts : EReal) := (EReal.coe_toReal hntop hnbot).symm
            rw [hts]; norm_cast; ring
    _ = (⨆ u, ((innerₗ H u x : EReal) - Λ u)) + ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal) := by
        have hcomp : (⨆ s, (((innerₗ H (t + s) x : EReal) - Λ (t + s)) +
            ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal))) =
            ⨆ u, (((innerₗ H u x : EReal) - Λ u) + ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal)) :=
          Equiv.iSup_comp (Equiv.addLeft t)
            (g := fun u ↦ ((innerₗ H u x : EReal) - Λ u) + ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal))
        rw [hcomp]
        have hneg : ((rt - ⟪t, x⟫_ℝ : ℝ) : EReal) = -(((⟪t, x⟫_ℝ - rt : ℝ) : EReal)) := by
          rw [← EReal.coe_neg]; congr 1; ring
        rw [hneg]; simp_rw [← sub_eq_add_neg]
        exact EReal.iSup_sub_coe (fun u ↦ (innerₗ H u x : EReal) - Λ u) (⟪t, x⟫_ℝ - rt)
    _ = (⨆ u, ((innerₗ H u x : EReal) - Λ u)) + Λ t - (⟪t, x⟫_ℝ : EReal) := by
        rw [hΛt_eq, EReal.coe_sub, add_sub_assoc]

private lemma coe_le_of_forall_sub_pos {a : ℝ} {L : EReal}
    (h : ∀ η > 0, ((a - η : ℝ) : EReal) ≤ L) : (a : EReal) ≤ L := by
  by_contra hlt; push Not at hlt
  rcases eq_or_ne L ⊥ with rfl | hnbot
  · exact not_lt_of_ge (h 1 zero_lt_one) (EReal.bot_lt_coe _)
  · set v : ℝ := L.toReal
    have hv_eq : L = (v : EReal) := (EReal.coe_toReal (ne_top_of_lt hlt) hnbot).symm
    rw [hv_eq, EReal.coe_lt_coe_iff] at hlt
    have h1 := h ((a - v) / 2) (by linarith)
    rw [hv_eq, EReal.coe_le_coe_iff] at h1; linarith

/-- Open-set lower bound at an exposed point `y` where `∂Λ(t) = {y}` for `t ∈ int(dom Λ)`,
proved by exponential tilting to `Λ_t(s) = Λ(t + s) - Λ(t)`. -/
theorem liminf_isOpen_ge_of_subdifferential_eq_singleton
    {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    (hΛ_bot : ∀ z : H, Λ z ≠ ⊥)
    {t y : H} (ht_int : t ∈ interior {z : H | Λ z ≠ ⊤})
    (hsub : TauCeti.subdifferential (innerₗ H) Λ t = {y})
    {G : Set H} (hG : IsOpen G) (hyG : y ∈ G) :
    -(legendreRate Λ y : EReal) ≤
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n G)) atTop := by
  have hΛ0 : Λ 0 = 0 := cgf_zero_eq_zero (hΛ 0)
  have ht_top : Λ t ≠ ⊤ := interior_subset ht_int
  have ht_bot : Λ t ≠ ⊥ := hΛ_bot t
  set rt : ℝ := (Λ t).toReal
  have hΛt_eq : Λ t = (rt : EReal) := (EReal.coe_toReal ht_top ht_bot).symm
  have hy_mem : y ∈ TauCeti.subdifferential (innerₗ H) Λ t := by rw [hsub]; exact mem_singleton y
  have hrate_y : -(legendreRate Λ y : EReal) = ((rt - ⟪t, y⟫_ℝ : ℝ) : EReal) := by
    rw [coe_legendreRate hΛ0 y,
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hy_mem, innerₗ_apply_apply,
      hΛt_eq, ← EReal.coe_sub, ← EReal.coe_neg]
    congr 1; ring
  let Z : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n)
  have hZ_ev : ∀ᶠ n in atTop, 0 < ε n ∧ Z n ≠ 0 ∧ Z n ≠ ⊤ := by
    have hlt_top := (hΛ t).eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr ht_top))
    filter_upwards [hε_pos, hlt_top] with n hn hlt
    refine ⟨hn, lintegral_exp_pos (P n) t (ε n : ℝ), fun htop ↦ ?_⟩
    have hlt' : ((ε n : ℝ) : EReal) * ENNReal.log (Z n) < ⊤ := hlt
    rw [htop, ENNReal.log_top,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (show (0 : ℝ) < ε n from hn))] at hlt'
    exact lt_irrefl ⊤ hlt'
  let Q : ℕ → Measure H := fun n ↦
    if 0 < ε n ∧ Z n ≠ 0 ∧ Z n ≠ ⊤ then
      (Z n)⁻¹ • (P n).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))))
    else P n
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ by
    dsimp only [Q]; split_ifs with h
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel h.2.1 h.2.2
    · infer_instance
  let Λt : H → EReal := fun s ↦ Λ (t + s) - Λ t
  have hΛt_lim : ∀ s : H, Tendsto (scaledLogMGF Q ε s) atTop (𝓝 (Λt s)) := fun s ↦ by
    have hev : ∀ᶠ n in atTop,
        scaledLogMGF Q ε s n = scaledLogMGF P ε (t + s) n - scaledLogMGF P ε t n := by
      filter_upwards [hZ_ev] with n hn
      have hεn : (0 : ℝ) < (ε n : ℝ) := hn.1
      have hint_Q :
          ∫⁻ x, ENNReal.ofReal (Real.exp (⟪s, x⟫_ℝ / (ε n : ℝ))) ∂(Q n) =
            (Z n)⁻¹ * ∫⁻ x, ENNReal.ofReal (Real.exp (⟪t + s, x⟫_ℝ / (ε n : ℝ))) ∂(P n) := by
        dsimp only [Q]
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hn h', lintegral_smul_measure,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
        congr 1; refine lintegral_congr fun x ↦ ?_
        change ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) *
          ENNReal.ofReal (Real.exp (⟪s, x⟫_ℝ / (ε n : ℝ))) = _
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, inner_add_left, add_div]
      set lz : ℝ := (ENNReal.log (Z n)).toReal
      have hlogZ_fin : ENNReal.log (Z n) = (lz : EReal) :=
        (EReal.coe_toReal (mt ENNReal.log_eq_top_iff.mp hn.2.2)
          (mt ENNReal.log_eq_bot_iff.mp hn.2.1)).symm
      rw [scaledLogMGF_apply, hint_Q, ENNReal.log_mul_add, ENNReal.log_inv, add_comm,
        ← sub_eq_add_neg, hlogZ_fin, coe_mul_sub_ereal hεn, scaledLogMGF_apply,
        scaledLogMGF_apply]
      congr 1
      change (((ε n : ℝ) * lz : ℝ) : EReal) = ((ε n : ℝ) : EReal) * ENNReal.log (Z n)
      rw [hlogZ_fin, EReal.coe_mul]
    have hsub_lim : Tendsto (fun n ↦ scaledLogMGF P ε (t + s) n - scaledLogMGF P ε t n) atTop
        (𝓝 (Λ (t + s) - Λ t)) := by
      simpa [sub_eq_add_neg] using tendsto_add_ereal (hΛ (t + s)) (hΛ t).neg
        (Or.inr (by simp [ht_top])) (Or.inr (by simp [ht_bot]))
    exact hsub_lim.congr' (hev.mono fun _ h ↦ h.symm)
  have hΛt_0int : (0 : H) ∈ interior {s : H | Λt s ≠ ⊤} := by
    have heq : {s : H | Λt s ≠ ⊤} = (fun s : H ↦ t + s) ⁻¹' {z : H | Λ z ≠ ⊤} := by
      ext s; simp only [mem_ofPred_eq, mem_preimage, Λt, hΛt_eq]
      refine ⟨fun hs htop ↦ by rw [htop, EReal.top_sub_coe] at hs; exact hs rfl, fun hs ↦ ?_⟩
      rcases eq_or_ne (Λ (t + s)) ⊥ with hbot | hnbot
      · rw [hbot, sub_eq_add_neg, ← EReal.coe_neg]; simp
      · rw [← EReal.coe_toReal hs hnbot, ← EReal.coe_sub]; exact EReal.coe_ne_top _
    rw [heq]
    exact (interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (continuous_const.add continuous_id))) (by simpa using ht_int)
  have hΛt_zero : Λt 0 = 0 := cgf_zero_eq_zero (hΛt_lim 0)
  have hΛt_unique : ∀ x : H, legendreRate Λt x = 0 ↔ x = y := fun x ↦ by
    rw [← EReal.coe_ennreal_eq_zero, coe_legendreRate hΛt_zero x,
      fenchelConjugate_shift ht_top ht_bot x, EReal.sub_coe_eq_iff_eq_add_coe, zero_add, add_comm,
      ← innerₗ_apply_apply (F := H) t x,
      ← TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, hsub, mem_singleton_iff]
  rw [hrate_y]
  refine coe_le_of_forall_sub_pos fun η hη ↦ ?_
  obtain ⟨δ₀, hδ₀, hball_G⟩ := Metric.isOpen_iff.mp hG y hyG
  let δ : ℝ := min δ₀ (η / (‖t‖ + 1)); have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hball_sub : ball y δ ⊆ G := (Metric.ball_subset_ball (min_le_left _ _)).trans hball_G
  have hev : ∀ᶠ n in atTop,
      ((ε n : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) + scaledLogMGF P ε t n -
        ((⟪t, y⟫_ℝ + η : ℝ) : EReal) ≤
      ((ε n : ℝ) : EReal) * ENNReal.log (P n G) := by
    filter_upwards [hZ_ev, eventually_half_le_ball_of_unique_zero hε hε_pos hΛt_lim hΛt_0int
      hΛt_unique hδ] with n hn hQn
    have hεn : (0 : ℝ) < (ε n : ℝ) := hn.1
    have hupper : ∀ x ∈ ball y δ, ⟪t, x⟫_ℝ ≤ ⟪t, y⟫_ℝ + η := fun x hx ↦ by
      have hprod : ‖t‖ * δ ≤ η :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg t)).trans <| by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith [(inner_ball_bounds t y x hx).2]
    let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((⟪t, y⟫_ℝ + η) / (ε n : ℝ)))
    have hQ_le : Q n (ball y δ) ≤ (Z n)⁻¹ * (e * P n G) := by
      dsimp only [Q]
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hn h', smul_apply, smul_eq_mul,
        withDensity_apply _ isOpen_ball.measurableSet]
      gcongr
      calc ∫⁻ x in ball y δ, ENNReal.ofReal (Real.exp (⟪t, x⟫_ℝ / (ε n : ℝ))) ∂(P n)
          ≤ ∫⁻ _ in ball y δ, e ∂(P n) := setLIntegral_mono' isOpen_ball.measurableSet
            fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (hupper x hx) hεn.le))
        _ = e * P n (ball y δ) := setLIntegral_const _ e
        _ ≤ e * P n G := by gcongr
    have hmulZ : (1 / 2 : ℝ≥0∞) * Z n ≤ e * P n G := by
      have h1 : (1 / 2 : ℝ≥0∞) * Z n ≤ (Z n)⁻¹ * (e * P n G) * Z n := by
        gcongr; exact hQn.trans hQ_le
      rwa [mul_comm ((Z n)⁻¹), mul_assoc, ENNReal.inv_mul_cancel hn.2.1 hn.2.2, mul_one] at h1
    have hlog := ENNReal.log_monotone hmulZ
    rw [ENNReal.log_mul_add, ENNReal.log_mul_add, log_ofReal_exp] at hlog
    have hmul_e := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr hεn.le)
    rw [log_half_eq, coe_mul_add_ereal hεn, coe_mul_add_ereal hεn,
      mul_div_cancel₀ _ hεn.ne'] at hmul_e
    rw [scaledLogMGF_apply, log_half_eq, ← EReal.coe_mul]
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mpr (by
        rwa [add_comm ((⟪t, y⟫_ℝ + η : ℝ) : EReal)] at hmul_e)
  have hlim_lhs : Tendsto (fun n ↦
      ((ε n : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞) + scaledLogMGF P ε t n -
        ((⟪t, y⟫_ℝ + η : ℝ) : EReal)) atTop (𝓝 ((rt - ⟪t, y⟫_ℝ - η : ℝ) : EReal)) := by
    have hhalf_lim : Tendsto (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (1 / 2 : ℝ≥0∞)) atTop
        (𝓝 (0 : EReal)) := by
      have hreal : Tendsto (fun n ↦ (ε n : ℝ) * Real.log (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa using (NNReal.continuous_coe.continuousAt.tendsto.comp hε).mul_const
          (Real.log (1 / 2 : ℝ))
      convert EReal.tendsto_coe.mpr hreal using 1
      · ext n; rw [log_half_eq, EReal.coe_mul]
      · simp
    have hadd := tendsto_add_ereal hhalf_lim (hΛ t) (Or.inl EReal.zero_ne_top)
      (Or.inl EReal.zero_ne_bot)
    rw [zero_add] at hadd
    convert tendsto_add_ereal hadd (tendsto_const_nhds (x := ((-(⟪t, y⟫_ℝ + η) : ℝ) : EReal)))
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)) using 1
    · ext n; rw [sub_eq_add_neg, EReal.coe_neg]
    · rw [hΛt_eq, ← EReal.coe_add]; congr 2; ring
  exact hlim_lhs.liminf_eq.symm.trans_le (liminf_le_liminf hev)

/-- Open-set large deviation lower bound for an essentially smooth `Γ₀(H)` cumulant generating
function, approximating every finite-rate point `x ∈ G` via Moreau–Yosida proximal points of
`Λ*`. -/
theorem liminf_isOpen_ge_of_isEssentiallySmooth
    {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    (hΛ_inGamma0 : VariationalAnalysis.InGamma0 Λ)
    (hΛ_smooth : VariationalAnalysis.IsEssentiallySmooth Λ)
    {G : Set H} (hG : IsOpen G) :
    -((sInf (legendreRate Λ '' G) : ℝ≥0∞) : EReal) ≤
      liminf (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n G)) atTop := by
  have hΛ0 : Λ 0 = 0 := cgf_zero_eq_zero (hΛ 0)
  rw [sInf_image, EReal.coe_ennreal_iInf]; simp_rw [EReal.coe_ennreal_iInf]
  rw [EReal.neg_le]
  refine le_iInf fun x ↦ le_iInf fun hxG ↦ EReal.neg_le.mp ?_
  by_cases hx_top : legendreRate Λ x = ⊤
  · rw [hx_top]; simp
  set φ : H → EReal := TauCeti.fenchelConjugate (innerₗ H) Λ
  have hφ : VariationalAnalysis.InGamma0 φ := hΛ_inGamma0.fenchelConjugate
  have hφx_top : φ x ≠ ⊤ := fun htop ↦ hx_top <| by
    change (φ x).toENNReal = ⊤; rw [htop, EReal.toENNReal_top]
  have hφx_nn : 0 ≤ (φ x).toReal := EReal.toReal_nonneg (nonneg_fenchelConjugate_of_zero hΛ0 x)
  obtain ⟨δ, hδ, hball_G⟩ := Metric.isOpen_iff.mp hG x hxG
  let τ_real : ℝ := δ ^ 2 / (4 * ((φ x).toReal + 1))
  have hτ_pos : 0 < τ_real := by positivity
  let τ : ℝ≥0 := ⟨τ_real, hτ_pos.le⟩; have hτ : (0 : ℝ≥0) < τ := hτ_pos
  let y : H := VariationalAnalysis.proximalOp φ τ x
  have hy_res := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hτ x
  have hrate_le : legendreRate Λ y ≤ legendreRate Λ x :=
    EReal.toENNReal_le_toENNReal (TauCeti.apply_le_of_mem_moreauYosidaResolvent hy_res)
  have hy_ball : y ∈ ball x δ := by
    have hmy_eq := VariationalAnalysis.toReal_moreauYosida_eq
      hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hτ x
    have hmy_le : (TauCeti.moreauYosida φ τ x).toReal ≤ (φ x).toReal := by
      have h1 := TauCeti.moreauYosida_le_self φ τ x
      have hbot := VariationalAnalysis.moreauYosida_ne_bot hφ.isProperPotential
        hφ.convex_epigraph hφ.lowerSemicontinuous hτ x
      have htop := VariationalAnalysis.moreauYosida_ne_top hφ.isProperPotential hτ x
      rwa [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hφx_top (hφ.ne_bot x),
        EReal.coe_le_coe_iff] at h1
    have hφy_nn : 0 ≤ (φ y).toReal :=
      EReal.toReal_nonneg (nonneg_fenchelConjugate_of_zero hΛ0 y)
    have hsq_le : ‖x - y‖ ^ 2 ≤ (φ x).toReal * (2 * τ_real) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ_real)).mp (by
        change ‖x - VariationalAnalysis.proximalOp φ τ x‖ ^ 2 / (2 * (τ : ℝ)) ≤ (φ x).toReal
        linarith)
    have hsq_lt : ‖x - y‖ ^ 2 < δ ^ 2 := by
      have hfrac : (φ x).toReal * (2 * τ_real) =
          δ ^ 2 * ((φ x).toReal / (2 * ((φ x).toReal + 1))) := by
        dsimp only [τ_real]; field_simp [(by positivity : (φ x).toReal + 1 ≠ 0)]; ring
      have hlt1 : (φ x).toReal / (2 * ((φ x).toReal + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith [sq_pos_of_pos hδ]
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; nlinarith [norm_nonneg (x - y), hδ]
  let t : H := (τ : ℝ)⁻¹ • (x - y)
  have hy_sub_Λ : y ∈ TauCeti.subdifferential (innerₗ H) Λ t :=
    hΛ_inGamma0.mem_subdifferential_fenchelConjugate_iff.mp <|
      VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
        hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hτ x
  have ht_int : t ∈ interior {z : H | Λ z ≠ ⊤} := by
    by_contra hnot
    have hempty := hΛ_smooth.subdifferential_eq_empty_of_notMem_interior hΛ_inGamma0 hnot
    rw [hempty] at hy_sub_Λ; exact hy_sub_Λ
  obtain ⟨w, hw_eq, _⟩ := hΛ_smooth.hasGradientAt_toReal_of_mem_interior hΛ_inGamma0 ht_int
  have hwy : y = w := by rwa [hw_eq, mem_singleton_iff] at hy_sub_Λ
  rw [← hwy] at hw_eq
  exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrate_le)).trans <|
    liminf_isOpen_ge_of_subdifferential_eq_singleton hε hε_pos hΛ hΛ_inGamma0.ne_bot
      ht_int hw_eq hG (hball_G hy_ball)

/-- Finite-dimensional essentially-smooth Gärtner–Ellis theorem: if probability measures `P_n` on
a finite-dimensional real inner product space `H` have scaled logarithmic MGFs at speed `ε_n → 0`
(`ε_n > 0` eventually) converging pointwise to an essentially smooth `Γ₀(H)` functional `Λ` with
`0 ∈ interior {t | Λ t ≠ ⊤}`, then `P_n` satisfies the full large deviation principle with good
rate function `legendreRate Λ`. -/
theorem hasLDP_gartnerEllis
    {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    (h0 : (0 : H) ∈ interior {t : H | Λ t ≠ ⊤})
    (hΛ_inGamma0 : VariationalAnalysis.InGamma0 Λ)
    (hΛ_smooth : VariationalAnalysis.IsEssentiallySmooth Λ) :
    TauCeti.Probability.HasLDP atTop ε P (legendreRate Λ) :=
  let hw : TauCeti.Probability.HasWeakLDP atTop ε P (legendreRate Λ) :=
    { lowerSemicontinuous := lowerSemicontinuous_legendreRate Λ
      lower_bound := fun _ hG ↦
        liminf_isOpen_ge_of_isEssentiallySmooth hε hε_pos hΛ hΛ_inGamma0 hΛ_smooth hG
      upper_bound := fun _ hK ↦ limsup_isCompact_le_of_tendsto_cgf hε hε_pos hΛ hK }
  hw.hasLDP_of_isExponentiallyTight hε
    (isExponentiallyTight_of_zero_mem_interior_cgf hε hε_pos hΛ h0)

/-- Equivalent form of the finite-dimensional Gärtner–Ellis theorem stated directly in terms of
Rockafellar's gradient-blowup characterization of essential smoothness. -/
theorem hasLDP_gartnerEllis_of_isRockafellarEssentiallySmooth
    {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    (hε : Tendsto ε atTop (𝓝 0)) (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    {Λ : H → EReal} (hΛ : ∀ t : H, Tendsto (scaledLogMGF P ε t) atTop (𝓝 (Λ t)))
    (h0 : (0 : H) ∈ interior {t : H | Λ t ≠ ⊤})
    (hΛ_inGamma0 : VariationalAnalysis.InGamma0 Λ)
    (hΛ_smooth : VariationalAnalysis.IsRockafellarEssentiallySmooth Λ) :
    TauCeti.Probability.HasLDP atTop ε P (legendreRate Λ) :=
  hasLDP_gartnerEllis hε hε_pos hΛ h0 hΛ_inGamma0 (hΛ_smooth.isEssentiallySmooth hΛ_inGamma0)

end LowerBoundAndLDP

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Literal counterexample to the finite-valuedness condition `I(x) < ∞` at `main.tex:917`:
for `Λ ≡ 0`, `legendreRate Λ` is a good rate function on `ℝ` (`isGoodRateFunction_legendreRate`),
yet `legendreRate Λ 1 = ⊤`. -/
theorem legendreRate_literal_917_counterexample :
    ∃ (Λ : ℝ → EReal), TauCeti.Probability.IsGoodRateFunction (legendreRate Λ) ∧
      ∃ x : ℝ, legendreRate Λ x = ⊤ := by
  refine ⟨fun _ ↦ (0 : EReal), isGoodRateFunction_legendreRate ?_, 1, ?_⟩
  · simp [interior_univ]
  · simp [legendreRate_apply, VariationalAnalysis.fenchelConjugate_const_zero,
      VariationalAnalysis.charIndicator_of_notMem]

/-- Literal counterexample to the codomain `(0, ∞]` for the limiting CGF `Λ` at `main.tex:964`:
under the hypotheses of `cgf_zero_eq_zero`, `Λ 0 = 0 ∉ Set.Ioi (0 : EReal)`. -/
theorem cgf_zero_eq_zero_not_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {P : ℕ → Measure H} [∀ n, IsProbabilityMeasure (P n)] {ε : ℕ → ℝ≥0}
    {Λ : H → EReal} (hΛ0 : Tendsto (scaledLogMGF P ε 0) atTop (𝓝 (Λ 0))) :
    Λ 0 ∉ Set.Ioi (0 : EReal) := by
  rw [cgf_zero_eq_zero hΛ0, Set.mem_Ioi]
  exact lt_irrefl 0

/-- Literal counterexample to the `"strictly concave"` clause in the definition of a Legendre-type
function at `main.tex:971`: `Λ(t) = t^2 / 2` belongs to `Γ₀(ℝ)`, is essentially smooth (and
Legendre-type), and is strictly convex on `interior {t | Λ t ≠ ⊤} = univ`, yet is not strictly
concave (since `(Λ 0 + Λ 2) / 2 = 1 > 1 / 2 = Λ 1`). -/
theorem legendre_type_literal_971_counterexample :
    let Λ : ℝ → EReal := fun t ↦ ((t ^ 2 / 2 : ℝ) : EReal)
    VariationalAnalysis.InGamma0 Λ ∧
      VariationalAnalysis.IsEssentiallySmooth Λ ∧
      VariationalAnalysis.IsRockafellarEssentiallySmooth Λ ∧
      VariationalAnalysis.IsLegendre Λ ∧
      interior {t : ℝ | Λ t ≠ ⊤} = Set.univ ∧
      StrictConvexOn ℝ (interior {t : ℝ | Λ t ≠ ⊤}) (fun t ↦ (Λ t).toReal) ∧
      ¬ StrictConcaveOn ℝ (interior {t : ℝ | Λ t ≠ ⊤}) (fun t ↦ (Λ t).toReal) := by
  intro Λ
  have hΛ_eq : Λ = (VariationalAnalysis.halfNormSq : ℝ → EReal) := by
    funext t
    simp only [Λ, VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs,
      EReal.coe_eq_coe_iff]
    ring
  have hint : interior {t : ℝ | Λ t ≠ ⊤} = Set.univ := by simp [Λ, interior_univ]
  refine ⟨by rw [hΛ_eq]; exact VariationalAnalysis.inGamma0_halfNormSq,
    by rw [hΛ_eq]; exact VariationalAnalysis.isEssentiallySmooth_halfNormSq,
    by rw [hΛ_eq]; exact VariationalAnalysis.isRockafellarEssentiallySmooth_halfNormSq,
    by rw [hΛ_eq]; exact VariationalAnalysis.isLegendre_halfNormSq, hint, ?_, ?_⟩
  · rw [hint]
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [Λ, EReal.toReal_coe, smul_eq_mul]
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hid : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        (a * b / 2) * (x - y) ^ 2 := by
      linear_combination (a * x ^ 2 / 2 + b * y ^ 2 / 2) * hab.symm
    linarith [mul_pos (div_pos (mul_pos ha hb) zero_lt_two) hsq]
  · intro hcc
    have hlt := hcc.2 (by rw [hint]; exact mem_univ (0 : ℝ))
      (by rw [hint]; exact mem_univ (2 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [Λ, EReal.toReal_coe, smul_eq_mul] at hlt
    norm_num at hlt

end ErrataCounterexamples

end Papers.arxiv_2310_02899
