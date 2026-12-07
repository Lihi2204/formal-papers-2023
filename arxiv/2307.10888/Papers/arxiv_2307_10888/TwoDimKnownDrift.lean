module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v2), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2307_10888.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Variance

/-!
# Two-Dimensional Known-Drift Diffusion Tests (`arXiv:2307.10888v2`, Sections 3.1–3.2)

Formalization under standard Lean axioms of Sections 3.1–3.2 and the 2D Appendix proofs of
`arXiv:2307.10888v2`:

* `prop:P`: mutual independence and bivariate diagonal Gaussian law of `centeredIncr2D`.
* `prop:law_of_determinant`: exact exponential law of `√(pairDetSq2D)`, density, CDF, mean
  `2 σ₁² σ₂²`, second moment `24 σ₁⁴ σ₂⁴`, and variance `20 σ₁⁴ σ₂⁴`, plus a counterexample for
  the literal squared-entry difference `literalPairDiffSq2D`.
* `prop:u_exp`, `thm:sub_gaussian`, `thm:chebyshev_bound`: lower sub-Gaussian tail bound
  (`0 ≤ t`) and upper Chebyshev tail bound (`0 < t`) for `statCentered2D`, plus counterexamples
  when `t < 0` or `t ≤ 0`.
* `thm:2d_test`: Type I error `≤ α` and Type II error `≤ β` for `testCentered2DReject`.

## Main declarations

* `Papers.«arxiv-2307.10888».iIndepFun_centeredIncr2D`, `hasLaw_centeredIncr2D`,
  `iIndepFun_pairDetSq2D`, `exists_literalPairDiffSq2D_counterexample`.
* `Papers.«arxiv-2307.10888».hasPDF_pairDetSq2D`, `pdf_pairDetSq2D`, `integral_pairDetSq2D`,
  `variance_pairDetSq2D`, `measureReal_pairDetSq2D_le`, `measureReal_pairDetSq2D_le_of_neg`.
* `Papers.«arxiv-2307.10888».prop_u_exp`, `measureReal_statCentered2D_sub_mean_le_neg`,
  `exists_sub_gaussian_neg_t_counterexample`, `measureReal_statCentered2D_sub_mean_ge_le`,
  `exists_chebyshev_bound_nonpos_t_counterexample`.
* `Papers.«arxiv-2307.10888».measureReal_testCentered2DReject_le_alpha`,
  `measureReal_not_testCentered2DReject_le_beta`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v2`):
  `prop:P` (L583–L588), `prop:law_of_determinant` (L609–L625, Appendix L988–L1011),
  `thm:sub_gaussian` / `thm:chebyshev_bound` (L630–L644, Appendix L1031–L1094), `prop:u_exp`
  (L1016–L1028), and `thm:2d_test` (L655–L713).

## Formalization notes

* On L591, `literalPairDiffSq2D` has expectation `0` and `P(≤ 0) = 1/2`
  (`exists_literalPairDiffSq2D_counterexample`); `prop:law_of_determinant` holds for the squared
  determinant `pairDetSq2D` (also guarded by `0 ≤ x` in the CDF).
* Concentration bounds in `thm:sub_gaussian` / `thm:chebyshev_bound` require `0 ≤ t` and `0 < t`
  respectively (`exists_sub_gaussian_neg_t_counterexample`,
  `exists_chebyshev_bound_nonpos_t_counterexample`) and even `n ≥ 2`.
* In `thm:2d_test` (L660), the Chebyshev threshold controls Type I error by `≤ α` (level `α`)
  rather than `= α`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2307_10888

/-! ### Increment laws and independence (`prop:P`) -/

section PropP

private def σCoord (σ₁ σ₂ : ℝ) : Fin 2 → ℝ := ![σ₁, σ₂]

@[simp]
private lemma σCoord_zero (σ₁ σ₂ : ℝ) : σCoord σ₁ σ₂ 0 = σ₁ := rfl

@[simp]
private lemma σCoord_one (σ₁ σ₂ : ℝ) : σCoord σ₁ σ₂ 1 = σ₂ := rfl

private lemma centeredIncr2D_eq_coord_normalized {Ω : Type*}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) (Δ : ℝ≥0) (m : ℕ) (i : Fin m)
    (j l : Fin 2) (ω : Ω) :
    centeredIncr2D X b Δ i j ω l =
      σCoord σ₁ σ₂ l *
        TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
          (uniformGrid Δ (2 * m)) ω ⟨2 * i.1 + j.1, by omega⟩ := by
  have h1d : IsTimeDriftSDE1D (fun t ω ↦ X t ω l) (fun ω ↦ x₀ ω l) (fun s ↦ b s l)
      (σCoord σ₁ σ₂ l) (fun t ω ↦ W t ω l) := by
    fin_cases l
    · simpa using hX.coord_zero
    · simpa using hX.coord_one
  let k : Fin (2 * m) := ⟨2 * i.1 + j.1, by omega⟩
  have hs0 : 0 ≤ (k.1 : ℝ) * (Δ : ℝ) := by positivity
  have hst : (k.1 : ℝ) * (Δ : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
    gcongr; exact_mod_cast Nat.le_succ k.1
  have hincr := h1d.increment_eq hs0 hst ω
  have hnn_s : ((k.1 : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ (2 * m) k.castSucc := by
    ext; rw [Real.coe_toNNReal _ hs0, uniformGrid_apply]; simp [k]
  have hnn_t : (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)).toNNReal = uniformGrid Δ (2 * m) k.succ := by
    ext; rw [Real.coe_toNNReal _ (hs0.trans hst), uniformGrid_apply]; simp [k]
  have hdiff : (uniformGrid Δ (2 * m) k.succ : ℝ) -
      (uniformGrid Δ (2 * m) k.castSucc : ℝ) = (Δ : ℝ) := by
    simp only [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc, NNReal.coe_mul,
      NNReal.coe_natCast]
    push_cast; ring
  rw [centeredIncr2D_apply, centeredIncr1D_apply,
    TauCeti.normalizedBrownianIncrements_apply, hdiff]
  rw [hnn_s, hnn_t] at hincr
  have hsub : X ((((2 * i.1 + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l -
      X (((2 * i.1 + j.1 : ℕ) : ℝ) * (Δ : ℝ)) ω l -
      ∫ s in (((2 * i.1 + j.1 : ℕ) : ℝ) * (Δ : ℝ))..
        ((((2 * i.1 + j.1 : ℕ) + 1 : ℕ) : ℝ) * (Δ : ℝ)), b s l =
      σCoord σ₁ σ₂ l * (W (uniformGrid Δ (2 * m) k.succ : ℝ) ω l -
        W (uniformGrid Δ (2 * m) k.castSucc : ℝ) ω l) := by
    change X (((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)) ω l - X ((k.1 : ℝ) * (Δ : ℝ)) ω l -
      ∫ s in ((k.1 : ℝ) * (Δ : ℝ))..(((k.1 + 1 : ℕ) : ℝ) * (Δ : ℝ)), b s l = _
    linarith
  rw [hsub, mul_div_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
  {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}

private lemma measurable_normalized_coord (hW : IsStandardBrownianVec W P) (Δ : ℝ≥0)
    (N : ℕ) (l : Fin 2) :
    Measurable (TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N)) :=
  TauCeti.measurable_normalizedBrownianIncrements fun s ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).measurable.comp
      (hW.measurable_eval (uniformGrid Δ N s))

private lemma measurable_centeredIncr2D_coord (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) (Δ : ℝ≥0) (i : ℕ) (j l : Fin 2) :
    Measurable (fun ω ↦ centeredIncr2D X b Δ i j ω l) := by
  have h := (measurable_const_mul (σCoord σ₁ σ₂ l)).comp
    ((measurable_pi_apply ⟨2 * i + j.1, by omega⟩).comp
      (measurable_normalized_coord hW Δ (2 * (i + 1)) l))
  convert h using 1
  funext ω
  exact centeredIncr2D_eq_coord_normalized hX Δ (i + 1) ⟨i, Nat.lt_succ_self i⟩ j l ω

private lemma hasLaw_normalized_coord (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) (l : Fin 2) (k : Fin N) :
    HasLaw (fun ω ↦ TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N) ω k) (gaussianReal 0 1) P :=
  ⟨(measurable_pi_apply k).comp (measurable_normalized_coord hW Δ N l) |>.aemeasurable, by
    have hlaw := (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements
      (uniformGrid_strictMono hΔ N)
    exact ((measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) k).comp
      (hlaw.measurePreserving (measurable_normalized_coord hW Δ N l))).map_eq⟩

private lemma iIndepFun_normalized_coord_and_l (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (N : ℕ) :
    iIndepFun (fun (p : Fin 2 × Fin N) ω ↦
      TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω p.1)
        (uniformGrid Δ N) ω p.2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Y : Fin 2 → Fin N → Ω → ℝ := fun l k ω ↦
    TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
      (uniformGrid Δ N) ω k
  have hY_meas : ∀ l k, Measurable (Y l k) := fun l k ↦
    (measurable_pi_apply k).comp (measurable_normalized_coord hW Δ N l)
  let G : Fin 2 → (ℝ≥0 → ℝ) → (Fin N → ℝ) := fun _ f k ↦
    (f (uniformGrid Δ N k.succ) - f (uniformGrid Δ N k.castSucc)) /
      √((uniformGrid Δ N k.succ : ℝ) - (uniformGrid Δ N k.castSucc : ℝ))
  have hG_meas : ∀ l : Fin 2, Measurable (G l) := fun _ ↦
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply (uniformGrid Δ N k.succ)).sub
        (measurable_pi_apply (uniformGrid Δ N k.castSucc))).div_const _
  have h1 : iIndepFun (fun l ω k ↦ Y l k ω) P :=
    (hW.coord_indep.comp G hG_meas).congr fun l ↦ Filter.Eventually.of_forall fun ω ↦ by
      ext k; simp [Y, G, TauCeti.normalizedBrownianIncrements_apply]
  have h2 : ∀ l : Fin 2, iIndepFun (Y l) P := fun l ↦ by
    have hlaw : HasLaw (fun ω k ↦ Y l k ω) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P :=
      (hW.coord_preBrownian l).hasLaw_normalizedBrownianIncrements (uniformGrid_strictMono hΔ N)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hY_meas l k).aemeasurable).mpr ?_
    rw [hlaw.map_eq]
    congr 1; funext k; exact (hasLaw_normalized_coord hW hΔ N l k).map_eq.symm
  exact iIndepFun_uncurry' hY_meas h1 h2

private lemma iIndepFun_prod_curry {ι κ β : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace β] {X : ι × κ → Ω → β} (hX : iIndepFun X P)
    (hm : ∀ p, Measurable (X p)) :
    iIndepFun (fun i ω j ↦ X (i, j) ω) P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let e : (Σ _ : ι, κ) ≃ ι × κ := Equiv.sigmaEquivProd ι κ
  have hpi : P.map (fun ω p ↦ X p ω) = Measure.pi fun p ↦ P.map (X p) :=
    hX.map_fun_eq_pi_map fun p ↦ (hm p).aemeasurable
  have he_mp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : ι, κ ↦ β) e.symm)
      (Measure.pi fun p : ι × κ ↦ P.map (X p))
      (Measure.pi fun q : Σ _ : ι, κ ↦ P.map (X (e q))) :=
    measurePreserving_piCongrLeft (fun q : Σ _ : ι, κ ↦ P.map (X (e q))) e.symm
  have hcurry := (TauCeti.measurePreserving_piCurry
    (fun (i : ι) (j : κ) ↦ P.map (X (i, j)))).comp he_mp
  have hmap_fn : P.map (fun ω i j ↦ X (i, j) ω) =
      Measure.pi fun i : ι ↦ Measure.pi fun j : κ ↦ P.map (X (i, j)) := by
    have hcomp_eq : (fun ω i j ↦ X (i, j) ω) =
        ((MeasurableEquiv.piCurry (fun _ _ ↦ β)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ ↦ β) e.symm)) ∘ (fun ω p ↦ X p ω) := by
      ext ω i j
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCurry,
        MeasurableEquiv.coe_piCongrLeft]
      rfl
    rw [hcomp_eq, ← Measure.map_map (by fun_prop) (measurable_pi_iff.mpr hm), hpi]
    exact hcurry.map_eq
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦
    (measurable_pi_iff.mpr fun j ↦ hm (i, j)).aemeasurable).mpr ?_
  rw [hmap_fn]
  congr 1; funext i
  have hproj : Measure.map (fun f : ι → κ → β ↦ f i)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ P.map (X (i, j))) =
      Measure.pi fun j ↦ P.map (X (i, j)) :=
    (measurePreserving_eval _ i).map_eq
  have hmap_i : P.map (fun ω j ↦ X (i, j) ω) =
      Measure.map (fun f : ι → κ → β ↦ f i) (P.map (fun ω i j ↦ X (i, j) ω)) := by
    rw [Measure.map_map (measurable_pi_apply i)
      (measurable_pi_iff.mpr fun i' ↦ measurable_pi_iff.mpr fun j ↦ hm (i', j))]
    rfl
  rw [hmap_i, hmap_fn, hproj]

/-- Scalar-entry mutual independence (`prop:P`, scalar form): all `4m` scalar coordinates
`(i, j, l) ↦ centeredIncr2D X b Δ i j ω l` are mutually independent under `P`. -/
theorem iIndepFun_centeredIncr2D_entries (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (m : ℕ) :
    iIndepFun (fun (q : (Fin m × Fin 2) × Fin 2) ω ↦
      centeredIncr2D X b Δ q.1.1 q.1.2 ω q.2) P := by
  let e : (Fin m × Fin 2) × Fin 2 → Fin 2 × Fin (2 * m) :=
    fun q ↦ (q.2, ⟨2 * q.1.1.1 + q.1.2.1, by omega⟩)
  have he_inj : Function.Injective e := by
    rintro ⟨⟨ai, aj⟩, al⟩ ⟨⟨bi, bj⟩, bl⟩ hab
    simp only [e, Prod.mk.injEq, Fin.ext_iff] at hab
    have h1 : al = bl := Fin.ext hab.1
    have h2 : ai.1 = bi.1 ∧ aj.1 = bj.1 := by omega
    ext <;> simp [h1, h2.1, h2.2]
  have hind := (iIndepFun_normalized_coord_and_l hW hΔ (2 * m)).precomp he_inj
  have hcomp := hind.comp (fun q x ↦ σCoord σ₁ σ₂ q.2 * x) fun _ ↦ measurable_const_mul _
  refine hcomp.congr fun q ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  exact (centeredIncr2D_eq_coord_normalized hX Δ m q.1.1 q.1.2 q.2 ω).symm

/-- **`prop:P` (vector independence)**: for any `m : ℕ`, the `2m` centered 2D increment vectors
`(i, j) ↦ centeredIncr2D X b Δ i j` (`(i, j) : Fin m × Fin 2`) are mutually independent
under `P`. -/
theorem iIndepFun_centeredIncr2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (m : ℕ) :
    iIndepFun (fun (p : Fin m × Fin 2) ω ↦ centeredIncr2D X b Δ p.1 p.2 ω) P := by
  have hcurry := iIndepFun_prod_curry (iIndepFun_centeredIncr2D_entries hX hW hΔ m)
    fun q ↦ measurable_centeredIncr2D_coord hX hW Δ q.1.1 q.1.2 q.2
  exact (hcurry.comp (fun _ x ↦ WithLp.toLp 2 x)
    (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable)).congr
    fun p ↦ Filter.Eventually.of_forall fun ω ↦ by ext l; rfl

private lemma hasLaw_centeredIncr2D_coord (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (i : ℕ) (j l : Fin 2) :
    HasLaw (fun ω ↦ centeredIncr2D X b Δ i j ω l)
      (gaussianReal 0 ⟨σCoord σ₁ σ₂ l ^ 2, sq_nonneg _⟩) P := by
  have hmul := gaussianReal_const_mul
    (hasLaw_normalized_coord hW hΔ (2 * (i + 1)) l ⟨2 * i + j.1, by omega⟩) (σCoord σ₁ σ₂ l)
  have hvar : NNReal.mk (σCoord σ₁ σ₂ l ^ 2) (sq_nonneg _) * 1 =
      ⟨σCoord σ₁ σ₂ l ^ 2, sq_nonneg _⟩ := mul_one _
  rw [mul_zero, hvar] at hmul
  exact hmul.congr (Filter.Eventually.of_forall fun ω ↦
    centeredIncr2D_eq_coord_normalized hX Δ (i + 1) ⟨i, Nat.lt_succ_self i⟩ j l ω)

/-- **`prop:P` (marginal Gaussian law on `EuclideanSpace ℝ (Fin 2)`)**: each centered 2D increment
`centeredIncr2D X b Δ i j` has law `multivariateGaussian 0 (Matrix.diagonal ![σ₁^2, σ₂^2])`. -/
theorem hasLaw_centeredIncr2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (i : ℕ) (j : Fin 2) :
    HasLaw (centeredIncr2D X b Δ i j)
      (multivariateGaussian 0 (Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2])) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let k : Fin (2 * (i + 1)) := ⟨2 * i + j.1, by omega⟩
  have hpair_ind : iIndepFun (fun (l : Fin 2) ω ↦
      TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
        (uniformGrid Δ (2 * (i + 1))) ω k) P :=
    (iIndepFun_normalized_coord_and_l hW hΔ (2 * (i + 1))).precomp
      (g := fun l : Fin 2 ↦ (l, k)) fun a b h ↦ (Prod.ext_iff.mp h).1
  have hpi : HasLaw (fun ω (l : Fin 2) ↦
      TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
        (uniformGrid Δ (2 * (i + 1))) ω k) (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P := by
    refine ⟨(measurable_pi_iff.mpr fun l ↦
      (measurable_pi_apply k).comp (measurable_normalized_coord hW Δ _ l)).aemeasurable, ?_⟩
    rw [hpair_ind.map_fun_eq_pi_map fun l ↦ (hasLaw_normalized_coord hW hΔ _ l k).aemeasurable]
    congr 1; funext l; exact (hasLaw_normalized_coord hW hΔ _ l k).map_eq
  have hstd : HasLaw (fun ω ↦ WithLp.toLp 2 fun l : Fin 2 ↦
      TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
        (uniformGrid Δ (2 * (i + 1))) ω k) (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      P := by
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    exact (hasLaw_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable).comp
      hpi
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ₁, σ₂]
  have hlin : centeredIncr2D X b Δ i j =
      fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun l : Fin 2 ↦
        TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω l)
          (uniformGrid Δ (2 * (i + 1))) ω k) + 0 := by
    ext ω l
    have hce := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) ⟨i, Nat.lt_succ_self i⟩ j l ω
    rw [add_zero]
    fin_cases l <;>
      simpa [k, L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct] using hce
  have hcov : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Lᵀ = Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [L, sq]
  rw [hlin]
  have haff := (hasLaw_map (X := fun x ↦ L.toEuclideanLin x + 0)
    (by fun_prop : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x + 0)
      ).aemeasurable).comp hstd
  rwa [TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
    map_zero, zero_add, hcov] at haff

/-- **`prop:P` (coordinate product law)**:
`(centeredIncr2D X b Δ i j · 0, centeredIncr2D X b Δ i j · 1)`
has product law `(gaussianReal 0 ⟨σ₁ ^ 2, _⟩).prod (gaussianReal 0 ⟨σ₂ ^ 2, _⟩)`. -/
theorem hasLaw_centeredIncr2D_prod (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (i : ℕ) (j : Fin 2) :
    HasLaw (fun ω ↦ (centeredIncr2D X b Δ i j ω 0, centeredIncr2D X b Δ i j ω 1))
      ((gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩).prod
        (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let i' : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hind : IndepFun (fun ω ↦ centeredIncr2D X b Δ i j ω 0)
      (fun ω ↦ centeredIncr2D X b Δ i j ω 1) P :=
    (iIndepFun_centeredIncr2D_entries hX hW hΔ (i + 1)).indepFun
      (i := ((i', j), 0)) (j := ((i', j), 1)) (by simp)
  exact hind.hasLaw_prod
    (hasLaw_centeredIncr2D_coord hX hW hΔ i j 0)
    (hasLaw_centeredIncr2D_coord hX hW hΔ i j 1)

/-- Mutual independence of the squared-determinant pair statistics `pairDetSq2D X b Δ i`
for `i : Fin m`. -/
theorem iIndepFun_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (m : ℕ) :
    iIndepFun (fun i : Fin m ↦ pairDetSq2D X b Δ i) P := by
  have hmeas_vec : ∀ p : Fin m × Fin 2, Measurable (fun ω ↦ centeredIncr2D X b Δ p.1 p.2 ω) :=
    fun p ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun l ↦ measurable_centeredIncr2D_coord hX hW Δ p.1 p.2 l)
  have hpair := iIndepFun_prod_curry (iIndepFun_centeredIncr2D hX hW hΔ m) hmeas_vec
  have hdet_meas : Measurable (fun v : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      (v 0 0 * v 1 1 - v 0 1 * v 1 0) ^ 2) := by fun_prop
  exact (hpair.comp (fun _ v ↦ (v 0 0 * v 1 1 - v 0 1 * v 1 0) ^ 2)
    (fun _ ↦ hdet_meas)).congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ by
    simp [pairDetSq2D_apply]

end PropP

/-! ### Standardized 4-Gaussian entry law for `i`-th pair -/

section PairStandardEntries

private def stdPairIdx (i : ℕ) : Fin 4 → Fin 2 × Fin (2 * (i + 1)) :=
  ![(0, ⟨2 * i, by omega⟩), (0, ⟨2 * i + 1, by omega⟩),
    (1, ⟨2 * i, by omega⟩), (1, ⟨2 * i + 1, by omega⟩)]

private def stdPairEntries {Ω : Type*} (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (Δ : ℝ≥0) (i : ℕ) (ω : Ω) (k : Fin 4) : ℝ :=
  TauCeti.normalizedBrownianIncrements (fun (t : ℝ≥0) ω ↦ W t ω (stdPairIdx i k).1)
    (uniformGrid Δ (2 * (i + 1))) ω (stdPairIdx i k).2

private lemma hasLaw_stdPairEntries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) (i : ℕ) :
    HasLaw (stdPairEntries W Δ i) (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hidx_inj : Function.Injective (stdPairIdx i) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [stdPairIdx, Fin.ext_iff]
  have hind := (iIndepFun_normalized_coord_and_l hW hΔ (2 * (i + 1))).precomp hidx_inj
  have hmeas : ∀ k : Fin 4, Measurable (fun ω ↦ stdPairEntries W Δ i ω k) := fun k ↦
    (measurable_pi_apply _).comp (measurable_normalized_coord hW Δ _ _)
  have hlaw_k : ∀ k : Fin 4, HasLaw (fun ω ↦ stdPairEntries W Δ i ω k) (gaussianReal 0 1) P :=
    fun k ↦ hasLaw_normalized_coord hW hΔ (2 * (i + 1)) (stdPairIdx i k).1 (stdPairIdx i k).2
  refine ⟨(measurable_pi_iff.mpr hmeas).aemeasurable, ?_⟩
  rw [hind.map_fun_eq_pi_map fun k ↦ (hmeas k).aemeasurable]
  congr 1; funext k; exact (hlaw_k k).map_eq

private lemma pairDetSq2D_eq_std {Ω : Type*} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (Δ : ℝ≥0) (i : ℕ) (ω : Ω) :
    pairDetSq2D X b Δ i ω =
      (σ₁ * σ₂) ^ 2 *
        (stdPairEntries W Δ i ω 0 * stdPairEntries W Δ i ω 3 -
          stdPairEntries W Δ i ω 2 * stdPairEntries W Δ i ω 1) ^ 2 := by
  let i' : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have h00 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 0 0 ω
  have h01 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 0 1 ω
  have h10 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 1 0 ω
  have h11 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 1 1 ω
  change centeredIncr2D X b (↑Δ) i 0 ω 0 = σ₁ * stdPairEntries W Δ i ω 0 at h00
  change centeredIncr2D X b (↑Δ) i 0 ω 1 = σ₂ * stdPairEntries W Δ i ω 2 at h01
  change centeredIncr2D X b (↑Δ) i 1 ω 0 = σ₁ * stdPairEntries W Δ i ω 1 at h10
  change centeredIncr2D X b (↑Δ) i 1 ω 1 = σ₂ * stdPairEntries W Δ i ω 3 at h11
  rw [pairDetSq2D_apply, h00, h01, h10, h11]; ring

private lemma literalPairDiffSq2D_eq_std {Ω : Type*} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (Δ : ℝ≥0) (i : ℕ) (ω : Ω) :
    literalPairDiffSq2D X b Δ i ω =
      (σ₁ ^ 2 * σ₂ ^ 2) *
        (stdPairEntries W Δ i ω 0 ^ 2 * stdPairEntries W Δ i ω 3 ^ 2 -
          stdPairEntries W Δ i ω 2 ^ 2 * stdPairEntries W Δ i ω 1 ^ 2) := by
  let i' : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have h00 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 0 0 ω
  have h01 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 0 1 ω
  have h10 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 1 0 ω
  have h11 := centeredIncr2D_eq_coord_normalized hX Δ (i + 1) i' 1 1 ω
  change centeredIncr2D X b (↑Δ) i 0 ω 0 = σ₁ * stdPairEntries W Δ i ω 0 at h00
  change centeredIncr2D X b (↑Δ) i 0 ω 1 = σ₂ * stdPairEntries W Δ i ω 2 at h01
  change centeredIncr2D X b (↑Δ) i 1 ω 0 = σ₁ * stdPairEntries W Δ i ω 1 at h10
  change centeredIncr2D X b (↑Δ) i 1 ω 1 = σ₂ * stdPairEntries W Δ i ω 3 at h11
  rw [literalPairDiffSq2D_apply, h00, h01, h10, h11]; ring

end PairStandardEntries

/-! ### Errata counterexample on `literalPairDiffSq2D` (L591) -/

section LiteralCounterexample

/-- Under the standing hypotheses of Section 3 (`σ₁ ≠ 0, σ₂ ≠ 0`), the literal printed formula
`literalPairDiffSq2D` (L591) is symmetric around `0`, so its expectation is `0` and
`P {literalPairDiffSq2D ≤ 0} = 1 / 2` — contradicting `prop:law_of_determinant`. -/
theorem integral_and_prob_nonpos_literalPairDiffSq2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ) (i : ℕ) :
    (∫ ω, literalPairDiffSq2D X b Δ i ω ∂P = 0) ∧
      P.real {ω | literalPairDiffSq2D X b Δ i ω ≤ 0} = 1 / 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let π₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  let F : (Fin 4 → ℝ) → ℝ := fun u ↦ (σ₁ ^ 2 * σ₂ ^ 2) * (u 0 ^ 2 * u 3 ^ 2 - u 2 ^ 2 * u 1 ^ 2)
  have hlaw : HasLaw (fun ω ↦ literalPairDiffSq2D X b Δ i ω) (π₄.map F) P := by
    have hcomp : (fun ω ↦ literalPairDiffSq2D X b Δ i ω) = F ∘ stdPairEntries W Δ i := by
      ext ω; exact literalPairDiffSq2D_eq_std hX Δ i ω
    rw [hcomp]
    exact (hasLaw_map (by fun_prop : Measurable F).aemeasurable).comp
      (hasLaw_stdPairEntries hW hΔ i)
  let σp : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσp_symm : ∀ k : Fin 4, σp.symm k = σp k := by decide
  have hσp_mp : MeasurePreserving (fun u : Fin 4 → ℝ ↦ u ∘ σp) π₄ π₄ := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ gaussianReal (0 : ℝ) 1) σp
    convert h using 1
    ext u k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, hσp_symm k]
  have hF_neg : ∀ u : Fin 4 → ℝ, F (u ∘ σp) = -F u := fun u ↦ by
    have h0 : σp 0 = 1 := by decide
    have h1 : σp 1 = 0 := by decide
    have h2 : σp 2 = 3 := by decide
    have h3 : σp 3 = 2 := by decide
    simp only [F, Function.comp_apply, h0, h1, h2, h3]; ring
  have hsym : (π₄.map F).map (fun x : ℝ ↦ -x) = π₄.map F := by
    rw [Measure.map_map measurable_neg (by fun_prop)]
    have hfun : (fun x : ℝ ↦ -x) ∘ F = F ∘ (fun u : Fin 4 → ℝ ↦ u ∘ σp) := by
      ext u; exact (hF_neg u).symm
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hσp_mp.map_eq]
  have hint_eq : ∫ ω, literalPairDiffSq2D X b Δ i ω ∂P = 0 := by
    rw [hlaw.integral_eq]
    have hneg : ∫ x, x ∂(π₄.map F) = -(∫ x, x ∂(π₄.map F)) := by
      calc ∫ x, x ∂(π₄.map F)
          = ∫ x, x ∂((π₄.map F).map (fun x : ℝ ↦ -x)) := by rw [hsym]
        _ = ∫ x, -x ∂(π₄.map F) :=
            integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
        _ = -(∫ x, x ∂(π₄.map F)) := integral_neg _
    linarith
  refine ⟨hint_eq, ?_⟩
  let μ : Measure ℝ := π₄.map F
  have hprob_μ : IsProbabilityMeasure μ := inferInstance
  have hcdf_eq : μ.real (Iic 0) = μ.real (Ici 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic 0 = Ici 0 := by ext x; simp [mem_Ici]
    dsimp only [μ]; conv_lhs => rw [← hsym]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic, hpre]
  let γ : Measure ℝ := gaussianReal 0 1
  have hγ_null : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hzero_null : μ {0} = 0 := by
    rw [Measure.map_apply (by fun_prop : Measurable F) (measurableSet_singleton 0)]
    have hset : F ⁻¹' {0} = TauCeti.finFourArrow ⁻¹'
        {p : ℝ × ℝ × ℝ × ℝ | p.1 ^ 2 * p.2.2.2 ^ 2 = p.2.2.1 ^ 2 * p.2.1 ^ 2} := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, F,
        TauCeti.finFourArrow_apply, mul_eq_zero, pow_eq_zero_iff two_ne_zero, hσ₁, hσ₂,
        or_self, false_or, sub_eq_zero]
    have hmeas_p : MeasurableSet
        {p : ℝ × ℝ × ℝ × ℝ | p.1 ^ 2 * p.2.2.2 ^ 2 = p.2.2.1 ^ 2 * p.2.1 ^ 2} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hmp4 := (TauCeti.measurePreserving_finFourArrow γ).measure_preimage
      hmeas_p.nullMeasurableSet
    rw [hset, hmp4, Measure.prod_apply_symm hmeas_p]
    have hae_q : ∀ᵐ q : ℝ × ℝ × ℝ ∂(γ.prod (γ.prod γ)), q.2.2 ≠ 0 := by
      have hproj : MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (γ.prod (γ.prod γ)) γ :=
        measurePreserving_snd.comp measurePreserving_snd
      rw [ae_iff]
      have hpre0 : {q : ℝ × ℝ × ℝ | ¬ q.2.2 ≠ 0} = (fun q : ℝ × ℝ × ℝ ↦ q.2.2) ⁻¹' {0} := by
        ext q; simp
      rw [hpre0, hproj.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
      exact measure_singleton 0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_q] with q hq
    have hinner : {x₀ : ℝ | x₀ ^ 2 * q.2.2 ^ 2 = q.2.1 ^ 2 * q.1 ^ 2} =
        {q.2.1 * q.1 / q.2.2, -(q.2.1 * q.1 / q.2.2)} := by
      ext x₀
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      have hsq : x₀ ^ 2 * q.2.2 ^ 2 = (x₀ * q.2.2) ^ 2 := by ring
      have hsq' : q.2.1 ^ 2 * q.1 ^ 2 = (q.2.1 * q.1) ^ 2 := by ring
      rw [hsq, hsq', sq_eq_sq_iff_eq_or_eq_neg]
      constructor <;> rintro (h | h)
      · left; exact eq_div_of_mul_eq hq h
      · right; rw [← neg_div, eq_div_iff hq]; linarith
      · left; rw [h, div_mul_cancel₀ _ hq]
      · right; rw [h, neg_mul, div_mul_cancel₀ _ hq]
    change γ {x₀ : ℝ | x₀ ^ 2 * q.2.2 ^ 2 = q.2.1 ^ 2 * q.1 ^ 2} = 0
    rw [hinner]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hunion : μ.real (Iic 0) + μ.real (Ici 0) = μ.real univ + μ.real {0} := by
    rw [← measureReal_union_add_inter measurableSet_Ici, Iic_union_Ici, Iic_inter_Ici, Icc_self]
  have hzero_real : μ.real {0} = 0 := by simp [measureReal_def, hzero_null]
  rw [hlaw.measureReal_eq measurableSet_Iic]
  change μ.real (Iic 0) = 1 / 2
  rw [hcdf_eq, probReal_univ, hzero_real] at hunion
  linarith

/-- Concrete finite witness (`n = 2, Δ = 1, σ₁ = σ₂ = 1, b = 0`) refuting the literal printed
entry-wise squared formula `literalPairDiffSq2D` (L591). -/
theorem exists_literalPairDiffSq2D_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)),
      IsTimeDriftSDE2D X 0 0 1 1 W ∧ IsStandardBrownianVec W P ∧
        (∫ ω, literalPairDiffSq2D X 0 1 0 ω ∂P = 0) ∧
        P.real {ω | literalPairDiffSq2D X 0 1 0 ω ≤ 0} = 1 / 2 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  have hX : IsTimeDriftSDE2D W 0 0 1 1 W :=
    isTimeDriftSDE2D_iff.mpr ⟨fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ ↦ by simp⟩
  exact ⟨Ω, mΩ, P, W, W, hX, hW,
    integral_and_prob_nonpos_literalPairDiffSq2D one_ne_zero one_ne_zero hX hW zero_lt_one 0⟩

end LiteralCounterexample

/-! ### Exact law, density, CDF, and moments of `pairDetSq2D` (`prop:law_of_determinant`) -/

section LawOfDeterminant

private lemma integral_exp_neg_sq_div_two_sub_gaussianReal {x : ℝ} (hx : 0 < x) :
    ∫ u : ℝ, Real.exp (-x ^ 2 / (2 * u ^ 2)) ∂gaussianReal 0 1 = Real.exp (-x) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ u : ℝ, gaussianPDFReal 0 1 u * Real.exp (-x ^ 2 / (2 * u ^ 2)) =
      (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2 - x ^ 2 / (2 * u ^ 2)) := fun u ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [smul_eq_mul, hpdf, integral_const_mul]
  let f : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 / 2 - x ^ 2 / (2 * u ^ 2))
  have hcomp : ∫ u : ℝ, f u = 2 * ∫ u in Ioi (0 : ℝ), f u := by
    have hf_abs : (fun u : ℝ ↦ f |u|) = f := by ext u; simp [f, sq_abs]
    conv_lhs => rw [← hf_abs]
    exact integral_comp_abs (f := f)
  let φ : ℝ → ℝ := fun u ↦ u ^ 2 / x
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext v; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ div_pos (sq_pos_of_pos hu) hx, fun hv ↦
      ⟨√(v * x), Real.sqrt_pos.mpr (mul_pos hv hx), by
        rw [Real.sq_sqrt (mul_pos hv hx).le, mul_div_cancel_right₀ _ hx.ne']⟩⟩
  have hφ_inj : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hsq : u₁ ^ 2 = u₂ ^ 2 := by
      have h := congrArg (· * x) heq
      simpa [φ, div_mul_cancel₀ _ hx.ne'] using h
    exact (sq_eq_sq₀ hu₁.le hu₂.le).mp hsq
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (2 * u / x) (Ioi 0) u := fun u _ ↦
    ((hasDerivAt_pow 2 u).div_const x).hasDerivWithinAt.congr_deriv (by ring)
  let hB : ℝ → ℝ := fun v ↦ v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(x / 2) * (v + v⁻¹))
  have hjac : ∫ v in Ioi (0 : ℝ), hB v = ∫ u in Ioi (0 : ℝ), |2 * u / x| • hB (φ u) := by
    conv_lhs => rw [← hφ_img]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj hB
  have hcongr_u : Set.EqOn (fun u : ℝ ↦ |2 * u / x| • hB (φ u))
      (fun u : ℝ ↦ (2 / √x) * f u) (Ioi 0) := fun u hu ↦ by
    have hu0 : 0 < u := hu
    dsimp only
    rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos two_pos hu0) hx)]
    simp only [hB, φ, f]
    have hrpow : (u ^ 2 / x) ^ ((1 / 2 : ℝ) - 1) = √x / u := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (div_nonneg (sq_nonneg u) hx.le), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu0.le, inv_div]
    have hpre : (2 * u / x) * (√x / u) = 2 / √x := by
      field_simp [hu0.ne', hx.ne', (Real.sqrt_pos.mpr hx).ne']
      rw [Real.sq_sqrt hx.le]
    have hexp_eq : -(x / 2) * (u ^ 2 / x + (u ^ 2 / x)⁻¹) =
        -u ^ 2 / 2 - x ^ 2 / (2 * u ^ 2) := by
      field_simp [hx.ne', hu0.ne']; ring
    rw [hrpow, ← mul_assoc, hpre, hexp_eq]
  have hint_B : ∫ v in Ioi (0 : ℝ), hB v = 2 * √(π / (2 * x)) * Real.exp (-x) := by
    have h1 : (1 / 2 : ℝ) * ∫ v in Ioi (0 : ℝ), hB v = √(π / (2 * x)) * Real.exp (-x) :=
      (Real.besselK_eq_basset_integral (1 / 2) hx).symm.trans (Real.besselK_one_half hx)
    linarith
  have hint_f_val : ∫ u in Ioi (0 : ℝ), f u = √(π / 2) * Real.exp (-x) := by
    have h2 : (2 / √x) * ∫ u in Ioi (0 : ℝ), f u = 2 * √(π / (2 * x)) * Real.exp (-x) := by
      rw [← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi hcongr_u, ← hjac,
        hint_B]
    have hsqrt_rel : √x * √(π / (2 * x)) = √(π / 2) := by
      rw [← Real.sqrt_mul hx.le]; congr 1; field_simp [hx.ne']
    have h3 : ∫ u in Ioi (0 : ℝ), f u = √x * √(π / (2 * x)) * Real.exp (-x) := by
      have hne : (2 / √x) ≠ 0 := div_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne'
      calc ∫ u in Ioi (0 : ℝ), f u
          = (√x / 2) * ((2 / √x) * ∫ u in Ioi (0 : ℝ), f u) := by field_simp
        _ = (√x / 2) * (2 * √(π / (2 * x)) * Real.exp (-x)) := by rw [h2]
        _ = √x * √(π / (2 * x)) * Real.exp (-x) := by ring
    rwa [hsqrt_rel] at h3
  rw [hcomp, hint_f_val]
  have hnorm_const : (√(2 * π))⁻¹ * (2 * √(π / 2)) = 1 := by
    have heq : 2 * √(π / 2) = √(2 * π) := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring)
    rw [heq, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  calc (√(2 * π))⁻¹ * (2 * (√(π / 2) * Real.exp (-x)))
      = ((√(2 * π))⁻¹ * (2 * √(π / 2))) * Real.exp (-x) := by ring
    _ = Real.exp (-x) := by rw [hnorm_const, one_mul]

private lemma hasLaw_sqrt_mul_sq_exp_gaussianReal :
    HasLaw (fun p : ℝ × ℝ ↦ √(p.1 * p.2 ^ 2)) (expMeasure 1)
      ((expMeasure (1 / 2)).prod (gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let ε : Measure ℝ := expMeasure (1 / 2)
  have : IsProbabilityMeasure ε := isProbabilityMeasure_expMeasure (by norm_num)
  have : IsProbabilityMeasure γ := inferInstance
  let μ₀ : Measure (ℝ × ℝ) := ε.prod γ
  have : IsProbabilityMeasure μ₀ := inferInstance
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let F : ℝ × ℝ → ℝ := fun p ↦ √(p.1 * p.2 ^ 2)
  have hF_meas : Measurable F := by fun_prop
  refine ⟨hF_meas.aemeasurable, Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)⟩
  have hc_compl : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ),
      cdf ν x = 1 - ν.real (Ioi x) := fun ν _ x ↦ by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  rw [hc_compl (μ₀.map F) x, hc_compl (expMeasure 1) x,
    map_measureReal_apply hF_meas measurableSet_Ioi,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos x]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpre : F ⁻¹' Ioi x = univ := by
      ext p; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact hx.trans_le (Real.sqrt_nonneg _)
    rw [hpre, probReal_univ, ite_eq_right_iff.mpr (fun h ↦ absurd hx (not_lt.mpr h))]
  · have hae1 : ∀ᵐ p : ℝ × ℝ ∂μ₀, 0 < p.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure _)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂μ₀, p.2 ≠ 0 := by
      have hnull : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
      have hae_γ : ∀ᵐ a : ℝ ∂γ, a ≠ 0 :=
        ae_iff.mpr (by rw [show {a : ℝ | ¬a ≠ 0} = {0} by ext a; simp]; exact measure_singleton 0)
      exact measurePreserving_snd.quasiMeasurePreserving.ae hae_γ
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂μ₀, p ∈ F ⁻¹' Ioi 0 := by
      filter_upwards [hae1, hae2] with p hp1 hp2
      exact Real.sqrt_pos.mpr (mul_pos hp1 (sq_pos_of_ne_zero hp2))
    have hfull : μ₀ (F ⁻¹' Ioi 0) = 1 :=
      prob_compl_eq_zero_iff (hF_meas measurableSet_Ioi) |>.mp (ae_iff.mp hae_pos)
    have hpre0 : (fun p : ℝ × ℝ ↦ √(p.1 * p.2 ^ 2)) ⁻¹' Ioi 0 = F ⁻¹' Ioi 0 := rfl
    rw [measureReal_def, hpre0, hfull]; simp
  · have hset : F ⁻¹' Ioi x = {p : ℝ × ℝ | x ^ 2 < p.1 * p.2 ^ 2} := by
      ext p; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, F]
      refine ⟨fun h ↦ ?_, fun h ↦ Real.lt_sqrt_of_sq_lt h⟩
      have hsq := pow_lt_pow_left₀ h hx.le two_ne_zero
      have hnn : 0 ≤ p.1 * p.2 ^ 2 := by
        by_contra! hneg; have h0 := Real.sqrt_eq_zero'.mpr hneg.le; linarith
      rwa [Real.sq_sqrt hnn] at hsq
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | x ^ 2 < p.1 * p.2 ^ 2} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hmeas_val : μ₀ (F ⁻¹' Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
      rw [hset, Measure.prod_apply_symm hmeas_set]
      have hnull : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
      have hae_γ : ∀ᵐ u : ℝ ∂γ, u ≠ 0 := ae_iff.mpr (by simp [measure_singleton])
      have hae_eq : (fun u : ℝ ↦ ε ((fun r ↦ (r, u)) ⁻¹' {p | x ^ 2 < p.1 * p.2 ^ 2})) =ᵐ[γ]
          (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * u ^ 2)))) := by
        filter_upwards [hae_γ] with u hu
        have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        have hslice : ((fun r ↦ (r, u)) ⁻¹' {p : ℝ × ℝ | x ^ 2 < p.1 * p.2 ^ 2}) =
            Ioi (x ^ 2 / u ^ 2) := by
          ext r; simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, div_lt_iff₀ hu2]
        rw [hslice, TauCeti.Probability.measure_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2),
          ite_eq_left_iff.mpr (fun h ↦ absurd (div_nonneg (sq_nonneg x) hu2.le) h)]
        congr 2; ring
      have hint_g : Integrable (fun u : ℝ ↦ Real.exp (-x ^ 2 / (2 * u ^ 2))) γ :=
        Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
              (mul_nonneg two_pos.le (sq_nonneg u)))
      rw [lintegral_congr_ae hae_eq,
        ← ofReal_integral_eq_lintegral_ofReal hint_g
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
        integral_exp_neg_sq_div_two_sub_gaussianReal hx]
    rw [measureReal_def, hmeas_val, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h), one_mul]

private lemma hasLaw_abs_det_pi_gaussianReal :
    HasLaw (fun u : Fin 4 → ℝ ↦ |u 0 * u 3 - u 2 * u 1|) (expMeasure 1)
      (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) := by
  classical
  let γ : Measure ℝ := gaussianReal 0 1
  let γ₂ : Measure (ℝ × ℝ) := γ.prod γ
  have : IsProbabilityMeasure γ := inferInstance
  have : IsProbabilityMeasure γ₂ := inferInstance
  have : IsProbabilityMeasure (expMeasure (1 / 2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  refine ⟨(by fun_prop : Measurable fun u : Fin 4 → ℝ ↦ |u 0 * u 3 - u 2 * u 1|).aemeasurable,
    ?_⟩
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ |p.1.1 * p.2.2 - p.1.2 * p.2.1|
  have hcomp_D : (fun u : Fin 4 → ℝ ↦ |u 0 * u 3 - u 2 * u 1|) =
      D ∘ TauCeti.finFourArrowPairPair := by ext u; simp [D]
  rw [hcomp_D, ← Measure.map_map (by fun_prop : Measurable D)
    TauCeti.finFourArrowPairPair.measurable,
    (TauCeti.measurePreserving_finFourArrowPairPair γ).map_eq]
  have hchi2 : γ₂.map (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) = expMeasure (1 / 2) := by
    have hcomp2 : (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) ∘ MeasurableEquiv.finTwoArrow =
        fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 := by ext y; simp [Fin.sum_univ_two]
    dsimp only [γ₂]
    rw [← (measurePreserving_finTwoArrow γ).map_eq,
      Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
      hcomp2, TauCeti.Probability.map_sum_sq_pi_gaussianReal 1]
    simp [TauCeti.Probability.chiSquaredMeasure_two]
  have heq_map : (γ₂.prod γ₂).map D =
      ((expMeasure (1 / 2)).prod γ).map (fun q : ℝ × ℝ ↦ √(q.1 * q.2 ^ 2)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop : Measurable D) hs,
      Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply_symm (hs.preimage (by fun_prop : Measurable D))]
    have hinner_eq : ∀ w : ℝ × ℝ,
        γ₂ ((fun z : ℝ × ℝ ↦ (z, w)) ⁻¹' (D ⁻¹' s)) =
          γ {u : ℝ | √((w.1 ^ 2 + w.2 ^ 2) * u ^ 2) ∈ s} := fun w ↦ by
      let r : ℝ := w.1 ^ 2 + w.2 ^ 2
      by_cases hr : r = 0
      · have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
        have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
        have h1 : ((fun z : ℝ × ℝ ↦ (z, w)) ⁻¹' (D ⁻¹' s)) = if (0 : ℝ) ∈ s then univ else ∅ := by
          ext z; simp [D, hw1, hw2]
        have h2 : {u : ℝ | √((w.1 ^ 2 + w.2 ^ 2) * u ^ 2) ∈ s} =
            if (0 : ℝ) ∈ s then univ else ∅ := by ext u; simp [hw1, hw2]
        rw [h1, h2]; split_ifs <;> simp
      · have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr)
        let a : ℝ := w.2 / √r
        let b : ℝ := -w.1 / √r
        have hab : a ^ 2 + b ^ 2 = 1 := by
          simp only [a, b, div_pow, neg_sq, ← add_div, Real.sq_sqrt hr_pos.le]
          rw [add_comm (w.2 ^ 2) (w.1 ^ 2)]; exact div_self hr_pos.ne'
        have hval : ∀ z : ℝ × ℝ, D (z, w) = √(r * (a * z.1 + b * z.2) ^ 2) := fun z ↦ by
          have hlin_z : z.1 * w.2 - z.2 * w.1 = √r * (a * z.1 + b * z.2) := by
            simp only [a, b]; field_simp [(Real.sqrt_pos.mpr hr_pos).ne']; ring
          rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq_eq_abs,
            ← abs_of_nonneg (Real.sqrt_nonneg r), ← abs_mul, ← hlin_z]
        have hpre_lin : (fun z : ℝ × ℝ ↦ (z, w)) ⁻¹' (D ⁻¹' s) =
            (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2) ⁻¹' {u : ℝ | √(r * u ^ 2) ∈ s} := by
          ext z; simp only [mem_preimage, mem_ofPred_eq, hval z]
        have hlin_m : Measurable (fun z : ℝ × ℝ ↦ a * z.1 + b * z.2) :=
          (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
        have hs_m : MeasurableSet {u : ℝ | √(r * u ^ 2) ∈ s} := hs.preimage (by fun_prop)
        rw [hpre_lin, ← Measure.map_apply hlin_m hs_m,
          TauCeti.Probability.gaussianReal_map_linear_combination a b hab]
    simp_rw [hinner_eq]
    have hmeas_prod : MeasurableSet
        {q : (ℝ × ℝ) × ℝ | √((q.1.1 ^ 2 + q.1.2 ^ 2) * q.2 ^ 2) ∈ s} :=
      hs.preimage (by fun_prop)
    have hprod_lhs : (∫⁻ w : ℝ × ℝ, γ {u : ℝ | √((w.1 ^ 2 + w.2 ^ 2) * u ^ 2) ∈ s} ∂γ₂) =
        (γ₂.prod γ) {q : (ℝ × ℝ) × ℝ | √((q.1.1 ^ 2 + q.1.2 ^ 2) * q.2 ^ 2) ∈ s} := by
      rw [Measure.prod_apply hmeas_prod]; rfl
    have hpm : Measurable (Prod.map (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) (id : ℝ → ℝ)) :=
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).prodMap measurable_id
    have hmap_prod : ((γ₂.map (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2)).prod γ) =
        (γ₂.prod γ).map (Prod.map (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) id) := by
      rw [← Measure.map_prod_map γ₂ γ (by fun_prop) measurable_id, Measure.map_id]
    rw [hprod_lhs, ← hchi2, hmap_prod, Measure.map_apply hpm (hs.preimage (by fun_prop))]; rfl
  rw [heq_map, hasLaw_sqrt_mul_sq_exp_gaussianReal.map_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
  {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ}
  {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}

/-- **`prop:law_of_determinant` (exponential square-root law)**: under `σ₁ ≠ 0` and `σ₂ ≠ 0`,
`√(pairDetSq2D X b Δ i)` has law `expMeasure (1 / |σ₁ * σ₂|)`. -/
theorem hasLaw_sqrt_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    HasLaw (fun ω ↦ √(pairDetSq2D X b Δ i ω)) (expMeasure (1 / |σ₁ * σ₂|)) P := by
  have hc : 0 < |σ₁ * σ₂| := abs_pos.mpr (mul_ne_zero hσ₁ hσ₂)
  have h1 : HasLaw (fun ω ↦ |stdPairEntries W Δ i ω 0 * stdPairEntries W Δ i ω 3 -
      stdPairEntries W Δ i ω 2 * stdPairEntries W Δ i ω 1|) (expMeasure 1) P :=
    hasLaw_abs_det_pi_gaussianReal.comp (hasLaw_stdPairEntries hW hΔ i)
  have hscale : HasLaw (fun ω ↦ |σ₁ * σ₂| *
      |stdPairEntries W Δ i ω 0 * stdPairEntries W Δ i ω 3 -
        stdPairEntries W Δ i ω 2 * stdPairEntries W Δ i ω 1|)
      (expMeasure (1 / |σ₁ * σ₂|)) P := by
    have hmap := (hasLaw_map (P := expMeasure 1) (X := (|σ₁ * σ₂| * ·))
      (measurable_const_mul _).aemeasurable).comp h1
    rwa [TauCeti.Probability.expMeasure_map_const_mul hc] at hmap
  refine hscale.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [pairDetSq2D_eq_std hX Δ i ω, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

/-- **`prop:law_of_determinant` (CDF, non-negative `x`)**:
for `0 ≤ x`, `P.real {ω | pairDetSq2D X b Δ i ω ≤ x} = 1 - exp (-√(x / (σ₁² σ₂²)))`. -/
theorem measureReal_pairDetSq2D_le (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | pairDetSq2D X b Δ i ω ≤ x} =
      1 - Real.exp (-√(x / (σ₁ ^ 2 * σ₂ ^ 2))) := by
  have hc : 0 < 1 / |σ₁ * σ₂| := div_pos one_pos (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂))
  have hlaw := hasLaw_sqrt_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i
  have hset : {ω | pairDetSq2D X b Δ i ω ≤ x} = {ω | √(pairDetSq2D X b Δ i ω) ≤ √x} := by
    ext ω; simp only [mem_ofPred_eq]
    exact ⟨fun h ↦ Real.sqrt_le_sqrt h, fun h ↦ by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _), Real.sq_sqrt hx] at hsq⟩
  have : IsProbabilityMeasure (expMeasure (1 / |σ₁ * σ₂|)) := isProbabilityMeasure_expMeasure hc
  rw [hset, hlaw.measureReal_eq measurableSet_Iic]
  change (expMeasure (1 / |σ₁ * σ₂|)).real (Iic (√x)) = _
  rw [← cdf_eq_real, cdf_expMeasure_eq hc (√x),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Real.sqrt_nonneg x) h)]
  congr 2
  rw [neg_inj, one_div_mul_eq_div, ← Real.sqrt_sq (abs_nonneg (σ₁ * σ₂)), sq_abs,
    ← Real.sqrt_div hx]
  congr 1; ring

/-- **`prop:law_of_determinant` (CDF, negative `x`)**: for `x < 0`,
`P.real {ω | pairDetSq2D X b Δ i ω ≤ x} = 0`. -/
theorem measureReal_pairDetSq2D_le_of_neg (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) {x : ℝ} (hx : x < 0) :
    P.real {ω | pairDetSq2D X b Δ i ω ≤ x} = 0 := by
  have h0 : {ω | pairDetSq2D X b Δ i ω ≤ x} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (by rw [pairDetSq2D_apply]; exact sq_nonneg _)
  rw [h0]; simp

/-- **`prop:law_of_determinant` (first moment)**:
`∫ ω, pairDetSq2D X b Δ i ω ∂P = 2 * σ₁ ^ 2 * σ₂ ^ 2`. -/
theorem integral_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    ∫ ω, pairDetSq2D X b Δ i ω ∂P = 2 * σ₁ ^ 2 * σ₂ ^ 2 := by
  have hc : 0 < 1 / |σ₁ * σ₂| := div_pos one_pos (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂))
  have hlaw := hasLaw_sqrt_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i
  have hsq_eq : pairDetSq2D X b Δ i = (fun r : ℝ ↦ r ^ 2) ∘ fun ω ↦ √(pairDetSq2D X b Δ i ω) := by
    ext ω; exact (Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _)).symm
  rw [hsq_eq, hlaw.integral_comp (by fun_prop), TauCeti.Probability.integral_pow_expMeasure hc 2,
    one_div, inv_pow, div_inv_eq_mul, show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial],
    show |σ₁ * σ₂| ^ 2 = σ₁ ^ 2 * σ₂ ^ 2 by rw [sq_abs]; ring]
  ring

/-- **`prop:law_of_determinant` (second moment)**:
`∫ ω, pairDetSq2D X b Δ i ω ^ 2 ∂P = 24 * σ₁ ^ 4 * σ₂ ^ 4`. -/
theorem integral_pairDetSq2D_sq (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    ∫ ω, pairDetSq2D X b Δ i ω ^ 2 ∂P = 24 * σ₁ ^ 4 * σ₂ ^ 4 := by
  have hc : 0 < 1 / |σ₁ * σ₂| := div_pos one_pos (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂))
  have hlaw := hasLaw_sqrt_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i
  have hpow4 : (fun ω ↦ pairDetSq2D X b Δ i ω ^ 2) =
      (fun r : ℝ ↦ r ^ 4) ∘ fun ω ↦ √(pairDetSq2D X b Δ i ω) := by
    ext ω
    rw [Function.comp_apply, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _)]
  rw [hpow4, hlaw.integral_comp (by fun_prop), TauCeti.Probability.integral_pow_expMeasure hc 4]
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  have habs4 : |σ₁ * σ₂| ^ 4 = σ₁ ^ 4 * σ₂ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
  rw [hfac, one_div, inv_pow, div_inv_eq_mul, habs4]; ring

/-- `pairDetSq2D X b Δ i` belongs to `L²(P)`. -/
theorem memLp_pairDetSq2D_two (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    MemLp (pairDetSq2D X b Δ i) 2 P := by
  have hc : 0 < 1 / |σ₁ * σ₂| := div_pos one_pos (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂))
  have hlaw := hasLaw_sqrt_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i
  have hint : Integrable (fun ω ↦ ‖pairDetSq2D X b Δ i ω‖ ^ 2) P := by
    have hpow4 : (fun ω ↦ ‖pairDetSq2D X b Δ i ω‖ ^ 2) =
        (fun r : ℝ ↦ r ^ 4) ∘ fun ω ↦ √(pairDetSq2D X b Δ i ω) := by
      ext ω
      rw [Function.comp_apply, Real.norm_of_nonneg (by rw [pairDetSq2D_apply]; exact sq_nonneg _),
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
        Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _)]
    rw [hpow4]
    exact hlaw.integrable_comp (f := fun r : ℝ ↦ r ^ 4)
      (TauCeti.Probability.integrable_pow_expMeasure hc 4)
  have hmeas : AEStronglyMeasurable (pairDetSq2D X b Δ i) P := by
    have hsq : pairDetSq2D X b Δ i = fun ω ↦ (√(pairDetSq2D X b Δ i ω)) ^ 2 := by
      ext ω; exact (Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _)).symm
    rw [hsq]
    exact (hlaw.aemeasurable.pow_const 2).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint

/-- **`prop:law_of_determinant` (variance)**:
`variance (pairDetSq2D X b Δ i) P = 20 * σ₁ ^ 4 * σ₂ ^ 4`. -/
theorem variance_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    variance (pairDetSq2D X b Δ i) P = 20 * σ₁ ^ 4 * σ₂ ^ 4 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [variance_eq_sub (memLp_pairDetSq2D_two hX hW hΔ hσ₁ hσ₂ i),
    integral_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i,
    show (∫ ω, (pairDetSq2D X b Δ i ^ 2) ω ∂P) = ∫ ω, pairDetSq2D X b Δ i ω ^ 2 ∂P from rfl,
    integral_pairDetSq2D_sq hX hW hΔ hσ₁ hσ₂ i]
  ring

private def pairDetPDFReal (σ₁ σ₂ x : ℝ) : ℝ :=
  if 0 < x then
    (1 / (2 * |σ₁ * σ₂| * √x)) * Real.exp (-√(x / (σ₁ ^ 2 * σ₂ ^ 2)))
  else 0

private lemma measurable_pairDetPDFReal (σ₁ σ₂ : ℝ) : Measurable (pairDetPDFReal σ₁ σ₂) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma hasLaw_pairDetSq2D_withDensity (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    HasLaw (pairDetSq2D X b Δ i)
      (volume.withDensity fun x ↦ ENNReal.ofReal (pairDetPDFReal σ₁ σ₂ x)) P := by
  have hsqrt := hasLaw_sqrt_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i
  have hsq : pairDetSq2D X b Δ i = (fun r : ℝ ↦ r ^ 2) ∘ fun ω ↦ √(pairDetSq2D X b Δ i ω) := by
    ext ω; exact (Real.sq_sqrt (by rw [pairDetSq2D_apply]; exact sq_nonneg _)).symm
  have hlaw_map : HasLaw (pairDetSq2D X b Δ i)
      ((expMeasure (1 / |σ₁ * σ₂|)).map (fun r : ℝ ↦ r ^ 2)) P := by
    rw [hsq]
    exact (hasLaw_map (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2).aemeasurable).comp hsqrt
  refine ⟨hlaw_map.aemeasurable, hlaw_map.map_eq.trans (Measure.ext fun s hs ↦ ?_)⟩
  let c : ℝ := 1 / |σ₁ * σ₂|
  have hc : 0 < c := div_pos one_pos (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂))
  have hpre_meas : MeasurableSet ((fun r : ℝ ↦ r ^ 2) ⁻¹' s) :=
    hs.preimage (measurable_id.pow_const 2)
  rw [Measure.map_apply (by fun_prop) hs,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi c,
    withDensity_apply _ hpre_meas, withDensity_apply _ hs,
    ← lintegral_indicator hpre_meas]
  have h_lhs : ∫⁻ r in Ioi (0 : ℝ), ((fun r : ℝ ↦ r ^ 2) ⁻¹' s).indicator (exponentialPDF c) r =
      ∫⁻ r in Ioi (0 : ℝ),
        ((fun r : ℝ ↦ r ^ 2) ⁻¹' s).indicator (fun r ↦ ENNReal.ofReal (c * Real.exp (-(c * r))))
          r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    by_cases hmem : r ^ 2 ∈ s
    · simp [hmem, exponentialPDF_of_nonneg hr.le]
    · simp [hmem]
  have h_rhs_ind : ∫⁻ x in s, ENNReal.ofReal (pairDetPDFReal σ₁ σ₂ x) =
      ∫⁻ x in Ioi (0 : ℝ), s.indicator (fun x ↦ ENNReal.ofReal (pairDetPDFReal σ₁ σ₂ x)) x := by
    rw [← lintegral_indicator hs, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp [hx]
    · simp [pairDetPDFReal, hx]
  rw [h_lhs, h_rhs_ind]
  have hf_img : (fun r : ℝ ↦ r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ sq_pos_of_pos hr,
      fun hx ↦ ⟨√x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩⟩
  have hf_inj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) := fun a ha b hb h ↦
    (sq_eq_sq₀ ha.le hb.le).mp h
  have hf_deriv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ r ^ 2) (2 * r) (Ioi 0) r := fun r _ ↦
    (hasDerivAt_pow 2 r).hasDerivWithinAt.congr_deriv (by ring)
  conv_rhs => rw [← hf_img]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf_deriv hf_inj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  by_cases hmem : r ^ 2 ∈ s
  · have hmem' : r ∈ (fun r : ℝ ↦ r ^ 2) ⁻¹' s := hmem
    simp only [indicator_of_mem hmem, indicator_of_mem hmem', abs_of_pos (mul_pos two_pos hr)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pairDetPDFReal, ite_eq_left_iff.mpr (fun h ↦ absurd (sq_pos_of_pos hr) h)]
    have hsqrt_r2 : √(r ^ 2) = r := Real.sqrt_sq hr.le
    have hsqrt_div : √(r ^ 2 / (σ₁ ^ 2 * σ₂ ^ 2)) = c * r := by
      dsimp only [c]
      rw [Real.sqrt_div (sq_nonneg r), hsqrt_r2, show σ₁ ^ 2 * σ₂ ^ 2 = |σ₁ * σ₂| ^ 2 by
        rw [sq_abs]; ring, Real.sqrt_sq (abs_nonneg _), one_div, div_eq_inv_mul]
    rw [hsqrt_r2, hsqrt_div]
    have hpre : 2 * r * (1 / (2 * |σ₁ * σ₂| * r)) = c := by
      dsimp only [c]; field_simp [hr.ne', (abs_pos.mpr (mul_ne_zero hσ₁ hσ₂)).ne']
    rw [← mul_assoc, hpre]
  · have hmem' : r ∉ (fun r : ℝ ↦ r ^ 2) ⁻¹' s := hmem
    simp [hmem, hmem']

/-- **`prop:law_of_determinant` (existence of Lebesgue density)**: `pairDetSq2D X b Δ i`
admits a Lebesgue probability density under `P`. -/
theorem hasPDF_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    HasPDF (pairDetSq2D X b Δ i) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_pairDetPDFReal σ₁ σ₂).ennreal_ofReal.aemeasurable
    (hasLaw_pairDetSq2D_withDensity hX hW hΔ hσ₁ hσ₂ i)

/-- **`prop:law_of_determinant` (explicit PDF)**: almost everywhere, the Lebesgue density of
`pairDetSq2D X b Δ i` is
`x ↦ (1 / (2 * |σ₁ * σ₂| * √x)) * exp (-√(x / (σ₁² σ₂²)))` for `x > 0` and `0` for `x ≤ 0`. -/
theorem pdf_pairDetSq2D (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (i : ℕ) :
    pdf (pairDetSq2D X b Δ i) P =ᵐ[volume] fun x : ℝ ↦
      if 0 < x then
        ENNReal.ofReal ((1 / (2 * |σ₁ * σ₂| * √x)) * Real.exp (-√(x / (σ₁ ^ 2 * σ₂ ^ 2))))
      else 0 := by
  have hpdf := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_pairDetPDFReal σ₁ σ₂).ennreal_ofReal.aemeasurable
    (hasLaw_pairDetSq2D_withDensity hX hW hΔ hσ₁ hσ₂ i)
  refine hpdf.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < x <;> simp [pairDetPDFReal, hx]

end LawOfDeterminant

/-! ### Exponential helper (`prop:u_exp`) & concentration (`thm:sub_gaussian`, `thm:chebyshev`) -/

section Concentration

/-- **`prop:u_exp`**: for every `u > 0`, `0 ≤ (exp (-u) + u - 1) / u ^ 2 ≤ 1 / 2`. -/
theorem prop_u_exp {u : ℝ} (hu : 0 < u) :
    0 ≤ (Real.exp (-u) + u - 1) / u ^ 2 ∧ (Real.exp (-u) + u - 1) / u ^ 2 ≤ 1 / 2 := by
  have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  refine ⟨div_nonneg (by linarith) (sq_nonneg u), ?_⟩
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x) + x - 1 - x ^ 2 / 2
  have hderiv : ∀ x : ℝ, HasDerivAt f (-Real.exp (-x) + 1 - x) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ x) 1 x := hasDerivAt_id x
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    exact ((h1.add h2).sub (hasDerivAt_const x 1)).sub h3 |>.congr_deriv (by ring)
  have hanti : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by rw [(hderiv x).deriv]; linarith [Real.add_one_le_exp (-x)]
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu.le
  have hf0 : f 0 = 0 := by simp [f]
  have hnum : Real.exp (-u) + u - 1 ≤ u ^ 2 / 2 := by
    rw [hf0] at hle; simp only [f] at hle; linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hu) two_pos]; linarith

private lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · norm_num
  · have h2 := (prop_u_exp hu_pos).2
    rw [div_le_iff₀ (sq_pos_of_pos hu_pos)] at h2; linarith

/-- **`thm:sub_gaussian` (lower sub-Gaussian tail bound, guarded by `0 ≤ t`)**:
for `2 ≤ n`, `Even n`, `σ₁ ≠ 0`, `σ₂ ≠ 0`, `0 < Δ`, and `0 ≤ t`,
`P.real {ω | statCentered2D X b n Δ ω - 2 * σ₁² σ₂² ≤ -t} ≤ exp (-(n * t² / (96 * σ₁⁴ σ₂⁴)))`. -/
theorem measureReal_statCentered2D_sub_mean_le_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≤ -t} ≤
      Real.exp (-((n : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4))) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let m : ℕ := n / 2
  have hm_eq : 2 * m = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  have hm_pos : 0 < m := by omega
  have hm_real : (m : ℝ) = (n : ℝ) / 2 := by
    have : (2 : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let μ : ℝ := 2 * σ₁ ^ 2 * σ₂ ^ 2
  let c4 : ℝ := σ₁ ^ 4 * σ₂ ^ 4
  have hc4_pos : 0 < c4 := by dsimp [c4]; positivity
  let lam : ℝ := t / (24 * c4)
  have hlam : 0 ≤ lam := div_nonneg ht (by positivity)
  let S : Fin m → Ω → ℝ := fun i ω ↦ pairDetSq2D X b Δ i ω
  have hS_ind : iIndepFun S P := iIndepFun_pairDetSq2D hX hW hΔ m
  have hS_nn : ∀ i ω, 0 ≤ S i ω := fun i ω ↦ by simp [S, pairDetSq2D_apply, sq_nonneg]
  have hS_mem : ∀ i : Fin m, MemLp (S i) 2 P := fun i ↦
    memLp_pairDetSq2D_two hX hW hΔ hσ₁ hσ₂ i
  have hS_int : ∀ i : Fin m, Integrable (S i) P := fun i ↦ (hS_mem i).integrable one_le_two
  have hS_sq_int : ∀ i : Fin m, Integrable (fun ω ↦ S i ω ^ 2) P := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hS_mem i).aestronglyMeasurable).mp (hS_mem i) |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_of_nonneg (hS_nn i ω)])
  let E : Fin m → Ω → ℝ := fun i ω ↦ Real.exp (-lam * S i ω)
  have hE_int : ∀ i : Fin m, Integrable (E i) P := fun i ↦
    Integrable.of_bound
      ((hS_mem i).aestronglyMeasurable.aemeasurable.const_mul (-lam) |>.exp).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hlam (hS_nn i ω)))
  have hE_bound : ∀ i : Fin m, ∫ ω, E i ω ∂P ≤ Real.exp (-lam * μ + 12 * lam ^ 2 * c4) :=
    fun i ↦ by
      have hpt : ∀ ω, E i ω ≤ 1 - lam * S i ω + (lam ^ 2 / 2) * S i ω ^ 2 := fun ω ↦ by
        have h := exp_neg_le_quadratic (mul_nonneg hlam (hS_nn i ω))
        have hsq : (lam * S i ω) ^ 2 / 2 = (lam ^ 2 / 2) * S i ω ^ 2 := by ring
        change Real.exp (-lam * S i ω) ≤ _
        rw [neg_mul] at *; linarith
      have hint_rhs : Integrable (fun ω ↦ 1 - lam * S i ω + (lam ^ 2 / 2) * S i ω ^ 2) P :=
        ((integrable_const (1 : ℝ)).sub ((hS_int i).const_mul lam)).add
          ((hS_sq_int i).const_mul (lam ^ 2 / 2))
      have hi_le := integral_mono (hE_int i) hint_rhs hpt
      have hi_val : ∫ ω, (1 - lam * S i ω + (lam ^ 2 / 2) * S i ω ^ 2) ∂P =
          1 - lam * μ + 12 * lam ^ 2 * c4 := by
        rw [integral_add (f := fun ω ↦ 1 - lam * S i ω) (g := fun ω ↦ (lam ^ 2 / 2) * S i ω ^ 2)
            ((integrable_const (1 : ℝ)).sub ((hS_int i).const_mul lam))
            ((hS_sq_int i).const_mul (lam ^ 2 / 2)),
          integral_sub (f := fun _ : Ω ↦ (1 : ℝ)) (g := fun ω ↦ lam * S i ω)
            (integrable_const 1) ((hS_int i).const_mul lam),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_const_mul,
          integral_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i,
          show ∫ ω, S i ω ^ 2 ∂P = 24 * c4 by
            simpa [S, c4, mul_assoc] using integral_pairDetSq2D_sq hX hW hΔ hσ₁ hσ₂ i]
        simp only [μ]; ring
      rw [hi_val] at hi_le
      exact hi_le.trans (by linarith [Real.add_one_le_exp (-lam * μ + 12 * lam ^ 2 * c4)])
  have hE_ind : iIndepFun E P := hS_ind.comp (fun _ x ↦ Real.exp (-lam * x)) (fun _ ↦ by fun_prop)
  have hprod_int : Integrable (fun ω ↦ ∏ i : Fin m, E i ω) P :=
    Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        (hE_int i).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
        have hle1 : ∀ i : Fin m, E i ω ≤ 1 := fun i ↦ by
          dsimp only [E]; rw [Real.exp_le_one_iff, neg_mul]
          exact neg_nonpos.mpr (mul_nonneg hlam (hS_nn i ω))
        calc ∏ i : Fin m, E i ω
            ≤ ∏ _i : Fin m, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun i _ ↦ hle1 i
          _ = 1 := Finset.prod_const_one)
  have hprod_eq : ∫ ω, ∏ i : Fin m, E i ω ∂P = ∏ i : Fin m, ∫ ω, E i ω ∂P :=
    hE_ind.integral_fun_prod_eq_prod_integral fun i ↦ (hE_int i).aestronglyMeasurable
  have hprod_le : ∏ i : Fin m, ∫ ω, E i ω ∂P ≤
      Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) := by
    have hnn : ∀ i : Fin m, 0 ≤ ∫ ω, E i ω ∂P := fun _ ↦
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    calc ∏ i : Fin m, ∫ ω, E i ω ∂P
        ≤ ∏ _i : Fin m, Real.exp (-lam * μ + 12 * lam ^ 2 * c4) :=
            Finset.prod_le_prod₀ (fun i _ ↦ hnn i) fun i _ ↦ hE_bound i
      _ = Real.exp ((m : ℝ) * (-lam * μ + 12 * lam ^ 2 * c4)) := by
          simp [← Real.exp_nat_mul]
      _ = Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) := by congr 1; ring
  let Y : Ω → ℝ := fun ω ↦ Real.exp (lam * (m : ℝ) * μ) * ∏ i : Fin m, E i ω
  have hY_int : Integrable Y P := hprod_int.const_mul _
  have hY_nn : 0 ≤ᵐ[P] Y := Filter.Eventually.of_forall fun ω ↦
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
  have hset_sub : {ω | statCentered2D X b n Δ ω - μ ≤ -t} ⊆
      {ω | Real.exp (lam * (m : ℝ) * t) ≤ Y ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [statCentered2D_apply, ← hm_real] at hω
    have hsum_le : ∑ i : Fin m, S i ω ≤ (m : ℝ) * (μ - t) := by
      have h1 : (1 / (m : ℝ)) * ∑ i : Fin m, S i ω ≤ μ - t := by linarith
      have h := mul_le_mul_of_nonneg_left h1 hm_real_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hm_real_pos.ne', one_mul] at h
    have hexp_eq : Y ω = Real.exp (lam * (m : ℝ) * μ - lam * ∑ i : Fin m, S i ω) := by
      simp only [Y, E, ← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
      congr 1; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [hexp_eq, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hsum_le hlam; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hY_nn hY_int (Real.exp (lam * (m : ℝ) * t))
  have hY_int_val : ∫ ω, Y ω ∂P ≤ Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) := by
    calc ∫ ω, Y ω ∂P
        = Real.exp (lam * (m : ℝ) * μ) * ∫ ω, ∏ i : Fin m, E i ω ∂P := integral_const_mul _ _
      _ ≤ Real.exp (lam * (m : ℝ) * μ) *
          Real.exp (-((m : ℝ) * lam * μ) + 12 * (m : ℝ) * lam ^ 2 * c4) :=
          mul_le_mul_of_nonneg_left (hprod_eq ▸ hprod_le) (Real.exp_nonneg _)
      _ = Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) := by rw [← Real.exp_add]; congr 1; ring
  have hprob_le : P.real {ω | statCentered2D X b n Δ ω - μ ≤ -t} ≤
      Real.exp (-lam * (m : ℝ) * t + 12 * (m : ℝ) * lam ^ 2 * c4) := by
    calc P.real {ω | statCentered2D X b n Δ ω - μ ≤ -t}
        ≤ P.real {ω | Real.exp (lam * (m : ℝ) * t) ≤ Y ω} := measureReal_mono hset_sub
      _ ≤ (∫ ω, Y ω ∂P) / Real.exp (lam * (m : ℝ) * t) :=
          (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hmarkov)
      _ ≤ Real.exp (12 * (m : ℝ) * lam ^ 2 * c4) / Real.exp (lam * (m : ℝ) * t) :=
          div_le_div_of_nonneg_right hY_int_val (Real.exp_nonneg _)
      _ = Real.exp (-lam * (m : ℝ) * t + 12 * (m : ℝ) * lam ^ 2 * c4) := by
          rw [← Real.exp_sub]; congr 1; ring
  refine hprob_le.trans_eq ?_
  congr 1; simp only [lam, hm_real, c4]; field_simp [hc4_pos.ne']; ring

/-- Counterexample showing the sign condition `0 ≤ t` in `thm:sub_gaussian` (`eq:sub_gaussian`)
is essential: for `n = 2, Δ = 1, σ₁ = σ₂ = 1, b = 0, t = -100`, the lower bound fails. -/
theorem exists_sub_gaussian_neg_t_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)),
      IsTimeDriftSDE2D X 0 0 1 1 W ∧ IsStandardBrownianVec W P ∧
        let t : ℝ := -100
        P.real {ω | statCentered2D X 0 2 1 ω - 2 * 1 ^ 2 * 1 ^ 2 ≤ -t} >
          Real.exp (-((2 : ℝ) * t ^ 2 / (96 * 1 ^ 4 * 1 ^ 4))) := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  have hX : IsTimeDriftSDE2D W 0 0 1 1 W :=
    isTimeDriftSDE2D_iff.mpr ⟨fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ ↦ by simp⟩
  refine ⟨Ω, mΩ, P, W, W, hX, hW, ?_⟩
  dsimp only
  have hval : ∀ ω, statCentered2D W 0 2 1 ω = pairDetSq2D W 0 1 0 ω := fun ω ↦ by
    rw [statCentered2D_apply]; norm_num
  have hset : {ω | statCentered2D W 0 2 1 ω - 2 * 1 ^ 2 * 1 ^ 2 ≤ -(-100)} =
      {ω | pairDetSq2D W 0 1 0 ω ≤ 102} := by
    ext ω; simp only [mem_ofPred_eq, hval ω]; constructor <;> intro h <;> linarith
  have hc_le := measureReal_pairDetSq2D_le hX hW zero_lt_one one_ne_zero one_ne_zero 0
    (by norm_num : (0 : ℝ) ≤ 102)
  rw [NNReal.coe_one] at hc_le
  rw [hset, hc_le]
  have h10 : (10 : ℝ) ≤ √(102 / (1 ^ 2 * 1 ^ 2)) := by
    rw [one_pow, mul_one, div_one]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hexp_lhs : Real.exp (-√(102 / (1 ^ 2 * 1 ^ 2))) ≤ 1 / 11 := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg h10)
    have h2 : Real.exp (-10 : ℝ) = (Real.exp 10)⁻¹ := Real.exp_neg 10
    have h3 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have h4 : (Real.exp 10)⁻¹ ≤ (11 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    linarith [h1, h2, h4]
  have hexp_rhs : Real.exp (-((2 : ℝ) * (-100) ^ 2 / (96 * 1 ^ 4 * 1 ^ 4))) ≤ 1 / 201 := by
    have h1 := Real.exp_le_exp.mpr (by norm_num :
      -((2 : ℝ) * (-100) ^ 2 / (96 * 1 ^ 4 * 1 ^ 4)) ≤ -200)
    have h2 : Real.exp (-200 : ℝ) = (Real.exp 200)⁻¹ := Real.exp_neg 200
    have h3 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    have h4 : (Real.exp 200)⁻¹ ≤ (201 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    linarith [h1, h2, h4]
  linarith

/-- **`thm:chebyshev_bound` (upper Chebyshev tail bound, guarded by `0 < t`)**:
for `2 ≤ n`, `Even n`, `σ₁ ≠ 0`, `σ₂ ≠ 0`, `0 < Δ`, and `0 < t`,
`P.real {ω | statCentered2D X b n Δ ω - 2 * σ₁² σ₂² ≥ t} ≤`
`(1 / (n / 2)) * (20 * σ₁⁴ σ₂⁴ / t²)`. -/
theorem measureReal_statCentered2D_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W)
    (hW : IsStandardBrownianVec W P) {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≥ t} ≤
      (1 / ((n : ℝ) / 2)) * (20 * σ₁ ^ 4 * σ₂ ^ 4 / t ^ 2) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let m : ℕ := n / 2
  have hm_eq : 2 * m = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
  have hm_pos : 0 < m := by omega
  have hm_real : (m : ℝ) = (n : ℝ) / 2 := by
    have : (2 : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let S : Fin m → Ω → ℝ := fun i ω ↦ pairDetSq2D X b Δ i ω
  let T : Fin m → Ω → ℝ := fun i ω ↦ S i ω - 2 * σ₁ ^ 2 * σ₂ ^ 2
  have hS_ind : iIndepFun S P := iIndepFun_pairDetSq2D hX hW hΔ m
  have hS_mem : ∀ i : Fin m, MemLp (S i) 2 P := fun i ↦
    memLp_pairDetSq2D_two hX hW hΔ hσ₁ hσ₂ i
  have hT_mem : ∀ i : Fin m, MemLp (T i) 2 P := fun i ↦ (hS_mem i).sub (memLp_const _)
  let Z : Ω → ℝ := fun ω ↦ statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2
  have hZ_eq : Z = fun ω ↦ ∑ i : Fin m, (1 / (m : ℝ)) * T i ω := by
    ext ω; dsimp only [T, S]; simp only [Z, statCentered2D_apply, ← hm_real, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hm_real_pos.ne']; ring
  have hterm : ∀ i : Fin m, MemLp (fun ω ↦ (1 / (m : ℝ)) * T i ω) 2 P := fun i ↦
    (hT_mem i).const_mul _
  have hZ_mem : MemLp Z 2 P := by
    rw [hZ_eq]
    convert memLp_finsetSum' (Finset.univ : Finset (Fin m)) (fun i _ ↦ hterm i) using 1
    ext ω; simp
  have hZ_sq_int : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hZ_mem.aestronglyMeasurable).mp hZ_mem
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    rw [hZ_eq, integral_finsetSum (s := Finset.univ)
        (f := fun i ω ↦ (1 / (m : ℝ)) * T i ω) fun i _ ↦ (hterm i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    change (1 / (m : ℝ)) * ∫ ω, (S i ω - 2 * σ₁ ^ 2 * σ₂ ^ 2) ∂P = 0
    rw [integral_sub ((hS_mem i).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i, sub_self, mul_zero]
  have hZ_var : ∫ ω, ‖Z ω‖ ^ 2 ∂P = (1 / ((n : ℝ) / 2)) * (20 * σ₁ ^ 4 * σ₂ ^ 4) := by
    have hv := variance_eq_integral hZ_mem.aemeasurable
    rw [hZ_mean] at hv
    have hv_eq : ∫ ω, ‖Z ω‖ ^ 2 ∂P = variance Z P := by
      simpa [Real.norm_eq_abs, sq_abs] using hv.symm
    have hT_ind : Pairwise fun i j ↦ IndepFun (T i) (T j) P := fun i j hij ↦
      (hS_ind.indepFun hij).comp (measurable_id.sub measurable_const)
        (measurable_id.sub measurable_const)
    rw [hv_eq, hZ_eq, TauCeti.Probability.variance_weighted_coordinate_sum
        (fun _ : Fin m ↦ (1 / (m : ℝ))) hT_mem hT_ind]
    have hvar_T : ∀ i : Fin m, variance (T i) P = 20 * σ₁ ^ 4 * σ₂ ^ 4 := fun i ↦
      (variance_sub_const (hS_mem i).aestronglyMeasurable _).trans
        (variance_pairDetSq2D hX hW hΔ hσ₁ hσ₂ i)
    simp_rw [hvar_T]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hm_real]
    field_simp [hm_real_pos.ne']
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hZ_sq_int ht
  have hreal : P.real {ω | statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≥ t} ≤
      (∫ ω, ‖Z ω‖ ^ 2 ∂P) / t ^ 2 := by
    calc P.real {ω | Z ω ≥ t}
        ≤ P.real {ω | t ≤ ‖Z ω‖} := measureReal_mono fun ω hω ↦ le_trans hω (Real.le_norm_self _)
      _ ≤ (ENNReal.ofReal ((∫ ω, ‖Z ω‖ ^ 2 ∂P) / t ^ 2)).toReal := by
          rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = (∫ ω, ‖Z ω‖ ^ 2 ∂P) / t ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg t))
  rwa [hZ_var, mul_div_assoc] at hreal

/-- Counterexample showing `0 < t` is essential in `thm:chebyshev_bound`: at `t = -10 < 0`
(`n = 2`, `σ₁ = σ₂ = 1`, `Δ = 1`, `b = 0`), `statCentered2D - 2 ≥ -2 ≥ -10` holds everywhere so
the LHS is `1`, whereas `(1 / (2 / 2)) * (20 * 1⁴ * 1⁴ / (-10)²) = 1 / 5 < 1`. -/
theorem exists_chebyshev_bound_nonpos_t_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)),
      IsTimeDriftSDE2D X 0 0 1 1 W ∧ IsStandardBrownianVec W P ∧
        let t : ℝ := -10
        P.real {ω | statCentered2D X 0 2 1 ω - 2 * 1 ^ 2 * 1 ^ 2 ≥ t} >
          (1 / ((2 : ℝ) / 2)) * (20 * 1 ^ 4 * 1 ^ 4 / t ^ 2) := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hX : IsTimeDriftSDE2D W 0 0 1 1 W :=
    isTimeDriftSDE2D_iff.mpr ⟨fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ ↦ by simp⟩
  refine ⟨Ω, mΩ, P, W, W, hX, hW, ?_⟩
  dsimp only
  have hset : {ω | statCentered2D W 0 2 1 ω - 2 * 1 ^ 2 * 1 ^ 2 ≥ (-10 : ℝ)} = Set.univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ, iff_true, ge_iff_le]
    have hnn : 0 ≤ statCentered2D W 0 2 1 ω := by
      rw [statCentered2D_apply]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ by
        rw [pairDetSq2D_apply]; exact sq_nonneg _)
    linarith
  rw [hset, probReal_univ]
  norm_num

end Concentration

/-! ### Two-dimensional known-drift test (`thm:2d_test`) -/

section Test2D

/-- **`thm:2d_test` (Type I error)**: under `H₀ : σ₁² σ₂² = σ₁₀² σ₂₀²` with `σ₁₀ ≠ 0, σ₂₀ ≠ 0`,
`2 ≤ n`, `Even n`, `0 < Δ`, and `α ∈ (0, 1)`, the test `testCentered2DReject` has Type I error
at most `α`. -/
theorem measureReal_testCentered2DReject_le_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ σ₁₀ σ₂₀ α : ℝ}
    (hσ₁₀ : σ₁₀ ≠ 0) (hσ₂₀ : σ₂₀ ≠ 0) (hH₀ : σ₁ ^ 2 * σ₂ ^ 2 = σ₁₀ ^ 2 * σ₂₀ ^ 2)
    (hα : α ∈ Ioo (0 : ℝ) 1) {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) (hW : IsStandardBrownianVec W P)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    P.real {ω | testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω} ≤ α := by
  have hprod_pos : 0 < σ₁ ^ 2 * σ₂ ^ 2 := by
    rw [hH₀]; exact mul_pos (sq_pos_of_ne_zero hσ₁₀) (sq_pos_of_ne_zero hσ₂₀)
  have hσ₁ : σ₁ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hσ₂ : σ₂ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  let t : ℝ := 2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) * √(10 / ((n : ℝ) * α))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := mul_pos (mul_pos two_pos
    (mul_pos (sq_pos_of_ne_zero hσ₁₀) (sq_pos_of_ne_zero hσ₂₀)))
    (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hn_pos hα.1)))
  have hset : {ω | testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω} =
      {ω | statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≥ t} := by
    ext ω
    simp only [mem_ofPred_eq, testCentered2DReject_iff, thresholdCentered2D_def, t, ge_iff_le]
    have h2 : 2 * σ₁ ^ 2 * σ₂ ^ 2 = 2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) := by
      calc 2 * σ₁ ^ 2 * σ₂ ^ 2 = 2 * (σ₁ ^ 2 * σ₂ ^ 2) := by ring
        _ = 2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) := by rw [hH₀]
    rw [h2]; constructor <;> intro h <;> linarith
  rw [hset]
  refine (measureReal_statCentered2D_sub_mean_ge_le hσ₁ hσ₂ hX hW hn2 hn hΔ ht_pos).trans_eq ?_
  have hsq : t ^ 2 = 4 * (σ₁₀ ^ 4 * σ₂₀ ^ 4) * (10 / ((n : ℝ) * α)) := by
    simp only [t, mul_pow]
    rw [Real.sq_sqrt (div_nonneg (by norm_num) (mul_pos hn_pos hα.1).le)]; ring
  have h4 : σ₁ ^ 4 * σ₂ ^ 4 = σ₁₀ ^ 4 * σ₂₀ ^ 4 := by
    calc σ₁ ^ 4 * σ₂ ^ 4 = (σ₁ ^ 2 * σ₂ ^ 2) ^ 2 := by ring
      _ = (σ₁₀ ^ 2 * σ₂₀ ^ 2) ^ 2 := by rw [hH₀]
      _ = σ₁₀ ^ 4 * σ₂₀ ^ 4 := by ring
  rw [hsq, mul_assoc 20 (σ₁ ^ 4) (σ₂ ^ 4), h4]
  field_simp [hn_pos.ne', hα.1.ne', hσ₁₀, hσ₂₀]; ring

/-- **`thm:2d_test` (Type II error)**: for `2 ≤ n`, `Even n`, `0 < Δ`, `α, β ∈ (0, 1)`,
`σ₁₀ ≠ 0`, `σ₂₀ ≠ 0`, `n > 24 * (-log β)`, and
`σ₁² σ₂² ≥ σ₁₀² σ₂₀² (√(10 / (n α)) + 1) / (1 - 2 √(-(6 / n) log β))`,
the Type II error `P.real {ω | ¬ testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω}` is at most `β`. -/
theorem measureReal_not_testCentered2DReject_le_beta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {x₀ : Ω → EuclideanSpace ℝ (Fin 2)}
    {b : ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ σ₂ σ₁₀ σ₂₀ α β : ℝ}
    (hσ₁₀ : σ₁₀ ≠ 0) (hσ₂₀ : σ₂₀ ≠ 0) (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) (hnβ : (n : ℝ) > 24 * (-Real.log β))
    (hH₁ : σ₁ ^ 2 * σ₂ ^ 2 ≥
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) /
        (1 - 2 * √(-(6 / (n : ℝ)) * Real.log β)))
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) (hW : IsStandardBrownianVec W P)
    {Δ : ℝ≥0} (hΔ : 0 < Δ) :
    P.real {ω | ¬ testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω} ≤ β := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have harg_nn : 0 ≤ -(6 / (n : ℝ)) * Real.log β := by
    rw [neg_mul, ← mul_neg]; exact mul_nonneg (div_nonneg (by norm_num) hn_pos.le) (by linarith)
  have hden_pos : 0 < 1 - 2 * √(-(6 / (n : ℝ)) * Real.log β) := by
    have hlt : 4 * (-(6 / (n : ℝ)) * Real.log β) < 1 := by
      have : 4 * (-(6 / (n : ℝ)) * Real.log β) = 24 * (-Real.log β) / (n : ℝ) := by ring
      rw [this, div_lt_one hn_pos]; exact hnβ
    have h2sqrt : 2 * √(-(6 / (n : ℝ)) * Real.log β) < 1 := by
      have hsq : (2 * √(-(6 / (n : ℝ)) * Real.log β)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt harg_nn]; linarith
      nlinarith [Real.sqrt_nonneg (-(6 / (n : ℝ)) * Real.log β)]
    linarith
  have hnum_pos : 0 < σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hσ₁₀) (sq_pos_of_ne_zero hσ₂₀))
      (add_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hn_pos hα.1))) one_pos)
  have hprod_pos : 0 < σ₁ ^ 2 * σ₂ ^ 2 := lt_of_lt_of_le (div_pos hnum_pos hden_pos) hH₁
  have hσ₁ : σ₁ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hσ₂ : σ₂ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  let t : ℝ := 2 * σ₁ ^ 2 * σ₂ ^ 2 - thresholdCentered2D n σ₁₀ σ₂₀ α
  have hmul_le : thresholdCentered2D n σ₁₀ σ₂₀ α ≤
      2 * (σ₁ ^ 2 * σ₂ ^ 2) * (1 - 2 * √(-(6 / (n : ℝ)) * Real.log β)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hH₁
    rw [thresholdCentered2D_def]; linarith
  have ht_ge : 4 * (σ₁ ^ 2 * σ₂ ^ 2) * √(-(6 / (n : ℝ)) * Real.log β) ≤ t := by
    simp only [t]; linarith
  have ht_nn : 0 ≤ t := le_trans
    (mul_nonneg (mul_nonneg (by norm_num) hprod_pos.le) (Real.sqrt_nonneg _)) ht_ge
  have hset : {ω | ¬ testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω} ⊆
      {ω | statCentered2D X b n Δ ω - 2 * σ₁ ^ 2 * σ₂ ^ 2 ≤ -t} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, testCentered2DReject_iff, not_le] at hω ⊢
    simp only [t]; linarith
  have hsubg := measureReal_statCentered2D_sub_mean_le_neg hσ₁ hσ₂ hX hW hn2 hn hΔ ht_nn
  have hexp_le : Real.exp (-((n : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4))) ≤ β := by
    have ht_sq : 16 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(6 / (n : ℝ)) * Real.log β) ≤ t ^ 2 := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num) hprod_pos.le) (Real.sqrt_nonneg _)) ht_ge 2
      rw [mul_pow, mul_pow, Real.sq_sqrt harg_nn] at hpow
      refine le_trans ?_ hpow; ring_nf; exact le_rfl
    have hc4 : 0 < 96 * σ₁ ^ 4 * σ₂ ^ 4 := by
      rw [mul_assoc, show σ₁ ^ 4 * σ₂ ^ 4 = (σ₁ ^ 2 * σ₂ ^ 2) ^ 2 by ring]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hprod_pos.ne')
    have harg : -Real.log β ≤ (n : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4) := by
      have heq : (n : ℝ) * (16 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(6 / (n : ℝ)) * Real.log β)) /
          (96 * σ₁ ^ 4 * σ₂ ^ 4) = -Real.log β := by
        field_simp [hn_pos.ne', hσ₁, hσ₂]; ring
      calc -Real.log β
          = (n : ℝ) * (16 * (σ₁ ^ 4 * σ₂ ^ 4) * (-(6 / (n : ℝ)) * Real.log β)) /
              (96 * σ₁ ^ 4 * σ₂ ^ 4) := heq.symm
        _ ≤ (n : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_sq hn_pos.le) hc4.le
    calc Real.exp (-((n : ℝ) * t ^ 2 / (96 * σ₁ ^ 4 * σ₂ ^ 4)))
        ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr (by linarith)
      _ = β := Real.exp_log hβ.1
  exact (measureReal_mono hset).trans (hsubg.trans hexp_le)

end Test2D

end Papers.arxiv_2307_10888
