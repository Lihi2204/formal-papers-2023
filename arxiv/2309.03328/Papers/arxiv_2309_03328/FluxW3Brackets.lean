module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeck
public import Papers.arxiv_2309_03328.OrnsteinUhlenbeckCovariance
public import Papers.arxiv_2309_03328.FluxComputation
import Papers.arxiv_2309_03328.FluxStationaryLimit
import PaperLib.Probability.Distributions.GaussianTrigonometric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Third-Order Trigonometric Gaussian Brackets for `W₃`

Gaussian Stein–Wick covariance bracket `sinCosCubeCovBracket` and two-time OU bracket
`w3PairCovBracket` for `cov[U sin X, V₁ V₂ cos Y]`, together with continuity and uniform absolute
bounds supporting the evaluation of `-⟨Ω; ∫ W₃⟩₀` in Section 2 of `arXiv:2309.03328v1`.
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

public section

noncomputable section

section W3Brackets

/-- Gaussian covariance bracket `cov[U sin X, V₁ V₂ cos Y]` for centered jointly Gaussian
`(U, V₁, V₂, X, Y)`. -/
def sinCosCubeCovBracket
    (cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (((cUX + cUY) * cV1V2 + (cV1X + cV1Y) * cUV2 + (cV2X + cV2Y) * cUV1 -
        (cUX + cUY) * (cV1X + cV1Y) * (cV2X + cV2Y)) *
      Real.exp (-(vX + 2 * cXY + vY) / 2) +
    ((cUX - cUY) * cV1V2 + (cV1X - cV1Y) * cUV2 + (cV2X - cV2Y) * cUV1 -
        (cUX - cUY) * (cV1X - cV1Y) * (cV2X - cV2Y)) *
      Real.exp (-(vX - 2 * cXY + vY) / 2)) -
  (cUX * Real.exp (-vX / 2)) * ((cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2))

theorem sinCosCubeCovBracket_def : sinCosCubeCovBracket =
    fun cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY ↦
      (1 / 2 : ℝ) *
        (((cUX + cUY) * cV1V2 + (cV1X + cV1Y) * cUV2 + (cV2X + cV2Y) * cUV1 -
            (cUX + cUY) * (cV1X + cV1Y) * (cV2X + cV2Y)) *
          Real.exp (-(vX + 2 * cXY + vY) / 2) +
        ((cUX - cUY) * cV1V2 + (cV1X - cV1Y) * cUV2 + (cV2X - cV2Y) * cUV1 -
            (cUX - cUY) * (cV1X - cV1Y) * (cV2X - cV2Y)) *
          Real.exp (-(vX - 2 * cXY + vY) / 2)) -
      (cUX * Real.exp (-vX / 2)) * ((cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2)) := by rfl

@[simp] theorem sinCosCubeCovBracket_apply
    (cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY : ℝ) :
    sinCosCubeCovBracket cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY =
      (1 / 2 : ℝ) *
        (((cUX + cUY) * cV1V2 + (cV1X + cV1Y) * cUV2 + (cV2X + cV2Y) * cUV1 -
            (cUX + cUY) * (cV1X + cV1Y) * (cV2X + cV2Y)) *
          Real.exp (-(vX + 2 * cXY + vY) / 2) +
        ((cUX - cUY) * cV1V2 + (cV1X - cV1Y) * cUV2 + (cV2X - cV2Y) * cUV1 -
            (cUX - cUY) * (cV1X - cV1Y) * (cV2X - cV2Y)) *
          Real.exp (-(vX - 2 * cXY + vY) / 2)) -
      (cUX * Real.exp (-vX / 2)) * ((cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2)) := by rfl

/-- Filter convergence for `sinCosCubeCovBracket` under pointwise convergence of all arguments. -/
theorem tendsto_sinCosCubeCovBracket {γ : Type*} {l : Filter γ}
    {fUX fUY fV1V2 fUV1 fUV2 fV1X fV1Y fV2X fV2Y gX gY fXY : γ → ℝ}
    {cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY : ℝ}
    (hUX : Tendsto fUX l (𝓝 cUX)) (hUY : Tendsto fUY l (𝓝 cUY))
    (hV1V2 : Tendsto fV1V2 l (𝓝 cV1V2)) (hUV1 : Tendsto fUV1 l (𝓝 cUV1))
    (hUV2 : Tendsto fUV2 l (𝓝 cUV2)) (hV1X : Tendsto fV1X l (𝓝 cV1X))
    (hV1Y : Tendsto fV1Y l (𝓝 cV1Y)) (hV2X : Tendsto fV2X l (𝓝 cV2X))
    (hV2Y : Tendsto fV2Y l (𝓝 cV2Y)) (hgX : Tendsto gX l (𝓝 vX))
    (hgY : Tendsto gY l (𝓝 vY)) (hXY : Tendsto fXY l (𝓝 cXY)) :
    Tendsto (fun t ↦ sinCosCubeCovBracket (fUX t) (fUY t) (fV1V2 t) (fUV1 t) (fUV2 t)
      (fV1X t) (fV1Y t) (fV2X t) (fV2Y t) (gX t) (gY t) (fXY t)) l
      (𝓝 (sinCosCubeCovBracket cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY)) := by
  simp_rw [sinCosCubeCovBracket_apply]
  have hexp {f : γ → ℝ} {b : ℝ} (hf : Tendsto f l (𝓝 b)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hf
  exact (((((((hUX.add hUY).mul hV1V2).add ((hV1X.add hV1Y).mul hUV2)).add
        ((hV2X.add hV2Y).mul hUV1)).sub
      (((hUX.add hUY).mul (hV1X.add hV1Y)).mul (hV2X.add hV2Y))).mul
        (hexp (((hgX.add (hXY.const_mul 2)).add hgY).neg.div_const 2))).add
      ((((((hUX.sub hUY).mul hV1V2).add ((hV1X.sub hV1Y).mul hUV2)).add
          ((hV2X.sub hV2Y).mul hUV1)).sub
        (((hUX.sub hUY).mul (hV1X.sub hV1Y)).mul (hV2X.sub hV2Y))).mul
          (hexp (((hgX.sub (hXY.const_mul 2)).add hgY).neg.div_const 2)))).const_mul _ |>.sub
    ((hUX.mul (hexp (hgX.neg.div_const 2))).mul
      ((hV1V2.sub (hV1Y.mul hV2Y)).mul (hexp (hgY.neg.div_const 2))))

/-- Two-time Gaussian covariance bracket for `bulkObservableOmega` (`U sin X`) at time `t` and
the `(j, l)` summand of `girsanovW3` (`V₁ V₂ cos Y`) at time `s`. -/
def w3PairCovBracket {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (α β j l : Fin N) : ℝ :=
  sinCosCubeCovBracket
    (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
      (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
    (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
      (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
    (Css (Sum.inr j) (Sum.inr j) / m j - Css (Sum.inr j) (Sum.inr l) / m l)
    (Cts (Sum.inr α) (Sum.inr j) / m α + Cts (Sum.inr β) (Sum.inr j) / m β)
    ((Cts (Sum.inr α) (Sum.inr j) / m j - Cts (Sum.inr α) (Sum.inr l) / m l) / m α +
      (Cts (Sum.inr β) (Sum.inr j) / m j - Cts (Sum.inr β) (Sum.inr l) / m l) / m β)
    (κ * (Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)))
    (κ * (Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)))
    (κ * ((Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)) / m j -
      (Cts (Sum.inl α) (Sum.inr l) - Cts (Sum.inl β) (Sum.inr l)) / m l))
    (κ * ((Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)) / m j -
      (Css (Sum.inr l) (Sum.inl j) - Css (Sum.inr l) (Sum.inl l)) / m l))
    (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
      Ctt (Sum.inl β) (Sum.inl β)))
    (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
      Css (Sum.inl l) (Sum.inl l)))
    (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
      Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l)))

theorem w3PairCovBracket_def {N : ℕ} : (@w3PairCovBracket N) = fun m κ Ctt Css Cts α β j l ↦
    sinCosCubeCovBracket
      (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
        (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
      (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
        (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
      (Css (Sum.inr j) (Sum.inr j) / m j - Css (Sum.inr j) (Sum.inr l) / m l)
      (Cts (Sum.inr α) (Sum.inr j) / m α + Cts (Sum.inr β) (Sum.inr j) / m β)
      ((Cts (Sum.inr α) (Sum.inr j) / m j - Cts (Sum.inr α) (Sum.inr l) / m l) / m α +
        (Cts (Sum.inr β) (Sum.inr j) / m j - Cts (Sum.inr β) (Sum.inr l) / m l) / m β)
      (κ * (Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)))
      (κ * (Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)))
      (κ * ((Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)) / m j -
        (Cts (Sum.inl α) (Sum.inr l) - Cts (Sum.inl β) (Sum.inr l)) / m l))
      (κ * ((Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)) / m j -
        (Css (Sum.inr l) (Sum.inl j) - Css (Sum.inr l) (Sum.inl l)) / m l))
      (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
        Ctt (Sum.inl β) (Sum.inl β)))
      (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
        Css (Sum.inl l) (Sum.inl l)))
      (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
        Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l))) := by rfl

@[simp] theorem w3PairCovBracket_apply {N : ℕ} (m : Fin N → ℝ) (κ : ℝ)
    (Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (α β j l : Fin N) :
    w3PairCovBracket m κ Ctt Css Cts α β j l =
      sinCosCubeCovBracket
        (κ * ((Ctt (Sum.inr α) (Sum.inl α) - Ctt (Sum.inr α) (Sum.inl β)) / m α +
          (Ctt (Sum.inr β) (Sum.inl α) - Ctt (Sum.inr β) (Sum.inl β)) / m β))
        (κ * ((Cts (Sum.inr α) (Sum.inl j) - Cts (Sum.inr α) (Sum.inl l)) / m α +
          (Cts (Sum.inr β) (Sum.inl j) - Cts (Sum.inr β) (Sum.inl l)) / m β))
        (Css (Sum.inr j) (Sum.inr j) / m j - Css (Sum.inr j) (Sum.inr l) / m l)
        (Cts (Sum.inr α) (Sum.inr j) / m α + Cts (Sum.inr β) (Sum.inr j) / m β)
        ((Cts (Sum.inr α) (Sum.inr j) / m j - Cts (Sum.inr α) (Sum.inr l) / m l) / m α +
          (Cts (Sum.inr β) (Sum.inr j) / m j - Cts (Sum.inr β) (Sum.inr l) / m l) / m β)
        (κ * (Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)))
        (κ * (Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)))
        (κ * ((Cts (Sum.inl α) (Sum.inr j) - Cts (Sum.inl β) (Sum.inr j)) / m j -
          (Cts (Sum.inl α) (Sum.inr l) - Cts (Sum.inl β) (Sum.inr l)) / m l))
        (κ * ((Css (Sum.inr j) (Sum.inl j) - Css (Sum.inr j) (Sum.inl l)) / m j -
          (Css (Sum.inr l) (Sum.inl j) - Css (Sum.inr l) (Sum.inl l)) / m l))
        (κ ^ 2 * (Ctt (Sum.inl α) (Sum.inl α) - 2 * Ctt (Sum.inl α) (Sum.inl β) +
          Ctt (Sum.inl β) (Sum.inl β)))
        (κ ^ 2 * (Css (Sum.inl j) (Sum.inl j) - 2 * Css (Sum.inl j) (Sum.inl l) +
          Css (Sum.inl l) (Sum.inl l)))
        (κ ^ 2 * (Cts (Sum.inl α) (Sum.inl j) - Cts (Sum.inl α) (Sum.inl l) -
          Cts (Sum.inl β) (Sum.inl j) + Cts (Sum.inl β) (Sum.inl l))) := by rfl

/-- Filter convergence of `w3PairCovBracket` under entrywise convergence of the matrices. -/
theorem tendsto_w3PairCovBracket {N : ℕ} {γ : Type*} {flt : Filter γ}
    (m : Fin N → ℝ) (κ : ℝ) {Ftt Fss Fts : γ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Ctt Css Cts : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Tendsto (fun t ↦ Ftt t x y) flt (𝓝 (Ctt x y)))
    (hss : ∀ x y, Tendsto (fun t ↦ Fss t x y) flt (𝓝 (Css x y)))
    (hts : ∀ x y, Tendsto (fun t ↦ Fts t x y) flt (𝓝 (Cts x y)))
    (α β j l : Fin N) :
    Tendsto (fun t ↦ w3PairCovBracket m κ (Ftt t) (Fss t) (Fts t) α β j l) flt
      (𝓝 (w3PairCovBracket m κ Ctt Css Cts α β j l)) := by
  simp_rw [w3PairCovBracket_apply]
  exact tendsto_sinCosCubeCovBracket
    (((((htt _ _).sub (htt _ _)).div_const _).add
      (((htt _ _).sub (htt _ _)).div_const _)).const_mul κ)
    (((((hts _ _).sub (hts _ _)).div_const _).add
      (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
    (((hss _ _).div_const _).sub ((hss _ _).div_const _))
    (((hts _ _).div_const _).add ((hts _ _).div_const _))
    (((((hts _ _).div_const _).sub ((hts _ _).div_const _)).div_const _).add
      ((((hts _ _).div_const _).sub ((hts _ _).div_const _)).div_const _))
    (((hts _ _).sub (hts _ _)).const_mul κ)
    (((hss _ _).sub (hss _ _)).const_mul κ)
    (((((hts _ _).sub (hts _ _)).div_const _).sub
      (((hts _ _).sub (hts _ _)).div_const _)).const_mul κ)
    (((((hss _ _).sub (hss _ _)).div_const _).sub
      (((hss _ _).sub (hss _ _)).div_const _)).const_mul κ)
    ((((htt _ _).sub ((htt _ _).const_mul 2)).add (htt _ _)).const_mul (κ ^ 2))
    ((((hss _ _).sub ((hss _ _).const_mul 2)).add (hss _ _)).const_mul (κ ^ 2))
    (((((hts _ _).sub (hts _ _)).sub (hts _ _)).add (hts _ _)).const_mul (κ ^ 2))

/-- Continuity of `w3PairCovBracket` under continuous matrix entries. -/
theorem continuous_w3PairCovBracket_of_cts {N : ℕ} {γ : Type*} [TopologicalSpace γ]
    (m : Fin N → ℝ) (κ : ℝ)
    {Ftt Fss Fts : γ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (htt : ∀ x y, Continuous fun a ↦ Ftt a x y)
    (hss : ∀ x y, Continuous fun a ↦ Fss a x y)
    (hts : ∀ x y, Continuous fun a ↦ Fts a x y)
    (α β j l : Fin N) :
    Continuous fun r ↦ w3PairCovBracket m κ (Ftt r) (Fss r) (Fts r) α β j l := by
  rw [continuous_iff_continuousAt]
  intro r
  exact tendsto_w3PairCovBracket m κ (fun x y ↦ (htt x y).continuousAt)
    (fun x y ↦ (hss x y).continuousAt) (fun x y ↦ (hts x y).continuousAt) α β j l

/-- Exact two-time covariance between the `(α, β)` summand of `bulkObservableOmega` at time `t`
and the `(j, l)` summand of `girsanovW3` at time `s`, expressed via `w3PairCovBracket`. -/
theorem cov_sin_cos_cube_twoTime {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t ↦ W j t ω) P) (κ : ℝ) (t s : ℝ≥0) (α β j l : Fin N) :
    let φ := ouDuhamelProcess m M ζ T W 0
    cov[fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
          Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))),
        fun ω ↦ (φ s ω).ofLp (Sum.inr j) *
          ((φ s ω).ofLp (Sum.inr j) / m j - (φ s ω).ofLp (Sum.inr l) / m l) *
          Real.cos (κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l))); P] =
      w3PairCovBracket m κ (ouSameTimeCov m M ζ T t) (ouSameTimeCov m M ζ T s)
        (ouTwoTimeCov m M ζ T t s) α β j l := by
  have := hind.isProbabilityMeasure
  intro φ
  let U : Ω → ℝ := fun ω ↦ (m α)⁻¹ * (φ t ω).ofLp (Sum.inr α) + (m β)⁻¹ * (φ t ω).ofLp (Sum.inr β)
  let V₁ : Ω → ℝ := fun ω ↦ 1 * (φ s ω).ofLp (Sum.inr j) + 0 * (φ s ω).ofLp (Sum.inr j)
  let V₂ : Ω → ℝ := fun ω ↦
    (m j)⁻¹ * (φ s ω).ofLp (Sum.inr j) + (-(m l)⁻¹) * (φ s ω).ofLp (Sum.inr l)
  let X : Ω → ℝ := fun ω ↦ κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β))
  let Y : Ω → ℝ := fun ω ↦ κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l))
  let L5 : PhaseSpace N × PhaseSpace N →ₗ[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun p ↦ (((m α)⁻¹ * p.1.ofLp (Sum.inr α) + (m β)⁻¹ * p.1.ofLp (Sum.inr β),
          1 * p.2.ofLp (Sum.inr j) + 0 * p.2.ofLp (Sum.inr j),
          (m j)⁻¹ * p.2.ofLp (Sum.inr j) + (-(m l)⁻¹) * p.2.ofLp (Sum.inr l)),
        (κ * (p.1.ofLp (Sum.inl α) - p.1.ofLp (Sum.inl β)),
          κ * (p.2.ofLp (Sum.inl j) - p.2.ofLp (Sum.inl l))))
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun r a ↦ by ext <;> simp <;> ring }
  have hG5 : HasGaussianLaw (fun ω ↦ ((U ω, V₁ ω, V₂ ω), (X ω, Y ω))) P :=
    hasGaussianLaw_ou_lin m M ζ T hW hind t s L5
  have hX_eq : X = fun ω ↦ κ * (φ t ω).ofLp (Sum.inl α) + (-κ) * (φ t ω).ofLp (Sum.inl β) := by
    ext ω; simp only [X]; ring
  have hY_eq : Y = fun ω ↦ κ * (φ s ω).ofLp (Sum.inl j) + (-κ) * (φ s ω).ofLp (Sum.inl l) := by
    ext ω; simp only [Y]; ring
  have hUm : ∫ ω, U ω ∂P = 0 := integral_ou_lin2 m M ζ T hW _ _ t t _ _
  have hV1m : ∫ ω, V₁ ω ∂P = 0 := integral_ou_lin2 m M ζ T hW _ _ s s _ _
  have hV2m : ∫ ω, V₂ ω ∂P = 0 := integral_ou_lin2 m M ζ T hW _ _ s s _ _
  have hXm : ∫ ω, X ω ∂P = 0 := by rw [hX_eq]; exact integral_ou_lin2 m M ζ T hW _ _ t t _ _
  have hYm : ∫ ω, Y ω ∂P = 0 := by rw [hY_eq]; exact integral_ou_lin2 m M ζ T hW _ _ s s _ _
  let q1 := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let q2 := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)
  let pU := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp q1
  let pV1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp q1
  let pV2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp q1
  let pX := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp q2
  let pY := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp q2
  have hUX : HasGaussianLaw (fun ω ↦ (U ω, X ω)) P := hG5.map_fun (pU.prod pX)
  have hV12Y : HasGaussianLaw (fun ω ↦ (V₁ ω, V₂ ω, Y ω)) P :=
    hG5.map_fun (pV1.prod (pV2.prod pY))
  have hUSX : MemLp (fun ω ↦ U ω * Real.sin (X ω)) 2 P :=
    memLp_ou_lin2_mul_bounded m M ζ T hW hind (m α)⁻¹ (m β)⁻¹ t t
      (Sum.inr α) (Sum.inr β) (Sum.inl α) (Sum.inl β) κ Real.continuous_sin Real.abs_sin_le_one
  have hV12CY : MemLp (fun ω ↦ V₁ ω * V₂ ω * Real.cos (Y ω)) 2 P := by
    have hcont : Continuous fun v : PhaseSpace N ↦
        (1 * v.ofLp (Sum.inr j) + 0 * v.ofLp (Sum.inr j)) *
        ((m j)⁻¹ * v.ofLp (Sum.inr j) + (-(m l)⁻¹) * v.ofLp (Sum.inr l)) *
        Real.cos (κ * (v.ofLp (Sum.inl j) - v.ofLp (Sum.inl l))) := by
      have hpr (x : Fin N ⊕ Fin N) : Continuous fun v : PhaseSpace N ↦ v.ofLp x :=
        (continuous_apply x).comp (PiLp.continuous_ofLp 2 _)
      exact (((continuous_const.mul (hpr _)).add (continuous_const.mul (hpr _))).mul
        ((continuous_const.mul (hpr _)).add (continuous_const.mul (hpr _)))).mul
        (Real.continuous_cos.comp (continuous_const.mul ((hpr _).sub (hpr _))))
    refine memLp_two_ou_of_bound m M ζ T hW hind hcont
      ⟨|(m j)⁻¹| + |(m l)⁻¹|, fun v ↦ ?_⟩ s
    have h1 : |1 * v.ofLp (Sum.inr j) + 0 * v.ofLp (Sum.inr j)| ≤ |v.ofLp (Sum.inr j)| := by
      simp
    have h2 : |(m j)⁻¹ * v.ofLp (Sum.inr j) + (-(m l)⁻¹) * v.ofLp (Sum.inr l)| ≤
        |(m j)⁻¹| * |v.ofLp (Sum.inr j)| + |(m l)⁻¹| * |v.ofLp (Sum.inr l)| :=
      (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_neg])
    have hjj : |v.ofLp (Sum.inr j)| * |v.ofLp (Sum.inr j)| ≤
        1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
      have hs : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
        Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
      nlinarith [sq_nonneg |v.ofLp (Sum.inr j)|, sq_nonneg (|v.ofLp (Sum.inr j)| - 1)]
    have hjl : |v.ofLp (Sum.inr j)| * |v.ofLp (Sum.inr l)| ≤
        1 + ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 := by
      have hsj : |v.ofLp (Sum.inr j)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
        Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr j))
      have hsl : |v.ofLp (Sum.inr l)| ^ 2 ≤ ∑ x : Fin N ⊕ Fin N, |v.ofLp x| ^ 2 :=
        Finset.single_le_sum (fun x _ ↦ sq_nonneg |v.ofLp x|) (Finset.mem_univ (Sum.inr l))
      nlinarith [sq_nonneg (|v.ofLp (Sum.inr j)| - |v.ofLp (Sum.inr l)|)]
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    rw [abs_mul]
    calc |1 * v.ofLp (Sum.inr j) + 0 * v.ofLp (Sum.inr j)| *
          |(m j)⁻¹ * v.ofLp (Sum.inr j) + (-(m l)⁻¹) * v.ofLp (Sum.inr l)|
        ≤ |v.ofLp (Sum.inr j)| * (|(m j)⁻¹| * |v.ofLp (Sum.inr j)| +
            |(m l)⁻¹| * |v.ofLp (Sum.inr l)|) := mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = |(m j)⁻¹| * (|v.ofLp (Sum.inr j)| * |v.ofLp (Sum.inr j)|) +
            |(m l)⁻¹| * (|v.ofLp (Sum.inr j)| * |v.ofLp (Sum.inr l)|) := by ring
      _ ≤ (|(m j)⁻¹| + |(m l)⁻¹|) * (1 + ∑ x, |v.ofLp x| ^ 2) := by
          have := mul_le_mul_of_nonneg_left hjj (abs_nonneg (m j)⁻¹)
          have := mul_le_mul_of_nonneg_left hjl (abs_nonneg (m l)⁻¹)
          linarith
  have hL : (fun ω ↦ ((φ t ω).ofLp (Sum.inr α) / m α + (φ t ω).ofLp (Sum.inr β) / m β) *
      Real.sin (κ * ((φ t ω).ofLp (Sum.inl α) - (φ t ω).ofLp (Sum.inl β)))) =
      fun ω ↦ U ω * Real.sin (X ω) := by ext ω; simp only [U, X, div_eq_mul_inv]; ring
  have hR : (fun ω ↦ (φ s ω).ofLp (Sum.inr j) *
      ((φ s ω).ofLp (Sum.inr j) / m j - (φ s ω).ofLp (Sum.inr l) / m l) *
      Real.cos (κ * ((φ s ω).ofLp (Sum.inl j) - (φ s ω).ofLp (Sum.inl l)))) =
      fun ω ↦ V₁ ω * V₂ ω * Real.cos (Y ω) := by
    ext ω; simp only [V₁, V₂, Y, div_eq_mul_inv]; ring
  have hmul : (fun ω ↦ U ω * Real.sin (X ω)) * (fun ω ↦ V₁ ω * V₂ ω * Real.cos (Y ω)) =
      fun ω ↦ U ω * V₁ ω * V₂ ω * Real.sin (X ω) * Real.cos (Y ω) := by
    ext ω; simp only [Pi.mul_apply]; ring
  rw [hL, hR, covariance_eq_sub hUSX hV12CY, hmul,
    integral_mul_mul_mul_sin_mul_cos_of_hasGaussianLaw hG5 hUm hV1m hV2m hXm hYm,
    integral_mul_sin_of_hasGaussianLaw hUX hUm hXm,
    integral_mul_mul_cos_of_hasGaussianLaw hV12Y hV1m hV2m hYm,
    w3PairCovBracket_apply, sinCosCubeCovBracket_apply]
  have hUX_c : cov[U, X; P] = κ * ((ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl α) -
        ouSameTimeCov m M ζ T t (Sum.inr α) (Sum.inl β)) / m α +
      (ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl α) -
        ouSameTimeCov m M ζ T t (Sum.inr β) (Sum.inl β)) / m β) := by
    rw [hX_eq, cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]
    simp only [div_eq_mul_inv]; ring
  have hUY_c : cov[U, Y; P] = κ * ((ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inl l)) / m α +
      (ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inl j) -
        ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inl l)) / m β) := by
    rw [hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; simp only [div_eq_mul_inv]; ring
  have hV1V2_c : cov[V₁, V₂; P] = ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inr j) / m j -
      ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inr l) / m l := by
    rw [cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]; simp only [div_eq_mul_inv]; ring
  have hUV1_c : cov[U, V₁; P] = ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inr j) / m α +
      ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inr j) / m β := by
    rw [cov_ou_lin2_lin2 m M ζ T hW hind]; simp only [div_eq_mul_inv]; ring
  have hUV2_c : cov[U, V₂; P] =
      (ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inr j) / m j -
        ouTwoTimeCov m M ζ T t s (Sum.inr α) (Sum.inr l) / m l) / m α +
      (ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inr j) / m j -
        ouTwoTimeCov m M ζ T t s (Sum.inr β) (Sum.inr l) / m l) / m β := by
    rw [cov_ou_lin2_lin2 m M ζ T hW hind]; simp only [div_eq_mul_inv]; ring
  have hV1X_c : cov[V₁, X; P] = κ * (ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inr j) -
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inr j)) := by
    rw [covariance_comm, hX_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; ring
  have hV1Y_c : cov[V₁, Y; P] = κ * (ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inl j) -
      ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inl l)) := by
    rw [hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]; ring
  have hV2X_c : cov[V₂, X; P] =
      κ * ((ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inr j) -
          ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inr j)) / m j -
        (ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inr l) -
          ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inr l)) / m l) := by
    rw [covariance_comm, hX_eq, cov_ou_lin2_lin2 m M ζ T hW hind]
    simp only [div_eq_mul_inv]; ring
  have hV2Y_c : cov[V₂, Y; P] =
      κ * ((ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inl j) -
          ouSameTimeCov m M ζ T s (Sum.inr j) (Sum.inl l)) / m j -
        (ouSameTimeCov m M ζ T s (Sum.inr l) (Sum.inl j) -
          ouSameTimeCov m M ζ T s (Sum.inr l) (Sum.inl l)) / m l) := by
    rw [hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind, ouTwoTimeCov_self]
    simp only [div_eq_mul_inv]; ring
  have hvX_c : Var[X; P] = κ ^ 2 * (ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl α) -
      2 * ouSameTimeCov m M ζ T t (Sum.inl α) (Sum.inl β) +
      ouSameTimeCov m M ζ T t (Sum.inl β) (Sum.inl β)) := by
    rw [hX_eq, var_ou_lin2 m M ζ T hW hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T t).apply (Sum.inl β) (Sum.inl α)]; ring
  have hvY_c : Var[Y; P] = κ ^ 2 * (ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl j) -
      2 * ouSameTimeCov m M ζ T s (Sum.inl j) (Sum.inl l) +
      ouSameTimeCov m M ζ T s (Sum.inl l) (Sum.inl l)) := by
    rw [hY_eq, var_ou_lin2 m M ζ T hW hind, ouTwoTimeCov_self,
      ← (isSymm_ouSameTimeCov m M ζ T s).apply (Sum.inl l) (Sum.inl j)]; ring
  have hXY_c : cov[X, Y; P] = κ ^ 2 * (ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl j) -
      ouTwoTimeCov m M ζ T t s (Sum.inl α) (Sum.inl l) -
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl j) +
      ouTwoTimeCov m M ζ T t s (Sum.inl β) (Sum.inl l)) := by
    rw [hX_eq, hY_eq, cov_ou_lin2_lin2 m M ζ T hW hind]; ring
  rw [hUX_c, hUY_c, hV1V2_c, hUV1_c, hUV2_c, hV1X_c, hV1Y_c, hV2X_c, hV2Y_c, hvX_c, hvY_c, hXY_c]

/-- Uniform upper bound on `|sinCosCubeCovBracket|` under nonnegative variance constraints. -/
theorem abs_sinCosCubeCovBracket_le
    {cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY : ℝ}
    (hvX : 0 ≤ vX) (hvY : 0 ≤ vY) (hp : 0 ≤ vX + 2 * cXY + vY) (hm : 0 ≤ vX - 2 * cXY + vY) :
    |sinCosCubeCovBracket cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY| ≤
      (|cUX| + |cUY|) * |cV1V2| + (|cV1X| + |cV1Y|) * |cUV2| + (|cV2X| + |cV2Y|) * |cUV1| +
        (|cUX| + |cUY|) * (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|) +
        |cUX| * (|cV1V2| + |cV1Y| * |cV2Y|) := by
  have hep : Real.exp (-(vX + 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hem : Real.exp (-(vX - 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heX : Real.exp (-vX / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heY : Real.exp (-vY / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let A := (cUX + cUY) * cV1V2 + (cV1X + cV1Y) * cUV2 + (cV2X + cV2Y) * cUV1 -
    (cUX + cUY) * (cV1X + cV1Y) * (cV2X + cV2Y)
  let B := (cUX - cUY) * cV1V2 + (cV1X - cV1Y) * cUV2 + (cV2X - cV2Y) * cUV1 -
    (cUX - cUY) * (cV1X - cV1Y) * (cV2X - cV2Y)
  let R := (|cUX| + |cUY|) * |cV1V2| + (|cV1X| + |cV1Y|) * |cUV2| + (|cV2X| + |cV2Y|) * |cUV1| +
    (|cUX| + |cUY|) * (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|)
  have hsub {x y : ℝ} : |x - y| ≤ |x| + |y| := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hA : |A| ≤ R := by
    dsimp only [A, R]
    refine (hsub.trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      le_rfl)).trans ?_
    simp only [abs_mul]
    have h1 := abs_add_le cUX cUY
    have h2 := abs_add_le cV1X cV1Y
    have h3 := abs_add_le cV2X cV2Y
    gcongr
  have hB : |B| ≤ R := by
    dsimp only [B, R]
    refine (hsub.trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
      le_rfl)).trans ?_
    simp only [abs_mul]
    have h1 : |cUX - cUY| ≤ |cUX| + |cUY| := hsub
    have h2 : |cV1X - cV1Y| ≤ |cV1X| + |cV1Y| := hsub
    have h3 : |cV2X - cV2Y| ≤ |cV2X| + |cV2Y| := hsub
    gcongr
  have hT1 : |(1 / 2 : ℝ) * (A * Real.exp (-(vX + 2 * cXY + vY) / 2) +
      B * Real.exp (-(vX - 2 * cXY + vY) / 2))| ≤ R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have ha : |A * Real.exp (-(vX + 2 * cXY + vY) / 2)| ≤ R := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hA hep (Real.exp_pos _).le (by dsimp [R]; positivity)).trans_eq (mul_one _)
    have hb : |B * Real.exp (-(vX - 2 * cXY + vY) / 2)| ≤ R := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hB hem (Real.exp_pos _).le (by dsimp [R]; positivity)).trans_eq (mul_one _)
    linarith [abs_add_le (A * Real.exp (-(vX + 2 * cXY + vY) / 2))
      (B * Real.exp (-(vX - 2 * cXY + vY) / 2))]
  have hT2 : |(cUX * Real.exp (-vX / 2)) * ((cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2))| ≤
      |cUX| * (|cV1V2| + |cV1Y| * |cV2Y|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 : |cV1V2 - cV1Y * cV2Y| ≤ |cV1V2| + |cV1Y| * |cV2Y| :=
      (hsub (x := cV1V2) (y := cV1Y * cV2Y)).trans_eq (by rw [abs_mul])
    calc (|cUX| * Real.exp (-vX / 2)) * (|cV1V2 - cV1Y * cV2Y| * Real.exp (-vY / 2))
        ≤ (|cUX| * 1) * ((|cV1V2| + |cV1Y| * |cV2Y|) * 1) := by gcongr
      _ = _ := by ring
  rw [sinCosCubeCovBracket_apply]
  exact hsub.trans (add_le_add hT1 hT2)

/-- Error bound on `sinCosCubeCovBracket` when replacing `cUX` with `0`. -/
theorem abs_sinCosCubeCovBracket_sub_zero_cUX_le
    {cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY : ℝ}
    (hvX : 0 ≤ vX) (hvY : 0 ≤ vY) (hp : 0 ≤ vX + 2 * cXY + vY) (hm : 0 ≤ vX - 2 * cXY + vY) :
    |sinCosCubeCovBracket cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY -
        sinCosCubeCovBracket 0 cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY| ≤
      |cUX| * (2 * |cV1V2| + |cV1Y| * |cV2Y| +
        (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|)) := by
  have hep : Real.exp (-(vX + 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hem : Real.exp (-(vX - 2 * cXY + vY) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heX : Real.exp (-vX / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heY : Real.exp (-vY / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff : sinCosCubeCovBracket cUX cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY -
      sinCosCubeCovBracket 0 cUY cV1V2 cUV1 cUV2 cV1X cV1Y cV2X cV2Y vX vY cXY =
      cUX * ((1 / 2 : ℝ) * (cV1V2 - (cV1X + cV1Y) * (cV2X + cV2Y)) *
          Real.exp (-(vX + 2 * cXY + vY) / 2) +
        (1 / 2 : ℝ) * (cV1V2 - (cV1X - cV1Y) * (cV2X - cV2Y)) *
          Real.exp (-(vX - 2 * cXY + vY) / 2) -
        Real.exp (-vX / 2) * (cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2)) := by
    simp only [sinCosCubeCovBracket_apply]; ring
  have hsub {x y : ℝ} : |x - y| ≤ |x| + |y| := by
    rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have ht1 : |(1 / 2 : ℝ) * (cV1V2 - (cV1X + cV1Y) * (cV2X + cV2Y)) *
      Real.exp (-(vX + 2 * cXY + vY) / 2)| ≤
      (1 / 2 : ℝ) * (|cV1V2| + (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have hb : |cV1V2 - (cV1X + cV1Y) * (cV2X + cV2Y)| ≤
        |cV1V2| + (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|) := by
      refine hsub.trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul (abs_add_le _ _) (abs_add_le _ _) (abs_nonneg _) (by positivity)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hep (Real.exp_pos _).le
      (by positivity)).trans_eq (mul_one _)
  have ht2 : |(1 / 2 : ℝ) * (cV1V2 - (cV1X - cV1Y) * (cV2X - cV2Y)) *
      Real.exp (-(vX - 2 * cXY + vY) / 2)| ≤
      (1 / 2 : ℝ) * (|cV1V2| + (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_pos (Real.exp_pos _)]
    have hb : |cV1V2 - (cV1X - cV1Y) * (cV2X - cV2Y)| ≤
        |cV1V2| + (|cV1X| + |cV1Y|) * (|cV2X| + |cV2Y|) := by
      refine hsub.trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul hsub hsub (abs_nonneg _) (by positivity)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hem (Real.exp_pos _).le
      (by positivity)).trans_eq (mul_one _)
  have ht3 : |Real.exp (-vX / 2) * (cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2)| ≤
      |cV1V2| + |cV1Y| * |cV2Y| := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hb : |cV1V2 - cV1Y * cV2Y| ≤ |cV1V2| + |cV1Y| * |cV2Y| :=
      (hsub (x := cV1V2) (y := cV1Y * cV2Y)).trans_eq (by rw [abs_mul])
    calc Real.exp (-vX / 2) * |cV1V2 - cV1Y * cV2Y| * Real.exp (-vY / 2)
        ≤ 1 * (|cV1V2| + |cV1Y| * |cV2Y|) * 1 := by gcongr
      _ = _ := by ring
  rw [hdiff, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith [hsub (x := (1 / 2 : ℝ) * (cV1V2 - (cV1X + cV1Y) * (cV2X + cV2Y)) *
      Real.exp (-(vX + 2 * cXY + vY) / 2) +
    (1 / 2 : ℝ) * (cV1V2 - (cV1X - cV1Y) * (cV2X - cV2Y)) *
      Real.exp (-(vX - 2 * cXY + vY) / 2))
    (y := Real.exp (-vX / 2) * (cV1V2 - cV1Y * cV2Y) * Real.exp (-vY / 2)),
    abs_add_le ((1 / 2 : ℝ) * (cV1V2 - (cV1X + cV1Y) * (cV2X + cV2Y)) *
      Real.exp (-(vX + 2 * cXY + vY) / 2))
      ((1 / 2 : ℝ) * (cV1V2 - (cV1X - cV1Y) * (cV2X - cV2Y)) *
        Real.exp (-(vX - 2 * cXY + vY) / 2))]

end W3Brackets

end

end

end Papers.arxiv_2309_03328
