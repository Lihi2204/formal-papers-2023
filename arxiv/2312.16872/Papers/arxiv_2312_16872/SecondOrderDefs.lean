module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Mofidi,
   "Ion Flow Dynamics with Higher-Order Permanent Charge", arXiv:2312.16872 (v1),
   https://arxiv.org/abs/2312.16872v1. Original paper copyright (c) 2023 Hamid Mofidi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2312_16872.ZerothFirstDefs

/-!
# Second-Order Perturbation Coefficients and Diffusion-Weighted Flux Definitions

Closed-form second-order linear-system coefficients and perturbation state from Section 3.2, along
with diffusion-weighted species fluxes, ionic currents, and critical voltages from Section 4 of
Hamid Mofidi, *"Ion Flow Dynamics with Higher-Order Permanent Charge"* (`arXiv:2312.16872v1`).

## Main declarations

* `secondCoeffA1`, `secondCoeffB1`, `secondCoeffA2`, `secondCoeffB2`, `secondCoeffC`,
  `secondCoeffA3`, `secondCoeffB3`, `secondCoeffDenom`, `secondState`
* `scaledSpeciesFlux`, `scaledIonicCurrent`, `scaledCurrentCoeff`,
  `criticalVoltage1`, `criticalVoltage2`

## Source correspondence

Anchored to `PNP-Q2_12-2023.tex` (`arXiv:2312.16872v1`):

* Section 3.2 (`\label{prop-cterms}`, lines 688–697): `secondCoeffA1`,
  `secondCoeffB1`, `secondCoeffA2`, `secondCoeffB2`, `secondCoeffC`, `secondCoeffA3`,
  `secondCoeffB3`, `secondCoeffDenom`, `secondState`.
* Section 4 (`\label{sec-num}`, lines 705–711; `\label{thm-JLZ}`, lines 725–729):
  `scaledSpeciesFlux`, `scaledIonicCurrent`, `scaledCurrentCoeff`, `criticalVoltage1`,
  `criticalVoltage2`.

## Formalization Notes

* In `\label{prop-cterms}` (lines 598–602) and `\label{prop-lastJ}` (lines 619–676),
  `secondState`, `secondCoeffA2`, `secondCoeffB2`, and `secondCoeffC` incorporate the quadratic
  geometric-series term in $(\ln c_1^L - \ln c_1^{a,l})^{-1}$ and
  $(\ln c_1^{b,r} - \ln c_1^R)^{-1}$ and the first-order Cauchy cross-term in
  $-\frac{Q_0 J_1}{z_1(J_1+J_2)}(1 - e^{z_1 z_2(J_1+J_2)y})$ omitted from the printed formulas;
  see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_16872

/-! ### Second-Order Linear-System Coefficients and State (Section 3.2) -/

/-- Left linear flux-potential slope
`𝒜₁ = -z₁ (c₁^L - c₁₀^a) / (α H(1) (ln c₁^L - ln c₁₀^a))`. -/
def secondCoeffA1 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -B.z₁ * (B.c₁L - (zerothState G B).c₁a) /
    (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log (zerothState G B).c₁a))

theorem secondCoeffA1_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffA1 G B = -B.z₁ * (B.c₁L - (zerothState G B).c₁a) /
      (G.alpha * G.cumInvArea 1 * (Real.log B.c₁L - Real.log (zerothState G B).c₁a)) := by rfl

/-- Right linear flux-potential slope
`ℬ₁ = z₁ (c₁₀^b - c₁^R) / ((1 - β) H(1) (ln c₁₀^b - ln c₁^R))`. -/
def secondCoeffB1 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  B.z₁ * ((zerothState G B).c₁b - B.c₁R) /
    ((1 - G.beta) * G.cumInvArea 1 * (Real.log (zerothState G B).c₁b - Real.log B.c₁R))

theorem secondCoeffB1_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffB1 G B = B.z₁ * ((zerothState G B).c₁b - B.c₁R) /
      ((1 - G.beta) * G.cumInvArea 1 * (Real.log (zerothState G B).c₁b - Real.log B.c₁R)) := by rfl

/-- Left second-order cation flux intercept `𝒜₂` such that `J₁₂ = 𝒜₁ φ₂^a + 𝒜₂`. -/
def secondCoeffA2 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B
  let u₁ := firstState G B
  let D := Real.log B.c₁L - Real.log u₀.c₁a
  (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
      (1 / B.z₁ + (B.V - u₀.φa) / D - (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) / (D ^ 2 * u₀.c₁a)) -
    (B.z₁ * (B.c₁L - u₀.c₁a) / (G.alpha * G.cumInvArea 1 * D)) *
      (B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) -
    (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * D * (B.z₁ - B.z₂) ^ 2)) *
      ((B.z₁ - B.z₂) * u₁.φa - (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa / (D * u₀.c₁a) -
        1 / (2 * B.z₁ * u₀.c₁a) + (B.c₁L - u₀.c₁a) / (2 * B.z₁ * D * u₀.c₁a ^ 2) +
        B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) / (2 * D * u₀.c₁a ^ 2)) +
    B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.V - u₀.φa) /
      (G.alpha * G.cumInvArea 1 * D ^ 3 * u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2)

theorem secondCoeffA2_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffA2 G B =
      let u₀ := zerothState G B
      let u₁ := firstState G B
      let D := Real.log B.c₁L - Real.log u₀.c₁a
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
          (1 / B.z₁ + (B.V - u₀.φa) / D - (B.V - u₀.φa) * (B.c₁L - u₀.c₁a) / (D ^ 2 * u₀.c₁a)) -
        (B.z₁ * (B.c₁L - u₀.c₁a) / (G.alpha * G.cumInvArea 1 * D)) *
          (B.z₁ * B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2)) -
        (B.z₁ * B.z₂ * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * D * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φa - (B.z₁ - B.z₂) * (B.c₁L - u₀.c₁a) * u₁.φa / (D * u₀.c₁a) -
            1 / (2 * B.z₁ * u₀.c₁a) + (B.c₁L - u₀.c₁a) / (2 * B.z₁ * D * u₀.c₁a ^ 2) +
            B.z₂ * (u₁.c₁a + u₁.c₂a) * (B.V - u₀.φa) * (B.c₁L + u₀.c₁a) /
              (2 * D * u₀.c₁a ^ 2)) +
        B.z₁ * B.z₂ ^ 2 * (B.c₁L - u₀.c₁a) * (u₁.c₁a + u₁.c₂a) ^ 2 * (B.V - u₀.φa) /
          (G.alpha * G.cumInvArea 1 * D ^ 3 * u₀.c₁a ^ 2 * (B.z₁ - B.z₂) ^ 2) := by rfl

/-- Right second-order cation flux intercept `ℬ₂` such that `J₁₂ = ℬ₁ φ₂^b + ℬ₂`. -/
def secondCoeffB2 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B
  let u₁ := firstState G B
  let Db := Real.log u₀.c₁b - Real.log B.c₁R
  (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
      (1 / B.z₁ + u₀.φb / Db - u₀.φb * (u₀.c₁b - B.c₁R) / (Db ^ 2 * u₀.c₁b)) +
    (B.z₁ * (u₀.c₁b - B.c₁R) / ((1 - G.beta) * G.cumInvArea 1 * Db)) *
      (B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
        (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) -
    (B.z₁ * B.z₂ * (u₀.φb - u₀.φa) / (G.cumInvArea 1 * Db * (B.z₁ - B.z₂) ^ 2)) *
      ((B.z₁ - B.z₂) * u₁.φb - (B.z₁ - B.z₂) * (u₀.c₁b - B.c₁R) * u₁.φb / (Db * u₀.c₁b) -
        1 / (2 * B.z₁ * u₀.c₁b) + (u₀.c₁b - B.c₁R) / (2 * B.z₁ * Db * u₀.c₁b ^ 2) +
        B.z₂ * (u₁.c₁b + u₁.c₂b) * u₀.φb * (B.c₁R + u₀.c₁b) / (2 * Db * u₀.c₁b ^ 2)) +
    B.z₁ * B.z₂ ^ 2 * (u₀.c₁b - B.c₁R) * (u₁.c₁b + u₁.c₂b) ^ 2 * u₀.φb /
      ((1 - G.beta) * G.cumInvArea 1 * Db ^ 3 * u₀.c₁b ^ 2 * (B.z₁ - B.z₂) ^ 2)

theorem secondCoeffB2_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffB2 G B =
      let u₀ := zerothState G B
      let u₁ := firstState G B
      let Db := Real.log u₀.c₁b - Real.log B.c₁R
      (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) / ((B.z₁ - B.z₂) * G.cumInvArea 1)) *
          (1 / B.z₁ + u₀.φb / Db - u₀.φb * (u₀.c₁b - B.c₁R) / (Db ^ 2 * u₀.c₁b)) +
        (B.z₁ * (u₀.c₁b - B.c₁R) / ((1 - G.beta) * G.cumInvArea 1 * Db)) *
          (B.z₁ * B.z₂ * (1 - G.beta) * (u₀.φa - u₀.φb) /
              (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) -
            (B.z₁ + B.z₂) / (6 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2)) -
        (B.z₁ * B.z₂ * (u₀.φb - u₀.φa) / (G.cumInvArea 1 * Db * (B.z₁ - B.z₂) ^ 2)) *
          ((B.z₁ - B.z₂) * u₁.φb - (B.z₁ - B.z₂) * (u₀.c₁b - B.c₁R) * u₁.φb / (Db * u₀.c₁b) -
            1 / (2 * B.z₁ * u₀.c₁b) + (u₀.c₁b - B.c₁R) / (2 * B.z₁ * Db * u₀.c₁b ^ 2) +
            B.z₂ * (u₁.c₁b + u₁.c₂b) * u₀.φb * (B.c₁R + u₀.c₁b) / (2 * Db * u₀.c₁b ^ 2)) +
        B.z₁ * B.z₂ ^ 2 * (u₀.c₁b - B.c₁R) * (u₁.c₁b + u₁.c₂b) ^ 2 * u₀.φb /
          ((1 - G.beta) * G.cumInvArea 1 * Db ^ 3 * u₀.c₁b ^ 2 * (B.z₁ - B.z₂) ^ 2) := by rfl

/-- Middle-layer potential coupling constant `𝒞` in the second-order linear system for `φ₂^a`
and `φ₂^b`. -/
def secondCoeffC (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  let u₀ := zerothState G B
  let u₁ := firstState G B
  let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂
  let T₁ := totalFluxCoeff u₁.J₁ u₁.J₂
  let I₁ := currentCoeff B.z₁ B.z₂ u₁.J₁ u₁.J₂
  let dLR := Real.log B.L - Real.log B.R;
  -(B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
    (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) +
    (B.z₁ + B.z₂) * (u₀.c₁b ^ 2 - u₀.c₁a ^ 2) /
      (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a * u₀.c₁b) ^ 2) - I₁ * u₁.y +
    ((B.z₁ - B.z₂) * (B.L - B.R) * B.V * u₁.y / (G.cumInvArea 1 * dLR * u₀.c₁a)) *
      (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
        u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
    (B.z₂ * B.V / (2 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * dLR)) * (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
    (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) * B.V / dLR) *
      ((1 / (B.z₁ * (B.z₁ - B.z₂))) * (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) +
        u₀.y / G.cumInvArea 1) -
    (B.z₁ ^ 2 * B.z₂ ^ 2 * B.V / (2 * dLR)) * (T₀ * u₁.y + T₁ * u₀.y) ^ 2 +
    (B.z₁ * B.z₂ * B.V * (u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * u₀.c₁a * dLR)) *
      (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
    (u₁.J₁ * B.V / (B.z₁ * T₀ * dLR)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
    (u₀.J₁ * (u₀.φa - u₀.φb) * B.V / (B.z₁ * T₀ ^ 2 * G.cumInvArea 1 * dLR)) *
      (1 / u₀.c₁b - 1 / u₀.c₁a) -
    B.z₂ * u₀.J₁ * B.V * (T₀ * u₁.y + T₁ * u₀.y) / (T₀ * u₀.c₁a * dLR)

theorem secondCoeffC_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffC G B =
      let u₀ := zerothState G B
      let u₁ := firstState G B
      let T₀ := totalFluxCoeff u₀.J₁ u₀.J₂
      let T₁ := totalFluxCoeff u₁.J₁ u₁.J₂
      let I₁ := currentCoeff B.z₁ B.z₂ u₁.J₁ u₁.J₂
      let dLR := Real.log B.L - Real.log B.R;
      -(B.z₁ ^ 2 * u₁.c₁a + B.z₂ ^ 2 * u₁.c₂a) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a) ^ 2) +
        (B.z₁ ^ 2 * u₁.c₁b + B.z₂ ^ 2 * u₁.c₂b) / (2 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁b) ^ 2) +
        (B.z₁ + B.z₂) * (u₀.c₁b ^ 2 - u₀.c₁a ^ 2) /
          (12 * (B.z₁ * (B.z₁ - B.z₂) * u₀.c₁a * u₀.c₁b) ^ 2) - I₁ * u₁.y +
        ((B.z₁ - B.z₂) * (B.L - B.R) * B.V * u₁.y / (G.cumInvArea 1 * dLR * u₀.c₁a)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) -
            u₀.c₁a * (u₀.φa - u₀.φb) / (G.cumInvArea 1 * T₀) - 1 / (B.z₁ - B.z₂)) +
        (B.z₂ * B.V / (2 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * dLR)) *
          (1 / u₀.c₁a ^ 2 - 1 / u₀.c₁b ^ 2) +
        (B.z₁ * B.z₂ * (u₁.φa - u₁.φb) * B.V / dLR) *
          ((1 / (B.z₁ * (B.z₁ - B.z₂))) * (G.alpha / u₀.c₁a + (1 - G.beta) / u₀.c₁b) +
            u₀.y / G.cumInvArea 1) -
        (B.z₁ ^ 2 * B.z₂ ^ 2 * B.V / (2 * dLR)) * (T₀ * u₁.y + T₁ * u₀.y) ^ 2 +
        (B.z₁ * B.z₂ * B.V * (u₀.φa - u₀.φb) * u₀.y / (G.cumInvArea 1 * u₀.c₁a * dLR)) *
          (B.z₂ * G.alpha * (u₀.φb - u₀.φa) / (B.z₁ - B.z₂) - 1 / (B.z₁ - B.z₂)) +
        (u₁.J₁ * B.V / (B.z₁ * T₀ * dLR)) * (1 / u₀.c₁b - 1 / u₀.c₁a) +
        (u₀.J₁ * (u₀.φa - u₀.φb) * B.V / (B.z₁ * T₀ ^ 2 * G.cumInvArea 1 * dLR)) *
          (1 / u₀.c₁b - 1 / u₀.c₁a) -
        B.z₂ * u₀.J₁ * B.V * (T₀ * u₁.y + T₁ * u₀.y) / (T₀ * u₀.c₁a * dLR) := by rfl

/-- Left second-order anion flux intercept `𝒜₃ = -𝒜₂ + (φ₁^b - φ₁^a) / H(1)` (lines 688–697). -/
def secondCoeffA3 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -secondCoeffA2 G B + ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1

theorem secondCoeffA3_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffA3 G B =
      -secondCoeffA2 G B + ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1 := by rfl

/-- Right second-order anion flux intercept `ℬ₃ = -ℬ₂ + (φ₁^b - φ₁^a) / H(1)` (lines 688–697). -/
def secondCoeffB3 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -secondCoeffB2 G B + ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1

theorem secondCoeffB3_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffB3 G B =
      -secondCoeffB2 G B + ((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1 := by rfl

/-- Linear-system determinant `𝒜₁ - ℬ₁ + (z₁ - z₂) y₀ 𝒜₁ ℬ₁` for the second-order interface
potentials `φ₂^a` and `φ₂^b`. -/
def secondCoeffDenom (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  secondCoeffA1 G B - secondCoeffB1 G B +
    (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA1 G B * secondCoeffB1 G B

theorem secondCoeffDenom_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    secondCoeffDenom G B = secondCoeffA1 G B - secondCoeffB1 G B +
      (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA1 G B * secondCoeffB1 G B := by rfl

/-- Closed-form second-order electric potential `φ₂^a` at `x = a`. -/
private def secondPhiA (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (secondCoeffB1 G B * secondCoeffC G B -
      (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * secondCoeffA2 G B -
      B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
        (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
      secondCoeffB2 G B - secondCoeffA2 G B) /
    secondCoeffDenom G B

/-- Closed-form second-order electric potential `φ₂^b` at `x = b`. -/
private def secondPhiB (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  (1 - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA1 G B) * secondPhiA G B +
    secondCoeffC G B - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA2 G B -
    B.z₂ * (zerothState G B).y * (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1)

/-- Closed-form second-order governing coefficient state `u₂` in small permanent charge `Q₀`. -/
def secondState (G : ChannelGeometry) (B : TwoSpeciesBoundary) : GoverningState where
  φa := secondPhiA G B
  φb := secondPhiB G B
  φam := secondPhiA G B -
    ((B.z₁ ^ 2 * (firstState G B).c₁a + B.z₂ ^ 2 * (firstState G B).c₂a) /
        (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2) -
      (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2))
  φbm := secondPhiB G B -
    ((B.z₁ ^ 2 * (firstState G B).c₁b + B.z₂ ^ 2 * (firstState G B).c₂b) /
        (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2) -
      (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2))
  c₁a := -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁a) -
    ((firstState G B).φa - (firstState G B).φb) * G.alpha * B.z₂ / (B.z₁ - B.z₂)
  c₂a := (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁a) +
    ((firstState G B).φa - (firstState G B).φb) * G.alpha * B.z₁ / (B.z₁ - B.z₂)
  c₁b := -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁b) +
    ((firstState G B).φa - (firstState G B).φb) * (1 - G.beta) * B.z₂ / (B.z₁ - B.z₂)
  c₂b := (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁b) -
    ((firstState G B).φa - (firstState G B).φb) * (1 - G.beta) * B.z₁ / (B.z₁ - B.z₂)
  y := ((firstState G B).φa - (firstState G B).φb) * (zerothState G B).y /
      (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) -
    ((firstState G B).y / (zerothState G B).c₁a) *
      (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
        (zerothState G B).c₁a * ((zerothState G B).φa - (zerothState G B).φb) /
          (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) -
        1 / (B.z₁ - B.z₂)) +
    (1 / (2 * B.z₁ ^ 2 * (B.z₁ - B.z₂) ^ 2 *
        totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
      (1 / (zerothState G B).c₁a ^ 2 - 1 / (zerothState G B).c₁b ^ 2) +
    (((firstState G B).φa - (firstState G B).φb) /
        (B.z₁ * (B.z₁ - B.z₂) * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
      (G.alpha / (zerothState G B).c₁a + (1 - G.beta) / (zerothState G B).c₁b) -
    (B.z₁ * B.z₂ / (2 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
      (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
        totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) ^ 2 +
    (((zerothState G B).φa - (zerothState G B).φb) * (zerothState G B).y /
        (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ *
          (zerothState G B).c₁a)) *
      (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
        1 / (B.z₁ - B.z₂)) +
    ((firstState G B).J₁ /
        (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2)) *
      (1 / (zerothState G B).c₁b - 1 / (zerothState G B).c₁a) +
    ((zerothState G B).J₁ * ((zerothState G B).φa - (zerothState G B).φb) /
        (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 3 *
          G.cumInvArea 1)) *
      (1 / (zerothState G B).c₁b - 1 / (zerothState G B).c₁a) -
    (zerothState G B).J₁ *
      (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
        totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) /
      (B.z₁ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2 * (zerothState G B).c₁a)
  J₁ := secondCoeffA1 G B * secondPhiA G B + secondCoeffA2 G B
  J₂ := -secondCoeffA1 G B * secondPhiA G B + secondCoeffA3 G B

theorem secondState_φa (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).φa =
      (secondCoeffB1 G B * secondCoeffC G B -
          (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffB1 G B * secondCoeffA2 G B -
          B.z₂ * (zerothState G B).y * secondCoeffB1 G B *
            (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) +
          secondCoeffB2 G B - secondCoeffA2 G B) /
        secondCoeffDenom G B := by rfl

theorem secondState_φb (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).φb =
      (1 - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA1 G B) * (secondState G B).φa +
        secondCoeffC G B - (B.z₁ - B.z₂) * (zerothState G B).y * secondCoeffA2 G B -
        B.z₂ * (zerothState G B).y *
          (((firstState G B).φb - (firstState G B).φa) / G.cumInvArea 1) := by rfl

theorem secondState_φam (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).φam = (secondState G B).φa -
      ((B.z₁ ^ 2 * (firstState G B).c₁a + B.z₂ ^ 2 * (firstState G B).c₂a) /
          (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2) -
        (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁a) ^ 2)) := by rfl

theorem secondState_φbm (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).φbm = (secondState G B).φb -
      ((B.z₁ ^ 2 * (firstState G B).c₁b + B.z₂ ^ 2 * (firstState G B).c₂b) /
          (2 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2) -
        (B.z₁ + B.z₂) / (12 * (B.z₁ * (B.z₁ - B.z₂) * (zerothState G B).c₁b) ^ 2)) := by rfl

@[simp, grind =]
theorem secondState_c₁a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).c₁a =
      -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁a) -
        ((firstState G B).φa - (firstState G B).φb) * G.alpha * B.z₂ / (B.z₁ - B.z₂) := by rfl

@[simp, grind =]
theorem secondState_c₂a (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).c₂a =
      (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁a) +
        ((firstState G B).φa - (firstState G B).φb) * G.alpha * B.z₁ / (B.z₁ - B.z₂) := by rfl

@[simp, grind =]
theorem secondState_c₁b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).c₁b =
      -(B.z₁ + 4 * B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁b) +
        ((firstState G B).φa - (firstState G B).φb) * (1 - G.beta) * B.z₂ / (B.z₁ - B.z₂) := by rfl

@[simp, grind =]
theorem secondState_c₂b (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).c₂b =
      (4 * B.z₁ + B.z₂) / (24 * B.z₁ * (B.z₁ - B.z₂) ^ 2 * (zerothState G B).c₁b) -
        ((firstState G B).φa - (firstState G B).φb) * (1 - G.beta) * B.z₁ / (B.z₁ - B.z₂) := by rfl

theorem secondState_y (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).y =
      ((firstState G B).φa - (firstState G B).φb) * (zerothState G B).y /
          (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) -
        ((firstState G B).y / (zerothState G B).c₁a) *
          (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
            (zerothState G B).c₁a * ((zerothState G B).φa - (zerothState G B).φb) /
              (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂) -
            1 / (B.z₁ - B.z₂)) +
        (1 / (2 * B.z₁ ^ 2 * (B.z₁ - B.z₂) ^ 2 *
            totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
          (1 / (zerothState G B).c₁a ^ 2 - 1 / (zerothState G B).c₁b ^ 2) +
        (((firstState G B).φa - (firstState G B).φb) /
            (B.z₁ * (B.z₁ - B.z₂) * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
          (G.alpha / (zerothState G B).c₁a + (1 - G.beta) / (zerothState G B).c₁b) -
        (B.z₁ * B.z₂ / (2 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂)) *
          (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
            totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) ^ 2 +
        (((zerothState G B).φa - (zerothState G B).φb) * (zerothState G B).y /
            (G.cumInvArea 1 * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ *
              (zerothState G B).c₁a)) *
          (B.z₂ * G.alpha * ((zerothState G B).φb - (zerothState G B).φa) / (B.z₁ - B.z₂) -
            1 / (B.z₁ - B.z₂)) +
        ((firstState G B).J₁ /
            (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2)) *
          (1 / (zerothState G B).c₁b - 1 / (zerothState G B).c₁a) +
        ((zerothState G B).J₁ * ((zerothState G B).φa - (zerothState G B).φb) /
            (B.z₁ ^ 2 * B.z₂ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 3 *
              G.cumInvArea 1)) *
          (1 / (zerothState G B).c₁b - 1 / (zerothState G B).c₁a) -
        (zerothState G B).J₁ *
          (totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ * (firstState G B).y +
            totalFluxCoeff (firstState G B).J₁ (firstState G B).J₂ * (zerothState G B).y) /
          (B.z₁ * totalFluxCoeff (zerothState G B).J₁ (zerothState G B).J₂ ^ 2 *
            (zerothState G B).c₁a) := by rfl

theorem secondState_J₁ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).J₁ = secondCoeffA1 G B * (secondState G B).φa + secondCoeffA2 G B := by rfl

theorem secondState_J₂ (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    (secondState G B).J₂ = -secondCoeffA1 G B * (secondState G B).φa + secondCoeffA3 G B := by rfl

/-! ### Section 4 Diffusion-Weighted Fluxes, Currents, and Critical Voltages -/

/-- Diffusion-weighted species flux `𝒥_k(Q₀) = D_k * J_k(Q₀)` (lines 705–706). -/
def scaledSpeciesFlux (D_k : ℝ) (J_k : ℝ → ℝ) (Q₀ : ℝ) : ℝ :=
  D_k * J_k Q₀

theorem scaledSpeciesFlux_def (D_k : ℝ) (J_k : ℝ → ℝ) (Q₀ : ℝ) :
    scaledSpeciesFlux D_k J_k Q₀ = D_k * J_k Q₀ := by rfl

@[simp, grind =]
theorem scaledSpeciesFlux_apply (D_k : ℝ) (J_k : ℝ → ℝ) (Q₀ : ℝ) :
    scaledSpeciesFlux D_k J_k Q₀ = D_k * J_k Q₀ := by rfl

/-- Two-species diffusion-weighted total ionic current `ℐ(Q₀) = z₁ D₁ J₁(Q₀) + z₂ D₂ J₂(Q₀)`
(lines 705–711). -/
def scaledIonicCurrent (z₁ z₂ D₁ D₂ : ℝ) (u : ℝ → GoverningState) (Q₀ : ℝ) : ℝ :=
  z₁ * D₁ * (u Q₀).J₁ + z₂ * D₂ * (u Q₀).J₂

theorem scaledIonicCurrent_def (z₁ z₂ D₁ D₂ : ℝ) (u : ℝ → GoverningState) (Q₀ : ℝ) :
    scaledIonicCurrent z₁ z₂ D₁ D₂ u Q₀ = z₁ * D₁ * (u Q₀).J₁ + z₂ * D₂ * (u Q₀).J₂ := by rfl

@[simp, grind =]
theorem scaledIonicCurrent_apply (z₁ z₂ D₁ D₂ : ℝ) (u : ℝ → GoverningState) (Q₀ : ℝ) :
    scaledIonicCurrent z₁ z₂ D₁ D₂ u Q₀ = z₁ * D₁ * (u Q₀).J₁ + z₂ * D₂ * (u Q₀).J₂ := by rfl

/-- Order-`k` diffusion-weighted ionic current coefficient `ℐ_k = z₁ D₁ J_{1k} + z₂ D₂ J_{2k}`
(line 710). -/
def scaledCurrentCoeff (z₁ z₂ D₁ D₂ J₁k J₂k : ℝ) : ℝ :=
  z₁ * D₁ * J₁k + z₂ * D₂ * J₂k

theorem scaledCurrentCoeff_def (z₁ z₂ D₁ D₂ J₁k J₂k : ℝ) :
    scaledCurrentCoeff z₁ z₂ D₁ D₂ J₁k J₂k = z₁ * D₁ * J₁k + z₂ * D₂ * J₂k := by rfl

@[simp, grind =]
theorem scaledCurrentCoeff_apply (z₁ z₂ D₁ D₂ J₁k J₂k : ℝ) :
    scaledCurrentCoeff z₁ z₂ D₁ D₂ J₁k J₂k = z₁ * D₁ * J₁k + z₂ * D₂ * J₂k := by rfl

/-- First-order cation critical voltage `V_q^1 = -(ln L - ln R) / (z₂ (1 - B))` at which the
linear permanent-charge cation flux factor vanishes away from the Nernst potential. -/
def criticalVoltage1 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -(Real.log B.L - Real.log B.R) / (B.z₂ * (1 - paramB G B))

theorem criticalVoltage1_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    criticalVoltage1 G B = -(Real.log B.L - Real.log B.R) / (B.z₂ * (1 - paramB G B)) := by rfl

/-- First-order anion critical voltage `V_q^2 = -(ln L - ln R) / (z₁ (1 - B))` at which the
linear permanent-charge anion flux factor vanishes away from the Nernst potential. -/
def criticalVoltage2 (G : ChannelGeometry) (B : TwoSpeciesBoundary) : ℝ :=
  -(Real.log B.L - Real.log B.R) / (B.z₁ * (1 - paramB G B))

theorem criticalVoltage2_def (G : ChannelGeometry) (B : TwoSpeciesBoundary) :
    criticalVoltage2 G B = -(Real.log B.L - Real.log B.R) / (B.z₁ * (1 - paramB G B)) := by rfl

end Papers.arxiv_2312_16872

end

end
