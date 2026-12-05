module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v1), https://arxiv.org/abs/2310.12680v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.Defs
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Tokenized-Mixture Model (DM1) and Margin Definitions

Definitions and foundational norm identities for the tokenized-mixture model (`model1`),
Assumption 3 (`ass:data`), first-phase gradient-descent initialization (`eq:init`), target
directions $(\mathbf{U}_\star, \mathbf{W}_\star)$ and normalized optimal weights
$(\mathbf{U}_{\mathrm{opt}}, \mathbf{W}_{\mathrm{opt}})$, and the margin quantities $\gamma_\star$,
$\gamma_{\mathrm{attn}}$, and $\gamma_{\mathrm{lin}}$ for `arXiv:2310.12680v1`.

## Main declarations

* `TokenMixtureDictionary`, `TokenMixtureDictionary.IsOrthogonalEqualEnergy`: Pattern dictionary
  $\{\boldsymbol{\mu}_+, \boldsymbol{\mu}_-, \boldsymbol{\nu}_1, \dots, \boldsymbol{\nu}_M\}$ and
  orthogonality / equal-energy condition (`ass:data`).
* `IsBoundedMixtureNoise`, `IsTokenMixtureExample`: Bounded noise condition and realization of a
  tokenized-mixture example $(\mathbf{X}, y)$ from (`model1`).
* `oracleClassifier`, `targetUStar`, `targetWStar`, `optU`, `optW`: Unnormalized and normalized
  decoder and key-query target parameters (`eq:W not normalized`, `eq:Wstar`).
* `firstPhaseStep`, `firstPhaseInitHead`, `singleHeadNtkStar`: First-phase GD update, parameterized
  second-phase head (`eq:init`), and single-head NTK separator.
* `ntkMarginGammaStar`, `attnMarginGamma`, `linearMarginGamma`: NTK margin $\gamma_\star$
  (`eq:gammastar`), saturated single-head margin $\gamma_{\mathrm{attn}}$ (`eq:margin single`), and
  oracle linear margin $\gamma_{\mathrm{lin}}$ (`eq:gammalin`).

## Source correspondence

* `specific_results.tex`: Section 5 (`sec:main dm1`), Data model
  (`model1`), Assumption (`ass:data`), first-phase update, $\gamma_\star$ (`eq:gammastar`),
  $(\mathbf{U}_{\mathrm{opt}}, \mathbf{W}_{\mathrm{opt}})$ (`eq:Wstar`), and
  $\gamma_{\mathrm{attn}}$ (`eq:margin single`).
* `ntk.tex` and `margin.tex`: `eq:init`, `eq:W not normalized`, and
  $\gamma_{\mathrm{lin}}$ (`eq:gammalin`).

## Formalization Notes

None in definitions; see companion proof modules and `README.md#formalization-notes` for statement
discrepancies.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal
open MeasureTheory ProbabilityTheory

/-- Pattern dictionary $\{\boldsymbol{\mu}_+, \boldsymbol{\mu}_-, \boldsymbol{\nu}_1, \dots,
\boldsymbol{\nu}_M\} \subset \mathbb{R}^d$ for the tokenized-mixture model (`model1`). -/
@[ext]
structure TokenMixtureDictionary (d M : ℕ) where
  /-- Positive-class discriminative signal token $\boldsymbol{\mu}_+$. -/
  muPos : EuclideanSpace ℝ (Fin d)
  /-- Negative-class discriminative signal token $\boldsymbol{\mu}_-$. -/
  muNeg : EuclideanSpace ℝ (Fin d)
  /-- Label-irrelevant contextual patterns $\boldsymbol{\nu}_1, \dots, \boldsymbol{\nu}_M$. -/
  nu : Fin M → EuclideanSpace ℝ (Fin d)

/-- Orthogonal, equal-energy pattern assumption (`ass:data`, bullet 1): all $M + 2$ patterns are
pairwise orthogonal and have Euclidean norm $S > 0$. -/
def TokenMixtureDictionary.IsOrthogonalEqualEnergy {d M : ℕ}
    (dict : TokenMixtureDictionary d M) (S : ℝ) : Prop :=
  0 < S ∧ ‖dict.muPos‖ = S ∧ ‖dict.muNeg‖ = S ∧ (∀ ℓ : Fin M, ‖dict.nu ℓ‖ = S) ∧
    ⟪dict.muPos, dict.muNeg⟫_ℝ = 0 ∧
    (∀ ℓ : Fin M, ⟪dict.muPos, dict.nu ℓ⟫_ℝ = 0) ∧
    (∀ ℓ : Fin M, ⟪dict.muNeg, dict.nu ℓ⟫_ℝ = 0) ∧
    Pairwise fun ℓ ℓ' : Fin M ↦ ⟪dict.nu ℓ, dict.nu ℓ'⟫_ℝ = 0

@[simp]
lemma TokenMixtureDictionary.isOrthogonalEqualEnergy_iff {d M : ℕ}
    {dict : TokenMixtureDictionary d M} {S : ℝ} :
    dict.IsOrthogonalEqualEnergy S ↔
      0 < S ∧ ‖dict.muPos‖ = S ∧ ‖dict.muNeg‖ = S ∧ (∀ ℓ : Fin M, ‖dict.nu ℓ‖ = S) ∧
        ⟪dict.muPos, dict.muNeg⟫_ℝ = 0 ∧
        (∀ ℓ : Fin M, ⟪dict.muPos, dict.nu ℓ⟫_ℝ = 0) ∧
        (∀ ℓ : Fin M, ⟪dict.muNeg, dict.nu ℓ⟫_ℝ = 0) ∧
        Pairwise fun ℓ ℓ' : Fin M ↦ ⟪dict.nu ℓ, dict.nu ℓ'⟫_ℝ = 0 := by rfl

/-- Noise vector boundedness condition (`ass:data`, bullet 3): $|\langle \mathbf{z},
\boldsymbol{\mu}_\pm \rangle| \le Z_\mu$, $|\langle \mathbf{z}, \boldsymbol{\nu}_\ell \rangle|
\le Z_\nu / M$, and $\|\mathbf{z}\|_2 \le Z$. -/
def IsBoundedMixtureNoise {d M : ℕ} (dict : TokenMixtureDictionary d M)
    (Zmu Znu Z : ℝ) (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ Zmu ∧ 0 ≤ Znu ∧ 0 ≤ Z ∧
    |⟪z, dict.muPos⟫_ℝ| ≤ Zmu ∧ |⟪z, dict.muNeg⟫_ℝ| ≤ Zmu ∧
    (∀ ℓ : Fin M, |⟪z, dict.nu ℓ⟫_ℝ| ≤ Znu / (M : ℝ)) ∧ ‖z‖ ≤ Z

@[simp]
lemma isBoundedMixtureNoise_iff {d M : ℕ} {dict : TokenMixtureDictionary d M}
    {Zmu Znu Z : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    IsBoundedMixtureNoise dict Zmu Znu Z z ↔
      0 ≤ Zmu ∧ 0 ≤ Znu ∧ 0 ≤ Z ∧
        |⟪z, dict.muPos⟫_ℝ| ≤ Zmu ∧ |⟪z, dict.muNeg⟫_ℝ| ≤ Zmu ∧
        (∀ ℓ : Fin M, |⟪z, dict.nu ℓ⟫_ℝ| ≤ Znu / (M : ℝ)) ∧ ‖z‖ ≤ Z := by rfl

/-- Realization of a tokenized-mixture example $(\mathbf{X}, y)$ from (`model1`) satisfying
Assumption (`ass:data`) with relevant token index set `relSet` of size $|\mathcal{R}| = \zeta T$. -/
def IsTokenMixtureExample {T d M : ℕ} (dict : TokenMixtureDictionary d M)
    (relSet : Finset (Fin T)) (ζ Zmu Znu Z : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (y : ℝ) : Prop :=
  (y = 1 ∨ y = -1) ∧ 0 < ζ ∧ ζ < 1 ∧ (relSet.card : ℝ) = ζ * (T : ℝ) ∧
    ∀ t : Fin T,
      (t ∈ relSet → tokenRow X t = if y = 1 then dict.muPos else dict.muNeg) ∧
      (t ∉ relSet → ∃ (ℓ : Fin M) (z : EuclideanSpace ℝ (Fin d)),
        IsBoundedMixtureNoise dict Zmu Znu Z z ∧ tokenRow X t = dict.nu ℓ + z)

@[simp]
lemma isTokenMixtureExample_iff {T d M : ℕ} {dict : TokenMixtureDictionary d M}
    {relSet : Finset (Fin T)} {ζ Zmu Znu Z : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ} :
    IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y ↔
      (y = 1 ∨ y = -1) ∧ 0 < ζ ∧ ζ < 1 ∧ (relSet.card : ℝ) = ζ * (T : ℝ) ∧
        ∀ t : Fin T,
          (t ∈ relSet → tokenRow X t = if y = 1 then dict.muPos else dict.muNeg) ∧
          (t ∉ relSet → ∃ (ℓ : Fin M) (z : EuclideanSpace ℝ (Fin d)),
            IsBoundedMixtureNoise dict Zmu Znu Z z ∧ tokenRow X t = dict.nu ℓ + z) := by rfl

/-- Oracle linear token classifier $\mathbf{u}_\star = \boldsymbol{\mu}_+ - \boldsymbol{\mu}_-$. -/
noncomputable def oracleClassifier {d M : ℕ} (dict : TokenMixtureDictionary d M) :
    EuclideanSpace ℝ (Fin d) :=
  dict.muPos - dict.muNeg

lemma oracleClassifier_def {d M : ℕ} (dict : TokenMixtureDictionary d M) :
    oracleClassifier dict = dict.muPos - dict.muNeg := by rfl

@[simp]
lemma oracleClassifier_apply {d M : ℕ} (dict : TokenMixtureDictionary d M) (j : Fin d) :
    (oracleClassifier dict).ofLp j = dict.muPos.ofLp j - dict.muNeg.ofLp j := by rfl

/-- Unnormalized decoder matrix $\mathbf{U}_\star = \mathbf{1}_T \mathbf{u}_\star^\top \in
\mathbb{R}^{T \times d}$ (`specific_results.tex`, Section 5.3). -/
noncomputable def targetUStar {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M) :
    Matrix (Fin T) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ (oracleClassifier dict).ofLp j

lemma targetUStar_def {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M) :
    targetUStar T dict = Matrix.of fun _ j ↦ (oracleClassifier dict).ofLp j := by rfl

@[simp]
lemma targetUStar_apply {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (t : Fin T) (j : Fin d) :
    targetUStar T dict t j = (oracleClassifier dict).ofLp j := by rfl

/-- Unnormalized key-query target matrix
$\mathbf{W}_\star = \boldsymbol{\mu}_+ \boldsymbol{\mu}_+^\top +
\boldsymbol{\mu}_- \boldsymbol{\mu}_-^\top +
\sum_{\ell \in [M]} \boldsymbol{\nu}_\ell (\boldsymbol{\mu}_+ + \boldsymbol{\mu}_-)^\top \in
\mathbb{R}^{d \times d}$ (`eq:W not normalized`). -/
noncomputable def targetWStar {d M : ℕ} (dict : TokenMixtureDictionary d M) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    dict.muPos.ofLp i * dict.muPos.ofLp j +
      dict.muNeg.ofLp i * dict.muNeg.ofLp j +
      ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)

lemma targetWStar_def {d M : ℕ} (dict : TokenMixtureDictionary d M) :
    targetWStar dict = Matrix.of fun i j ↦
      dict.muPos.ofLp i * dict.muPos.ofLp j +
        dict.muNeg.ofLp i * dict.muNeg.ofLp j +
        ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j) := by rfl

@[simp]
lemma targetWStar_apply {d M : ℕ} (dict : TokenMixtureDictionary d M) (i j : Fin d) :
    targetWStar dict i j =
      dict.muPos.ofLp i * dict.muPos.ofLp j +
        dict.muNeg.ofLp i * dict.muNeg.ofLp j +
        ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j) := by rfl

/-- Normalized optimal decoder $\mathbf{U}_{\mathrm{opt}} = \frac{1}{S\sqrt{2T}} \mathbf{U}_\star$
with $\|\mathbf{U}_{\mathrm{opt}}\|_F = 1$ (`eq:Wstar`). -/
noncomputable def optU {d M : ℕ} (T : ℕ) (S : ℝ) (dict : TokenMixtureDictionary d M) :
    Matrix (Fin T) (Fin d) ℝ :=
  (S * Real.sqrt (2 * (T : ℝ)))⁻¹ • targetUStar T dict

lemma optU_def {d M : ℕ} (T : ℕ) (S : ℝ) (dict : TokenMixtureDictionary d M) :
    optU T S dict = (S * Real.sqrt (2 * (T : ℝ)))⁻¹ • targetUStar T dict := by rfl

@[simp]
lemma optU_apply {d M : ℕ} (T : ℕ) (S : ℝ) (dict : TokenMixtureDictionary d M)
    (t : Fin T) (j : Fin d) :
    optU T S dict t j = (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * targetUStar T dict t j := by rfl

/-- Normalized optimal key-query matrix $\mathbf{W}_{\mathrm{opt}} = \frac{1}{S^2 \sqrt{2(M+1)}}
\mathbf{W}_\star$ with $\|\mathbf{W}_{\mathrm{opt}}\|_F = 1$ (`eq:Wstar`). -/
noncomputable def optW {d M : ℕ} (S : ℝ) (dict : TokenMixtureDictionary d M) :
    Matrix (Fin d) (Fin d) ℝ :=
  (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ • targetWStar dict

lemma optW_def {d M : ℕ} (S : ℝ) (dict : TokenMixtureDictionary d M) :
    optW S dict = (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ • targetWStar dict := by rfl

@[simp]
lemma optW_apply {d M : ℕ} (S : ℝ) (dict : TokenMixtureDictionary d M) (i j : Fin d) :
    optW S dict i j = (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ * targetWStar dict i j := by rfl

/-- First-phase gradient-descent step from zero initialization on $n_1$ samples for head $h$ with
head-specific step size $\alpha_h$ (`specific_results.tex`, L133):
$\boldsymbol{\theta}_h^{(1)} = -\alpha_h \sqrt{H} \nabla_{\boldsymbol{\theta}_h}
\widehat{L}_{n_1}(\mathbf{0})$. -/
noncomputable def firstPhaseStep {n₁ H T d : ℕ}
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) (αh : ℝ) (h : Fin H) :
    SingleHeadSpace T d :=
  -(αh * Real.sqrt H) • headSlice (gradient (empiricalRisk S₁) (0 : MultiHeadSpace H T d)) h

lemma firstPhaseStep_def {n₁ H T d : ℕ}
    (S₁ : Fin n₁ → Matrix (Fin T) (Fin d) ℝ × ℝ) (αh : ℝ) (h : Fin H) :
    firstPhaseStep S₁ αh h =
      -(αh * Real.sqrt H) •
        headSlice (gradient (empiricalRisk S₁) (0 : MultiHeadSpace H T d)) h := by rfl

/-- Parameterization of the second-phase initialization head (`eq:init` in `ntk.tex`):
$\mathbf{W}_h^{(1)} = \mathbf{0}$ and $\mathbf{U}_h^{(1)} = \alpha_h \mathbf{1}_T
(\frac{\zeta}{2} \mathbf{u}_\star^\top + \mathbf{p}^\top)$. -/
noncomputable def firstPhaseInitHead {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) : SingleHeadSpace T d :=
  mkHeadParam (Matrix.of fun _ j ↦ αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j)) 0

lemma firstPhaseInitHead_def {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    firstPhaseInitHead T dict ζ αh p =
      mkHeadParam
        (Matrix.of fun _ j ↦ αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j)) 0 := by rfl

@[simp]
lemma projW_firstPhaseInitHead {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    projW (firstPhaseInitHead T dict ζ αh p) = 0 :=
  projW_mkHeadParam _ _

@[simp]
lemma projU_firstPhaseInitHead {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    projU (firstPhaseInitHead T dict ζ αh p) =
      Matrix.of fun _ j ↦ αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j) := by
  simp [firstPhaseInitHead_def]

@[simp]
lemma firstPhaseInitHead_apply_inl {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin d) :
    (firstPhaseInitHead T dict ζ αh p).ofLp (Sum.inl (t, j)) =
      αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j) := by
  simp [firstPhaseInitHead_def]

@[simp]
lemma firstPhaseInitHead_apply_inr {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (firstPhaseInitHead T dict ζ αh p).ofLp (Sum.inr (i, j)) = 0 := by
  simp [firstPhaseInitHead_def]

lemma projU_firstPhaseInitHead_apply {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) (t : Fin T) (j : Fin d) :
    projU (firstPhaseInitHead T dict ζ αh p) t j =
      αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j) := by
  simp

/-- Single-head NTK separator $\boldsymbol{\theta}_\star(\alpha) = (\mathbf{U}_{\mathrm{opt}},
\mathrm{sign}(\alpha) \mathbf{W}_{\mathrm{opt}})$ (`lem: singlehead ntk`), where for $\alpha \in
\{\pm 1\}$ the sign multiplier is $\alpha$ itself (more generally `if 0 ≤ α then 1 else -1`). -/
noncomputable def singleHeadNtkStar {d M : ℕ} (T : ℕ) (S : ℝ)
    (dict : TokenMixtureDictionary d M) (α : ℝ) : SingleHeadSpace T d :=
  mkHeadParam (optU T S dict) ((if 0 ≤ α then (1 : ℝ) else -1) • optW S dict)

lemma singleHeadNtkStar_def {d M : ℕ} (T : ℕ) (S : ℝ)
    (dict : TokenMixtureDictionary d M) (α : ℝ) :
    singleHeadNtkStar T S dict α =
      mkHeadParam (optU T S dict) ((if 0 ≤ α then (1 : ℝ) else -1) • optW S dict) := by rfl

/-- NTK margin $\gamma_\star$ from Eq. (`eq:gammastar`) of Proposition (`propo:good init dm1`). -/
noncomputable def ntkMarginGammaStar (T M : ℕ) (ζ S Z Zmu Znu P : ℝ) : ℝ :=
  let Zbar := max Zmu Znu
  (T : ℝ) * (1 - ζ) * ζ *
      (ζ * S ^ 4 - 7 * Zbar * S ^ 2 - 12 * Zbar ^ 2 - 16 * Zbar ^ 3 / S ^ 2) /
      (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
    P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 +
    S * Real.sqrt T * (ζ - 2 * (1 - ζ) * Zmu / S ^ 2) / Real.sqrt 2

lemma ntkMarginGammaStar_def (T M : ℕ) (ζ S Z Zmu Znu P : ℝ) :
    ntkMarginGammaStar T M ζ S Z Zmu Znu P =
      (T : ℝ) * (1 - ζ) * ζ *
          (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
            16 * max Zmu Znu ^ 3 / S ^ 2) /
          (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
        P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 +
        S * Real.sqrt T * (ζ - 2 * (1 - ζ) * Zmu / S ^ 2) / Real.sqrt 2 := by rfl

/-- Saturated single-head attention margin $\gamma_{\mathrm{attn}}(\varepsilon) =
\frac{\sqrt{T}}{\sqrt{2} S} (S^2 (1 - \varepsilon) - 2 \varepsilon Z_\mu)$ (`eq:margin single`). -/
noncomputable def attnMarginGamma (T : ℕ) (S Zmu ε : ℝ) : ℝ :=
  Real.sqrt T / (Real.sqrt 2 * S) * (S ^ 2 * (1 - ε) - 2 * ε * Zmu)

lemma attnMarginGamma_def (T : ℕ) (S Zmu ε : ℝ) :
    attnMarginGamma T S Zmu ε =
      Real.sqrt T / (Real.sqrt 2 * S) * (S ^ 2 * (1 - ε) - 2 * ε * Zmu) := by rfl

/-- Oracle linear classifier margin $\gamma_{\mathrm{lin}} = \frac{S \sqrt{T}}{\sqrt{2}}
(\zeta - 2(1 - \zeta) \frac{Z_\mu}{S^2})$ from Appendix G (`eq:gammalin`). -/
noncomputable def linearMarginGamma (T : ℕ) (ζ S Zmu : ℝ) : ℝ :=
  S * Real.sqrt T / Real.sqrt 2 * (ζ - 2 * (1 - ζ) * Zmu / S ^ 2)

lemma linearMarginGamma_def (T : ℕ) (ζ S Zmu : ℝ) :
    linearMarginGamma T ζ S Zmu =
      S * Real.sqrt T / Real.sqrt 2 * (ζ - 2 * (1 - ζ) * Zmu / S ^ 2) := by rfl

/-- Rademacher sign $+1$ or $-1$ associated to a Boolean coin flip. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
lemma boolSign_true : boolSign true = 1 := by rfl

@[simp]
lemma boolSign_false : boolSign false = -1 := by rfl

@[simp]
lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

@[simp]
lemma sq_boolSign (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

/-! ### Foundational Norm Identities for DM1 Target Parameters -/

/-- Under orthogonal equal-energy patterns, $\|\mathbf{u}_\star\|_2^2 = 2 S^2$. -/
lemma norm_sq_oracleClassifier {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    ‖oracleClassifier dict‖ ^ 2 = 2 * S ^ 2 := by
  rcases hdict with ⟨_, hpos, hneg, _, horth, _, _, _⟩
  rw [oracleClassifier_def, norm_sub_sq_real, hpos, hneg, horth]
  ring

/-- Under orthogonal equal-energy patterns, $\|\mathbf{u}_\star\|_2 = \sqrt{2} S$. -/
lemma norm_oracleClassifier {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    ‖oracleClassifier dict‖ = Real.sqrt 2 * S := by
  have hS : 0 ≤ S := hdict.1.le
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_oracleClassifier hdict,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hS]

/-- Under orthogonal equal-energy patterns, $\|\mathbf{U}_\star\|_F^2 = 2 T S^2$. -/
lemma matFrobNorm_sq_targetUStar {d M : ℕ} (T : ℕ) {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    matFrobNorm (targetUStar T dict) ^ 2 = 2 * (T : ℝ) * S ^ 2 := by
  rw [matFrobNorm_sq]
  have hrow : ∑ j : Fin d, (oracleClassifier dict).ofLp j ^ 2 = ‖oracleClassifier dict‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]
  simp only [targetUStar_apply, hrow, norm_sq_oracleClassifier hdict, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Under orthogonal equal-energy patterns, $\|\mathbf{W}_\star\|_F^2 = 2 (M + 1) S^4$. -/
lemma matFrobNorm_sq_targetWStar {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    matFrobNorm (targetWStar dict) ^ 2 = 2 * ((M : ℝ) + 1) * S ^ 4 := by
  rcases hdict with ⟨_, hpos, hneg, hnu, hpm, hpnu, hnnu, hpair⟩
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, u.ofLp i * v.ofLp i = ⟪u, v⟫_ℝ := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hsq : ∀ u : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, u.ofLp i ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    simpa [sq, real_inner_self_eq_norm_sq] using hdot u u
  let s : EuclideanSpace ℝ (Fin d) := dict.muPos + dict.muNeg
  have hs_sq : ∑ j : Fin d, (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2 = 2 * S ^ 2 := by
    have : ∑ j : Fin d, (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2 = ‖s‖ ^ 2 := hsq s
    rw [this, show s = dict.muPos + dict.muNeg from rfl, norm_add_sq_real, hpos, hneg, hpm]
    ring
  rw [matFrobNorm_sq]
  have hexpand : ∀ i j : Fin d, (targetWStar dict i j) ^ 2 =
      dict.muPos.ofLp i ^ 2 * dict.muPos.ofLp j ^ 2 +
      dict.muNeg.ofLp i ^ 2 * dict.muNeg.ofLp j ^ 2 +
      2 * (dict.muPos.ofLp i * dict.muNeg.ofLp i) * (dict.muPos.ofLp j * dict.muNeg.ofLp j) +
      2 * ∑ ℓ : Fin M, (dict.muPos.ofLp i * (dict.nu ℓ).ofLp i) *
        (dict.muPos.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
      2 * ∑ ℓ : Fin M, (dict.muNeg.ofLp i * (dict.nu ℓ).ofLp i) *
        (dict.muNeg.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
      ∑ ℓ : Fin M, ∑ ℓ' : Fin M, ((dict.nu ℓ).ofLp i * (dict.nu ℓ').ofLp i) *
        (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2 := by
    intro i j
    rw [targetWStar_apply]
    have hsum_sq : (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) ^ 2 =
        ∑ ℓ : Fin M, ∑ ℓ' : Fin M, ((dict.nu ℓ).ofLp i * (dict.nu ℓ').ofLp i) *
          (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ' _ ↦ by ring
    have h1 : 2 * (dict.muPos.ofLp i * dict.muPos.ofLp j) *
        (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) =
        2 * ∑ ℓ : Fin M, (dict.muPos.ofLp i * (dict.nu ℓ).ofLp i) *
          (dict.muPos.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have h2 : 2 * (dict.muNeg.ofLp i * dict.muNeg.ofLp j) *
        (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) =
        2 * ∑ ℓ : Fin M, (dict.muNeg.ofLp i * (dict.nu ℓ).ofLp i) *
          (dict.muNeg.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    linarith [show (dict.muPos.ofLp i * dict.muPos.ofLp j +
        dict.muNeg.ofLp i * dict.muNeg.ofLp j +
        ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) ^ 2 =
        dict.muPos.ofLp i ^ 2 * dict.muPos.ofLp j ^ 2 +
        dict.muNeg.ofLp i ^ 2 * dict.muNeg.ofLp j ^ 2 +
        2 * (dict.muPos.ofLp i * dict.muNeg.ofLp i) * (dict.muPos.ofLp j * dict.muNeg.ofLp j) +
        2 * (dict.muPos.ofLp i * dict.muPos.ofLp j) *
          (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
        2 * (dict.muNeg.ofLp i * dict.muNeg.ofLp j) *
          (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
        (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) ^ 2 by ring]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hsum_i : ∀ j : Fin d, ∑ i : Fin d,
      (dict.muPos.ofLp i ^ 2 * dict.muPos.ofLp j ^ 2 +
      dict.muNeg.ofLp i ^ 2 * dict.muNeg.ofLp j ^ 2 +
      2 * (dict.muPos.ofLp i * dict.muNeg.ofLp i) * (dict.muPos.ofLp j * dict.muNeg.ofLp j) +
      2 * ∑ ℓ : Fin M, (dict.muPos.ofLp i * (dict.nu ℓ).ofLp i) *
        (dict.muPos.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
      2 * ∑ ℓ : Fin M, (dict.muNeg.ofLp i * (dict.nu ℓ).ofLp i) *
        (dict.muNeg.ofLp j * (dict.muPos.ofLp j + dict.muNeg.ofLp j)) +
      ∑ ℓ : Fin M, ∑ ℓ' : Fin M, ((dict.nu ℓ).ofLp i * (dict.nu ℓ').ofLp i) *
        (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2) =
      S ^ 2 * dict.muPos.ofLp j ^ 2 + S ^ 2 * dict.muNeg.ofLp j ^ 2 +
      (M : ℝ) * S ^ 2 * (dict.muPos.ofLp j + dict.muNeg.ofLp j) ^ 2 := by
    intro j
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsq dict.muPos, hpos, hsq dict.muNeg, hneg, hdot dict.muPos dict.muNeg, hpm]
    have hcross1 : (∑ i : Fin d, dict.muPos.ofLp i * ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [hdot dict.muPos (dict.nu ℓ), hpnu ℓ]
    have hcross2 : (∑ i : Fin d, dict.muNeg.ofLp i * ∑ ℓ : Fin M, (dict.nu ℓ).ofLp i) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [hdot dict.muNeg (dict.nu ℓ), hnnu ℓ]
    have hnu_sum : (∑ i : Fin d, (∑ ℓ : Fin M, (dict.nu ℓ).ofLp i) *
        ∑ ℓ' : Fin M, (dict.nu ℓ').ofLp i) = (M : ℝ) * S ^ 2 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ ℓ : Fin M, S ^ 2
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_eq_single ℓ]
        · rw [hdot (dict.nu ℓ) (dict.nu ℓ), real_inner_self_eq_norm_sq, hnu ℓ]
        · intro ℓ' _ hne
          rw [hdot (dict.nu ℓ) (dict.nu ℓ'), hpair hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
      · simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcross1, hcross2, hnu_sum]
    ring
  simp_rw [hsum_i, Finset.sum_add_distrib, ← Finset.mul_sum, hsq dict.muPos, hpos,
    hsq dict.muNeg, hneg, hs_sq]
  ring

/-- Under orthogonal equal-energy patterns and $T > 0$, $\|\mathbf{U}_{\mathrm{opt}}\|_F = 1$. -/
lemma matFrobNorm_optU {d M T : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    matFrobNorm (optU T S dict) = 1 := by
  have hS : 0 < S := hdict.1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsq : matFrobNorm (optU T S dict) ^ 2 = 1 := by
    rw [matFrobNorm_sq]
    have hfactor : ∑ i : Fin T, ∑ j : Fin d, optU T S dict i j ^ 2 =
        ((S * Real.sqrt (2 * (T : ℝ)))⁻¹) ^ 2 * matFrobNorm (targetUStar T dict) ^ 2 := by
      rw [matFrobNorm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [optU_apply, mul_pow]
    rw [hfactor, matFrobNorm_sq_targetUStar T hdict, inv_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hS.ne', hT_pos.ne']
  have hnn : 0 ≤ matFrobNorm (optU T S dict) := by
    rw [matFrobNorm_def]; exact Real.sqrt_nonneg _
  nlinarith [sq_nonneg (matFrobNorm (optU T S dict) - 1)]

/-- Under orthogonal equal-energy patterns, $\|\mathbf{W}_{\mathrm{opt}}\|_F = 1$. -/
lemma matFrobNorm_optW {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) :
    matFrobNorm (optW S dict) = 1 := by
  have hS : 0 < S := hdict.1
  have hM_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hsq : matFrobNorm (optW S dict) ^ 2 = 1 := by
    rw [matFrobNorm_sq]
    have hfactor : ∑ i : Fin d, ∑ j : Fin d, optW S dict i j ^ 2 =
        ((S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹) ^ 2 * matFrobNorm (targetWStar dict) ^ 2 := by
      rw [matFrobNorm_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [optW_apply, mul_pow]
    rw [hfactor, matFrobNorm_sq_targetWStar hdict, inv_pow, mul_pow,
      Real.sq_sqrt hM_pos.le]
    field_simp [hS.ne', hM_pos.ne']
  have hnn : 0 ≤ matFrobNorm (optW S dict) := by
    rw [matFrobNorm_def]; exact Real.sqrt_nonneg _
  nlinarith [sq_nonneg (matFrobNorm (optW S dict) - 1)]

/-- Under orthogonal equal-energy patterns and $T > 0$, the single-head NTK separator satisfies
$\|\boldsymbol{\theta}_\star(\alpha)\|_2 = \sqrt{2}$. -/
lemma norm_singleHeadNtkStar {d M T : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) (α : ℝ) :
    ‖singleHeadNtkStar T S dict α‖ = Real.sqrt 2 := by
  have hsq : ‖singleHeadNtkStar T S dict α‖ ^ 2 = 2 := by
    rw [singleHeadNtkStar_def, norm_sq_mkHeadParam, matFrobNorm_optU hT hdict]
    have hsign : matFrobNorm ((if 0 ≤ α then (1 : ℝ) else -1) • optW S dict) ^ 2 =
        matFrobNorm (optW S dict) ^ 2 := by
      rw [matFrobNorm_sq, matFrobNorm_sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsign, matFrobNorm_optW hdict]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

end Papers.arxiv_2310_12680
