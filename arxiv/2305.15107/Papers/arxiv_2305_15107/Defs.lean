module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.TwoOffDiagonals
public import PaperLib.Analysis.Toeplitz.Matrix

/-!
# Definitions for Two-Off-Diagonal Toeplitz Eigenvalue Construction

This module formalizes all core definitions, parameters, generating symbols, exponent matrices,
reduced spectral matrices, corner-perturbation matrices, and Appendix A algorithmic constructors
from Sven-Erik Ekström and David Meadon, *On the eigenvalues of Toeplitz matrices with two
off-diagonals* (`arXiv:2305.15107`), reusing canonical `MeasureTheory.fourierCoeff1D` and
`Matrix.toeplitz1D` from `PaperLib.Analysis.Toeplitz.Matrix`:

- **Spectral reduction parameters (`sec:main:propfull`, `sec:main:constructposreal`)**:
  `gammaParam` (`γ = gcd(r, s)`), `sigmaParam` (`σ = r + s`), `omegaParam` (`ω = σ / γ`),
  `betaSigma` (`β_σ`), `nSigma` (`n_σ`), `betaGamma` (`β_γ`), `nGamma` (`n_γ`), `rGamma` (`r_γ`),
  `sGamma` (`s_γ`), `sigmaGamma` (`σ_γ`), `betaGammaSigma` (`(β_γ)_σ`),
  `nGammaSigma` (`(n_γ)_σ`), and `zeroEigCount` (`n₀`).
- **Generating symbols and Toeplitz matrices (`sec:int`, `sec:main:propposreal`)**:
  `twoOffDiagGeneralCoeff`, `twoOffDiagGeneralSymbol`, `symmetrisedSymbol`, `gSymbol`,
  `toeplitzG`, `toeplitzGInt`, `armSymbol`, `posArmSymbol`, `cUnitSymbol`, `bSymbol`,
  `shapiroRealSymbol`, `spectralRadiusBoundPow`, `spectralRadiusBound`, and
  `shiftedBinomialSymbol`.
- **Exponent matrices, reduced blocks, and Appendix A constructors
  (`sec:main:bg1`, `sec:appendix`)**:
  `permOrder`, `matrixM`, `matrixP`, `rawBMatrix`, `reducedBMatrix`, `cornerPerturbationR`,
  `appendixToeplitz`, `appendixRectToeplitz`, `appendixConstructShiftedTncm`,
  `appendixConstructMP`, `appendixConstructB`, and `appendixCharacteristicPoly`.

## Main declarations

- `Papers.arxiv_2305_15107.gammaParam`, `Papers.arxiv_2305_15107.sigmaParam`,
  `Papers.arxiv_2305_15107.omegaParam`, `Papers.arxiv_2305_15107.betaSigma`,
  `Papers.arxiv_2305_15107.nSigma`, `Papers.arxiv_2305_15107.betaGamma`,
  `Papers.arxiv_2305_15107.nGamma`, `Papers.arxiv_2305_15107.rGamma`,
  `Papers.arxiv_2305_15107.sGamma`, `Papers.arxiv_2305_15107.zeroEigCount`.
- `Papers.arxiv_2305_15107.twoOffDiagGeneralCoeff`,
  `Papers.arxiv_2305_15107.twoOffDiagGeneralSymbol`,
  `Papers.arxiv_2305_15107.symmetrisedSymbol`, `Papers.arxiv_2305_15107.gSymbol`,
  `Papers.arxiv_2305_15107.toeplitzG`, `Papers.arxiv_2305_15107.bSymbol`,
  `Papers.arxiv_2305_15107.shapiroRealSymbol`, `Papers.arxiv_2305_15107.spectralRadiusBoundPow`,
  `Papers.arxiv_2305_15107.spectralRadiusBound`.
- `Papers.arxiv_2305_15107.matrixM`, `Papers.arxiv_2305_15107.matrixP`,
  `Papers.arxiv_2305_15107.rawBMatrix`, `Papers.arxiv_2305_15107.reducedBMatrix`,
  `Papers.arxiv_2305_15107.cornerPerturbationR`, `Papers.arxiv_2305_15107.appendixConstructMP`,
  `Papers.arxiv_2305_15107.appendixConstructB`,
  `Papers.arxiv_2305_15107.appendixCharacteristicPoly`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.15107`):
- Section `\ref{sec:int}` (`\eqref{eq:symbol}`, `\eqref{eq:symmetrised}`, `\eqref{eq:intro:g}`,
  `\eqref{eq:intro:Tng}`): `twoOffDiagGeneralCoeff`, `twoOffDiagGeneralSymbol`,
  `symmetrisedSymbol`, `gSymbol`, `toeplitzG`, `toeplitzGInt` (with canonical
  `MeasureTheory.fourierCoeff1D` and `Matrix.toeplitz1D`).
- Subsection `\ref{sec:main:propfull}` (`\eqref{eq:gamma}`–`\eqref{eq:n0}`): `gammaParam`,
  `sigmaParam`, `omegaParam`, `betaSigma`, `nSigma`, `zeroEigCount`, `armSymbol`.
- Subsection `\ref{sec:main:propposreal}` (`\eqref{eq:b}`, `\eqref{eq:shapirob}`,
  `\eqref{eq:bcmc}`): `spectralRadiusBoundPow`, `spectralRadiusBound`, `posArmSymbol`, `bSymbol`,
  `shapiroRealSymbol`, `cUnitSymbol`.
- Subsection `\ref{sec:main:constructposreal}` (`\eqref{eq:bg}`–`\eqref{eq:ngs}`,
  `\eqref{eq:realEigMatCode}`, `\eqref{results:Mmatrix}`, `\eqref{results:Pmatrix}`):
  `betaGamma`, `nGamma`, `rGamma`, `sGamma`, `sigmaGamma`, `betaGammaSigma`, `nGammaSigma`,
  `shiftedBinomialSymbol`, `permOrder`, `matrixM`, `matrixP`, `rawBMatrix`, `reducedBMatrix`,
  `cornerPerturbationR`.
- Appendix `\ref{sec:appendix}` (`\ref{code:packages}`–`\ref{code:alleigs}`): `appendixToeplitz`,
  `appendixRectToeplitz`, `appendixConstructShiftedTncm`, `appendixConstructMP`,
  `appendixConstructB`, `appendixCharacteristicPoly`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Matrix

/-! ### 1. Arithmetic and Spectral Reduction Parameters -/

section Parameters

/-- Greatest common divisor `γ = gcd(r, s)`. -/
@[expose] def gammaParam (r s : ℕ) : ℕ := Nat.gcd r s

theorem gammaParam_def (r s : ℕ) : gammaParam r s = Nat.gcd r s := rfl

/-- Sum of off-diagonal offsets `σ = r + s`. -/
@[expose] def sigmaParam (r s : ℕ) : ℕ := r + s

theorem sigmaParam_def (r s : ℕ) : sigmaParam r s = r + s := rfl

/-- Number of distinct star arms `ω = σ / γ`. -/
@[expose] def omegaParam (r s : ℕ) : ℕ := sigmaParam r s / gammaParam r s

theorem omegaParam_def (r s : ℕ) : omegaParam r s = sigmaParam r s / gammaParam r s := rfl

/-- Remainder `β_σ = n mod σ`. -/
@[expose] def betaSigma (n r s : ℕ) : ℕ := n % sigmaParam r s

theorem betaSigma_def (n r s : ℕ) : betaSigma n r s = n % sigmaParam r s := rfl

/-- Quotient `n_σ = (n - β_σ) / σ`. -/
@[expose] def nSigma (n r s : ℕ) : ℕ := (n - betaSigma n r s) / sigmaParam r s

theorem nSigma_def (n r s : ℕ) : nSigma n r s = (n - betaSigma n r s) / sigmaParam r s := rfl

/-- Remainder `β_γ = n mod γ`. -/
@[expose] def betaGamma (n r s : ℕ) : ℕ := n % gammaParam r s

theorem betaGamma_def (n r s : ℕ) : betaGamma n r s = n % gammaParam r s := rfl

/-- Quotient `n_γ = (n - β_γ) / γ`. -/
@[expose] def nGamma (n r s : ℕ) : ℕ := (n - betaGamma n r s) / gammaParam r s

theorem nGamma_def (n r s : ℕ) : nGamma n r s = (n - betaGamma n r s) / gammaParam r s := rfl

/-- Coprime-reduced lower off-diagonal index `r_γ = r / γ`. -/
@[expose] def rGamma (r s : ℕ) : ℕ := r / gammaParam r s

theorem rGamma_def (r s : ℕ) : rGamma r s = r / gammaParam r s := rfl

/-- Coprime-reduced upper off-diagonal index `s_γ = s / γ`. -/
@[expose] def sGamma (r s : ℕ) : ℕ := s / gammaParam r s

theorem sGamma_def (r s : ℕ) : sGamma r s = s / gammaParam r s := rfl

/-- Coprime-reduced offset sum `σ_γ = r_γ + s_γ`. -/
@[expose] def sigmaGamma (r s : ℕ) : ℕ := rGamma r s + sGamma r s

theorem sigmaGamma_def (r s : ℕ) : sigmaGamma r s = rGamma r s + sGamma r s := rfl

/-- Remainder `(β_γ)_σ = n_γ mod σ_γ`. -/
@[expose] def betaGammaSigma (n r s : ℕ) : ℕ := nGamma n r s % sigmaGamma r s

theorem betaGammaSigma_def (n r s : ℕ) :
    betaGammaSigma n r s = nGamma n r s % sigmaGamma r s := rfl

/-- Quotient `(n_γ)_σ = (n_γ - (β_γ)_σ) / σ_γ`. -/
@[expose] def nGammaSigma (n r s : ℕ) : ℕ := (nGamma n r s - betaGammaSigma n r s) / sigmaGamma r s

theorem nGammaSigma_def (n r s : ℕ) :
    nGammaSigma n r s = (nGamma n r s - betaGammaSigma n r s) / sigmaGamma r s := rfl

/-- Multiplicity `n₀ = (γ - β_γ)(n_γ mod ω) + β_γ((n_γ + 1) mod ω)` of the zero eigenvalue of
`T_n(g_{r,s})`. -/
@[expose] def zeroEigCount (n r s : ℕ) : ℕ :=
  (gammaParam r s - betaGamma n r s) * (nGamma n r s % omegaParam r s) +
    betaGamma n r s * ((nGamma n r s + 1) % omegaParam r s)

theorem zeroEigCount_def (n r s : ℕ) :
    zeroEigCount n r s =
      (gammaParam r s - betaGamma n r s) * (nGamma n r s % omegaParam r s) +
        betaGamma n r s * ((nGamma n r s + 1) % omegaParam r s) := rfl

end Parameters

/-! ### 2. Generating Symbols, Fourier Coefficients, and Toeplitz Matrices -/

section Symbols

/-- Fourier coefficient sequence of `f(θ) = f̂₀ + f̂_r e^{i r θ} + f̂_{-s} e^{-i s θ}`. -/
def twoOffDiagGeneralCoeff (r s : ℕ) (f₀ fr fms : ℂ) (k : ℤ) : ℂ :=
  (if k = 0 then f₀ else 0) + (if k = (r : ℤ) then fr else 0) + (if k = -(s : ℤ) then fms else 0)

theorem twoOffDiagGeneralCoeff_def (r s : ℕ) (f₀ fr fms : ℂ) (k : ℤ) :
    twoOffDiagGeneralCoeff r s f₀ fr fms k =
      (if k = 0 then f₀ else 0) + (if k = (r : ℤ) then fr else 0) +
        (if k = -(s : ℤ) then fms else 0) := by
  dsimp only [twoOffDiagGeneralCoeff]

/-- General two-off-diagonal symbol `f(θ) = f̂₀ + f̂_r e^{i r θ} + f̂_{-s} e^{-i s θ}`. -/
def twoOffDiagGeneralSymbol (r s : ℕ) (f₀ fr fms : ℂ) (θ : ℝ) : ℂ :=
  f₀ + fr * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) +
    fms * Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ))

theorem twoOffDiagGeneralSymbol_def (r s : ℕ) (f₀ fr fms : ℂ) (θ : ℝ) :
    twoOffDiagGeneralSymbol r s f₀ fr fms θ =
      f₀ + fr * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) +
        fms * Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ)) := by
  dsimp only [twoOffDiagGeneralSymbol]

/-- Symmetrised symbol `f̄(θ) = f̂₀ + μ₀ (e^{i r θ} + e^{-i s θ})`,
where `μ₀^{r + s} = f̂_r^s f̂_{-s}^r`. -/
def symmetrisedSymbol (r s : ℕ) (f₀ mu₀ : ℂ) (θ : ℝ) : ℂ :=
  f₀ + mu₀ * Matrix.twoOffDiagSymbol r s θ

theorem symmetrisedSymbol_def (r s : ℕ) (f₀ mu₀ : ℂ) (θ : ℝ) :
    symmetrisedSymbol r s f₀ mu₀ θ = f₀ + mu₀ * Matrix.twoOffDiagSymbol r s θ := by
  dsimp only [symmetrisedSymbol]

/-- Normalized two-off-diagonal symbol `g_{r,s}(θ) = e^{i r θ} + e^{-i s θ}`. -/
def gSymbol (r s : ℕ) (θ : ℝ) : ℂ := Matrix.twoOffDiagSymbol r s θ

theorem gSymbol_def (r s : ℕ) (θ : ℝ) : gSymbol r s θ = Matrix.twoOffDiagSymbol r s θ := by
  dsimp only [gSymbol]

/-- Complex `n × n` Toeplitz matrix `T_n(g_{r,s})` with `1`s on the `r`-th subdiagonal and `-s`-th
superdiagonal. -/
def toeplitzG (n r s : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.toeplitz n (Matrix.twoOffDiagCoeff r s (R := ℂ))

theorem toeplitzG_def (n r s : ℕ) :
    toeplitzG n r s = Matrix.toeplitz n (Matrix.twoOffDiagCoeff r s (R := ℂ)) := by
  dsimp only [toeplitzG]

/-- Integer `n × n` Toeplitz matrix `T_n(g_{r,s})` over `ℤ`. -/
def toeplitzGInt (n r s : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.toeplitz n (Matrix.twoOffDiagCoeff r s (R := ℤ))

theorem toeplitzGInt_def (n r s : ℕ) :
    toeplitzGInt n r s = Matrix.toeplitz n (Matrix.twoOffDiagCoeff r s (R := ℤ)) := by
  dsimp only [toeplitzGInt]

/-- Parametrization `g_{r,s}(θ / σ + 2 π α / σ)` of arm `α` of the star spectrum. -/
def armSymbol (r s : ℕ) (alpha : ℕ) (θ : ℝ) : ℂ :=
  gSymbol r s (θ / (sigmaParam r s : ℝ) + (alpha : ℝ) * (2 * Real.pi / (sigmaParam r s : ℝ)))

theorem armSymbol_def (r s : ℕ) (alpha : ℕ) (θ : ℝ) :
    armSymbol r s alpha θ =
      gSymbol r s
        (θ / (sigmaParam r s : ℝ) + (alpha : ℝ) * (2 * Real.pi / (sigmaParam r s : ℝ))) := by
  dsimp only [armSymbol]

/-- Positive-real arm function `a_{r,s}(θ) = g_{r,s}(θ / σ)`. -/
def posArmSymbol (r s : ℕ) (θ : ℝ) : ℂ := armSymbol r s 0 θ

theorem posArmSymbol_def (r s : ℕ) (θ : ℝ) : posArmSymbol r s θ = armSymbol r s 0 θ := by
  dsimp only [posArmSymbol]

/-- Elementary factor `c(θ) = 1 + e^{i θ}`. -/
def cUnitSymbol (θ : ℝ) : ℂ := 1 + Complex.exp (Complex.I * (θ : ℂ))

theorem cUnitSymbol_def (θ : ℝ) : cUnitSymbol θ = 1 + Complex.exp (Complex.I * (θ : ℂ)) := by
  dsimp only [cUnitSymbol]

/-- Powered arm symbol `b_{r,s}(θ) = c(θ)^r c(-θ)^s`. -/
def bSymbol (r s : ℕ) (θ : ℝ) : ℂ := cUnitSymbol θ ^ r * cUnitSymbol (-θ) ^ s

theorem bSymbol_def (r s : ℕ) (θ : ℝ) :
    bSymbol r s θ = cUnitSymbol θ ^ r * cUnitSymbol (-θ) ^ s := by
  dsimp only [bSymbol]

/-- Real-valued Shapiro–Böttcher symbol
`𝔟_{r,s}(θ) = sin^σ(θ) / (sin^r((r / σ) θ) sin^s((s / σ) θ))`. -/
def shapiroRealSymbol (r s : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ ^ (r + s) /
    (Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ r *
      Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ s)

theorem shapiroRealSymbol_def (r s : ℕ) (θ : ℝ) :
    shapiroRealSymbol r s θ =
      Real.sin θ ^ (r + s) /
        (Real.sin ((r : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ r *
          Real.sin ((s : ℝ) / ((r + s : ℕ) : ℝ) * θ) ^ s) := by
  dsimp only [shapiroRealSymbol]

/-- Power `R^σ = σ^σ / (r^r s^s)` of the spectral radius bound for `T_n(g_{r,s})`. -/
def spectralRadiusBoundPow (r s : ℕ) : ℝ :=
  ((r + s : ℕ) : ℝ) ^ (r + s) / ((r : ℝ) ^ r * (s : ℝ) ^ s)

theorem spectralRadiusBoundPow_def (r s : ℕ) :
    spectralRadiusBoundPow r s =
      ((r + s : ℕ) : ℝ) ^ (r + s) / ((r : ℝ) ^ r * (s : ℝ) ^ s) := by
  dsimp only [spectralRadiusBoundPow]

/-- Spectral radius bound `R = (σ^σ / (r^r s^s))^{1 / σ}`. -/
def spectralRadiusBound (r s : ℕ) : ℝ :=
  (spectralRadiusBoundPow r s) ^ ((1 : ℝ) / ((r + s : ℕ) : ℝ))

theorem spectralRadiusBound_def (r s : ℕ) :
    spectralRadiusBound r s =
      (spectralRadiusBoundPow r s) ^ ((1 : ℝ) / ((r + s : ℕ) : ℝ)) := by
  dsimp only [spectralRadiusBound]

/-- Shifted binomial symbol `e^{-i θ} c(θ)^m = e^{-i θ} (1 + e^{i θ})^m`. -/
def shiftedBinomialSymbol (m : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (θ : ℂ)) * cUnitSymbol θ ^ m

theorem shiftedBinomialSymbol_def (m : ℕ) (θ : ℝ) :
    shiftedBinomialSymbol m θ = Complex.exp (-Complex.I * (θ : ℂ)) * cUnitSymbol θ ^ m := by
  dsimp only [shiftedBinomialSymbol]

end Symbols

/-! ### 3. Exponent Matrices, Reduced Matrices, and Appendix A Algorithms -/

section ReducedAndAppendix

/-- Column permutation `p_perm` of `Fin r`. -/
@[expose] def permOrder (r s : ℕ) (k : Fin r) : Fin r := Matrix.toeplitzTwoOffDiagPerm r s k

theorem permOrder_def (r s : ℕ) (k : Fin r) :
    permOrder r s k = Matrix.toeplitzTwoOffDiagPerm r s k := by
  dsimp only [permOrder]

/-- Integer exponent matrix `ℳ ∈ ℤ^{σ × r}`. -/
def matrixM (r s : ℕ) : Matrix (Fin (r + s)) (Fin r) ℤ := Matrix.toeplitzTwoOffDiagM r s

theorem matrixM_def (r s : ℕ) : matrixM r s = Matrix.toeplitzTwoOffDiagM r s := by
  dsimp only [matrixM]

/-- Integer exponent matrix `𝒫 ∈ ℤ^{σ × r}`. -/
def matrixP (r s : ℕ) : Matrix (Fin (r + s)) (Fin r) ℤ := Matrix.toeplitzTwoOffDiagP r s

theorem matrixP_def (r s : ℕ) : matrixP r s = Matrix.toeplitzTwoOffDiagP r s := by
  dsimp only [matrixP]

/-- Raw product matrix `B_{n_σ}^{n,r,s} ± R_{n_σ}^{n,r,s}` before corner removal. -/
def rawBMatrix (n r s : ℕ) :
    Matrix (Fin (nSigma n r s)) (Fin (nSigma n r s)) ℤ :=
  Matrix.toeplitzTwoOffDiagRawBlock n r s

theorem rawBMatrix_def (n r s : ℕ) :
    rawBMatrix n r s = Matrix.toeplitzTwoOffDiagRawBlock n r s := by
  dsimp only [rawBMatrix]

/-- Reduced matrix `B_{n_σ}^{n,r,s}` after corner perturbation removal when `β_σ > s`. -/
def reducedBMatrix (n r s : ℕ) :
    Matrix (Fin (nSigma n r s)) (Fin (nSigma n r s)) ℤ :=
  Matrix.toeplitzTwoOffDiagReducedMatrix n r s

theorem reducedBMatrix_def (n r s : ℕ) :
    reducedBMatrix n r s = Matrix.toeplitzTwoOffDiagReducedMatrix n r s := by
  dsimp only [reducedBMatrix]

/-- Low-rank top-right corner perturbation matrix `R_{n_σ}^{n,r,s}` (`0` when `β_σ ≤ s`). -/
def cornerPerturbationR (n r s : ℕ) :
    Matrix (Fin (nSigma n r s)) (Fin (nSigma n r s)) ℤ :=
  let σ := r + s
  let β := n % σ
  let mSize := nSigma n r s
  if _hcorner : s < β ∧ 0 < σ then
    let nLarge := σ ^ 3 + β
    let nMin := min (r - 1) mSize
    let BLarge := Matrix.toeplitzTwoOffDiagRawBlock nLarge r s
    let mLarge := (nLarge - nLarge % σ) / σ
    Matrix.of fun i j ↦
      if _hi : i.1 < nMin ∧ mSize - nMin ≤ j.1 then
        if hlarge : i.1 < mLarge ∧ j.1 - (mSize - nMin) + (mLarge - nMin) < mLarge then
          |BLarge ⟨i.1, hlarge.1⟩ ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hlarge.2⟩|
        else 0
      else 0
  else
    0

theorem cornerPerturbationR_def (n r s : ℕ) :
    cornerPerturbationR n r s =
      let σ := r + s
      let β := n % σ
      let mSize := nSigma n r s
      if _hcorner : s < β ∧ 0 < σ then
        let nLarge := σ ^ 3 + β
        let nMin := min (r - 1) mSize
        let BLarge := Matrix.toeplitzTwoOffDiagRawBlock nLarge r s
        let mLarge := (nLarge - nLarge % σ) / σ
        Matrix.of fun i j ↦
          if _hi : i.1 < nMin ∧ mSize - nMin ≤ j.1 then
            if hlarge : i.1 < mLarge ∧ j.1 - (mSize - nMin) + (mLarge - nMin) < mLarge then
              |BLarge ⟨i.1, hlarge.1⟩ ⟨j.1 - (mSize - nMin) + (mLarge - nMin), hlarge.2⟩|
            else 0
          else 0
      else 0 := by
  dsimp only [cornerPerturbationR]

/-- Appendix A.1 square Toeplitz constructor `toeplitz(n, vc, vr)` from first column `vc` and
first row `vr`. -/
def appendixToeplitz {R : Type*} [Zero R] (n : ℕ) (vc vr : List R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 ≤ i.1 then
      (vc[i.1 - j.1]?).getD 0
    else
      (vr[j.1 - i.1]?).getD 0

theorem appendixToeplitz_apply {R : Type*} [Zero R] (n : ℕ) (vc vr : List R) (i j : Fin n) :
    appendixToeplitz n vc vr i j =
      if j.1 ≤ i.1 then (vc[i.1 - j.1]?).getD 0 else (vr[j.1 - i.1]?).getD 0 := by
  dsimp only [appendixToeplitz, Matrix.of_apply]

/-- Appendix A.1 rectangular Toeplitz constructor `toeplitz(m, n, vc, vr)`. -/
def appendixRectToeplitz {R : Type*} [Zero R] (m n : ℕ) (vc vr : List R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦
    appendixToeplitz (max m n) vc vr ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_max_left m n)⟩
      ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right m n)⟩

theorem appendixRectToeplitz_apply {R : Type*} [Zero R] (m n : ℕ) (vc vr : List R)
    (i : Fin m) (j : Fin n) :
    appendixRectToeplitz m n vc vr i j =
      if j.1 ≤ i.1 then (vc[i.1 - j.1]?).getD 0 else (vr[j.1 - i.1]?).getD 0 := by
  dsimp only [appendixRectToeplitz, appendixToeplitz, Matrix.of_apply]

/-- Appendix A.4 constructor `construct_shifted_Tncm(n, m)`. -/
def appendixConstructShiftedTncm (n m : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  let v : List ℤ := List.ofFn fun k : Fin (m + 1) ↦ (Nat.choose m k.1 : ℤ)
  appendixToeplitz n (v.drop 1) ((v.take 2).reverse)

theorem appendixConstructShiftedTncm_def (n m : ℕ) :
    appendixConstructShiftedTncm n m =
      let v : List ℤ := List.ofFn fun k : Fin (m + 1) ↦ (Nat.choose m k.1 : ℤ)
      appendixToeplitz n (v.drop 1) ((v.take 2).reverse) := by
  dsimp only [appendixConstructShiftedTncm]

/-- Appendix A.3 constructor `construct_M_P(r, s)` building `ℳ` and `𝒫` via repeated integer
ranges and rectangular Toeplitz matrices, followed by column permutation `p_perm` when `r ≠ 1`. -/
def appendixConstructMP (r s : ℕ) :
    Matrix (Fin (r + s)) (Fin r) ℤ × Matrix (Fin (r + s)) (Fin r) ℤ :=
  let σ := r + s
  let mArray : List ℤ :=
    (List.range σ).flatMap fun x ↦ List.replicate r ((x + 1 : ℕ) : ℤ)
  let pArray : List ℤ :=
    (List.range (s + 2)).flatMap fun x ↦ List.replicate r ((x : ℤ) - 1)
  let mRaw :=
    appendixRectToeplitz σ r ((mArray.drop (r - 1)).take σ) (List.replicate r 1)
  let pRaw :=
    appendixRectToeplitz σ r (((pArray.drop 1).take σ).reverse) ((pArray.drop σ).take r)
  (Matrix.of fun i k ↦ mRaw i (permOrder r s k),
   Matrix.of fun i k ↦ pRaw i (permOrder r s k))

theorem appendixConstructMP_def (r s : ℕ) :
    appendixConstructMP r s =
      let σ := r + s
      let mArray : List ℤ :=
        (List.range σ).flatMap fun x ↦ List.replicate r ((x + 1 : ℕ) : ℤ)
      let pArray : List ℤ :=
        (List.range (s + 2)).flatMap fun x ↦ List.replicate r ((x : ℤ) - 1)
      let mRaw :=
        appendixRectToeplitz σ r ((mArray.drop (r - 1)).take σ) (List.replicate r 1)
      let pRaw :=
        appendixRectToeplitz σ r (((pArray.drop 1).take σ).reverse) ((pArray.drop σ).take r)
      (Matrix.of fun i k ↦ mRaw i (permOrder r s k),
       Matrix.of fun i k ↦ pRaw i (permOrder r s k)) := by
  dsimp only [appendixConstructMP]

/-- Appendix A.2 constructor `construct_B(n, r, s; remove_corner)`. -/
def appendixConstructB (n r s : ℕ) (removeCorner : Bool := true) :
    Matrix (Fin (nSigma n r s)) (Fin (nSigma n r s)) ℤ :=
  if removeCorner then reducedBMatrix n r s else rawBMatrix n r s

theorem appendixConstructB_def (n r s : ℕ) (removeCorner : Bool := true) :
    appendixConstructB n r s removeCorner =
      if removeCorner then reducedBMatrix n r s else rawBMatrix n r s := by
  dsimp only [appendixConstructB]

/-- Characteristic polynomial over `ℂ` synthesized by the Appendix A.5–A.6 algorithm
(`construct_positive_real_eigenvalues` and `construct_all_eigenvalues`). -/
def appendixCharacteristicPoly (n r s : ℕ) : Polynomial ℂ :=
  let γ := gammaParam r s
  let ω := omegaParam r s
  let βγ := betaGamma n r s
  let nγ := nGamma n r s
  let rγ := rGamma r s
  let sγ := sGamma r s
  let n₀ := zeroEigCount n r s
  let q₁ : Polynomial ℂ :=
    (appendixConstructB nγ rγ sγ true).charpoly.map (algebraMap ℤ ℂ)
  let q₂ : Polynomial ℂ :=
    (appendixConstructB (nγ + 1) rγ sγ true).charpoly.map (algebraMap ℤ ℂ)
  Polynomial.X ^ n₀ *
    (q₁.comp (Polynomial.X ^ ω)) ^ (γ - βγ) *
    (q₂.comp (Polynomial.X ^ ω)) ^ βγ

theorem appendixCharacteristicPoly_def (n r s : ℕ) :
    appendixCharacteristicPoly n r s =
      let γ := gammaParam r s
      let ω := omegaParam r s
      let βγ := betaGamma n r s
      let nγ := nGamma n r s
      let rγ := rGamma r s
      let sγ := sGamma r s
      let n₀ := zeroEigCount n r s
      let q₁ : Polynomial ℂ :=
        (appendixConstructB nγ rγ sγ true).charpoly.map (algebraMap ℤ ℂ)
      let q₂ : Polynomial ℂ :=
        (appendixConstructB (nγ + 1) rγ sγ true).charpoly.map (algebraMap ℤ ℂ)
      Polynomial.X ^ n₀ *
        (q₁.comp (Polynomial.X ^ ω)) ^ (γ - βγ) *
        (q₂.comp (Polynomial.X ^ ω)) ^ βγ := by
  dsimp only [appendixCharacteristicPoly]

end ReducedAndAppendix

end Papers.arxiv_2305_15107
