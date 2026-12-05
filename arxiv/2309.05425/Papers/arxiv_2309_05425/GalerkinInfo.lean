module

public import Papers.arxiv_2309_05425.SmoothnessClass
public import Papers.arxiv_2309_05425.TruncationOp

/-!
# Information-Based Complexity Framework and Minimal Galerkin Information Radius

Formalizes the Information-Based Complexity (IBC) framework for numerical differentiation of
bivariate functions in the anisotropic smoothness class `L^{\overline{\mu}}_{s,2}(Q)` from
`\delta`-perturbed Fourier-Legendre coefficients. Because admissible recovery algorithms
`\psi : (\Omega \to \mathbb{R}) \to X` are arbitrary mappings without linearity or stability
restrictions, worst-case errors and minimal Galerkin information radii are valued in `ℝ≥0∞` so
that unbounded algorithms evaluate to `⊤`.

## Main declarations

* **Worst-case error and minimal Galerkin radius for `(r, 0)`-derivatives**:
  `algoErrorL2`, `algoErrorL2_def`, `algoErrorC`, `algoErrorC_def`,
  `minGalerkinRadiusL2`, `minGalerkinRadiusL2_def`,
  `minGalerkinRadiusC`, `minGalerkinRadiusC_def`.
* **Upper bounds, truncation realization, and monotonicity**:
  `le_algoErrorL2`, `le_algoErrorC`, `algoErrorL2_le_ofReal`, `algoErrorC_le_ofReal`,
  `minGalerkinRadiusL2_le_algoErrorL2`, `minGalerkinRadiusC_le_algoErrorC`,
  `algoErrorL2_truncationAlgoL2_le_ofReal`, `algoErrorC_truncationAlgoC_le_ofReal`,
  `minGalerkinRadiusL2_le_ofReal_of_truncationHC`,
  `minGalerkinRadiusC_le_ofReal_of_truncationHC`,
  `minGalerkinRadiusL2_antitone_N`, `minGalerkinRadiusC_antitone_N`,
  `algoErrorL2_mono_delta`, `algoErrorC_mono_delta`,
  `minGalerkinRadiusL2_mono_delta`, `minGalerkinRadiusC_mono_delta`.
* **Two-point indistinguishability lower bounds**:
  `le_algoErrorC_of_two_point`, `le_algoErrorL2_of_two_point`,
  `le_minGalerkinRadiusC_of_forall_domain`, `le_minGalerkinRadiusL2_of_forall_domain`.
* **`(0, r)`-derivatives and coordinate-swap duality**:
  `algoErrorYL2`, `algoErrorYL2_def`, `algoErrorYC`, `algoErrorYC_def`,
  `minGalerkinRadiusYL2`, `minGalerkinRadiusYL2_def`,
  `minGalerkinRadiusYC`, `minGalerkinRadiusYC_def`,
  `algoErrorYL2_le_ofReal`, `algoErrorYC_le_ofReal`,
  `minGalerkinRadiusYL2_le_algoErrorYL2`, `minGalerkinRadiusYC_le_algoErrorYC`,
  `le_minGalerkinRadiusYL2_of_forall_domain`, `le_minGalerkinRadiusYC_of_forall_domain`,
  `algoErrorYL2_truncationAlgoYL2_le_ofReal`, `algoErrorYC_truncationAlgoYC_le_ofReal`,
  `minGalerkinRadiusYL2_le_ofReal_of_truncationHCY`,
  `minGalerkinRadiusYC_le_ofReal_of_truncationHCY`,
  `swapGalerkinInfo`, `swapGalerkinInfo_apply`, `swapGalerkinInfo_symm_apply`,
  `swapGalerkinInfo_galerkinInfo`, `swapGalerkinInfo_symm_galerkinInfo`,
  `algoErrorYL2_map_swap`, `algoErrorYC_map_swap`,
  `algoErrorYL2_eq_swap`, `algoErrorYC_eq_swap`,
  `minGalerkinRadiusYL2_eq_swap`, `minGalerkinRadiusYC_eq_swap`,
  `swapL2Square_truncationAlgoYL2_map_swap`,
  `swapContinuousSquare_truncationAlgoYC_map_swap`,
  `algoErrorYL2_truncationAlgoYL2_eq`, `algoErrorYC_truncationAlgoYC_eq`,
  `minGalerkinRadiusL2_eq_iInf_ge`, `minGalerkinRadiusC_eq_iInf_ge`,
  `minGalerkinRadiusYL2_eq_iInf_ge`, `minGalerkinRadiusYC_eq_iInf_ge`.

## Source correspondence

* `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 2 (L303–351): Galerkin information vector `G(\Omega, \overline{f}^\delta)`, general
    algorithm class `\Psi(\Omega)`, worst-case error `\varepsilon_\delta`, and minimal Galerkin
    information radius `R^{(r,0)}_{N,\delta}` for `X \in \{L_2(Q), C(Q)\}` (including exact
    equivalence with restricting `\Omega` to `[r, \infty) \times [0, \infty)`).
  - Section 5 (Theorems 5.1 and 5.3, L1064–1093, L1239–1248):
    two-point indistinguishability lower bounds for `\varepsilon_\delta` and `R^{(r,0)}_{N,\delta}`.
  - Section 5 (`\label{D_n_f_delta_(0,r)}`, Theorems 5.6–5.8 `\label{Th5.2.1}`, L1348–1468):
    `(0, r)`-derivative worst-case error, minimal Galerkin
    radius `R^{(0,r)}_{N,\delta}`, and coordinate-swap symmetry exchanging `(\mu_1, \mu_2)` with
    `(\mu_2, \mu_1)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### 1. Worst-case error and minimal Galerkin radius for `(r, 0)`-derivatives -/

/-- Worst-case `L²(Q)` error `\varepsilon_\delta` in `ℝ≥0∞` of an algorithm
`ψ : (Ω → ℝ) → L2Square` recovering `f^{(r,0)}` from `δ`-perturbed coefficients on `Ω`. -/
def algoErrorL2 (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : L2Square)
    (_ : HasPartialDerivL2 r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖

/-- Definitional unfolding of `algoErrorL2`. -/
theorem algoErrorL2_def (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) :
    algoErrorL2 r s μ₁ μ₂ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : L2Square)
        (_ : HasPartialDerivL2 r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
        ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ := rfl

/-- Worst-case `C(Q)` error `\varepsilon_\delta` in `ℝ≥0∞` of an algorithm
`ψ : (Ω → ℝ) → ContinuousSquare` recovering `f^{(r,0)}` from `δ`-perturbed coefficients on `Ω`. -/
def algoErrorC (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContinuousSquare) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : ContinuousSquare)
    (_ : HasPartialDerivC r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖

/-- Definitional unfolding of `algoErrorC`. -/
theorem algoErrorC_def (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContinuousSquare) :
    algoErrorC r s μ₁ μ₂ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : ContinuousSquare)
        (_ : HasPartialDerivC r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
        ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ := rfl

/-- Minimal `L²(Q)` Galerkin information radius `R^{(r,0)}_{N,\delta}` in `ℝ≥0∞` over all finite
frequency domains `Ω` with `Ω.card ≤ N` and all algorithms `ψ : (Ω → ℝ) → L2Square`. -/
def minGalerkinRadiusL2 (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → L2Square), algoErrorL2 r s μ₁ μ₂ p δ Ω ψ

/-- Definitional unfolding of `minGalerkinRadiusL2`. -/
theorem minGalerkinRadiusL2_def (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusL2 r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → L2Square),
        algoErrorL2 r s μ₁ μ₂ p δ Ω ψ := rfl

/-- Minimal `C(Q)` Galerkin information radius `R^{(r,0)}_{N,\delta}` in `ℝ≥0∞` over all finite
frequency domains `Ω` with `Ω.card ≤ N` and all algorithms `ψ : (Ω → ℝ) → ContinuousSquare`. -/
def minGalerkinRadiusC (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → ContinuousSquare),
    algoErrorC r s μ₁ μ₂ p δ Ω ψ

/-- Definitional unfolding of `minGalerkinRadiusC`. -/
theorem minGalerkinRadiusC_def (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusC r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → ContinuousSquare),
        algoErrorC r s μ₁ μ₂ p δ Ω ψ := rfl

/-! ### 2. Upper bounds, truncation realization, and monotonicity -/

/-- Pointwise lower bound on `algoErrorL2` at any admissible witness `(f, g, fδ)`. -/
theorem le_algoErrorL2 {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {f g : L2Square}
    {fδ : ℕ × ℕ → ℝ} (hf : InSmoothnessUnitBall s μ₁ μ₂ f) (hg : HasPartialDerivL2 r f g)
    (hpert : IsPerturbedCoeff p δ f fδ) (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → L2Square) :
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ algoErrorL2 r s μ₁ μ₂ p δ Ω ψ := by
  rw [algoErrorL2_def]
  exact le_iSup₂_of_le f hf (le_iSup₂_of_le g hg (le_iSup₂_of_le fδ hpert le_rfl))

/-- Pointwise lower bound on `algoErrorC` at any admissible witness `(f, g, fδ)`. -/
theorem le_algoErrorC {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {f : L2Square}
    {g : ContinuousSquare} {fδ : ℕ × ℕ → ℝ} (hf : InSmoothnessUnitBall s μ₁ μ₂ f)
    (hg : HasPartialDerivC r f g) (hpert : IsPerturbedCoeff p δ f fδ)
    (Ω : Finset (ℕ × ℕ)) (ψ : (Ω → ℝ) → ContinuousSquare) :
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ algoErrorC r s μ₁ μ₂ p δ Ω ψ := by
  rw [algoErrorC_def]
  exact le_iSup₂_of_le f hf (le_iSup₂_of_le g hg (le_iSup₂_of_le fδ hpert le_rfl))

/-- Real norm bound criterion bounding `algoErrorL2` by `ENNReal.ofReal B`. -/
theorem algoErrorL2_le_ofReal {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {Ω : Finset (ℕ × ℕ)}
    {ψ : (Ω → ℝ) → L2Square} {B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ B) :
    algoErrorL2 r s μ₁ μ₂ p δ Ω ψ ≤ ENNReal.ofReal B := by
  rw [algoErrorL2_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hp ↦
    ENNReal.ofReal_le_ofReal (hB f hf g hg fδ hp)

/-- Real norm bound criterion bounding `algoErrorC` by `ENNReal.ofReal B`. -/
theorem algoErrorC_le_ofReal {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {Ω : Finset (ℕ × ℕ)}
    {ψ : (Ω → ℝ) → ContinuousSquare} {B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ B) :
    algoErrorC r s μ₁ μ₂ p δ Ω ψ ≤ ENNReal.ofReal B := by
  rw [algoErrorC_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hp ↦
    ENNReal.ofReal_le_ofReal (hB f hf g hg fδ hp)

/-- Every algorithm `ψ` on a domain `Ω` with `Ω.card ≤ N` upper-bounds `minGalerkinRadiusL2`. -/
theorem minGalerkinRadiusL2_le_algoErrorL2 {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → L2Square} (hΩ : Ω.card ≤ N) :
    minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ algoErrorL2 r s μ₁ μ₂ p δ Ω ψ := by
  rw [minGalerkinRadiusL2_def]; exact iInf₂_le_of_le Ω hΩ (iInf_le _ ψ)

/-- Every algorithm `ψ` on a domain `Ω` with `Ω.card ≤ N` upper-bounds `minGalerkinRadiusC`. -/
theorem minGalerkinRadiusC_le_algoErrorC {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → ContinuousSquare} (hΩ : Ω.card ≤ N) :
    minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ algoErrorC r s μ₁ μ₂ p δ Ω ψ := by
  rw [minGalerkinRadiusC_def]; exact iInf₂_le_of_le Ω hΩ (iInf_le _ ψ)

/-- Upper bound on the worst-case `L²(Q)` error of `truncationAlgoL2 r (hyperbolicCross r n γ)`
from a uniform norm bound on `g - truncationHC_L2 r n γ fδ`. -/
theorem algoErrorL2_truncationAlgoL2_le_ofReal {r n : ℕ} {γ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHC_L2 r n γ fδ‖ ≤ B) :
    algoErrorL2 r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
      (truncationAlgoL2 r (hyperbolicCross r n γ)) ≤ ENNReal.ofReal B :=
  algoErrorL2_le_ofReal fun f hf g hg fδ hpert ↦ by
    rw [← truncationOpL2_eq_algo, ← truncationHC_L2_def]; exact hB f hf g hg fδ hpert

/-- Upper bound on the worst-case `C(Q)` error of `truncationAlgoC r (hyperbolicCross r n γ)`
from a uniform norm bound on `g - truncationHC_C r n γ fδ`. -/
theorem algoErrorC_truncationAlgoC_le_ofReal {r n : ℕ} {γ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHC_C r n γ fδ‖ ≤ B) :
    algoErrorC r s μ₁ μ₂ p δ (hyperbolicCross r n γ)
      (truncationAlgoC r (hyperbolicCross r n γ)) ≤ ENNReal.ofReal B :=
  algoErrorC_le_ofReal fun f hf g hg fδ hpert ↦ by
    rw [← truncationOpC_eq_algo, ← truncationHC_C_def]; exact hB f hf g hg fδ hpert

/-- Upper bound on `minGalerkinRadiusL2` induced by `truncationHC_L2 r n γ` whenever
`(hyperbolicCross r n γ).card ≤ N`. -/
theorem minGalerkinRadiusL2_le_ofReal_of_truncationHC {r n N : ℕ} {γ δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {B : ℝ} (hcard : (hyperbolicCross r n γ).card ≤ N)
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHC_L2 r n γ fδ‖ ≤ B) :
    minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal B :=
  (minGalerkinRadiusL2_le_algoErrorL2 hcard).trans (algoErrorL2_truncationAlgoL2_le_ofReal hB)

/-- Upper bound on `minGalerkinRadiusC` induced by `truncationHC_C r n γ` whenever
`(hyperbolicCross r n γ).card ≤ N`. -/
theorem minGalerkinRadiusC_le_ofReal_of_truncationHC {r n N : ℕ} {γ δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {B : ℝ} (hcard : (hyperbolicCross r n γ).card ≤ N)
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHC_C r n γ fδ‖ ≤ B) :
    minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal B :=
  (minGalerkinRadiusC_le_algoErrorC hcard).trans (algoErrorC_truncationAlgoC_le_ofReal hB)

/-- Antitonicity of `minGalerkinRadiusL2` in the information budget `N`. -/
theorem minGalerkinRadiusL2_antitone_N {r N N' : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} (hN : N ≤ N') :
    minGalerkinRadiusL2 r N' δ s μ₁ μ₂ p ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusL2_def]
  exact le_iInf₂ fun _ hΩ ↦ le_iInf fun _ ↦ minGalerkinRadiusL2_le_algoErrorL2 (hΩ.trans hN)

/-- Antitonicity of `minGalerkinRadiusC` in the information budget `N`. -/
theorem minGalerkinRadiusC_antitone_N {r N N' : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} (hN : N ≤ N') :
    minGalerkinRadiusC r N' δ s μ₁ μ₂ p ≤ minGalerkinRadiusC r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusC_def]
  exact le_iInf₂ fun _ hΩ ↦ le_iInf fun _ ↦ minGalerkinRadiusC_le_algoErrorC (hΩ.trans hN)

/-- Monotonicity of `algoErrorL2` in the perturbation level `δ`. -/
theorem algoErrorL2_mono_delta {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ δ' : ℝ}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → L2Square} (hδ : δ ≤ δ') :
    algoErrorL2 r s μ₁ μ₂ p δ Ω ψ ≤ algoErrorL2 r s μ₁ μ₂ p δ' Ω ψ := by
  rw [algoErrorL2_def]
  exact iSup₂_le fun _ hf ↦ iSup₂_le fun _ hg ↦ iSup₂_le fun _ hp ↦
    le_algoErrorL2 hf hg (isPerturbedCoeff_mono_delta hδ hp) Ω ψ

/-- Monotonicity of `algoErrorC` in the perturbation level `δ`. -/
theorem algoErrorC_mono_delta {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ δ' : ℝ}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → ContinuousSquare} (hδ : δ ≤ δ') :
    algoErrorC r s μ₁ μ₂ p δ Ω ψ ≤ algoErrorC r s μ₁ μ₂ p δ' Ω ψ := by
  rw [algoErrorC_def]
  exact iSup₂_le fun _ hf ↦ iSup₂_le fun _ hg ↦ iSup₂_le fun _ hp ↦
    le_algoErrorC hf hg (isPerturbedCoeff_mono_delta hδ hp) Ω ψ

/-- Monotonicity of `minGalerkinRadiusL2` in the perturbation level `δ`. -/
theorem minGalerkinRadiusL2_mono_delta {r N : ℕ} {δ δ' s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} (hδ : δ ≤ δ') :
    minGalerkinRadiusL2 r N δ s μ₁ μ₂ p ≤ minGalerkinRadiusL2 r N δ' s μ₁ μ₂ p := by
  rw [minGalerkinRadiusL2_def]
  exact le_iInf₂ fun _ hΩ ↦ le_iInf fun _ ↦
    (minGalerkinRadiusL2_le_algoErrorL2 hΩ).trans (algoErrorL2_mono_delta hδ)

/-- Monotonicity of `minGalerkinRadiusC` in the perturbation level `δ`. -/
theorem minGalerkinRadiusC_mono_delta {r N : ℕ} {δ δ' s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} (hδ : δ ≤ δ') :
    minGalerkinRadiusC r N δ s μ₁ μ₂ p ≤ minGalerkinRadiusC r N δ' s μ₁ μ₂ p := by
  rw [minGalerkinRadiusC_def]
  exact le_iInf₂ fun _ hΩ ↦ le_iInf fun _ ↦
    (minGalerkinRadiusC_le_algoErrorC hΩ).trans (algoErrorC_mono_delta hδ)

/-! ### 3. Two-point indistinguishability lower bounds -/

private lemma half_norm_sub_le_norm_sub {E : Type*} [NormedAddCommGroup E] (g₁ g₂ y : E) :
    ‖g₁ - g₂‖ / 2 ≤ ‖g₁ - y‖ ∨ ‖g₁ - g₂‖ / 2 ≤ ‖g₂ - y‖ := by
  have htri : ‖g₁ - g₂‖ ≤ ‖g₁ - y‖ + ‖g₂ - y‖ :=
    (sub_sub_sub_cancel_right g₁ g₂ y) ▸ norm_sub_le (g₁ - y) (g₂ - y)
  by_contra! h; linarith [h.1, h.2]

/-- Two-point indistinguishability lower bound for `algoErrorC`: if two unit-ball functions admit
`δ`-perturbed coefficients with identical Galerkin information on `Ω`, every algorithm
`ψ : (Ω → ℝ) → ContinuousSquare` incurs worst-case error at least `‖g₁ - g₂‖ / 2`. -/
theorem le_algoErrorC_of_two_point {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} {f₁ f₂ : L2Square} {g₁ g₂ : ContinuousSquare} {fδ₁ fδ₂ : ℕ × ℕ → ℝ}
    (hf₁ : InSmoothnessUnitBall s μ₁ μ₂ f₁) (hf₂ : InSmoothnessUnitBall s μ₁ μ₂ f₂)
    (hg₁ : HasPartialDerivC r f₁ g₁) (hg₂ : HasPartialDerivC r f₂ g₂)
    (hpert₁ : IsPerturbedCoeff p δ f₁ fδ₁) (hpert₂ : IsPerturbedCoeff p δ f₂ fδ₂)
    (hinfo : galerkinInfo Ω fδ₁ = galerkinInfo Ω fδ₂) (ψ : (Ω → ℝ) → ContinuousSquare) :
    ENNReal.ofReal (‖g₁ - g₂‖ / 2) ≤ algoErrorC r s μ₁ μ₂ p δ Ω ψ := by
  rcases half_norm_sub_le_norm_sub g₁ g₂ (ψ (galerkinInfo Ω fδ₁)) with h₁ | h₂
  · exact (ENNReal.ofReal_le_ofReal h₁).trans (le_algoErrorC hf₁ hg₁ hpert₁ Ω ψ)
  · rw [hinfo] at h₂; exact (ENNReal.ofReal_le_ofReal h₂).trans (le_algoErrorC hf₂ hg₂ hpert₂ Ω ψ)

/-- Two-point indistinguishability lower bound for `algoErrorL2`: if two unit-ball functions admit
`δ`-perturbed coefficients with identical Galerkin information on `Ω`, every algorithm
`ψ : (Ω → ℝ) → L2Square` incurs worst-case error at least `‖g₁ - g₂‖ / 2`. -/
theorem le_algoErrorL2_of_two_point {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ}
    {Ω : Finset (ℕ × ℕ)} {f₁ f₂ g₁ g₂ : L2Square} {fδ₁ fδ₂ : ℕ × ℕ → ℝ}
    (hf₁ : InSmoothnessUnitBall s μ₁ μ₂ f₁) (hf₂ : InSmoothnessUnitBall s μ₁ μ₂ f₂)
    (hg₁ : HasPartialDerivL2 r f₁ g₁) (hg₂ : HasPartialDerivL2 r f₂ g₂)
    (hpert₁ : IsPerturbedCoeff p δ f₁ fδ₁) (hpert₂ : IsPerturbedCoeff p δ f₂ fδ₂)
    (hinfo : galerkinInfo Ω fδ₁ = galerkinInfo Ω fδ₂) (ψ : (Ω → ℝ) → L2Square) :
    ENNReal.ofReal (‖g₁ - g₂‖ / 2) ≤ algoErrorL2 r s μ₁ μ₂ p δ Ω ψ := by
  rcases half_norm_sub_le_norm_sub g₁ g₂ (ψ (galerkinInfo Ω fδ₁)) with h₁ | h₂
  · exact (ENNReal.ofReal_le_ofReal h₁).trans (le_algoErrorL2 hf₁ hg₁ hpert₁ Ω ψ)
  · rw [hinfo] at h₂; exact (ENNReal.ofReal_le_ofReal h₂).trans (le_algoErrorL2 hf₂ hg₂ hpert₂ Ω ψ)

/-- Lifts a uniform lower bound on `algoErrorC` across all `Ω` (`Ω.card ≤ N`) and `ψ` to
`minGalerkinRadiusC`. -/
theorem le_minGalerkinRadiusC_of_forall_domain {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p B : ℝ≥0∞}
    (h : ∀ Ω : Finset (ℕ × ℕ), Ω.card ≤ N → ∀ ψ : (Ω → ℝ) → ContinuousSquare,
      B ≤ algoErrorC r s μ₁ μ₂ p δ Ω ψ) :
    B ≤ minGalerkinRadiusC r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusC_def]; exact le_iInf₂ fun Ω hΩ ↦ le_iInf fun ψ ↦ h Ω hΩ ψ

/-- Lifts a uniform lower bound on `algoErrorL2` across all `Ω` (`Ω.card ≤ N`) and `ψ` to
`minGalerkinRadiusL2`. -/
theorem le_minGalerkinRadiusL2_of_forall_domain {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p B : ℝ≥0∞}
    (h : ∀ Ω : Finset (ℕ × ℕ), Ω.card ≤ N → ∀ ψ : (Ω → ℝ) → L2Square,
      B ≤ algoErrorL2 r s μ₁ μ₂ p δ Ω ψ) :
    B ≤ minGalerkinRadiusL2 r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusL2_def]; exact le_iInf₂ fun Ω hΩ ↦ le_iInf fun ψ ↦ h Ω hΩ ψ

/-! ### 4. `(0, r)`-derivatives and exact coordinate-swap duality -/

/-- Worst-case `L²(Q)` error `\varepsilon_\delta` in `ℝ≥0∞` of an algorithm
`ψ : (Ω → ℝ) → L2Square` recovering `f^{(0,r)}` from `δ`-perturbed coefficients on `Ω`. -/
def algoErrorYL2 (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : L2Square)
    (_ : HasPartialDerivYL2 r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖

/-- Definitional unfolding of `algoErrorYL2`. -/
theorem algoErrorYL2_def (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) :
    algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : L2Square)
        (_ : HasPartialDerivYL2 r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
        ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ := rfl

/-- Worst-case `C(Q)` error `\varepsilon_\delta` in `ℝ≥0∞` of an algorithm
`ψ : (Ω → ℝ) → ContinuousSquare` recovering `f^{(0,r)}` from `δ`-perturbed coefficients on `Ω`. -/
def algoErrorYC (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContinuousSquare) : ℝ≥0∞ :=
  ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : ContinuousSquare)
    (_ : HasPartialDerivYC r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
    ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖

/-- Definitional unfolding of `algoErrorYC`. -/
theorem algoErrorYC_def (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContinuousSquare) :
    algoErrorYC r s μ₁ μ₂ p δ Ω ψ =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : ContinuousSquare)
        (_ : HasPartialDerivYC r f g) (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
        ENNReal.ofReal ‖g - ψ (galerkinInfo Ω fδ)‖ := rfl

/-- Minimal `L²(Q)` Galerkin information radius `R^{(0,r)}_{N,\delta}` in `ℝ≥0∞` over all finite
frequency domains `Ω` with `Ω.card ≤ N` and all algorithms `ψ : (Ω → ℝ) → L2Square`. -/
def minGalerkinRadiusYL2 (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → L2Square), algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ

/-- Definitional unfolding of `minGalerkinRadiusYL2`. -/
theorem minGalerkinRadiusYL2_def (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → L2Square),
        algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ := rfl

/-- Minimal `C(Q)` Galerkin information radius `R^{(0,r)}_{N,\delta}` in `ℝ≥0∞` over all finite
frequency domains `Ω` with `Ω.card ≤ N` and all algorithms `ψ : (Ω → ℝ) → ContinuousSquare`. -/
def minGalerkinRadiusYC (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → ContinuousSquare),
    algoErrorYC r s μ₁ μ₂ p δ Ω ψ

/-- Definitional unfolding of `minGalerkinRadiusYC`. -/
theorem minGalerkinRadiusYC_def (r N : ℕ) (δ : ℝ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusYC r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : Ω.card ≤ N) (ψ : (Ω → ℝ) → ContinuousSquare),
        algoErrorYC r s μ₁ μ₂ p δ Ω ψ := rfl

/-- Real norm bound criterion bounding `algoErrorYL2` by `ENNReal.ofReal B`. -/
theorem algoErrorYL2_le_ofReal {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {Ω : Finset (ℕ × ℕ)}
    {ψ : (Ω → ℝ) → L2Square} {B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ B) :
    algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ ≤ ENNReal.ofReal B := by
  rw [algoErrorYL2_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hp ↦
    ENNReal.ofReal_le_ofReal (hB f hf g hg fδ hp)

/-- Real norm bound criterion bounding `algoErrorYC` by `ENNReal.ofReal B`. -/
theorem algoErrorYC_le_ofReal {r : ℕ} {s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ : ℝ} {Ω : Finset (ℕ × ℕ)}
    {ψ : (Ω → ℝ) → ContinuousSquare} {B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - ψ (galerkinInfo Ω fδ)‖ ≤ B) :
    algoErrorYC r s μ₁ μ₂ p δ Ω ψ ≤ ENNReal.ofReal B := by
  rw [algoErrorYC_def]
  exact iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hp ↦
    ENNReal.ofReal_le_ofReal (hB f hf g hg fδ hp)

/-- Every algorithm `ψ` on a domain `Ω` with `Ω.card ≤ N` upper-bounds `minGalerkinRadiusYL2`. -/
theorem minGalerkinRadiusYL2_le_algoErrorYL2 {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → L2Square} (hΩ : Ω.card ≤ N) :
    minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ := by
  rw [minGalerkinRadiusYL2_def]; exact iInf₂_le_of_le Ω hΩ (iInf_le _ ψ)

/-- Every algorithm `ψ` on a domain `Ω` with `Ω.card ≤ N` upper-bounds `minGalerkinRadiusYC`. -/
theorem minGalerkinRadiusYC_le_algoErrorYC {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞}
    {Ω : Finset (ℕ × ℕ)} {ψ : (Ω → ℝ) → ContinuousSquare} (hΩ : Ω.card ≤ N) :
    minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤ algoErrorYC r s μ₁ μ₂ p δ Ω ψ := by
  rw [minGalerkinRadiusYC_def]; exact iInf₂_le_of_le Ω hΩ (iInf_le _ ψ)

/-- Lifts a uniform lower bound on `algoErrorYL2` across all `Ω` (`Ω.card ≤ N`) and `ψ` to
`minGalerkinRadiusYL2`. -/
theorem le_minGalerkinRadiusYL2_of_forall_domain {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p B : ℝ≥0∞}
    (h : ∀ Ω : Finset (ℕ × ℕ), Ω.card ≤ N → ∀ ψ : (Ω → ℝ) → L2Square,
      B ≤ algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ) :
    B ≤ minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusYL2_def]; exact le_iInf₂ fun Ω hΩ ↦ le_iInf fun ψ ↦ h Ω hΩ ψ

/-- Lifts a uniform lower bound on `algoErrorYC` across all `Ω` (`Ω.card ≤ N`) and `ψ` to
`minGalerkinRadiusYC`. -/
theorem le_minGalerkinRadiusYC_of_forall_domain {r N : ℕ} {δ s μ₁ μ₂ : ℝ} {p B : ℝ≥0∞}
    (h : ∀ Ω : Finset (ℕ × ℕ), Ω.card ≤ N → ∀ ψ : (Ω → ℝ) → ContinuousSquare,
      B ≤ algoErrorYC r s μ₁ μ₂ p δ Ω ψ) :
    B ≤ minGalerkinRadiusYC r N δ s μ₁ μ₂ p := by
  rw [minGalerkinRadiusYC_def]; exact le_iInf₂ fun Ω hΩ ↦ le_iInf fun ψ ↦ h Ω hΩ ψ

/-- Upper bound on the worst-case `L²(Q)` error of `truncationAlgoYL2 r (hyperbolicCrossY r n γ)`
from a uniform norm bound on `g - truncationHCY_L2 r n γ fδ`. -/
theorem algoErrorYL2_truncationAlgoYL2_le_ofReal {r n : ℕ} {γ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHCY_L2 r n γ fδ‖ ≤ B) :
    algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
      (truncationAlgoYL2 r (hyperbolicCrossY r n γ)) ≤ ENNReal.ofReal B :=
  algoErrorYL2_le_ofReal fun f hf g hg fδ hpert ↦ by
    rw [← truncationOpYL2_eq_algo, ← truncationHCY_L2_def]; exact hB f hf g hg fδ hpert

/-- Upper bound on the worst-case `C(Q)` error of `truncationAlgoYC r (hyperbolicCrossY r n γ)`
from a uniform norm bound on `g - truncationHCY_C r n γ fδ`. -/
theorem algoErrorYC_truncationAlgoYC_le_ofReal {r n : ℕ} {γ s μ₁ μ₂ : ℝ} {p : ℝ≥0∞} {δ B : ℝ}
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHCY_C r n γ fδ‖ ≤ B) :
    algoErrorYC r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
      (truncationAlgoYC r (hyperbolicCrossY r n γ)) ≤ ENNReal.ofReal B :=
  algoErrorYC_le_ofReal fun f hf g hg fδ hpert ↦ by
    rw [← truncationOpYC_eq_algo, ← truncationHCY_C_def]; exact hB f hf g hg fδ hpert

/-- Upper bound on `minGalerkinRadiusYL2` induced by `truncationHCY_L2 r n γ` whenever
`(hyperbolicCrossY r n γ).card ≤ N`. -/
theorem minGalerkinRadiusYL2_le_ofReal_of_truncationHCY {r n N : ℕ} {γ δ s μ₁ μ₂ : ℝ}
    {p : ℝ≥0∞} {B : ℝ} (hcard : (hyperbolicCrossY r n γ).card ≤ N)
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYL2 r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHCY_L2 r n γ fδ‖ ≤ B) :
    minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal B :=
  (minGalerkinRadiusYL2_le_algoErrorYL2 hcard).trans (algoErrorYL2_truncationAlgoYL2_le_ofReal hB)

/-- Upper bound on `minGalerkinRadiusYC` induced by `truncationHCY_C r n γ` whenever
`(hyperbolicCrossY r n γ).card ≤ N`. -/
theorem minGalerkinRadiusYC_le_ofReal_of_truncationHCY {r n N : ℕ} {γ δ s μ₁ μ₂ : ℝ}
    {p : ℝ≥0∞} {B : ℝ} (hcard : (hyperbolicCrossY r n γ).card ≤ N)
    (hB : ∀ f, InSmoothnessUnitBall s μ₁ μ₂ f → ∀ g, HasPartialDerivYC r f g →
      ∀ fδ, IsPerturbedCoeff p δ f fδ → ‖g - truncationHCY_C r n γ fδ‖ ≤ B) :
    minGalerkinRadiusYC r N δ s μ₁ μ₂ p ≤ ENNReal.ofReal B :=
  (minGalerkinRadiusYC_le_algoErrorYC hcard).trans (algoErrorYC_truncationAlgoYC_le_ofReal hB)

/-- Coordinate-swap equivalence `(Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding → ℝ) ≃ (Ω → ℝ)` between
Galerkin information vectors on `Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding` and `Ω`. -/
def swapGalerkinInfo {Ω : Finset (ℕ × ℕ)} :
    (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding → ℝ) ≃ (Ω → ℝ) where
  toFun v q := v ⟨q.1.swap, Finset.mem_map_of_mem (Equiv.prodComm ℕ ℕ).toEmbedding q.2⟩
  invFun w q := w ⟨q.1.swap, Finset.mem_map_equiv.mp q.2⟩
  left_inv _ := by ext ⟨⟨_, _⟩, _⟩; rfl
  right_inv _ := by ext ⟨⟨_, _⟩, _⟩; rfl

/-- Pointwise forward evaluation of `swapGalerkinInfo`. -/
@[simp]
theorem swapGalerkinInfo_apply {Ω : Finset (ℕ × ℕ)}
    (v : Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding → ℝ) (q : Ω) :
    swapGalerkinInfo v q =
      v ⟨q.1.swap, Finset.mem_map_of_mem (Equiv.prodComm ℕ ℕ).toEmbedding q.2⟩ := rfl

/-- Pointwise inverse evaluation of `swapGalerkinInfo.symm`. -/
@[simp]
theorem swapGalerkinInfo_symm_apply {Ω : Finset (ℕ × ℕ)} (w : Ω → ℝ)
    (q : Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) :
    swapGalerkinInfo.symm w q = w ⟨q.1.swap, Finset.mem_map_equiv.mp q.2⟩ := rfl

/-- Action of `swapGalerkinInfo` on `galerkinInfo` over a coordinate-swapped domain. -/
@[simp]
theorem swapGalerkinInfo_galerkinInfo (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    swapGalerkinInfo (galerkinInfo (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) fδ) =
      galerkinInfo Ω (fδ ∘ Prod.swap) := by
  ext q; rw [swapGalerkinInfo_apply, galerkinInfo_apply, galerkinInfo_apply, Function.comp_apply]

/-- Action of `swapGalerkinInfo.symm` on `galerkinInfo`. -/
@[simp]
theorem swapGalerkinInfo_symm_galerkinInfo (Ω : Finset (ℕ × ℕ)) (fδ : ℕ × ℕ → ℝ) :
    swapGalerkinInfo.symm (galerkinInfo Ω fδ) =
      galerkinInfo (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) (fδ ∘ Prod.swap) := by
  ext q
  rw [swapGalerkinInfo_symm_apply, galerkinInfo_apply, galerkinInfo_apply, Function.comp_apply]

private lemma iSup_error_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E ≃ₗᵢ[ℝ] E) (hS : ∀ x, S (S x) = x) {D₁ D₂ : L2Square → E → Prop}
    (hD : ∀ f g, D₁ f g ↔ D₂ (swapL2Square f) (S g)) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ)
    {Ω₁ Ω₂ : Finset (ℕ × ℕ)} (e : (Ω₂ → ℝ) → (Ω₁ → ℝ))
    (he : ∀ fδ, e (galerkinInfo Ω₂ fδ) = galerkinInfo Ω₁ (fδ ∘ Prod.swap))
    (ψ : (Ω₁ → ℝ) → E) :
    (⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₁ μ₂ f) (g : E) (_ : D₁ f g)
      (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
      ENNReal.ofReal ‖g - ψ (galerkinInfo Ω₁ fδ)‖) =
      ⨆ (f : L2Square) (_ : InSmoothnessUnitBall s μ₂ μ₁ f) (g : E) (_ : D₂ f g)
        (fδ : ℕ × ℕ → ℝ) (_ : IsPerturbedCoeff p δ f fδ),
        ENNReal.ofReal ‖g - S (ψ (e (galerkinInfo Ω₂ fδ)))‖ := by
  have hcomp : ∀ fδ : ℕ × ℕ → ℝ, (fδ ∘ Prod.swap) ∘ Prod.swap = fδ := fun fδ ↦ by
    ext ⟨_, _⟩; rfl
  refine le_antisymm
    (iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hpert ↦ ?_)
    (iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hpert ↦ ?_)
  · have hf' := (inSmoothnessUnitBall_swapL2Square_iff s μ₂ μ₁ f).mpr hf
    refine le_iSup₂_of_le (swapL2Square f) hf' (le_iSup₂_of_le (S g) ((hD f g).mp hg)
      (le_iSup₂_of_le (fδ ∘ Prod.swap) (isPerturbedCoeff_swap hpert) ?_))
    rw [he, hcomp, ← map_sub S, S.norm_map]
  · have hf' := (inSmoothnessUnitBall_swapL2Square_iff s μ₁ μ₂ f).mpr hf
    have hg' : D₁ (swapL2Square f) (S g) := by rw [hD, swapL2Square_swapL2Square, hS]; exact hg
    refine le_iSup₂_of_le (swapL2Square f) hf' (le_iSup₂_of_le (S g) hg'
      (le_iSup₂_of_le (fδ ∘ Prod.swap) (isPerturbedCoeff_swap hpert) ?_))
    rw [← he, ← S.norm_map (S g - _), map_sub S, hS]

/-- Coordinate-swap duality for `algoErrorYL2` on `Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding`. -/
theorem algoErrorYL2_map_swap (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding → ℝ) → L2Square) :
    algoErrorYL2 r s μ₁ μ₂ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) ψ =
      algoErrorL2 r s μ₂ μ₁ p δ Ω (fun w ↦ swapL2Square (ψ (swapGalerkinInfo.symm w))) := by
  rw [algoErrorYL2_def, algoErrorL2_def]
  exact iSup_error_swap swapL2Square swapL2Square_swapL2Square (hasPartialDerivYL2_iff_swap r)
    s μ₁ μ₂ p δ swapGalerkinInfo.symm (swapGalerkinInfo_symm_galerkinInfo Ω) ψ

/-- Coordinate-swap duality for `algoErrorYC` on `Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding`. -/
theorem algoErrorYC_map_swap (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding → ℝ) → ContinuousSquare) :
    algoErrorYC r s μ₁ μ₂ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) ψ =
      algoErrorC r s μ₂ μ₁ p δ Ω (fun w ↦ swapContinuousSquare (ψ (swapGalerkinInfo.symm w))) := by
  rw [algoErrorYC_def, algoErrorC_def]
  exact iSup_error_swap swapContinuousSquare swapContinuousSquare_swapContinuousSquare
    (hasPartialDerivYC_iff_swap r) s μ₁ μ₂ p δ swapGalerkinInfo.symm
    (swapGalerkinInfo_symm_galerkinInfo Ω) ψ

/-- Coordinate-swap duality expressing `algoErrorYL2` on `Ω` as `algoErrorL2` on
`Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding`. -/
theorem algoErrorYL2_eq_swap (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → L2Square) :
    algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ =
      algoErrorL2 r s μ₂ μ₁ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding)
        (fun v ↦ swapL2Square (ψ (swapGalerkinInfo v))) := by
  rw [algoErrorYL2_def, algoErrorL2_def]
  exact iSup_error_swap swapL2Square swapL2Square_swapL2Square (hasPartialDerivYL2_iff_swap r)
    s μ₁ μ₂ p δ swapGalerkinInfo (swapGalerkinInfo_galerkinInfo Ω) ψ

/-- Coordinate-swap duality expressing `algoErrorYC` on `Ω` as `algoErrorC` on
`Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding`. -/
theorem algoErrorYC_eq_swap (r : ℕ) (s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) (Ω : Finset (ℕ × ℕ))
    (ψ : (Ω → ℝ) → ContinuousSquare) :
    algoErrorYC r s μ₁ μ₂ p δ Ω ψ =
      algoErrorC r s μ₂ μ₁ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding)
        (fun v ↦ swapContinuousSquare (ψ (swapGalerkinInfo v))) := by
  rw [algoErrorYC_def, algoErrorC_def]
  exact iSup_error_swap swapContinuousSquare swapContinuousSquare_swapContinuousSquare
    (hasPartialDerivYC_iff_swap r) s μ₁ μ₂ p δ swapGalerkinInfo
    (swapGalerkinInfo_galerkinInfo Ω) ψ

/-- Exact coordinate-swap symmetry of the minimal `L²(Q)` Galerkin information radius:
recovering `f^{(0,r)}` on `L^{(\mu_1, \mu_2)}_{s,2}` has the same minimal radius as recovering
`f^{(r,0)}` on `L^{(\mu_2, \mu_1)}_{s,2}`. -/
@[simp]
theorem minGalerkinRadiusYL2_eq_swap (r N : ℕ) (δ s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p = minGalerkinRadiusL2 r N δ s μ₂ μ₁ p := by
  refine le_antisymm
    (le_minGalerkinRadiusL2_of_forall_domain fun Ω hΩ φ ↦ ?_)
    (le_minGalerkinRadiusYL2_of_forall_domain fun Ω hΩ ψ ↦ ?_)
  · have hcard : (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding).card ≤ N := by rwa [Finset.card_map]
    have halgo : (fun w ↦ swapL2Square
        (swapL2Square (φ (swapGalerkinInfo (swapGalerkinInfo.symm w))))) = φ := by
      funext w; rw [Equiv.apply_symm_apply, swapL2Square_swapL2Square]
    calc minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p
        ≤ algoErrorYL2 r s μ₁ μ₂ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding)
            (fun v ↦ swapL2Square (φ (swapGalerkinInfo v))) :=
          minGalerkinRadiusYL2_le_algoErrorYL2 hcard
      _ = algoErrorL2 r s μ₂ μ₁ p δ Ω φ := by rw [algoErrorYL2_map_swap, halgo]
  · rw [algoErrorYL2_eq_swap]; exact minGalerkinRadiusL2_le_algoErrorL2 (by rwa [Finset.card_map])

/-- Exact coordinate-swap symmetry of the minimal `C(Q)` Galerkin information radius:
recovering `f^{(0,r)}` on `L^{(\mu_1, \mu_2)}_{s,2}` has the same minimal radius as recovering
`f^{(r,0)}` on `L^{(\mu_2, \mu_1)}_{s,2}`. -/
@[simp]
theorem minGalerkinRadiusYC_eq_swap (r N : ℕ) (δ s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) :
    minGalerkinRadiusYC r N δ s μ₁ μ₂ p = minGalerkinRadiusC r N δ s μ₂ μ₁ p := by
  refine le_antisymm
    (le_minGalerkinRadiusC_of_forall_domain fun Ω hΩ φ ↦ ?_)
    (le_minGalerkinRadiusYC_of_forall_domain fun Ω hΩ ψ ↦ ?_)
  · have hcard : (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding).card ≤ N := by rwa [Finset.card_map]
    have halgo : (fun w ↦ swapContinuousSquare
        (swapContinuousSquare (φ (swapGalerkinInfo (swapGalerkinInfo.symm w))))) = φ := by
      funext w; rw [Equiv.apply_symm_apply, swapContinuousSquare_swapContinuousSquare]
    calc minGalerkinRadiusYC r N δ s μ₁ μ₂ p
        ≤ algoErrorYC r s μ₁ μ₂ p δ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding)
            (fun v ↦ swapContinuousSquare (φ (swapGalerkinInfo v))) :=
          minGalerkinRadiusYC_le_algoErrorYC hcard
      _ = algoErrorC r s μ₂ μ₁ p δ Ω φ := by rw [algoErrorYC_map_swap, halgo]
  · rw [algoErrorYC_eq_swap]; exact minGalerkinRadiusC_le_algoErrorC (by rwa [Finset.card_map])

private lemma sum_attach_map_prodComm {M : Type*} [AddCommMonoid M] (Ω : Finset (ℕ × ℕ))
    (f : Ω → M) :
    ∑ q ∈ (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding).attach,
      f ⟨q.1.swap, Finset.mem_map_equiv.mp q.2⟩ = ∑ q ∈ Ω.attach, f q :=
  Finset.sum_bij (fun q _ ↦ ⟨q.1.swap, Finset.mem_map_equiv.mp q.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext ((Equiv.prodComm ℕ ℕ).injective (congrArg Subtype.val h)))
    (fun q _ ↦ ⟨⟨q.1.swap, Finset.mem_map_of_mem (Equiv.prodComm ℕ ℕ).toEmbedding q.2⟩,
      Finset.mem_attach _ _, Subtype.ext (Prod.swap_swap q.1)⟩)
    (fun _ _ ↦ rfl)

/-- Coordinate-swap intertwining identity between `truncationAlgoYL2` on
`Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding` and `truncationAlgoL2` on `Ω`. -/
theorem swapL2Square_truncationAlgoYL2_map_swap (r : ℕ) (Ω : Finset (ℕ × ℕ)) (w : Ω → ℝ) :
    swapL2Square
      (truncationAlgoYL2 r (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) (swapGalerkinInfo.symm w)) =
      truncationAlgoL2 r Ω w := by
  rw [truncationAlgoYL2_def, truncationAlgoL2_def, map_sum,
    ← sum_attach_map_prodComm Ω (fun q ↦ w q • legendreDerivTensorL2 r q.1.1 q.1.2)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, swapGalerkinInfo_symm_apply, legendreDerivTensorYL2_def,
    swapL2Square_swapL2Square, Prod.fst_swap, Prod.snd_swap]

/-- Coordinate-swap intertwining identity between `truncationAlgoYC` on
`Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding` and `truncationAlgoC` on `Ω`. -/
theorem swapContinuousSquare_truncationAlgoYC_map_swap (r : ℕ) (Ω : Finset (ℕ × ℕ)) (w : Ω → ℝ) :
    swapContinuousSquare
      (truncationAlgoYC r (Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding) (swapGalerkinInfo.symm w)) =
      truncationAlgoC r Ω w := by
  rw [truncationAlgoYC_def, truncationAlgoC_def, map_sum,
    ← sum_attach_map_prodComm Ω (fun q ↦ w q • legendreDerivTensorC r q.1.1 q.1.2)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, swapGalerkinInfo_symm_apply, legendreDerivTensorYC_def,
    swapContinuousSquare_swapContinuousSquare, Prod.fst_swap, Prod.snd_swap]

/-- Worst-case `L²(Q)` error of `truncationAlgoYL2` on `hyperbolicCrossY r n γ` for
`L^{(\mu_1, \mu_2)}_{s,2}` equals that of `truncationAlgoL2` on `hyperbolicCross r n γ` for
`L^{(\mu_2, \mu_1)}_{s,2}`. -/
theorem algoErrorYL2_truncationAlgoYL2_eq (r n : ℕ) (γ s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    algoErrorYL2 r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
      (truncationAlgoYL2 r (hyperbolicCrossY r n γ)) =
      algoErrorL2 r s μ₂ μ₁ p δ (hyperbolicCross r n γ)
        (truncationAlgoL2 r (hyperbolicCross r n γ)) := by
  rw [hyperbolicCrossY_eq_map_swap, algoErrorYL2_map_swap]
  exact congrArg _ (funext (swapL2Square_truncationAlgoYL2_map_swap r (hyperbolicCross r n γ)))

/-- Worst-case `C(Q)` error of `truncationAlgoYC` on `hyperbolicCrossY r n γ` for
`L^{(\mu_1, \mu_2)}_{s,2}` equals that of `truncationAlgoC` on `hyperbolicCross r n γ` for
`L^{(\mu_2, \mu_1)}_{s,2}`. -/
theorem algoErrorYC_truncationAlgoYC_eq (r n : ℕ) (γ s μ₁ μ₂ : ℝ) (p : ℝ≥0∞) (δ : ℝ) :
    algoErrorYC r s μ₁ μ₂ p δ (hyperbolicCrossY r n γ)
      (truncationAlgoYC r (hyperbolicCrossY r n γ)) =
      algoErrorC r s μ₂ μ₁ p δ (hyperbolicCross r n γ)
        (truncationAlgoC r (hyperbolicCross r n γ)) := by
  rw [hyperbolicCrossY_eq_map_swap, algoErrorYC_map_swap]
  exact congrArg _
    (funext (swapContinuousSquare_truncationAlgoYC_map_swap r (hyperbolicCross r n γ)))

end Papers.arxiv_2309_05425
end
end

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### 5. Equivalence with `[r, ∞) × [0, ∞)` and `[0, ∞) × [r, ∞)` Domain Restrictions -/

private lemma memℓp_ite_fst_ge {p : ℝ≥0∞} (r : ℕ) {g : ℕ × ℕ → ℝ} (hg : Memℓp g p) :
    Memℓp (fun q ↦ if r ≤ q.1 then g q else 0) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · refine memℓp_zero (hg.finite_dsupport.subset fun q hq ↦ ?_)
    intro h0; apply hq
    change (if r ≤ q.1 then g q else 0) = 0
    split_ifs <;> [exact h0; rfl]
  · rcases hg.bddAbove with ⟨C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg (g (0, 0))).trans (hC ⟨(0, 0), rfl⟩)
    refine memℓp_infty ⟨C, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs
    · exact hC ⟨q, rfl⟩
    · simpa using hC0
  · refine memℓp_gen ((hg.summable hp).of_nonneg_of_le
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun q ↦ ?_)
    split_ifs
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow hp.ne']; exact Real.rpow_nonneg (norm_nonneg _) _

private lemma norm_seqLp_ite_fst_ge_le {p : ℝ≥0∞} (r : ℕ) (ξ : SeqLp p) :
    ‖(⟨fun q ↦ if r ≤ q.1 then ξ q else 0, memℓp_ite_fst_ge r (lp.memℓp ξ)⟩ : SeqLp p)‖ ≤
      ‖ξ‖ := by
  let ξ' : SeqLp p := ⟨fun q ↦ if r ≤ q.1 then ξ q else 0, memℓp_ite_fst_ge r (lp.memℓp ξ)⟩
  change ‖ξ'‖ ≤ ‖ξ‖
  rcases p.trichotomy with rfl | rfl | hp
  · rw [lp.norm_eq_card_dsupport ξ', lp.norm_eq_card_dsupport ξ]
    exact Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ by
      rw [Set.Finite.mem_toFinset] at hq ⊢
      intro h0; apply hq
      change (if r ≤ q.1 then ξ q else 0) = 0
      split_ifs <;> [exact h0; rfl])
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' ξ) fun q ↦ ?_
    change ‖if r ≤ q.1 then ξ q else 0‖ ≤ ‖ξ‖
    split_ifs
    · exact (lp.isLUB_norm ξ).1 ⟨q, rfl⟩
    · rw [norm_zero]; exact lp.norm_nonneg' ξ
  · rw [lp.norm_eq_tsum_rpow hp ξ', lp.norm_eq_tsum_rpow hp ξ]
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (((lp.memℓp ξ').summable hp).tsum_le_tsum (fun q ↦ ?_) ((lp.memℓp ξ).summable hp))
      (one_div_nonneg.mpr hp.le)
    change ‖if r ≤ q.1 then ξ q else 0‖ ^ p.toReal ≤ ‖ξ q‖ ^ p.toReal
    split_ifs
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow hp.ne']; exact Real.rpow_nonneg (norm_nonneg _) _

private def projectHighFst (r : ℕ) (f : L2Square) : L2Square :=
  legendreSquareBasis.repr.symm
    ⟨fun q ↦ if r ≤ q.1 then (legendreSquareBasis.repr f) q else 0,
      memℓp_ite_fst_ge r (lp.memℓp (legendreSquareBasis.repr f))⟩

private lemma flCoeff_projectHighFst (r : ℕ) (f : L2Square) (k j : ℕ) :
    flCoeff (projectHighFst r f) k j = if r ≤ k then flCoeff f k j else 0 := by
  let c' : SeqLp 2 :=
    ⟨fun q ↦ if r ≤ q.1 then (legendreSquareBasis.repr f) q else 0,
      memℓp_ite_fst_ge r (lp.memℓp (legendreSquareBasis.repr f))⟩
  have h1 : legendreSquareBasis.repr (projectHighFst r f) = c' :=
    legendreSquareBasis.repr.apply_symm_apply c'
  exact congrFun (congrArg Subtype.val h1) (k, j)

attribute [local irreducible] projectHighFst

private lemma inSmoothnessUnitBall_projectHighFst (r : ℕ) {s μ₁ μ₂ : ℝ} (hs : 0 < s)
    {f : L2Square} (hf : InSmoothnessUnitBall s μ₁ μ₂ f) :
    InSmoothnessUnitBall s μ₁ μ₂ (projectHighFst r f) := by
  rcases (inSmoothnessUnitBall_iff s μ₁ μ₂ f).mp hf with ⟨hf_mem, hf_norm⟩
  have hsum := (memSmoothnessClass_iff s μ₁ μ₂ f).mp hf_mem
  have hle : ∀ q : ℕ × ℕ,
      underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) *
        |flCoeff (projectHighFst r f) q.1 q.2| ^ s ≤
      underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s := by
    intro q; rw [flCoeff_projectHighFst]; split_ifs
    · exact le_rfl
    · rw [abs_zero, Real.zero_rpow hs.ne', mul_zero]
      exact mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg q.1 _)
        (underlineNat_rpow_nonneg q.2 _)) (Real.rpow_nonneg (abs_nonneg _) s)
  have hsum' : Summable fun q : ℕ × ℕ ↦
      underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) *
        |flCoeff (projectHighFst r f) q.1 q.2| ^ s :=
    hsum.of_nonneg_of_le (fun q ↦
      mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg q.1 _) (underlineNat_rpow_nonneg q.2 _))
        (Real.rpow_nonneg (abs_nonneg _) s)) hle
  refine (inSmoothnessUnitBall_iff s μ₁ μ₂ (projectHighFst r f)).mpr
    ⟨(memSmoothnessClass_iff s μ₁ μ₂ (projectHighFst r f)).mpr hsum', ?_⟩
  refine le_trans ?_ hf_norm
  rw [← Real.rpow_le_rpow_iff (smoothnessNorm_nonneg s μ₁ μ₂ (projectHighFst r f))
      (smoothnessNorm_nonneg s μ₁ μ₂ f) hs,
    smoothnessNorm_rpow hs (projectHighFst r f), smoothnessNorm_rpow hs f]
  exact hsum'.tsum_le_tsum hle hsum

private lemma isPerturbedCoeff_projectHighFst (r : ℕ) {p : ℝ≥0∞} {δ : ℝ} {f : L2Square}
    {fδ : ℕ × ℕ → ℝ} (hpert : IsPerturbedCoeff p δ f fδ) :
    IsPerturbedCoeff p δ (projectHighFst r f) (fun q ↦ if r ≤ q.1 then fδ q else 0) := by
  rcases hpert with ⟨ξ, hξ, hnorm⟩
  refine ⟨⟨fun q ↦ if r ≤ q.1 then ξ q else 0, memℓp_ite_fst_ge r (lp.memℓp ξ)⟩,
    fun k j ↦ ?_, (norm_seqLp_ite_fst_ge_le r ξ).trans hnorm⟩
  change (if r ≤ k then ξ (k, j) else 0) =
    flCoeff (projectHighFst r f) k j - (if r ≤ k then fδ (k, j) else 0)
  rw [flCoeff_projectHighFst, hξ k j]; split_ifs <;> ring

/-- Restricting the Galerkin frequency domain `Ω` to `[r, ∞) × [0, ∞)` (`∀ q ∈ Ω, r ≤ q.1`, as
stated in Section 2, L305 of `arXiv:2309.05425v1`) leaves `minGalerkinRadiusL2` unchanged for
every `0 < s`. -/
theorem minGalerkinRadiusL2_eq_iInf_ge (r N : ℕ) (δ : ℝ) {s : ℝ} (hs : 0 < s) (μ₁ μ₂ : ℝ)
    (p : ℝ≥0∞) :
    minGalerkinRadiusL2 r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : ∀ q ∈ Ω, r ≤ q.1) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → L2Square), algoErrorL2 r s μ₁ μ₂ p δ Ω ψ := by
  refine le_antisymm
    (le_iInf₂ fun Ω _ ↦ le_iInf₂ fun hΩ ψ ↦ minGalerkinRadiusL2_le_algoErrorL2 hΩ)
    (le_minGalerkinRadiusL2_of_forall_domain fun Ω hΩ ψ ↦ ?_)
  let Ω' := Ω.filter fun q ↦ r ≤ q.1
  let extInfo : (Ω' → ℝ) → (Ω → ℝ) := fun v q ↦
    if h : r ≤ q.1.1 then v ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩ else 0
  refine iInf₂_le_of_le Ω' (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
    (iInf₂_le_of_le ((Finset.card_filter_le _ _).trans hΩ) (fun v ↦ ψ (extInfo v)) ?_)
  rw [algoErrorL2_def]
  refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hpert ↦ ?_
  have hrow : partialDerivRowL2 r (projectHighFst r f) = partialDerivRowL2 r f := by
    ext1 k; rw [partialDerivRowL2_def, partialDerivRowL2_def]
    split_ifs with hrk <;> [simp_rw [flCoeff_projectHighFst, ite_eq_left hrk]; rfl]
  have hg' : HasPartialDerivL2 r (projectHighFst r f) g := by
    rwa [hasPartialDerivL2_def, hrow, ← hasPartialDerivL2_def]
  have hinfo : extInfo (galerkinInfo Ω' fδ) =
      galerkinInfo Ω (fun q ↦ if r ≤ q.1 then fδ q else 0) := by
    ext q; rw [galerkinInfo_apply]; dsimp only [extInfo]
    split_ifs <;> [rw [galerkinInfo_apply]; rfl]
  rw [hinfo]
  exact le_algoErrorL2 (inSmoothnessUnitBall_projectHighFst r hs hf) hg'
    (isPerturbedCoeff_projectHighFst r hpert) Ω ψ

/-- Restricting the Galerkin frequency domain `Ω` to `[r, ∞) × [0, ∞)` (`∀ q ∈ Ω, r ≤ q.1`, as
stated in Section 2, L305 of `arXiv:2309.05425v1`) leaves `minGalerkinRadiusC` unchanged for
every `0 < s`. -/
theorem minGalerkinRadiusC_eq_iInf_ge (r N : ℕ) (δ : ℝ) {s : ℝ} (hs : 0 < s) (μ₁ μ₂ : ℝ)
    (p : ℝ≥0∞) :
    minGalerkinRadiusC r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : ∀ q ∈ Ω, r ≤ q.1) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → ContinuousSquare), algoErrorC r s μ₁ μ₂ p δ Ω ψ := by
  refine le_antisymm
    (le_iInf₂ fun Ω _ ↦ le_iInf₂ fun hΩ ψ ↦ minGalerkinRadiusC_le_algoErrorC hΩ)
    (le_minGalerkinRadiusC_of_forall_domain fun Ω hΩ ψ ↦ ?_)
  let Ω' := Ω.filter fun q ↦ r ≤ q.1
  let extInfo : (Ω' → ℝ) → (Ω → ℝ) := fun v q ↦
    if h : r ≤ q.1.1 then v ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩ else 0
  refine iInf₂_le_of_le Ω' (fun _ hq ↦ (Finset.mem_filter.mp hq).2)
    (iInf₂_le_of_le ((Finset.card_filter_le _ _).trans hΩ) (fun v ↦ ψ (extInfo v)) ?_)
  rw [algoErrorC_def]
  refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup₂_le fun fδ hpert ↦ ?_
  have hterm : partialDerivTermC r (projectHighFst r f) = partialDerivTermC r f := by
    ext1 q; rw [partialDerivTermC_def, partialDerivTermC_def]
    split_ifs with hrq <;> [rw [flCoeff_projectHighFst, ite_eq_left hrq]; rfl]
  have hg' : HasPartialDerivC r (projectHighFst r f) g := by
    rwa [hasPartialDerivC_def, hterm, ← hasPartialDerivC_def]
  have hinfo : extInfo (galerkinInfo Ω' fδ) =
      galerkinInfo Ω (fun q ↦ if r ≤ q.1 then fδ q else 0) := by
    ext q; rw [galerkinInfo_apply]; dsimp only [extInfo]
    split_ifs <;> [rw [galerkinInfo_apply]; rfl]
  rw [hinfo]
  exact le_algoErrorC (inSmoothnessUnitBall_projectHighFst r hs hf) hg'
    (isPerturbedCoeff_projectHighFst r hpert) Ω ψ

/-- Restricting the Galerkin frequency domain `Ω` to `[0, ∞) × [r, ∞)` (`∀ q ∈ Ω, r ≤ q.2`, as
stated in Section 5, L1378 of `arXiv:2309.05425v1`) leaves `minGalerkinRadiusYL2` unchanged for
every `0 < s`. -/
theorem minGalerkinRadiusYL2_eq_iInf_ge (r N : ℕ) (δ : ℝ) {s : ℝ} (hs : 0 < s) (μ₁ μ₂ : ℝ)
    (p : ℝ≥0∞) :
    minGalerkinRadiusYL2 r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : ∀ q ∈ Ω, r ≤ q.2) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → L2Square), algoErrorYL2 r s μ₁ μ₂ p δ Ω ψ := by
  refine le_antisymm
    (le_iInf₂ fun Ω _ ↦ le_iInf₂ fun hΩ ψ ↦ minGalerkinRadiusYL2_le_algoErrorYL2 hΩ) ?_
  rw [minGalerkinRadiusYL2_eq_swap, minGalerkinRadiusL2_eq_iInf_ge r N δ hs μ₂ μ₁ p]
  refine le_iInf₂ fun Ω hΩ_ge ↦ le_iInf₂ fun hΩ ψ ↦ ?_
  let ΩY := Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hΩY_ge : ∀ q ∈ ΩY, r ≤ q.2 := fun q hq ↦ by
    rcases Finset.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩; exact hΩ_ge p₀ hp₀
  have hΩY_card : ΩY.card ≤ N := by rwa [Finset.card_map]
  have halgo : (fun w ↦ swapL2Square
      (swapL2Square (ψ (swapGalerkinInfo (swapGalerkinInfo.symm w))))) = ψ := by
    funext w; rw [Equiv.apply_symm_apply, swapL2Square_swapL2Square]
  refine iInf₂_le_of_le ΩY hΩY_ge
    (iInf₂_le_of_le hΩY_card (fun v ↦ swapL2Square (ψ (swapGalerkinInfo v))) ?_)
  rw [algoErrorYL2_map_swap, halgo]

/-- Restricting the Galerkin frequency domain `Ω` to `[0, ∞) × [r, ∞)` (`∀ q ∈ Ω, r ≤ q.2`, as
stated in Section 5, L1378 of `arXiv:2309.05425v1`) leaves `minGalerkinRadiusYC` unchanged for
every `0 < s`. -/
theorem minGalerkinRadiusYC_eq_iInf_ge (r N : ℕ) (δ : ℝ) {s : ℝ} (hs : 0 < s) (μ₁ μ₂ : ℝ)
    (p : ℝ≥0∞) :
    minGalerkinRadiusYC r N δ s μ₁ μ₂ p =
      ⨅ (Ω : Finset (ℕ × ℕ)) (_ : ∀ q ∈ Ω, r ≤ q.2) (_ : Ω.card ≤ N)
        (ψ : (Ω → ℝ) → ContinuousSquare), algoErrorYC r s μ₁ μ₂ p δ Ω ψ := by
  refine le_antisymm
    (le_iInf₂ fun Ω _ ↦ le_iInf₂ fun hΩ ψ ↦ minGalerkinRadiusYC_le_algoErrorYC hΩ) ?_
  rw [minGalerkinRadiusYC_eq_swap, minGalerkinRadiusC_eq_iInf_ge r N δ hs μ₂ μ₁ p]
  refine le_iInf₂ fun Ω hΩ_ge ↦ le_iInf₂ fun hΩ ψ ↦ ?_
  let ΩY := Ω.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hΩY_ge : ∀ q ∈ ΩY, r ≤ q.2 := fun q hq ↦ by
    rcases Finset.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩; exact hΩ_ge p₀ hp₀
  have hΩY_card : ΩY.card ≤ N := by rwa [Finset.card_map]
  have halgo : (fun w ↦ swapContinuousSquare
      (swapContinuousSquare (ψ (swapGalerkinInfo (swapGalerkinInfo.symm w))))) = ψ := by
    funext w; rw [Equiv.apply_symm_apply, swapContinuousSquare_swapContinuousSquare]
  refine iInf₂_le_of_le ΩY hΩY_ge
    (iInf₂_le_of_le hΩY_card (fun v ↦ swapContinuousSquare (ψ (swapGalerkinInfo v))) ?_)
  rw [algoErrorYC_map_swap, halgo]

end Papers.arxiv_2309_05425
