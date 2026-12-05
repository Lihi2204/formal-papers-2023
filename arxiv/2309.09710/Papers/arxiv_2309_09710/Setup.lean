module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "About
   optimization of methods for mixed derivatives of bivariate functions", arXiv:2309.09710,
   https://arxiv.org/abs/2309.09710v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_09710/README.md.
-/

public import PaperLib.Analysis.Asymptotics.PowerSumBounds
public import PaperLib.Analysis.OrthogonalPolynomials.LegendreDeriv
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Problem Setup, Mixed-Smoothness Classes, Truncation Operators, and Galerkin Radius

Formalizes Section 1 and the operator setup of Section 2 of Y. V. Semenova and S. G. Solodky,
*About optimization of methods for mixed derivatives of bivariate functions*
(`main.tex`, `arXiv:2309.09710v1`).

We construct the canonical Hilbert space `L2Square` ($L_2([-1, 1]^2)$) and Banach space `CSquare`
($C([-1, 1]^2)$ with the uniform supremum norm) using the canonical $L^2([-1, 1])$-orthonormal
Legendre polynomials `Polynomial.orthonormalLegendre`, the bivariate Fourier–Legendre coefficient
functional `fourierLegendreCoeff` and Parseval's identity, the sequence $\ell_p$ norm
`seqLpNorm` ($1 \le p \le \infty$) and $\delta$-perturbation relation `IsPerturbedData`, the
dominating-mixed-smoothness space and unit ball `MemMixedSmoothSpace` / `InMixedSmoothBall`, the
mixed derivative series `mixedDerivL2` and `mixedDerivC` with unconditional convergence in
$L_2(Q)$ and $C(Q)$, the general and hyperbolic-cross truncation methods `truncOpL2` /
`hcTruncL2` and `truncOpC` / `hcTruncC`, and the worst-case algorithm error and minimal radius of
Galerkin information `minimalGalerkinRadiusL2` and `minimalGalerkinRadiusC`.

## Main declarations

* **Domain and function spaces**: `UnitInterval`, `UnitSquare`, `unitSquareMeasure`,
  `L2Square`, `CSquare`, `compactSpace_unitSquare`.
* **Fourier–Legendre basis and coefficients**: `fourierLegendreCoeff`,
  `fourierLegendreCoeff_eq_integral`, `tsum_sq_fourierLegendreCoeff`, `ofFinsetCoeffs`,
  `norm_ofFinsetCoeffs_sq`.
* **Sequence $\ell_p$ norm and perturbations**: `seqLpNorm`, `seqLpNorm_le_of_top`,
  `seqLpNorm_le_iff_finite`, `seqLpNorm_finset_indicator`, `IsPerturbedData`.
* **Dominating-mixed-smoothness spaces**: `mixedWeight`, `MemMixedSmoothSpace`,
  `mixedSmoothNorm`, `InMixedSmoothBall`.
* **Mixed derivatives and truncation operators**: `basisDerivC`, `basisDerivL2`,
  `mixedDerivL2`, `mixedDerivC`, `summable_mixedDerivL2`, `summable_mixedDerivC`,
  `truncOpL2`, `truncOpC`, `hcTruncL2`, `hcTruncC`, `truncAlgL2`, `truncAlgC`,
  `fourierLegendreCoeff_mixedDerivL2_sub_truncOpL2`, `norm_mixedDerivC_sub_truncOpC_le`.
* **Galerkin information and minimal radius**: `infoVec`, `IsAdmissibleDomain`,
  `algorithmErrorL2`, `algorithmErrorC`, `minimalGalerkinRadiusL2`, `minimalGalerkinRadiusC`,
  `half_norm_sub_le_algorithmErrorL2`, `half_norm_sub_le_algorithmErrorC`.

## Source correspondence

* `main.tex`, Section 1 (lines 220–343):
  - Bivariate $L_2(Q)$, $C(Q)$, Fourier–Legendre coefficients, and Parseval's identity
    (lines 222–239, 267): `L2Square`, `CSquare`, `fourierLegendreCoeff`,
    `tsum_sq_fourierLegendreCoeff`.
  - Sequence space $\ell_p$ ($1 \le p \le \infty$) and perturbation condition
    `\label{perturbation}` (lines 239–254, 280–295): `seqLpNorm`, `IsPerturbedData`.
  - Dominating-mixed-smoothness space and unit ball $L^\mu_{s, 2}(Q)$ (lines 255–266):
    `mixedWeight`, `MemMixedSmoothSpace`, `mixedSmoothNorm`, `InMixedSmoothBall`.
  - Mixed derivative series `\label{r_deriv}` (lines 269–279): `basisDerivL2`, `basisDerivC`,
    `mixedDerivL2`, `mixedDerivC`.
  - Information vector $G(\Omega, \overline{f}^\delta)$, algorithm error $\varepsilon_\delta$, and
    minimal Galerkin radius $R^{(r_1, r_2)}_{N, \delta}$ (lines 299–331): `infoVec`,
    `IsAdmissibleDomain`, `algorithmErrorL2`, `algorithmErrorC`, `minimalGalerkinRadiusL2`,
    `minimalGalerkinRadiusC`.
* `main.tex`, Section 2 (lines 365–413):
  - Truncation method $\mathcal{D}_\Omega^{(r_1, r_2)}$ and hyperbolic-cross truncation method
    $\mathcal{D}_{n, \gamma}^{(r_1, r_2)}$ `\label{ModVer}` (lines 365–381): `truncOpL2`,
    `truncOpC`, `hcTruncL2`, `hcTruncC`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_09710

/-! ### 1. Canonical Domain and Banach/Hilbert Function Spaces -/

/-- The reference interval $[-1, 1] \subset \mathbb{R}$. -/
abbrev UnitInterval : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- The reference unit square $Q = [-1, 1] \times [-1, 1] \subset \mathbb{R}^2$. -/
abbrev UnitSquare : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

/-- Lebesgue measure restricted to the unit square $Q = [-1, 1]^2$. -/
abbrev unitSquareMeasure : Measure (ℝ × ℝ) := MeasureTheory.volume.restrict UnitSquare

/-- Compactness of the unit square $Q = [-1, 1]^2$ as a topological subtype. -/
scoped instance compactSpace_unitSquare : CompactSpace UnitSquare :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

/-- Nonemptiness of the unit square $Q = [-1, 1]^2$, witnessed by $(1, 1)$. -/
scoped instance nonempty_unitSquare : Nonempty UnitSquare :=
  ⟨⟨(1, 1), ⟨by norm_num, by norm_num⟩⟩⟩

/-- Finite-measure instance for Lebesgue measure restricted to $Q = [-1, 1]^2$. -/
scoped instance isFiniteMeasure_unitSquareMeasure : IsFiniteMeasure unitSquareMeasure :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

open scoped Papers.arxiv_2309_09710

/-- The Hilbert space $L_2(Q) = L^2([-1, 1]^2)$ with respect to Lebesgue measure. -/
abbrev L2Square : Type := MeasureTheory.Lp ℝ 2 unitSquareMeasure

/-- The Banach space $C(Q) = C([-1, 1]^2, \mathbb{R})$ with the uniform supremum norm. -/
abbrev CSquare : Type := C(UnitSquare, ℝ)

/-- Uniform supremum norm characterization on `CSquare`: for $M \ge 0$,
$\|g\|_{C(Q)} \le M \iff \forall x \in Q, |g(x)| \le M$. -/
theorem norm_cSquare_le_iff {g : CSquare} {M : ℝ} (hM : 0 ≤ M) :
    ‖g‖ ≤ M ↔ ∀ x : UnitSquare, |g x| ≤ M :=
  ContinuousMap.norm_le g hM

/-! ### 2. Bivariate Fourier–Legendre Basis and Coefficients -/

/-- The $(k, j)$ Fourier–Legendre coefficient $\langle f, \varphi_{k, j} \rangle$ of $f \in L_2(Q)$
with respect to `Polynomial.bivariateLegendreHilbertBasis`. -/
def fourierLegendreCoeff (f : L2Square) (k j : ℕ) : ℝ :=
  Polynomial.bivariateLegendreHilbertBasis.repr f (k, j)

theorem fourierLegendreCoeff_def (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j = Polynomial.bivariateLegendreHilbertBasis.repr f (k, j) := by
  rfl

/-- Integral representation $\langle f, \varphi_{k, j} \rangle = \int_Q f(t, \tau) \varphi_k(t)
\varphi_j(\tau)\,d(t, \tau)$. -/
theorem fourierLegendreCoeff_eq_integral (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j =
      ∫ p in UnitSquare,
        f p * ((Polynomial.orthonormalLegendre k).eval p.1 *
          (Polynomial.orthonormalLegendre j).eval p.2) :=
  Polynomial.bivariateLegendreHilbertBasis_repr_eq_integral f k j

theorem fourierLegendreCoeff_eq_inner (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff f k j =
      inner ℝ (Polynomial.bivariateLegendreHilbertBasis (k, j)) f :=
  Polynomial.bivariateLegendreHilbertBasis.repr_apply_apply f (k, j)

@[simp, grind =]
theorem fourierLegendreCoeff_add (f g : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (f + g) k j = fourierLegendreCoeff f k j + fourierLegendreCoeff g k j := by
  simp [fourierLegendreCoeff_def]

@[simp, grind =]
theorem fourierLegendreCoeff_sub (f g : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (f - g) k j = fourierLegendreCoeff f k j - fourierLegendreCoeff g k j := by
  simp [fourierLegendreCoeff_def]

@[simp, grind =]
theorem fourierLegendreCoeff_neg (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (-f) k j = -fourierLegendreCoeff f k j := by
  simp [fourierLegendreCoeff_def]

@[simp, grind =]
theorem fourierLegendreCoeff_smul (c : ℝ) (f : L2Square) (k j : ℕ) :
    fourierLegendreCoeff (c • f) k j = c * fourierLegendreCoeff f k j := by
  simp [fourierLegendreCoeff_def]

@[simp, grind =]
theorem fourierLegendreCoeff_zero (k j : ℕ) : fourierLegendreCoeff 0 k j = 0 := by
  simp [fourierLegendreCoeff_def]

theorem fourierLegendreCoeff_sum {ι : Type*} (S : Finset ι) (g : ι → L2Square) (k j : ℕ) :
    fourierLegendreCoeff (∑ i ∈ S, g i) k j = ∑ i ∈ S, fourierLegendreCoeff (g i) k j := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => simp [Finset.sum_cons, ih]

@[simp, grind =]
theorem fourierLegendreCoeff_basis (k₀ j₀ k j : ℕ) :
    fourierLegendreCoeff (Polynomial.bivariateLegendreHilbertBasis (k₀, j₀)) k j =
      if (k, j) = (k₀, j₀) then 1 else 0 := by
  rw [fourierLegendreCoeff_def, Polynomial.bivariateLegendreHilbertBasis.repr_self,
    lp.single_apply, Pi.single_apply, eq_comm]

/-- Square-summability of the Fourier–Legendre coefficients of any $f \in L_2(Q)$. -/
theorem summable_sq_fourierLegendreCoeff (f : L2Square) :
    Summable (fun p : ℕ × ℕ ↦ (fourierLegendreCoeff f p.1 p.2) ^ 2) := by
  have h := Polynomial.bivariateLegendreHilbertBasis.summable_inner_mul_inner f f
  refine h.congr fun ⟨k, j⟩ ↦ ?_
  rw [fourierLegendreCoeff_eq_inner f k j, real_inner_comm, sq]

/-- **Parseval's identity** in $L_2(Q)$:
$\sum_{k, j = 0}^{\infty} |\langle f, \varphi_{k, j} \rangle|^2 = \|f\|_{L_2(Q)}^2$. -/
theorem tsum_sq_fourierLegendreCoeff (f : L2Square) :
    ∑' p : ℕ × ℕ, (fourierLegendreCoeff f p.1 p.2) ^ 2 = ‖f‖ ^ 2 := by
  have h := Polynomial.bivariateLegendreHilbertBasis.tsum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine tsum_congr fun ⟨k, j⟩ ↦ ?_
  rw [fourierLegendreCoeff_eq_inner f k j, real_inner_comm, sq]

/-- Finite linear combination $\sum_{(k, j) \in S} c_{k, j} \varphi_{k, j}$ in $L_2(Q)$. -/
def ofFinsetCoeffs (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) : L2Square :=
  ∑ p ∈ S, c p • Polynomial.bivariateLegendreHilbertBasis p

theorem ofFinsetCoeffs_def (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    ofFinsetCoeffs S c = ∑ p ∈ S, c p • Polynomial.bivariateLegendreHilbertBasis p := by
  rfl

@[simp, grind =]
theorem fourierLegendreCoeff_ofFinsetCoeffs (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (k j : ℕ) :
    fourierLegendreCoeff (ofFinsetCoeffs S c) k j = if (k, j) ∈ S then c (k, j) else 0 := by
  rw [ofFinsetCoeffs_def, fourierLegendreCoeff_sum]
  simp_rw [fourierLegendreCoeff_smul]
  by_cases hmem : (k, j) ∈ S
  · rw [Finset.sum_eq_single (k, j)]
    · rw [fourierLegendreCoeff_basis]; simp [hmem]
    · intro p _ hpne
      rw [fourierLegendreCoeff_basis]; simp [Ne.symm hpne]
    · intro hnot
      exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : (k, j) ≠ p := fun heq ↦ hmem (heq ▸ hp)
    rw [fourierLegendreCoeff_basis]; simp [hne]

/-- Squared $L_2(Q)$ norm of a finite Fourier–Legendre polynomial `ofFinsetCoeffs S c`. -/
theorem norm_ofFinsetCoeffs_sq (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    ‖ofFinsetCoeffs S c‖ ^ 2 = ∑ p ∈ S, (c p) ^ 2 := by
  rw [← tsum_sq_fourierLegendreCoeff, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun ⟨k, j⟩ hp ↦ ?_
    simp [hp]
  · rintro ⟨k, j⟩ hp
    simp [hp]

/-! ### 3. Sequence $\ell_p$ Norm ($1 \le p \le \infty$) and $\delta$-Perturbations -/

/-- Extended-nonnegative-real $\ell_p(\mathbb{N}_0^2)$ norm of a bivariate sequence
$x : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$, covering both $1 \le p < \infty$ and
$p = \infty$ without finite-codomain junk values on non-summable sequences. -/
def seqLpNorm (p : ENNReal) (x : ℕ × ℕ → ℝ) : ENNReal :=
  if p = ⊤ then ⨆ ij : ℕ × ℕ, ENNReal.ofReal |x ij|
  else (∑' ij : ℕ × ℕ, ENNReal.ofReal (|x ij| ^ p.toReal)) ^ (1 / p.toReal)

theorem seqLpNorm_def (p : ENNReal) (x : ℕ × ℕ → ℝ) :
    seqLpNorm p x =
      if p = ⊤ then ⨆ ij : ℕ × ℕ, ENNReal.ofReal |x ij|
      else (∑' ij : ℕ × ℕ, ENNReal.ofReal (|x ij| ^ p.toReal)) ^ (1 / p.toReal) := by
  rfl

@[simp, grind =]
theorem seqLpNorm_top (x : ℕ × ℕ → ℝ) :
    seqLpNorm ⊤ x = ⨆ ij : ℕ × ℕ, ENNReal.ofReal |x ij| := by
  rfl

theorem seqLpNorm_of_ne_top {p : ENNReal} (hp : p ≠ ⊤) (x : ℕ × ℕ → ℝ) :
    seqLpNorm p x = (∑' ij : ℕ × ℕ, ENNReal.ofReal (|x ij| ^ p.toReal)) ^ (1 / p.toReal) := by
  rw [seqLpNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- Characterization of $\|x\|_{\ell_\infty} \le \delta$ for $\delta \ge 0$. -/
theorem seqLpNorm_le_of_top {x : ℕ × ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    seqLpNorm ⊤ x ≤ ENNReal.ofReal δ ↔ ∀ ij, |x ij| ≤ δ := by
  rw [seqLpNorm_top, iSup_le_iff]
  refine forall_congr' fun ij ↦ ?_
  exact ENNReal.ofReal_le_ofReal_iff hδ

/-- Characterization of $\|x\|_{\ell_p} \le \delta$ for $1 \le p < \infty$ and $\delta \ge 0$:
equivalent to summability of $|x_{k, j}|^p$ and $(\sum_{k, j} |x_{k, j}|^p)^{1/p} \le \delta$. -/
theorem seqLpNorm_le_iff_finite {p : ENNReal} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {x : ℕ × ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    seqLpNorm p x ≤ ENNReal.ofReal δ ↔
      Summable (fun ij ↦ |x ij| ^ p.toReal) ∧
        (∑' ij, |x ij| ^ p.toReal) ^ (1 / p.toReal) ≤ δ := by
  have hp_pos : 0 < p.toReal := by
    have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp1
    linarith
  have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
  rw [seqLpNorm_of_ne_top hpt]
  constructor
  · intro hle
    have htsum_ne_top : (∑' ij : ℕ × ℕ, ENNReal.ofReal (|x ij| ^ p.toReal)) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos hinv_pos] at hle
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
    have hsum_nn : Summable (fun ij : ℕ × ℕ ↦ (|x ij| ^ p.toReal).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      exact htsum_ne_top
    have hsum : Summable (fun ij : ℕ × ℕ ↦ |x ij| ^ p.toReal) := by
      have hcoe := NNReal.summable_coe.mpr hsum_nn
      exact hcoe.congr fun ij ↦ Real.coe_toNNReal _ (by positivity)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) hinv_pos.le,
      ENNReal.ofReal_le_ofReal_iff hδ] at hle
    exact ⟨hsum, hle⟩
  · rintro ⟨hsum, hbd⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) hinv_pos.le]
    exact ENNReal.ofReal_le_ofReal hbd

/-- Finite-subset $\ell_p$ bound deduced from `seqLpNorm p x ≤ ENNReal.ofReal δ` when
$1 \le p < \infty$ and $\delta \ge 0$. -/
theorem sum_rpow_le_of_seqLpNorm_le {p : ENNReal} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {x : ℕ × ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : seqLpNorm p x ≤ ENNReal.ofReal δ)
    (S : Finset (ℕ × ℕ)) :
    (∑ ij ∈ S, |x ij| ^ p.toReal) ^ (1 / p.toReal) ≤ δ := by
  obtain ⟨hsum, hbd⟩ := (seqLpNorm_le_iff_finite hp1 hpt hδ).mp hx
  have hp_pos : 0 < p.toReal := by
    have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp1
    linarith
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
    (one_div_nonneg.mpr hp_pos.le)).trans hbd
  exact hsum.sum_le_tsum S fun _ _ ↦ by positivity

@[simp]
theorem seqLpNorm_zero {p : ENNReal} (hp1 : 1 ≤ p) : seqLpNorm p 0 = 0 := by
  rw [seqLpNorm_def]
  split_ifs with htop
  · simp
  · have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1
      linarith
    have h0 : (∑' _ij : ℕ × ℕ, ENNReal.ofReal ((0 : ℝ) ^ p.toReal)) = 0 := by
      simp [Real.zero_rpow hp_pos.ne']
    simp only [Pi.zero_apply, abs_zero, h0, one_div]
    exact ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)

@[simp, grind =]
theorem seqLpNorm_neg (p : ENNReal) (x : ℕ × ℕ → ℝ) : seqLpNorm p (-x) = seqLpNorm p x := by
  simp [seqLpNorm_def]

theorem seqLpNorm_sub_comm (p : ENNReal) (x y : ℕ × ℕ → ℝ) :
    seqLpNorm p (fun ij ↦ x ij - y ij) = seqLpNorm p (fun ij ↦ y ij - x ij) := by
  simp_rw [seqLpNorm_def, abs_sub_comm]

/-- Exact $\ell_p$ norm ($1 \le p \le \infty$) of a constant-height indicator on a nonempty finite
set $S \subset \mathbb{N}^2$: $\|\mathbf{1}_S \cdot c\|_{\ell_p} = c \cdot |S|^{1/p}$. -/
theorem seqLpNorm_finset_indicator {p : ENNReal} (hp1 : 1 ≤ p) {S : Finset (ℕ × ℕ)}
    (hS : S.Nonempty) (c : ℝ) (hc : 0 ≤ c) :
    seqLpNorm p (fun ij ↦ if ij ∈ S then c else 0) =
      ENNReal.ofReal (c * (S.card : ℝ) ^ (p⁻¹).toReal) := by
  by_cases htop : p = ⊤
  · subst htop
    rw [seqLpNorm_top, ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
    refine le_antisymm (iSup_le fun ij ↦ ?_) ?_
    · split_ifs
      · simp [abs_of_nonneg hc]
      · simp
    · rcases hS with ⟨ij₀, hij₀⟩
      refine le_trans ?_ (le_iSup (fun ij : ℕ × ℕ ↦
        ENNReal.ofReal |(if ij ∈ S then c else 0)|) ij₀)
      simp [hij₀, abs_of_nonneg hc]
  · rw [seqLpNorm_of_ne_top htop]
    have hp_pos : 0 < p.toReal := by
      have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp1
      linarith
    have hterm : (fun ij : ℕ × ℕ ↦ ENNReal.ofReal (|(if ij ∈ S then c else 0)| ^ p.toReal)) =
        fun ij ↦ if ij ∈ S then ENNReal.ofReal (c ^ p.toReal) else 0 := by
      ext ij
      split_ifs <;> simp [abs_of_nonneg hc, Real.zero_rpow hp_pos.ne']
    rw [hterm, tsum_eq_sum (s := S) (fun ij hij ↦ by simp [hij])]
    have hsum : (∑ ij ∈ S, (if ij ∈ S then ENNReal.ofReal (c ^ p.toReal) else 0)) =
        ENNReal.ofReal ((S.card : ℝ) * c ^ p.toReal) := by
      rw [Finset.sum_congr rfl (fun ij hij ↦ ite_eq_left_iff.mpr fun h ↦ absurd hij h),
        Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hsum, ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp_pos.le),
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_comm,
      ENNReal.toReal_inv, one_div]

/-- The $\ell_p$ perturbation condition $\|\{\langle f, \varphi_{k, j} \rangle -
f^\delta_{k, j}\}\|_{\ell_p} \le \delta$. -/
def IsPerturbedData (p : ENNReal) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) : Prop :=
  seqLpNorm p (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij) ≤ ENNReal.ofReal δ

theorem isPerturbedData_def (p : ENNReal) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    IsPerturbedData p δ f fδ ↔
      seqLpNorm p (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2 - fδ ij) ≤ ENNReal.ofReal δ := by
  exact Iff.rfl

/-- Exact (unperturbed) Fourier–Legendre coefficients satisfy `IsPerturbedData` for all
$1 \le p \le \infty$ and $\delta \ge 0$. -/
theorem isPerturbedData_self {p : ENNReal} (hp1 : 1 ≤ p) {δ : ℝ} (_hδ : 0 ≤ δ) (f : L2Square) :
    IsPerturbedData p δ f (fun ij ↦ fourierLegendreCoeff f ij.1 ij.2) := by
  rw [isPerturbedData_def]
  have h0 : (fun ij : ℕ × ℕ ↦ fourierLegendreCoeff f ij.1 ij.2 -
      fourierLegendreCoeff f ij.1 ij.2) = 0 := by ext; simp
  rw [h0, seqLpNorm_zero hp1]
  exact bot_le

/-- Symmetry of mutual $\delta$-perturbations between two functions $f_1, f_2 \in L_2(Q)$. -/
theorem isPerturbedData_symm {p : ENNReal} {δ : ℝ} {f₁ f₂ : L2Square}
    (h : IsPerturbedData p δ f₁ (fun ij ↦ fourierLegendreCoeff f₂ ij.1 ij.2)) :
    IsPerturbedData p δ f₂ (fun ij ↦ fourierLegendreCoeff f₁ ij.1 ij.2) := by
  rw [isPerturbedData_def] at h ⊢
  rwa [seqLpNorm_sub_comm]

/-! ### 4. Dominating-Mixed-Smoothness Space $L^\mu_{s, 2}(Q)$ and Unit Ball -/

/-- Dominating-mixed-smoothness weight $\underline{k}\cdot\underline{j} = \max(1, k)\max(1, j)$. -/
def mixedWeight (k j : ℕ) : ℝ :=
  ((max 1 k : ℕ) : ℝ) * ((max 1 j : ℕ) : ℝ)

theorem mixedWeight_def (k j : ℕ) :
    mixedWeight k j = ((max 1 k : ℕ) : ℝ) * ((max 1 j : ℕ) : ℝ) := by
  rfl

@[simp]
theorem mixedWeight_pos (k j : ℕ) : 0 < mixedWeight k j := by
  rw [mixedWeight_def]
  have hk : (1 : ℝ) ≤ ((max 1 k : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 k
  have hj : (1 : ℝ) ≤ ((max 1 j : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 j
  positivity

theorem mixedWeight_one_le (k j : ℕ) : 1 ≤ mixedWeight k j := by
  rw [mixedWeight_def]
  have hk : (1 : ℝ) ≤ ((max 1 k : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 k
  have hj : (1 : ℝ) ≤ ((max 1 j : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 j
  nlinarith

theorem mixedWeight_eq_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    mixedWeight k j = (k : ℝ) * (j : ℝ) := by
  rw [mixedWeight_def, max_eq_right hk, max_eq_right hj]

theorem mixedWeight_zero_left {j : ℕ} (hj : 1 ≤ j) : mixedWeight 0 j = (j : ℝ) := by
  rw [mixedWeight_def, max_eq_left (Nat.zero_le 1), max_eq_right hj, Nat.cast_one, one_mul]

theorem mixedWeight_zero_right {k : ℕ} (hk : 1 ≤ k) : mixedWeight k 0 = (k : ℝ) := by
  rw [mixedWeight_def, max_eq_right hk, max_eq_left (Nat.zero_le 1), Nat.cast_one, mul_one]

@[simp, grind =]
theorem mixedWeight_zero_zero : mixedWeight 0 0 = 1 := by
  simp [mixedWeight_def]

/-- Membership predicate for the dominating-mixed-smoothness space $L^\mu_{s, 2}(Q)$:
$\sum_{k, j = 0}^\infty (\underline{k}\cdot\underline{j})^{s\mu}
|\langle f, \varphi_{k, j}\rangle|^s < \infty$. -/
def MemMixedSmoothSpace (s μ : ℝ) (f : L2Square) : Prop :=
  Summable (fun ij : ℕ × ℕ ↦
    (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s)

theorem memMixedSmoothSpace_def (s μ : ℝ) (f : L2Square) :
    MemMixedSmoothSpace s μ f ↔
      Summable (fun ij : ℕ × ℕ ↦
        (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s) := by
  exact Iff.rfl

/-- The norm $\|f\|_{s, \mu} = (\sum_{k, j} (\underline{k}\cdot\underline{j})^{s\mu}
|\langle f, \varphi_{k, j}\rangle|^s)^{1/s}$ on $L^\mu_{s, 2}(Q)$. -/
def mixedSmoothNorm (s μ : ℝ) (f : L2Square) : ℝ :=
  (∑' ij : ℕ × ℕ,
    (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s) ^ (1 / s)

theorem mixedSmoothNorm_def (s μ : ℝ) (f : L2Square) :
    mixedSmoothNorm s μ f =
      (∑' ij : ℕ × ℕ,
        (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s) ^ (1 / s) := by
  rfl

/-- Membership in the unit ball $\{f \in L^\mu_{s, 2}(Q) : \|f\|_{s, \mu} \le 1\}$. -/
def InMixedSmoothBall (s μ : ℝ) (f : L2Square) : Prop :=
  MemMixedSmoothSpace s μ f ∧ mixedSmoothNorm s μ f ≤ 1

theorem inMixedSmoothBall_def (s μ : ℝ) (f : L2Square) :
    InMixedSmoothBall s μ f ↔ MemMixedSmoothSpace s μ f ∧ mixedSmoothNorm s μ f ≤ 1 := by
  exact Iff.rfl

private lemma mixedSmoothTerm_nonneg (s μ : ℝ) (f : L2Square) (ij : ℕ × ℕ) :
    0 ≤ (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s :=
  mul_nonneg (Real.rpow_nonneg (mixedWeight_pos ij.1 ij.2).le _)
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem mixedSmoothNorm_nonneg (s μ : ℝ) (f : L2Square) : 0 ≤ mixedSmoothNorm s μ f := by
  rw [mixedSmoothNorm_def]
  exact Real.rpow_nonneg (tsum_nonneg (mixedSmoothTerm_nonneg s μ f)) _

theorem mixedSmoothNorm_rpow_eq_tsum {s : ℝ} (hs : 0 < s) (μ : ℝ) (f : L2Square) :
    (mixedSmoothNorm s μ f) ^ s =
      ∑' ij : ℕ × ℕ,
        (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s := by
  rw [mixedSmoothNorm_def, ← Real.rpow_mul (tsum_nonneg (mixedSmoothTerm_nonneg s μ f)),
    one_div_mul_cancel hs.ne', Real.rpow_one]

@[simp]
theorem mixedSmoothNorm_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : mixedSmoothNorm s μ 0 = 0 := by
  rw [mixedSmoothNorm_def]
  have h0 : (∑' ij : ℕ × ℕ,
      (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff 0 ij.1 ij.2| ^ s) = 0 := by
    simp [Real.zero_rpow hs.ne']
  rw [h0, Real.zero_rpow (one_div_pos.mpr hs).ne']

@[simp]
theorem memMixedSmoothSpace_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : MemMixedSmoothSpace s μ 0 := by
  rw [memMixedSmoothSpace_def]
  simp [Real.zero_rpow hs.ne']

@[simp]
theorem inMixedSmoothBall_zero {s : ℝ} (hs : 0 < s) (μ : ℝ) : InMixedSmoothBall s μ 0 :=
  ⟨memMixedSmoothSpace_zero hs μ, (mixedSmoothNorm_zero hs μ).le.trans zero_le_one⟩

/-- Every finite bivariate polynomial `ofFinsetCoeffs S c` belongs to $L^\mu_{s, 2}(Q)$
for $s > 0$. -/
theorem memMixedSmoothSpace_ofFinsetCoeffs {s : ℝ} (hs : 0 < s) (μ : ℝ)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    MemMixedSmoothSpace s μ (ofFinsetCoeffs S c) := by
  rw [memMixedSmoothSpace_def]
  refine summable_of_ne_finset_zero (s := S) fun ⟨k, j⟩ hij ↦ ?_
  simp [hij, Real.zero_rpow hs.ne']

/-- Exact $s$-th power of the $(s, \mu)$-norm of a finite polynomial `ofFinsetCoeffs S c`. -/
theorem mixedSmoothNorm_ofFinsetCoeffs_rpow {s : ℝ} (hs : 0 < s) (μ : ℝ)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    (mixedSmoothNorm s μ (ofFinsetCoeffs S c)) ^ s =
      ∑ p ∈ S, (mixedWeight p.1 p.2) ^ (s * μ) * |c p| ^ s := by
  rw [mixedSmoothNorm_rpow_eq_tsum hs, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun ⟨k, j⟩ hp ↦ ?_
    simp [hp]
  · rintro ⟨k, j⟩ hp
    simp [hp, Real.zero_rpow hs.ne']

@[simp, grind =]
theorem mixedSmoothNorm_neg (s μ : ℝ) (f : L2Square) :
    mixedSmoothNorm s μ (-f) = mixedSmoothNorm s μ f := by
  simp [mixedSmoothNorm_def]

@[simp, grind =]
theorem memMixedSmoothSpace_neg (s μ : ℝ) (f : L2Square) :
    MemMixedSmoothSpace s μ (-f) ↔ MemMixedSmoothSpace s μ f := by
  simp [memMixedSmoothSpace_def]

@[simp, grind =]
theorem inMixedSmoothBall_neg (s μ : ℝ) (f : L2Square) :
    InMixedSmoothBall s μ (-f) ↔ InMixedSmoothBall s μ f := by
  simp [inMixedSmoothBall_def]

theorem memMixedSmoothSpace_smul (s μ c : ℝ) {f : L2Square}
    (hf : MemMixedSmoothSpace s μ f) :
    MemMixedSmoothSpace s μ (c • f) := by
  rw [memMixedSmoothSpace_def] at hf ⊢
  have heq : (fun ij : ℕ × ℕ ↦
      (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff (c • f) ij.1 ij.2| ^ s) =
      fun ij ↦
        |c| ^ s * ((mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s) := by
    ext ij
    rw [fourierLegendreCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  rw [heq]
  exact hf.mul_left (|c| ^ s)

theorem mixedSmoothNorm_smul {s : ℝ} (hs : 0 < s) (μ c : ℝ) (f : L2Square) :
    mixedSmoothNorm s μ (c • f) = |c| * mixedSmoothNorm s μ f := by
  rw [mixedSmoothNorm_def, mixedSmoothNorm_def]
  have heq : (∑' ij : ℕ × ℕ,
      (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff (c • f) ij.1 ij.2| ^ s) =
      |c| ^ s * ∑' ij : ℕ × ℕ,
        (mixedWeight ij.1 ij.2) ^ (s * μ) * |fourierLegendreCoeff f ij.1 ij.2| ^ s := by
    rw [← tsum_mul_left]
    refine tsum_congr fun ij ↦ ?_
    rw [fourierLegendreCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  rw [heq, Real.mul_rpow (by positivity) (tsum_nonneg (mixedSmoothTerm_nonneg s μ f)),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]


end Papers.arxiv_2309_09710
