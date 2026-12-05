module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2307_14494.LanczosBasis
import Mathlib.Tactic.Ring

/-!
# Non-Adaptive and Adaptive Analytic Rootfinding on Square Domains

This module formalizes the least-squares expansion setup, non-adaptive and adaptive square-domain
rootfinding algorithms, Newton refinement and step-size accuracy indicator, and exact polynomial
benchmark recovery from Sections 5 and 6 of Hanwen Zhang and Vladimir Rokhlin, *Finding roots of
complex analytic functions via generalized colleague matrices* (`arXiv:2307.14494`), in Lean with
standard axioms.

## Main declarations

* `Complex.weightedBasisMatrix`: weighted evaluation matrix $G_{ij} = \sqrt{\tilde{w}_i} P_j(z_i)$
  on boundary quadrature nodes.
* `Complex.weightedBasisMatrix_conjTranspose_mulVec_eq_of_qr`,
  `Complex.sum_normSq_sub_mulVec_ge_of_qr`, `Complex.qr_leastSquares_eq_of_eq_mulVec`: normal
  equations, Euclidean least-squares optimality, and exact polynomial recovery for the reduced QR
  solve $c = R^{-1} Q^H g$.
* `Complex.filteredColleagueRoots`,
  `Complex.mem_filteredColleagueRoots_iff_of_isThreeTermPolyBasis`,
  `Complex.mem_filteredColleagueRoots_of_approx_eq`,
  `Complex.norm_sub_eval_pulledBack_le_of_frontier_le`: non-adaptive square-domain colleague
  rootfinding with $\delta$-extension filtering and maximum-modulus boundary-to-interior error
  transfer.
* `Complex.newtonStep`, `Complex.newtonStepError`: Newton refinement step $z - f(z)/f'(z)$ and
  step-size accuracy indicator $\eta(\hat{z}) = \|f(\hat{z})/f'(\hat{z})\|$.
* `Complex.SquareSubdivision`, `Complex.SquareSubdivision.iUnion_leaves_eq`,
  `Complex.SquareSubdivision.exists_leaf_mem_filteredColleagueRoots_of_approx_eq`,
  `Complex.SquareSubdivision.exists_leaf_residual_le_of_frontier_le`: recursive four-subsquare
  quadtree partition and adaptive root-capture soundness.
* `Polynomial.benchPolySimple`, `Polynomial.benchPolyMult`,
  `Complex.exists_benchPolySimple_root_capture_witness`: benchmark polynomials $f_{\mathrm{poly}}$
  and $f_{\mathrm{mult}}$ from Section 6 and exact root-capture verification.

## Source correspondence

* Section 3.2.2 & Section 5.1 (`\label{eq:GG}`,
  `main.tex:591-594`, `1065-1081`, `1391-1400`): `Complex.weightedBasisMatrix`.
* Section 5.2 (`\label{sec:nonadap}`, `main.tex:1107-1198`, `1679-1725`):
  `Complex.sum_normSq_sub_mulVec_ge_of_qr`, `Complex.filteredColleagueRoots`,
  `Complex.mem_filteredColleagueRoots_of_approx_eq`,
  `Complex.norm_sub_eval_pulledBack_le_of_frontier_le`, `Complex.newtonStep`.
* Section 5.3 (`\label{sec:adap}`, `main.tex:1213-1306`, `1729-1789`):
  `Complex.SquareSubdivision`, `Complex.SquareSubdivision.iUnion_leaves_eq`,
  `Complex.SquareSubdivision.exists_leaf_mem_filteredColleagueRoots_of_approx_eq`,
  `Complex.SquareSubdivision.exists_leaf_residual_le_of_frontier_le`.
* Section 6 (`\label{sec:result}`,
  `main.tex:1851-1854`, `1908-1979`): `Complex.newtonStepError`, `Polynomial.benchPolySimple`,
  `Polynomial.benchPolyMult`, `Complex.exists_benchPolySimple_root_capture_witness`.

## Formalization Notes

None.
-/

public section

namespace Complex

open Polynomial Matrix

/-! ### Weighted basis matrix and reduced QR least-squares optimality -/

/-- Weighted evaluation matrix $G \in \mathbb{C}^{m \times (n+1)}$ with entries
$G_{ij} = \sqrt{\tilde{w}_i} P_j(z_i)$, parameterized by `wSqrt i` representing
$\sqrt{\tilde{w}_i}$. -/
def weightedBasisMatrix {m n : ℕ} (wSqrt z : Fin m → ℂ)
    (P : Fin (n + 1) → Polynomial ℂ) : Matrix (Fin m) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦ wSqrt i * (P j).eval (z i)

theorem weightedBasisMatrix_def {m n : ℕ} (wSqrt z : Fin m → ℂ)
    (P : Fin (n + 1) → Polynomial ℂ) :
    weightedBasisMatrix wSqrt z P = Matrix.of fun i j ↦ wSqrt i * (P j).eval (z i) := by
  unfold weightedBasisMatrix
  rfl

@[simp, grind =]
theorem weightedBasisMatrix_apply {m n : ℕ} (wSqrt z : Fin m → ℂ)
    (P : Fin (n + 1) → Polynomial ℂ) (i : Fin m) (j : Fin (n + 1)) :
    weightedBasisMatrix wSqrt z P i j = wSqrt i * (P j).eval (z i) := by
  unfold weightedBasisMatrix
  rfl

/-- Multiplying `weightedBasisMatrix wSqrt z P` by a coefficient vector `c` evaluates
$\sqrt{\tilde{w}_i} \sum_{j=0}^n c_j P_j(z_i)$ at each node $z_i$. -/
theorem weightedBasisMatrix_mulVec_apply {m n : ℕ} (wSqrt z : Fin m → ℂ)
    (P : Fin (n + 1) → Polynomial ℂ) (c : Fin (n + 1) → ℂ) (i : Fin m) :
    (weightedBasisMatrix wSqrt z P *ᵥ c) i =
      wSqrt i * (∑ j : Fin (n + 1), Polynomial.C (c j) * P j).eval (z i) := by
  simp only [Matrix.mulVec, dotProduct, weightedBasisMatrix_apply, ← Polynomial.coe_evalRingHom,
    map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
    ring

/-- Reduced QR least-squares formula $c = R^{-1} Q^H g$ solves the normal equations
$G^H G c = G^H g$ whenever $G = Q R$ with $Q^H Q = 1$ and $R$ invertible. -/
theorem weightedBasisMatrix_conjTranspose_mulVec_eq_of_qr {m n : ℕ}
    {G Q : Matrix (Fin m) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hQR : G = Q * R) (hQ : Qᴴ * Q = 1) (hR : R * R⁻¹ = 1) (g : Fin m → ℂ) :
    Gᴴ *ᵥ (G *ᵥ (R⁻¹ *ᵥ (Qᴴ *ᵥ g))) = Gᴴ *ᵥ g := by
  have hQ' : Qᴴ * (Q * R) = R := by
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  calc
    Gᴴ *ᵥ (G *ᵥ (R⁻¹ *ᵥ (Qᴴ *ᵥ g)))
      = (Gᴴ * (G * (R⁻¹ * Qᴴ))) *ᵥ g := by
        simp only [Matrix.mulVec_mulVec]
    _ = ((Rᴴ * Qᴴ) * ((Q * R) * (R⁻¹ * Qᴴ))) *ᵥ g := by
        rw [hQR, Matrix.conjTranspose_mul]
    _ = (Rᴴ * ((Qᴴ * (Q * R)) * (R⁻¹ * Qᴴ))) *ᵥ g := by
        simp only [Matrix.mul_assoc]
    _ = (Rᴴ * ((R * R⁻¹) * Qᴴ)) *ᵥ g := by
        rw [hQ', Matrix.mul_assoc R R⁻¹ Qᴴ]
    _ = (Rᴴ * Qᴴ) *ᵥ g := by
        rw [hR, Matrix.one_mul]
    _ = Gᴴ *ᵥ g := by
        rw [hQR, Matrix.conjTranspose_mul]

/-- Euclidean least-squares optimality: for $G = Q R$ with $Q^H Q = 1$ and $R$ invertible,
$c = R^{-1} Q^H g$ uniquely minimizes $\sum_{i=1}^m \|(G x)_i - g_i\|^2$ over all
$x \in \mathbb{C}^{n+1}$. -/
theorem sum_normSq_sub_mulVec_ge_of_qr {m n : ℕ}
    {G Q : Matrix (Fin m) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hQR : G = Q * R) (hQ : Qᴴ * Q = 1) (hR : R * R⁻¹ = 1) (g : Fin m → ℂ)
    (x : Fin (n + 1) → ℂ) :
    ∑ i : Fin m, ‖(G *ᵥ (R⁻¹ *ᵥ (Qᴴ *ᵥ g))) i - g i‖ ^ 2 ≤
      ∑ i : Fin m, ‖(G *ᵥ x) i - g i‖ ^ 2 := by
  let c : Fin (n + 1) → ℂ := R⁻¹ *ᵥ (Qᴴ *ᵥ g)
  let r : Fin m → ℂ := G *ᵥ c - g
  let d : Fin m → ℂ := G *ᵥ (x - c)
  have horth : (∑ i : Fin m, star (d i) * r i) = 0 := by
    have hnorm := weightedBasisMatrix_conjTranspose_mulVec_eq_of_qr hQR hQ hR g
    have hGhr : Gᴴ *ᵥ r = 0 := by
      change Gᴴ *ᵥ (G *ᵥ c - g) = 0
      rw [Matrix.mulVec_sub, hnorm, sub_self]
    have hdot : dotProduct (star (x - c)) (Gᴴ *ᵥ r) = 0 := by
      rw [hGhr, dotProduct_zero]
    have hcalc : dotProduct (star (x - c)) (Gᴴ *ᵥ r) = ∑ i : Fin m, star (d i) * r i := by
      simp only [d, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hcalc.symm.trans hdot
  have hpyth :
      ∑ i : Fin m, ‖d i + r i‖ ^ 2 =
        (∑ i : Fin m, ‖d i‖ ^ 2) + ∑ i : Fin m, ‖r i‖ ^ 2 := by
    have hterm : ∀ i : Fin m,
        ‖d i + r i‖ ^ 2 =
          ‖d i‖ ^ 2 + ‖r i‖ ^ 2 + 2 * (star (d i) * r i).re := fun i ↦ by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_add]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, horth,
      Complex.zero_re, mul_zero, add_zero]
  have hdiff : G *ᵥ x - g = d + r := by
    ext i
    simp only [d, r, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]
    ring
  change ∑ i : Fin m, ‖r i‖ ^ 2 ≤ ∑ i : Fin m, ‖(G *ᵥ x - g) i‖ ^ 2
  rw [hdiff]
  simp only [Pi.add_apply]
  rw [hpyth]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Exact coefficient recovery: if $g = G *ᵥ c^*$ and $G = Q R$ with $Q^H Q = 1$ and $R$
invertible, then $R^{-1} Q^H g = c^*$. -/
theorem qr_leastSquares_eq_of_eq_mulVec {m n : ℕ}
    {G Q : Matrix (Fin m) (Fin (n + 1)) ℂ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hQR : G = Q * R) (hQ : Qᴴ * Q = 1) (hR : R⁻¹ * R = 1) (cStar : Fin (n + 1) → ℂ) :
    R⁻¹ *ᵥ (Qᴴ *ᵥ (G *ᵥ cStar)) = cStar := by
  calc
    R⁻¹ *ᵥ (Qᴴ *ᵥ (G *ᵥ cStar))
      = (R⁻¹ * (Qᴴ * (Q * R))) *ᵥ cStar := by
        rw [hQR]
        simp only [Matrix.mulVec_mulVec]
    _ = (R⁻¹ * R) *ᵥ cStar := by
        rw [← Matrix.mul_assoc Qᴴ Q R, hQ, Matrix.one_mul]
    _ = cStar := by
        rw [hR, Matrix.one_mulVec]

/-! ### Non-adaptive rootfinding on a square domain -/

/-- Filtered eigenvalues of a generalized colleague matrix $C \in \mathbb{C}^{n \times n}$ inside
the $\delta$-extended reference square $\Omega_\delta$, mapped back to the target square
$D = \mathrm{squareDomain}\,z_0\,l$ via $r = l \tilde{r} + z_0$. -/
def filteredColleagueRoots {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (z₀ : ℂ) (l δ : ℝ) : Set ℂ :=
  {r : ℂ | ∃ w ∈ extendedSquareDomain 0 1 δ, r = squareAffine z₀ l w ∧ C.charpoly.IsRoot w}

theorem mem_filteredColleagueRoots_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    {z₀ : ℂ} {l δ : ℝ} {r : ℂ} :
    r ∈ filteredColleagueRoots C z₀ l δ ↔
      ∃ w ∈ extendedSquareDomain 0 1 δ, r = squareAffine z₀ l w ∧ C.charpoly.IsRoot w :=
  Iff.rfl

/-- Characterization of `filteredColleagueRoots` in terms of the approximating polynomial
$p(w) = \sum_{j=0}^n c_j P_j(w)$ when $\{P_j\}_{j=0}^n$ is a three-term polynomial basis and
$c_n \ne 0$. -/
theorem mem_filteredColleagueRoots_iff_of_isThreeTermPolyBasis {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) {c : Fin (n + 1) → ℂ}
    (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) {z₀ : ℂ} {l δ : ℝ} (hl : 0 < l) {r : ℂ} :
    r ∈ filteredColleagueRoots (colleagueMatrix α β c) z₀ l δ ↔
      r ∈ extendedSquareDomain z₀ l δ ∧
        (∑ j : Fin (n + 1), Polynomial.C (c j) * P j).eval ((r - z₀) / (l : ℂ)) = 0 := by
  let p : Polynomial ℂ := ∑ j : Fin (n + 1), Polynomial.C (c j) * P j
  have hchar : (colleagueMatrix α β c).charpoly = Polynomial.C (p.leadingCoeff⁻¹) * p :=
    charpoly_colleagueMatrix hP hc
  have hdeg : p.degree = (n : WithBot ℕ) := (hP.degree_sum_C_mul_eq_iff c).mpr hc
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by simp)
  have hlc_ne : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  constructor
  · rintro ⟨w, hw, rfl, hroot⟩
    refine ⟨(squareAffine_mem_extendedSquareDomain_iff hl).mpr hw, ?_⟩
    have hw_eq : (squareAffine z₀ l w - z₀) / (l : ℂ) = w := by
      rw [squareAffine_apply, add_sub_cancel_right, mul_div_cancel_left₀ _ hl_ne]
    rw [hw_eq]
    rw [Polynomial.IsRoot, hchar, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hroot
    exact hroot.resolve_left hlc_ne
  · rintro ⟨hr, heval⟩
    let w : ℂ := (r - z₀) / (l : ℂ)
    have hr_eq : squareAffine z₀ l w = r := by
      rw [squareAffine_apply]
      dsimp [w]
      rw [mul_div_cancel₀ _ hl_ne, sub_add_cancel]
    have hw : w ∈ extendedSquareDomain 0 1 δ := by
      rw [← squareAffine_mem_extendedSquareDomain_iff hl, hr_eq]
      exact hr
    refine ⟨w, hw, hr_eq.symm, ?_⟩
    rw [Polynomial.IsRoot, hchar, Polynomial.eval_mul, Polynomial.eval_C, heval, mul_zero]

/-- Exact-arithmetic root capture for non-adaptive colleague rootfinding: if $f(l w + z_0)$ equals
$p(w) = \sum_{j=0}^n c_j P_j(w)$ on $\Omega_\delta$ (for instance, when $f$ is a polynomial of
degree $\le n$), then for $\delta > 0$ every root of $f$ in $D = \mathrm{squareDomain}\,z_0\,l$ is
captured in `filteredColleagueRoots`, and every captured point is an exact root of $f$ in
$\mathrm{extendedSquareDomain}\,z_0\,l\,\delta$. -/
theorem mem_filteredColleagueRoots_of_approx_eq {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) {c : Fin (n + 1) → ℂ}
    (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) {z₀ : ℂ} {l δ : ℝ} (hl : 0 < l)
    {f : ℂ → ℂ}
    (happrox : ∀ w ∈ extendedSquareDomain 0 1 δ,
      f (squareAffine z₀ l w) = (∑ j : Fin (n + 1), Polynomial.C (c j) * P j).eval w) :
    (∀ r ∈ extendedSquareDomain z₀ l δ,
      f r = 0 ↔ r ∈ filteredColleagueRoots (colleagueMatrix α β c) z₀ l δ) ∧
    (0 < δ → ∀ r ∈ squareDomain z₀ l, f r = 0 →
      r ∈ filteredColleagueRoots (colleagueMatrix α β c) z₀ l δ) := by
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hiff : ∀ r ∈ extendedSquareDomain z₀ l δ,
      f r = 0 ↔ r ∈ filteredColleagueRoots (colleagueMatrix α β c) z₀ l δ := by
    intro r hr
    let w : ℂ := (r - z₀) / (l : ℂ)
    have hr_eq : squareAffine z₀ l w = r := by
      rw [squareAffine_apply]
      dsimp [w]
      rw [mul_div_cancel₀ _ hl_ne, sub_add_cancel]
    have hw : w ∈ extendedSquareDomain 0 1 δ := by
      rw [← squareAffine_mem_extendedSquareDomain_iff hl, hr_eq]
      exact hr
    rw [mem_filteredColleagueRoots_iff_of_isThreeTermPolyBasis hP hc hl, and_iff_right hr,
      ← hr_eq, happrox w hw, hr_eq]
  refine ⟨hiff, fun hδ r hr hfr ↦
    (hiff r (squareDomain_subset_extendedSquareDomain hl hδ hr)).mp hfr⟩

/-- Maximum-modulus boundary-to-interior error transfer for non-adaptive square rootfinding: if $f$
is continuous on $D = \mathrm{squareDomain}\,z_0\,l$ and complex differentiable on
$\mathrm{interior}\,D$, and the pulled-back polynomial $p(w) = \sum_{j=0}^n c_j P_j(w)$ approximates
$f(l w + z_0)$ within $\epsilon$ on $\mathrm{frontier}\,\mathrm{unitSquare}$, then:
1. $\|f(z) - p((z - z_0)/l)\| \le \epsilon$ for all $z \in D$;
2. every root $r \in D$ of $f$ satisfies $\|p((r - z_0)/l)\| \le \epsilon$;
3. every eigenvalue $\tilde{r} \in \mathrm{unitSquare}$ of `colleagueMatrix α β c` maps to
   $r = l \tilde{r} + z_0 \in D$ with $\|f(r)\| \le \epsilon$. -/
theorem norm_sub_eval_pulledBack_le_of_frontier_le {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) {c : Fin (n + 1) → ℂ}
    (hc : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0) {z₀ : ℂ} {l ε : ℝ} (hl : 0 < l)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (squareDomain z₀ l))
    (hf_diff : DifferentiableOn ℂ f (interior (squareDomain z₀ l)))
    (hbdry : ∀ w ∈ frontier unitSquare,
      ‖f (squareAffine z₀ l w) - (∑ j : Fin (n + 1), Polynomial.C (c j) * P j).eval w‖ ≤ ε) :
    let p : Polynomial ℂ := ∑ j : Fin (n + 1), Polynomial.C (c j) * P j
    (∀ z ∈ squareDomain z₀ l, ‖f z - p.eval ((z - z₀) / (l : ℂ))‖ ≤ ε) ∧
    (∀ r ∈ squareDomain z₀ l, f r = 0 → ‖p.eval ((r - z₀) / (l : ℂ))‖ ≤ ε) ∧
    (∀ w ∈ unitSquare, (colleagueMatrix α β c).charpoly.IsRoot w →
      squareAffine z₀ l w ∈ squareDomain z₀ l ∧ ‖f (squareAffine z₀ l w)‖ ≤ ε) := by
  let p : Polynomial ℂ := ∑ j : Fin (n + 1), Polynomial.C (c j) * P j
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hcomp_unit : IsCompact unitSquare := by
    rw [unitSquare_def]
    exact isCompact_squareDomain 0 1
  have hunit_bound : ∀ w ∈ unitSquare, ‖f (squareAffine z₀ l w) - p.eval w‖ ≤ ε := by
    simpa [Function.comp_apply] using norm_sub_eval_le_of_frontier_le p hcomp_unit
      (continuousOn_comp_squareAffine hl hf_cont)
      (differentiableOn_interior_unitSquare_comp_squareAffine hl hf_diff) hbdry
  have hdom_bound : ∀ z ∈ squareDomain z₀ l, ‖f z - p.eval ((z - z₀) / (l : ℂ))‖ ≤ ε := by
    intro z hz
    let w : ℂ := (z - z₀) / (l : ℂ)
    have hz_eq : squareAffine z₀ l w = z := by
      rw [squareAffine_apply]
      dsimp [w]
      rw [mul_div_cancel₀ _ hl_ne, sub_add_cancel]
    have hw : w ∈ unitSquare := by
      rw [← squareAffine_mem_squareDomain_iff hl, hz_eq]
      exact hz
    have hbw := hunit_bound w hw
    rwa [hz_eq] at hbw
  refine ⟨hdom_bound, ?_, ?_⟩
  · intro r hr hfr
    have h := hdom_bound r hr
    rw [hfr, zero_sub, norm_neg] at h
    exact h
  · intro w hw hroot
    refine ⟨(squareAffine_mem_squareDomain_iff hl).mpr hw, ?_⟩
    have hchar : (colleagueMatrix α β c).charpoly = Polynomial.C (p.leadingCoeff⁻¹) * p :=
      charpoly_colleagueMatrix hP hc
    have hdeg : p.degree = (n : WithBot ℕ) := (hP.degree_sum_C_mul_eq_iff c).mpr hc
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, Polynomial.degree_zero] at hdeg
      exact absurd hdeg (by simp)
    have hp_eval : p.eval w = 0 := by
      rw [Polynomial.IsRoot, hchar, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hroot
      exact hroot.resolve_left (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
    have h := hunit_bound w hw
    rwa [hp_eval, sub_zero] at h

/-! ### Newton refinement and step-size accuracy indicator -/

/-- One Newton refinement step $z \mapsto z - f(z) / f'(z)$. -/
noncomputable def newtonStep (f f' : ℂ → ℂ) (z : ℂ) : ℂ :=
  z - f z / f' z

theorem newtonStep_def (f f' : ℂ → ℂ) (z : ℂ) :
    newtonStep f f' z = z - f z / f' z := by
  unfold newtonStep
  rfl

/-- Step-size accuracy indicator $\eta(\hat{z}) = \|f(\hat{z}) / f'(\hat{z})\|$ measuring the
magnitude of a Newton refinement step at $\hat{z}$. -/
noncomputable def newtonStepError (f f' : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖f z / f' z‖

theorem newtonStepError_def (f f' : ℂ → ℂ) (z : ℂ) :
    newtonStepError f f' z = ‖f z / f' z‖ := by
  unfold newtonStepError
  rfl

@[simp]
theorem norm_newtonStep_sub_self (f f' : ℂ → ℂ) (z : ℂ) :
    ‖newtonStep f f' z - z‖ = newtonStepError f f' z := by
  rw [newtonStep_def, newtonStepError_def, sub_sub_cancel_left, norm_neg]

theorem newtonStep_eq_self_iff {f f' : ℂ → ℂ} {z : ℂ} (hf' : f' z ≠ 0) :
    newtonStep f f' z = z ↔ f z = 0 := by
  rw [newtonStep_def, sub_eq_self, div_eq_zero_iff, or_iff_left hf']

theorem newtonStepError_eq_zero_iff {f f' : ℂ → ℂ} {z : ℂ} (hf' : f' z ≠ 0) :
    newtonStepError f f' z = 0 ↔ f z = 0 := by
  rw [newtonStepError_def, norm_eq_zero, div_eq_zero_iff, or_iff_left hf']

/-! ### Adaptive quadtree subdivision and adaptive root-capture soundness -/

/-- Adaptive four-subsquare quadtree subdivision of a square domain in $\mathbb{C}$. -/
inductive SquareSubdivision where
  | leaf (z₀ : ℂ) (l : ℝ)
  | split (z₀ : ℂ) (l : ℝ) (children : Bool × Bool → SquareSubdivision)

namespace SquareSubdivision

/-- Center of the root square of a `SquareSubdivision`. -/
def rootCenter : SquareSubdivision → ℂ
  | leaf z₀ _ => z₀
  | split z₀ _ _ => z₀

/-- Half-side length of the root square of a `SquareSubdivision`. -/
def rootHalfWidth : SquareSubdivision → ℝ
  | leaf _ l => l
  | split _ l _ => l

/-- Geometric well-formedness of an adaptive quadtree: every node has strictly positive half-width
and each child `(b₁, b₂) : Bool × Bool` of `split z₀ l ch` is rooted at
`subSquareCenter z₀ l (b₁, b₂)` with half-width `l / 2`. -/
def IsValid : SquareSubdivision → Prop
  | leaf _ l => 0 < l
  | split z₀ l ch =>
      0 < l ∧ ∀ q : Bool × Bool,
        (ch q).IsValid ∧ rootCenter (ch q) = subSquareCenter z₀ l q ∧ rootHalfWidth (ch q) = l / 2

/-- List of `(center, halfWidth)` pairs of all accepted leaf squares in a `SquareSubdivision`. -/
def leaves : SquareSubdivision → List (ℂ × ℝ)
  | leaf z₀ l => [(z₀, l)]
  | split _ _ ch =>
      (ch (false, false)).leaves ++ (ch (false, true)).leaves ++
        (ch (true, false)).leaves ++ (ch (true, true)).leaves

/-- Number of accepted leaf squares ($n_{\mathrm{eigs}}$ in the adaptive rootfinder). -/
def leafCount (T : SquareSubdivision) : ℕ :=
  T.leaves.length

/-- Maximum subdivision depth ($n_{\mathrm{levels}}$ in the adaptive rootfinder). -/
def depth : SquareSubdivision → ℕ
  | leaf _ _ => 0
  | split _ _ ch =>
      1 + max (max (ch (false, false)).depth (ch (false, true)).depth)
        (max (ch (true, false)).depth (ch (true, true)).depth)

theorem mem_leaves_iff_split {z₀ : ℂ} {l : ℝ} {ch : Bool × Bool → SquareSubdivision}
    {pair : ℂ × ℝ} :
    pair ∈ (split z₀ l ch).leaves ↔ ∃ q : Bool × Bool, pair ∈ (ch q).leaves := by
  simp only [leaves, List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨(false, false), h⟩
    · exact ⟨(false, true), h⟩
    · exact ⟨(true, false), h⟩
    · exact ⟨(true, true), h⟩
  · rintro ⟨⟨_ | _, _ | _⟩, h⟩ <;> simp [h]

theorem halfWidth_pos_of_mem_leaves {T : SquareSubdivision} (hT : T.IsValid)
    {zᵢ : ℂ} {lᵢ : ℝ} (hmem : (zᵢ, lᵢ) ∈ T.leaves) : 0 < lᵢ := by
  induction T with
  | leaf z₀ l =>
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact hT
  | split z₀ l ch ih =>
    rcases mem_leaves_iff_split.mp hmem with ⟨q, hq⟩
    exact ih q (hT.2 q).1 hq

/-- Exact domain tiling invariant: the union of all leaf squares in a valid adaptive quadtree `T`
equals the root square `squareDomain T.rootCenter T.rootHalfWidth`. -/
theorem iUnion_leaves_eq {T : SquareSubdivision} (hT : T.IsValid) :
    (⋃ pair ∈ T.leaves, squareDomain pair.1 pair.2) =
      squareDomain T.rootCenter T.rootHalfWidth := by
  induction T with
  | leaf z₀ l =>
    simp [leaves, rootCenter, rootHalfWidth]
  | split z₀ l ch ih =>
    ext z
    simp only [Set.mem_iUnion, mem_leaves_iff_split, exists_prop, rootCenter, rootHalfWidth]
    constructor
    · rintro ⟨pair, ⟨q, hq⟩, hz⟩
      have hsub : z ∈ squareDomain (ch q).rootCenter (ch q).rootHalfWidth := by
        rw [← ih q (hT.2 q).1]
        exact Set.mem_iUnion₂.mpr ⟨pair, hq, hz⟩
      rw [(hT.2 q).2.1, (hT.2 q).2.2] at hsub
      exact subSquare_subset_squareDomain z₀ l q hsub
    · intro hz
      rw [squareDomain_eq_iUnion_subSquare z₀ l, Set.mem_iUnion] at hz
      rcases hz with ⟨q, hq⟩
      rw [← (hT.2 q).2.1, ← (hT.2 q).2.2, ← ih q (hT.2 q).1, Set.mem_iUnion₂] at hq
      rcases hq with ⟨pair, hpair, hz'⟩
      exact ⟨pair, ⟨q, hpair⟩, hz'⟩

/-- Exact-arithmetic adaptive root-capture soundness: if `T` is a valid subdivision of
$D = \mathrm{squareDomain}\,T.\mathrm{rootCenter}\,T.\mathrm{rootHalfWidth}$ and on every leaf
$(z_i, l_i) \in T.\mathrm{leaves}$ the leaf expansion $p_i(w) = \sum_{j=0}^n c^{(i)}_j P_j(w)$
($c^{(i)}_n \ne 0$) agrees with $f(l_i w + z_i)$ on $\Omega_\delta$ ($\delta > 0$), then every root
$r \in D$ of $f$ is captured in `filteredColleagueRoots (colleagueMatrix α β (c (zᵢ, lᵢ))) zᵢ lᵢ δ`
for some leaf $(z_i, l_i) \in T.\mathrm{leaves}$. -/
theorem exists_leaf_mem_filteredColleagueRoots_of_approx_eq {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) {T : SquareSubdivision} (hT : T.IsValid)
    {c : ℂ × ℝ → Fin (n + 1) → ℂ}
    (hc : ∀ pair ∈ T.leaves, c pair ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (happrox : ∀ pair ∈ T.leaves, ∀ w ∈ extendedSquareDomain 0 1 δ,
      f (squareAffine pair.1 pair.2 w) =
        (∑ j : Fin (n + 1), Polynomial.C (c pair j) * P j).eval w)
    {r : ℂ} (hr : r ∈ squareDomain T.rootCenter T.rootHalfWidth) (hfr : f r = 0) :
    ∃ pair ∈ T.leaves,
      r ∈ filteredColleagueRoots (colleagueMatrix α β (c pair)) pair.1 pair.2 δ := by
  rw [← iUnion_leaves_eq hT, Set.mem_iUnion₂] at hr
  rcases hr with ⟨pair, hpair, hr_leaf⟩
  have hl : 0 < pair.2 := halfWidth_pos_of_mem_leaves hT hpair
  refine ⟨pair, hpair, ?_⟩
  exact (mem_filteredColleagueRoots_of_approx_eq hP (hc pair hpair) hl
    (happrox pair hpair)).2 hδ r hr_leaf hfr

/-- Approximate adaptive root-capture soundness: if $f$ is continuous on $D$ and differentiable on
$\mathrm{interior}\,D$, and on every leaf $(z_i, l_i) \in T.\mathrm{leaves}$ the boundary residual
$\|f(l_i w + z_i) - p_i(w)\| \le \epsilon$ holds for $w \in \mathrm{frontier}\,\mathrm{unitSquare}$,
then for every root $r \in D$ of $f$ there is a leaf $(z_i, l_i) \in T.\mathrm{leaves}$ containing
$r$ on which $\|p_i((r - z_i)/l_i)\| \le \epsilon$. -/
theorem exists_leaf_residual_le_of_frontier_le {n : ℕ}
    {P : Fin (n + 1) → Polynomial ℂ} {α β : Fin n → ℂ}
    (hP : IsThreeTermPolyBasis P α β) {T : SquareSubdivision} (hT : T.IsValid)
    {c : ℂ × ℝ → Fin (n + 1) → ℂ}
    (hc : ∀ pair ∈ T.leaves, c pair ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    {ε : ℝ} {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (squareDomain T.rootCenter T.rootHalfWidth))
    (hf_diff : DifferentiableOn ℂ f (interior (squareDomain T.rootCenter T.rootHalfWidth)))
    (hbdry : ∀ pair ∈ T.leaves, ∀ w ∈ frontier unitSquare,
      ‖f (squareAffine pair.1 pair.2 w) -
        (∑ j : Fin (n + 1), Polynomial.C (c pair j) * P j).eval w‖ ≤ ε)
    {r : ℂ} (hr : r ∈ squareDomain T.rootCenter T.rootHalfWidth) (hfr : f r = 0) :
    ∃ pair ∈ T.leaves,
      r ∈ squareDomain pair.1 pair.2 ∧
        ‖(∑ j : Fin (n + 1), Polynomial.C (c pair j) * P j).eval
          ((r - pair.1) / (pair.2 : ℂ))‖ ≤ ε := by
  have hunion := iUnion_leaves_eq hT
  have hr' := hr
  rw [← hunion, Set.mem_iUnion₂] at hr'
  rcases hr' with ⟨pair, hpair, hr_leaf⟩
  have hl : 0 < pair.2 := halfWidth_pos_of_mem_leaves hT hpair
  have hsub : squareDomain pair.1 pair.2 ⊆ squareDomain T.rootCenter T.rootHalfWidth := by
    rw [← hunion]
    exact Set.subset_iUnion₂_of_subset pair hpair (Set.Subset.rfl)
  refine ⟨pair, hpair, hr_leaf, ?_⟩
  exact (norm_sub_eval_pulledBack_le_of_frontier_le hP (hc pair hpair) hl
    (hf_cont.mono hsub) (hf_diff.mono (interior_mono hsub)) (hbdry pair hpair)).2.1 r hr_leaf hfr

end SquareSubdivision

end Complex

namespace Polynomial

/-- Section 6 benchmark polynomial $f_{\mathrm{poly}}(z) = (z - 0.5)(z - 0.9)(z + 0.8)(z - 0.7i)
(z + 0.1i)$ of degree $5$ with five simple roots inside `Complex.unitSquare`. -/
noncomputable def benchPolySimple : Polynomial ℂ :=
  (X - C (1 / 2 : ℂ)) * (X - C (9 / 10 : ℂ)) * (X + C (4 / 5 : ℂ)) *
    (X - C ((7 / 10 : ℂ) * Complex.I)) * (X + C ((1 / 10 : ℂ) * Complex.I))

/-- Section 6 benchmark polynomial
$f_{\mathrm{mult}}(z) = (z - 0.5)^5 (z - 0.9)^3 (z + 0.8) (z - 0.7i) (z + 0.1i)^2$ of degree $12$
with roots of multiplicities $5, 3, 1, 1, 2$ inside `Complex.unitSquare`. -/
noncomputable def benchPolyMult : Polynomial ℂ :=
  (X - C (1 / 2 : ℂ)) ^ 5 * (X - C (9 / 10 : ℂ)) ^ 3 * (X + C (4 / 5 : ℂ)) *
    (X - C ((7 / 10 : ℂ) * Complex.I)) * (X + C ((1 / 10 : ℂ) * Complex.I)) ^ 2

theorem monic_benchPolySimple : benchPolySimple.Monic := by
  have hm3 : (X + C (4 / 5 : ℂ)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-(4 / 5 : ℂ))
  have hm5 : (X + C ((1 / 10 : ℂ) * Complex.I)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-((1 / 10 : ℂ) * Complex.I))
  unfold benchPolySimple
  exact ((((monic_X_sub_C _).mul (monic_X_sub_C _)).mul hm3).mul (monic_X_sub_C _)).mul hm5

theorem natDegree_benchPolySimple : benchPolySimple.natDegree = 5 := by
  have hm1 : (X - C (1 / 2 : ℂ)).Monic := monic_X_sub_C _
  have hm2 : (X - C (9 / 10 : ℂ)).Monic := monic_X_sub_C _
  have hm3 : (X + C (4 / 5 : ℂ)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-(4 / 5 : ℂ))
  have hm4 : (X - C ((7 / 10 : ℂ) * Complex.I)).Monic := monic_X_sub_C _
  have hm5 : (X + C ((1 / 10 : ℂ) * Complex.I)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-((1 / 10 : ℂ) * Complex.I))
  unfold benchPolySimple
  rw [Monic.natDegree_mul (((hm1.mul hm2).mul hm3).mul hm4) hm5,
    Monic.natDegree_mul ((hm1.mul hm2).mul hm3) hm4,
    Monic.natDegree_mul (hm1.mul hm2) hm3,
    Monic.natDegree_mul hm1 hm2,
    natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_add_C, natDegree_X_sub_C, natDegree_X_add_C]

theorem monic_benchPolyMult : benchPolyMult.Monic := by
  have hm3 : (X + C (4 / 5 : ℂ)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-(4 / 5 : ℂ))
  have hm5 : (X + C ((1 / 10 : ℂ) * Complex.I)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-((1 / 10 : ℂ) * Complex.I))
  unfold benchPolyMult
  exact (((((monic_X_sub_C _).pow 5).mul ((monic_X_sub_C _).pow 3)).mul hm3).mul
    (monic_X_sub_C _)).mul (hm5.pow 2)

theorem natDegree_benchPolyMult : benchPolyMult.natDegree = 12 := by
  have hm1 : ((X - C (1 / 2 : ℂ)) ^ 5).Monic := (monic_X_sub_C _).pow 5
  have hm2 : ((X - C (9 / 10 : ℂ)) ^ 3).Monic := (monic_X_sub_C _).pow 3
  have hm3 : (X + C (4 / 5 : ℂ)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-(4 / 5 : ℂ))
  have hm4 : (X - C ((7 / 10 : ℂ) * Complex.I)).Monic := monic_X_sub_C _
  have hm5_lin : (X + C ((1 / 10 : ℂ) * Complex.I)).Monic := by
    simpa [sub_eq_add_neg] using monic_X_sub_C (-((1 / 10 : ℂ) * Complex.I))
  have hm5 : ((X + C ((1 / 10 : ℂ) * Complex.I)) ^ 2).Monic := hm5_lin.pow 2
  unfold benchPolyMult
  rw [Monic.natDegree_mul (((hm1.mul hm2).mul hm3).mul hm4) hm5,
    Monic.natDegree_mul ((hm1.mul hm2).mul hm3) hm4,
    Monic.natDegree_mul (hm1.mul hm2) hm3,
    Monic.natDegree_mul hm1 hm2,
    (monic_X_sub_C (1 / 2 : ℂ)).natDegree_pow 5,
    (monic_X_sub_C (9 / 10 : ℂ)).natDegree_pow 3,
    natDegree_X_add_C, natDegree_X_sub_C,
    hm5_lin.natDegree_pow 2, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_add_C]

end Polynomial

namespace Complex

open Polynomial Matrix

/-- End-to-end exact polynomial root-capture witness on `unitSquare` (`δ = 10⁻⁶` as in Section 6):
for any three-term polynomial basis $\{P_j\}_{j=0}^5$ on `unitSquare`, `benchPolySimple` has unique
expansion coefficients $c \in \mathbb{C}^6$ with $c_5 \ne 0$, and all five roots of
`benchPolySimple` lie in `filteredColleagueRoots (colleagueMatrix α β c) 0 1 (1 / 10 ^ 6)`. -/
theorem exists_benchPolySimple_root_capture_witness
    {P : Fin 6 → Polynomial ℂ} {α β : Fin 5 → ℂ} (hP : IsThreeTermPolyBasis P α β) :
    ∃ c : Fin 6 → ℂ,
      c 5 ≠ 0 ∧
      (∑ j : Fin 6, Polynomial.C (c j) * P j) = benchPolySimple ∧
      ∀ z : ℂ, benchPolySimple.IsRoot z →
        z ∈ unitSquare ∧
        z ∈ filteredColleagueRoots (colleagueMatrix α β c) 0 1 ((10 : ℝ)⁻¹ ^ 6) := by
  have hdeg_le : benchPolySimple.degree ≤ 5 := by
    rw [benchPolySimple.degree_eq_natDegree monic_benchPolySimple.ne_zero,
      natDegree_benchPolySimple]
    exact le_rfl
  rcases hP.existsUnique_eq_sum_C_mul hdeg_le with ⟨c, hsum, _⟩
  have hdeg5 : (∑ j : Fin 6, Polynomial.C (c j) * P j).degree = 5 := by
    rw [← hsum, benchPolySimple.degree_eq_natDegree monic_benchPolySimple.ne_zero,
      natDegree_benchPolySimple]
    rfl
  have hc5 : c ⟨5, Nat.lt_succ_self 5⟩ ≠ 0 := (hP.degree_sum_C_mul_eq_iff c).mp hdeg5
  refine ⟨c, hc5, hsum.symm, fun z hz ↦ ?_⟩
  have hz_unit : z ∈ unitSquare := by
    rw [mem_unitSquare_iff]
    simp only [Polynomial.IsRoot, benchPolySimple, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hz
    rcases hz with (((h | h) | h) | h) | h
    · have hz_eq : z = (1 / 2 : ℂ) := sub_eq_zero.mp h
      rw [hz_eq]; constructor <;> norm_num
    · have hz_eq : z = (9 / 10 : ℂ) := sub_eq_zero.mp h
      rw [hz_eq]; constructor <;> norm_num
    · have hz_eq : z = -(4 / 5 : ℂ) := add_eq_zero_iff_eq_neg.mp h
      rw [hz_eq]; constructor <;> norm_num
    · have hz_eq : z = (7 / 10 : ℂ) * Complex.I := sub_eq_zero.mp h
      rw [hz_eq]; constructor <;> norm_num
    · have hz_eq : z = -((1 / 10 : ℂ) * Complex.I) := add_eq_zero_iff_eq_neg.mp h
      rw [hz_eq]; constructor <;> norm_num
  have hz_sq : z ∈ squareDomain 0 1 := by
    rwa [← unitSquare_def]
  have hδ : (0 : ℝ) < (10 : ℝ)⁻¹ ^ 6 := by positivity
  have hcap := (mem_filteredColleagueRoots_of_approx_eq hP hc5 zero_lt_one (δ := (10 : ℝ)⁻¹ ^ 6)
    (f := fun w ↦ benchPolySimple.eval w)
    (fun w _ ↦ by
      rw [squareAffine_apply, Complex.ofReal_one, one_mul, add_zero, ← hsum])).2 hδ z hz_sq hz
  exact ⟨hz_unit, hcap⟩

end Complex

end
