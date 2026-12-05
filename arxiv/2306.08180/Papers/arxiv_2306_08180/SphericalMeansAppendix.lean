module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Papers.arxiv_2306_08180.GeneralizedAbel

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Rotation-Invariant Spherical Means Transform and Inversion (Appendix A)

This module formalizes Appendix A of `arXiv:2306.08180v1`:

1. **Spherical means transform (`\label{sph_means}`, `(A.1)`)**: `sphMeansTransform` on
   `EuclideanSpace ℝ (Fin n)` (`\hat{f}(y)` over spheres passing through the origin with center
   `y / 2` and radius `‖y‖ / 2`).
2. **Spherical harmonic Volterra equation (`\label{fl}`, `(A.2)`)**: `sphMeansHarmonicRHS` for the
   $l$-th radial harmonic component $f_l$ supported in $[a, b]$ ($0 < a < b$, $n \ge 3$), together
   with positivity of the surface-area and Gegenbauer normalization constants and the $[0, s]$ to
   $[a, s]$ truncation identity `sphMeansHarmonicRHS_int_zero_eq`.
3. **Smooth kernel and corrected `(A.3)` reduction**: `sphMeansKernel`, its
   $C^\infty$ regularity `sphMeansKernel_contDiffOn` and `sphMeansKernel_hasSmoothVolterraDerivs`,
   diagonal nonvanishing `sphMeansKernel_diag_ne_zero`, and the exact algebraic reduction
   `sphMeansHarmonic_eq_generalizedAbel`.
4. **Theorem A.1**: `L^2([a, b])` uniqueness
   `sphMeansHarmonic_injective_ae` and `sphMeansHarmonic_injective_of_eqOn` via Corollary 3.4
   (`generalizedAbel_injective_ae_of_smooth`).
5. **Appendix A errata counterexamples**: `appendixA_n2_gegenbauer_zero` ($C_l^0(1) = 0$ for
   $n = 2$, $l \ge 1$) and `appendixA_eqA3_false` (refutation of the printed formula `(A.3)`).

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Appendix A):
  - `(A.1)`: `sphMeansTransform`, `sphMeansTransform_eq_average`.
  - `(A.2)`: `sphMeansHarmonicRHS`, `sphMeansHarmonicRHS_int_zero_eq`.
  - `(A.3)` (`\label{fl_1}`, corrected): `sphMeansKernel`, `sphMeansHarmonic_eq_generalizedAbel`.
  - `Theorem A.1`: `sphMeansHarmonic_injective_ae`,
    `sphMeansHarmonic_injective_of_eqOn`.

## Formalization Notes

* In `arXiv:2306.08180v1`, Appendix A lists $l \in \mathbb{Z}$ and omits the hypothesis $n \ge 3$
  in `(A.2)`–`(A.3)`: for $n = 2$ one has $\gamma = (n - 2)/2 = 0$, so $C_l^0(1) = 0$ for every
  $l \ge 1$ (`appendixA_n2_gegenbauer_zero`), making the denominator in `(A.2)` and $\lambda_n$
  vanish.
* In `arXiv:2306.08180v1`, the printed equation `(A.3)` has two algebraic typos:
  multiplying `(A.2)` requires `s ^ (2 * n - 4)` divided by `2 ^ (n - 2) * λ_n` (not
  `s ^ (n - 1) / λ_n`) and the factor `r ^ (n - 2)` (not `r ^ (α + 1 / 2)`).
  `appendixA_eqA3_false` refutes the printed identity at $n = 3$, $l = 0$, $[a, b] = [1, 2]$,
  $s = 2$, $f_l \equiv 1$, while `sphMeansHarmonic_eq_generalizedAbel` proves the corrected
  reduction.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Spherical means transform `(A.1)` -/

section SphericalMeansTransform

/-- Spherical means transform `(A.1)` over spheres through the origin:
for `y = 2p ω` (`‖ω‖ = 1`),
`f̂(y) = (1 / ω_n) ∫_{ξ ∈ S^{n-1}} f(y / 2 + (‖y‖ / 2) • ξ) dΩ`, where `ω_n = sphereSurfaceArea n`
is the surface area of `S^{n-1} ⊂ ℝ^n`. -/
def sphMeansTransform {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (MvPolynomial.sphereSurfaceArea n)⁻¹ *
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (((1 / 2 : ℝ) • y) + ((‖y‖ / 2) • (ξ : EuclideanSpace ℝ (Fin n))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `sphMeansTransform`. -/
theorem sphMeansTransform_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    sphMeansTransform f = fun y : EuclideanSpace ℝ (Fin n) ↦
      (MvPolynomial.sphereSurfaceArea n)⁻¹ *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (((1 / 2 : ℝ) • y) + ((‖y‖ / 2) • (ξ : EuclideanSpace ℝ (Fin n))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rfl

/-- Evaluation formula for `sphMeansTransform`. -/
@[simp, grind =]
theorem sphMeansTransform_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sphMeansTransform f y =
      (MvPolynomial.sphereSurfaceArea n)⁻¹ *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (((1 / 2 : ℝ) • y) + ((‖y‖ / 2) • (ξ : EuclideanSpace ℝ (Fin n))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rfl

/-- For `1 ≤ n`, `sphMeansTransform f y` equals the unit-sphere average of `f` over the sphere of
center `y / 2` and radius `‖y‖ / 2`, matching `p(ω + ξ)` when `y = (2 * p) • (ω : ℝ^n)` with
`0 ≤ p` and `‖ω‖ = 1`. -/
theorem sphMeansTransform_eq_average {n : ℕ} (hn : 1 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    sphMeansTransform f y =
      ⨍ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (((1 / 2 : ℝ) • y) + ((‖y‖ / 2) • (ξ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [sphMeansTransform_apply, ← MvPolynomial.toSphere_volume_real_univ hn, average_eq,
    smul_eq_mul]

/-- Polar parameterization of `sphMeansTransform` at `y = (2 * p) • (ω : ℝ^n)` (`0 ≤ p`,
`ω ∈ S^{n-1}`): `(1 / ω_n) ∫_{S^{n-1}} f(p • (ω + ξ)) dΩ`. -/
theorem sphMeansTransform_polar {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (ω : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphMeansTransform f ((2 * p) • (ω : EuclideanSpace ℝ (Fin n))) =
      (MvPolynomial.sphereSurfaceArea n)⁻¹ *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f (p • ((ω : EuclideanSpace ℝ (Fin n)) + (ξ : EuclideanSpace ℝ (Fin n))))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hhalf : (1 / 2 : ℝ) • ((2 * p) • (ω : EuclideanSpace ℝ (Fin n))) =
      p • (ω : EuclideanSpace ℝ (Fin n)) := by
    rw [smul_smul]; congr 1; ring
  have hnorm : ‖(2 * p) • (ω : EuclideanSpace ℝ (Fin n))‖ / 2 = p := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere ω, mul_one]; ring
  rw [sphMeansTransform_apply, hhalf, hnorm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [smul_add]

end SphericalMeansTransform

/-! ### 2. Spherical harmonic Volterra operator `(A.2)` -/

section HarmonicVolterra

/-- Right-hand side of equation `(A.2)` in Appendix A for radial harmonic
component `f_l` supported on `[a, b]` (`γ = (n - 2) / 2`):
`(2 / s)^(n - 1) * (ω_{n-1} / (ω_n * C_l^γ(1))) * ∫_{r ∈ [a, s]} C_l^γ(r / s) f_l(r) r^(n - 2)`
`(1 - (r / s)^2)^((n - 3) / 2) dr`. -/
def sphMeansHarmonicRHS (n l : ℕ) (a : ℝ) (f_l : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 / s) ^ (n - 1) *
    (MvPolynomial.sphereSurfaceArea (n - 1) /
      (MvPolynomial.sphereSurfaceArea n *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
    ∫ r in Icc a s,
      (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
        r ^ (n - 2) * (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2)

/-- Definitional unfolding of `sphMeansHarmonicRHS`. -/
theorem sphMeansHarmonicRHS_def (n l : ℕ) (a : ℝ) (f_l : ℝ → ℝ) :
    sphMeansHarmonicRHS n l a f_l = fun s ↦
      (2 / s) ^ (n - 1) *
        (MvPolynomial.sphereSurfaceArea (n - 1) /
          (MvPolynomial.sphereSurfaceArea n *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
        ∫ r in Icc a s,
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
            r ^ (n - 2) * (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rfl

/-- Evaluation formula for `sphMeansHarmonicRHS`. -/
@[simp, grind =]
theorem sphMeansHarmonicRHS_apply (n l : ℕ) (a : ℝ) (f_l : ℝ → ℝ) (s : ℝ) :
    sphMeansHarmonicRHS n l a f_l s =
      (2 / s) ^ (n - 1) *
        (MvPolynomial.sphereSurfaceArea (n - 1) /
          (MvPolynomial.sphereSurfaceArea n *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
        ∫ r in Icc a s,
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
            r ^ (n - 2) * (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rfl

private lemma half_sub_two_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma sphMeansPrefactorConst_pos {n : ℕ} (hn : 3 ≤ n) (l : ℕ) :
    0 < MvPolynomial.sphereSurfaceArea (n - 1) /
      (MvPolynomial.sphereSurfaceArea n *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1) :=
  div_pos (MvPolynomial.sphereSurfaceArea_pos (by omega))
    (mul_pos (MvPolynomial.sphereSurfaceArea_pos (by omega))
      (Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) l))

/-- When `f_l` vanishes on `[0, a)` (`0 ≤ a ≤ s`), integrating from `0` to `s` in `(A.2)` agrees
with `sphMeansHarmonicRHS n l a f_l s` over `[a, s]`. -/
theorem sphMeansHarmonicRHS_int_zero_eq (n l : ℕ) {a s : ℝ} (ha0 : 0 ≤ a) (has : a ≤ s)
    {f_l : ℝ → ℝ} (hsupp : ∀ r ∈ Ico 0 a, f_l r = 0) :
    (2 / s) ^ (n - 1) *
        (MvPolynomial.sphereSurfaceArea (n - 1) /
          (MvPolynomial.sphereSurfaceArea n *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
        ∫ r in Icc 0 s,
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
            r ^ (n - 2) * (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2) =
      sphMeansHarmonicRHS n l a f_l s := by
  rw [sphMeansHarmonicRHS_apply]
  congr 1
  let g : ℝ → ℝ := fun r ↦
    (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
      r ^ (n - 2) * (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2)
  change ∫ r in Icc 0 s, g r = ∫ r in Icc a s, g r
  have hunion : Icc (0 : ℝ) s = Ico 0 a ∪ Icc a s := by
    ext r; simp only [mem_Icc, mem_union, mem_Ico]; constructor
    · rintro ⟨hr0, hrs⟩
      rcases lt_or_ge r a with hra | har
      · exact Or.inl ⟨hr0, hra⟩
      · exact Or.inr ⟨har, hrs⟩
    · rintro (⟨hr0, hra⟩ | ⟨har, hrs⟩)
      · exact ⟨hr0, hra.le.trans has⟩
      · exact ⟨ha0.trans har, hrs⟩
  have hdisj : Disjoint (Ico (0 : ℝ) a) (Icc a s) :=
    Set.disjoint_left.mpr fun r hr1 hr2 ↦ not_le_of_gt hr1.2 hr2.1
  have hzero_on : ∀ r ∈ Ico (0 : ℝ) a, g r = 0 := fun r hr ↦ by
    simp only [g, hsupp r hr, mul_zero, zero_mul]
  have hIco_zero : ∫ r in Ico (0 : ℝ) a, g r = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_on
  by_cases hIcc : IntegrableOn g (Icc a s) volume
  · have hIco_int : IntegrableOn g (Ico (0 : ℝ) a) volume :=
      (integrableOn_zero.congr_fun (fun r hr ↦ (hzero_on r hr).symm) measurableSet_Ico)
    rw [hunion, setIntegral_union hdisj measurableSet_Icc hIco_int hIcc, hIco_zero, zero_add]
  · have hnot : ¬ IntegrableOn g (Icc (0 : ℝ) s) volume := fun hfull ↦
      hIcc (hfull.mono_set (Icc_subset_Icc_left ha0))
    rw [integral_undef hnot, integral_undef hIcc]

end HarmonicVolterra

/-! ### 3. Smooth kernel `K_l`, regularity, diagonal nonvanishing, and corrected `(A.3)` -/

section CorrectedAbelReduction

/-- Corrected Volterra kernel `K_l(s, r) = r^(n - 2) * (s + r)^((n - 3) / 2) * C_l^γ(r / s)` for
Appendix A, where `γ = (n - 2) / 2`. -/
def sphMeansKernel (n l : ℕ) (q : ℝ × ℝ) : ℝ :=
  q.2 ^ (n - 2) * (q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
    (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (q.2 / q.1)

/-- Definitional unfolding of `sphMeansKernel`. -/
theorem sphMeansKernel_def (n l : ℕ) :
    sphMeansKernel n l = fun q : ℝ × ℝ ↦
      q.2 ^ (n - 2) * (q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (q.2 / q.1) := by
  rfl

/-- Evaluation formula for `sphMeansKernel`. -/
@[simp, grind =]
theorem sphMeansKernel_apply (n l : ℕ) (q : ℝ × ℝ) :
    sphMeansKernel n l q =
      q.2 ^ (n - 2) * (q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (q.2 / q.1) := by
  rfl

private lemma isOpen_posHalfProd (a : ℝ) :
    IsOpen {q : ℝ × ℝ | a / 2 < q.1 ∧ a / 2 < q.2} :=
  (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)

private lemma volterraTriangle_subset_posHalfProd {a b : ℝ} (ha : 0 < a) :
    volterraTriangle 0 a b ⊆ {q : ℝ × ℝ | a / 2 < q.1 ∧ a / 2 < q.2} := by
  rintro ⟨p, r⟩ hq
  have hpω := volterraTriangle_subset_Icc_prod (Or.inl rfl) a b hq
  exact ⟨by linarith [hpω.1.1], by linarith [hpω.2.1]⟩

/-- `sphMeansKernel n l` is `C^∞` on the open quadrant neighborhood
`{q | a / 2 < q.1 ∧ a / 2 < q.2}` of `volterraTriangle 0 a b` whenever `0 < a`. -/
theorem sphMeansKernel_contDiffOn (n l : ℕ) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ⊤ (sphMeansKernel n l) {q : ℝ × ℝ | a / 2 < q.1 ∧ a / 2 < q.2} := by
  let U := {q : ℝ × ℝ | a / 2 < q.1 ∧ a / 2 < q.2}
  have h1 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.2 ^ (n - 2)) U :=
    (contDiff_snd.pow (n - 2)).contDiffOn
  have h2 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ (((n : ℝ) - 3) / 2)) U :=
    (contDiff_fst.add contDiff_snd).contDiffOn.rpow_const_of_ne fun q hq ↦
      (by linarith [hq.1, hq.2] : q.1 + q.2 ≠ 0)
  have hdiv : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ q.2 / q.1) U :=
    contDiff_snd.contDiffOn.div contDiff_fst.contDiffOn fun q hq ↦
      (by linarith [hq.1] : q.1 ≠ 0)
  have h3 : ContDiffOn ℝ ⊤
      (fun q : ℝ × ℝ ↦ (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (q.2 / q.1)) U :=
    (Polynomial.contDiff_eval (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l)
      ⊤).comp_contDiffOn hdiv
  rw [sphMeansKernel_def]
  exact (h1.mul h2).mul h3

private lemma hasSmoothVolterraDerivs_of_contDiffOn_open_zero {a b : ℝ} (m : ℕ)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hTU : volterraTriangle 0 a b ⊆ U)
    {K : ℝ × ℝ → ℝ} (hK : ContDiffOn ℝ ⊤ K U) :
    HasSmoothVolterraDerivs 0 a b m K := by
  let D : ℕ → ℝ × ℝ → ℝ := Nat.rec K (fun _ f q ↦ fderiv ℝ f q (1, 0))
  have hD_smooth : ∀ i : ℕ, ContDiffOn ℝ ⊤ (D i) U := by
    intro i
    induction i with
    | zero => exact hK
    | succ i ih =>
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (ih.fderiv_of_isOpen hU_open le_top)
  refine HasSmoothVolterraDerivs.of_hasDerivWithinAt_seq (Or.inl rfl) D (fun _ ↦ rfl)
    (fun i _ ↦ (hD_smooth i).continuousOn.mono hTU) fun i _ p ω hpω ↦ ?_
  have hmem : (p, ω) ∈ U := hTU (mem_volterraOffDiag.mp hpω).1
  have hfdiff : DifferentiableAt ℝ (D i) (p, ω) :=
    ((hD_smooth i).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hmem)
  have hpair : HasDerivAt (fun r : ℝ ↦ (r, ω)) ((1 : ℝ), (0 : ℝ)) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p ω)
  exact (hfdiff.hasFDerivAt.comp_hasDerivAt p hpair).hasDerivWithinAt

/-- `sphMeansKernel n l` satisfies `HasSmoothVolterraDerivs 0 a b m` for every order `m : ℕ`
whenever `0 < a`. -/
theorem sphMeansKernel_hasSmoothVolterraDerivs (n l : ℕ) {a b : ℝ} (ha : 0 < a) (m : ℕ) :
    HasSmoothVolterraDerivs 0 a b m (sphMeansKernel n l) :=
  hasSmoothVolterraDerivs_of_contDiffOn_open_zero m (isOpen_posHalfProd a)
    (volterraTriangle_subset_posHalfProd ha) (sphMeansKernel_contDiffOn n l ha)

/-- Diagonal evaluation of `sphMeansKernel n l` for `s ≠ 0`. -/
theorem sphMeansKernel_diag (n l : ℕ) {s : ℝ} (hs : s ≠ 0) :
    sphMeansKernel n l (s, s) =
      s ^ (n - 2) * (2 * s) ^ (((n : ℝ) - 3) / 2) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1 := by
  simp [sphMeansKernel_apply, div_self hs, two_mul]

/-- Diagonal nonvanishing of `sphMeansKernel n l` on `[a, b]` for `3 ≤ n` and `0 < a`. -/
theorem sphMeansKernel_diag_ne_zero {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {a b s : ℝ} (ha : 0 < a)
    (hs : s ∈ Icc a b) : sphMeansKernel n l (s, s) ≠ 0 := by
  have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
  rw [sphMeansKernel_diag n l hs_pos.ne']
  have h1 : s ^ (n - 2) ≠ 0 := pow_ne_zero _ hs_pos.ne'
  have h2 : (2 * s) ^ (((n : ℝ) - 3) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith) _).ne'
  have h3 : (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1 ≠ 0 :=
    (Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) l).ne'
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- **Corrected `(A.3)`**: for `3 ≤ n`, `l : ℕ`, `0 < a`, and `s ∈ [a, b]`,
multiplying `sphMeansHarmonicRHS n l a f_l s` by
`s ^ (2 * n - 4) / (2 ^ (n - 1) * (ω_{n-1} / (ω_n * C_l^γ(1))))` yields the exact generalized
Abel operator of order `α = (n - 3) / 2` with smooth kernel `sphMeansKernel n l`. -/
theorem sphMeansHarmonic_eq_generalizedAbel {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {a b s : ℝ}
    (ha : 0 < a) (hs : s ∈ Icc a b) (f_l : ℝ → ℝ) :
    (s ^ (2 * n - 4) / (2 ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
        (MvPolynomial.sphereSurfaceArea n *
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)))) *
        sphMeansHarmonicRHS n l a f_l s =
      generalizedAbelOperator 0 a b (((n : ℝ) - 3) / 2) (sphMeansKernel n l) f_l s := by
  have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
  have hconst_ne : MvPolynomial.sphereSurfaceArea (n - 1) /
      (MvPolynomial.sphereSurfaceArea n *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1) ≠ 0 :=
    (sphMeansPrefactorConst_pos hn l).ne'
  have h2n_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [sphMeansHarmonicRHS_apply, generalizedAbelOperator_apply, volterraSlice_zero,
    ← mul_assoc, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
  have hsr_nn : 0 ≤ s - r := sub_nonneg.mpr hr.2
  have hsr_sum_pos : 0 < s + r := add_pos hs_pos hr_pos
  have h1sub_eq : 1 - (r / s) ^ 2 = ((s - r) * (s + r)) / s ^ 2 := by
    field_simp [hs_ne]; ring
  have hrpow_eq : (1 - (r / s) ^ 2) ^ (((n : ℝ) - 3) / 2) =
      (s - r) ^ (((n : ℝ) - 3) / 2) * (s + r) ^ (((n : ℝ) - 3) / 2) *
        s ^ (-((n : ℝ) - 3)) := by
    rw [h1sub_eq, Real.div_rpow (mul_nonneg hsr_nn hsr_sum_pos.le) (sq_nonneg s),
      Real.mul_rpow hsr_nn hsr_sum_pos.le,
      show (s ^ 2) ^ (((n : ℝ) - 3) / 2) = s ^ ((n : ℝ) - 3) by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]; congr 1; ring,
      div_eq_mul_inv, Real.rpow_neg hs_pos.le]
  have hpre_eq : (s ^ (2 * n - 4) / (2 ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
        (MvPolynomial.sphereSurfaceArea n *
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)))) *
      (2 / s) ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
        (MvPolynomial.sphereSurfaceArea n *
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
      s ^ (-((n : ℝ) - 3)) = 1 := by
    have hs_rpow : s ^ (-((n : ℝ) - 3)) = (s ^ (n - 3))⁻¹ := by
      have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := Nat.cast_sub hn
      rw [Real.rpow_neg hs_pos.le, ← hcast, Real.rpow_natCast]
    have hexp : s ^ (2 * n - 4) = s ^ (n - 1) * s ^ (n - 3) := by
      rw [← pow_add]; congr 1; omega
    have ha1 : MvPolynomial.sphereSurfaceArea (n - 1) ≠ 0 :=
      (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
    have ha2 : MvPolynomial.sphereSurfaceArea n ≠ 0 :=
      (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
    have hcg : (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1 ≠ 0 :=
      (Polynomial.eval_one_gegenbauerPoly_pos (half_sub_two_pos hn) l).ne'
    rw [div_pow, hs_rpow, hexp]
    field_simp [hs_ne, hconst_ne, h2n_ne, ha1, ha2, hcg,
      pow_ne_zero (n - 1) hs_ne, pow_ne_zero (n - 3) hs_ne]
  rw [hrpow_eq, sphMeansKernel_apply]
  dsimp only
  simp only [pow_zero, one_mul]
  calc (s ^ (2 * n - 4) / (2 ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
          (MvPolynomial.sphereSurfaceArea n *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)))) *
        (2 / s) ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
          (MvPolynomial.sphereSurfaceArea n *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
        ((Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s) * f_l r *
          r ^ (n - 2) *
          ((s - r) ^ (((n : ℝ) - 3) / 2) * (s + r) ^ (((n : ℝ) - 3) / 2) *
            s ^ (-((n : ℝ) - 3))))
      = ((s ^ (2 * n - 4) / (2 ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
            (MvPolynomial.sphereSurfaceArea n *
              (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)))) *
          (2 / s) ^ (n - 1) * (MvPolynomial.sphereSurfaceArea (n - 1) /
            (MvPolynomial.sphereSurfaceArea n *
              (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)) *
          s ^ (-((n : ℝ) - 3))) *
        ((s - r) ^ (((n : ℝ) - 3) / 2) *
          (r ^ (n - 2) * (s + r) ^ (((n : ℝ) - 3) / 2) *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s)) * f_l r) := by ring
    _ = (s - r) ^ (((n : ℝ) - 3) / 2) *
          (r ^ (n - 2) * (s + r) ^ (((n : ℝ) - 3) / 2) *
            (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (r / s)) * f_l r := by
        rw [hpre_eq, one_mul]

end CorrectedAbelReduction

/-! ### 4. Theorem A.1: $L^2([a, b])$ uniqueness -/

section InversionTheorem

private lemma sphMeansOrder_spec {n : ℕ} (hn : 3 ≤ n) :
    ∃ (m : ℕ) (β : ℝ), 0 ≤ β ∧ β < 1 ∧ ((n : ℝ) - 3) / 2 = (m : ℝ) - β := by
  by_cases he : Even n
  · obtain ⟨k, hk⟩ := he
    have hk2 : 2 ≤ k := by omega
    refine ⟨k - 1, 1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ k), show n = 2 * k by omega]
    push_cast; ring
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
    have hk1 : 1 ≤ k := by omega
    refine ⟨k - 1, 0, le_rfl, zero_lt_one, ?_⟩
    rw [Nat.cast_sub hk1, hk]
    push_cast; ring

/-- **Theorem A.1 (`\label{sph_inv_thm}`, a.e. uniqueness)**: for `3 ≤ n`, `l : ℕ`, `0 < a ≤ b`,
and `f₁, f₂ ∈ L^2([a, b])`, if `sphMeansHarmonicRHS n l a f₁` and `sphMeansHarmonicRHS n l a f₂`
agree almost everywhere on `[a, b]`, then `f₁ =ᵐ[Icc a b] f₂`. -/
theorem sphMeansHarmonic_injective_ae {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : sphMeansHarmonicRHS n l a f₁ =ᵐ[volume.restrict (Icc a b)]
      sphMeansHarmonicRHS n l a f₂) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ := by
  obtain ⟨m, β, hβ0, hβ1, hα⟩ := sphMeansOrder_spec hn
  have hK := sphMeansKernel_hasSmoothVolterraDerivs n l ha (a := a) (b := b) m
  have habel_eq : generalizedAbelOperator 0 a b ((m : ℝ) - β) (sphMeansKernel n l) f₁ =ᵐ[
      volume.restrict (Icc a b)]
      generalizedAbelOperator 0 a b ((m : ℝ) - β) (sphMeansKernel n l) f₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq] with s hs hs_eq
    rw [← hα, ← sphMeansHarmonic_eq_generalizedAbel hn l ha hs f₁,
      ← sphMeansHarmonic_eq_generalizedAbel hn l ha hs f₂, hs_eq]
  exact generalizedAbel_injective_ae_of_smooth (Or.inl rfl) hab hβ0 hβ1 hK
    (fun s hs ↦ sphMeansKernel_diag_ne_zero hn l ha hs) hf₁ hf₂ habel_eq

/-- **Theorem A.1 (`\label{sph_inv_thm}`, pointwise-on-`[a, b]` uniqueness)**: if
`sphMeansHarmonicRHS n l a f₁` and `sphMeansHarmonicRHS n l a f₂` agree pointwise on `Icc a b`
(`3 ≤ n`, `0 < a ≤ b`, `f₁, f₂ ∈ L^2([a, b])`), then `f₁ =ᵐ[Icc a b] f₂`. -/
theorem sphMeansHarmonic_injective_of_eqOn {n : ℕ} (hn : 3 ≤ n) (l : ℕ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ} (hf₁ : MemLp f₁ 2 (volume.restrict (Icc a b)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc a b)))
    (heq : EqOn (sphMeansHarmonicRHS n l a f₁) (sphMeansHarmonicRHS n l a f₂) (Icc a b)) :
    f₁ =ᵐ[volume.restrict (Icc a b)] f₂ :=
  sphMeansHarmonic_injective_ae hn l ha hab hf₁ hf₂ ((ae_restrict_mem measurableSet_Icc).mono heq)

end InversionTheorem

/-! ### 5. Appendix A errata counterexamples -/

section AppendixAErrata

/-- **Erratum 1 (`n = 2`, `l ≥ 1`)**: when `n = 2`, the Gegenbauer index in `(A.2)`–`(A.3)` is
`γ = (2 - 2) / 2 = 0`, so `C_l^0(1) = 0` for every `l ≥ 1`, making the denominator in `(A.2)` and
`λ_n` vanish. -/
theorem appendixA_n2_gegenbauer_zero :
    ∀ l : ℕ, 1 ≤ l →
      (Polynomial.gegenbauerPoly ℝ (((2 : ℝ) - 2) / 2) l).eval 1 = 0 := by
  intro l hl
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨k, rfl⟩
  rw [show ((2 : ℝ) - 2) / 2 = 0 by norm_num, Polynomial.gegenbauerPoly_zero_param_succ ℝ k,
    Polynomial.eval_zero]

/-- **Erratum 2 (printed equation `(A.3)` `\label{fl_1}`)**: at `n = 3`, `l = 0`,
`[a, b] = [1, 2]`, `s = 2`, and `f_l ≡ 1`, the printed left-hand side
`(s ^ (n - 1) / λ_n) * sphMeansHarmonicRHS` evaluates to `3`, whereas the printed right-hand side
with kernel `r ^ (α + 1 / 2) * (s + r) ^ α * C_l^γ(r / s)` equals
`∫ r in Icc 1 2, r ^ (1 / 2) < 3`. -/
theorem appendixA_eqA3_false :
    let n : ℕ := 3
    let l : ℕ := 0
    let a : ℝ := 1
    let b : ℝ := 2
    let s : ℝ := 2
    let f_l : ℝ → ℝ := fun _ ↦ 1
    let lam_n : ℝ :=
      2 * MvPolynomial.sphereSurfaceArea (n - 1) /
        (MvPolynomial.sphereSurfaceArea n *
          (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval 1)
    let printedKernel : ℝ × ℝ → ℝ := fun q ↦
      q.2 ^ ((((n : ℝ) - 3) / 2) + 1 / 2) * (q.1 + q.2) ^ (((n : ℝ) - 3) / 2) *
        (Polynomial.gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) l).eval (q.2 / q.1)
    (s ^ (n - 1) / lam_n) * sphMeansHarmonicRHS n l a f_l s ≠
      generalizedAbelOperator 0 a b (((n : ℝ) - 3) / 2) printedKernel f_l s := by
  intro n l a b s f_l lam_n printedKernel
  have hlhs : (s ^ (n - 1) / lam_n) * sphMeansHarmonicRHS n l a f_l s = 3 := by
    have hcorr := sphMeansHarmonic_eq_generalizedAbel (by norm_num : 3 ≤ 3) 0
      (by norm_num : (0 : ℝ) < 1) ⟨(by norm_num : (1 : ℝ) ≤ 2), le_rfl⟩ f_l
    have hrhs : generalizedAbelOperator 0 1 2 ((((3 : ℕ) : ℝ) - 3) / 2)
        (sphMeansKernel 3 0) f_l 2 = (3 / 2 : ℝ) := by
      simp only [generalizedAbelOperator_apply, volterraSlice_zero, pow_zero, one_mul, mul_one,
        sphMeansKernel_apply, Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, f_l]
      have hfn : EqOn (fun x : ℝ ↦ (2 - x) ^ ((((3 : ℕ) : ℝ) - 3) / 2) *
          (x ^ (3 - 2) * (2 + x) ^ ((((3 : ℕ) : ℝ) - 3) / 2))) (fun x : ℝ ↦ x) (Icc 1 2) := by
        intro x _
        norm_num
      rw [setIntegral_congr_fun measurableSet_Icc hfn, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), integral_id]
      norm_num
    rw [hrhs] at hcorr
    have hsph : sphMeansHarmonicRHS 3 0 1 f_l 2 =
        (3 / 2 : ℝ) * (MvPolynomial.sphereSurfaceArea 2 / MvPolynomial.sphereSurfaceArea 3) := by
      have h2 : MvPolynomial.sphereSurfaceArea 2 ≠ 0 :=
        (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
      have h3 : MvPolynomial.sphereSurfaceArea 3 ≠ 0 :=
        (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
      simp only [Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, mul_one,
        show (2 * (3 : ℕ) - 4) = 2 by rfl] at hcorr
      field_simp [h2, h3] at hcorr ⊢
      linarith
    dsimp only [n, l, s, lam_n]
    rw [hsph]
    simp only [Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, mul_one]
    have h2 : MvPolynomial.sphereSurfaceArea 2 ≠ 0 :=
      (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
    have h3 : MvPolynomial.sphereSurfaceArea 3 ≠ 0 :=
      (MvPolynomial.sphereSurfaceArea_pos (by omega)).ne'
    field_simp [h2, h3]
  have hrhs_lt :
      generalizedAbelOperator 0 a b (((n : ℝ) - 3) / 2) printedKernel f_l s ≤ Real.sqrt 2 := by
    have heq_int : generalizedAbelOperator 0 a b (((n : ℝ) - 3) / 2) printedKernel f_l s =
        ∫ r in Icc (1 : ℝ) 2, r ^ (1 / 2 : ℝ) := by
      simp only [generalizedAbelOperator_apply, volterraSlice_zero, printedKernel, n, l, a, b, s,
        f_l]
      refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
      norm_num [Polynomial.gegenbauerPoly_zero]
    rw [heq_int]
    have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (Icc 1 2) volume :=
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (by
        have hr1 : (1 : ℝ) ≤ r := hr.1
        change r ≠ 0
        linarith)).integrableOn_Icc
    have hint2 : IntegrableOn (fun _ : ℝ ↦ Real.sqrt 2) (Icc 1 2) volume :=
      continuousOn_const.integrableOn_Icc
    have hle : ∫ r in Icc (1 : ℝ) 2, r ^ (1 / 2 : ℝ) ≤ ∫ _ in Icc (1 : ℝ) 2, Real.sqrt 2 := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_Icc fun r hr ↦ ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by linarith [hr.1]) hr.2 (by norm_num)
    have hconst : ∫ _ in Icc (1 : ℝ) 2, Real.sqrt 2 = Real.sqrt 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    exact hle.trans_eq hconst
  have hsqrt_lt : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end AppendixAErrata

end Papers.arxiv_2306_08180

end
end
