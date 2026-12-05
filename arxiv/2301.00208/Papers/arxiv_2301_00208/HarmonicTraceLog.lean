module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Mathieu, Francois Schulz,
   "Invertibility preserving mappings onto finite $C^*$-algebras", arXiv:2301.00208,
   https://arxiv.org/abs/2301.00208v1, DOI: https://doi.org/10.4064/sm230101-27-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Harmonic Trace-Logarithm, Entire Primitives, and Borel–Carathéodory Linear Rigidity

This module develops under standard Lean axioms the analytic tracial-logarithm and complex
function-theory core underlying Martin Mathieu and Francois Schulz's proof that surjective unital
invertibility-preserving linear mappings onto finite $C^*$-algebras are Jordan homomorphisms.

Given a unital $C^*$-algebra $A$ and a tracial state $\tau : A \to \mathbb{C}$, we construct the
continuous-functional-calculus modulus $|a| = \sqrt{a^* a}$, its real operator logarithm
$\log |a|$, and the real-valued trace-logarithm $g_\tau(a) = \mathrm{Re}\,\tau(\log |a|)$. We
establish:
* the Mercator power-series expansion of $\mathrm{cfc}(\log, p)$ and $\tau(\mathrm{cfc}(\log, p))$
  on the open unit ball $\|1 - p\| < 1$ for self-adjoint elements $p \in A$;
* Aupetit's tracial conjugation identity
  $\tau(\log(e^{x^*} H e^x)) = \tau(\log H) + 2\,\mathrm{Re}\,\tau(x)$ for positive invertible
  $H \in A$ and arbitrary $x \in A$, together with the multiplicative identity
  $\tau(\log |u e^x|) = \tau(\log |u|) + \mathrm{Re}\,\tau(x)$ for invertible $u \in A$;
* harmonicity of $\lambda \mapsto \tau(\log |g(\lambda)|)$ for entire $G(A)$-valued mappings
  $g : \mathbb{C} \to A$, together with global entire one-variable and separately entire
  two-variable holomorphic primitives having prescribed real part $\tau(\log |g|)$;
* Borel–Carathéodory linear-real-part rigidity: every entire function
  $F : \mathbb{C} \to \mathbb{C}$ satisfying $\mathrm{Re}\,F(z) \le C_0 + C_1 \|z\|$ is affine,
  $F(z) = F(0) + F'(0) z$.

## Main declarations

* `Papers.arxiv_2301_00208.cstarAbs`, `Papers.arxiv_2301_00208.cstarLogAbs`,
  `Papers.arxiv_2301_00208.traceLogAbs`: operator modulus $|a|$, operator logarithm $\log |a|$,
  and real tracial logarithm $\mathrm{Re}\,\tau(\log |a|)$, with self-adjointness, positivity,
  norm, invertibility, exponential-inverse, and square-doubling identities.
* `Papers.arxiv_2301_00208.cfc_log_eq_neg_tsum_one_sub_pow`,
  `Papers.arxiv_2301_00208.map_cfc_log_eq_neg_tsum`: Mercator series expansions of
  $\mathrm{cfc}(\log, p)$ and $\tau(\mathrm{cfc}(\log, p))$ for self-adjoint $p$ with
  $\|1 - p\| < 1$.
* `Papers.arxiv_2301_00208.trace_cfc_log_exp_conj`,
  `Papers.arxiv_2301_00208.trace_cstarLogAbs_mul_exp`,
  `Papers.arxiv_2301_00208.traceLogAbs_mul_exp`: tracial logarithm identities under exponential
  conjugation and right multiplication by $e^x$.
* `Papers.arxiv_2301_00208.harmonicAt_traceLogAbs_comp`,
  `Papers.arxiv_2301_00208.harmonicAt_traceLogAbs_of_isFaithful`,
  `Papers.arxiv_2301_00208.exists_entire_re_eq_traceLogAbs`,
  `Papers.arxiv_2301_00208.exists_separately_entire_re_eq_traceLogAbs`: harmonicity of
  $\lambda \mapsto \tau(\log |g(\lambda)|)$ and existence of global 1D entire and 2D separately
  entire primitives.
* `Papers.arxiv_2301_00208.entire_eq_affine_of_re_le_linear`: affine rigidity of entire functions
  on $\mathbb{C}$ with at-most-linearly growing real part.

## Source correspondence

* `main.tex` (`arXiv:2301.00208`):
  - §2 Lemma 2.1 (, lines 132–139) and `[Aup98, Théorème 1.11]`:
    `trace_cfc_log_exp_conj`, `traceLogAbs_mul_exp`, `harmonicAt_traceLogAbs_comp`,
    `harmonicAt_traceLogAbs_of_isFaithful`.
  - §2 lines 161–166 (entire / separately entire primitive $h(\lambda, \mu)$ with
    $\mathrm{Re}\,h = g_\tau$): `exists_entire_re_eq_traceLogAbs`,
    `exists_separately_entire_re_eq_traceLogAbs_of_continuous`,
    `exists_separately_entire_re_eq_traceLogAbs`.
  - §2 Lemma 2.3 (, eq. (2.2), lines 174–180) and §3 Proof of Lemma 2.3
    (eqs. (3.1)–(3.2), lines 212–223): `two_smul_cstarLogAbs`, `ofReal_two_mul_traceLogAbs`,
    `cfc_log_eq_neg_tsum_one_sub_pow`, `map_cfc_log_eq_neg_tsum`.
  - §3 Proof of Lemma 2.4 (, line 235, `[Aup96, Lemma 3.2]`):
    `entire_eq_affine_of_re_le_linear`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Metric MeasureTheory Set Topology
open scoped ComplexOrder MatrixOrder Real

namespace Papers.arxiv_2301_00208

/-! ### $C^*$-modulus, $C^*$-logarithm, and real tracial logarithm -/

section CStarModulusAndLog

variable {A : Type*} [CStarAlgebra A]

/-- The $C^*$-algebraic modulus $|a| = \sqrt{a^* a}$, defined via the real continuous functional
calculus on the positive element $a^* a$. -/
noncomputable def cstarAbs (a : A) : A :=
  cfc Real.sqrt (star a * a)

/-- Definitional unfolding of `cstarAbs`. -/
lemma cstarAbs_def (a : A) :
    cstarAbs a = cfc Real.sqrt (star a * a) := rfl

/-- Identification of `cstarAbs` with `CFC.abs`. -/
lemma cstarAbs_eq_cfcAbs [PartialOrder A] [StarOrderedRing A] (a : A) :
    cstarAbs a = CFC.abs a := by
  rw [cstarAbs, CFC.abs, CFC.sqrt_eq_real_sqrt (star a * a) (star_mul_self_nonneg a), cfcₙ_eq_cfc]

/-- The $C^*$-modulus of $0$ is $0$. -/
@[simp, grind =]
lemma cstarAbs_zero [PartialOrder A] [StarOrderedRing A] : cstarAbs (0 : A) = 0 := by
  simp [cstarAbs_eq_cfcAbs]

/-- The $C^*$-modulus of $1$ is $1$. -/
@[simp, grind =]
lemma cstarAbs_one [PartialOrder A] [StarOrderedRing A] : cstarAbs (1 : A) = 1 := by
  rw [cstarAbs_eq_cfcAbs, CFC.abs_one]

/-- Every $C^*$-modulus $|a|$ is positive ($0 \le |a|$). -/
lemma cstarAbs_nonneg [PartialOrder A] [StarOrderedRing A] (a : A) : 0 ≤ cstarAbs a := by
  rw [cstarAbs_eq_cfcAbs]
  exact CFC.abs_nonneg a

/-- Every $C^*$-modulus $|a|$ is self-adjoint. -/
lemma isSelfAdjoint_cstarAbs [PartialOrder A] [StarOrderedRing A] (a : A) :
    IsSelfAdjoint (cstarAbs a) :=
  (cstarAbs_nonneg a).isSelfAdjoint

/-- For a nonnegative element $a \ge 0$, $|a| = a$. -/
lemma cstarAbs_of_nonneg [PartialOrder A] [StarOrderedRing A] {a : A} (ha : 0 ≤ a) :
    cstarAbs a = a := by
  rw [cstarAbs_eq_cfcAbs, CFC.abs_of_nonneg a ha]

/-- Multiplication identity $|a| \cdot |a| = a^* a$. -/
lemma cstarAbs_mul_self [PartialOrder A] [StarOrderedRing A] (a : A) :
    cstarAbs a * cstarAbs a = star a * a := by
  rw [cstarAbs_eq_cfcAbs]
  exact CFC.abs_mul_abs a

/-- Square identity $|a|^2 = a^* a$. -/
@[simp, grind =]
lemma cstarAbs_sq [PartialOrder A] [StarOrderedRing A] (a : A) : cstarAbs a ^ 2 = star a * a := by
  rw [sq, cstarAbs_mul_self]

/-- Norm preservation $\||a|\| = \|a\|$. -/
@[simp, grind =]
lemma norm_cstarAbs [PartialOrder A] [StarOrderedRing A] (a : A) : ‖cstarAbs a‖ = ‖a‖ := by
  rw [cstarAbs_eq_cfcAbs, CFC.norm_abs]

private lemma isUnit_star_mul_self {u : A} (hu : IsUnit u) : IsUnit (star u * u) :=
  hu.star.mul hu

/-- If $u \in A$ is invertible, then $|u|$ is invertible. -/
lemma isUnit_cstarAbs [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    IsUnit (cstarAbs u) := by
  rcases isUnit_star_mul_self hu with ⟨v, hv⟩
  have hsq : cstarAbs u * cstarAbs u = (v : A) := (cstarAbs_mul_self u).trans hv.symm
  have hright : cstarAbs u * (cstarAbs u * ↑v⁻¹) = 1 := by
    rw [← mul_assoc, hsq, Units.mul_inv]
  have hleft : (↑v⁻¹ * cstarAbs u) * cstarAbs u = 1 := by
    rw [mul_assoc, hsq, Units.inv_mul]
  have heq : ↑v⁻¹ * cstarAbs u = cstarAbs u * ↑v⁻¹ := by
    calc
      ↑v⁻¹ * cstarAbs u = (↑v⁻¹ * cstarAbs u) * (cstarAbs u * (cstarAbs u * ↑v⁻¹)) := by
        rw [hright, mul_one]
      _ = ((↑v⁻¹ * cstarAbs u) * cstarAbs u) * (cstarAbs u * ↑v⁻¹) := by
        simp only [mul_assoc]
      _ = cstarAbs u * ↑v⁻¹ := by rw [hleft, one_mul]
  exact ⟨⟨cstarAbs u, cstarAbs u * ↑v⁻¹, hright, heq ▸ hleft⟩, rfl⟩

/-- Every real spectral value of a positive invertible element $p \in A$ is strictly positive. -/
lemma spectrum_pos_of_nonneg_of_isUnit [PartialOrder A] [StarOrderedRing A] {p : A} (hp : 0 ≤ p)
    (hu : IsUnit p) :
    ∀ s ∈ spectrum ℝ p, 0 < s := by
  intro s hs
  have hnonneg : 0 ≤ s := spectrum_nonneg_of_nonneg hp hs
  have hne : s ≠ 0 := by
    rintro rfl
    exact spectrum.zero_notMem ℝ hu hs
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Every real spectral value of $|u|$ for an invertible element $u \in A$ is strictly positive. -/
lemma spectrum_cstarAbs_pos [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    ∀ s ∈ spectrum ℝ (cstarAbs u), 0 < s :=
  spectrum_pos_of_nonneg_of_isUnit (cstarAbs_nonneg u) (isUnit_cstarAbs hu)

/-- The operator logarithm $\log |a|$ of the modulus $|a|$, defined via the real continuous
functional calculus. -/
noncomputable def cstarLogAbs (a : A) : A :=
  cfc Real.log (cstarAbs a)

/-- Definitional unfolding of `cstarLogAbs`. -/
lemma cstarLogAbs_def (a : A) :
    cstarLogAbs a = cfc Real.log (cstarAbs a) := rfl

/-- Identification of `cstarLogAbs a` with `CFC.log (cstarAbs a)`. -/
lemma cstarLogAbs_eq_cfc_log (a : A) :
    cstarLogAbs a = CFC.log (cstarAbs a) := rfl

/-- The operator logarithm $\log |0|$ evaluates to $0$. -/
@[simp, grind =]
lemma cstarLogAbs_zero [PartialOrder A] [StarOrderedRing A] : cstarLogAbs (0 : A) = 0 := by
  simp [cstarLogAbs]

/-- The operator logarithm $\log |1|$ evaluates to $0$. -/
@[simp, grind =]
lemma cstarLogAbs_one [PartialOrder A] [StarOrderedRing A] : cstarLogAbs (1 : A) = 0 := by
  simp [cstarLogAbs]

/-- For every $a \in A$, $\log |a|$ is self-adjoint. -/
lemma isSelfAdjoint_cstarLogAbs (a : A) : IsSelfAdjoint (cstarLogAbs a) :=
  IsSelfAdjoint.cfc

/-- Functional-calculus exponential recovery $\mathrm{cfc}(\exp, \log |u|) = |u|$ for invertible
$u \in A$. -/
lemma cfc_exp_cstarLogAbs [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    cfc Real.exp (cstarLogAbs u) = cstarAbs u := by
  have hpos := spectrum_cstarAbs_pos hu
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ (cstarAbs u)) :=
    ContinuousOn.log continuousOn_id fun s hs ↦ (hpos s hs).ne'
  rw [cstarLogAbs,
    ← cfc_comp' Real.exp Real.log (cstarAbs u) Real.continuous_exp.continuousOn hlog_cont
      (isSelfAdjoint_cstarAbs u)]
  conv_rhs => rw [← cfc_id ℝ (cstarAbs u) (isSelfAdjoint_cstarAbs u)]
  exact cfc_congr fun s hs ↦ Real.exp_log (hpos s hs)

/-- Banach-algebra exponential recovery $\exp(\log |u|) = |u|$ for invertible $u \in A$. -/
lemma exp_cstarLogAbs [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    NormedSpace.exp (cstarLogAbs u) = cstarAbs u := by
  rw [← CFC.real_exp_eq_normedSpace_exp (isSelfAdjoint_cstarLogAbs u), cfc_exp_cstarLogAbs hu]

/-- Real scalar doubling identity $2 \log |u| = \log(u^* u)$ for invertible $u \in A$. -/
lemma two_real_smul_cstarLogAbs [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    (2 : ℝ) • cstarLogAbs u = cfc Real.log (star u * u) := by
  have hne : ∀ s ∈ spectrum ℝ (cstarAbs u), s ≠ 0 :=
    fun s hs ↦ (spectrum_cstarAbs_pos hu s hs).ne'
  have hpow := CFC.log_pow 2 (cstarAbs u) hne (isSelfAdjoint_cstarAbs u)
  rw [← cstarAbs_sq u]
  change (2 : ℝ) • cstarLogAbs u = CFC.log (cstarAbs u ^ 2)
  rw [hpow, cstarLogAbs_eq_cfc_log, ← Nat.cast_smul_eq_nsmul ℝ 2]
  norm_num

/-- Complex scalar doubling identity $(2 : \mathbb{C}) \cdot \log |u| = \log(u^* u)$ for invertible
$u \in A$. -/
lemma two_smul_cstarLogAbs [PartialOrder A] [StarOrderedRing A] {u : A} (hu : IsUnit u) :
    ((2 : ℝ) : ℂ) • cstarLogAbs u = cfc Real.log (star u * u) := by
  rw [Complex.coe_smul, two_real_smul_cstarLogAbs hu]

/-- The real-valued trace-logarithm $g_\tau(a) = \mathrm{Re}\,\tau(\log |a|)$ associated with a
positive linear functional $\tau : A \to \mathbb{C}$. -/
noncomputable def traceLogAbs [PartialOrder A] (τ : A →ₚ[ℂ] ℂ) (a : A) : ℝ :=
  (τ (cstarLogAbs a)).re

/-- Definitional unfolding of `traceLogAbs`. -/
lemma traceLogAbs_def [PartialOrder A] (τ : A →ₚ[ℂ] ℂ) (a : A) :
    traceLogAbs τ a = (τ (cstarLogAbs a)).re := rfl

/-- Evaluation of `traceLogAbs` at $0$. -/
@[simp, grind =]
lemma traceLogAbs_zero [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) :
    traceLogAbs τ 0 = 0 := by
  simp [traceLogAbs]

/-- Evaluation of `traceLogAbs` at $1$. -/
@[simp, grind =]
lemma traceLogAbs_one [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) :
    traceLogAbs τ 1 = 0 := by
  simp [traceLogAbs]

/-- Every positive linear functional $\tau : A \to \mathbb{C}$ takes real values on self-adjoint
elements. -/
lemma im_map_eq_zero_of_isSelfAdjoint [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)
    {x : A} (hx : IsSelfAdjoint x) :
    (τ x).im = 0 := by
  have hpos : (τ (x⁺)).im = 0 :=
    (Complex.nonneg_iff.mp (τ.map_nonneg (CFC.posPart_nonneg x))).2.symm
  have hneg : (τ (x⁻)).im = 0 :=
    (Complex.nonneg_iff.mp (τ.map_nonneg (CFC.negPart_nonneg x))).2.symm
  rw [← CFC.posPart_sub_negPart x hx, map_sub, Complex.sub_im, hpos, hneg, sub_zero]

private lemma ofReal_re_map_of_isSelfAdjoint [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) {x : A} (hx : IsSelfAdjoint x) :
    (((τ x).re : ℝ) : ℂ) = τ x :=
  Complex.ext rfl (im_map_eq_zero_of_isSelfAdjoint τ hx).symm

/-- Every positive linear functional $\tau : A \to \mathbb{C}$ preserves the involution:
$\tau(x^*) = \overline{\tau(x)}$. -/
lemma map_star_positiveLinearMap [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (x : A) :
    τ (star x) = star (τ x) := by
  let u : A := x + star x
  let v : A := Complex.I • (star x - x)
  have hu : IsSelfAdjoint u := by
    simp [IsSelfAdjoint, u, add_comm]
  have hv : IsSelfAdjoint v := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  have h2x : (2 : ℂ) • x = u + Complex.I • v := by
    simp only [u, v, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
    module
  have h2sx : (2 : ℂ) • star x = u - Complex.I • v := by
    simp only [u, v, smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub]
    module
  have htu : star (τ u) = τ u := by
    rw [← ofReal_re_map_of_isSelfAdjoint τ hu, Complex.star_def, Complex.conj_ofReal]
  have htv : star (τ v) = τ v := by
    rw [← ofReal_re_map_of_isSelfAdjoint τ hv, Complex.star_def, Complex.conj_ofReal]
  have hlin : (2 : ℂ) * τ (star x) = (2 : ℂ) * star (τ x) := by
    have h1 : τ ((2 : ℂ) • x) = τ u + Complex.I * τ v := by
      rw [h2x, map_add, map_smul, smul_eq_mul]
    have h2 : τ ((2 : ℂ) • star x) = τ u - Complex.I * τ v := by
      rw [h2sx, map_sub, map_smul, smul_eq_mul]
    calc
      (2 : ℂ) * τ (star x) = τ ((2 : ℂ) • star x) := (map_smul τ (2 : ℂ) (star x)).symm
      _ = τ u - Complex.I * τ v := h2
      _ = star (τ u + Complex.I * τ v) := by
        rw [star_add, star_mul', htu, htv, Complex.star_def, Complex.conj_I, neg_mul,
          sub_eq_add_neg]
      _ = star (τ ((2 : ℂ) • x)) := by rw [← h1]
      _ = (2 : ℂ) * star (τ x) := by rw [map_smul, smul_eq_mul, star_mul', star_ofNat]
  exact mul_left_cancel₀ two_ne_zero hlin

/-- Sum of $\tau(x^*)$ and $\tau(x)$ as twice the real part of $\tau(x)$. -/
lemma map_star_add_self [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (x : A) :
    τ (star x) + τ x = ((2 * (τ x).re : ℝ) : ℂ) := by
  rw [map_star_positiveLinearMap, Complex.star_def]
  apply Complex.ext <;> simp [two_mul, add_comm]

/-- Coercion of `traceLogAbs τ a` to $\mathbb{C}$ equals $\tau(\log |a|)$. -/
@[simp, grind =]
lemma ofReal_traceLogAbs [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (a : A) :
    ((traceLogAbs τ a : ℝ) : ℂ) = τ (cstarLogAbs a) :=
  ofReal_re_map_of_isSelfAdjoint τ (isSelfAdjoint_cstarLogAbs a)

/-- For an invertible element $u \in A$, $2\,\mathrm{Re}\,\tau(\log |u|) = \tau(\log(u^* u))$ in
$\mathbb{C}$. -/
lemma ofReal_two_mul_traceLogAbs [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) {u : A}
    (hu : IsUnit u) :
    ((2 * traceLogAbs τ u : ℝ) : ℂ) = τ (cfc Real.log (star u * u)) := by
  rw [Complex.ofReal_mul, ofReal_traceLogAbs, ← smul_eq_mul, ← map_smul, Complex.ofReal_ofNat,
    ← two_smul_cstarLogAbs hu]
  rfl

/-- Real-part form of the doubling identity $2\,g_\tau(u) = \mathrm{Re}\,\tau(\log(u^* u))$ for
invertible $u \in A$. -/
lemma two_mul_traceLogAbs [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) {u : A}
    (hu : IsUnit u) :
    2 * traceLogAbs τ u = (τ (cfc Real.log (star u * u))).re := by
  have h := congrArg Complex.re (ofReal_two_mul_traceLogAbs τ hu)
  simpa only [Complex.ofReal_re] using h

end CStarModulusAndLog

/-! ### Continuous-functional-calculus Mercator logarithm series on $\|1 - p\| < 1$ -/

section CFCMercatorSeries

variable {A : Type*} [CStarAlgebra A]

/-- Summability of the real-scalar Mercator series $\sum_{k=0}^\infty (k+1)^{-1} (1 - p)^{k+1}$ for
any $p \in A$ with $\|1 - p\| < 1$. -/
theorem summable_real_inv_add_one_smul_one_sub_pow {p : A} (h1p : ‖1 - p‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • (1 - p) ^ (k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ ‖1 - p‖ ^ (k + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg _) h1p).comp_injective Nat.succ_injective
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hinv_pos : 0 < (k + 1 : ℝ)⁻¹ := by positivity
  have hinv_le : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc
    ‖((k + 1 : ℝ)⁻¹) • (1 - p) ^ (k + 1)‖
        = (k + 1 : ℝ)⁻¹ * ‖(1 - p) ^ (k + 1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]
    _ ≤ 1 * ‖(1 - p) ^ (k + 1)‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
    _ = ‖(1 - p) ^ (k + 1)‖ := one_mul _
    _ ≤ ‖1 - p‖ ^ (k + 1) := norm_pow_le' (1 - p) (Nat.succ_pos k)

/-- Summability of the complex-scalar Mercator series
$\sum_{k=0}^\infty ((k+1)^{-1} : \mathbb{C}) \cdot (1 - p)^{k+1}$ when $\|1 - p\| < 1$. -/
theorem summable_inv_add_one_smul_one_sub_pow {p : A} (h1p : ‖1 - p‖ < 1) :
    Summable fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹ : ℂ)) • (1 - p) ^ (k + 1) := by
  refine (summable_real_inv_add_one_smul_one_sub_pow h1p).congr fun k ↦ ?_
  rw [← Complex.coe_smul ((k + 1 : ℝ)⁻¹ : ℝ) ((1 - p) ^ (k + 1))]
  simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

/-- For a self-adjoint element $p \in A$ satisfying $\|1 - p\| < 1$, the functional-calculus
logarithm $\mathrm{cfc}(\log, p)$ is given by the Mercator series
$-\sum_{k=0}^\infty (k+1)^{-1} (1 - p)^{k+1}$. -/
theorem cfc_log_eq_neg_tsum_real_smul_one_sub_pow {p : A} (hp : IsSelfAdjoint p)
    (h1p : ‖1 - p‖ < 1) :
    cfc Real.log p = -∑' k : ℕ, ((k + 1 : ℝ)⁻¹) • (1 - p) ^ (k + 1) := by
  let r : ℝ := ‖1 - p‖
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have h1p_cfc : cfc (fun s : ℝ ↦ 1 - s) p = 1 - p := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ s) p continuousOn_const continuousOn_id,
      cfc_const_one ℝ p hp, cfc_id' ℝ p hp]
  have hspec_bound : ∀ s ∈ spectrum ℝ p, |1 - s| ≤ r := by
    intro s hs
    have hle := norm_apply_le_norm_cfc (fun x : ℝ ↦ 1 - x) p hs
      (continuousOn_const.sub continuousOn_id) hp
    rwa [Real.norm_eq_abs, h1p_cfc] at hle
  have hspec_pos : ∀ s ∈ spectrum ℝ p, 0 < s := by
    intro s hs
    have habs : |1 - s| < 1 := (hspec_bound s hs).trans_lt h1p
    linarith [(abs_lt.mp habs).2]
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ p) :=
    ContinuousOn.log continuousOn_id fun s hs ↦ (hspec_pos s hs).ne'
  let idSpec : C(spectrum ℝ p, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ p)
  let logSpec : C(spectrum ℝ p, ℝ) := ⟨fun x ↦ Real.log x.1, hlog_cont.domRestrict⟩
  let term : ℕ → C(spectrum ℝ p, ℝ) := fun k ↦ ((k + 1 : ℝ)⁻¹) • (1 - idSpec) ^ (k + 1)
  have hgeom : Summable fun k : ℕ ↦ r ^ (k + 1) :=
    (summable_geometric_of_lt_one hr_nonneg h1p).comp_injective Nat.succ_injective
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    refine (ContinuousMap.norm_le _ (pow_nonneg hr_nonneg (k + 1))).mpr fun x ↦ ?_
    have hinv_pos : 0 < (k + 1 : ℝ)⁻¹ := by positivity
    have hinv_le : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    change ‖(k + 1 : ℝ)⁻¹ * (1 - x.1) ^ (k + 1)‖ ≤ r ^ (k + 1)
    rw [norm_mul, Real.norm_of_nonneg hinv_pos.le, norm_pow, Real.norm_eq_abs]
    calc
      (k + 1 : ℝ)⁻¹ * |1 - x.1| ^ (k + 1)
          ≤ 1 * |1 - x.1| ^ (k + 1) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = |1 - x.1| ^ (k + 1) := one_mul _
      _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) (hspec_bound x.1 x.2) (k + 1)
  have hlog_eq : logSpec = -∑' k : ℕ, term k := by
    ext x
    change logSpec x = -((∑' k : ℕ, term k) x)
    have hmap :=
      hterm_sum.map_tsum (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x).continuous
    have heval : (∑' k : ℕ, term k) x = ∑' k : ℕ, term k x := hmap
    rw [heval]
    have hx_lt : |1 - x.1| < 1 := (hspec_bound x.1 x.2).trans_lt h1p
    have hsum_real := (Real.hasSum_pow_div_log_of_abs_lt_one hx_lt).tsum_eq
    have h1sub : 1 - (1 - x.1) = x.1 := by ring
    rw [h1sub] at hsum_real
    have hterm_x : (∑' k : ℕ, term k x) = ∑' k : ℕ, (1 - x.1) ^ (k + 1) / (k + 1 : ℝ) := by
      refine tsum_congr fun k ↦ ?_
      change (k + 1 : ℝ)⁻¹ * (1 - x.1) ^ (k + 1) = (1 - x.1) ^ (k + 1) / (k + 1 : ℝ)
      ring
    change Real.log x.1 = -(∑' k : ℕ, term k x)
    rw [hterm_x, hsum_real, neg_neg]
  let φ : C(spectrum ℝ p, ℝ) →⋆ₐ[ℝ] A := cfcHom hp
  have hφ_cont : Continuous φ := cfcHom_continuous hp
  have hφ_log : φ logSpec = cfc Real.log p := (cfc_apply Real.log p hp hlog_cont).symm
  have hφ_term (k : ℕ) : φ (term k) = ((k + 1 : ℝ)⁻¹) • (1 - p) ^ (k + 1) := by
    simp only [term, map_smul, map_pow, map_sub, map_one]
    rw [show φ idSpec = p from cfcHom_id hp]
  rw [← hφ_log, hlog_eq, map_neg, hterm_sum.map_tsum φ hφ_cont]
  simp_rw [hφ_term]

/-- Complex-scalar Mercator series expansion of $\mathrm{cfc}(\log, p)$ when $p$ is self-adjoint
and $\|1 - p\| < 1$. -/
theorem cfc_log_eq_neg_tsum_one_sub_pow {p : A} (hp : IsSelfAdjoint p) (h1p : ‖1 - p‖ < 1) :
    cfc Real.log p = -∑' k : ℕ, (((k + 1 : ℝ)⁻¹ : ℂ)) • (1 - p) ^ (k + 1) := by
  rw [cfc_log_eq_neg_tsum_real_smul_one_sub_pow hp h1p]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← Complex.coe_smul ((k + 1 : ℝ)⁻¹ : ℝ) ((1 - p) ^ (k + 1))]
  simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

/-- Summability of the scalar series $\sum_{k=0}^\infty (k+1)^{-1} \tau((1 - p)^{k+1})$ for any
positive linear functional $\tau : A \to \mathbb{C}$ when $\|1 - p\| < 1$. -/
theorem summable_map_one_sub_pow_div [PartialOrder A] [StarOrderedRing A] {p : A}
    (h1p : ‖1 - p‖ < 1) (τ : A →ₚ[ℂ] ℂ) :
    Summable fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹) * τ ((1 - p) ^ (k + 1)) := by
  have hsum := (summable_inv_add_one_smul_one_sub_pow h1p).map τ (map_continuous τ)
  refine hsum.congr fun k ↦ ?_
  rw [Function.comp_apply, map_smul, smul_eq_mul]
  push_cast; rfl

/-- Mercator series expansion of $\tau(\mathrm{cfc}(\log, p))$ for a positive linear functional
$\tau : A \to \mathbb{C}$ and a self-adjoint element $p \in A$ satisfying $\|1 - p\| < 1$. -/
theorem map_cfc_log_eq_neg_tsum [PartialOrder A] [StarOrderedRing A] {p : A}
    (hp : IsSelfAdjoint p) (h1p : ‖1 - p‖ < 1) (τ : A →ₚ[ℂ] ℂ) :
    τ (cfc Real.log p) = -∑' k : ℕ, ((k + 1 : ℂ)⁻¹) * τ ((1 - p) ^ (k + 1)) := by
  rw [cfc_log_eq_neg_tsum_one_sub_pow hp h1p, map_neg,
    (summable_inv_add_one_smul_one_sub_pow h1p).map_tsum τ (map_continuous τ)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [map_smul, smul_eq_mul]; push_cast; rfl

end CFCMercatorSeries

/-! ### Tracial logarithm conjugation identity (`[Aup98, Théorème 1.11]`) -/

section TraceLogConjugation

variable {A : Type*} [CStarAlgebra A]

private lemma nonneg_exp_star_mul_mul_exp [PartialOrder A] [StarOrderedRing A] {H : A}
    (hH : 0 ≤ H) (y : A) :
    0 ≤ NormedSpace.exp (star y) * H * NormedSpace.exp y := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let S : A := CFC.sqrt H
  have hS_sa : star S = S := (CFC.sqrt_nonneg H).star_eq
  have hS_sq : S * S = H := CFC.sqrt_mul_sqrt_self H hH
  have hprod :
      NormedSpace.exp (star y) * H * NormedSpace.exp y =
        star (S * NormedSpace.exp y) * (S * NormedSpace.exp y) := by
    rw [star_mul, NormedSpace.star_exp, hS_sa, ← hS_sq]
    simp only [mul_assoc]
  rw [hprod]; exact star_mul_self_nonneg _

private lemma isUnit_exp_star_mul_mul_exp {H : A} (hH : IsUnit H) (y : A) :
    IsUnit (NormedSpace.exp (star y) * H * NormedSpace.exp y) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact ((NormedSpace.isUnit_exp (star y)).mul hH).mul (NormedSpace.isUnit_exp y)

private lemma hasDerivAt_pow_succ_noncomm {B : ℝ → A} {B' : A} {h : ℝ}
    (hB : HasDerivAt B B' h) (m : ℕ) :
    HasDerivAt (fun t : ℝ ↦ B t ^ (m + 1))
      (∑ j ∈ Finset.range (m + 1), B h ^ j * B' * B h ^ (m - j)) h := by
  induction m with
  | zero => simpa using hB
  | succ m ih =>
    have hmul : HasDerivAt (fun t : ℝ ↦ B t ^ (m + 1) * B t)
        ((∑ j ∈ Finset.range (m + 1), B h ^ j * B' * B h ^ (m - j)) * B h +
          B h ^ (m + 1) * B') h := ih.fun_mul hB
    simp_rw [← pow_succ] at hmul
    refine hmul.congr_deriv ?_
    calc
      (∑ j ∈ Finset.range (m + 1), B h ^ j * B' * B h ^ (m - j)) * B h + B h ^ (m + 1) * B'
          = (∑ j ∈ Finset.range (m + 1), B h ^ j * B' * B h ^ (m + 1 - j)) +
              B h ^ (m + 1) * B' := by
            rw [Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_assoc (B h ^ j * B'), ← pow_succ, Nat.sub_add_comm hj_le]
      _ = ∑ j ∈ Finset.range (m + 2), B h ^ j * B' * B h ^ (m + 1 - j) := by
            rw [Finset.sum_range_succ (fun j ↦ B h ^ j * B' * B h ^ (m + 1 - j)) (m + 1),
              Nat.sub_self, pow_zero, mul_one]

private lemma hasDerivAt_tracial_pow_succ [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {B : ℝ → A} {B' : A} {h : ℝ} (hB : HasDerivAt B B' h) (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ τ (B t ^ (k + 1))) ((k + 1 : ℂ) * τ (B h ^ k * B')) h := by
  let τR : A →L[ℝ] ℂ := (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ
  have hcomp := τR.hasFDerivAt.comp_hasDerivAt h (hasDerivAt_pow_succ_noncomm hB k)
  refine hcomp.congr_deriv ?_
  change τ (∑ j ∈ Finset.range (k + 1), B h ^ j * B' * B h ^ (k - j)) =
    (k + 1 : ℂ) * τ (B h ^ k * B')
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      τ (B h ^ j * B' * B h ^ (k - j)) = τ (B h ^ k * B') := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hτ.map_mul_comm (B h ^ j * B') (B h ^ (k - j)), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hj_le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

private lemma hasDerivAt_trace_cfc_log_exp_conj_zero [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {H : A} (hH_pos : 0 ≤ H) (hH_unit : IsUnit H) (x : A) :
    HasDerivAt
      (fun h : ℝ ↦ τ (cfc Real.log (NormedSpace.exp (h • star x) * H * NormedSpace.exp (h • x))))
      ((2 * (τ x).re : ℝ) : ℂ) 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have _ : Nontrivial A := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have h1 : τ 1 = 0 := by rw [h10, map_zero]
    exact one_ne_zero (hτ.map_one.symm.trans h1)
  have hH_sa : IsSelfAdjoint H := hH_pos.isSelfAdjoint
  have hspec_ne : (spectrum ℝ H).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty H hH_sa
  obtain ⟨δ, hδ_mem, hδ_min⟩ := (spectrum.isCompact (𝕜 := ℝ) H).exists_isMinOn hspec_ne
    continuousOn_id
  have hδ_pos : 0 < δ := spectrum_pos_of_nonneg_of_isUnit hH_pos hH_unit δ hδ_mem
  have hδ_le_norm : δ ≤ ‖H‖ := by
    have hnorm := spectrum.norm_le_norm_of_mem hδ_mem
    rwa [Real.norm_of_nonneg hδ_pos.le] at hnorm
  let M : ℝ := ‖H‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg H]
  have hδ_lt_M : δ < M := by dsimp [M]; linarith
  let H₁ : A := M⁻¹ • H
  let P : ℝ → A := fun h ↦ NormedSpace.exp (h • star x) * H * NormedSpace.exp (h • x)
  let Q : ℝ → A := fun h ↦ NormedSpace.exp (h • star x) * H₁ * NormedSpace.exp (h • x)
  have hQ_eq_smul (h : ℝ) : Q h = M⁻¹ • P h := by
    simp only [Q, P, H₁, mul_smul_comm, smul_mul_assoc]
  have hP_pos (h : ℝ) : 0 ≤ P h := by
    have hstar : star (h • x) = h • star x := by rw [star_smul, star_trivial]
    simpa only [P, hstar] using nonneg_exp_star_mul_mul_exp hH_pos (h • x)
  have hP_unit (h : ℝ) : IsUnit (P h) := by
    have hstar : star (h • x) = h • star x := by rw [star_smul, star_trivial]
    simpa only [P, hstar] using isUnit_exp_star_mul_mul_exp hH_unit (h • x)
  have hQ_sa (h : ℝ) : IsSelfAdjoint (Q h) := by
    rw [hQ_eq_smul]
    exact (smul_nonneg (inv_nonneg.mpr hM_pos.le) (hP_pos h)).isSelfAdjoint
  have hPQ_log (h : ℝ) :
      τ (cfc Real.log (P h)) =
        τ (cfc Real.log (Q h)) - τ (algebraMap ℝ A (Real.log M⁻¹)) := by
    have hne : ∀ s ∈ spectrum ℝ (P h), s ≠ 0 :=
      fun s hs ↦ (spectrum_pos_of_nonneg_of_isUnit (hP_pos h) (hP_unit h) s hs).ne'
    have hsmul := CFC.log_smul (P h) hne (inv_ne_zero hM_pos.ne') (hP_pos h).isSelfAdjoint
    rw [hQ_eq_smul]
    change τ (CFC.log (P h)) = τ (CFC.log (M⁻¹ • P h)) - τ (algebraMap ℝ A (Real.log M⁻¹))
    rw [hsmul, map_add, add_sub_cancel_left]
  have h1H₁_cfc : cfc (fun s : ℝ ↦ 1 - M⁻¹ * s) H = 1 - H₁ := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ M⁻¹ * s) H continuousOn_const
      (continuousOn_const.mul continuousOn_id), cfc_const_one ℝ H hH_sa,
      cfc_const_mul_id M⁻¹ H hH_sa]
  have h1H₁_le : ‖1 - H₁‖ ≤ 1 - δ / M := by
    rw [← h1H₁_cfc]
    refine norm_cfc_le (by linarith [(div_lt_one hM_pos).mpr hδ_lt_M]) fun s hs ↦ ?_
    have hs_ge : δ ≤ s := hδ_min hs
    have hs_le : s ≤ ‖H‖ := by
      have hnorm := spectrum.norm_le_norm_of_mem hs
      rwa [Real.norm_of_nonneg (hδ_pos.le.trans hs_ge)] at hnorm
    have hpos_term : 0 ≤ 1 - M⁻¹ * s := by
      have hlt : M⁻¹ * s < 1 := by rw [inv_mul_lt_iff₀ hM_pos, mul_one]; dsimp [M]; linarith
      linarith
    rw [Real.norm_of_nonneg hpos_term, div_eq_inv_mul]; gcongr
  let r : ℝ := 1 - δ / (2 * M)
  have hr_pos : 0 < r := by
    have : δ / (2 * M) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp [r]; linarith
  have hr_lt_one : r < 1 := by
    have : 0 < δ / (2 * M) := by positivity
    dsimp [r]; linarith
  have h1H₁_lt_r : ‖1 - H₁‖ < r := by
    have : δ / (2 * M) < δ / M := by
      rw [div_lt_div_iff_of_pos_left hδ_pos (by positivity) hM_pos]; linarith
    linarith
  have hQ0 : Q 0 = H₁ := by simp [Q]
  let Q' : ℝ → A := fun h ↦ star x * Q h + Q h * x
  have hQ_deriv (h : ℝ) : HasDerivAt Q (Q' h) h := by
    have hd1 := (hasDerivAt_exp_smul_const' (star x) h).mul_const H₁
    have hd2 := hasDerivAt_exp_smul_const x h
    refine (hd1.mul hd2).congr_deriv ?_; dsimp [Q', Q]; simp only [mul_assoc]
  have hQ_diff : Differentiable ℝ Q := fun h ↦ (hQ_deriv h).differentiableAt
  have h1Q_cont : Continuous fun h : ℝ ↦ ‖1 - Q h‖ :=
    continuous_norm.comp (continuous_const.sub hQ_diff.continuous)
  have hnhds : {h : ℝ | ‖1 - Q h‖ < r} ∈ 𝓝 (0 : ℝ) := by
    refine (isOpen_lt h1Q_cont continuous_const).mem_nhds ?_; simpa [hQ0] using h1H₁_lt_r
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let U : Set ℝ := Metric.ball 0 ε
  let f : ℕ → ℝ → ℂ := fun k h ↦ -(((k + 1 : ℂ)⁻¹) * τ ((1 - Q h) ^ (k + 1)))
  let f' : ℕ → ℝ → ℂ := fun k h ↦ τ ((1 - Q h) ^ k * Q' h)
  have hf_deriv (k : ℕ) (h : ℝ) : HasDerivAt (f k) (f' k h) h := by
    have hB : HasDerivAt (fun t : ℝ ↦ 1 - Q t) (-Q' h) h := by
      simpa using (hQ_deriv h).const_sub (1 : A)
    have hpow := (hasDerivAt_tracial_pow_succ hτ hB k).const_mul (-((k + 1 : ℂ)⁻¹))
    have hf_eq : (fun y : ℝ ↦ -((k + 1 : ℂ)⁻¹) * τ ((1 - Q y) ^ (k + 1))) = f k := by
      ext y; simp only [f, neg_mul]
    rw [hf_eq] at hpow
    refine hpow.congr_deriv ?_
    have hk_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp [f']; rw [mul_neg, map_neg, mul_neg, neg_mul_neg, inv_mul_cancel_left₀ hk_ne]
  let τCLM : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  have hQ'_bound : ∀ h ∈ U, ‖Q' h‖ ≤ 4 * ‖x‖ := by
    intro h hh
    have h1Q_le : ‖1 - Q h‖ ≤ 1 := (hε_sub hh).le.trans hr_lt_one.le
    have hQ_le : ‖Q h‖ ≤ 2 := by
      have hsub : Q h = 1 - (1 - Q h) := (sub_sub_cancel 1 (Q h)).symm
      calc ‖Q h‖ = ‖(1 : A) - (1 - Q h)‖ := congrArg norm hsub
        _ ≤ ‖(1 : A)‖ + ‖1 - Q h‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith [norm_one (α := A)]
        _ = 2 := by norm_num
    calc ‖Q' h‖ = ‖star x * Q h + Q h * x‖ := rfl
      _ ≤ ‖star x * Q h‖ + ‖Q h * x‖ := norm_add_le _ _
      _ ≤ ‖star x‖ * ‖Q h‖ + ‖Q h‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖x‖ * ‖Q h‖ := by rw [norm_star]; ring
      _ ≤ 2 * ‖x‖ * 2 := by gcongr
      _ = 4 * ‖x‖ := by ring
  have hf'_bound : ∀ k : ℕ, ∀ h ∈ U, ‖f' k h‖ ≤ (‖τCLM‖ * (4 * ‖x‖)) * r ^ k := by
    intro k h hh
    have hpow_le : ‖(1 - Q h) ^ k‖ ≤ r ^ k :=
      (norm_pow_le (1 - Q h) k).trans (pow_le_pow_left₀ (norm_nonneg _) (hε_sub hh).le k)
    calc ‖f' k h‖ = ‖τCLM ((1 - Q h) ^ k * Q' h)‖ := rfl
      _ ≤ ‖τCLM‖ * ‖(1 - Q h) ^ k * Q' h‖ := τCLM.le_opNorm _
      _ ≤ ‖τCLM‖ * (‖(1 - Q h) ^ k‖ * ‖Q' h‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖τCLM‖ * (r ^ k * (4 * ‖x‖)) := by gcongr; exact hQ'_bound h hh
      _ = (‖τCLM‖ * (4 * ‖x‖)) * r ^ k := by ring
  have hsum_maj : Summable fun k : ℕ ↦ (‖τCLM‖ * (4 * ‖x‖)) * r ^ k :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left _
  have hunif :
      TendstoUniformlyOn (fun N h ↦ ∑ k ∈ Finset.range N, f' k h) (fun h ↦ ∑' k, f' k h)
        atTop U := tendstoUniformlyOn_tsum_nat hsum_maj hf'_bound
  have hf_pt : ∀ h ∈ U,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k h) atTop (𝓝 (∑' k, f k h)) := by
    intro h hh
    have h1Q_lt : ‖1 - Q h‖ < 1 := (hε_sub hh).trans hr_lt_one
    have hsum_f : Summable fun k ↦ f k h := by
      simpa only [f, summable_neg_iff] using summable_map_one_sub_pow_div h1Q_lt τ
    exact hsum_f.hasSum.tendsto_sum_nat
  have hderiv_tsum : HasDerivAt (fun h ↦ ∑' k, f k h) (∑' k, f' k 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
      (Eventually.of_forall fun N h _ ↦ HasDerivAt.fun_sum fun k _ ↦ hf_deriv k h)
      hf_pt (Metric.mem_ball_self hε_pos)
  have hQ_eq_tsum : (fun h ↦ τ (cfc Real.log (Q h))) =ᶠ[𝓝 0] (fun h ↦ ∑' k, f k h) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with h hh
    have h1Q_lt : ‖1 - Q h‖ < 1 := (hε_sub hh).trans hr_lt_one
    rw [map_cfc_log_eq_neg_tsum (hQ_sa h) h1Q_lt τ]; simp only [f, tsum_neg]
  have hderiv_Q : HasDerivAt (fun h ↦ τ (cfc Real.log (Q h))) (∑' k, f' k 0) 0 :=
    hderiv_tsum.congr_of_eventuallyEq hQ_eq_tsum
  have hval_zero : (∑' k : ℕ, f' k 0) = ((2 * (τ x).re : ℝ) : ℂ) := by
    have h1H₁_lt_one : ‖1 - H₁‖ < 1 := h1H₁_lt_r.trans hr_lt_one
    have hgeom_H₁ : Summable fun k : ℕ ↦ (1 - H₁) ^ k :=
      summable_geometric_of_norm_lt_one h1H₁_lt_one
    let G : A := ∑' k : ℕ, (1 - H₁) ^ k
    have hsum_mul := hgeom_H₁.mul_right (star x * H₁ + H₁ * x)
    have htsum_mul := hgeom_H₁.tsum_mul_right (star x * H₁ + H₁ * x)
    have hGH₁ : G * H₁ = 1 := by
      simpa [Units.oneSub, sub_sub_cancel, G] using (Units.oneSub (1 - H₁) h1H₁_lt_one).inv_val
    have hH₁G : H₁ * G = 1 := by
      simpa [Units.oneSub, sub_sub_cancel, G] using (Units.oneSub (1 - H₁) h1H₁_lt_one).val_inv
    have hf'0_eq : (∑' k : ℕ, f' k 0) = τ (G * (star x * H₁ + H₁ * x)) := by
      simp only [f', hQ0, Q']
      rw [← hsum_mul.map_tsum τ (map_continuous τ), htsum_mul]
    rw [hf'0_eq, mul_add, map_add, ← mul_assoc G H₁ x, hGH₁, one_mul,
      ← mul_assoc G (star x) H₁, hτ.map_mul_comm (G * star x) H₁, ← mul_assoc H₁ G (star x),
      hH₁G, one_mul, map_star_add_self]
  rw [← hval_zero]
  exact (hderiv_Q.sub_const (τ (algebraMap ℝ A (Real.log M⁻¹)))).congr_of_eventuallyEq
    (Eventually.of_forall hPQ_log)

/-- **Tracial Logarithm Conjugation Identity**: for any tracial state $\tau : A \to \mathbb{C}$,
any positive invertible element $H \in A$, and any $x \in A$,
$\tau(\log(e^{x^*} H e^x)) = \tau(\log H) + 2\,\mathrm{Re}\,\tau(x)$. -/
theorem trace_cfc_log_exp_conj [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {H : A}
    (hH_pos : 0 ≤ H) (hH_unit : IsUnit H) (x : A) :
    τ (cfc Real.log (NormedSpace.exp (star x) * H * NormedSpace.exp x)) =
      τ (cfc Real.log H) + ((2 * (τ x).re : ℝ) : ℂ) := by
  let P : ℝ → A := fun t ↦ NormedSpace.exp (t • star x) * H * NormedSpace.exp (t • x)
  have hP_shift (t₀ h : ℝ) :
      P (t₀ + h) = NormedSpace.exp (h • star x) * P t₀ * NormedSpace.exp (h • x) := by
    have hexp1 :
        NormedSpace.exp ((t₀ + h) • star x) =
          NormedSpace.exp (h • star x) * NormedSpace.exp (t₀ • star x) := by
      rw [add_comm t₀ h, NormedSpace.exp_add_smul (star x) h t₀]
    have hexp2 :
        NormedSpace.exp ((t₀ + h) • x) =
          NormedSpace.exp (t₀ • x) * NormedSpace.exp (h • x) :=
      NormedSpace.exp_add_smul x t₀ h
    dsimp [P]
    rw [hexp1, hexp2]
    simp only [mul_assoc]
  have hP_pos (t₀ : ℝ) : 0 ≤ P t₀ := by
    have hstar : star (t₀ • x) = t₀ • star x := by rw [star_smul, star_trivial]
    simpa only [P, hstar] using nonneg_exp_star_mul_mul_exp hH_pos (t₀ • x)
  have hP_unit (t₀ : ℝ) : IsUnit (P t₀) := by
    have hstar : star (t₀ • x) = t₀ • star x := by rw [star_smul, star_trivial]
    simpa only [P, hstar] using isUnit_exp_star_mul_mul_exp hH_unit (t₀ • x)
  let c : ℂ := ((2 * (τ x).re : ℝ) : ℂ)
  have hderiv_P (t₀ : ℝ) : HasDerivAt (fun t : ℝ ↦ τ (cfc Real.log (P t))) c t₀ := by
    have h0 := hasDerivAt_trace_cfc_log_exp_conj_zero hτ (hP_pos t₀) (hP_unit t₀) x
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) (1 : ℝ) t₀ :=
      (hasDerivAt_id t₀).sub_const t₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ τ (cfc Real.log (NormedSpace.exp ((t - t₀) • star x) *
        P t₀ * NormedSpace.exp ((t - t₀) • x)))) ((1 : ℝ) • c) t₀ :=
      h0.scomp_of_eq (x := t₀) hsub (sub_self t₀).symm
    refine (hcomp.congr_deriv (one_smul ℝ c)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← hP_shift t₀ (t - t₀), add_sub_cancel]
  let φ : ℝ → ℂ := fun t ↦ τ (cfc Real.log (P t)) - (t : ℂ) * c
  have hφ_deriv (t : ℝ) : HasDerivAt φ 0 t := by
    have ht_deriv : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * c) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    have hsub : HasDerivAt (fun s : ℝ ↦ τ (cfc Real.log (P s)) - (s : ℂ) * c) (c - c) t :=
      (hderiv_P t).fun_sub ht_deriv
    simpa only [sub_self] using hsub
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_const : φ 1 = φ 0 :=
    is_const_of_deriv_eq_zero hφ_diff (fun t ↦ (hφ_deriv t).deriv) 1 0
  have hP0 : P 0 = H := by simp [P]
  have hP1 : P 1 = NormedSpace.exp (star x) * H * NormedSpace.exp x := by simp [P]
  dsimp [φ] at hφ_const
  rw [hP1, hP0, one_mul, zero_mul, sub_zero, sub_eq_iff_eq_add] at hφ_const
  exact hφ_const

/-- Real tracial-logarithm multiplication identity
$g_\tau(u e^x) = g_\tau(u) + \mathrm{Re}\,\tau(x)$ for a tracial state $\tau$, an invertible
element $u \in A$, and an arbitrary $x \in A$. -/
theorem traceLogAbs_mul_exp [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {u : A} (hu : IsUnit u)
    (x : A) :
    traceLogAbs τ (u * NormedSpace.exp x) = traceLogAbs τ u + (τ x).re := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu_exp : IsUnit (u * NormedSpace.exp x) := hu.mul (NormedSpace.isUnit_exp x)
  have hstar_prod :
      star (u * NormedSpace.exp x) * (u * NormedSpace.exp x) =
        NormedSpace.exp (star x) * (star u * u) * NormedSpace.exp x := by
    rw [star_mul, NormedSpace.star_exp]
    simp only [mul_assoc]
  have hconj := trace_cfc_log_exp_conj hτ (star_mul_self_nonneg u) (isUnit_star_mul_self hu) x
  have h2 := (ofReal_two_mul_traceLogAbs τ hu_exp).trans (hstar_prod ▸ hconj)
  rw [← ofReal_two_mul_traceLogAbs τ hu] at h2
  have hre := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  linarith

/-- Complex tracial-logarithm multiplication identity
$\tau(\log |u e^x|) = \tau(\log |u|) + (\mathrm{Re}\,\tau(x) : \mathbb{C})$ for a tracial state
$\tau$, an invertible element $u \in A$, and an arbitrary $x \in A$. -/
theorem trace_cstarLogAbs_mul_exp [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {u : A} (hu : IsUnit u)
    (x : A) :
    τ (cstarLogAbs (u * NormedSpace.exp x)) =
      τ (cstarLogAbs u) + (((τ x).re : ℝ) : ℂ) := by
  rw [← ofReal_traceLogAbs, ← ofReal_traceLogAbs, traceLogAbs_mul_exp hτ hu x, Complex.ofReal_add]

end TraceLogConjugation

/-! ### Harmonicity of $\lambda \mapsto \tau(\log |g(\lambda)|)$ and 1D / 2D entire primitives -/

section HarmonicAndEntirePrimitives

variable {A : Type*} [CStarAlgebra A]

private lemma differentiable_pow_cstar {w : ℂ → A} (hw : Differentiable ℂ w) :
    ∀ n : ℕ, Differentiable ℂ fun z : ℂ ↦ w z ^ n
  | 0 => by simp
  | n + 1 => by
    simp_rw [pow_succ]
    exact (differentiable_pow_cstar hw n).fun_mul hw

private lemma hasDerivAt_pow_zero_of_eq_zero {w : ℂ → A} {z₀ : ℂ} (hw : Differentiable ℂ w)
    (hw0 : w z₀ = 0) :
    ∀ k : ℕ, HasDerivAt (fun z : ℂ ↦ w z ^ (k + 2)) 0 z₀
  | 0 => by
    have h := (hw z₀).hasDerivAt.fun_mul (hw z₀).hasDerivAt
    simpa [sq, hw0] using h
  | k + 1 => by
    have h :=
      ((differentiable_pow_cstar hw (k + 2) z₀).hasDerivAt).fun_mul (hw z₀).hasDerivAt
    have hz :
        deriv (fun z ↦ w z ^ (k + 2)) z₀ * w z₀ + w z₀ ^ (k + 2) * deriv w z₀ = 0 := by
      simp [hw0]
    have h' : HasDerivAt (fun z ↦ w z ^ (k + 2) * w z) 0 z₀ := by simpa only [hz] using h
    simpa only [← pow_succ] using h'

/-- Local holomorphic lift of $z \mapsto \tau(\log |g(z)|)$ around any basepoint
$z_0 \in \mathbb{C}$ for an entire $G(A)$-valued mapping $g : \mathbb{C} \to A$, recording both
analyticity at $z_0$ and its complex derivative $\tau(g(z_0)^{-1} g'(z_0))$. -/
private lemma exists_analyticAt_lift_traceLogAbs [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {g : ℂ → A} (hg : Differentiable ℂ g) (hg_unit : ∀ z : ℂ, IsUnit (g z)) (z₀ : ℂ) :
    ∃ Φ : ℂ → ℂ, AnalyticAt ℂ Φ z₀ ∧
      HasDerivAt Φ (τ (↑(hg_unit z₀).unit⁻¹ * deriv g z₀)) z₀ ∧
      (fun z ↦ (Φ z).re) =ᶠ[𝓝 z₀] (fun z ↦ traceLogAbs τ (g z)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u₀ : Aˣ := (hg_unit z₀).unit
  have hu₀_val : (u₀ : A) = g z₀ := IsUnit.unit_spec (hg_unit z₀)
  let w : ℂ → A := fun z ↦ 1 - ↑u₀⁻¹ * g z
  have hw_diff : Differentiable ℂ w :=
    (differentiable_const (1 : A)).sub (hg.const_mul (↑u₀⁻¹ : A))
  have hw_z₀ : w z₀ = 0 := by
    simp [w, hu₀_val.symm]
  have hw_nhds : {z : ℂ | ‖w z‖ < (2 : ℝ)⁻¹} ∈ 𝓝 z₀ := by
    refine (isOpen_lt (continuous_norm.comp hw_diff.continuous) continuous_const).mem_nhds ?_
    simp [hw_z₀]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hw_nhds
  let U : Set ℂ := Metric.ball z₀ δ
  let τCLM : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  let F : ℕ → ℂ → ℂ := fun j z ↦ ((j + 1 : ℂ)⁻¹) * τCLM (w z ^ (j + 1))
  let Φ : ℂ → ℂ := fun z ↦ (traceLogAbs τ (g z₀) : ℂ) - ∑' j : ℕ, F j z
  have hF_diff (j : ℕ) : Differentiable ℂ (F j) :=
    (τCLM.differentiable.comp (differentiable_pow_cstar hw_diff (j + 1))).const_mul _
  have hF_bound : ∀ (j : ℕ) (z : ℂ), z ∈ U → ‖F j z‖ ≤ ‖τCLM‖ * ((2 : ℝ)⁻¹) ^ (j + 1) := by
    intro j z hz
    have hw_lt : ‖w z‖ ≤ (2 : ℝ)⁻¹ := (hδ_sub hz).le
    have hinv_le : ‖((j + 1 : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc
      ‖F j z‖ = ‖((j + 1 : ℂ)⁻¹)‖ * ‖τCLM (w z ^ (j + 1))‖ := norm_mul _ _
      _ ≤ 1 * (‖τCLM‖ * ‖w z ^ (j + 1)‖) :=
        mul_le_mul hinv_le (τCLM.le_opNorm _) (norm_nonneg _) zero_le_one
      _ = ‖τCLM‖ * ‖w z ^ (j + 1)‖ := one_mul _
      _ ≤ ‖τCLM‖ * ‖w z‖ ^ (j + 1) := by
        gcongr
        exact norm_pow_le' (w z) (Nat.succ_pos j)
      _ ≤ ‖τCLM‖ * ((2 : ℝ)⁻¹) ^ (j + 1) := by gcongr
  have hmaj_sum : Summable fun j : ℕ ↦ ‖τCLM‖ * ((2 : ℝ)⁻¹) ^ (j + 1) :=
    ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left _
  have htsum_diffOn : DifferentiableOn ℂ (fun z ↦ ∑' j : ℕ, F j z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hmaj_sum
      (fun j ↦ (hF_diff j).differentiableOn) Metric.isOpen_ball hF_bound
  have hΦ_diffOn : DifferentiableOn ℂ Φ U :=
    (differentiableOn_const _).sub htsum_diffOn
  have hU_nhds : U ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
  have hΦ_analytic : AnalyticAt ℂ Φ z₀ := hΦ_diffOn.analyticAt hU_nhds
  have hderiv_tsum := Complex.hasSum_deriv_of_summable_norm hmaj_sum
    (fun j ↦ (hF_diff j).differentiableOn) Metric.isOpen_ball hF_bound (Metric.mem_ball_self hδ_pos)
  have hF0_deriv : HasDerivAt (F 0) (-τ (↑u₀⁻¹ * deriv g z₀)) z₀ := by
    have hw_d : HasDerivAt w (-(↑u₀⁻¹ * deriv g z₀)) z₀ := by
      simpa using ((hg z₀).hasDerivAt.const_mul (↑u₀⁻¹ : A)).const_sub (1 : A)
    have hcomp := (τCLM.hasFDerivAt.comp_hasDerivAt z₀ hw_d).const_mul (((0 : ℕ) + 1 : ℂ)⁻¹)
    have hfeq : (fun y ↦ ((0 : ℕ) + 1 : ℂ)⁻¹ * (τCLM ∘ w) y) = F 0 := by
      ext y; simp [F]
    rw [hfeq] at hcomp
    refine hcomp.congr_deriv ?_
    simp [τCLM]
  have hFk_deriv (k : ℕ) : deriv (F (k + 1)) z₀ = 0 := by
    have hpow := hasDerivAt_pow_zero_of_eq_zero hw_diff hw_z₀ k
    have hcomp := (τCLM.hasFDerivAt.comp_hasDerivAt z₀ hpow).const_mul (((k + 1 : ℕ) + 1 : ℂ)⁻¹)
    simpa [F] using hcomp.deriv
  have hderiv_sum_val :
      HasSum (fun j : ℕ ↦ deriv (F j) z₀) (-τ (↑u₀⁻¹ * deriv g z₀)) := by
    refine (hasSum_ite_eq 0 (-τ (↑u₀⁻¹ * deriv g z₀))).congr_fun fun j ↦ ?_
    cases j with
    | zero => simp [hF0_deriv.deriv]
    | succ k => simp [hFk_deriv k]
  have htsum_deriv_eq :
      deriv (fun z ↦ ∑' j : ℕ, F j z) z₀ = -τ (↑u₀⁻¹ * deriv g z₀) :=
    hderiv_tsum.unique hderiv_sum_val
  have htsum_hasDeriv :
      HasDerivAt (fun z ↦ ∑' j : ℕ, F j z) (-τ (↑u₀⁻¹ * deriv g z₀)) z₀ := by
    rw [← htsum_deriv_eq]
    exact (htsum_diffOn.differentiableAt hU_nhds).hasDerivAt
  have hΦ_hasDeriv : HasDerivAt Φ (τ (↑u₀⁻¹ * deriv g z₀)) z₀ := by
    have hsub := (hasDerivAt_const z₀ (traceLogAbs τ (g z₀) : ℂ)).fun_sub htsum_hasDeriv
    simpa only [Φ, zero_sub, neg_neg] using hsub
  have hre_eq : (fun z ↦ (Φ z).re) =ᶠ[𝓝 z₀] (fun z ↦ traceLogAbs τ (g z)) := by
    filter_upwards [hU_nhds] with z hz
    have hw_lt1 : ‖1 - ↑u₀⁻¹ * g z‖ < 1 :=
      (hδ_sub hz).trans (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hball : ↑u₀⁻¹ * g z ∈ Metric.ball (1 : A) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← neg_sub, norm_neg]
      exact hw_lt1
    have hexp_log : NormedSpace.exp (NormedSpace.log (↑u₀⁻¹ * g z)) = ↑u₀⁻¹ * g z :=
      NormedSpace.exp_log_of_mem_ball hball
    have hgz : g z = g z₀ * NormedSpace.exp (NormedSpace.log (↑u₀⁻¹ * g z)) := by
      rw [hexp_log, ← hu₀_val, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hgz, traceLogAbs_mul_exp hτ (hg_unit z₀)]
    have hlog_series := NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow (↑u₀⁻¹ * g z)
    have hlog_sum := NormedSpace.summable_inv_add_one_smul_one_sub_pow hw_lt1
    have hτ_log :
        τ (NormedSpace.log (↑u₀⁻¹ * g z)) = -∑' j : ℕ, F j z := by
      rw [hlog_series, map_neg, hlog_sum.map_tsum τ (map_continuous τ)]
      congr 1
      refine tsum_congr fun j ↦ ?_
      have hq :
          (((j + 1 : ℚ)⁻¹) • w z ^ (j + 1) : A) = ((j + 1 : ℂ)⁻¹) • w z ^ (j + 1) := by
        rw [← IsScalarTower.algebraMap_smul ℂ ((j + 1 : ℚ)⁻¹) (w z ^ (j + 1)),
          Algebra.algebraMap_eq_smul_one]
        simp
      change τ (((j + 1 : ℚ)⁻¹) • w z ^ (j + 1)) = F j z
      rw [hq, map_smul, smul_eq_mul]
      rfl
    have hre_Φ : (Φ z).re = traceLogAbs τ (g z₀) - (∑' j : ℕ, F j z).re := by
      change ((traceLogAbs τ (g z₀) : ℂ) - ∑' j : ℕ, F j z).re = _
      rw [Complex.sub_re, Complex.ofReal_re]
    have hre_τ : (τ (NormedSpace.log (↑u₀⁻¹ * g z))).re = -(∑' j : ℕ, F j z).re := by
      rw [hτ_log, Complex.neg_re]
    rw [hre_Φ, hre_τ, sub_eq_add_neg]
  exact ⟨Φ, hΦ_analytic, hΦ_hasDeriv, hre_eq⟩

/-- For any tracial state $\tau : A \to \mathbb{C}$ and any entire $G(A)$-valued mapping
$g : \mathbb{C} \to A$, the function $z \mapsto \tau(\log |g(z)|)$ is harmonic at every point of
$\mathbb{C}$. -/
theorem harmonicAt_traceLogAbs_comp [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {g : ℂ → A} (hg : Differentiable ℂ g) (hg_unit : ∀ z : ℂ, IsUnit (g z)) (z₀ : ℂ) :
    HarmonicAt (fun z : ℂ ↦ traceLogAbs τ (g z)) z₀ := by
  obtain ⟨Φ, hΦ_an, -, hre_eq⟩ := exists_analyticAt_lift_traceLogAbs hτ hg hg_unit z₀
  exact (harmonicAt_congr_nhds hre_eq).mp hΦ_an.harmonicAt_re

/-- For a faithful tracial state $\tau : A \to \mathbb{C}$ on a unital $C^*$-algebra $A$ and an
entire $G(A)$-valued mapping $g : \mathbb{C} \to A$, the function $z \mapsto \tau(\log |g(z)|)$ is
harmonic at every $z_0 \in \mathbb{C}$. -/
theorem harmonicAt_traceLogAbs_of_isFaithful [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState ∧ τ.IsFaithful) {g : ℂ → A}
    (hg : Differentiable ℂ g) (hg_unit : ∀ z : ℂ, IsUnit (g z)) (z₀ : ℂ) :
    HarmonicAt (fun z : ℂ ↦ traceLogAbs τ (g z)) z₀ :=
  harmonicAt_traceLogAbs_comp hτ.1 hg hg_unit z₀

private lemma hasDerivAt_re_comp_mul {F : ℂ → ℂ} {L z : ℂ} {t₀ : ℝ}
    (hF : HasDerivAt F L ((t₀ : ℂ) * z)) :
    HasDerivAt (fun t : ℝ ↦ (F ((t : ℂ) * z)).re) (z * L).re t₀ := by
  have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z t₀ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t₀)).mul_const z
  have hF_real :
      HasFDerivAt F (((1 : ℂ →L[ℂ] ℂ).smulRight L).restrictScalars ℝ) ((t₀ : ℂ) * z) :=
    hF.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasDerivAt (fun t : ℝ ↦ F ((t : ℂ) * z)) (z * L) t₀ := by
    change HasDerivAt (F ∘ fun t : ℝ ↦ (t : ℂ) * z) (z * L) t₀
    exact (hF_real.comp t₀ hγ).hasDerivAt.congr_deriv (by
      simp [ContinuousLinearMap.smulRight_apply])
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hcomp

/-- **Global One-Variable Entire Primitive**: for any tracial state $\tau : A \to \mathbb{C}$ and
any entire $G(A)$-valued mapping $g : \mathbb{C} \to A$, there exists an entire function
$H : \mathbb{C} \to \mathbb{C}$ satisfying $H(0) = \tau(\log |g(0)|)$,
$H'(0) = \tau(g(0)^{-1} g'(0))$, and $\mathrm{Re}\,H(z) = \tau(\log |g(z)|)$ for all
$z \in \mathbb{C}$. -/
theorem exists_entire_re_eq_traceLogAbs [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {g : ℂ → A} (hg : Differentiable ℂ g) (hg_unit : ∀ z : ℂ, IsUnit (g z)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H 0 = (traceLogAbs τ (g 0) : ℂ) ∧
      deriv H 0 = τ (↑(hg_unit 0).unit⁻¹ * deriv g 0) ∧
      ∀ z : ℂ, (H z).re = traceLogAbs τ (g z) := by
  let τCLM : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  let ψ : ℂ → ℂ := fun z ↦ τCLM (Ring.inverse (g z) * deriv g z)
  have hψ_eq (z : ℂ) : ψ z = τ (↑(hg_unit z).unit⁻¹ * deriv g z) := by
    have hinv : Ring.inverse (g z) = ↑(hg_unit z).unit⁻¹ := by
      conv_lhs => rw [← IsUnit.unit_spec (hg_unit z), Ring.inverse_unit]
    simp [ψ, τCLM, hinv]
  have hψ_diff : Differentiable ℂ ψ :=
    τCLM.differentiable.comp ((hg.inverse hg_unit).mul hg.deriv)
  obtain ⟨H, hH0, hH_deriv⟩ :=
    hψ_diff.isExactOn_univ.with_val_at 0 (traceLogAbs τ (g 0) : ℂ)
  have hH_diff : Differentiable ℂ H := fun z ↦ (hH_deriv z (mem_univ z)).differentiableAt
  have hH_deriv0 : deriv H 0 = τ (↑(hg_unit 0).unit⁻¹ * deriv g 0) := by
    rw [(hH_deriv 0 (mem_univ 0)).deriv, hψ_eq 0]
  refine ⟨H, hH_diff, hH0, hH_deriv0, fun z ↦ ?_⟩
  let δ_fun : ℝ → ℝ := fun t ↦ (H ((t : ℂ) * z)).re - traceLogAbs τ (g ((t : ℂ) * z))
  have hδ_deriv (t₀ : ℝ) : HasDerivAt δ_fun 0 t₀ := by
    let z₀ : ℂ := (t₀ : ℂ) * z
    obtain ⟨Φ, -, hΦ_deriv, hΦ_re⟩ := exists_analyticAt_lift_traceLogAbs hτ hg hg_unit z₀
    have hd1 : HasDerivAt (fun t : ℝ ↦ (H ((t : ℂ) * z)).re) (z * ψ z₀).re t₀ :=
      hasDerivAt_re_comp_mul (hH_deriv z₀ (mem_univ z₀))
    have hd2_Φ : HasDerivAt (fun t : ℝ ↦ (Φ ((t : ℂ) * z)).re) (z * ψ z₀).re t₀ := by
      rw [hψ_eq z₀]
      exact hasDerivAt_re_comp_mul hΦ_deriv
    have hγ_tend : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝 t₀) (𝓝 z₀) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousAt.tendsto
    have h_ev : (fun t : ℝ ↦ traceLogAbs τ (g ((t : ℂ) * z))) =ᶠ[𝓝 t₀]
        (fun t : ℝ ↦ (Φ ((t : ℂ) * z)).re) :=
      Filter.EventuallyEq.symm (hγ_tend.eventually hΦ_re)
    have hd2 : HasDerivAt (fun t : ℝ ↦ traceLogAbs τ (g ((t : ℂ) * z))) (z * ψ z₀).re t₀ :=
      hd2_Φ.congr_of_eventuallyEq h_ev
    have hsub := hd1.fun_sub hd2
    simpa only [δ_fun, sub_self] using hsub
  have hδ_const : δ_fun 1 = δ_fun 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hδ_deriv t).differentiableAt)
      (fun t ↦ (hδ_deriv t).deriv) 1 0
  have hδ0 : δ_fun 0 = 0 := by
    change (H ((0 : ℝ) * z)).re - traceLogAbs τ (g ((0 : ℝ) * z)) = 0
    rw [Complex.ofReal_zero, zero_mul, hH0, Complex.ofReal_re, sub_self]
  have hδ1 : (H z).re - traceLogAbs τ (g z) = 0 := by
    simpa [δ_fun] using hδ_const.trans hδ0
  exact sub_eq_zero.mp hδ1

private lemma differentiable_parametric_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → ℝ → E} {a b : ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_diff : ∀ t : ℝ, Differentiable ℂ fun z ↦ F z t) :
    Differentiable ℂ fun z : ℂ ↦ ∫ t in a..b, F z t := by
  let G : ℂ → E := fun z ↦ ∫ t in a..b, F z t
  have hG_cont : Continuous G :=
    contDiff_zero.mp ((contDiff_zero.mpr hF_cont).parametric_intervalIntegral)
  have hG_cons : Complex.IsConservativeOn G univ := by
    intro z₁ z₂ _
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    have hswap_re (y₀ : ℝ) :
        (∫ x in z₁.re..z₂.re, ∫ t in a..b, F (x + y₀ * Complex.I) t) =
          ∫ t in a..b, ∫ x in z₁.re..z₂.re, F (x + y₀ * Complex.I) t := by
      refine intervalIntegral_intervalIntegral_swap ?_
      have hc : Continuous fun p : ℝ × ℝ ↦ F (p.1 + y₀ * Complex.I) p.2 :=
        hF_cont.comp (((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).prodMk
          continuous_snd)
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have hswap_im (x₀ : ℝ) :
        (∫ y in z₁.im..z₂.im, ∫ t in a..b, F (x₀ + y * Complex.I) t) =
          ∫ t in a..b, ∫ y in z₁.im..z₂.im, F (x₀ + y * Complex.I) t := by
      refine intervalIntegral_intervalIntegral_swap ?_
      have hc : Continuous fun p : ℝ × ℝ ↦ F (x₀ + p.1 * Complex.I) p.2 :=
        hF_cont.comp ((continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).prodMk
          continuous_snd)
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    dsimp [G]
    rw [hswap_re z₁.im, hswap_re z₂.im, hswap_im z₂.re, hswap_im z₁.re]
    let I₁ : ℝ → E := fun t ↦ ∫ x in z₁.re..z₂.re, F (x + z₁.im * Complex.I) t
    let I₂ : ℝ → E := fun t ↦ ∫ x in z₁.re..z₂.re, F (x + z₂.im * Complex.I) t
    let I₃ : ℝ → E := fun t ↦ ∫ y in z₁.im..z₂.im, F (z₂.re + y * Complex.I) t
    let I₄ : ℝ → E := fun t ↦ ∫ y in z₁.im..z₂.im, F (z₁.re + y * Complex.I) t
    have hI_re_cont (y₀ : ℝ) :
        Continuous fun t : ℝ ↦ ∫ x in z₁.re..z₂.re, F (x + y₀ * Complex.I) t :=
      contDiff_zero.mp ((contDiff_zero.mpr (hF_cont.comp
        (((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).prodMk
          continuous_fst))).parametric_intervalIntegral)
    have hI_im_cont (x₀ : ℝ) :
        Continuous fun t : ℝ ↦ ∫ y in z₁.im..z₂.im, F (x₀ + y * Complex.I) t :=
      contDiff_zero.mp ((contDiff_zero.mpr (hF_cont.comp
        ((continuous_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).prodMk
            continuous_fst))).parametric_intervalIntegral)
    have hI₁_int : IntervalIntegrable I₁ volume a b := (hI_re_cont z₁.im).intervalIntegrable a b
    have hI₂_int : IntervalIntegrable I₂ volume a b := (hI_re_cont z₂.im).intervalIntegrable a b
    have hI₃_smul : IntervalIntegrable (fun t : ℝ ↦ Complex.I • I₃ t) volume a b :=
      (continuous_const.smul (hI_im_cont z₂.re)).intervalIntegrable a b
    have hI₄_smul : IntervalIntegrable (fun t : ℝ ↦ Complex.I • I₄ t) volume a b :=
      (continuous_const.smul (hI_im_cont z₁.re)).intervalIntegrable a b
    change (∫ t in a..b, I₁ t) - (∫ t in a..b, I₂ t) +
      Complex.I • (∫ t in a..b, I₃ t) - Complex.I • (∫ t in a..b, I₄ t) = 0
    rw [← intervalIntegral.integral_sub hI₁_int hI₂_int,
      ← intervalIntegral.integral_smul (r := Complex.I) (f := I₃) (μ := volume),
      ← intervalIntegral.integral_smul (r := Complex.I) (f := I₄) (μ := volume),
      ← intervalIntegral.integral_add (hI₁_int.sub hI₂_int) hI₃_smul,
      ← intervalIntegral.integral_sub ((hI₁_int.sub hI₂_int).add hI₃_smul) hI₄_smul]
    have hzero (t : ℝ) : I₁ t - I₂ t + Complex.I • I₃ t - Complex.I • I₄ t = 0 := by
      have ht_cons := (hF_diff t).differentiableOn.isConservativeOn z₁ z₂ (subset_univ _)
      rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at ht_cons
      exact ht_cons
    simp_rw [hzero, intervalIntegral.integral_zero]
  exact differentiableOn_univ.mp
    ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
      ⟨hG_cons, hG_cont.continuousOn⟩)

private lemma snd_deriv_eq_cauchy_integral {g : ℂ → ℂ → A}
    (hg_snd : ∀ z : ℂ, Differentiable ℂ fun μ ↦ g z μ) (z w : ℂ) :
    deriv (fun μ ↦ g z μ) w =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ : ℝ in 0..2 * Real.pi,
          (Complex.exp (θ * Complex.I) * Complex.I *
            (Complex.exp (θ * Complex.I) ^ 2)⁻¹) • g z (w + Complex.exp (θ * Complex.I)) := by
  have hcderiv := Complex.cderiv_eq_deriv isOpen_univ (hg_snd z).differentiableOn zero_lt_one
    (subset_univ _) (z := w)
  rw [← hcderiv, Complex.cderiv, circleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : circleMap w 1 θ = w + Complex.exp (θ * Complex.I) := by simp [circleMap]
  have hdcm : deriv (circleMap w 1) θ = Complex.exp (θ * Complex.I) * Complex.I := by
    simp [deriv_circleMap, circleMap]
  rw [hdcm, hcm, add_sub_cancel_left, smul_smul]

/-- **Separately Entire Two-Variable Primitive (Jointly Continuous Form)**: if
$g : \mathbb{C} \to \mathbb{C} \to A$ is jointly continuous, complex-differentiable in each
variable separately, and takes invertible values everywhere, then for any tracial state $\tau$ on
$A$ there exists a separately entire function $h : \mathbb{C} \to \mathbb{C} \to \mathbb{C}$ with
$h(0, 0) = \tau(\log |g(0, 0)|)$ and $\mathrm{Re}\,h(z, \mu) = \tau(\log |g(z, \mu)|)$ for all
$z, \mu \in \mathbb{C}$. -/
theorem exists_separately_entire_re_eq_traceLogAbs_of_continuous [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {g : ℂ → ℂ → A}
    (hg_fst : ∀ μ : ℂ, Differentiable ℂ fun z ↦ g z μ)
    (hg_snd : ∀ z : ℂ, Differentiable ℂ fun μ ↦ g z μ)
    (hg_cont : Continuous (Function.uncurry g))
    (hg_unit : ∀ z μ : ℂ, IsUnit (g z μ)) :
    ∃ h : ℂ → ℂ → ℂ, (∀ μ : ℂ, Differentiable ℂ fun z ↦ h z μ) ∧
      (∀ z : ℂ, Differentiable ℂ fun μ ↦ h z μ) ∧
      h 0 0 = (traceLogAbs τ (g 0 0) : ℂ) ∧
      ∀ z μ : ℂ, (h z μ).re = traceLogAbs τ (g z μ) := by
  obtain ⟨H₁, hH₁_diff, hH₁_0, -, hH₁_re⟩ :=
    exists_entire_re_eq_traceLogAbs hτ (hg_fst 0) (fun z ↦ hg_unit z 0)
  let τCLM : A →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass τ
  let d₂ : ℂ → ℂ → A := fun z w ↦ deriv (fun μ ↦ g z μ) w
  let kernel : ℝ → ℂ := fun θ ↦
    Complex.exp (θ * Complex.I) * Complex.I * (Complex.exp (θ * Complex.I) ^ 2)⁻¹
  have hkernel_cont : Continuous kernel := by
    refine ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).mul ?_
    refine Continuous.inv₀ ?_ fun θ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _)
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).pow 2
  have hd₂_cont : Continuous (Function.uncurry d₂) := by
    have heq : Function.uncurry d₂ = fun p : ℂ × ℂ ↦
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ : ℝ in 0..2 * Real.pi, kernel θ • g p.1 (p.2 + Complex.exp (θ * Complex.I)) := by
      ext ⟨z, w⟩
      exact snd_deriv_eq_cauchy_integral hg_snd z w
    rw [heq]
    refine continuous_const.smul ?_
    have hint_cont : Continuous fun q : (ℂ × ℂ) × ℝ ↦
        kernel q.2 • g q.1.1 (q.1.2 + Complex.exp (q.2 * Complex.I)) :=
      (hkernel_cont.comp continuous_snd).smul
        (hg_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))))
    exact contDiff_zero.mp ((contDiff_zero.mpr hint_cont).parametric_intervalIntegral)
  have hd₂_diff_fst (w : ℂ) : Differentiable ℂ fun z ↦ d₂ z w := by
    have hint_diff : Differentiable ℂ fun z : ℂ ↦
        ∫ θ : ℝ in 0..2 * Real.pi, kernel θ • g z (w + Complex.exp (θ * Complex.I)) := by
      refine differentiable_parametric_intervalIntegral ?_ ?_
      · exact (hkernel_cont.comp continuous_snd).smul
          (hg_cont.comp (continuous_fst.prodMk (continuous_const.add
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))))
      · intro θ
        exact (differentiable_const (kernel θ)).smul (hg_fst (w + Complex.exp (θ * Complex.I)))
    have heq : (fun z ↦ d₂ z w) = fun z : ℂ ↦
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ : ℝ in 0..2 * Real.pi, kernel θ • g z (w + Complex.exp (θ * Complex.I)) := by
      ext z; exact snd_deriv_eq_cauchy_integral hg_snd z w
    rw [heq]
    exact hint_diff.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹
  let ψ₂ : ℂ → ℂ → ℂ := fun z w ↦ τCLM (Ring.inverse (g z w) * d₂ z w)
  have hinv_cont : Continuous fun p : ℂ × ℂ ↦ Ring.inverse (g p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z, w⟩
    have hca : ContinuousAt (fun x : A ↦ Ring.inverse x) (Function.uncurry g (z, w)) := by
      change ContinuousAt (fun x : A ↦ Ring.inverse x) (g z w)
      rw [← IsUnit.unit_spec (hg_unit z w)]
      exact NormedRing.inverse_continuousAt (hg_unit z w).unit
    exact hca.comp (hg_cont.continuousAt : ContinuousAt (Function.uncurry g) (z, w))
  have hψ₂_cont : Continuous (Function.uncurry ψ₂) :=
    τCLM.continuous.comp (hinv_cont.mul hd₂_cont)
  have hψ₂_diff_fst (w : ℂ) : Differentiable ℂ fun z ↦ ψ₂ z w :=
    τCLM.differentiable.comp (((hg_fst w).inverse (fun z ↦ hg_unit z w)).mul (hd₂_diff_fst w))
  let h : ℂ → ℂ → ℂ := fun z μ ↦ H₁ z + ∫ s : ℝ in 0..1, μ * ψ₂ z ((s : ℂ) * μ)
  have hh_fst (μ : ℂ) : Differentiable ℂ fun z ↦ h z μ := by
    refine hH₁_diff.add (differentiable_parametric_intervalIntegral ?_ fun s ↦
      (hψ₂_diff_fst ((s : ℂ) * μ)).const_mul μ)
    exact continuous_const.mul (hψ₂_cont.comp (continuous_fst.prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hh_snd_and_re (z : ℂ) :
      (Differentiable ℂ fun μ ↦ h z μ) ∧ ∀ μ : ℂ, (h z μ).re = traceLogAbs τ (g z μ) := by
    obtain ⟨H₂, hH₂_diff, hH₂_0, -, hH₂_re⟩ :=
      exists_entire_re_eq_traceLogAbs hτ (hg_snd z) (fun μ ↦ hg_unit z μ)
    have hH₂_deriv (w : ℂ) : HasDerivAt H₂ (ψ₂ z w) w := by
      obtain ⟨Φ, hΦ_an, hΦ_deriv, hΦ_re⟩ :=
        exists_analyticAt_lift_traceLogAbs hτ (hg_snd z) (fun μ ↦ hg_unit z μ) w
      let Δ : ℂ → ℂ := fun ζ ↦ H₂ ζ - Φ ζ
      have hΔ_an : AnalyticAt ℂ Δ w := (hH₂_diff.analyticAt w).sub hΦ_an
      have hΔ_re_ev : ∀ᶠ ζ in 𝓝 w, (Δ ζ).re = 0 := by
        filter_upwards [hΦ_re] with ζ hζ
        have hζ' : (Φ ζ).re = traceLogAbs τ (g z ζ) := hζ
        change (H₂ ζ - Φ ζ).re = 0
        rw [Complex.sub_re, hH₂_re ζ, hζ', sub_self]
      obtain ⟨r, hr_pos, hΔ_ball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (hΔ_an.eventually_analyticAt.and hΔ_re_ev)
      have hΔ_deriv0 : deriv Δ w = 0 := by
        have hre_zero (ζ : ℂ) (hζ : ζ ∈ Metric.ball w r) : (Δ ζ).re = 0 := (hΔ_ball ζ hζ).2
        have hF_real : HasFDerivAt Δ
            (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Δ w)).restrictScalars ℝ) w := by
          have h0 := (hΔ_an.differentiableAt.hasDerivAt).hasFDerivAt.restrictScalars ℝ
          convert h0 using 1; ext v; simp
        have hd_real : HasDerivAt (fun t : ℝ ↦ Δ (w + t)) (deriv Δ w) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ)) 1 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w
          have hF0 : HasFDerivAt Δ (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Δ w)).restrictScalars ℝ)
              (w + ((0 : ℝ) : ℂ)) := by simpa using hF_real
          have hcomp : HasDerivAt (Δ ∘ fun t : ℝ ↦ w + (t : ℂ)) (deriv Δ w) 0 :=
            (hF0.comp (0 : ℝ) h1).hasDerivAt.congr_deriv (by
              simp [ContinuousLinearMap.smulRight_apply])
          exact hcomp
        have hd_imag : HasDerivAt (fun t : ℝ ↦ Δ (w + (t : ℂ) * Complex.I))
            (Complex.I * deriv Δ w) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) Complex.I 0 := by
            simpa using
              ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add w
          have hF0 : HasFDerivAt Δ (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Δ w)).restrictScalars ℝ)
              (w + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hF_real
          have hcomp : HasDerivAt (Δ ∘ fun t : ℝ ↦ w + (t : ℂ) * Complex.I)
              (Complex.I * deriv Δ w) 0 :=
            (hF0.comp (0 : ℝ) h1).hasDerivAt.congr_deriv (by
              simp [ContinuousLinearMap.smulRight_apply])
          exact hcomp
        have hre1_ev : (fun t : ℝ ↦ (Δ (w + t)).re) =ᶠ[𝓝 0] fun _ ↦ 0 := by
          have htend : Tendsto (fun t : ℝ ↦ w + (t : ℂ)) (𝓝 0) (𝓝 (w + ((0 : ℝ) : ℂ))) :=
            (continuous_const.add Complex.continuous_ofReal).continuousAt.tendsto
          have htend' : Tendsto (fun t : ℝ ↦ w + (t : ℂ)) (𝓝 0) (𝓝 w) := by simpa using htend
          filter_upwards [htend'.eventually (Metric.ball_mem_nhds w hr_pos)] with t ht
          exact hre_zero _ ht
        have hre2_ev : (fun t : ℝ ↦ (Δ (w + (t : ℂ) * Complex.I)).re) =ᶠ[𝓝 0] fun _ ↦ 0 := by
          have htend : Tendsto (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) (𝓝 0)
              (𝓝 (w + ((0 : ℝ) : ℂ) * Complex.I)) :=
            (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto
          have htend' : Tendsto (fun t : ℝ ↦ w + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 w) := by
            simpa using htend
          filter_upwards [htend'.eventually (Metric.ball_mem_nhds w hr_pos)] with t ht
          exact hre_zero _ ht
        have hre_d1 : (deriv Δ w).re = 0 :=
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_real).congr_of_eventuallyEq
            hre1_ev.symm |>.unique (hasDerivAt_const 0 0)
        have hre_d2 : (Complex.I * deriv Δ w).re = 0 :=
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_imag).congr_of_eventuallyEq
            hre2_ev.symm |>.unique (hasDerivAt_const 0 0)
        have him_d1 : (deriv Δ w).im = 0 := by
          rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
            neg_eq_zero] at hre_d2
          exact hre_d2
        exact Complex.ext hre_d1 him_d1
      have hH₂_hasDeriv := (hH₂_diff w).hasDerivAt
      have hΔ_hasDeriv : HasDerivAt Δ (deriv H₂ w - τ (↑(hg_unit z w).unit⁻¹ * d₂ z w)) w :=
        hH₂_hasDeriv.fun_sub hΦ_deriv
      have heq_d : deriv H₂ w = ψ₂ z w := by
        have hsub0 : deriv H₂ w - τ (↑(hg_unit z w).unit⁻¹ * d₂ z w) = 0 := by
          rw [← hΔ_deriv0]; exact hΔ_hasDeriv.deriv.symm
        have hinv : Ring.inverse (g z w) = ↑(hg_unit z w).unit⁻¹ := by
          conv_lhs => rw [← IsUnit.unit_spec (hg_unit z w), Ring.inverse_unit]
        rw [sub_eq_zero.mp hsub0]; simp [ψ₂, τCLM, hinv]
      rwa [← heq_d]
    have hint_eq (μ : ℂ) : (∫ s : ℝ in 0..1, μ * ψ₂ z ((s : ℂ) * μ)) = H₂ μ - H₂ 0 := by
      have hpath_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ H₂ ((t : ℂ) * μ)) (μ * ψ₂ z ((s : ℂ) * μ)) s := by
        intro s _
        have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * μ) μ s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const μ
        have hF := (hH₂_deriv ((s : ℂ) * μ)).hasFDerivAt.restrictScalars ℝ
        change HasDerivAt (H₂ ∘ fun t : ℝ ↦ (t : ℂ) * μ) (μ * ψ₂ z ((s : ℂ) * μ)) s
        exact (hF.comp s hγ).hasDerivAt.congr_deriv (by simp)
      have hint_int : IntervalIntegrable (fun s : ℝ ↦ μ * ψ₂ z ((s : ℂ) * μ)) volume 0 1 :=
        (continuous_const.mul (hψ₂_cont.comp (continuous_const.prodMk
          (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 1
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hpath_deriv hint_int
    have hh_eq : (fun μ ↦ h z μ) = fun μ ↦ H₁ z + (H₂ μ - H₂ 0) := by
      ext μ; dsimp [h]; rw [hint_eq μ]
    refine ⟨?_, fun μ ↦ ?_⟩
    · rw [hh_eq]; exact (differentiable_const (H₁ z)).add (hH₂_diff.sub_const (H₂ 0))
    · change (H₁ z + ∫ s : ℝ in 0..1, μ * ψ₂ z ((s : ℂ) * μ)).re = traceLogAbs τ (g z μ)
      rw [hint_eq μ, Complex.add_re, Complex.sub_re, hH₁_re z, hH₂_re μ, hH₂_0,
        Complex.ofReal_re, add_sub_cancel]
  refine ⟨h, hh_fst, fun z ↦ (hh_snd_and_re z).1, ?_, fun z μ ↦ (hh_snd_and_re z).2 μ⟩
  simp [h, hH₁_0]

/-- **Separately Entire Two-Variable Primitive**: if $g : \mathbb{C} \to \mathbb{C} \to A$ is
jointly complex-differentiable (`Differentiable ℂ (Function.uncurry g)`) and takes invertible
values everywhere, then for any tracial state $\tau : A \to \mathbb{C}$ there exists
$h : \mathbb{C} \to \mathbb{C} \to \mathbb{C}$ complex-differentiable in each variable separately
with $h(0, 0) = \tau(\log |g(0, 0)|)$ and $\mathrm{Re}\,h(z, \mu) = \tau(\log |g(z, \mu)|)$ for
all $z, \mu \in \mathbb{C}$. -/
theorem exists_separately_entire_re_eq_traceLogAbs [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {g : ℂ → ℂ → A} (hg : Differentiable ℂ (Function.uncurry g))
    (hg_unit : ∀ z μ : ℂ, IsUnit (g z μ)) :
    ∃ h : ℂ → ℂ → ℂ, (∀ μ : ℂ, Differentiable ℂ fun z ↦ h z μ) ∧
      (∀ z : ℂ, Differentiable ℂ fun μ ↦ h z μ) ∧
      h 0 0 = (traceLogAbs τ (g 0 0) : ℂ) ∧
      ∀ z μ : ℂ, (h z μ).re = traceLogAbs τ (g z μ) :=
  exists_separately_entire_re_eq_traceLogAbs_of_continuous hτ
    (fun μ ↦ hg.comp (differentiable_id.prodMk (differentiable_const μ)))
    (fun z ↦ hg.comp ((differentiable_const z).prodMk differentiable_id))
    hg.continuous hg_unit

end HarmonicAndEntirePrimitives

/-! ### Borel–Carathéodory linear-real-part rigidity (`[Aup96, Lemma 3.2]`) -/

section BorelCaratheodoryLinearRigidity

/-- **Borel–Carathéodory Linear-Real-Part Rigidity**: every entire function
$F : \mathbb{C} \to \mathbb{C}$ whose real part satisfies a linear upper growth bound
$\mathrm{Re}\,F(z) \le C_0 + C_1 \|z\|$ for all $z \in \mathbb{C}$ is affine,
$F(z) = F(0) + F'(0) z$. -/
theorem entire_eq_affine_of_re_le_linear {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hbound : ∃ C₀ C₁ : ℝ, ∀ z : ℂ, (F z).re ≤ C₀ + C₁ * ‖z‖) (z : ℂ) :
    F z = F 0 + deriv F 0 * z := by
  obtain ⟨C₀, C₁, hC⟩ := hbound
  let G : ℂ → ℂ := fun w ↦ F w - F 0
  have hG_diff : Differentiable ℂ G := hF.sub_const (F 0)
  have hG0 : G 0 = 0 := sub_self _
  have hG_deriv0 : deriv G 0 = deriv F 0 := deriv_sub_const (f := F) (F 0)
  let A₀ : ℝ := max (C₀ - (F 0).re) 1
  let A₁ : ℝ := max C₁ 1
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_re (w : ℂ) : (G w).re ≤ A₀ + A₁ * ‖w‖ := by
    have hw := hC w
    have h1 : C₀ - (F 0).re ≤ A₀ := le_max_left _ _
    have h2 : C₁ * ‖w‖ ≤ A₁ * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
    change (F w - F 0).re ≤ A₀ + A₁ * ‖w‖
    rw [Complex.sub_re]
    linarith
  have hG_norm (w : ℂ) : ‖G w‖ ≤ 2 * A₀ + 4 * A₁ * ‖w‖ := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [hG0, norm_zero, mul_zero, add_zero]; linarith
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let R : ℝ := 2 * ‖w‖
      let M : ℝ := A₀ + A₁ * R
      have hR_pos : 0 < R := by positivity
      have hM_pos : 0 < M := by positivity
      have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
      have hmaps : Set.MapsTo G (Metric.ball 0 R) {ζ : ℂ | ζ.re ≤ M} := by
        intro ζ hζ
        rw [Set.mem_ofPred_eq]
        have hζ_lt : ‖ζ‖ < R := by simpa [Metric.mem_ball] using hζ
        calc
          (G ζ).re ≤ A₀ + A₁ * ‖ζ‖ := hG_re ζ
          _ ≤ A₀ + A₁ * R := by gcongr
          _ = M := rfl
      have hbc := Complex.borelCaratheodory_zero hM_pos hG_diff.differentiableOn hmaps
        hR_pos hw_ball hG0
      have hR_sub : R - ‖w‖ = ‖w‖ := by dsimp [R]; ring
      rw [hR_sub, mul_div_cancel_right₀ _ hw_pos.ne'] at hbc
      calc ‖G w‖ ≤ 2 * M := hbc
        _ = 2 * A₀ + 4 * A₁ * ‖w‖ := by dsimp [M, R]; ring
  let G₁ : ℂ → ℂ := dslope G 0
  have hG₁_diff : Differentiable ℂ G₁ :=
    fun w ↦ ((hG_diff.analyticAt w).dslope 0).differentiableAt
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hG₁_diff.continuous.continuousOn
  have hG₁_bdd : Bornology.IsBounded (Set.range G₁) := by
    rw [Metric.isBounded_range_iff]
    refine ⟨2 * max B (2 * A₀ + 4 * A₁), fun w y ↦ ?_⟩
    have hnorm_le (u : ℂ) : ‖G₁ u‖ ≤ max B (2 * A₀ + 4 * A₁) := by
      by_cases hu_ball : u ∈ Metric.closedBall (0 : ℂ) 1
      · exact (hB u hu_ball).trans (le_max_left _ _)
      · have hu_gt : 1 < ‖u‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hu_ball
        have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu_gt
        have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
        have hG₁_u : G₁ u = G u / u := by
          change dslope G 0 u = G u / u
          rw [dslope_of_ne G hu_ne, slope_def_field, hG0, sub_zero, sub_zero]
        have hle : ‖G₁ u‖ ≤ 2 * A₀ + 4 * A₁ := by
          rw [hG₁_u, norm_div]
          calc ‖G u‖ / ‖u‖ ≤ (2 * A₀ + 4 * A₁ * ‖u‖) / ‖u‖ := by gcongr; exact hG_norm u
            _ = 2 * A₀ / ‖u‖ + 4 * A₁ := by rw [add_div, mul_div_cancel_right₀ _ hu_pos.ne']
            _ ≤ 2 * A₀ / 1 + 4 * A₁ := by gcongr
            _ = 2 * A₀ + 4 * A₁ := by ring
        exact hle.trans (le_max_right _ _)
    rw [dist_eq_norm]
    calc ‖G₁ w - G₁ y‖ ≤ ‖G₁ w‖ + ‖G₁ y‖ := norm_sub_le _ _
      _ ≤ max B (2 * A₀ + 4 * A₁) + max B (2 * A₀ + 4 * A₁) := add_le_add (hnorm_le w) (hnorm_le y)
      _ = 2 * max B (2 * A₀ + 4 * A₁) := by ring
  have hG₁_const : G₁ z = G₁ 0 := hG₁_diff.apply_eq_apply_of_bounded hG₁_bdd z 0
  have hrel := sub_smul_dslope G 0 z
  rw [sub_zero, smul_eq_mul] at hrel
  have hrel' : z * G₁ 0 = F z - F 0 := by rw [← hG₁_const]; simpa [G₁, G, hG0] using hrel
  have hG₁_0 : G₁ 0 = deriv F 0 := by change dslope G 0 0 = deriv F 0; rw [dslope_same, hG_deriv0]
  rw [hG₁_0] at hrel'
  calc F z = F 0 + (F z - F 0) := (add_sub_cancel _ _).symm
    _ = F 0 + deriv F 0 * z := by rw [← hrel', mul_comm]

end BorelCaratheodoryLinearRigidity

/-! ### Non-commutative $M_2(\mathbb{C})$ benchmark witnesses -/

section MatrixFinTwoWitnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete non-vacuity and evaluation witness on the non-commutative finite $C^*$-algebra
$M_2(\mathbb{C})$ equipped with its faithful normalized trace $\tau_2$: for every
$X \in M_2(\mathbb{C})$, $g_{\tau_2}(e^X) = \frac{1}{2}\mathrm{Re}\,\mathrm{tr}(X)$, and for every
$A \in M_2(\mathbb{C})$, $\lambda \mapsto g_{\tau_2}(e^{\lambda A})$ is harmonic on $\mathbb{C}$. -/
theorem traceLogAbs_normalizedTrace_finTwo_exp_and_harmonic
    (X A₀ : Matrix (Fin 2) (Fin 2) ℂ) (z₀ : ℂ) :
    traceLogAbs (Matrix.normalizedTrace 2) (NormedSpace.exp X) =
        ((Matrix.normalizedTrace 2 X).re) ∧
      HarmonicAt
        (fun z : ℂ ↦ traceLogAbs (Matrix.normalizedTrace 2) (NormedSpace.exp (z • A₀))) z₀ := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
    .restrictScalars ℚ ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  have htr : (Matrix.normalizedTrace 2).IsTracialState := Matrix.isTracialState_normalizedTrace 2
  have hfaith : (Matrix.normalizedTrace 2).IsFaithful := Matrix.isFaithful_normalizedTrace 2
  refine ⟨?_, ?_⟩
  · simpa using traceLogAbs_mul_exp htr isUnit_one X
  · refine harmonicAt_traceLogAbs_of_isFaithful ⟨htr, hfaith⟩
      (differentiable_exp_smul_const ℂ A₀) (fun z ↦ NormedSpace.isUnit_exp (z • A₀)) z₀

end MatrixFinTwoWitnesses

end Papers.arxiv_2301_00208
