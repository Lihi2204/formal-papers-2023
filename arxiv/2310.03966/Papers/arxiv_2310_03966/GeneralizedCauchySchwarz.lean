module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh and Hamid Reza Moradi,
   "Numerical radius bounds via the Euclidean operator radius and norm", arXiv:2310.03966 (v1),
   https://arxiv.org/abs/2310.03966. Original paper copyright (c) 2023 Mohammad Sababheh and Hamid
   Reza Moradi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Generalized Cauchy–Schwarz Inequality, Hermitian Vector Angles, and Numerical Radius Bounds

Formalization in Lean under standard Lean axioms of Section 2.1 ("The generalized Cauchy-Schwarz
inequality") of Mohammad Sababheh and Hamid Reza Moradi, *Numerical radius bounds via the
Euclidean operator radius and norm* (`arXiv:2310.03966v1`).

In the source paper, the inner product $\langle u, v \rangle_{\mathrm{paper}}$ is linear in the
first argument and conjugate-linear in the second argument, whereas Mathlib's `⟪u, v⟫_𝕜` is
conjugate-linear in the first argument and linear in the second argument
($\langle u, v \rangle_{\mathrm{paper}} = \langle v, u \rangle_{\mathbb{k}}$). Inside norms the
two orders coincide (`‖⟪u, v⟫_𝕜‖ = ‖⟪v, u⟫_𝕜‖`), while linear combinations such as
$\langle x, y \rangle_{\mathrm{paper}} y + \langle x, z \rangle_{\mathrm{paper}} z$ translate to
`⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z`. Vector-level inequalities and Hermitian angle inequalities are
proved at natural `RCLike 𝕜` generality, and Hilbert-space operator modulus inequalities are
proved for bounded operators `T : H →L[ℂ] H`.

## Main declarations

- `Papers.arxiv_2310_03966.norm_inner_sq_add_le`,
  `Papers.arxiv_2310_03966.norm_inner_unit_sq_add_le`: generalized Cauchy–Schwarz inequality for
  three vectors and its unit-vector specialization.
- `Papers.arxiv_2310_03966.norm_inner_le_of_generalized_cauchy_schwarz`,
  `Papers.arxiv_2310_03966.norm_inner_sq_add_le_of_inner_eq_zero`: recovery of the classical
  Cauchy–Schwarz inequality at `z = y` and orthogonal specialization `⟪y, z⟫_𝕜 = 0`.
- `Papers.arxiv_2310_03966.norm_inner_sq_add_le_norm_mul_norm_smul_add`,
  `Papers.arxiv_2310_03966.norm_inner_unit_sq_add_le_norm_smul_add`: sharper intermediate norm
  bounds prior to expanding `‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖ ^ 2`.
- `Papers.arxiv_2310_03966.hermitianVecAngle` (with `hermitianVecAngle_def`,
  `hermitianVecAngle_comm`, `hermitianVecAngle_nonneg`, `hermitianVecAngle_le_pi_div_two`,
  `hermitianVecAngle_self`, `cos_hermitianVecAngle`, `hermitianVecAngle_eq_pi_div_two_iff`,
  `hermitianVecAngle_eq_vecAngle`), `Papers.arxiv_2310_03966.cos_hermitianVecAngle_mul_le`:
  Hermitian angle in `[0, π / 2]`, identification with `Submodule.vecAngle`, and three-vector
  cosine bound.
- `Papers.arxiv_2310_03966.norm_inner_apply_self_le_half_sqrt_modulus_sq_add`,
  `Papers.arxiv_2310_03966.numericalRadius_sq_le_quarter_norm_modulus_sq_add_half_sq`:
  unit-vector quadratic-form bound and the operator numerical radius bound
  `w(T) ^ 2 ≤ (1 / 4) * ‖|T| ^ 2 + |T†| ^ 2‖ + (1 / 2) * w(T ^ 2)`.
- `Papers.arxiv_2310_03966.exists_hermitianVecAngle_eq_pi_div_two_finTwo`,
  `Papers.arxiv_2310_03966.exists_norm_inner_sq_add_lt_finTwo`,
  `Papers.arxiv_2310_03966.jordanShiftFinTwo_numericalRadius_sq_eq_and_lt`: concrete non-vacuity
  and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

`main.tex` (`arXiv:2310.03966v1`, Section 2.1, lines 179–266):
- Lemma 2.1 (`\label{1}`, eqs. `\eqref{5}` and `\eqref{4}`) →
  `Papers.arxiv_2310_03966.norm_inner_sq_add_le`,
  `Papers.arxiv_2310_03966.norm_inner_unit_sq_add_le`.
- Remark 2.1 (i)–(ii) →
  `Papers.arxiv_2310_03966.norm_inner_le_of_generalized_cauchy_schwarz`,
  `Papers.arxiv_2310_03966.norm_inner_sq_add_le_of_inner_eq_zero`.
- Remark 2.2 (eqs. `\eqref{26}` and `\eqref{27}`) →
  `Papers.arxiv_2310_03966.norm_inner_sq_add_le_norm_mul_norm_smul_add`,
  `Papers.arxiv_2310_03966.norm_inner_unit_sq_add_le_norm_smul_add`.
- Hermitian angle eq. `\eqref{6}` and Corollary 2.1 →
  `Papers.arxiv_2310_03966.hermitianVecAngle`,
  `Papers.arxiv_2310_03966.cos_hermitianVecAngle`,
  `Papers.arxiv_2310_03966.hermitianVecAngle_eq_vecAngle`,
  `Papers.arxiv_2310_03966.cos_hermitianVecAngle_mul_le`.
- Remark 2.3 and eq. `\eqref{29}` →
  `Papers.arxiv_2310_03966.norm_inner_apply_self_le_half_sqrt_modulus_sq_add`,
  `Papers.arxiv_2310_03966.numericalRadius_sq_le_quarter_norm_modulus_sq_add_half_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03966

open InnerProductSpace ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate

/-! ### Generalized Cauchy–Schwarz Inequality and Immediate Consequences -/

section GeneralizedCauchySchwarz

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma inner_smul_add_eq_norm_sq_add (x y z : H) :
    ⟪x, ⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z⟫_𝕜 =
      ((‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm y x,
    ← inner_conj_symm z x, RCLike.conj_mul, RCLike.conj_mul, RCLike.ofReal_add,
    RCLike.ofReal_pow, RCLike.ofReal_pow]

private lemma norm_inner_sq_add_le_aux (x y z : H) :
    ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤ ‖x‖ * ‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖ := by
  have hnn : 0 ≤ ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 := by positivity
  calc ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2
      = ‖((‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
    _ = ‖⟪x, ⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z⟫_𝕜‖ := by
        rw [inner_smul_add_eq_norm_sq_add]
    _ ≤ ‖x‖ * ‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖ := norm_inner_le_norm _ _

/-- **Generalized Cauchy–Schwarz inequality**: for any vectors `x, y, z` in an inner product space
over `ℝ` or `ℂ`, `‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2` is bounded above by
`‖x‖ * √(‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 * ‖z‖ ^ 2 +
  2 * ‖⟪x, y⟫_𝕜‖ * ‖⟪x, z⟫_𝕜‖ * ‖⟪y, z⟫_𝕜‖)`. -/
theorem norm_inner_sq_add_le (x y z : H) :
    ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤
      ‖x‖ * √(‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 * ‖z‖ ^ 2 +
        2 * ‖⟪x, y⟫_𝕜‖ * ‖⟪x, z⟫_𝕜‖ * ‖⟪y, z⟫_𝕜‖) := by
  have hsq : ‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖ ^ 2 ≤
      ‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 * ‖z‖ ^ 2 +
        2 * ‖⟪x, y⟫_𝕜‖ * ‖⟪x, z⟫_𝕜‖ * ‖⟪y, z⟫_𝕜‖ := by
    rw [norm_add_sq (𝕜 := 𝕜), norm_smul, norm_smul, norm_inner_symm y x, norm_inner_symm z x,
      mul_pow, mul_pow]
    have hcross : RCLike.re ⟪⟪y, x⟫_𝕜 • y, ⟪z, x⟫_𝕜 • z⟫_𝕜 ≤
        ‖⟪x, y⟫_𝕜‖ * ‖⟪x, z⟫_𝕜‖ * ‖⟪y, z⟫_𝕜‖ := by
      refine (RCLike.re_le_norm _).trans_eq ?_
      rw [inner_smul_left, inner_smul_right, inner_conj_symm, norm_mul, norm_mul,
        norm_inner_symm z x, ← mul_assoc]
    linarith
  exact (norm_inner_sq_add_le_aux x y z).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (norm_nonneg x))

/-- Unit-vector specialization of the generalized Cauchy–Schwarz inequality: for all `x, y : H`
and every unit vector `e : H` (`‖e‖ = 1`), `‖⟪x, e⟫_𝕜‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2` is bounded above by
`√(‖⟪x, e⟫_𝕜‖ ^ 2 * ‖x‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 +
  2 * ‖⟪x, e⟫_𝕜‖ * ‖⟪y, e⟫_𝕜‖ * ‖⟪x, y⟫_𝕜‖)`. -/
theorem norm_inner_unit_sq_add_le (x y : H) {e : H} (he : ‖e‖ = 1) :
    ‖⟪x, e⟫_𝕜‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2 ≤
      √(‖⟪x, e⟫_𝕜‖ ^ 2 * ‖x‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 +
        2 * ‖⟪x, e⟫_𝕜‖ * ‖⟪y, e⟫_𝕜‖ * ‖⟪x, y⟫_𝕜‖) := by
  have h := norm_inner_sq_add_le (𝕜 := 𝕜) e x y
  rwa [norm_inner_symm e x, norm_inner_symm e y, he, one_mul] at h

/-- Specializing `norm_inner_sq_add_le` to `z = y` directly recovers the classical Cauchy–Schwarz
inequality `‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_inner_le_of_generalized_cauchy_schwarz (x y : H) :
    ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ := by
  have h := norm_inner_sq_add_le (𝕜 := 𝕜) x y y
  have hyy : ‖⟪y, y⟫_𝕜‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖y‖)]
  have hrad : ‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 +
      2 * ‖⟪x, y⟫_𝕜‖ * ‖⟪x, y⟫_𝕜‖ * ‖⟪y, y⟫_𝕜‖ = (2 * ‖⟪x, y⟫_𝕜‖ * ‖y‖) ^ 2 := by
    rw [hyy]; ring
  rw [hrad, Real.sqrt_sq (by positivity)] at h
  by_contra hlt
  push Not at hlt
  have hxy_pos : 0 < ‖⟪x, y⟫_𝕜‖ := lt_of_le_of_lt (mul_nonneg (norm_nonneg x) (norm_nonneg y)) hlt
  nlinarith

/-- Orthogonal specialization of `norm_inner_sq_add_le`: whenever `⟪y, z⟫_𝕜 = 0`,
`‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤
  ‖x‖ * √(‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 * ‖z‖ ^ 2)`. -/
theorem norm_inner_sq_add_le_of_inner_eq_zero (x : H) {y z : H} (hyz : ⟪y, z⟫_𝕜 = 0) :
    ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤
      ‖x‖ * √(‖⟪x, y⟫_𝕜‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 * ‖z‖ ^ 2) := by
  have h := norm_inner_sq_add_le (𝕜 := 𝕜) x y z
  rwa [hyz, norm_zero, mul_zero, add_zero] at h

/-- Intermediate vector-combination refinement of the generalized Cauchy–Schwarz inequality:
`‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤ ‖x‖ * ‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖`. -/
theorem norm_inner_sq_add_le_norm_mul_norm_smul_add (x y z : H) :
    ‖⟪x, y⟫_𝕜‖ ^ 2 + ‖⟪x, z⟫_𝕜‖ ^ 2 ≤ ‖x‖ * ‖⟪y, x⟫_𝕜 • y + ⟪z, x⟫_𝕜 • z‖ :=
  norm_inner_sq_add_le_aux x y z

/-- Unit-vector specialization of `norm_inner_sq_add_le_norm_mul_norm_smul_add`: for `‖e‖ = 1`,
`‖⟪x, e⟫_𝕜‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2 ≤ ‖⟪x, e⟫_𝕜 • x + ⟪y, e⟫_𝕜 • y‖`. -/
theorem norm_inner_unit_sq_add_le_norm_smul_add (x y : H) {e : H} (he : ‖e‖ = 1) :
    ‖⟪x, e⟫_𝕜‖ ^ 2 + ‖⟪y, e⟫_𝕜‖ ^ 2 ≤ ‖⟪x, e⟫_𝕜 • x + ⟪y, e⟫_𝕜 • y‖ := by
  have h := norm_inner_sq_add_le_norm_mul_norm_smul_add (𝕜 := 𝕜) e x y
  rwa [norm_inner_symm e x, norm_inner_symm e y, he, one_mul] at h

/-! ### Hermitian Vector Angle and Three-Vector Cosine Inequality -/

/-- The Hermitian angle `arccos (‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖)) ∈ [0, π / 2]` between two vectors
`a` and `b` in an inner product space over `ℝ` or `ℂ`. -/
noncomputable def hermitianVecAngle (a b : H) : ℝ :=
  Real.arccos (‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖))

/-- Definitional expansion of `hermitianVecAngle`. -/
theorem hermitianVecAngle_def (a b : H) :
    hermitianVecAngle (𝕜 := 𝕜) a b = Real.arccos (‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖)) := by rfl

/-- Symmetry of the Hermitian vector angle. -/
theorem hermitianVecAngle_comm (a b : H) :
    hermitianVecAngle (𝕜 := 𝕜) a b = hermitianVecAngle (𝕜 := 𝕜) b a := by
  rw [hermitianVecAngle_def, hermitianVecAngle_def, norm_inner_symm, mul_comm ‖a‖ ‖b‖]

/-- The Hermitian vector angle is nonnegative. -/
theorem hermitianVecAngle_nonneg (a b : H) : 0 ≤ hermitianVecAngle (𝕜 := 𝕜) a b :=
  Real.arccos_nonneg _

/-- The Hermitian vector angle is at most `π / 2`. -/
theorem hermitianVecAngle_le_pi_div_two (a b : H) :
    hermitianVecAngle (𝕜 := 𝕜) a b ≤ Real.pi / 2 := by
  rw [hermitianVecAngle_def, Real.arccos]
  linarith [Real.arcsin_nonneg.mpr
    (div_nonneg (norm_nonneg ⟪a, b⟫_𝕜) (mul_nonneg (norm_nonneg a) (norm_nonneg b)))]

/-- The Hermitian angle of a nonzero vector with itself is zero. -/
@[simp, grind =]
theorem hermitianVecAngle_self {a : H} (ha : a ≠ 0) :
    hermitianVecAngle (𝕜 := 𝕜) a a = 0 := by
  have hprod_ne : ‖a‖ * ‖a‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr ha)
  have haa : ‖⟪a, a⟫_𝕜‖ = ‖a‖ * ‖a‖ := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖a‖), sq]
  rw [hermitianVecAngle_def, haa, div_self hprod_ne, Real.arccos_one]

/-- For nonzero vectors `a, b : H`, the cosine of `hermitianVecAngle a b` equals
`‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖)` with strictly positive denominator `0 < ‖a‖ * ‖b‖`. -/
theorem cos_hermitianVecAngle {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.cos (hermitianVecAngle (𝕜 := 𝕜) a b) = ‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖) := by
  have hpos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hle1 : ‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖) ≤ 1 := (div_le_one hpos).mpr (norm_inner_le_norm a b)
  have hnn : 0 ≤ ‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖) := div_nonneg (norm_nonneg _) hpos.le
  exact Real.cos_arccos (by linarith) hle1

/-- Two nonzero vectors have Hermitian angle `π / 2` if and only if they are orthogonal. -/
@[simp, grind =]
theorem hermitianVecAngle_eq_pi_div_two_iff {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    hermitianVecAngle (𝕜 := 𝕜) a b = Real.pi / 2 ↔ ⟪a, b⟫_𝕜 = 0 := by
  have hpos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  constructor
  · intro h
    have hcos := cos_hermitianVecAngle (𝕜 := 𝕜) ha hb
    rw [h, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at hcos
    exact norm_eq_zero.mp (hcos.resolve_right hpos.ne')
  · intro hab
    rw [hermitianVecAngle_def, hab, norm_zero, zero_div, Real.arccos_zero]

/-- For nonzero vectors `a, b : H`, `hermitianVecAngle a b` coincides with the one-dimensional
principal angle `Submodule.vecAngle 𝕜 a b` between `𝕜 ∙ a` and `𝕜 ∙ b`. -/
theorem hermitianVecAngle_eq_vecAngle {a b : H} (ha : a ≠ 0) (hb : b ≠ 0) :
    hermitianVecAngle (𝕜 := 𝕜) a b = Submodule.vecAngle 𝕜 a b := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb2_ne : ((‖b‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hb_pos).ne'
  set p : H := (⟪b, a⟫_𝕜 / ((‖b‖ ^ 2 : ℝ) : 𝕜)) • b
  have horth_b : ⟪b, a - p⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      div_mul_cancel₀ _ hb2_ne, sub_self]
  have hp_mem : p ∈ Submodule.span 𝕜 {b} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b))
  have hrem_mem : a - p ∈ (Submodule.span 𝕜 {b})ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth_b
  have hproj : (Submodule.span 𝕜 {b}).starProjection a = p := by
    conv_lhs => rw [show a = p + (a - p) from (add_sub_cancel p a).symm]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hrem_mem, add_zero]
  have hp_orth : ⟪p, a - p⟫_𝕜 = 0 := by
    rw [inner_smul_left, horth_b, mul_zero]
  have hpyth : ‖a‖ ^ 2 = ‖p‖ ^ 2 + ‖a - p‖ ^ 2 := by
    conv_lhs => rw [show a = p + (a - p) from (add_sub_cancel p a).symm]
    rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (a - p) hp_orth]
  have hp_norm : ‖p‖ = ‖⟪a, b⟫_𝕜‖ / ‖b‖ := by
    rw [norm_smul, norm_div, norm_inner_symm b a, RCLike.norm_ofReal,
      abs_of_pos (sq_pos_of_pos hb_pos), sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hb_pos.ne']
  set θ : ℝ := Submodule.vecAngle 𝕜 a b
  have hsin : Real.sin θ = ‖a - p‖ / ‖a‖ := by
    rw [Submodule.sin_vecAngle_eq 𝕜 ha hb, hproj]
  have hcos_sq : Real.cos θ ^ 2 = (‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖)) ^ 2 := by
    have htrig : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [htrig, hsin, div_pow, one_sub_div (sq_pos_of_pos ha_pos).ne',
      show ‖a‖ ^ 2 - ‖a - p‖ ^ 2 = ‖p‖ ^ 2 by linarith, ← div_pow, hp_norm, div_div, mul_comm ‖b‖]
  have hcos_nn : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Submodule.vecAngle_nonneg 𝕜 a b, Real.pi_pos],
        Submodule.vecAngle_le_pi_div_two 𝕜 a b⟩
  have hquot_nn : 0 ≤ ‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖) := by positivity
  have hcos_eq : Real.cos θ = ‖⟪a, b⟫_𝕜‖ / (‖a‖ * ‖b‖) :=
    (sq_eq_sq₀ hcos_nn hquot_nn).mp hcos_sq
  have harccos := congrArg Real.arccos hcos_eq
  rw [Real.arccos_cos (Submodule.vecAngle_nonneg 𝕜 a b)
    ((Submodule.vecAngle_le_pi_div_two 𝕜 a b).trans (by linarith [Real.pi_pos]))] at harccos
  exact harccos.symm

/-- **Three-vector Hermitian angle cosine inequality**: for any nonzero vectors `x, y, z : H`,
`cos Ψ_{yx} * cos Ψ_{xz} ≤
  (1 / 2) * √(cos Ψ_{yx} ^ 2 + cos Ψ_{xz} ^ 2 + 2 * cos Ψ_{yx} * cos Ψ_{xz} * cos Ψ_{zy})`. -/
theorem cos_hermitianVecAngle_mul_le {x y z : H} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) * Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z) ≤
      (1 / 2) * √(Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) ^ 2 +
        Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z) ^ 2 +
        2 * Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) *
          Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z) *
          Real.cos (hermitianVecAngle (𝕜 := 𝕜) z y)) := by
  have hnorm_unit : ∀ {a : H}, a ≠ 0 → ‖((‖a‖ : 𝕜)⁻¹) • a‖ = 1 := fun ha ↦ by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hinner_unit : ∀ {a b : H} (ha : a ≠ 0) (hb : b ≠ 0),
      ‖⟪((‖a‖ : 𝕜)⁻¹) • a, ((‖b‖ : 𝕜)⁻¹) • b⟫_𝕜‖ =
        Real.cos (hermitianVecAngle (𝕜 := 𝕜) a b) := fun {a b} ha hb ↦ by
    rw [inner_smul_left, inner_smul_right, map_inv₀, RCLike.conj_ofReal, norm_mul, norm_mul,
      norm_inv, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm, abs_norm,
      cos_hermitianVecAngle (𝕜 := 𝕜) ha hb]
    ring
  set u : H := ((‖x‖ : 𝕜)⁻¹) • x
  set v : H := ((‖y‖ : 𝕜)⁻¹) • y
  set w : H := ((‖z‖ : 𝕜)⁻¹) • z
  have h := norm_inner_sq_add_le (𝕜 := 𝕜) u v w
  rw [hnorm_unit hx, hnorm_unit hy, hnorm_unit hz, one_pow, mul_one, mul_one, one_mul,
    hinner_unit hx hy, hinner_unit hx hz, hinner_unit hy hz,
    hermitianVecAngle_comm (𝕜 := 𝕜) x y, hermitianVecAngle_comm (𝕜 := 𝕜) y z] at h
  have ham : 2 * (Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) *
      Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z)) ≤
      Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) ^ 2 +
        Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z) ^ 2 := by
    nlinarith [sq_nonneg (Real.cos (hermitianVecAngle (𝕜 := 𝕜) y x) -
      Real.cos (hermitianVecAngle (𝕜 := 𝕜) x z))]
  linarith

end GeneralizedCauchySchwarz

/-! ### Modulus-Square Numerical Radius Refinement -/

section NumericalRadiusModulusSq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma re_inner_modulus_sq_add_apply (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ = ‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 := by
  have h1 : ⟪x, (T.modulus ^ 2) x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
    rw [sq, mul_def, modulus_comp_modulus, comp_apply, adjoint_inner_right]
  have h2 : ⟪x, ((T†).modulus ^ 2) x⟫_ℂ = ⟪(T†) x, (T†) x⟫_ℂ := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, comp_apply, ← adjoint_inner_left]
  rw [add_apply, inner_add_right, h1, h2, map_add,
    norm_sq_eq_re_inner (𝕜 := ℂ) (T x), norm_sq_eq_re_inner (𝕜 := ℂ) ((T†) x)]

/-- For every bounded linear operator `T : H →L[ℂ] H` on a complete complex Hilbert space and
every unit vector `x : H` (`‖x‖ = 1`),
`‖⟪x, T x⟫_ℂ‖ ≤ (1 / 2) * √(RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ +
  2 * ‖⟪x, (T ^ 2) x⟫_ℂ‖)`. -/
theorem norm_inner_apply_self_le_half_sqrt_modulus_sq_add (T : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) :
    ‖⟪x, T x⟫_ℂ‖ ≤
      (1 / 2) * √(RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ +
        2 * ‖⟪x, (T ^ 2) x⟫_ℂ‖) := by
  have h := norm_inner_unit_sq_add_le (𝕜 := ℂ) (T x) ((T†) x) hx
  have hTx : ‖⟪T x, x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := norm_inner_symm (T x) x
  have hTadjx : ‖⟪(T†) x, x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := by rw [adjoint_inner_left]
  have hT2x : ‖⟪T x, (T†) x⟫_ℂ‖ = ‖⟪x, (T ^ 2) x⟫_ℂ‖ := by
    rw [adjoint_inner_right, ← comp_apply (f := T) (g := T), ← mul_def, ← sq, norm_inner_symm]
  rw [hTx, hTadjx, hT2x] at h
  set B : ℝ := RCLike.re ⟪x, (T.modulus ^ 2 + (T†).modulus ^ 2) x⟫_ℂ + 2 * ‖⟪x, (T ^ 2) x⟫_ℂ‖
  have hrad : ‖⟪x, T x⟫_ℂ‖ ^ 2 * ‖T x‖ ^ 2 + ‖⟪x, T x⟫_ℂ‖ ^ 2 * ‖(T†) x‖ ^ 2 +
      2 * ‖⟪x, T x⟫_ℂ‖ * ‖⟪x, T x⟫_ℂ‖ * ‖⟪x, (T ^ 2) x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ ^ 2 * B := by
    dsimp only [B]
    rw [re_inner_modulus_sq_add_apply]
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖⟪x, T x⟫_ℂ‖ := lt_of_le_of_lt (by positivity) hlt
  nlinarith [Real.sqrt_nonneg B]

/-- For every bounded linear operator `T : H →L[ℂ] H` on a complete complex Hilbert space,
`T.numericalRadius ^ 2 ≤ (1 / 4) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ +
  (1 / 2) * (T ^ 2).numericalRadius`. -/
theorem numericalRadius_sq_le_quarter_norm_modulus_sq_add_half_sq (T : H →L[ℂ] H) :
    T.numericalRadius ^ 2 ≤
      (1 / 4) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ + (1 / 2) * (T ^ 2).numericalRadius := by
  set S : H →L[ℂ] H := T.modulus ^ 2 + (T†).modulus ^ 2
  set R : ℝ := (1 / 4) * ‖S‖ + (1 / 2) * (T ^ 2).numericalRadius
  have hR_nn : 0 ≤ R := add_nonneg (by positivity) (mul_nonneg (by positivity)
    (T ^ 2).numericalRadius_nonneg)
  have hw_le : T.numericalRadius ≤ √R := by
    rw [T.numericalRadius_le_iff (Real.sqrt_nonneg R)]
    intro x hx
    have hpt := norm_inner_apply_self_le_half_sqrt_modulus_sq_add T hx
    have hS_le : RCLike.re ⟪x, S x⟫_ℂ ≤ ‖S‖ := by
      refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm x (S x)).trans ?_
      simpa [hx] using mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
    have hT2_le : ‖⟪x, (T ^ 2) x⟫_ℂ‖ ≤ (T ^ 2).numericalRadius := by
      simpa [hx] using (T ^ 2).norm_inner_apply_self_le_numericalRadius x
    have h4R : RCLike.re ⟪x, S x⟫_ℂ + 2 * ‖⟪x, (T ^ 2) x⟫_ℂ‖ ≤ 4 * R := by
      dsimp only [R]; linarith
    calc ‖⟪x, T x⟫_ℂ‖
        ≤ (1 / 2) * √(RCLike.re ⟪x, S x⟫_ℂ + 2 * ‖⟪x, (T ^ 2) x⟫_ℂ‖) := hpt
      _ ≤ (1 / 2) * √(4 * R) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4R) (by positivity)
      _ = √R := by
          have hsqrt4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          rw [Real.sqrt_mul (by positivity), hsqrt4]
          ring
  exact (pow_le_pow_left₀ T.numericalRadius_nonneg hw_le 2).trans_eq (Real.sq_sqrt hR_nn)

end NumericalRadiusModulusSq

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section FinTwoWitnesses

private lemma ne_smul_of_norm_inner_sq_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (h : ‖⟪u, v⟫_ℂ‖ ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2) (c : ℂ) :
    u ≠ c • v := by
  rintro rfl
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
    ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖v‖), norm_smul] at h
  linarith [show (‖c‖ * ‖v‖ ^ 2) ^ 2 = (‖c‖ * ‖v‖) ^ 2 * ‖v‖ ^ 2 by ring]

/-- Orthogonal coordinate vectors on `EuclideanSpace ℂ (Fin 2)` attaining
`hermitianVecAngle = Real.pi / 2`. -/
theorem exists_hermitianVecAngle_eq_pi_div_two_finTwo :
    ∃ a b : EuclideanSpace ℂ (Fin 2),
      a ≠ 0 ∧ b ≠ 0 ∧ ⟪a, b⟫_ℂ = 0 ∧ hermitianVecAngle (𝕜 := ℂ) a b = Real.pi / 2 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have hn : ‖e₀‖ = 1 := horth.1 0
    rw [h, norm_zero] at hn; exact zero_ne_one hn
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have hn : ‖e₁‖ = 1 := horth.1 1
    rw [h, norm_zero] at hn; exact zero_ne_one hn
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  exact ⟨e₀, e₁, he₀_ne, he₁_ne, he₀₁,
    (hermitianVecAngle_eq_pi_div_two_iff (𝕜 := ℂ) he₀_ne he₁_ne).mpr he₀₁⟩

/-- Pairwise non-collinear, pairwise non-orthogonal vectors on `EuclideanSpace ℂ (Fin 2)`
satisfying strict inequality in `norm_inner_sq_add_le` (`5 < √26`). -/
theorem exists_norm_inner_sq_add_lt_finTwo :
    ∃ x y z : EuclideanSpace ℂ (Fin 2),
      ⟪x, y⟫_ℂ ≠ 0 ∧ ⟪x, z⟫_ℂ ≠ 0 ∧ ⟪y, z⟫_ℂ ≠ 0 ∧
      (∀ c : ℂ, x ≠ c • y) ∧ (∀ c : ℂ, x ≠ c • z) ∧ (∀ c : ℂ, y ≠ c • z) ∧
      ‖⟪x, y⟫_ℂ‖ ^ 2 + ‖⟪x, z⟫_ℂ‖ ^ 2 <
        ‖x‖ * √(‖⟪x, y⟫_ℂ‖ ^ 2 * ‖y‖ ^ 2 + ‖⟪x, z⟫_ℂ‖ ^ 2 * ‖z‖ ^ 2 +
          2 * ‖⟪x, y⟫_ℂ‖ * ‖⟪x, z⟫_ℂ‖ * ‖⟪y, z⟫_ℂ‖) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0, RCLike.ofReal_one, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1, RCLike.ofReal_one, one_pow]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  let x : EuclideanSpace ℂ (Fin 2) := e₀
  let y : EuclideanSpace ℂ (Fin 2) := e₀ + e₁
  let z : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • e₀ - e₁
  have hxy : ⟪x, y⟫_ℂ = 1 := by
    change ⟪e₀, e₀ + e₁⟫_ℂ = 1
    rw [inner_add_right, h00, h01, add_zero]
  have hxz : ⟪x, z⟫_ℂ = 2 := by
    change ⟪e₀, (2 : ℂ) • e₀ - e₁⟫_ℂ = 2
    rw [inner_sub_right, inner_smul_right, h00, h01, mul_one, sub_zero]
  have hyz : ⟪y, z⟫_ℂ = 1 := by
    change ⟪e₀ + e₁, (2 : ℂ) • e₀ - e₁⟫_ℂ = 1
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      h00, h01, h10, h11]
    norm_num
  have hx_norm : ‖x‖ = 1 := horth.1 0
  have hy_sq : ‖y‖ ^ 2 = 2 := by
    change ‖e₀ + e₁‖ ^ 2 = 2
    rw [norm_add_sq (𝕜 := ℂ), horth.1 0, horth.1 1, h01, map_zero, mul_zero]
    norm_num
  have hz_sq : ‖z‖ ^ 2 = 5 := by
    change ‖(2 : ℂ) • e₀ - e₁‖ ^ 2 = 5
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, horth.1 0, horth.1 1, inner_smul_left, h01, mul_zero,
      map_zero, mul_zero]
    norm_num
  have hn_xy : ‖⟪x, y⟫_ℂ‖ = 1 := by rw [hxy, norm_one]
  have hn_xz : ‖⟪x, z⟫_ℂ‖ = 2 := by rw [hxz]; norm_num
  have hn_yz : ‖⟪y, z⟫_ℂ‖ = 1 := by rw [hyz, norm_one]
  refine ⟨x, y, z, by rw [hxy]; exact one_ne_zero, by rw [hxz]; norm_num,
    by rw [hyz]; exact one_ne_zero,
    ne_smul_of_norm_inner_sq_lt (by rw [hn_xy, hx_norm, hy_sq]; norm_num),
    ne_smul_of_norm_inner_sq_lt (by rw [hn_xz, hx_norm, hz_sq]; norm_num),
    ne_smul_of_norm_inner_sq_lt (by rw [hn_yz, hy_sq, hz_sq]; norm_num), ?_⟩
  rw [hn_xy, hn_xz, hn_yz, hx_norm, hy_sq, hz_sq, one_mul]
  calc (1 : ℝ) ^ 2 + 2 ^ 2 = 5 := by norm_num
    _ = √((5 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ < √(1 ^ 2 * 2 + 2 ^ 2 * 5 + 2 * 1 * 2 * 1) :=
        Real.sqrt_lt_sqrt (by positivity) (by norm_num)

end FinTwoWitnesses

section FinTwoWitness

/-- On `EuclideanSpace ℂ (Fin 2)`, the nilpotent shift `jordanShiftFinTwo` attains exact equality
`1 / 4` in `numericalRadius_sq_le_quarter_norm_modulus_sq_add_half_sq`, strictly improving on the
bound `(1 / 2) * ‖jordanShiftFinTwo.modulus ^ 2 + (jordanShiftFinTwo†).modulus ^ 2‖ = 1 / 2`. -/
theorem jordanShiftFinTwo_numericalRadius_sq_eq_and_lt :
    jordanShiftFinTwo.numericalRadius ^ 2 =
        (1 / 4) * ‖jordanShiftFinTwo.modulus ^ 2 + (jordanShiftFinTwo†).modulus ^ 2‖ +
          (1 / 2) * (jordanShiftFinTwo ^ 2).numericalRadius ∧
      (1 / 4) * ‖jordanShiftFinTwo.modulus ^ 2 + (jordanShiftFinTwo†).modulus ^ 2‖ +
          (1 / 2) * (jordanShiftFinTwo ^ 2).numericalRadius <
        (1 / 2) * ‖jordanShiftFinTwo.modulus ^ 2 + (jordanShiftFinTwo†).modulus ^ 2‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0, RCLike.ofReal_one, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1, RCLike.ofReal_one, one_pow]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have he₀ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₀, x⟫_ℂ = x.ofLp 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ∀ x : EuclideanSpace ℂ (Fin 2), ⟪e₁, x⟫_ℂ = x.ofLp 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e₁]
  have hJ_sq : jordanShiftFinTwo ^ 2 = 0 := by
    ext x i
    rw [sq, mul_def, comp_apply, jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, h10, mul_zero, zero_smul, zero_apply]
  have hJ_adj : jordanShiftFinTwo† = InnerProductSpace.rankOne ℂ e₁ e₀ := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne]
  have hmod_sum :
      jordanShiftFinTwo.modulus ^ 2 + (jordanShiftFinTwo†).modulus ^ 2 = 1 := by
    rw [sq, sq, mul_def, mul_def, modulus_comp_modulus, modulus_comp_modulus, adjoint_adjoint]
    ext x i
    simp only [add_apply, comp_apply, one_apply_eq_self]
    rw [hJ_adj, jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right, h00, h11,
      mul_one, mul_one, he₀, he₁]
    fin_cases i <;> simp [e₁]
  rw [numericalRadius_jordanShiftFinTwo, hmod_sum, hJ_sq, numericalRadius_zero, norm_one]
  norm_num

end FinTwoWitness

end Papers.arxiv_2310_03966
