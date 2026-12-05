module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Tariq Osman, "Bounds
   for smooth theta sums with rational parameters", arXiv:2306.11119v2,
   https://arxiv.org/abs/2306.11119v2, DOI: https://doi.org/10.1016/j.jnt.2024.10.002. Original
   paper copyright (c) 2023 Francesco Cellarosi, Tariq Osman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Modular
public import PaperLib.NumberTheory.Modular.LevelTwoDomain

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Smooth Theta Sums with Rational Parameters

This module sets up the core algebraic and analytic objects of Cellarosi and Osman's paper
*Bounds for Smooth Theta Sums with Rational Parameters* (`arXiv:2306.11119`):

- The additive character `eChar`, integer lattice embeddings into `EuclideanSpace ℝ (Fin k)`, and
  the closest-integer Euclidean distance `distToInt`.
- The standard symplectic form `symplecticForm`, the Heisenberg group `HeisenbergRk k`, and its
  Schrödinger representation `schrodingerOp`.
- The special affine linear group `AffineSL2 k` (`SL(2, ℝ) ⋉ ℝ^{2k}`), its Iwasawa factors
  `iwasawaN`, `iwasawaA`, `iwasawaK`, the geodesic and horocycle flows `geodesicFlow` and
  `horocycleFlow`, its action `affineAct` on `ℍ × ℝ × (ℝ^k × ℝ^k)`, and the discrete subgroups
  `DeltaGroup k` and `GammaGroup k`.
- The projective Shale–Weil rotation transform `phiTransform`, the regularity norm `kappaNorm` and
  predicate `IsRegularCutoff`, the generalized quadratic Weyl sum `thetaSum`, the Jacobi theta
  modulus `thetaMod`, and the horocycle-lift identities relating `thetaSum` to `thetaMod`.

## Main declarations

- `eChar`, `intVec`, `halfVec`, `distToInt`, `distToInt_eq_round`, `distToInt_pos_iff`.
- `symplecticForm`, `HeisenbergRk`, `heisenberg_decomp`, `schrodingerOp`, `schrodingerOp_mul`.
- `sl2ActVec`, `AffineSL2`, `iwasawaN`, `iwasawaA`, `iwasawaK`, `iwasawa_decomp`,
  `geodesicFlow`, `horocycleFlow`, `affineAct`, `DeltaGroup`, `GammaGroup`,
  `GammaGroup_le_DeltaGroup`.
- `shaleWeilN`, `shaleWeilA`, `phiTransform`, `kappaWeight`, `kappaNorm`, `IsRegularCutoff`.
- `thetaSum`, `thetaMod`, `thetaMod_horocycle_eq_thetaSum`, `thetaMod_shift_eq_thetaSum`,
  `thetaMod_shift_coord_eq_thetaSum`.

## Source correspondence

- `introduction.tex`: `\eqref{def:S_N^f(x,alpha,beta)-intro}`.
- `background_material-01.tex`:
  `\eqref{eq:symplectic-form-omega}`–`\eqref{schrodinger-001}`,
  `\eqref{spkr-r2k-law}`–`\eqref{def-S_eta}`, `\eqref{unit-tangent-bundle-action}`,
  `\eqref{action-of-G-on-h-times-R2}`, `\eqref{def-Gamma_theta}`.
- `uniform-bounds-v1.tex`: `\eqref{closest-integer-vector}`.
- `key-ingredients.tex`:
  `\eqref{geodesic-def}`–`\eqref{SfN-to-Theta-f}`, `\eqref{f-to-f_N}`–`\eqref{4-19}`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11119

open Complex Real MeasureTheory UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups RealInnerProductSpace

/-! ### Additive Character `e(x) = exp(2πix)` -/

/-- The standard additive character `e(x) = exp(2πix)`. -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

theorem eChar_def (x : ℝ) : eChar x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

@[simp]
theorem eChar_zero : eChar 0 = 1 := by
  simp [eChar]

theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  simp only [eChar, ← Complex.exp_neg]
  congr 1; push_cast; ring

theorem eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * (eChar y)⁻¹ := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg]

@[simp]
theorem eChar_int (n : ℤ) : eChar (n : ℝ) = 1 := by
  rw [eChar, Complex.ofReal_intCast,
    show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = n * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

@[simp]
theorem eChar_one : eChar 1 = 1 := by
  simpa using eChar_int 1

@[simp]
theorem eChar_add_int (x : ℝ) (n : ℤ) : eChar (x + n) = eChar x := by
  rw [eChar_add, eChar_int, mul_one]

@[simp]
theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar, show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eChar_ne_zero (x : ℝ) : eChar x ≠ 0 :=
  Complex.exp_ne_zero _

/-! ### Integer Lattice Embeddings and Closest-Integer Distance -/

/-- Embed an integer tuple `n : Fin k → ℤ` into `EuclideanSpace ℝ (Fin k)`. -/
def intVec {k : ℕ} (n : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ (n i : ℝ))

@[simp]
theorem intVec_apply {k : ℕ} (n : Fin k → ℤ) (i : Fin k) : intVec n i = (n i : ℝ) := rfl

@[simp]
theorem intVec_zero {k : ℕ} : intVec (0 : Fin k → ℤ) = 0 := by
  ext i; simp [intVec]

theorem intVec_add {k : ℕ} (m n : Fin k → ℤ) : intVec (m + n) = intVec m + intVec n := by
  ext i; simp [intVec]

theorem intVec_sub {k : ℕ} (m n : Fin k → ℤ) : intVec (m - n) = intVec m - intVec n := by
  ext i; simp [intVec]

theorem intVec_neg {k : ℕ} (n : Fin k → ℤ) : intVec (-n) = -intVec n := by
  ext i; simp [intVec]

theorem intVec_injective {k : ℕ} : Function.Injective (@intVec k) := by
  intro m n h
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v i) h
  simpa [intVec] using hi

/-- The constant vector `(1/2, ..., 1/2) ∈ EuclideanSpace ℝ (Fin k)`. -/
noncomputable def halfVec (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))

@[simp]
theorem halfVec_apply (k : ℕ) (i : Fin k) : halfVec k i = 1 / 2 := rfl

/-- The inner product of two integer lattice vectors is an integer. -/
theorem inner_intVec_intVec {k : ℕ} (m n : Fin k → ℤ) :
    inner ℝ (intVec m) (intVec n) = ((∑ i : Fin k, m i * n i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [intVec, mul_comm]

@[simp]
theorem eChar_inner_intVec {k : ℕ} (m n : Fin k → ℤ) :
    eChar (inner ℝ (intVec m) (intVec n)) = 1 := by
  rw [inner_intVec_intVec, eChar_int]

/-- For every `n : Fin k → ℤ`, `1/2 * ‖n‖^2 + ⟪n, s⟫` is an integer, since `n_i^2 + n_i` is even. -/
theorem half_norm_sq_add_inner_halfVec_int {k : ℕ} (n : Fin k → ℤ) :
    ∃ z : ℤ, (1 / 2 : ℝ) * ‖intVec n‖ ^ 2 + inner ℝ (intVec n) (halfVec k) = (z : ℝ) := by
  refine ⟨∑ i : Fin k, (n i * (n i + 1)) / 2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heven : (2 : ℤ) ∣ n i * (n i + 1) := Int.even_mul_succ_self (n i) |>.two_dvd
  have hdiv : (((n i * (n i + 1)) / 2 : ℤ) : ℝ) = ((n i : ℝ) * ((n i : ℝ) + 1)) / 2 := by
    have hmul : (2 : ℤ) * ((n i * (n i + 1)) / 2) = n i * (n i + 1) :=
      Int.mul_ediv_cancel' heven
    have hmulR : (2 : ℝ) * (((n i * (n i + 1)) / 2 : ℤ) : ℝ) =
        (n i : ℝ) * ((n i : ℝ) + 1) := by exact_mod_cast hmul
    linarith
  rw [hdiv]
  simp only [intVec_apply, halfVec_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  ring

/-- The closest-integer vector to `v ∈ EuclideanSpace ℝ (Fin k)` via coordinatewise rounding. -/
noncomputable def roundVec {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Fin k → ℤ :=
  fun i ↦ round (v i)

@[simp]
theorem roundVec_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    roundVec v i = round (v i) := rfl

/-- The Euclidean distance `θ_k(v) = min_{n ∈ ℤ^k} ‖n - v‖` from `v` to the integer lattice. -/
noncomputable def distToInt {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sInf (Set.range fun n : Fin k → ℤ ↦ ‖intVec n - v‖)

theorem distToInt_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    distToInt v = sInf (Set.range fun n : Fin k → ℤ ↦ ‖intVec n - v‖) := rfl

private lemma abs_round_sub_le (x : ℝ) (m : ℤ) : |(round x : ℝ) - x| ≤ |(m : ℝ) - x| := by
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  rw [abs_sub_comm] at h1
  by_contra hlt
  push Not at hlt
  have hlt' : |(m : ℝ) - x| < 1 / 2 := lt_of_lt_of_le hlt h1
  have hdiff : |(m : ℝ) - (round x : ℝ)| < 1 := by
    have htri : |(m : ℝ) - (round x : ℝ)| ≤ |(m : ℝ) - x| + |x - (round x : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le ((m : ℝ) - x) (x - (round x : ℝ))
    rw [abs_sub_comm x (round x : ℝ)] at htri
    linarith
  have hdiff_int : |(m - round x : ℤ)| < 1 := by
    have : ((|(m - round x : ℤ)| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hdiff
    exact_mod_cast this
  have hzero : m - round x = 0 := Int.abs_lt_one_iff.mp hdiff_int
  have heq : m = round x := sub_eq_zero.mp hzero
  subst heq
  exact lt_irrefl _ hlt

/-- Coordinatewise rounding minimizes the Euclidean distance to the integer lattice. -/
theorem norm_roundVec_sub_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (n : Fin k → ℤ) :
    ‖intVec (roundVec v) - v‖ ≤ ‖intVec n - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, intVec_apply, roundVec, Real.norm_eq_abs]
  exact sq_le_sq.mpr (by simpa [abs_abs] using abs_round_sub_le (v i) (n i))

/-- `distToInt v` equals the explicit distance to `intVec (roundVec v)`. -/
theorem distToInt_eq_round {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    distToInt v = ‖intVec (roundVec v) - v‖ := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩ ⟨roundVec v, rfl⟩
  · refine le_csInf ⟨‖intVec 0 - v‖, 0, rfl⟩ ?_
    rintro _ ⟨n, rfl⟩
    exact norm_roundVec_sub_le v n

theorem distToInt_nonneg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : 0 ≤ distToInt v := by
  rw [distToInt_eq_round]; exact norm_nonneg _

theorem distToInt_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (n : Fin k → ℤ) :
    distToInt v ≤ ‖intVec n - v‖ := by
  rw [distToInt_eq_round]; exact norm_roundVec_sub_le v n

theorem distToInt_pos_iff {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    0 < distToInt v ↔ ∀ n : Fin k → ℤ, v ≠ intVec n := by
  rw [distToInt_eq_round, norm_pos_iff, sub_ne_zero]
  constructor
  · intro h n hvn
    have h0 : ‖intVec (roundVec v) - v‖ ≤ 0 := by
      have hle := norm_roundVec_sub_le v n
      rwa [show intVec n - v = 0 from sub_eq_zero.mpr hvn.symm, norm_zero] at hle
    exact h (sub_eq_zero.mp (norm_le_zero_iff.mp h0))
  · intro h heq
    exact h (roundVec v) heq.symm

@[simp]
theorem distToInt_add_intVec {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (m : Fin k → ℤ) :
    distToInt (v + intVec m) = distToInt v := by
  apply le_antisymm
  · calc distToInt (v + intVec m)
        ≤ ‖intVec (roundVec v + m) - (v + intVec m)‖ := distToInt_le _ _
      _ = ‖intVec (roundVec v) - v‖ := by rw [intVec_add]; abel_nf
      _ = distToInt v := (distToInt_eq_round v).symm
  · calc distToInt v
        ≤ ‖intVec (roundVec (v + intVec m) - m) - v‖ := distToInt_le _ _
      _ = ‖intVec (roundVec (v + intVec m)) - (v + intVec m)‖ := by rw [intVec_sub]; abel_nf
      _ = distToInt (v + intVec m) := (distToInt_eq_round _).symm

@[simp]
theorem distToInt_neg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    distToInt (-v) = distToInt v := by
  apply le_antisymm
  · calc distToInt (-v)
        ≤ ‖intVec (-roundVec v) - (-v)‖ := distToInt_le _ _
      _ = ‖-(intVec (roundVec v) - v)‖ := by rw [intVec_neg]; abel_nf
      _ = ‖intVec (roundVec v) - v‖ := norm_neg _
      _ = distToInt v := (distToInt_eq_round v).symm
  · calc distToInt v
        ≤ ‖intVec (-roundVec (-v)) - v‖ := distToInt_le _ _
      _ = ‖-(intVec (roundVec (-v)) - (-v))‖ := by rw [intVec_neg]; abel_nf
      _ = ‖intVec (roundVec (-v)) - (-v)‖ := norm_neg _
      _ = distToInt (-v) := (distToInt_eq_round (-v)).symm

/-! ### Symplectic Form and Heisenberg Group `ℍ(ℝ^k)` -/

/-- The standard symplectic form `ω((ξ₁, ξ₂), (ξ₁', ξ₂')) = ξ₁ · ξ₂' - ξ₁' · ξ₂` on `ℝ^{2k}`. -/
noncomputable def symplecticForm {k : ℕ}
    (ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  inner ℝ ξ.1 ξ'.2 - inner ℝ ξ'.1 ξ.2

theorem symplecticForm_def {k : ℕ}
    (ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm ξ ξ' = inner ℝ ξ.1 ξ'.2 - inner ℝ ξ'.1 ξ.2 := rfl

@[simp]
theorem symplecticForm_self {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm ξ ξ = 0 := by
  simp [symplecticForm]

theorem symplecticForm_skew {k : ℕ}
    (ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm ξ' ξ = -symplecticForm ξ ξ' := by
  simp [symplecticForm, sub_eq_add_neg]

theorem symplecticForm_add_left {k : ℕ}
    (a b c : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm (a + b) c = symplecticForm a c + symplecticForm b c := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  ring

theorem symplecticForm_add_right {k : ℕ}
    (a b c : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm a (b + c) = symplecticForm a b + symplecticForm a c := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  ring

/-- The Heisenberg group `ℍ(ℝ^k) = ℝ^{2k} × ℝ` with symplectic multiplication law
`(ξ, ζ)(ξ', ζ') = (ξ + ξ', ζ + ζ' + (1/2) ω(ξ, ξ'))`. -/
@[ext]
structure HeisenbergRk (k : ℕ) where
  /-- First vector component `ξ₁ ∈ ℝ^k`. -/
  xi₁ : EuclideanSpace ℝ (Fin k)
  /-- Second vector component `ξ₂ ∈ ℝ^k`. -/
  xi₂ : EuclideanSpace ℝ (Fin k)
  /-- Central coordinate `ζ ∈ ℝ`. -/
  zeta : ℝ

noncomputable instance instGroupHeisenbergRk {k : ℕ} : Group (HeisenbergRk k) where
  mul g h :=
    ⟨g.xi₁ + h.xi₁, g.xi₂ + h.xi₂,
      g.zeta + h.zeta + (1 / 2) * symplecticForm (g.xi₁, g.xi₂) (h.xi₁, h.xi₂)⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.xi₁, -g.xi₂, -g.zeta⟩
  mul_assoc a b c := by
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change a.zeta + b.zeta + (1 / 2) * symplecticForm (a.xi₁, a.xi₂) (b.xi₁, b.xi₂) +
          c.zeta + (1 / 2) * symplecticForm (a.xi₁ + b.xi₁, a.xi₂ + b.xi₂) (c.xi₁, c.xi₂) =
        a.zeta + (b.zeta + c.zeta + (1 / 2) * symplecticForm (b.xi₁, b.xi₂) (c.xi₁, c.xi₂)) +
          (1 / 2) * symplecticForm (a.xi₁, a.xi₂) (b.xi₁ + c.xi₁, b.xi₂ + c.xi₂)
      simp only [symplecticForm, inner_add_left, inner_add_right]
      ring
  one_mul a := by
    ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + a.zeta + (1 / 2) * symplecticForm (0, 0) (a.xi₁, a.xi₂) = a.zeta
      simp [symplecticForm]
  mul_one a := by
    ext
    · exact add_zero _
    · exact add_zero _
    · change a.zeta + 0 + (1 / 2) * symplecticForm (a.xi₁, a.xi₂) (0, 0) = a.zeta
      simp [symplecticForm]
  inv_mul_cancel a := by
    ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -a.zeta + a.zeta + (1 / 2) * symplecticForm (-a.xi₁, -a.xi₂) (a.xi₁, a.xi₂) = 0
      simp only [symplecticForm, inner_neg_left, inner_neg_right]
      ring

@[simp]
theorem HeisenbergRk.mul_xi₁ {k : ℕ} (g h : HeisenbergRk k) : (g * h).xi₁ = g.xi₁ + h.xi₁ := rfl

@[simp]
theorem HeisenbergRk.mul_xi₂ {k : ℕ} (g h : HeisenbergRk k) : (g * h).xi₂ = g.xi₂ + h.xi₂ := rfl

@[simp]
theorem HeisenbergRk.mul_zeta {k : ℕ} (g h : HeisenbergRk k) :
    (g * h).zeta = g.zeta + h.zeta + (1 / 2) * symplecticForm (g.xi₁, g.xi₂) (h.xi₁, h.xi₂) := rfl

@[simp]
theorem HeisenbergRk.one_xi₁ {k : ℕ} : (1 : HeisenbergRk k).xi₁ = 0 := rfl

@[simp]
theorem HeisenbergRk.one_xi₂ {k : ℕ} : (1 : HeisenbergRk k).xi₂ = 0 := rfl

@[simp]
theorem HeisenbergRk.one_zeta {k : ℕ} : (1 : HeisenbergRk k).zeta = 0 := rfl

/-- The canonical factorization
`((ξ₁, ξ₂), ζ) = ((ξ₁, 0), 0) * ((0, ξ₂), 0) * ((0, 0), ζ - ξ₁·ξ₂/2)`. -/
theorem heisenberg_decomp {k : ℕ} (h : HeisenbergRk k) :
    h = ⟨h.xi₁, 0, 0⟩ * ⟨0, h.xi₂, 0⟩ * ⟨0, 0, h.zeta - inner ℝ h.xi₁ h.xi₂ / 2⟩ := by
  ext <;> simp [symplecticForm]; ring

/-- The Schrödinger representation `W(h)` of `ℍ(ℝ^k)` acting on functions `ℝ^k → ℂ`. -/
noncomputable def schrodingerOp {k : ℕ} (h : HeisenbergRk k)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) : ℂ :=
  eChar (h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ w) * f (w - h.xi₂)

theorem schrodingerOp_def {k : ℕ} (h : HeisenbergRk k)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    schrodingerOp h f w =
      eChar (h.zeta - (1 / 2) * inner ℝ h.xi₁ h.xi₂ + inner ℝ h.xi₁ w) * f (w - h.xi₂) := rfl

@[simp]
theorem schrodingerOp_xi₁ {k : ℕ} (ξ₁ : EuclideanSpace ℝ (Fin k))
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    schrodingerOp ⟨ξ₁, 0, 0⟩ f w = eChar (inner ℝ ξ₁ w) * f w := by
  simp [schrodingerOp]

@[simp]
theorem schrodingerOp_xi₂ {k : ℕ} (ξ₂ : EuclideanSpace ℝ (Fin k))
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    schrodingerOp ⟨0, ξ₂, 0⟩ f w = f (w - ξ₂) := by
  simp [schrodingerOp]

@[simp]
theorem schrodingerOp_zeta {k : ℕ} (ζ : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    schrodingerOp ⟨0, 0, ζ⟩ f w = eChar ζ * f w := by
  simp [schrodingerOp]

@[simp]
theorem schrodingerOp_one {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    schrodingerOp (1 : HeisenbergRk k) f = f := by
  ext w; simp [schrodingerOp]

/-- The Schrödinger representation satisfies `W(g * h) = W(g) ∘ W(h)`. -/
theorem schrodingerOp_mul {k : ℕ} (g h : HeisenbergRk k)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    schrodingerOp (g * h) f w = schrodingerOp g (schrodingerOp h f) w := by
  simp only [schrodingerOp, HeisenbergRk.mul_xi₁, HeisenbergRk.mul_xi₂, HeisenbergRk.mul_zeta,
    symplecticForm, ← mul_assoc, ← eChar_add, sub_sub]
  congr 2
  simp only [inner_add_left, inner_add_right, inner_sub_right]
  ring

@[simp]
theorem norm_schrodingerOp {k : ℕ} (h : HeisenbergRk k)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    ‖schrodingerOp h f w‖ = ‖f (w - h.xi₂)‖ := by
  simp [schrodingerOp]

/-! ### `SL(2, ℝ)` Action, Special Affine Group `G = SL(2, ℝ) ⋉ ℝ^{2k}`, and Iwasawa Factors -/

/-- Action of `SL(2, ℝ)` on `ℝ^k × ℝ^k` via the diagonal embedding `SL(2, ℝ) ↪ Sp(k, ℝ)`. -/
noncomputable def sl2ActVec {k : ℕ} (M : SL(2, ℝ))
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
  (M 0 0 • ξ.1 + M 0 1 • ξ.2, M 1 0 • ξ.1 + M 1 1 • ξ.2)

@[simp]
theorem sl2ActVec_fst {k : ℕ} (M : SL(2, ℝ))
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    (sl2ActVec M ξ).1 = M 0 0 • ξ.1 + M 0 1 • ξ.2 := rfl

@[simp]
theorem sl2ActVec_snd {k : ℕ} (M : SL(2, ℝ))
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    (sl2ActVec M ξ).2 = M 1 0 • ξ.1 + M 1 1 • ξ.2 := rfl

@[simp]
theorem sl2ActVec_one {k : ℕ} (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    sl2ActVec 1 ξ = ξ := by
  ext i <;> simp [sl2ActVec]

theorem sl2ActVec_mul {k : ℕ} (M N : SL(2, ℝ))
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    sl2ActVec (M * N) ξ = sl2ActVec M (sl2ActVec N ξ) := by
  ext i <;>
    simp only [sl2ActVec_fst, sl2ActVec_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem sl2ActVec_add {k : ℕ} (M : SL(2, ℝ))
    (ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    sl2ActVec M (ξ + ξ') = sl2ActVec M ξ + sl2ActVec M ξ' := by
  ext i <;> simp [sl2ActVec] <;> ring

@[simp]
theorem sl2ActVec_zero {k : ℕ} (M : SL(2, ℝ)) :
    sl2ActVec M (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) = 0 := by
  ext i <;> simp [sl2ActVec]

theorem sl2ActVec_neg {k : ℕ} (M : SL(2, ℝ))
    (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    sl2ActVec M (-ξ) = -sl2ActVec M ξ := by
  ext i <;> simp [sl2ActVec] <;> ring

/-- The `SL(2, ℝ)` action preserves the standard symplectic form. -/
theorem symplecticForm_sl2ActVec {k : ℕ} (M : SL(2, ℝ))
    (ξ ξ' : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    symplecticForm (sl2ActVec M ξ) (sl2ActVec M ξ') = symplecticForm ξ ξ' := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  simp only [symplecticForm, sl2ActVec_fst, sl2ActVec_snd, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  have h1 : inner ℝ ξ'.1 ξ.1 = inner ℝ ξ.1 ξ'.1 := real_inner_comm _ _
  have h2 : inner ℝ ξ'.2 ξ.1 = inner ℝ ξ.1 ξ'.2 := real_inner_comm _ _
  have h3 : inner ℝ ξ'.1 ξ.2 = inner ℝ ξ.2 ξ'.1 := real_inner_comm _ _
  have h4 : inner ℝ ξ'.2 ξ.2 = inner ℝ ξ.2 ξ'.2 := real_inner_comm _ _
  rw [h1, h2, h3, h4]
  linear_combination (inner ℝ ξ.1 ξ'.2 - inner ℝ ξ.2 ξ'.1) * hdet

/-- The special affine linear group `G = SL(2, ℝ) ⋉ ℝ^{2k}` with multiplication
`(M; ξ)(M'; ξ') = (M M'; ξ + M · ξ')`. -/
@[ext]
structure AffineSL2 (k : ℕ) where
  /-- The `SL(2, ℝ)` matrix component. -/
  mat : SL(2, ℝ)
  /-- The translation component `ξ = (ξ₁, ξ₂) ∈ ℝ^k × ℝ^k`. -/
  vec : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)

noncomputable instance instGroupAffineSL2 {k : ℕ} : Group (AffineSL2 k) where
  mul g h := ⟨g.mat * h.mat, g.vec + sl2ActVec g.mat h.vec⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.mat⁻¹, -sl2ActVec g.mat⁻¹ g.vec⟩
  mul_assoc a b c := by
    ext1
    · exact mul_assoc _ _ _
    · change a.vec + sl2ActVec a.mat b.vec + sl2ActVec (a.mat * b.mat) c.vec =
        a.vec + sl2ActVec a.mat (b.vec + sl2ActVec b.mat c.vec)
      rw [sl2ActVec_add, sl2ActVec_mul, add_assoc]
  one_mul a := by
    ext1
    · exact one_mul _
    · change 0 + sl2ActVec 1 a.vec = a.vec
      rw [zero_add, sl2ActVec_one]
  mul_one a := by
    ext1
    · exact mul_one _
    · change a.vec + sl2ActVec a.mat 0 = a.vec
      rw [sl2ActVec_zero, add_zero]
  inv_mul_cancel a := by
    ext1
    · exact inv_mul_cancel _
    · change -sl2ActVec a.mat⁻¹ a.vec + sl2ActVec a.mat⁻¹ a.vec = 0
      exact neg_add_cancel _

@[simp]
theorem AffineSL2.mul_mat {k : ℕ} (g h : AffineSL2 k) : (g * h).mat = g.mat * h.mat := rfl

@[simp]
theorem AffineSL2.mul_vec {k : ℕ} (g h : AffineSL2 k) :
    (g * h).vec = g.vec + sl2ActVec g.mat h.vec := rfl

@[simp]
theorem AffineSL2.one_mat {k : ℕ} : (1 : AffineSL2 k).mat = 1 := rfl

@[simp]
theorem AffineSL2.one_vec {k : ℕ} : (1 : AffineSL2 k).vec = 0 := rfl

@[simp]
theorem AffineSL2.inv_mat {k : ℕ} (g : AffineSL2 k) : g⁻¹.mat = g.mat⁻¹ := rfl

@[simp]
theorem AffineSL2.inv_vec {k : ℕ} (g : AffineSL2 k) : g⁻¹.vec = -sl2ActVec g.mat⁻¹ g.vec := rfl

/-- The upper-triangular unipotent Iwasawa factor `n_x = [[1, x], [0, 1]] ∈ SL(2, ℝ)`. -/
def iwasawaN (x : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; simp⟩

/-- The positive diagonal Iwasawa factor `a_y = [[√y, 0], [0, (√y)⁻¹]] ∈ SL(2, ℝ)` for `y > 0`. -/
noncomputable def iwasawaA (y : ℝ) (hy : 0 < y) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => Real.sqrt y | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (Real.sqrt y)⁻¹,
    by
      rw [Matrix.det_fin_two]
      have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      simp [hne]⟩

/-- The orthogonal rotation Iwasawa factor `k_φ = [[cos φ, -sin φ], [sin φ, cos φ]] ∈ SL(2, ℝ)`. -/
noncomputable def iwasawaK (φ : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => Real.cos φ | 0, 1 => -Real.sin φ | 1, 0 => Real.sin φ | 1, 1 => Real.cos φ,
    by
      rw [Matrix.det_fin_two]
      have h := Real.cos_sq_add_sin_sq φ
      simp only [Matrix.of_apply]
      nlinarith⟩

@[simp]
theorem iwasawaN_apply (x : ℝ) (i j : Fin 2) :
    iwasawaN x i j = match i, j with | 0, 0 => 1 | 0, 1 => x | 1, 0 => 0 | 1, 1 => 1 := rfl

@[simp]
theorem iwasawaA_apply (y : ℝ) (hy : 0 < y) (i j : Fin 2) :
    iwasawaA y hy i j = match i, j with
      | 0, 0 => Real.sqrt y | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (Real.sqrt y)⁻¹ := rfl

@[simp]
theorem iwasawaK_apply (φ : ℝ) (i j : Fin 2) :
    iwasawaK φ i j = match i, j with
      | 0, 0 => Real.cos φ | 0, 1 => -Real.sin φ | 1, 0 => Real.sin φ | 1, 1 => Real.cos φ := rfl

/-- Every `M ∈ SL(2, ℝ)` admits an Iwasawa decomposition `M = n_x a_y k_φ` with `x + iy ∈ ℍ` and
`φ ∈ [0, 2π)`. -/
theorem iwasawa_decomp (M : SL(2, ℝ)) :
    ∃ (z : ℍ) (φ : ℝ), 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      M = iwasawaN z.re * iwasawaA z.im z.im_pos * iwasawaK φ := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have hr_pos : 0 < M 1 0 ^ 2 + M 1 1 ^ 2 := by
    by_contra h
    push Not at h
    have hc : M 1 0 = 0 := by nlinarith
    have hd : M 1 1 = 0 := by nlinarith
    rw [hc, hd] at hdet; norm_num at hdet
  set r := Real.sqrt (M 1 0 ^ 2 + M 1 1 ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr_pos
  have hr2 : r ^ 2 = M 1 0 ^ 2 + M 1 1 ^ 2 := Real.sq_sqrt hr_pos.le
  set z : ℍ := ⟨⟨(M 0 0 * M 1 0 + M 0 1 * M 1 1) / r ^ 2, 1 / r ^ 2⟩, by positivity⟩
  set w : ℂ := ⟨M 1 1, M 1 0⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : M 1 1 = 0 := congrArg Complex.re h0
    have h2 : M 1 0 = 0 := congrArg Complex.im h0
    rw [h1, h2] at hr_pos; norm_num at hr_pos
  have hw_norm : ‖w‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [w]
    congr 1; ring
  set φ₀ := w.arg
  set φ := if 0 ≤ φ₀ then φ₀ else φ₀ + 2 * Real.pi
  have hφ_nonneg : 0 ≤ φ := by
    by_cases h0 : 0 ≤ φ₀
    · simp [φ, h0]
    · simp only [φ, h0, ↓reduceIte]
      linarith [Complex.neg_pi_lt_arg w]
  have hφ_lt : φ < 2 * Real.pi := by
    by_cases h0 : 0 ≤ φ₀
    · simp only [φ, h0, ↓reduceIte]
      linarith [Complex.arg_le_pi w, Real.pi_pos]
    · simp only [φ, h0, ↓reduceIte]; linarith
  have hcos : Real.cos φ = M 1 1 / r := by
    have hcos0 : Real.cos φ₀ = M 1 1 / r := by
      rw [← hw_norm]; exact Complex.cos_arg hw_ne
    by_cases h0 : 0 ≤ φ₀
    · simp [φ, h0, hcos0]
    · simp [φ, h0, Real.cos_add_two_pi, hcos0]
  have hsin : Real.sin φ = M 1 0 / r := by
    have hsin0 : Real.sin φ₀ = M 1 0 / r := by
      rw [← hw_norm]; exact Complex.sin_arg w
    by_cases h0 : 0 ≤ φ₀
    · simp [φ, h0, hsin0]
    · simp [φ, h0, Real.sin_add_two_pi, hsin0]
  have hsqrt_im : Real.sqrt z.im = r⁻¹ := by
    change Real.sqrt (1 / r ^ 2) = r⁻¹
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hrp.le]
  refine ⟨z, φ, hφ_nonneg, hφ_lt, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      iwasawaN_apply, iwasawaA_apply, iwasawaK_apply, hsqrt_im, inv_inv, hcos, hsin,
      one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · change M 0 0 = r⁻¹ * (M 1 1 / r) +
      (M 0 0 * M 1 0 + M 0 1 * M 1 1) / r ^ 2 * r * (M 1 0 / r)
    have hnum : M 0 0 * r ^ 2 = M 1 1 + (M 0 0 * M 1 0 + M 0 1 * M 1 1) * M 1 0 := by
      linear_combination M 0 0 * hr2 + M 1 1 * hdet
    field_simp [hrp.ne']
    linarith
  · change M 0 1 = r⁻¹ * -(M 1 0 / r) +
      (M 0 0 * M 1 0 + M 0 1 * M 1 1) / r ^ 2 * r * (M 1 1 / r)
    have hnum : M 0 1 * r ^ 2 = -M 1 0 + (M 0 0 * M 1 0 + M 0 1 * M 1 1) * M 1 1 := by
      linear_combination M 0 1 * hr2 - M 1 0 * hdet
    field_simp [hrp.ne']
    linarith
  · change M 1 0 = r * (M 1 0 / r)
    field_simp [hrp.ne']
  · change M 1 1 = r * (M 1 1 / r)
    field_simp [hrp.ne']

/-- The geodesic flow one-parameter subgroup `Φ^t = ([[e^{-t/2}, 0], [0, e^{t/2}]]; 0)` in `G`. -/
noncomputable def geodesicFlow (k : ℕ) (t : ℝ) : AffineSL2 k :=
  ⟨iwasawaA (Real.exp (-t)) (Real.exp_pos _), 0⟩

/-- The horocycle flow one-parameter subgroup `Ψ^x = ([[1, x], [0, 1]]; 0)` in `G`. -/
def horocycleFlow (k : ℕ) (x : ℝ) : AffineSL2 k :=
  ⟨iwasawaN x, 0⟩

/-- Horocycle-geodesic conjugation identity in `AffineSL2 k`:
`(I; (α + βx, 0)) Ψ^x Φ^t = (I; (α, -β)) Ψ^x Φ^t (I; (0, e^{-t/2} β))`. -/
theorem horocycle_geodesic_shift_identity {k : ℕ} (x t : ℝ)
    (α β : EuclideanSpace ℝ (Fin k)) :
    (⟨1, (α + x • β, 0)⟩ : AffineSL2 k) * horocycleFlow k x * geodesicFlow k t =
      ⟨1, (α, -β)⟩ * horocycleFlow k x * geodesicFlow k t *
        ⟨1, (0, Real.exp (-t / 2) • β)⟩ := by
  have hsqrt : Real.sqrt (Real.exp (-t)) = Real.exp (-t / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1; ring
  have hne : Real.exp (-t / 2) ≠ 0 := (Real.exp_pos _).ne'
  ext1
  · simp [horocycleFlow, geodesicFlow]
  · ext i
    · simp only [AffineSL2.mul_vec, AffineSL2.mul_mat, horocycleFlow, geodesicFlow,
        sl2ActVec_fst, Prod.fst_add, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, zero_add,
        one_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, iwasawaN_apply,
        iwasawaA_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsqrt, mul_zero]
      field_simp [hne]
    · simp only [AffineSL2.mul_vec, AffineSL2.mul_mat, horocycleFlow, geodesicFlow,
        sl2ActVec_snd, Prod.snd_add, Prod.snd_zero, Prod.fst_zero, add_zero, zero_add, one_mul,
        SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, iwasawaN_apply,
        iwasawaA_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hsqrt,
        PiLp.zero_apply]
      field_simp [hne]
      ring

/-- Action of `G = SL(2, ℝ) ⋉ ℝ^{2k}` on the Iwasawa parameter space `ℍ × ℝ × (ℝ^k × ℝ^k)`:
`(M; v) · (z, φ; ξ) = (M · z, φ + arg(cz + d); v + M · ξ)`. -/
noncomputable def affineAct {k : ℕ} (g : AffineSL2 k)
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
  (g.mat • p.1, p.2.1 + Complex.arg (UpperHalfPlane.denom g.mat p.1),
    g.vec + sl2ActVec g.mat p.2.2)

@[simp]
theorem affineAct_fst {k : ℕ} (g : AffineSL2 k)
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    (affineAct g p).1 = g.mat • p.1 := rfl

@[simp]
theorem affineAct_angle {k : ℕ} (g : AffineSL2 k)
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    (affineAct g p).2.1 = p.2.1 + Complex.arg (UpperHalfPlane.denom g.mat p.1) := rfl

@[simp]
theorem affineAct_vec {k : ℕ} (g : AffineSL2 k)
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    (affineAct g p).2.2 = g.vec + sl2ActVec g.mat p.2.2 := rfl

@[simp]
theorem affineAct_one {k : ℕ}
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    affineAct (1 : AffineSL2 k) p = p := by
  ext1
  · simp [affineAct]
  · ext1
    · simp [affineAct, UpperHalfPlane.denom_one]
    · simp [affineAct]

/-- Compatibility of `affineAct` with multiplication in `G` (exact in `ℍ` and `ℝ^{2k}`,
and modulo `2π` in the angle coordinate). -/
theorem affineAct_mul_mod_two_pi {k : ℕ} (g h : AffineSL2 k)
    (p : ℍ × ℝ × (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))) :
    (affineAct (g * h) p).1 = (affineAct g (affineAct h p)).1 ∧
    (affineAct (g * h) p).2.2 = (affineAct g (affineAct h p)).2.2 ∧
    ∃ m : ℤ, (affineAct (g * h) p).2.1 =
      (affineAct g (affineAct h p)).2.1 + m * (2 * Real.pi) := by
  refine ⟨by simp [mul_smul], by simp [sl2ActVec_add, sl2ActVec_mul, add_assoc], ?_⟩
  simp only [affineAct_angle, AffineSL2.mul_mat, affineAct_fst]
  let z' : ℍ := h.mat • p.1
  have h1 : UpperHalfPlane.denom (toGL g.mat) (z' : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (toGL g.mat) z'
  have h2 : UpperHalfPlane.denom (toGL h.mat) (p.1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (toGL h.mat) p.1
  have hcoc : UpperHalfPlane.denom (toGL (g.mat * h.mat)) (p.1 : ℂ) =
      UpperHalfPlane.denom (toGL g.mat) (z' : ℂ) *
        UpperHalfPlane.denom (toGL h.mat) (p.1 : ℂ) := by
    have hz' : (z' : ℂ) = ((h.mat 0 0 : ℝ) * (p.1 : ℂ) + (h.mat 0 1 : ℝ)) /
        ((h.mat 1 0 : ℝ) * (p.1 : ℂ) + (h.mat 1 1 : ℝ)) := by
      change ((h.mat • p.1 : ℍ) : ℂ) = _
      rw [UpperHalfPlane.specialLinearGroup_apply]
      rfl
    have h2' : ((h.mat 1 0 : ℝ) : ℂ) * (p.1 : ℂ) + ((h.mat 1 1 : ℝ) : ℂ) ≠ 0 := h2
    change (((g.mat * h.mat) 1 0 : ℝ) : ℂ) * (p.1 : ℂ) + (((g.mat * h.mat) 1 1 : ℝ) : ℂ) =
      (((g.mat 1 0 : ℝ) : ℂ) * (z' : ℂ) + ((g.mat 1 1 : ℝ) : ℂ)) *
        (((h.mat 1 0 : ℝ) : ℂ) * (p.1 : ℂ) + ((h.mat 1 1 : ℝ) : ℂ))
    rw [hz']
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add,
      Complex.ofReal_mul]
    field_simp [h2']
    ring
  have harg := Complex.arg_mul_coe_angle h1 h2
  rw [← hcoc] at harg
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at harg
  obtain ⟨m, hm⟩ := harg
  refine ⟨m, by linarith⟩

/-! ### Discrete Subgroups `Δ` and `Γ = Γ_θ ⋉ ℤ^{2k}` -/

/-- Canonical coercion homomorphism `SL(2, ℤ) →* SL(2, ℝ)`. -/
def sl2IntToReal : SL(2, ℤ) →* SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

@[simp]
theorem sl2IntToReal_apply (M : SL(2, ℤ)) (i j : Fin 2) :
    sl2IntToReal M i j = (M i j : ℝ) := rfl

/-- Generator `ρ₁ = (S; 0)` of the invariance lattice `Δ < G`. -/
def rho1 (k : ℕ) : AffineSL2 k :=
  ⟨sl2IntToReal ModularGroup.S, 0⟩

theorem rho1_def (k : ℕ) : rho1 k = ⟨sl2IntToReal ModularGroup.S, 0⟩ := rfl

@[simp]
theorem rho1_mat (k : ℕ) : (rho1 k).mat = sl2IntToReal ModularGroup.S := rfl

@[simp]
theorem rho1_vec (k : ℕ) : (rho1 k).vec = 0 := rfl

/-- Generator `ρ₂ = (T; (s, 0))` of the invariance lattice `Δ < G`. -/
noncomputable def rho2 (k : ℕ) : AffineSL2 k :=
  ⟨sl2IntToReal ModularGroup.T, (halfVec k, 0)⟩

theorem rho2_def (k : ℕ) : rho2 k = ⟨sl2IntToReal ModularGroup.T, (halfVec k, 0)⟩ := rfl

@[simp]
theorem rho2_mat (k : ℕ) : (rho2 k).mat = sl2IntToReal ModularGroup.T := rfl

@[simp]
theorem rho2_vec (k : ℕ) : (rho2 k).vec = (halfVec k, 0) := rfl

/-- Integer translation generator `ρ_{m, n} = (I; (m, n))` of `Δ` and `Γ`. -/
def rhoInt {k : ℕ} (m n : Fin k → ℤ) : AffineSL2 k :=
  ⟨1, (intVec m, intVec n)⟩

theorem rhoInt_def {k : ℕ} (m n : Fin k → ℤ) : rhoInt m n = ⟨1, (intVec m, intVec n)⟩ := rfl

@[simp]
theorem rhoInt_mat {k : ℕ} (m n : Fin k → ℤ) : (rhoInt m n).mat = 1 := rfl

@[simp]
theorem rhoInt_vec {k : ℕ} (m n : Fin k → ℤ) : (rhoInt m n).vec = (intVec m, intVec n) := rfl

/-- Generator `γ₂ = (T²; 0)` of the finite-index subgroup `Γ < Δ`. -/
def gamma2 (k : ℕ) : AffineSL2 k :=
  ⟨sl2IntToReal (ModularGroup.T ^ (2 : ℤ)), 0⟩

theorem gamma2_def (k : ℕ) : gamma2 k = ⟨sl2IntToReal (ModularGroup.T ^ (2 : ℤ)), 0⟩ := rfl

/-- The invariance lattice `Δ = ⟨ρ₁, ρ₂, ρ_{m,n}⟩ < G`. -/
noncomputable def DeltaGroup (k : ℕ) : Subgroup (AffineSL2 k) :=
  Subgroup.closure
    ({rho1 k, rho2 k} ∪ Set.range fun mn : (Fin k → ℤ) × (Fin k → ℤ) ↦ rhoInt mn.1 mn.2)

theorem DeltaGroup_def (k : ℕ) :
    DeltaGroup k = Subgroup.closure
      ({rho1 k, rho2 k} ∪ Set.range fun mn : (Fin k → ℤ) × (Fin k → ℤ) ↦ rhoInt mn.1 mn.2) := rfl

/-- The finite-index subgroup `Γ = ⟨γ₁, γ₂, γ_{m,n}⟩ < G` generated by `S`, `T²`, and `ℤ^{2k}`. -/
noncomputable def GammaGroup (k : ℕ) : Subgroup (AffineSL2 k) :=
  Subgroup.closure
    ({rho1 k, gamma2 k} ∪ Set.range fun mn : (Fin k → ℤ) × (Fin k → ℤ) ↦ rhoInt mn.1 mn.2)

theorem GammaGroup_def (k : ℕ) :
    GammaGroup k = Subgroup.closure
      ({rho1 k, gamma2 k} ∪ Set.range fun mn : (Fin k → ℤ) × (Fin k → ℤ) ↦ rhoInt mn.1 mn.2) := rfl

theorem rho1_mem_DeltaGroup (k : ℕ) : rho1 k ∈ DeltaGroup k :=
  Subgroup.subset_closure (by simp)

theorem rho2_mem_DeltaGroup (k : ℕ) : rho2 k ∈ DeltaGroup k :=
  Subgroup.subset_closure (by simp)

theorem rhoInt_mem_DeltaGroup {k : ℕ} (m n : Fin k → ℤ) : rhoInt m n ∈ DeltaGroup k :=
  Subgroup.subset_closure (Or.inr ⟨(m, n), rfl⟩)

theorem rho1_mem_GammaGroup (k : ℕ) : rho1 k ∈ GammaGroup k :=
  Subgroup.subset_closure (by simp)

theorem gamma2_mem_GammaGroup (k : ℕ) : gamma2 k ∈ GammaGroup k :=
  Subgroup.subset_closure (by simp)

theorem rhoInt_mem_GammaGroup {k : ℕ} (m n : Fin k → ℤ) : rhoInt m n ∈ GammaGroup k :=
  Subgroup.subset_closure (Or.inr ⟨(m, n), rfl⟩)

/-- `γ₂ = ρ₂² * ρ_{-1, 0}`, so `γ₂ ∈ Δ`. -/
theorem gamma2_eq_rho2_sq_mul_rhoInt (k : ℕ) :
    gamma2 k = rho2 k * rho2 k * rhoInt (fun _ ↦ (-1 : ℤ)) 0 := by
  have hT00 : sl2IntToReal ModularGroup.T 0 0 = 1 := by simp [ModularGroup.coe_T]
  have hT10 : sl2IntToReal ModularGroup.T 1 0 = 0 := by simp [ModularGroup.coe_T]
  have hTT00 : (sl2IntToReal ModularGroup.T * sl2IntToReal ModularGroup.T) 0 0 = 1 := by
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
  have hTT10 : (sl2IntToReal ModularGroup.T * sl2IntToReal ModularGroup.T) 1 0 = 0 := by
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
  ext1
  · simp only [gamma2, rho2, rhoInt, AffineSL2.mul_mat, mul_one, ← map_mul]
    congr 1
    rw [show (2 : ℤ) = 1 + 1 from rfl, _root_.zpow_add, zpow_one]
  · ext i
    · simp only [gamma2, rho2, rhoInt, AffineSL2.mul_vec, AffineSL2.mul_mat, sl2ActVec_fst,
        Prod.fst_add, Prod.fst_zero, smul_zero, add_zero, hT00, hTT00, one_smul, PiLp.add_apply,
        halfVec_apply, intVec_apply, Int.cast_neg, Int.cast_one, PiLp.zero_apply, intVec_zero]
      ring
    · simp only [gamma2, rho2, rhoInt, AffineSL2.mul_vec, AffineSL2.mul_mat, sl2ActVec_snd,
        Prod.snd_add, Prod.snd_zero, smul_zero, add_zero, hT10, hTT10, zero_smul, PiLp.zero_apply,
        intVec_zero]

/-- The subgroup `Γ` is contained in `Δ`. -/
theorem GammaGroup_le_DeltaGroup (k : ℕ) : GammaGroup k ≤ DeltaGroup k := by
  rw [GammaGroup, Subgroup.closure_le]
  rintro g ((rfl | rfl) | ⟨⟨m, n⟩, rfl⟩)
  · exact rho1_mem_DeltaGroup k
  · rw [gamma2_eq_rho2_sq_mul_rhoInt]
    exact mul_mem (mul_mem (rho2_mem_DeltaGroup k) (rho2_mem_DeltaGroup k))
      (rhoInt_mem_DeltaGroup _ _)
  · exact rhoInt_mem_DeltaGroup m n

/-! ### Projective Shale–Weil Operators, Regular Cut-offs, and Theta Sums -/

/-- The unipotent Shale–Weil operator `[R(n_x) f](w) = e((1/2)‖w‖² x) f(w)`. -/
noncomputable def shaleWeilN {k : ℕ} (x : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) : ℂ :=
  eChar ((1 / 2) * ‖w‖ ^ 2 * x) * f w

/-- The geodesic dilation Shale–Weil operator `[R(a_y) f](w) = y^{k/4} f(√y w)`. -/
noncomputable def shaleWeilA {k : ℕ} (y : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) : ℂ :=
  ((y ^ ((k : ℝ) / 4) : ℝ) : ℂ) * f (Real.sqrt y • w)

/-- The Shale–Weil rotation transform `f_φ = R(k_φ) f` on `ℝ^k`. -/
noncomputable def phiTransform {k : ℕ} (φ : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) : ℂ :=
  if Real.sin φ = 0 then
    if 0 < Real.cos φ then f w else f (-w)
  else
    ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ v : EuclideanSpace ℝ (Fin k),
        eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos φ - inner ℝ w v) / Real.sin φ) * f v

theorem phiTransform_def {k : ℕ} (φ : ℝ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (w : EuclideanSpace ℝ (Fin k)) :
    phiTransform φ f w =
      if Real.sin φ = 0 then
        if 0 < Real.cos φ then f w else f (-w)
      else
        ((|Real.sin φ| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ v : EuclideanSpace ℝ (Fin k),
            eChar (((1 / 2) * (‖w‖ ^ 2 + ‖v‖ ^ 2) * Real.cos φ - inner ℝ w v) / Real.sin φ) *
              f v := rfl

@[simp]
theorem phiTransform_zero {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    phiTransform 0 f = f := by
  ext w; simp [phiTransform]

@[simp]
theorem phiTransform_pi {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (w : EuclideanSpace ℝ (Fin k)) :
    phiTransform Real.pi f w = f (-w) := by
  simp [phiTransform]

theorem phiTransform_add_two_pi {k : ℕ} (φ : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    phiTransform (φ + 2 * Real.pi) f = phiTransform φ f := by
  ext w
  simp [phiTransform, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem phiTransform_add_int_mul_two_pi {k : ℕ} (φ : ℝ) (m : ℤ)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    phiTransform (φ + m * (2 * Real.pi)) f = phiTransform φ f := by
  ext w
  simp [phiTransform, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem phiTransform_pi_div_two {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (w : EuclideanSpace ℝ (Fin k)) :
    phiTransform (Real.pi / 2) f w =
      ∫ v : EuclideanSpace ℝ (Fin k), eChar (-inner ℝ w v) * f v := by
  simp [phiTransform, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Weighted modulus `(1 + ‖w‖²)^{η/2} |f_φ(w)|` used to define `κ_η(f)`. -/
noncomputable def kappaWeight {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (p : EuclideanSpace ℝ (Fin k) × ℝ) : ℝ :=
  (1 + ‖p.1‖ ^ 2) ^ (η / 2) * ‖phiTransform p.2 f p.1‖

theorem kappaWeight_def {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (p : EuclideanSpace ℝ (Fin k) × ℝ) :
    kappaWeight η f p = (1 + ‖p.1‖ ^ 2) ^ (η / 2) * ‖phiTransform p.2 f p.1‖ := rfl

/-- The regularity seminorm `κ_η(f) = sup_{w, φ} (1 + ‖w‖²)^{η/2} |f_φ(w)|`. -/
noncomputable def kappaNorm {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ) : ℝ :=
  sSup (Set.range (kappaWeight η f))

theorem kappaNorm_def {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    kappaNorm η f = sSup (Set.range (kappaWeight η f)) := rfl

/-- A cut-off function `f : ℝ^k → ℂ` lies in `S_η(ℝ^k)` if it is continuous and `κ_η(f) < ∞`. -/
def IsRegularCutoff {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ) : Prop :=
  Continuous f ∧ BddAbove (Set.range (kappaWeight η f))

theorem isRegularCutoff_iff {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ) :
    IsRegularCutoff η f ↔ Continuous f ∧ BddAbove (Set.range (kappaWeight η f)) := Iff.rfl

theorem kappaWeight_nonneg {k : ℕ} (η : ℝ) (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (p : EuclideanSpace ℝ (Fin k) × ℝ) : 0 ≤ kappaWeight η f p := by
  unfold kappaWeight
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

theorem kappaWeight_le_kappaNorm {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (w : EuclideanSpace ℝ (Fin k)) (φ : ℝ) :
    (1 + ‖w‖ ^ 2) ^ (η / 2) * ‖phiTransform φ f w‖ ≤ kappaNorm η f :=
  le_csSup hf.2 ⟨(w, φ), rfl⟩

theorem kappaNorm_nonneg {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) : 0 ≤ kappaNorm η f :=
  le_trans (kappaWeight_nonneg η f (0, 0)) (kappaWeight_le_kappaNorm hf 0 0)

theorem norm_phiTransform_le_kappaNorm {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ}
    (hf : IsRegularCutoff η f) (w : EuclideanSpace ℝ (Fin k)) (φ : ℝ) :
    ‖phiTransform φ f w‖ ≤ kappaNorm η f / (1 + ‖w‖ ^ 2) ^ (η / 2) := by
  have hpos : 0 < (1 + ‖w‖ ^ 2) ^ (η / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hpos, mul_comm]
  exact kappaWeight_le_kappaNorm hf w φ

theorem kappaNorm_le_of_forall {k : ℕ} {η : ℝ} {f : EuclideanSpace ℝ (Fin k) → ℂ} {C : ℝ}
    (hC : ∀ w φ, (1 + ‖w‖ ^ 2) ^ (η / 2) * ‖phiTransform φ f w‖ ≤ C) :
    kappaNorm η f ≤ C := by
  refine csSup_le ⟨kappaWeight η f (0, 0), (0, 0), rfl⟩ ?_
  rintro _ ⟨⟨w, φ⟩, rfl⟩
  exact hC w φ

/-- Generalized quadratic Weyl (smooth theta) sum
`S_N^f(x; α, β) = ∑_{n ∈ ℤ^k} f(n / N) e(((1/2)‖n‖² + β · n) x + α · n)`. -/
noncomputable def thetaSum {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (N : ℕ) (x : ℝ) (α β : EuclideanSpace ℝ (Fin k)) : ℂ :=
  ∑' n : Fin k → ℤ,
    f ((N : ℝ)⁻¹ • intVec n) *
      eChar (((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ β (intVec n)) * x + inner ℝ α (intVec n))

theorem thetaSum_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (N : ℕ) (x : ℝ) (α β : EuclideanSpace ℝ (Fin k)) :
    thetaSum f N x α β =
      ∑' n : Fin k → ℤ,
        f ((N : ℝ)⁻¹ • intVec n) *
          eChar (((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ β (intVec n)) * x +
            inner ℝ α (intVec n)) := rfl

/-- The modulus of the Jacobi theta function in Iwasawa coordinates:
`|Θ_f(z, φ; (ξ₁, ξ₂))| = y^{k/4} |∑_{n ∈ ℤ^k} f_φ((n - ξ₂) √y) e((1/2)‖n - ξ₂‖² x + n · ξ₁)|`. -/
noncomputable def thetaMod {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  z.im ^ ((k : ℝ) / 4) *
    ‖∑' n : Fin k → ℤ,
      phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
        eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1)‖

theorem thetaMod_def {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f z φ ξ =
      z.im ^ ((k : ℝ) / 4) *
        ‖∑' n : Fin k → ℤ,
          phiTransform φ f (Real.sqrt z.im • (intVec n - ξ.2)) *
            eChar ((1 / 2) * ‖intVec n - ξ.2‖ ^ 2 * z.re + inner ℝ (intVec n) ξ.1)‖ := rfl

theorem thetaMod_nonneg {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (z : ℍ) (φ : ℝ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    0 ≤ thetaMod f z φ ξ :=
  mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _)

theorem thetaMod_add_int_mul_two_pi {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (z : ℍ) (φ : ℝ) (m : ℤ) (ξ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    thetaMod f z (φ + m * (2 * Real.pi)) ξ = thetaMod f z φ ξ := by
  simp only [thetaMod, phiTransform_add_int_mul_two_pi]

/-- The horocycle point `z = x + i / N² ∈ ℍ` for `N ≥ 1`. -/
noncomputable def horocyclePoint (x : ℝ) (N : ℕ) (hN : 0 < N) : ℍ :=
  ⟨⟨x, ((N : ℝ) ^ 2)⁻¹⟩, by positivity⟩

@[simp]
theorem horocyclePoint_re (x : ℝ) (N : ℕ) (hN : 0 < N) : (horocyclePoint x N hN).re = x := rfl

@[simp]
theorem horocyclePoint_im (x : ℝ) (N : ℕ) (hN : 0 < N) :
    (horocyclePoint x N hN).im = ((N : ℝ) ^ 2)⁻¹ := rfl

private lemma sqrt_inv_sq_nat {N : ℕ} (hN : 0 < N) :
    Real.sqrt (((N : ℝ) ^ 2)⁻¹) = (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_inv, Real.sqrt_sq hNpos.le]

private lemma inv_sq_nat_rpow_quarter (k : ℕ) {N : ℕ} (hN : 0 < N) :
    (((N : ℝ) ^ 2)⁻¹) ^ ((k : ℝ) / 4) = (N : ℝ) ^ (-(k : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hNpos.le, ← Real.rpow_mul hNpos.le]
  congr 1; push_cast; ring

private lemma thetaMod_shift_split_eq_thetaSum {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : ℝ) (N : ℕ) (hN : 0 < N) (α β v : EuclideanSpace ℝ (Fin k)) :
    thetaMod (schrodingerOp ⟨0, (N : ℝ)⁻¹ • v, 0⟩ f)
      (horocyclePoint x N hN) 0 (α + x • (β - v), -v) =
      (N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖ := by
  simp only [thetaMod, thetaSum, horocyclePoint_re, horocyclePoint_im, phiTransform_zero,
    schrodingerOp_xi₂, sub_neg_eq_add, sqrt_inv_sq_nat hN, inv_sq_nat_rpow_quarter k hN]
  congr 1
  have hpull :
      (∑' n : Fin k → ℤ,
        f ((N : ℝ)⁻¹ • (intVec n + v) - (N : ℝ)⁻¹ • v) *
          eChar ((1 / 2) * ‖intVec n + v‖ ^ 2 * x +
            inner ℝ (intVec n) (α + x • (β - v)))) =
      eChar ((1 / 2) * ‖v‖ ^ 2 * x) *
        (∑' n : Fin k → ℤ,
          f ((N : ℝ)⁻¹ • intVec n) *
            eChar (((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ β (intVec n)) * x +
              inner ℝ α (intVec n))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [smul_add, add_sub_cancel_right]
    rw [show eChar ((1 / 2) * ‖v‖ ^ 2 * x) *
        (f ((N : ℝ)⁻¹ • intVec n) *
          eChar (((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ β (intVec n)) * x +
            inner ℝ α (intVec n))) =
        f ((N : ℝ)⁻¹ • intVec n) *
          (eChar ((1 / 2) * ‖v‖ ^ 2 * x) *
            eChar (((1 / 2) * ‖intVec n‖ ^ 2 + inner ℝ β (intVec n)) * x +
              inner ℝ α (intVec n))) by ring]
    rw [← eChar_add]
    congr 2
    rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_sub_right,
      real_inner_comm (intVec n) β, real_inner_comm (intVec n) α]
    ring
  rw [hpull, norm_mul, norm_eChar, one_mul]

/-- Horocycle-lift identity relating `thetaMod` to the normalized quadratic Weyl sum:
`|Θ_f(x + i N⁻², 0; (α + βx, 0))| = N^{-k/2} |S_N^f(x; α, β)|`. -/
theorem thetaMod_horocycle_eq_thetaSum {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : ℝ) (N : ℕ) (hN : 0 < N) (α β : EuclideanSpace ℝ (Fin k)) :
    thetaMod f (horocyclePoint x N hN) 0 (α + x • β, 0) =
      (N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖ := by
  have h := thetaMod_shift_split_eq_thetaSum f x N hN α β 0
  rw [smul_zero] at h
  change thetaMod (schrodingerOp (1 : HeisenbergRk k) f)
      (horocyclePoint x N hN) 0 (α + x • (β - 0), -0) = _ at h
  simpa only [schrodingerOp_one, sub_zero, neg_zero] using h

/-- Shifting `f` by `W((0, N⁻¹ β), 0)` decouples the `x`-dependence in the vector coordinate,
giving `|Θ_{f_N}(x + i N⁻², 0; (α, -β))| = N^{-k/2} |S_N^f(x; α, β)|`. -/
theorem thetaMod_shift_eq_thetaSum {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : ℝ) (N : ℕ) (hN : 0 < N) (α β : EuclideanSpace ℝ (Fin k)) :
    thetaMod (schrodingerOp ⟨0, (N : ℝ)⁻¹ • β, 0⟩ f)
      (horocyclePoint x N hN) 0 (α, -β) =
      (N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖ := by
  have h := thetaMod_shift_split_eq_thetaSum f x N hN α β β
  simpa only [sub_self, smul_zero, add_zero] using h

/-- Shifting `f` by `W((0, N⁻¹ β_i e_i), 0)` decouples the `x`-dependence in coordinate `i` only,
giving
`|Θ_{f_{N,i}}(x + i N⁻², 0; (α + x (β - β_i e_i), -β_i e_i))| = N^{-k/2} |S_N^f(x; α, β)|`. -/
theorem thetaMod_shift_coord_eq_thetaSum {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℂ)
    (x : ℝ) (N : ℕ) (hN : 0 < N) (α β : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    thetaMod (schrodingerOp ⟨0, (N : ℝ)⁻¹ • EuclideanSpace.single i (β i), 0⟩ f)
      (horocyclePoint x N hN) 0
      (α + x • (β - EuclideanSpace.single i (β i)), -EuclideanSpace.single i (β i)) =
      (N : ℝ) ^ (-(k : ℝ) / 2) * ‖thetaSum f N x α β‖ :=
  thetaMod_shift_split_eq_thetaSum f x N hN α β (EuclideanSpace.single i (β i))

end Papers.arxiv_2306_11119
