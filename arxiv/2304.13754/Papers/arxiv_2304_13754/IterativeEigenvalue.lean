module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v1), https://arxiv.org/abs/2304.13754v1, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_13754.FrobeniusPerron
public import Papers.arxiv_2304_13754.LargeDeviationRate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterative Spectral Method for Tilted Eigenfunctions and Source Discrepancy Witnesses

Formalizes the power-iteration algorithm for computing the dominant eigenvalue and associated
right and left eigenfunctions of the tilted Frobenius–Perron and tilted Koopman operators on
$[0, 1]$ from Ricardo Gutiérrez, Adrián Canella-Ortiz, and Carlos Pérez-Espigares, *Finding the
effective dynamics to make rare events typical in chaotic maps* (`arXiv:2304.13754v1`), together
with concrete counterexample witnesses for two explicit mathematical slips in the compiled source,
all proved under standard Lean axioms:

1. **Iterative right- and left-eigenfunction algorithm**: Normalized right-eigenfunction step
   `rightEigenStep` with eigenvalue estimator `rightEigenApprox`, unit-initialized sequence
   `rightEigenSeq`, biorthogonally normalized left-eigenfunction step `leftEigenStep` with
   eigenvalue estimator `leftEigenApprox`, unit-initialized iterate sequence `leftEigenSeq`, and
   the concrete `tiltedKoopmanOp` specialization.
2. **Normalization invariants, fixed-point equivalences, and doubling-map benchmark**: Unit mass
   conservation `intervalIntegral_rightEigenStep_eq_one` and
   `intervalIntegral_rightEigenSeq_eq_one`, biorthogonal pairing conservation
   `intervalIntegral_leftEigenStep_mul_eq_one` and
   `intervalIntegral_leftEigenSeq_mul_rightEigenSeq_eq_one`, positivity preservation
   `rightEigenStep_nonneg`, `rightEigenSeq_nonneg`, `leftEigenStep_nonneg`, and
   `leftEigenSeq_nonneg`, fixed-point characterizations `rightEigenStep_eq_self_iff` and
   `leftEigenStep_eq_self_iff`, adjoint consistency
   `leftEigenApprox_eq_rightEigenApprox_of_adjoint`, and the exact analytical doubling-map
   fixed-point benchmark `rightEigenStep_intervalTransferOp_betaMap_two`.
3. **Formal disproof witnesses for source discrepancies**: Closed-form Legendre-slope sign disproof
   `erratum_line64_sign_counterexample` on the doubling-map SCGF
   $\theta(s) = \log((1 + e^{-s}) / 2)$, and outer-vs-inner integration-variable disproof
   `erratum_sm_line893_dummy_var_counterexample` on `Dynamics.betaMap 2`.

## Main declarations

* `Papers.arxiv_2304_13754.rightEigenApprox`, `Papers.arxiv_2304_13754.rightEigenStep`,
  `Papers.arxiv_2304_13754.rightEigenSeq`, `Papers.arxiv_2304_13754.leftEigenApprox`,
  `Papers.arxiv_2304_13754.leftEigenStep`, `Papers.arxiv_2304_13754.leftEigenSeq`
* `Papers.arxiv_2304_13754.intervalIntegral_rightEigenStep_eq_one`,
  `Papers.arxiv_2304_13754.intervalIntegral_rightEigenSeq_eq_one`,
  `Papers.arxiv_2304_13754.intervalIntegral_leftEigenStep_mul_eq_one`,
  `Papers.arxiv_2304_13754.intervalIntegral_leftEigenSeq_mul_rightEigenSeq_eq_one`,
  `Papers.arxiv_2304_13754.rightEigenStep_nonneg`,
  `Papers.arxiv_2304_13754.leftEigenStep_nonneg`
* `Papers.arxiv_2304_13754.rightEigenStep_eq_self_iff`,
  `Papers.arxiv_2304_13754.leftEigenStep_eq_self_iff`,
  `Papers.arxiv_2304_13754.leftEigenApprox_eq_rightEigenApprox_of_adjoint`,
  `Papers.arxiv_2304_13754.rightEigenStep_intervalTransferOp_betaMap_two`
* `Papers.arxiv_2304_13754.erratum_line64_sign_counterexample`,
  `Papers.arxiv_2304_13754.erratum_sm_line893_dummy_var_counterexample`

## Source correspondence

* SM §S2 Eqs. (S22)–(S26) (lines 998–1029): `rightEigenApprox`, `rightEigenStep`, `rightEigenSeq`,
  `leftEigenApprox`, `leftEigenStep`, `leftEigenSeq`, `leftEigenApprox_tiltedKoopmanOp`,
  `leftEigenStep_tiltedKoopmanOp`, `intervalIntegral_rightEigenStep_eq_one`,
  `intervalIntegral_rightEigenSeq_eq_one`, `rightEigenStep_nonneg`, `rightEigenSeq_nonneg`,
  `intervalIntegral_leftEigenStep_mul_eq_one`,
  `intervalIntegral_leftEigenSeq_mul_rightEigenSeq_eq_one`, `leftEigenStep_nonneg`,
  `leftEigenSeq_nonneg`, `rightEigenStep_eq_self_iff`, `rightEigenApprox_eq_of_eigenfunction`,
  `leftEigenStep_eq_self_iff`, `leftEigenApprox_eq_of_eigenfunction`,
  `leftEigenApprox_eq_rightEigenApprox_of_adjoint`, `leftEigenApprox_eq_rightEigenApprox`.
* SM §S2 analytical benchmark on $f(x) = 2x \bmod 1$ with $g(x) = x$ (lines 1041–1043):
  `rightEigenStep_intervalTransferOp_betaMap_two`.

## Formalization Notes

* Main text line 64 states $I'(a) = s$ alongside $-\theta'(s) = a$ under the $-s$ tilting
  convention $I(a) = \sup_s (-s a - \theta(s))$; `erratum_line64_sign_counterexample` evaluates
  the doubling-map SCGF $\theta(s) = \log((1 + e^{-s}) / 2)$ at $s_0 = -\log 3$ and $a = 3 / 4$,
  showing $-\theta'(s_0) = 3 / 4$ while the rate function $a \mapsto I(a)$ has derivative
  $-s_0 = \log 3 \ne s_0$ at $a = 3 / 4$.
* SM §S1.2 Eq. (S11) (line 893) writes the outer variable $x$ instead of the inner integration
  variable $y$ in $\int_I e^{-s g(y)} \tilde{\pi}_{N-1}(x, s)\, \delta(x - f(y))\, dy$;
  `erratum_sm_line893_dummy_var_counterexample` shows on `Dynamics.betaMap 2` with $g(y) = y$,
  $s = 1$, and normalized density $\tilde{\pi}_{N-1}(y, s) = 2y$ that the two expressions disagree
  both pointwise at $x = 0$ and after integrating over $[0, 1]$ against $\beta \equiv 1$.
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Section 1: Iterative right- and left-eigenfunction algorithm -/

/-- Right-eigenvalue estimator $\lambda_r = \int_0^1 L_s[r](x)\, dx$ enforcing unit $L^1([0, 1])$
normalization after applying the tilted operator $L_s$. -/
noncomputable def rightEigenApprox (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (r : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, L_s r x

/-- Definitional equation for `rightEigenApprox`. -/
theorem rightEigenApprox_def (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (r : ℝ → ℝ) :
    rightEigenApprox L_s r = ∫ x in (0 : ℝ)..1, L_s r x := by rfl

/-- One normalized power-iteration step $x \mapsto L_s[r](x) / \lambda_r$ for the right
eigenfunction of $L_s$. -/
noncomputable def rightEigenStep (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  L_s r x / rightEigenApprox L_s r

/-- Unapplied definitional equation for `rightEigenStep`. -/
theorem rightEigenStep_def (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (r : ℝ → ℝ) :
    rightEigenStep L_s r = fun x ↦ L_s r x / rightEigenApprox L_s r := by rfl

/-- Pointwise evaluation of `rightEigenStep`. -/
@[simp] theorem rightEigenStep_apply (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (r : ℝ → ℝ) (x : ℝ) :
    rightEigenStep L_s r x = L_s r x / rightEigenApprox L_s r := by rfl

/-- Iterative right-eigenfunction sequence $r_s^{(i)}$ initialized at $r_s^{(0)} \equiv 1$ and
updated by $r_s^{(i+1)} = \mathrm{rightEigenStep}\, L_s\, r_s^{(i)}$. -/
noncomputable def rightEigenSeq (L_s : (ℝ → ℝ) → (ℝ → ℝ)) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | i + 1 => rightEigenStep L_s (rightEigenSeq L_s i)

/-- Initial iterate $r_s^{(0)} \equiv 1$ of `rightEigenSeq`. -/
@[simp] theorem rightEigenSeq_zero (L_s : (ℝ → ℝ) → (ℝ → ℝ)) :
    rightEigenSeq L_s 0 = fun _ ↦ 1 := by rfl

/-- Successor recurrence of `rightEigenSeq`. -/
@[simp] theorem rightEigenSeq_succ (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (i : ℕ) :
    rightEigenSeq L_s (i + 1) = rightEigenStep L_s (rightEigenSeq L_s i) := by rfl

/-- Left-eigenvalue estimator $\lambda_l = \int_0^1 L_s^\dagger[l](x)\, r_{\mathrm{next}}(x)\, dx$
enforcing biorthogonal normalization against the updated right iterate $r_{\mathrm{next}}$. -/
noncomputable def leftEigenApprox (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (r_next l : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, L_s_dag l x * r_next x

/-- Definitional equation for `leftEigenApprox`. -/
theorem leftEigenApprox_def (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (r_next l : ℝ → ℝ) :
    leftEigenApprox L_s_dag r_next l = ∫ x in (0 : ℝ)..1, L_s_dag l x * r_next x := by rfl

/-- One biorthogonally normalized power-iteration step
$x \mapsto L_s^\dagger[l](x) / \lambda_l$ for the left eigenfunction of $L_s$. -/
noncomputable def leftEigenStep (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (r_next l : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  L_s_dag l x / leftEigenApprox L_s_dag r_next l

/-- Unapplied definitional equation for `leftEigenStep`. -/
theorem leftEigenStep_def (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (r_next l : ℝ → ℝ) :
    leftEigenStep L_s_dag r_next l =
      fun x ↦ L_s_dag l x / leftEigenApprox L_s_dag r_next l := by rfl

/-- Pointwise evaluation of `leftEigenStep`. -/
@[simp] theorem leftEigenStep_apply (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (r_next l : ℝ → ℝ) (x : ℝ) :
    leftEigenStep L_s_dag r_next l x = L_s_dag l x / leftEigenApprox L_s_dag r_next l := by rfl

/-- Iterative left-eigenfunction sequence $l_s^{(i)}$ initialized at $l_s^{(0)} \equiv 1$ and
normalized at step $i + 1$ against $r_s^{(i+1)}$. -/
noncomputable def leftEigenSeq (L_s : (ℝ → ℝ) → (ℝ → ℝ)) (L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) :
    ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | i + 1 => leftEigenStep L_s_dag (rightEigenSeq L_s (i + 1)) (leftEigenSeq L_s L_s_dag i)

/-- Initial iterate $l_s^{(0)} \equiv 1$ of `leftEigenSeq`. -/
@[simp] theorem leftEigenSeq_zero (L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) :
    leftEigenSeq L_s L_s_dag 0 = fun _ ↦ 1 := by rfl

/-- Successor recurrence of `leftEigenSeq`. -/
@[simp] theorem leftEigenSeq_succ (L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)) (i : ℕ) :
    leftEigenSeq L_s L_s_dag (i + 1) =
      leftEigenStep L_s_dag (rightEigenSeq L_s (i + 1)) (leftEigenSeq L_s L_s_dag i) := by rfl

/-- Explicit formula $\int_0^1 e^{-s g(x)} l(f(x))\, r_{\mathrm{next}}(x)\, dx$ for
`leftEigenApprox` specialized to `tiltedKoopmanOp f g s`. -/
theorem leftEigenApprox_tiltedKoopmanOp (f g : ℝ → ℝ) (s : ℝ) (r_next l : ℝ → ℝ) :
    leftEigenApprox (tiltedKoopmanOp f g s) r_next l =
      ∫ x in (0 : ℝ)..1, Real.exp (-s * g x) * l (f x) * r_next x := by
  simp only [leftEigenApprox_def, tiltedKoopmanOp_apply]

/-- Explicit formula $e^{-s g(x)} l(f(x)) / \lambda_l$ for `leftEigenStep` specialized to
`tiltedKoopmanOp f g s`. -/
theorem leftEigenStep_tiltedKoopmanOp (f g : ℝ → ℝ) (s : ℝ) (r_next l : ℝ → ℝ) (x : ℝ) :
    leftEigenStep (tiltedKoopmanOp f g s) r_next l x =
      (Real.exp (-s * g x) * l (f x)) /
        leftEigenApprox (tiltedKoopmanOp f g s) r_next l := by
  simp only [leftEigenStep_apply, tiltedKoopmanOp_apply]

/-! ### Section 2: Normalization invariants, fixed points, and doubling-map benchmark -/

/-- Whenever `rightEigenApprox L_s r ≠ 0`, `rightEigenStep L_s r` integrates to $1$ on
$[0, 1]$. -/
theorem intervalIntegral_rightEigenStep_eq_one {L_s : (ℝ → ℝ) → (ℝ → ℝ)} {r : ℝ → ℝ}
    (h : rightEigenApprox L_s r ≠ 0) :
    ∫ x in (0 : ℝ)..1, rightEigenStep L_s r x = 1 := by
  rw [intervalIntegral.integral_congr fun x _ ↦ rightEigenStep_apply L_s r x,
    intervalIntegral.integral_div, ← rightEigenApprox_def, div_self h]

/-- Every iterate `rightEigenSeq L_s i` integrates to $1$ on $[0, 1]$ provided the preceding
normalization factors are nonzero. -/
theorem intervalIntegral_rightEigenSeq_eq_one {L_s : (ℝ → ℝ) → (ℝ → ℝ)} (i : ℕ)
    (h : ∀ j < i, rightEigenApprox L_s (rightEigenSeq L_s j) ≠ 0) :
    ∫ x in (0 : ℝ)..1, rightEigenSeq L_s i x = 1 := by
  cases i with
  | zero => simp
  | succ k =>
    simpa only [rightEigenSeq_succ] using
      intervalIntegral_rightEigenStep_eq_one (h k (Nat.lt_succ_self k))

/-- `rightEigenStep` preserves nonnegativity on $[0, 1]$ when `0 < rightEigenApprox L_s r`. -/
theorem rightEigenStep_nonneg {L_s : (ℝ → ℝ) → (ℝ → ℝ)} {r : ℝ → ℝ}
    (hpos : 0 < rightEigenApprox L_s r) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L_s r x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ rightEigenStep L_s r x :=
  fun x hx ↦ div_nonneg (hnn x hx) hpos.le

/-- Nonnegativity invariant across all iterates of `rightEigenSeq` on $[0, 1]$. -/
theorem rightEigenSeq_nonneg {L_s : (ℝ → ℝ) → (ℝ → ℝ)}
    (hL_nn : ∀ r : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L_s r x)
    (i : ℕ) (hpos : ∀ j < i, 0 < rightEigenApprox L_s (rightEigenSeq L_s j)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ rightEigenSeq L_s i x := by
  induction i with
  | zero => intro _ _; simp
  | succ k ih =>
    exact rightEigenStep_nonneg (hpos k (Nat.lt_succ_self k))
      (hL_nn _ (ih fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)))

/-- Whenever `leftEigenApprox L_s_dag r_next l ≠ 0`, `leftEigenStep L_s_dag r_next l` satisfies
unit biorthogonal pairing against `r_next` on $[0, 1]$. -/
theorem intervalIntegral_leftEigenStep_mul_eq_one {L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)}
    {r_next l : ℝ → ℝ} (h : leftEigenApprox L_s_dag r_next l ≠ 0) :
    ∫ x in (0 : ℝ)..1, leftEigenStep L_s_dag r_next l x * r_next x = 1 := by
  have hcongr : (fun x ↦ leftEigenStep L_s_dag r_next l x * r_next x) =
      fun x ↦ (L_s_dag l x * r_next x) / leftEigenApprox L_s_dag r_next l :=
    funext fun x ↦ by rw [leftEigenStep_apply, div_mul_eq_mul_div]
  rw [hcongr, intervalIntegral.integral_div, ← leftEigenApprox_def, div_self h]

/-- Biorthogonal normalization $\int_0^1 l_s^{(i)}(x)\, r_s^{(i)}(x)\, dx = 1$ holds at every step
$i$ whenever the step-$(i - 1)$ left normalization factor is nonzero. -/
theorem intervalIntegral_leftEigenSeq_mul_rightEigenSeq_eq_one
    {L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)} (i : ℕ)
    (h : ∀ j < i,
      leftEigenApprox L_s_dag (rightEigenSeq L_s (j + 1)) (leftEigenSeq L_s L_s_dag j) ≠ 0) :
    ∫ x in (0 : ℝ)..1, leftEigenSeq L_s L_s_dag i x * rightEigenSeq L_s i x = 1 := by
  cases i with
  | zero => simp
  | succ k =>
    simpa only [leftEigenSeq_succ, rightEigenSeq_succ] using
      intervalIntegral_leftEigenStep_mul_eq_one (h k (Nat.lt_succ_self k))

/-- `leftEigenStep` preserves nonnegativity on $[0, 1]$ when
`0 < leftEigenApprox L_s_dag r_next l`. -/
theorem leftEigenStep_nonneg {L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)} {r_next l : ℝ → ℝ}
    (hpos : 0 < leftEigenApprox L_s_dag r_next l)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L_s_dag l x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ leftEigenStep L_s_dag r_next l x :=
  fun x hx ↦ div_nonneg (hnn x hx) hpos.le

/-- Nonnegativity invariant across all iterates of `leftEigenSeq` on $[0, 1]$. -/
theorem leftEigenSeq_nonneg {L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)}
    (hL_nn : ∀ l : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ l x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L_s_dag l x)
    (i : ℕ) (hpos : ∀ j < i,
      0 < leftEigenApprox L_s_dag (rightEigenSeq L_s (j + 1)) (leftEigenSeq L_s L_s_dag j)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ leftEigenSeq L_s L_s_dag i x := by
  induction i with
  | zero => intro _ _; simp
  | succ k ih =>
    exact leftEigenStep_nonneg (hpos k (Nat.lt_succ_self k))
      (hL_nn _ (ih fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)))

/-- Fixed-point characterization of `rightEigenStep`: for nonzero `rightEigenApprox L_s r`, `r` is
fixed by `rightEigenStep L_s` if and only if `r` is a right eigenfunction of `L_s` with eigenvalue
`rightEigenApprox L_s r`. -/
theorem rightEigenStep_eq_self_iff {L_s : (ℝ → ℝ) → (ℝ → ℝ)} {r : ℝ → ℝ}
    (hne : rightEigenApprox L_s r ≠ 0) :
    (∀ x, rightEigenStep L_s r x = r x) ↔ ∀ x, L_s r x = rightEigenApprox L_s r * r x := by
  refine forall_congr' fun x ↦ ?_
  rw [rightEigenStep_apply, div_eq_iff hne, mul_comm]

/-- For any unit-normalized right eigenfunction $L_s[r] = \lambda r$ with
$\int_0^1 r(x)\, dx = 1$, `rightEigenApprox L_s r` recovers the exact eigenvalue $\lambda$. -/
theorem rightEigenApprox_eq_of_eigenfunction {L_s : (ℝ → ℝ) → (ℝ → ℝ)} {r : ℝ → ℝ} {lam : ℝ}
    (h_eig : ∀ x, L_s r x = lam * r x) (hr : ∫ x in (0 : ℝ)..1, r x = 1) :
    rightEigenApprox L_s r = lam := by
  rw [rightEigenApprox_def, show (fun x ↦ L_s r x) = fun x ↦ lam * r x from funext h_eig,
    intervalIntegral.integral_const_mul, hr, mul_one]

/-- Fixed-point characterization of `leftEigenStep`: for nonzero `leftEigenApprox L_s_dag r l`,
`l` is fixed by `leftEigenStep L_s_dag r` if and only if `l` is an eigenfunction of `L_s_dag` with
eigenvalue `leftEigenApprox L_s_dag r l`. -/
theorem leftEigenStep_eq_self_iff {L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)} {r l : ℝ → ℝ}
    (hne : leftEigenApprox L_s_dag r l ≠ 0) :
    (∀ x, leftEigenStep L_s_dag r l x = l x) ↔
      ∀ x, L_s_dag l x = leftEigenApprox L_s_dag r l * l x := by
  refine forall_congr' fun x ↦ ?_
  rw [leftEigenStep_apply, div_eq_iff hne, mul_comm]

/-- For any biorthogonally normalized left eigenfunction $L_s^\dagger[l] = \lambda l$ satisfying
$\int_0^1 l(x)\, r(x)\, dx = 1$, `leftEigenApprox L_s_dag r l` recovers $\lambda$. -/
theorem leftEigenApprox_eq_of_eigenfunction {L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)} {r l : ℝ → ℝ}
    {lam : ℝ} (h_eig : ∀ x, L_s_dag l x = lam * l x)
    (hlr : ∫ x in (0 : ℝ)..1, l x * r x = 1) :
    leftEigenApprox L_s_dag r l = lam := by
  have hcongr : (fun x ↦ L_s_dag l x * r x) = fun x ↦ lam * (l x * r x) :=
    funext fun x ↦ by rw [h_eig x, mul_assoc]
  rw [leftEigenApprox_def, hcongr, intervalIntegral.integral_const_mul, hlr, mul_one]

/-- Adjoint eigenvalue consistency: if $L_s^\dagger$ and $L_s$ are adjoint on $[0, 1]$,
$L_s[r] = \lambda r$, and $\int_0^1 l(x)\, r(x)\, dx = 1$, then
`leftEigenApprox L_s_dag r l = lam` even before $l$ itself has converged to an eigenfunction. -/
theorem leftEigenApprox_eq_rightEigenApprox_of_adjoint {L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)}
    {r l : ℝ → ℝ} {lam : ℝ}
    (hadj : ∫ x in (0 : ℝ)..1, L_s_dag l x * r x = ∫ x in (0 : ℝ)..1, l x * L_s r x)
    (hr_eig : ∀ x, L_s r x = lam * r x)
    (hlr : ∫ x in (0 : ℝ)..1, l x * r x = 1) :
    leftEigenApprox L_s_dag r l = lam := by
  have hcongr : (fun x ↦ l x * L_s r x) = fun x ↦ lam * (l x * r x) :=
    funext fun x ↦ by rw [hr_eig x]; ring
  rw [leftEigenApprox_def, hadj, hcongr, intervalIntegral.integral_const_mul, hlr, mul_one]

/-- Under adjoint duality and simultaneous normalizations $\int_0^1 r = 1$ and $\int_0^1 l r = 1$,
the left and right eigenvalue estimators agree at any right eigenfunction $r$. -/
theorem leftEigenApprox_eq_rightEigenApprox {L_s L_s_dag : (ℝ → ℝ) → (ℝ → ℝ)}
    {r l : ℝ → ℝ} {lam : ℝ}
    (hadj : ∫ x in (0 : ℝ)..1, L_s_dag l x * r x = ∫ x in (0 : ℝ)..1, l x * L_s r x)
    (hr_eig : ∀ x, L_s r x = lam * r x)
    (hr : ∫ x in (0 : ℝ)..1, r x = 1)
    (hlr : ∫ x in (0 : ℝ)..1, l x * r x = 1) :
    leftEigenApprox L_s_dag r l = rightEigenApprox L_s r := by
  rw [leftEigenApprox_eq_rightEigenApprox_of_adjoint hadj hr_eig hlr,
    rightEigenApprox_eq_of_eigenfunction hr_eig hr]

private lemma intervalTransferOp_betaMap_two_apply (φ w : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    Dynamics.intervalTransferOp (Dynamics.betaMap 2) φ w x =
      Real.exp (φ (x / 2)) * w (x / 2) +
        Real.exp (φ ((x + 1) / 2)) * w ((x + 1) / 2) := by
  have hpre : {y ∈ Ico (0 : ℝ) 1 | Dynamics.betaMap 2 y = x} = {x / 2, (x + 1) / 2} := by
    ext y
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Dynamics.betaMap_def]
    refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun h ↦ h.elim
      (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by
        rw [show (2 : ℝ) * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]⟩)
      (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by
        rw [show (2 : ℝ) * ((x + 1) / 2) = x + (1 : ℤ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr hx]⟩)⟩
    by_cases hhalf : y < 1 / 2
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx
      exact Or.inl (by linarith)
    · push Not at hhalf
      rw [show (2 : ℝ) * y = (2 * y - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx
      exact Or.inr (by linarith)
  rw [Dynamics.intervalTransferOp_def, hpre, finsum_mem_pair (by linarith : x / 2 ≠ (x + 1) / 2)]

/-- Analytical doubling-map benchmark for the iterative right-eigenfunction algorithm: for the
doubling map `Dynamics.betaMap 2` with observable $g(x) = x$ and nonzero tilt $s \ne 0$, the exact
density $r_s(x) = -s e^{-s x} / (e^{-s} - 1)$ integrates to $1$ on $[0, 1]$, yields
`rightEigenApprox L_s r_s = (1 + e^{-s}) / 2`, and is a fixed point of `rightEigenStep L_s` on
$[0, 1)$. -/
theorem rightEigenStep_intervalTransferOp_betaMap_two {s : ℝ} (hs : s ≠ 0) :
    let L_s : (ℝ → ℝ) → (ℝ → ℝ) :=
      Dynamics.intervalTransferOp (Dynamics.betaMap 2) (fun y ↦ -s * y - Real.log 2)
    let r_s : ℝ → ℝ := fun x ↦ -s * Real.exp (-s * x) / (Real.exp (-s) - 1)
    (∫ x in (0 : ℝ)..1, r_s x = 1) ∧
      rightEigenApprox L_s r_s = (1 + Real.exp (-s)) / 2 ∧
      ∀ x ∈ Ico (0 : ℝ) 1, rightEigenStep L_s r_s x = r_s x := by
  intro L_s r_s
  have hexp_ne : Real.exp (-s) - 1 ≠ 0 := by
    intro h
    have hlog := congrArg Real.log (sub_eq_zero.mp h)
    rw [Real.log_exp, Real.log_one] at hlog
    exact hs (neg_eq_zero.mp hlog)
  have hr_deriv : ∀ x : ℝ,
      HasDerivAt (fun u ↦ Real.exp (-s * u) / (Real.exp (-s) - 1)) (r_s x) x := fun x ↦ by
    have h := (((hasDerivAt_id' x).const_mul (-s)).exp).div_const (Real.exp (-s) - 1)
    have hval : Real.exp (-s * x) * (-s * 1) / (Real.exp (-s) - 1) = r_s x := by
      simp only [r_s]; ring
    exact hval ▸ h
  have hr_cont : Continuous r_s := by fun_prop
  have hr_int : ∫ x in (0 : ℝ)..1, r_s x = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hr_deriv x)
      (hr_cont.intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero]
    rw [← sub_div, div_self hexp_ne]
  have hLs_eq : ∀ x ∈ Ico (0 : ℝ) 1, L_s r_s x = ((1 + Real.exp (-s)) / 2) * r_s x := by
    intro x hx
    dsimp only [L_s]
    rw [intervalTransferOp_betaMap_two_apply _ _ hx]
    have hlog2 : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hexp_x : Real.exp (-s * (x / 2)) * Real.exp (-s * (x / 2)) = Real.exp (-s * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_x1 : Real.exp (-s * ((x + 1) / 2)) * Real.exp (-s * ((x + 1) / 2)) =
        Real.exp (-s) * Real.exp (-s * x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-s * (x / 2) - Real.log 2) * r_s (x / 2) =
        (2 : ℝ)⁻¹ * (-s * Real.exp (-s * x) / (Real.exp (-s) - 1)) := by
      rw [show -s * (x / 2) - Real.log 2 = -s * (x / 2) + -Real.log 2 by ring,
        Real.exp_add, hlog2]
      dsimp only [r_s]
      linear_combination -s * (2 : ℝ)⁻¹ / (Real.exp (-s) - 1) * hexp_x
    have he2 : Real.exp (-s * ((x + 1) / 2) - Real.log 2) * r_s ((x + 1) / 2) =
        (2 : ℝ)⁻¹ * Real.exp (-s) * (-s * Real.exp (-s * x) / (Real.exp (-s) - 1)) := by
      rw [show -s * ((x + 1) / 2) - Real.log 2 = -s * ((x + 1) / 2) + -Real.log 2 by ring,
        Real.exp_add, hlog2]
      dsimp only [r_s]
      linear_combination -s * (2 : ℝ)⁻¹ / (Real.exp (-s) - 1) * hexp_x1
    rw [he1, he2]
    dsimp only [r_s]
    ring
  have happrox : rightEigenApprox L_s r_s = (1 + Real.exp (-s)) / 2 := by
    rw [rightEigenApprox_def,
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦
        hLs_eq x ⟨hx.1.le, hx.2⟩,
      intervalIntegral.integral_const_mul, hr_int, mul_one]
  have hpos : (1 + Real.exp (-s)) / 2 ≠ 0 := by positivity
  refine ⟨hr_int, happrox, fun x hx ↦ ?_⟩
  rw [rightEigenStep_apply, hLs_eq x hx, happrox, mul_div_cancel_left₀ _ hpos]

/-! ### Section 3: Formal disproof witnesses for source discrepancies -/

private lemma hasDerivAt_doublingSCGF (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log ((1 + Real.exp (-t)) / 2))
      (-Real.exp (-s) / (1 + Real.exp (-s))) s := by
  have hexp := (hasDerivAt_id' s).neg.exp
  have harg := ((hasDerivAt_const s (1 : ℝ)).add hexp).div_const (2 : ℝ)
  have hpos : (1 + Real.exp (-s)) / 2 ≠ 0 := by positivity
  have hlog := harg.log hpos
  have hval : (0 + Real.exp (-s) * -1) / 2 / ((1 + Real.exp (-s)) / 2) =
      -Real.exp (-s) / (1 + Real.exp (-s)) := by field_simp; ring
  exact hval ▸ hlog

/-- Counterexample to the Legendre-derivative sign $I'(a) = s$ under the $-s$ tilting convention
$I(a) = \sup_s (-s a - \theta(s))$: for the doubling-map SCGF
$\theta(s) = \log((1 + e^{-s}) / 2)$ at biasing field $s_0 = -\log 3$ and fluctuation level
$a = 3 / 4$, one has $-\theta'(s_0) = 3 / 4$, $\theta$ is convex on $\mathbb{R}$,
`rateFunction θ (3 / 4) = ((Real.log 3 * (3 / 4) - θ s₀ : ℝ) : EReal)`, and both the supporting
Legendre branch $a \mapsto (\log 3) a - \theta(s_0)$ and the rate function
$a \mapsto (\mathrm{rateFunction}\,\theta\,a).\mathrm{toReal}$ have derivative $-s_0 = \log 3$
(rather than $s_0 = -\log 3$, with $-s_0 \ne s_0$) at $a = 3 / 4$. -/
theorem erratum_line64_sign_counterexample :
    let θ : ℝ → ℝ := fun s ↦ Real.log ((1 + Real.exp (-s)) / 2)
    let s₀ : ℝ := -Real.log 3
    HasDerivAt θ (-(3 / 4 : ℝ)) s₀ ∧
      ConvexOn ℝ Set.univ θ ∧
      rateFunction θ (3 / 4) = ((Real.log 3 * (3 / 4) - θ s₀ : ℝ) : EReal) ∧
      HasDerivAt (fun a : ℝ ↦ Real.log 3 * a - θ s₀) (-s₀) (3 / 4) ∧
      HasDerivAt (fun a : ℝ ↦ (rateFunction θ a).toReal) (-s₀) (3 / 4) ∧
      ¬ HasDerivAt (fun a : ℝ ↦ (rateFunction θ a).toReal) s₀ (3 / 4) ∧
      -s₀ ≠ s₀ := by
  intro θ s₀
  have hexp_s₀ : Real.exp (-s₀) = 3 := by
    simp only [s₀, neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hθ_s₀ : HasDerivAt θ (-(3 / 4 : ℝ)) s₀ := by
    have h := hasDerivAt_doublingSCGF s₀
    have hval : -Real.exp (-s₀) / (1 + Real.exp (-s₀)) = -(3 / 4 : ℝ) := by
      rw [hexp_s₀]; norm_num
    exact hval ▸ h
  have hconv : ConvexOn ℝ Set.univ θ := by
    have hdiff : Differentiable ℝ θ := fun s ↦ (hasDerivAt_doublingSCGF s).differentiableAt
    refine Monotone.convexOn_univ_of_deriv hdiff fun s₁ s₂ hs ↦ ?_
    rw [(hasDerivAt_doublingSCGF s₁).deriv, (hasDerivAt_doublingSCGF s₂).deriv]
    have h1 : 0 < 1 + Real.exp (-s₁) := by positivity
    have h2 : 0 < 1 + Real.exp (-s₂) := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have hexp_le : Real.exp (-s₂) ≤ Real.exp (-s₁) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hrate_pt : rateFunction θ (3 / 4) = ((Real.log 3 * (3 / 4) - θ s₀ : ℝ) : EReal) := by
    have h := rateFunction_eq_of_hasDerivAt hconv hθ_s₀
    simpa only [s₀, neg_neg] using h
  have hlin_deriv : HasDerivAt (fun a : ℝ ↦ Real.log 3 * a - θ s₀) (-s₀) (3 / 4) := by
    have h := ((hasDerivAt_id' (3 / 4 : ℝ)).const_mul (Real.log 3)).sub
      (hasDerivAt_const (3 / 4 : ℝ) (θ s₀))
    have hval : Real.log 3 * 1 - 0 = -s₀ := by simp only [s₀]; ring
    exact hval ▸ h
  let sMap : ℝ → ℝ := fun a ↦ Real.log ((1 - a) / a)
  have hsMap_pt : sMap (3 / 4) = s₀ := by
    simp only [sMap, s₀]
    rw [show ((1 : ℝ) - 3 / 4) / (3 / 4) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hθ_sMap : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt θ (-a) (sMap a) := by
    intro a ha
    have hdiv_pos : 0 < (1 - a) / a := div_pos (by linarith [ha.2]) ha.1
    have hexp_a : Real.exp (-sMap a) = a / (1 - a) := by
      simp only [sMap, Real.exp_neg, Real.exp_log hdiv_pos, inv_div]
    have h := hasDerivAt_doublingSCGF (sMap a)
    have hval : -Real.exp (-sMap a) / (1 + Real.exp (-sMap a)) = -a := by
      rw [hexp_a]
      have h1a : 1 - a ≠ 0 := by linarith [ha.2]
      field_simp [h1a]
      ring
    exact hval ▸ h
  have hsMap_deriv : HasDerivAt sMap (-(16 / 3 : ℝ)) (3 / 4) := by
    have hnum := (hasDerivAt_const (3 / 4 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (3 / 4 : ℝ))
    have hquot := hnum.div (hasDerivAt_id' (3 / 4 : ℝ)) (by norm_num)
    have hlog := hquot.log (by norm_num : ((1 : ℝ) - 3 / 4) / (3 / 4) ≠ 0)
    have hval : ((0 - 1) * (3 / 4 : ℝ) - (1 - 3 / 4) * 1) / (3 / 4) ^ 2 /
        ((1 - 3 / 4) / (3 / 4)) = -(16 / 3 : ℝ) := by norm_num
    exact hval ▸ hlog
  have hleg_deriv : HasDerivAt (fun a : ℝ ↦ -sMap a * a - θ (sMap a)) (-s₀) (3 / 4) := by
    rw [← hsMap_pt]
    exact hasDerivAt_legendreRate (hθ_sMap (3 / 4) ⟨by norm_num, by norm_num⟩) hsMap_deriv
  have hev : (fun a : ℝ ↦ (rateFunction θ a).toReal) =ᶠ[𝓝 (3 / 4)]
      fun a : ℝ ↦ -sMap a * a - θ (sMap a) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)] with a ha
    rw [rateFunction_eq_of_hasDerivAt hconv (hθ_sMap a ha), EReal.toReal_coe]
  have hrate_deriv : HasDerivAt (fun a : ℝ ↦ (rateFunction θ a).toReal) (-s₀) (3 / 4) :=
    hleg_deriv.congr_of_eventuallyEq hev
  have hne : -s₀ ≠ s₀ := by
    have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    simp only [s₀, neg_neg]
    linarith
  have hnot_deriv : ¬ HasDerivAt (fun a : ℝ ↦ (rateFunction θ a).toReal) s₀ (3 / 4) :=
    fun hwrong ↦ hne (hrate_deriv.unique hwrong)
  exact ⟨hθ_s₀, hconv, hrate_pt, hlin_deriv, hrate_deriv, hnot_deriv, hne⟩

/-- Counterexample showing that evaluating $\tilde{\pi}_{N-1}$ at the outer state variable $x$
instead of the inner preimage variable $y$ alters the tilted Frobenius–Perron pushforward: on
$[0, 1]$ with the doubling map $f = \mathrm{Dynamics.betaMap}\,2$, observable $g(y) = y$, biasing
field $s = 1$, normalized probability density $\tilde{\pi}_{N-1}(y, s) = 2y$, and test observable
$\beta \equiv 1$, the true preimage sum
$\sum_{y \in f^{-1}(x)} e^{-s g(y)} \tilde{\pi}_{N-1}(y, s) / |f'(y)|$ and the outer-variable sum
$\sum_{y \in f^{-1}(x)} e^{-s g(y)} \tilde{\pi}_{N-1}(x, s) / |f'(y)|$ disagree both pointwise at
$x = 0$ and after integrating against $\beta$ over $[0, 1]$. -/
theorem erratum_sm_line893_dummy_var_counterexample :
    let f : ℝ → ℝ := Dynamics.betaMap 2
    let g : ℝ → ℝ := fun y ↦ y
    let s : ℝ := 1
    let π_prev : ℝ → ℝ → ℝ := fun y _ ↦ 2 * y
    let β : ℝ → ℝ := fun _ ↦ 1
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ π_prev y s) ∧
      (∫ y in (0 : ℝ)..1, π_prev y s = 1) ∧
      Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev y s) 0 ≠
        Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev 0 s) 0 ∧
      (∫ x in (0 : ℝ)..1, β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev y s) x) ≠
        ∫ x in (0 : ℝ)..1, β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev x s) x := by
  intro f g s π_prev β
  have hlog2 : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ π_prev y s := fun y hy ↦ by
    simp only [π_prev]; linarith [hy.1]
  have hnorm : ∫ y in (0 : ℝ)..1, π_prev y s = 1 := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y) y := fun y _ ↦ by
      have h := hasDerivAt_pow 2 y
      have hval : (2 : ℝ) * y ^ (2 - 1) = 2 * y := by ring
      exact hval ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hpt : Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
        (fun y ↦ Real.exp (-s * g y) * π_prev y s) 0 ≠
      Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
        (fun y ↦ Real.exp (-s * g y) * π_prev 0 s) 0 := by
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    dsimp only [f]
    rw [intervalTransferOp_betaMap_two_apply _ _ h0, intervalTransferOp_betaMap_two_apply _ _ h0]
    simp only [g, s, π_prev, hlog2]
    intro heq
    norm_num at heq
  have hint_true : (∫ x in (0 : ℝ)..1, β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
        (fun y ↦ Real.exp (-s * g y) * π_prev y s) x) = 2 - 4 * Real.exp (-1) := by
    let F₁ : ℝ → ℝ := fun x ↦ -(x + 2) * Real.exp (-x / 2) - (x + 3) * Real.exp (-(x + 1) / 2)
    let f₁ : ℝ → ℝ := fun x ↦ (x / 2) * Real.exp (-x / 2) +
      ((x + 1) / 2) * Real.exp (-(x + 1) / 2)
    have hcongr : EqOn
        (fun x ↦ β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev y s) x) f₁ (Ioo (0 : ℝ) 1) := by
      intro x hx
      dsimp only [f]
      rw [intervalTransferOp_betaMap_two_apply _ _ ⟨hx.1.le, hx.2⟩]
      simp only [β, g, s, π_prev, f₁, hlog2]
      ring_nf
    have hd₁ : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F₁ (f₁ x) x := fun x _ ↦ by
      have he_a := ((hasDerivAt_id' x).neg.div_const (2 : ℝ)).exp
      have he_b :=
        (((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))).neg.div_const (2 : ℝ)).exp
      have hp_a := ((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))).neg
      have hp_b := (hasDerivAt_id' x).add (hasDerivAt_const x (3 : ℝ))
      have h := (hp_a.mul he_a).sub (hp_b.mul he_b)
      have hval : (-(1 + 0) * Real.exp (-x / 2) +
            -(x + 2) * (Real.exp (-x / 2) * (-(1 : ℝ) / 2))) -
          ((1 + 0) * Real.exp (-(x + 1) / 2) +
            (x + 3) * (Real.exp (-(x + 1) / 2) * (-(1 + 0 : ℝ) / 2))) = f₁ x := by
        simp only [f₁]; ring
      exact hval ▸ h
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁
        ((by fun_prop : Continuous f₁).intervalIntegrable 0 1)]
    simp only [F₁]
    ring_nf
    simp only [Real.exp_zero]
    ring
  have hint_typo : (∫ x in (0 : ℝ)..1, β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
        (fun y ↦ Real.exp (-s * g y) * π_prev x s) x) =
      4 - 2 * Real.exp (-1 / 2) - 6 * Real.exp (-1) := by
    let F₂ : ℝ → ℝ := fun x ↦
      -2 * (x + 2) * Real.exp (-x / 2) - 2 * (x + 2) * Real.exp (-(x + 1) / 2)
    let f₂ : ℝ → ℝ := fun x ↦ x * Real.exp (-x / 2) + x * Real.exp (-(x + 1) / 2)
    have hcongr : EqOn
        (fun x ↦ β x * Dynamics.intervalTransferOp f (fun _ ↦ -Real.log 2)
          (fun y ↦ Real.exp (-s * g y) * π_prev x s) x) f₂ (Ioo (0 : ℝ) 1) := by
      intro x hx
      dsimp only [f]
      rw [intervalTransferOp_betaMap_two_apply _ _ ⟨hx.1.le, hx.2⟩]
      simp only [β, g, s, π_prev, f₂, hlog2]
      ring_nf
    have hd₂ : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F₂ (f₂ x) x := fun x _ ↦ by
      have he_a := ((hasDerivAt_id' x).neg.div_const (2 : ℝ)).exp
      have he_b :=
        (((hasDerivAt_id' x).add (hasDerivAt_const x (1 : ℝ))).neg.div_const (2 : ℝ)).exp
      have hp := (((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))).const_mul (-2 : ℝ))
      have hp' := (((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))).const_mul (2 : ℝ))
      have h := (hp.mul he_a).sub (hp'.mul he_b)
      have hval : ((-2 * (1 + 0)) * Real.exp (-x / 2) +
            -2 * (x + 2) * (Real.exp (-x / 2) * (-(1 : ℝ) / 2))) -
          ((2 * (1 + 0)) * Real.exp (-(x + 1) / 2) +
            2 * (x + 2) * (Real.exp (-(x + 1) / 2) * (-(1 + 0 : ℝ) / 2))) = f₂ x := by
        simp only [f₂]; ring
      exact hval ▸ h
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
        ((by fun_prop : Continuous f₂).intervalIntegrable 0 1)]
    simp only [F₂]
    ring_nf
    simp only [Real.exp_zero]
    ring
  refine ⟨hnn, hnorm, hpt, ?_⟩
  rw [hint_true, hint_typo]
  have htaylor : ∑ k ∈ Finset.range 5, (1 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one 5
  have hexp1_gt : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at htaylor
    exact htaylor
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half_gt : (100 / 61 : ℝ) < Real.exp (1 / 2) := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp_nhalf_lt : Real.exp (-1 / 2) < 61 / 100 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg]
    have hinv : (61 / 100 : ℝ)⁻¹ < Real.exp (1 / 2) := by norm_num; exact hexp_half_gt
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr hinv
  have hexp_n1_eq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hnhalf_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  intro heq
  nlinarith

end Papers.arxiv_2304_13754
