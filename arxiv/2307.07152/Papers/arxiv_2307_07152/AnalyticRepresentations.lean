module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang,
"Minimum number-phase uncertainty states via weighted Bergman spaces",
arXiv:2307.07152 (v1), https://arxiv.org/abs/2307.07152.
Original paper copyright (c) 2023 Yi C. Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2307_07152.HardySpace
public import Papers.arxiv_2307_07152.NumberPhaseOperators
public import Papers.arxiv_2307_07152.WeightedBergmanSpace

/-!
# Analytic Number-Phase Representations and Hardy-Space Minimum Uncertainty States

This module instantiates the Hilbert-space number operator $N$ and exponential phase operator $\Phi$
from `Papers.arxiv_2307_07152.NumberPhaseOperators` on the weighted Bergman Hilbert spaces
$\mathcal{H}_\lambda(\mathbb{D})$ (`WeightedBergmanHilbert lam`, $\lambda > 1$) and on the disc
Hardy space $\mathcal{H}_1(\mathbb{D}) = H^2(\mathbb{D})$ (`Complex.DiskHardySpace 2`),
establishing their concrete analytic and shift-operator formulas together with the complete
Hardy-space classification of minimum number-phase uncertainty states:

1. **Weighted Bergman and Hardy number-phase operators**: `bergmanNumberOp`, `bergmanPhaseOp`,
   `hardyNumberOp`, and `hardyPhaseOp`, realizing $(N, \Phi_\lambda)$ on
   $\mathcal{H}_\lambda(\mathbb{D})$ and $(N, \Phi_1)$ on $\mathcal{H}_1(\mathbb{D})$.
2. **Differential representation of the number operator**: on the open unit disc
   `Metric.ball (0 : ℂ) 1`, both `bergmanNumberOp` and `hardyNumberOp` act as the Euler
   differential operator $(N f)(z) = z f'(z)$.
3. **Backward and forward shifts on $\mathcal{H}_1(\mathbb{D})$**: on `Metric.ball (0 : ℂ) 1`,
   `hardyPhaseOp` acts as the difference-quotient backward shift
   $(\Phi_1 f)(z) = (f(z) - f(0)) / z$ for $z \neq 0$ with removable value $(\Phi_1 f)(0) = f'(0)$,
   while its Hilbert-space adjoint `hardyPhaseOp.adjoint` acts as multiplication by $z$,
   $(\Phi_1^* f)(z) = z f(z)$, with iterates $((\Phi_1^*)^k f)(z) = z^k f(z)$.
4. **Sharp composition and Leibniz identities on $\mathcal{H}_1(\mathbb{D})$**: on
   $\mathcal{D}(N) \subseteq \mathcal{H}_1(\mathbb{D})$, $\Phi_1 N = \partial_z$,
   $\Phi_1^* \Phi_1 N = N$, and $N \Phi_1 = \partial_z - \Phi_1 = \Phi_1 N - \Phi_1$, yielding the
   commutation relation $[\Phi_1, N] = \Phi_1$, alongside explicit refutations of $\Phi_1 N = N$ and
   $N \Phi_1 = N - \Phi_1$ on the unit monomial $z$ and the exact characterization of
   $\Phi_1 N f = N f$.
5. **Hardy-space minimum uncertainty states**: the shifted Barut–Girardello states
   `hardyCoherentState` evaluate on `Metric.ball (0 : ℂ) 1` to
   $c z^k \sum_{n=0}^\infty \frac{w^n}{n!} z^n = c z^k e^{w z}$, classify all minimum number-phase
   uncertainty states on $\mathcal{H}_1(\mathbb{D})$, and satisfy the expectation consistency
   identity $\langle N \rangle_f - w \overline{\langle \Phi_1 \rangle_f} = k$.

## Main declarations

* `Papers.arxiv_2307_07152.bergmanNumberOp`, `Papers.arxiv_2307_07152.bergmanPhaseOp`,
  `Papers.arxiv_2307_07152.hardyNumberOp`, `Papers.arxiv_2307_07152.hardyPhaseOp`: concrete
  number and exponential phase operators on `WeightedBergmanHilbert lam` and `DiskHardySpace 2`.
* `Papers.arxiv_2307_07152.bergmanNumberOp_apply_of_mem`,
  `Papers.arxiv_2307_07152.hardyNumberOp_apply_of_mem`: Euler differential formula
  $(N f)(z) = z f'(z)$ on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2307_07152.mul_hardyPhaseOp_apply_of_mem`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_apply_of_mem_ne_zero`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_apply_zero`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_adjoint_apply_of_mem`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_adjoint_pow_apply_of_mem`: backward-shift and
  forward-shift formulas on `DiskHardySpace 2`.
* `Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_ne_self_basis_one`,
  `Papers.arxiv_2307_07152.hardyNumberOp_hardyPhaseOp_ne_sub_basis_one`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_eq_iff`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_apply_of_mem`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_adjoint_hardyPhaseOp_hardyNumberOp`,
  `Papers.arxiv_2307_07152.hardyNumberOp_hardyPhaseOp_apply_of_mem`,
  `Papers.arxiv_2307_07152.hardyPhaseOp_hardyNumberOp_comm`: counterexamples, constant-state
  characterization, and sharp repaired derivative and Leibniz identities on `DiskHardySpace 2`.
* `Papers.arxiv_2307_07152.hardyCoherentState`,
  `Papers.arxiv_2307_07152.hardyCoherentState_apply_of_mem_series`,
  `Papers.arxiv_2307_07152.hardyCoherentState_apply_of_mem`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_hardy_iff`,
  `Papers.arxiv_2307_07152.expectation_hardyCoherentState_sub`: shifted Barut–Girardello
  coherent states $c z^k e^{w z}$, classification of minimum uncertainty states on
  `DiskHardySpace 2`, and consistency identity.

## Source correspondence

* `arXiv:2307.07152v1`, Section 1 (Introduction, Example 1.1):
  - Number and exponential phase operators $(N, \Phi_\lambda)$ on $\mathcal{H}_\lambda(\mathbb{D})$
    and $(N, \Phi_1)$ on $\mathcal{H}_1(\mathbb{D})$: `bergmanNumberOp`, `bergmanPhaseOp`,
    `hardyNumberOp`, `hardyPhaseOp`.
  - Analytic differential representation $N f(z) = z \frac{\partial}{\partial z} f(z)$:
    `bergmanNumberOp_apply_of_mem`, `hardyNumberOp_apply_of_mem`.
  - Backward and forward shifts $\Phi_1 f(z) = (f(z) - f(0)) / z$ and $\Phi_1^* f(z) = z f(z)$ on
    $\mathcal{H}_1(\mathbb{D})$: `mul_hardyPhaseOp_apply_of_mem`,
    `hardyPhaseOp_apply_of_mem_ne_zero`, `hardyPhaseOp_apply_zero`,
    `hardyPhaseOp_adjoint_apply_of_mem`, `hardyPhaseOp_adjoint_pow_apply_of_mem`.
  - Composition and Leibniz relation leading to equation (1) ($[\Phi_1, N] = \Phi_1$):
    `hardyPhaseOp_hardyNumberOp_apply_of_mem`,
    `hardyPhaseOp_adjoint_hardyPhaseOp_hardyNumberOp`,
    `hardyNumberOp_hardyPhaseOp_apply_of_mem`, `hardyPhaseOp_hardyNumberOp_comm`.
* `arXiv:2307.07152v1`, Section 3 (Conclusion):
  - Hardy-space $\lambda \to 1$ minimum uncertainty states
    $c z^k \sum_{n=0}^\infty \frac{w^n}{n!} z^n = c z^k e^{w z}$ (shifted Barut–Girardello states):
    `hardyCoherentState`, `hardyCoherentState_apply_of_mem_series`,
    `hardyCoherentState_apply_of_mem`, `isMinUncertaintyState_hardy_iff`,
    `expectation_hardyCoherentState_sub`.

## Formalization notes

* `arXiv:2307.07152v1`, Section 1, Example 1.1 (line 372): for $\Phi_1 f(z) = (f(z) - f(0)) / z$
  and $N f(z) = z \partial_z f(z)$ on $\mathcal{H}_1(\mathbb{D})$, the text writes
  $\Phi_1 N = N$ and $N \Phi_1 = N - \Phi_1$. Because dividing $(N f)(z) = z f'(z)$ by $z$ removes
  the factor of $z$, the compositions satisfy $\Phi_1 N = \partial_z$
  (`hardyPhaseOp_hardyNumberOp_apply_of_mem`, with $\Phi_1^* \Phi_1 N = N$ in
  `hardyPhaseOp_adjoint_hardyPhaseOp_hardyNumberOp`) and
  $N \Phi_1 = \partial_z - \Phi_1 = \Phi_1 N - \Phi_1$
  (`hardyNumberOp_hardyPhaseOp_apply_of_mem`), whose difference still gives the stated
  commutator $[\Phi_1, N] = \Phi_1$ (`hardyPhaseOp_hardyNumberOp_comm`). On the unit basis state
  $e_1(z) = z \in \mathcal{H}_1(\mathbb{D})$, $\Phi_1 N e_1 = 1 \neq z = N e_1$
  (`hardyPhaseOp_hardyNumberOp_ne_self_basis_one`) and
  $N \Phi_1 e_1 = 0 \neq z - 1 = (N - \Phi_1) e_1$
  (`hardyNumberOp_hardyPhaseOp_ne_sub_basis_one`); more generally, $\Phi_1 N f = N f$ holds for
  $f \in \mathcal{D}(N)$ if and only if $f = f(0) e_0$ is constant
  (`hardyPhaseOp_hardyNumberOp_eq_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_07152

open Complex Metric
open scoped InnerProductSpace LinearPMap DiskHardySpace

/-! ### 1. Concrete Weighted Bergman and Hardy Number-Phase Operators -/

/-- The unbounded self-adjoint number operator $N = \sum_{n=0}^\infty n |e_n\rangle\langle e_n|$
on the weighted Bergman Hilbert space `WeightedBergmanHilbert lam` ($\lambda > 1$). -/
def bergmanNumberOp (lam : ℝ) [Fact (1 < lam)] :
    WeightedBergmanHilbert lam →ₗ.[ℂ] WeightedBergmanHilbert lam :=
  numberOp (bergmanBasis lam)

/-- Definitional expansion of `bergmanNumberOp`. -/
theorem bergmanNumberOp_def (lam : ℝ) [Fact (1 < lam)] :
    bergmanNumberOp lam = numberOp (bergmanBasis lam) :=
  rfl

/-- The bounded exponential phase operator $\Phi_\lambda = \sum_{n=0}^\infty |e_n\rangle\langle
e_{n+1}|$ on the weighted Bergman Hilbert space `WeightedBergmanHilbert lam` ($\lambda > 1$). -/
def bergmanPhaseOp (lam : ℝ) [Fact (1 < lam)] :
    WeightedBergmanHilbert lam →L[ℂ] WeightedBergmanHilbert lam :=
  phaseOp (bergmanBasis lam)

/-- Definitional expansion of `bergmanPhaseOp`. -/
theorem bergmanPhaseOp_def (lam : ℝ) [Fact (1 < lam)] :
    bergmanPhaseOp lam = phaseOp (bergmanBasis lam) :=
  rfl

/-- The unbounded self-adjoint number operator $N = \sum_{n=0}^\infty n |z^n\rangle\langle z^n|$
on the disc Hardy space `Complex.DiskHardySpace 2` ($\mathcal{H}_1(\mathbb{D})$). -/
def hardyNumberOp : Complex.DiskHardySpace 2 →ₗ.[ℂ] Complex.DiskHardySpace 2 :=
  numberOp DiskHardySpace.hardyTaylorBasis

/-- Definitional expansion of `hardyNumberOp`. -/
theorem hardyNumberOp_def :
    hardyNumberOp = numberOp DiskHardySpace.hardyTaylorBasis :=
  rfl

/-- The bounded exponential phase (backward shift) operator
$\Phi_1 = \sum_{n=0}^\infty |z^n\rangle\langle z^{n+1}|$ on the disc Hardy space
`Complex.DiskHardySpace 2` ($\mathcal{H}_1(\mathbb{D})$). -/
def hardyPhaseOp : Complex.DiskHardySpace 2 →L[ℂ] Complex.DiskHardySpace 2 :=
  phaseOp DiskHardySpace.hardyTaylorBasis

/-- Definitional expansion of `hardyPhaseOp`. -/
theorem hardyPhaseOp_def :
    hardyPhaseOp = phaseOp DiskHardySpace.hardyTaylorBasis :=
  rfl

/-! ### 2. Analytic Differential Representations of the Number Operator -/

/-- Analytic Euler-derivative representation $(N f)(z) = z f'(z)$ of `bergmanNumberOp lam` on
`Metric.ball (0 : ℂ) 1` for every domain state `f ∈ (bergmanNumberOp lam).domain`. -/
@[simp, grind =]
theorem bergmanNumberOp_apply_of_mem (lam : ℝ) [Fact (1 < lam)] {f : WeightedBergmanHilbert lam}
    (hf : f ∈ (bergmanNumberOp lam).domain) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bergmanNumberOp lam ⟨f, hf⟩ z = z * deriv f z := by
  have h1 := (hasSum_numberOp (bergmanBasis lam) hf).mapL
    (WeightedBergmanHilbert.evalCLM lam z hz)
  rw [WeightedBergmanHilbert.evalCLM_apply] at h1
  have h1' : HasSum
      (fun n : ℕ ↦ (n : ℂ) * ⟪bergmanBasis lam n, f⟫_ℂ * bergmanBasis lam n z)
      (bergmanNumberOp lam ⟨f, hf⟩ z) :=
    h1.congr_fun fun n ↦ by
      rw [WeightedBergmanHilbert.evalCLM_apply, WeightedBergmanHilbert.smul_apply]
  exact h1'.unique (hasSum_nat_mul_inner_bergmanBasis f hz)

/-- Analytic Euler-derivative representation $(N f)(z) = z f'(z)$ of `hardyNumberOp` on
`Metric.ball (0 : ℂ) 1` for every domain state `f ∈ hardyNumberOp.domain`. -/
@[simp, grind =]
theorem hardyNumberOp_apply_of_mem {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyNumberOp ⟨f, hf⟩ z = z * deriv f z := by
  have h1 := (hasSum_numberOp DiskHardySpace.hardyTaylorBasis hf).mapL
    (Complex.DiskHardySpace.evalCLM 2 z hz)
  rw [Complex.DiskHardySpace.evalCLM_apply] at h1
  have h1' : HasSum
      (fun n : ℕ ↦ (n : ℂ) * ⟪DiskHardySpace.hardyTaylorBasis n, f⟫_ℂ * z ^ n)
      (hardyNumberOp ⟨f, hf⟩ z) :=
    h1.congr_fun fun n ↦ by
      rw [Complex.DiskHardySpace.evalCLM_apply, Complex.DiskHardySpace.smul_apply,
        DiskHardySpace.hardyTaylorBasis_apply_of_mem n hz]
  exact h1'.unique (DiskHardySpace.hasSum_nat_mul_inner_hardyTaylorBasis_mul_pow f hz)

/-! ### 3. Backward and Forward Shifts on $\mathcal{H}_1(\mathbb{D})$ -/

/-- For every `f : Complex.DiskHardySpace 2` and `z ∈ Metric.ball (0 : ℂ) 1`,
`z * hardyPhaseOp f z = f z - f 0`. -/
theorem mul_hardyPhaseOp_apply_of_mem (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * hardyPhaseOp f z = f z - f 0 := by
  have h1 := ((hasSum_phaseOp DiskHardySpace.hardyTaylorBasis f).mapL
    (Complex.DiskHardySpace.evalCLM 2 z hz)).mul_left z
  rw [Complex.DiskHardySpace.evalCLM_apply, ← hardyPhaseOp_def] at h1
  have h1' : HasSum
      (fun n : ℕ ↦ ⟪DiskHardySpace.hardyTaylorBasis (n + 1), f⟫_ℂ * z ^ (n + 1))
      (z * hardyPhaseOp f z) :=
    h1.congr_fun fun n ↦ by
      rw [Complex.DiskHardySpace.evalCLM_apply, Complex.DiskHardySpace.smul_apply,
        DiskHardySpace.hardyTaylorBasis_apply_of_mem n hz, pow_succ']
      ring
  have h2 := (hasSum_nat_add_iff' 1).mpr
    (DiskHardySpace.hasSum_inner_hardyTaylorBasis_mul_pow f hz)
  simp only [Finset.sum_range_one, pow_zero, mul_one,
    ← DiskHardySpace.apply_zero_eq_inner_hardyTaylorBasis_zero] at h2
  exact h1'.unique h2

/-- Backward-shift formula $(\Phi_1 f)(z) = (f(z) - f(0)) / z$ for `hardyPhaseOp` at every nonzero
point `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem hardyPhaseOp_apply_of_mem_ne_zero (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    hardyPhaseOp f z = (f z - f 0) / z := by
  rw [eq_div_iff hz0, mul_comm, mul_hardyPhaseOp_apply_of_mem f hz]

/-- Removable-singularity value $(\Phi_1 f)(0) = f'(0)$ of `hardyPhaseOp` at the origin. -/
@[simp, grind =]
theorem hardyPhaseOp_apply_zero (f : Complex.DiskHardySpace 2) :
    hardyPhaseOp f 0 = deriv f 0 := by
  rw [DiskHardySpace.apply_zero_eq_inner_hardyTaylorBasis_zero, hardyPhaseOp_def,
    inner_basis_phaseOp, zero_add, DiskHardySpace.inner_hardyTaylorBasis,
    Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, iteratedDeriv_one]

/-- Forward-shift formula $(\Phi_1^* f)(z) = z f(z)$ for `hardyPhaseOp.adjoint` on
`Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hardyPhaseOp_adjoint_apply_of_mem (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyPhaseOp.adjoint f z = z * f z := by
  have h1 := (hasSum_phaseOp_adjoint DiskHardySpace.hardyTaylorBasis f).mapL
    (Complex.DiskHardySpace.evalCLM 2 z hz)
  rw [Complex.DiskHardySpace.evalCLM_apply, ← hardyPhaseOp_def] at h1
  have h1' : HasSum
      (fun n : ℕ ↦ z * (⟪DiskHardySpace.hardyTaylorBasis n, f⟫_ℂ * z ^ n))
      (hardyPhaseOp.adjoint f z) :=
    h1.congr_fun fun n ↦ by
      rw [Complex.DiskHardySpace.evalCLM_apply, Complex.DiskHardySpace.smul_apply,
        DiskHardySpace.hardyTaylorBasis_apply_of_mem (n + 1) hz, pow_succ']
      ring
  exact h1'.unique ((DiskHardySpace.hasSum_inner_hardyTaylorBasis_mul_pow f hz).mul_left z)

/-- Iterated forward-shift formula $((\Phi_1^*)^k f)(z) = z^k f(z)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem hardyPhaseOp_adjoint_pow_apply_of_mem (k : ℕ) (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((hardyPhaseOp.adjoint) ^ k) f z = z ^ k * f z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hardyPhaseOp_adjoint_apply_of_mem _ hz, ih, pow_succ', mul_assoc]

/-! ### 4. Counterexamples and Sharp Repaired Leibniz Identities on $\mathcal{H}_1(\mathbb{D})$ -/

/-- On the unit monomial $e_1(z) = z$ (`DiskHardySpace.hardyTaylorBasis 1`), $\Phi_1 (N e_1) = e_0$
whereas $N e_1 = e_1$, refuting the operator equality $\Phi_1 N = N$. -/
theorem hardyPhaseOp_hardyNumberOp_ne_self_basis_one :
    hardyPhaseOp (hardyNumberOp ⟨DiskHardySpace.hardyTaylorBasis 1,
      basis_mem_numberOp_domain _ 1⟩) ≠
    hardyNumberOp ⟨DiskHardySpace.hardyTaylorBasis 1,
      basis_mem_numberOp_domain _ 1⟩ := by
  intro heq
  have hN1 : hardyNumberOp ⟨DiskHardySpace.hardyTaylorBasis 1,
      basis_mem_numberOp_domain _ 1⟩ =
      DiskHardySpace.hardyTaylorBasis 1 := by
    change numberOp DiskHardySpace.hardyTaylorBasis
      ⟨DiskHardySpace.hardyTaylorBasis 1, _⟩ = _
    rw [numberOp_basis, Nat.cast_one, one_smul]
  have hΦ1 : hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1) =
      DiskHardySpace.hardyTaylorBasis 0 := by
    rw [hardyPhaseOp_def, phaseOp_basis_succ]
  rw [hN1, hΦ1] at heq
  have h0 := congrArg (fun g : Complex.DiskHardySpace 2 ↦ g 0) heq
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [DiskHardySpace.hardyTaylorBasis_apply_of_mem 0 hz,
    DiskHardySpace.hardyTaylorBasis_apply_of_mem 1 hz, pow_zero, pow_one] at h0
  exact one_ne_zero h0

/-- On the unit monomial $e_1(z) = z$ (`DiskHardySpace.hardyTaylorBasis 1`), $N (\Phi_1 e_1) = 0$
whereas $N e_1 - \Phi_1 e_1 = e_1 - e_0$, refuting the operator equality
$N \Phi_1 = N - \Phi_1$. -/
theorem hardyNumberOp_hardyPhaseOp_ne_sub_basis_one :
    hardyNumberOp ⟨hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1),
      phaseOp_mem_numberOp_domain _
        (basis_mem_numberOp_domain _ 1)⟩ ≠
    hardyNumberOp ⟨DiskHardySpace.hardyTaylorBasis 1,
      basis_mem_numberOp_domain _ 1⟩ -
      hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1) := by
  intro heq
  have hΦ1 : hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1) =
      DiskHardySpace.hardyTaylorBasis 0 := by
    rw [hardyPhaseOp_def, phaseOp_basis_succ]
  have hsub0 :
      (⟨hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1),
          phaseOp_mem_numberOp_domain _
            (basis_mem_numberOp_domain _ 1)⟩ : hardyNumberOp.domain) =
        ⟨DiskHardySpace.hardyTaylorBasis 0,
          basis_mem_numberOp_domain _ 0⟩ :=
    Subtype.ext hΦ1
  have hLHS : hardyNumberOp ⟨hardyPhaseOp (DiskHardySpace.hardyTaylorBasis 1),
      phaseOp_mem_numberOp_domain _
        (basis_mem_numberOp_domain _ 1)⟩ = 0 := by
    rw [congrArg hardyNumberOp hsub0]
    change numberOp DiskHardySpace.hardyTaylorBasis
      ⟨DiskHardySpace.hardyTaylorBasis 0, _⟩ = 0
    rw [numberOp_basis, Nat.cast_zero, zero_smul]
  have hN1 : hardyNumberOp ⟨DiskHardySpace.hardyTaylorBasis 1,
      basis_mem_numberOp_domain _ 1⟩ =
      DiskHardySpace.hardyTaylorBasis 1 := by
    change numberOp DiskHardySpace.hardyTaylorBasis
      ⟨DiskHardySpace.hardyTaylorBasis 1, _⟩ = _
    rw [numberOp_basis, Nat.cast_one, one_smul]
  rw [hLHS, hN1, hΦ1] at heq
  have h0 := congrArg (fun g : Complex.DiskHardySpace 2 ↦ g 0) heq
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  rw [Complex.DiskHardySpace.zero_apply, Complex.DiskHardySpace.sub_apply,
    DiskHardySpace.hardyTaylorBasis_apply_of_mem 1 hz,
    DiskHardySpace.hardyTaylorBasis_apply_of_mem 0 hz, pow_one, pow_zero, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0.symm)

/-- For `f ∈ hardyNumberOp.domain`, the equality $\Phi_1 (N f) = N f$ holds if and only if $f$ is a
scalar multiple $f(0) e_0$ of the constant basis state `DiskHardySpace.hardyTaylorBasis 0`. -/
theorem hardyPhaseOp_hardyNumberOp_eq_iff {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) :
    hardyPhaseOp (hardyNumberOp ⟨f, hf⟩) = hardyNumberOp ⟨f, hf⟩ ↔
      f = f 0 • DiskHardySpace.hardyTaylorBasis 0 := by
  let b := DiskHardySpace.hardyTaylorBasis
  have hf' : f ∈ (numberOp b).domain := hf
  constructor
  · intro heq
    have hsucc : ∀ n : ℕ, b.repr f (n + 1) = 0 := by
      intro n
      induction n with
      | zero =>
        have h0 := congrArg (fun u : Complex.DiskHardySpace 2 ↦ b.repr u 0) heq
        change b.repr (phaseOp b (numberOp b ⟨f, hf'⟩)) 0 =
          b.repr (numberOp b ⟨f, hf'⟩) 0 at h0
        simpa using h0
      | succ n ih =>
        have hn := congrArg (fun u : Complex.DiskHardySpace 2 ↦ b.repr u (n + 1)) heq
        change b.repr (phaseOp b (numberOp b ⟨f, hf'⟩)) (n + 1) =
          b.repr (numberOp b ⟨f, hf'⟩) (n + 1) at hn
        rw [repr_phaseOp, repr_numberOp, repr_numberOp, ih, mul_zero] at hn
        exact (mul_eq_zero.mp hn).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1)))
    apply b.repr.injective; ext m
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply]
    rcases m with _ | n
    · simp [b, DiskHardySpace.apply_zero_eq_inner_hardyTaylorBasis_zero]
    · simp [hsucc n]
  · intro hf0
    have hsub : (⟨f, hf⟩ : hardyNumberOp.domain) =
        f 0 • ⟨b 0, basis_mem_numberOp_domain b 0⟩ :=
      Subtype.ext hf0
    have hNf : hardyNumberOp ⟨f, hf⟩ = 0 := by
      rw [congrArg hardyNumberOp hsub, LinearPMap.map_smul]
      change f 0 • numberOp b ⟨b 0, _⟩ = 0
      rw [numberOp_basis, Nat.cast_zero, zero_smul, smul_zero]
    rw [hNf, map_zero]

/-- Sharp composition identity $(\Phi_1 N f)(z) = f'(z)$ on `Metric.ball (0 : ℂ) 1` for every
`f ∈ hardyNumberOp.domain`. -/
theorem hardyPhaseOp_hardyNumberOp_apply_of_mem {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyPhaseOp (hardyNumberOp ⟨f, hf⟩) z = deriv f z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hf' : f ∈ (numberOp DiskHardySpace.hardyTaylorBasis).domain := hf
    rw [DiskHardySpace.apply_zero_eq_inner_hardyTaylorBasis_zero]
    change ⟪DiskHardySpace.hardyTaylorBasis 0,
      phaseOp DiskHardySpace.hardyTaylorBasis
        (numberOp DiskHardySpace.hardyTaylorBasis ⟨f, hf'⟩)⟫_ℂ = deriv f 0
    rw [inner_basis_phaseOp, inner_basis_numberOp, zero_add,
      Nat.cast_one, one_mul, DiskHardySpace.inner_hardyTaylorBasis,
      Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, Nat.factorial_one, Nat.cast_one,
      inv_one, one_mul, iteratedDeriv_one]
  · rw [hardyPhaseOp_apply_of_mem_ne_zero _ hz hz0, hardyNumberOp_apply_of_mem hf hz,
      hardyNumberOp_apply_of_mem hf (mem_ball_self zero_lt_one), zero_mul, sub_zero,
      mul_div_cancel_left₀ _ hz0]

/-- Adjoint-projection identity $\Phi_1^* (\Phi_1 (N f)) = N f$ for every
`f ∈ hardyNumberOp.domain`. -/
theorem hardyPhaseOp_adjoint_hardyPhaseOp_hardyNumberOp {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) :
    hardyPhaseOp.adjoint (hardyPhaseOp (hardyNumberOp ⟨f, hf⟩)) = hardyNumberOp ⟨f, hf⟩ := by
  ext z hz
  rw [hardyPhaseOp_adjoint_apply_of_mem _ hz, hardyPhaseOp_hardyNumberOp_apply_of_mem hf hz,
    hardyNumberOp_apply_of_mem hf hz]

/-- Number-phase commutation relation $[\Phi_1, N] = \Phi_1$ on `hardyNumberOp.domain`:
`hardyPhaseOp (hardyNumberOp ⟨f, hf⟩) - hardyNumberOp ⟨hardyPhaseOp f, _⟩ = hardyPhaseOp f`. -/
theorem hardyPhaseOp_hardyNumberOp_comm {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) :
    hardyPhaseOp (hardyNumberOp ⟨f, hf⟩) -
      hardyNumberOp ⟨hardyPhaseOp f, phaseOp_mem_numberOp_domain _ hf⟩ =
      hardyPhaseOp f :=
  phaseOp_numberOp_comm DiskHardySpace.hardyTaylorBasis hf

/-- Sharp Leibniz-rule identity $(N \Phi_1 f)(z) = f'(z) - (\Phi_1 f)(z)$ on
`Metric.ball (0 : ℂ) 1` for every `f ∈ hardyNumberOp.domain`. -/
theorem hardyNumberOp_hardyPhaseOp_apply_of_mem {f : Complex.DiskHardySpace 2}
    (hf : f ∈ hardyNumberOp.domain) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyNumberOp ⟨hardyPhaseOp f, phaseOp_mem_numberOp_domain _ hf⟩ z =
      deriv f z - hardyPhaseOp f z := by
  have heq : hardyNumberOp ⟨hardyPhaseOp f, phaseOp_mem_numberOp_domain _ hf⟩ =
      hardyPhaseOp (hardyNumberOp ⟨f, hf⟩) - hardyPhaseOp f :=
    eq_sub_iff_add_eq.mpr ((sub_eq_iff_eq_add'.mp (hardyPhaseOp_hardyNumberOp_comm hf)).symm)
  rw [heq, Complex.DiskHardySpace.sub_apply, hardyPhaseOp_hardyNumberOp_apply_of_mem hf hz]

/-! ### 5. Hardy-Space Minimum Uncertainty States (Shifted Barut–Girardello States) -/

/-- Shifted Barut–Girardello coherent state
$f_{w, k, c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} z^n = c z^k e^{w z}$ on the disc Hardy
space `Complex.DiskHardySpace 2` ($\mathcal{H}_1(\mathbb{D})$). -/
def hardyCoherentState (w : ℂ) (k : ℕ) (c : ℂ) : Complex.DiskHardySpace 2 :=
  shiftedCoherentState DiskHardySpace.hardyTaylorBasis w k c

/-- Definitional expansion of `hardyCoherentState`. -/
theorem hardyCoherentState_def (w : ℂ) (k : ℕ) (c : ℂ) :
    hardyCoherentState w k c =
      shiftedCoherentState DiskHardySpace.hardyTaylorBasis w k c :=
  rfl

private lemma hasSum_pow_div_factorial_mul_pow (w z : ℂ) :
    HasSum (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) * z ^ n) (Complex.exp (w * z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp (w * z)).congr_fun fun n ↦ ?_
  rw [mul_pow, div_mul_eq_mul_div]

/-- Closed-form analytic evaluation $f_{w, k, c}(z) = c z^k e^{w z}$ of `hardyCoherentState w k c`
on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hardyCoherentState_apply_of_mem (w : ℂ) (k : ℕ) (c : ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyCoherentState w k c z = c * z ^ k * Complex.exp (w * z) := by
  have h1 := (hasSum_shiftedCoherentState
    DiskHardySpace.hardyTaylorBasis w k c).mapL (Complex.DiskHardySpace.evalCLM 2 z hz)
  rw [Complex.DiskHardySpace.evalCLM_apply, ← hardyCoherentState_def] at h1
  have h1' : HasSum
      (fun n : ℕ ↦ (c * z ^ k) * ((w ^ n / (n.factorial : ℂ)) * z ^ n))
      (hardyCoherentState w k c z) :=
    h1.congr_fun fun n ↦ by
      rw [Complex.DiskHardySpace.evalCLM_apply, Complex.DiskHardySpace.smul_apply,
        DiskHardySpace.hardyTaylorBasis_apply_of_mem (n + k) hz, pow_add]
      ring
  exact h1'.unique ((hasSum_pow_div_factorial_mul_pow w z).mul_left (c * z ^ k))

/-- Power-series representation $f_{w, k, c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} z^n$ of
`hardyCoherentState w k c` on `Metric.ball (0 : ℂ) 1`. -/
theorem hardyCoherentState_apply_of_mem_series (w : ℂ) (k : ℕ) (c : ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyCoherentState w k c z =
      c * z ^ k * ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * z ^ n := by
  rw [hardyCoherentState_apply_of_mem w k c hz, (hasSum_pow_div_factorial_mul_pow w z).tsum_eq]

private lemma norm_sq_mul_tsum_eq_one_iff (w c : ℂ) :
    ‖c‖ ^ 2 * (∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2) = 1 ↔
      ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ c * c)⁻¹ := by
  let b := DiskHardySpace.hardyTaylorBasis
  set S : ℝ := ∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2
  have h0 : b.repr (coherentBaseVec b w) 0 = 1 := by simp
  have hne : coherentBaseVec b w ≠ 0 := fun h ↦ by simp [h] at h0
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [← norm_sq_coherentBaseVec b w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_inj]
  constructor
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0' ↦ by rw [h0', zero_mul] at h; exact zero_ne_one h
    exact eq_inv_of_mul_eq_one_right h
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0' ↦ by rw [h0', inv_zero] at h; exact hS_pos.ne' h
    rw [h, mul_inv_cancel₀ hc2]

/-- **Hardy-space minimum number-phase uncertainty classification.** A vector
`f : Complex.DiskHardySpace 2` is a minimum uncertainty state for `(hardyNumberOp, hardyPhaseOp)`
if and only if `f = hardyCoherentState w k c` for some `w : ℂ`, `k : ℕ`, and `c : ℂ` satisfying
`∑'_{n=0}^∞ ‖w‖^(2n) / (n!)² = (conj c * c)⁻¹`. -/
theorem isMinUncertaintyState_hardy_iff (f : Complex.DiskHardySpace 2) :
    IsMinUncertaintyState DiskHardySpace.hardyTaylorBasis f ↔
      ∃ (w : ℂ) (k : ℕ) (c : ℂ),
        ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ c * c)⁻¹ ∧
        f = hardyCoherentState w k c := by
  rw [isMinUncertaintyState_iff_shiftedCoherentState]
  refine exists_congr fun w ↦ exists_congr fun k ↦ exists_congr fun c ↦ ?_
  rw [norm_sq_mul_tsum_eq_one_iff, hardyCoherentState_def]

/-- **Expectation consistency identity on $\mathcal{H}_1(\mathbb{D})$**: for every normalized
Hardy coherent state `f = hardyCoherentState w k c`,
`⟨N⟩_f - w * conj(⟨Φ_1⟩_f) = k`. -/
theorem expectation_hardyCoherentState_sub (w : ℂ) (k : ℕ) {c : ℂ}
    (hc : ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ c * c)⁻¹) :
    expectationUnbounded hardyNumberOp (hardyCoherentState w k c)
        (shiftedCoherentState_mem_numberOp_domain _ w k c) -
      w * starRingEnd ℂ
        (expectationBounded hardyPhaseOp (hardyCoherentState w k c)) =
      (k : ℂ) :=
  expectation_shiftedCoherentState_sub DiskHardySpace.hardyTaylorBasis w k
    ((norm_sq_mul_tsum_eq_one_iff w c).mpr hc)

end Papers.arxiv_2307_07152

end
