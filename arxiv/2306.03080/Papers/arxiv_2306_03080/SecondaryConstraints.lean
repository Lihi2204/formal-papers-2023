module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Valenzuela, "Quantization of
   counterexamples to Dirac's conjecture", arXiv:2306.03080 (v1),
   https://arxiv.org/abs/2306.03080. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03080.TotalHamiltonian

import TauCeti.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Secondary Constraints, Cauchy-Surface Equivalence, and Ineffective Generators

Formalizes the Dirac secondary constraint chain `c_{(n)}`, its exact alternating-sign relation to
time derivatives `d^n c_{(0)} / dt^n = (-1)^n c_{(n)}`, Cauchy-surface initial-condition
equivalence (via constant-derivative and Grönwall criteria), ineffective first-class constraints,
Castellani gauge-symmetry generator reduction, and non-vacuity witnesses for Section 2 of Mauricio
Valenzuela, *Quantization of counterexamples to Dirac's conjecture* (`arXiv:2306.03080v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03080.timeDerivConstraint_eq_neg_diracSecondaryConstraint`,
  `Papers.arxiv_2306_03080.iteratedDeriv_comp_eq_diracSecondaryConstraint`,
  `Papers.arxiv_2306_03080.diracSecondaryConstraint_eq_zero_of_primary_eq_zero`: consistency chain
  and time-derivative identities along integral curves.
* `Papers.arxiv_2306_03080.constraint_eq_zero_of_deriv_eq_zero`,
  `Papers.arxiv_2306_03080.constraint_eq_zero_iff_at_zero_of_poissonBracket_eq_zero`,
  `Papers.arxiv_2306_03080.constraint_eq_zero_of_gronwall_poissonBracket`,
  `Papers.arxiv_2306_03080.constraint_eq_zero_of_gronwall_mem_Icc`: equivalence of secondary
  constraints with Cauchy-surface initial conditions.
* `Papers.arxiv_2306_03080.poissonBracket_eq_zero_of_isIneffectiveOn`,
  `Papers.arxiv_2306_03080.isIneffectiveOn_mul_sq`,
  `Papers.arxiv_2306_03080.isFirstClassOn_of_isIneffectiveOn`,
  `Papers.arxiv_2306_03080.poissonBracket_canonical_eq_zero_of_isFirstClassOn`,
  `Papers.arxiv_2306_03080.poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn`:
  first-class, ineffective, and Castellani chain theorems.
* `Papers.arxiv_2306_03080.nonvacuous_totalHamiltonian_witness`,
  `Papers.arxiv_2306_03080.nonvacuous_constrained_legendre_witness`: non-vacuity witnesses on
  canonical phase space.

## Source correspondence

`main.tex` (Section 2, `arXiv:2306.03080v1`):
* Eqs. (6)–(7) (`main.tex:177–183`): `iteratedDeriv_comp_eq_diracSecondaryConstraint`,
  `diracSecondaryConstraint_eq_zero_of_primary_eq_zero`, `constraint_eq_zero_of_deriv_eq_zero`.
* Eq. (9) (`main.tex:195–197`) and lines 186–205:
  `poissonBracket_canonical_eq_zero_of_isFirstClassOn`,
  `poissonBracket_eq_zero_of_isIneffectiveOn`, `isIneffectiveOn_mul_sq`,
  `poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn`.

## Formalization Notes

See `README.md#formalization-notes` for the sign repair `d^n c₀ / dt^n = (-1)^n c_{(n)}`
relative to Eq. (7) (`main.tex:182`).
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open ContinuousLinearMap Set TauCeti
open scoped ContDiff

/-! ### Secondary Constraint Chain and Initial-Condition Equivalence -/

section SecondaryConstraints

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Antisymmetry of the Poisson bracket gives `{c_{(n)}, H_T} = -c_{(n+1)}`. -/
theorem timeDerivConstraint_eq_neg_diracSecondaryConstraint (σ : SymplecticForm V) (H_T : V → ℝ)
    (c₀ : V → ℝ) (n : ℕ) (x : V) :
    timeDerivConstraint σ H_T c₀ n x = -diracSecondaryConstraint σ H_T c₀ (n + 1) x := by
  rw [timeDerivConstraint_apply, diracSecondaryConstraint_succ_apply, ← σ.neg_poissonBracket]

/-- Smoothness (`C^∞`) propagates along the Dirac secondary constraint chain. -/
theorem contDiff_diracSecondaryConstraint (σ : SymplecticForm V) {H_T c₀ : V → ℝ}
    (hH : ContDiff ℝ ∞ H_T) (hc : ContDiff ℝ ∞ c₀) (n : ℕ) :
    ContDiff ℝ ∞ (diracSecondaryConstraint σ H_T c₀ n) := by
  induction n with
  | zero => rw [diracSecondaryConstraint_zero]; exact hc
  | succ n ih =>
    have hX : ContDiff ℝ ∞ (σ.hamiltonianVectorField H_T) :=
      σ.contDiff_hamiltonianVectorField (n := ∞) (by simpa using hH)
    have hfun : diracSecondaryConstraint σ H_T c₀ (n + 1) =
        fun x ↦ -(fderiv ℝ (diracSecondaryConstraint σ H_T c₀ n) x)
          (σ.hamiltonianVectorField H_T x) := by
      funext x
      rw [diracSecondaryConstraint_succ_apply, SymplecticForm.poissonBracket_eq_neg_fderiv]
    rw [hfun]
    exact ((ih.fderiv_right le_rfl).clm_apply hX).neg

/-- Along an integral curve of `X_{H_T}`, the `n`-th constraint differentiates to
`-c_{(n+1)}`. -/
theorem hasDerivAt_diracSecondaryConstraint {σ : SymplecticForm V} {H_T c₀ : V → ℝ}
    {γ : ℝ → V} (hγ : ∀ t, HasDerivAt γ (σ.hamiltonianVectorField H_T (γ t)) t) (n : ℕ)
    (t : ℝ) (hc : DifferentiableAt ℝ (diracSecondaryConstraint σ H_T c₀ n) (γ t)) :
    HasDerivAt (diracSecondaryConstraint σ H_T c₀ n ∘ γ)
      (-diracSecondaryConstraint σ H_T c₀ (n + 1) (γ t)) t := by
  rw [← timeDerivConstraint_eq_neg_diracSecondaryConstraint, timeDerivConstraint_apply,
    SymplecticForm.poissonBracket_eq_fderiv]
  exact hc.hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Along an integral curve of `X_{H_T}` with smooth `H_T` and `c₀`, the `n`-th time derivative
of `c₀ ∘ γ` equals `(-1)^n * c_{(n)}(γ t)`. -/
theorem iteratedDeriv_comp_eq_diracSecondaryConstraint {σ : SymplecticForm V} {H_T c₀ : V → ℝ}
    {γ : ℝ → V} (hH : ContDiff ℝ ∞ H_T) (hc : ContDiff ℝ ∞ c₀)
    (hγ : ∀ t, HasDerivAt γ (σ.hamiltonianVectorField H_T (γ t)) t) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (c₀ ∘ γ) t = (-1 : ℝ) ^ n * diracSecondaryConstraint σ H_T c₀ n (γ t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (c₀ ∘ γ) =
        fun s ↦ (-1 : ℝ) ^ n * diracSecondaryConstraint σ H_T c₀ n (γ s) from funext ih]
    have hc_diff : DifferentiableAt ℝ (diracSecondaryConstraint σ H_T c₀ n) (γ t) :=
      ((contDiff_diracSecondaryConstraint σ hH hc n).differentiable (by simp)) (γ t)
    have hd := (hasDerivAt_diracSecondaryConstraint hγ n t hc_diff).const_mul ((-1 : ℝ) ^ n)
    change HasDerivAt (fun s ↦ (-1 : ℝ) ^ n * diracSecondaryConstraint σ H_T c₀ n (γ s)) _ t at hd
    rw [hd.deriv, pow_succ]
    ring

/-- If the primary constraint `c₀` vanishes identically along an integral curve of `X_{H_T}`,
then all secondary constraints `c_{(n)}` vanish along the trajectory. -/
theorem diracSecondaryConstraint_eq_zero_of_primary_eq_zero {σ : SymplecticForm V}
    {H_T c₀ : V → ℝ} {γ : ℝ → V} (hγ : ∀ t, HasDerivAt γ (σ.hamiltonianVectorField H_T (γ t)) t)
    (hc0 : ∀ t, c₀ (γ t) = 0)
    (hdiff : ∀ n t, DifferentiableAt ℝ (diracSecondaryConstraint σ H_T c₀ n) (γ t))
    (n : ℕ) (t : ℝ) :
    diracSecondaryConstraint σ H_T c₀ n (γ t) = 0 := by
  induction n generalizing t with
  | zero => rw [diracSecondaryConstraint_zero_apply]; exact hc0 t
  | succ n ih =>
    have hconst : diracSecondaryConstraint σ H_T c₀ n ∘ γ = fun _ ↦ (0 : ℝ) := funext ih
    have hd0 : HasDerivAt (diracSecondaryConstraint σ H_T c₀ n ∘ γ) 0 t := by
      rw [hconst]
      exact hasDerivAt_const t (0 : ℝ)
    have hd1 := hasDerivAt_diracSecondaryConstraint hγ n t (hdiff n t)
    linarith [hd0.unique hd1]

/-- **Initial-condition equivalence**: if `d/dt (f ∘ γ) = 0` everywhere, then `f` vanishes along
the entire trajectory `γ` if and only if it vanishes at the initial time `t = 0`. -/
theorem constraint_eq_zero_of_deriv_eq_zero {α : Type*} {f : α → ℝ} {γ : ℝ → α}
    (hderiv : ∀ t, HasDerivAt (f ∘ γ) 0 t) :
    (∀ t, f (γ t) = 0) ↔ f (γ 0) = 0 := by
  constructor
  · intro h
    exact h 0
  · intro h0 t
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) t 0
    exact hconst.trans h0

/-- If `{f, H_T}` vanishes along a total Hamiltonian trajectory `γ`, then `f (γ t) = 0` for all
`t` if and only if `f (γ 0) = 0`. -/
theorem constraint_eq_zero_iff_at_zero_of_poissonBracket_eq_zero {ι : Type*} [Fintype ι]
    {σ : SymplecticForm V} {H_C : V → ℝ} {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V}
    (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ) {f : V → ℝ}
    (hf : ∀ t, DifferentiableAt ℝ f (γ t))
    (hpb : ∀ t, σ.poissonBracket f (totalHamiltonian H_C c₀ (μ t)) (γ t) = 0) :
    (∀ t, f (γ t) = 0) ↔ f (γ 0) = 0 :=
  constraint_eq_zero_of_deriv_eq_zero fun t ↦ by
    simpa [hpb t] using hasDerivAt_comp_of_isTotalHamiltonianTraj hγ (hf t)

/-- Forward-time propagation of an initial constraint `f (γ t₀) = 0` under a linear Poisson-bracket
growth bound `|{f, H_T}(γ t)| ≤ K * |f (γ t)|`, by Grönwall's inequality. -/
theorem constraint_eq_zero_of_gronwall_poissonBracket {ι : Type*} [Fintype ι]
    {σ : SymplecticForm V} {H_C : V → ℝ} {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V}
    (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ) {f : V → ℝ}
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {K t₀ T : ℝ}
    (hbound : ∀ t ∈ Ico t₀ T,
      |σ.poissonBracket f (totalHamiltonian H_C c₀ (μ t)) (γ t)| ≤ K * |f (γ t)|)
    (ht₀ : f (γ t₀) = 0) :
    ∀ t ∈ Icc t₀ T, f (γ t) = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f ∘ γ) (f' := fun t ↦ σ.poissonBracket f (totalHamiltonian H_C c₀ (μ t)) (γ t))
    (fun t _ ↦
      (hasDerivAt_comp_of_isTotalHamiltonianTraj hγ (hf t)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_comp_of_isTotalHamiltonianTraj hγ (hf t)).hasDerivWithinAt)
    ht₀ hbound

/-- Two-sided propagation of an initial constraint `f (γ c) = 0` on `[a, b]` under a linear
Poisson-bracket bound. -/
theorem constraint_eq_zero_of_gronwall_mem_Icc {ι : Type*} [Fintype ι]
    {σ : SymplecticForm V} {H_C : V → ℝ} {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V}
    (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ) {f : V → ℝ}
    (hf : ∀ t, DifferentiableAt ℝ f (γ t)) {K a b c : ℝ}
    (hbound : ∀ t ∈ Icc a b,
      ‖σ.poissonBracket f (totalHamiltonian H_C c₀ (μ t)) (γ t)‖ ≤ K * ‖f (γ t)‖)
    (hc : c ∈ Icc a b) (hfc : f (γ c) = 0) :
    ∀ t ∈ Icc a b, f (γ t) = 0 :=
  eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (fun t _ ↦ (hasDerivAt_comp_of_isTotalHamiltonianTraj hγ (hf t)).hasDerivWithinAt)
    hbound hc hfc

end SecondaryConstraints

/-! ### First-Class Constraints, Ineffective Constraints, and Castellani Chain -/

section FirstClassAndCastellani

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An ineffective constraint on `S` has vanishing Hamiltonian vector field on `S`. -/
theorem hamiltonianVectorField_eq_zero_of_isIneffectiveOn [FiniteDimensional ℝ V]
    (σ : SymplecticForm V) {Φ : V → ℝ} {S : Set V} (hΦ : IsIneffectiveOn Φ S) {x : V}
    (hx : x ∈ S) :
    σ.hamiltonianVectorField Φ x = 0 :=
  (σ.hamiltonianVectorField_eq_zero_iff Φ x).2 ((isIneffectiveOn_iff Φ S).1 hΦ x hx)

/-- **Ineffective constraints generate no transformations**: if `Φ` is ineffective on `S` and
`x ∈ S`, then `{g, Φ}(x) = 0` for every function `g` and `X_Φ(x) = 0`. -/
theorem poissonBracket_eq_zero_of_isIneffectiveOn [FiniteDimensional ℝ V]
    (σ : SymplecticForm V) {Φ : V → ℝ} {S : Set V} (hΦ : IsIneffectiveOn Φ S) {x : V}
    (hx : x ∈ S) :
    (∀ g, σ.poissonBracket g Φ x = 0) ∧ σ.hamiltonianVectorField Φ x = 0 := by
  have hX := hamiltonianVectorField_eq_zero_of_isIneffectiveOn σ hΦ hx
  refine ⟨fun g ↦ ?_, hX⟩
  rw [SymplecticForm.poissonBracket_eq_fderiv, hX, map_zero]

/-- If `Φ` is ineffective on `S` and `x ∈ S`, then `{Φ, g}(x) = 0` for every `g`. -/
theorem poissonBracket_left_eq_zero_of_isIneffectiveOn [FiniteDimensional ℝ V]
    (σ : SymplecticForm V) {Φ : V → ℝ} {S : Set V} (hΦ : IsIneffectiveOn Φ S) {x : V}
    (hx : x ∈ S) (g : V → ℝ) :
    σ.poissonBracket Φ g x = 0 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, (isIneffectiveOn_iff Φ S).1 hΦ x hx, zero_apply]

/-- A product `f * Φ^2` is automatically ineffective on the zero locus of `Φ` whenever `f` and
`Φ` are differentiable on `S`. -/
theorem isIneffectiveOn_mul_sq {f Φ : V → ℝ} {S : Set V}
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hΦd : ∀ x ∈ S, DifferentiableAt ℝ Φ x)
    (hΦ0 : ∀ x ∈ S, Φ x = 0) :
    IsIneffectiveOn (fun x ↦ f x * Φ x ^ 2) S := by
  rw [isIneffectiveOn_iff]
  intro x hx
  have hsq : HasFDerivAt (fun y ↦ Φ y ^ 2) ((2 * Φ x) • fderiv ℝ Φ x) x := by
    have hmul := (hΦd x hx).hasFDerivAt.fun_mul (hΦd x hx).hasFDerivAt
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring) |>.congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    simp
    ring
  have hmul : HasFDerivAt (fun y ↦ f y * Φ y ^ 2)
      (f x • ((2 * Φ x) • fderiv ℝ Φ x) + (Φ x ^ 2) • fderiv ℝ f x) x :=
    (hf x hx).hasFDerivAt.fun_mul hsq
  rw [hmul.fderiv, hΦ0 x hx]
  simp

/-- A family of ineffective constraints on `S` is automatically first-class on `S`. -/
theorem isFirstClassOn_of_isIneffectiveOn [FiniteDimensional ℝ V] (σ : SymplecticForm V)
    {Φ : ι → V → ℝ} {S : Set V} (hΦ : ∀ i, IsIneffectiveOn (Φ i) S) :
    IsFirstClassOn σ Φ S :=
  (isFirstClassOn_iff σ Φ S).2 fun i j _ hx ↦
    (poissonBracket_eq_zero_of_isIneffectiveOn σ (hΦ j) hx).1 (Φ i)

/-- Along a total Hamiltonian trajectory whose primary constraints are first-class on the primary
constraint surface, primary consistency reduces to `{c₀ i, H_C}(γ t) = 0`, leaving the Lagrange
multipliers `μ` undetermined by consistency. -/
theorem poissonBracket_canonical_eq_zero_of_isFirstClassOn [FiniteDimensional ℝ V] [Fintype ι]
    {σ : SymplecticForm V} {H_C : V → ℝ} {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V}
    (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ)
    (hfc : IsFirstClassOn σ c₀ (primaryConstraintSurface c₀))
    {t : ℝ} (hH : DifferentiableAt ℝ H_C (γ t))
    (hc : ∀ j, DifferentiableAt ℝ (c₀ j) (γ t)) (i : ι) :
    σ.poissonBracket (c₀ i) H_C (γ t) = 0 := by
  have hpc := primary_poissonBracket_eq_zero_of_isTotalHamiltonianTraj hγ t i (hc i)
  rw [poissonBracket_totalHamiltonian_left σ (c₀ i) H_C c₀ (μ t) hH hc] at hpc
  have hzero : ∀ j, σ.poissonBracket (c₀ i) (c₀ j) (γ t) = 0 := fun j ↦
    (isFirstClassOn_iff _ _ _).1 hfc i j (γ t)
      ((mem_primaryConstraintSurface_iff c₀ (γ t)).2 fun k ↦ hγ.primary_eq_zero t k)
  simpa [hzero] using hpc

theorem hasFDerivAt_castellaniGenerator {k : ℕ} (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) {x : V} {G' : Fin (k + 1) → V →L[ℝ] ℝ}
    (hG : ∀ n, HasFDerivAt (G n) (G' n) x) :
    HasFDerivAt (castellaniGenerator G ε t)
      (∑ n : Fin (k + 1), iteratedDeriv (k - n.val) ε t • G' n) x := by
  simpa only [castellaniGenerator_def] using
    HasFDerivAt.fun_sum fun n _ ↦ (hG n).const_mul (iteratedDeriv (k - n.val) ε t)

theorem differentiableAt_castellaniGenerator {k : ℕ} (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) {x : V} (hG : ∀ n, DifferentiableAt ℝ (G n) x) :
    DifferentiableAt ℝ (castellaniGenerator G ε t) x :=
  (hasFDerivAt_castellaniGenerator G ε t fun n ↦ (hG n).hasFDerivAt).differentiableAt

/-- Linearity of `{f, G}` for the Castellani generator chain in the gauge parameter derivatives. -/
theorem poissonBracket_castellaniGenerator [FiniteDimensional ℝ V] (σ : SymplecticForm V)
    {k : ℕ} (f : V → ℝ) (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ) (t : ℝ) {x : V}
    (hG : ∀ n, DifferentiableAt ℝ (G n) x) :
    σ.poissonBracket f (castellaniGenerator G ε t) x =
      ∑ n : Fin (k + 1), iteratedDeriv (k - n.val) ε t * σ.poissonBracket f (G n) x := by
  have h1 : σ.poissonBracket f (castellaniGenerator G ε t) x =
      ∑ n : Fin (k + 1),
        σ.poissonBracket f (fun y ↦ iteratedDeriv (k - n.val) ε t * G n y) x := by
    rw [castellaniGenerator_def]
    exact σ.poissonBracket_fun_sum_right f fun n _ ↦ (hG n).const_mul _
  rw [h1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [σ.poissonBracket_const_mul_right]

/-- When all secondary generators `G n` (`n ≠ 0`) are ineffective on `S`, the Castellani bracket
reduces on `S` to the single primary generator term `ε^{(k)}(t) * {f, G 0}`. -/
theorem poissonBracket_castellaniGenerator_eq_primary_of_isIneffectiveOn [FiniteDimensional ℝ V]
    (σ : SymplecticForm V) {k : ℕ} (f : V → ℝ) (G : Fin (k + 1) → V → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) {S : Set V} {x : V} (hx : x ∈ S)
    (hG : ∀ n, DifferentiableAt ℝ (G n) x)
    (hineff : ∀ n : Fin (k + 1), n ≠ 0 → IsIneffectiveOn (G n) S) :
    σ.poissonBracket f (castellaniGenerator G ε t) x =
      iteratedDeriv k ε t * σ.poissonBracket f (G 0) x := by
  rw [poissonBracket_castellaniGenerator σ f G ε t hG, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    rw [(poissonBracket_eq_zero_of_isIneffectiveOn σ (hineff n hn) hx).1 f, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

end FirstClassAndCastellani

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuous witness on `ℝ × ℝ` with `stdSymplecticForm` demonstrating that
`IsTotalHamiltonianTraj`, `IsFirstClassOn`, and `IsIneffectiveOn` are jointly inhabited along a
non-constant trajectory `γ(t) = (t, 0)` with primary constraint `c₀(q, p) = p` and ineffective
constraint `Φ(q, p) = p^2`. -/
theorem nonvacuous_totalHamiltonian_witness :
    ∃ (H_C : ℝ × ℝ → ℝ) (c₀ : Fin 1 → ℝ × ℝ → ℝ) (μ : ℝ → Fin 1 → ℝ) (γ : ℝ → ℝ × ℝ)
      (Φ : ℝ × ℝ → ℝ),
      IsTotalHamiltonianTraj (stdSymplecticForm (V := ℝ)) H_C c₀ μ γ ∧
      IsFirstClassOn (stdSymplecticForm (V := ℝ)) c₀ (primaryConstraintSurface c₀) ∧
      IsIneffectiveOn Φ (primaryConstraintSurface c₀) ∧
      γ 0 ≠ γ 1 := by
  let H_C : ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z.2 ^ 2
  let c₀ : Fin 1 → ℝ × ℝ → ℝ := fun _ z ↦ z.2
  let μ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
  let Φ : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ 2
  refine ⟨H_C, c₀, μ, γ, Φ, ⟨fun t ↦ ?_, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · have hH' : HasFDerivAt H_C ((0 : ℝ →L[ℝ] ℝ).coprod (0 : ℝ →L[ℝ] ℝ)) (γ t) := by
      have hsq : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.2 ^ 2)
          (0 : ℝ × ℝ →L[ℝ] ℝ) (t, 0) := by
        have hmul :=
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, 0))).fun_mul
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, 0)))).const_mul (1 / 2 : ℝ)
        refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by ring)
          |>.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
      exact hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hc' : ∀ i : Fin 1, HasFDerivAt (c₀ i) (snd ℝ ℝ ℝ) (γ t) := fun _ ↦ hasFDerivAt_snd
    have hderivHT : HasFDerivAt (totalHamiltonian H_C c₀ (μ t))
        ((innerSL ℝ (0 : ℝ)).coprod (innerSL ℝ (1 : ℝ))) (γ t) :=
      (hasFDerivAt_totalHamiltonian (μ t) hH' hc').congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [μ])
    have hvf := stdSymplecticForm_hamiltonianVectorField hderivHT
    change HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ)))
      ((stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (totalHamiltonian H_C c₀ (μ t)) (γ t)) t
    rw [hvf, neg_zero]
    exact (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  · rw [isFirstClassOn_iff]
    intro i j x _
    have hsub : c₀ i = c₀ j := rfl
    rw [hsub, SymplecticForm.poissonBracket_self]
  · refine isIneffectiveOn_mul_sq (f := fun _ ↦ (1 : ℝ)) (Φ := fun z ↦ z.2)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_snd)
      (fun x hx ↦ (mem_primaryConstraintSurface_iff c₀ x).1 hx 0) |> fun h ↦ ?_
    simpa [Φ] using h
  · simp [γ]

/-- Non-vacuous witness of a constrained Lagrangian system on `ℝ × ℝ` whose Legendre map lands on
the primary constraint surface `p_y = 0` and whose `legendreHamiltonian` agrees with
`canonicalEnergy`. -/
theorem nonvacuous_constrained_legendre_witness :
    ∃ (L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
      (c₀ : Fin 1 → (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) → ℝ)
      (w : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) → ℝ × ℝ),
      (∀ q v, PrimaryConstrained c₀ (linearLegendreMap L (q, v))) ∧
      (∀ q v, legendreHamiltonian L w (linearLegendreMap L (q, v)) =
        canonicalEnergy L q v) := by
  let L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xv ↦ (1 / 2 : ℝ) * xv.2.1 ^ 2
  let c₀ : Fin 1 → (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) → ℝ := fun _ zp ↦ zp.2 (0, 1)
  let w : (ℝ × ℝ) × StrongDual ℝ (ℝ × ℝ) → ℝ × ℝ := fun zp ↦ (zp.2 (1, 0), 0)
  have hFL_deriv : ∀ q v : ℝ × ℝ, HasFDerivAt (fun u : ℝ × ℝ ↦ L (q, u))
      (v.1 • fst ℝ ℝ ℝ) v := by
    intro q v
    have hmul : HasFDerivAt (fun u : ℝ × ℝ ↦ L (q, u))
        ((1 / 2 : ℝ) • (v.1 • fst ℝ ℝ ℝ + v.1 • fst ℝ ℝ ℝ)) v :=
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := v)).fun_mul
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := v))).const_mul
          (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp only [L, pow_two])
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp
    ring
  have hFL : ∀ q v : ℝ × ℝ, fderiv ℝ (fun u : ℝ × ℝ ↦ L (q, u)) v =
      v.1 • fst ℝ ℝ ℝ := fun q v ↦ (hFL_deriv q v).fderiv
  have hc : ∀ q v, PrimaryConstrained c₀ (linearLegendreMap L (q, v)) := fun q v ↦ by
    rw [primaryConstrained_iff]
    intro _
    simp [c₀, linearLegendreMap_snd, hFL]
  refine ⟨L, c₀, w, hc, fun q v ↦ ?_⟩
  have hp : ∀ z', PrimaryConstrained c₀ z' →
      fderiv ℝ (fun u : ℝ × ℝ ↦ L (z'.1, u)) (w z') = z'.2 := by
    intro z' hz'
    rw [hFL]
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    have h01 : z'.2 (0, 1) = 0 := (primaryConstrained_iff c₀ z').1 hz' 0
    have hvec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hz2 : z'.2 (a, b) = a * z'.2 (1, 0) + b * z'.2 (0, 1) := by
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hz2]
    simp [w, h01, mul_comm]
  refine canonicalEnergy_eq_legendreHamiltonian (hc q v) hp
    (fun t _ ↦ (hFL_deriv q _).differentiableAt) (fun t _ ↦ ?_)
  rw [hFL, hFL]
  congr 1
  simp [w, linearLegendreMap_snd, hFL]
  ring

end NonVacuity

end

end Papers.arxiv_2306_03080
