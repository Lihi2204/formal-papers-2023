module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum forgery attacks against OTR structures based on Simon's algorithm",
   arXiv:2310.02924, https://arxiv.org/abs/2310.02924, DOI:
   https://doi.org/10.1142/s021773232350092x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Papers.arxiv_2310_02924.PerformanceAnalysis
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simon's Quantum Subroutine and Non-Strict Simon Recovery Bounds

This module formalizes Section 2.2 (Eqs. (1)–(4), Step (v), Fig. 3) and the approximate /
non-strict Simon recovery bound used throughout Sections 3–5 of Liu–Wang–Li (`arXiv:2310.02924`),
building directly on `CslibFrontier`'s quantum query models (`Cslib.Quantum.simonAlg`,
`Cslib.Quantum.simonSolve`, `Cslib.Quantum.simonFound`, `Cslib.Quantum.runValue`,
`Cslib.Quantum.addStep`, `Cslib.Quantum.hadamardTransform`):

* **Exact 5-step single-round Simon subroutine** on `2n` qubits with `1` XOR value query
  (`simonStep1State`, `simonStep2State`, `simonCollapsedState`, `hadamard_simonCollapsedState`,
  `simonOneRoundAlg`, `runValue_simonOneRoundAlg_apply`), together with `norm_paperEq3State_ne_one`
  recording the normalization typo (`1/√(2^n)` vs `1/√2`) in Eq. (3) of `main.tex`.
* **Exact Fourier collision-probability identity** (`measureProb_simonAlg_orth_all_rows`): for
  any function `f : BitString n → BitString n` (without requiring a strict 2-to-1 promise) and any
  nonzero `t : BitString n`, all `m` measured rows of `Cslib.Quantum.simonAlg m` are orthogonal to
  `t` with exact probability `((1 + collisionRate f t) / 2) ^ m`.
* **Unconditional non-strict Simon recovery theorem** (`le_measureProb_simonFound_of_periodic`,
  Kaplan–Leurent–Naya-Plasencia 2016 / Shi et al. 2019): if `f` has nonzero period `s` and
  `collisionRate f t ≤ p₀` for all `t ∉ {0, s}`, then `m` rounds of `Cslib.Quantum.simonAlg`
  recover `s` with probability at least `1 - (2^n - 2) * ((1 + p₀) / 2)^m` (and hence
  `≥ 1 - 2^n * ((1 + p₀) / 2)^m`).
* **Section 5 specialization** (`shiSuccessProb_le_measureProb_simonFound`,
  `one_sub_two_pow_neg_le_measureProb_simonFound`): when `(1 + collisionRate f t) / 2 ≤ 0.6454`
  for all `t ∉ {0, s}`, `m = c * n` rounds recover `s` with probability at least
  `shiSuccessProb n c = 1 - 2^n * (0.6454)^(c * n)` (and at least `1 - 2^(-n)` for `c ≥ 4`).
* **Exponential quantum–classical separation** (`simon_quantum_classical_separation`), recalling
  `Cslib.Quantum.simon_search_separation`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2310_02924

open Finset Cslib Cslib.BitString Cslib.QueryComplexity Cslib.Quantum

/-! ### Section 2.2: Exact 5-step single-round Simon subroutine on `2n` qubits (`1` XOR query) -/

section SingleRoundSubroutine

variable {n : ℕ}

/-- Grouping the `2n`-qubit computational basis `BitString n × BitString n × Unit` for a Hadamard
transform on the first `n`-qubit register. -/
def simonRegEquiv (n : ℕ) :
    BitString n × BitString n × Unit ≃ (Fin n → Bool) × (BitString n × Unit) where
  toFun | (x, y, u) => (x, (y, u))
  invFun | (x, (y, u)) => (x, y, u)
  left_inv | (_, _, _) => rfl
  right_inv | (_, (_, _)) => rfl

/-- Grouping a single `n`-qubit register `BitString n` for `Cslib.Quantum.hadamardTransform`. -/
def simonSingleRegEquiv (n : ℕ) : BitString n ≃ (Fin n → Bool) × Unit where
  toFun x := (x, ())
  invFun | (x, ()) => x
  left_inv _ := rfl
  right_inv | (_, ()) => rfl

/-- Step (i) of Simon's subroutine (`main.tex` Eq. (1)): applying `H^{⊗ n}` to the first register
of `|0⟩|0⟩` produces the uniform superposition `2^(-n/2) ∑_x |x⟩|0⟩`. -/
noncomputable def simonStep1State (n : ℕ) : ValueState (BitString n) (BitString n) Unit :=
  hadamardTransform (simonRegEquiv n) (ket ((0 : BitString n), (0 : BitString n), ()))

/-- Equation (1) of `arXiv:2310.02924`: amplitude formula after Step (i). -/
theorem simonStep1State_apply (x y : BitString n) :
    (simonStep1State n).ofLp (x, y, ()) =
      if y = 0 then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [simonStep1State, hadamardTransform_ket]
  simp only [simonRegEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, and_true,
    zero_dotProduct, Bool.zero_eq_false, signVal_false, Complex.ofReal_one, mul_one,
    Fintype.card_fin]
  by_cases hy : y = 0
  · subst hy; simp
  · simp [hy, Ne.symm hy]

/-- Step (ii) of Simon's subroutine (`main.tex` Eq. (2)): one quantum XOR value query
`valueOracle addStep f` maps `|x⟩|0⟩ ↦ |x⟩|f(x)⟩`. -/
noncomputable def simonStep2State (f : BitString n → BitString n) :
    ValueState (BitString n) (BitString n) Unit :=
  valueOracle addStep f (simonStep1State n)

/-- Equation (2) of `arXiv:2310.02924`: amplitude formula after one quantum query to `f`. -/
theorem simonStep2State_apply (f : BitString n → BitString n) (x y : BitString n) :
    (simonStep2State f).ofLp (x, y, ()) =
      if y = f x then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [simonStep2State, valueOracle_apply, addStep_apply]
  change (simonStep1State n).ofLp (x, y - f x, ()) = _
  simp only [simonStep1State_apply, sub_eq_zero]

/-- Step (iii) of Simon's subroutine (corrected Eq. (3) of `arXiv:2310.02924` for `s ≠ 0`):
measuring the second register collapses the first register to the normalized two-element
superposition `2^(-1/2) (|z⟩ + |z ⊕ s⟩)`. -/
noncomputable def simonCollapsedState (z s : BitString n) : EuclideanSpace ℂ (BitString n) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z + ket (z + s))

/-- The collapsed post-measurement state `2^(-1/2) (|z⟩ + |z ⊕ s⟩)` is a unit vector whenever
`s ≠ 0`. -/
theorem norm_simonCollapsedState {z s : BitString n} (hs : s ≠ 0) :
    ‖simonCollapsedState z s‖ = 1 := by
  have hne : z ≠ z + s := by
    intro h
    apply hs
    have h' : z + z = z + (z + s) := congrArg (z + ·) h
    rw [BitString.add_self, ← add_assoc, BitString.add_self, zero_add] at h'
    exact h'.symm
  have hsq : ‖simonCollapsedState z s‖ ^ 2 = 1 := by
    rw [simonCollapsedState, EuclideanSpace.norm_sq_eq]
    have hpt : ∀ y : BitString n,
        ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket z + ket (z + s))).ofLp y‖ ^ 2 =
          if y = z ∨ y = z + s then (1 / 2 : ℝ) else 0 := by
      intro y
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
        smul_eq_mul]
      by_cases hyz : y = z
      · subst hyz
        simp only [ite_true, hne, ite_false, add_zero, mul_one, true_or,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      · by_cases hyzs : y = z + s
        · subst hyzs
          simp only [hyz, ite_false, ite_true, zero_add, mul_one, or_true,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        · simp [hyz, hyzs]
    simp only [hpt, sum_ite, sum_const]
    have hfilt : (univ.filter fun y : BitString n => y = z ∨ y = z + s) = {z, z + s} := by
      ext y; simp
    rw [hfilt, card_pair hne]
    norm_num
  nlinarith [norm_nonneg (simonCollapsedState z s)]

/-- The literal Eq. (3) expression `2^(-n/2) (|z⟩ + |z ⊕ s⟩)` from `main.tex` line 111. -/
noncomputable def paperEq3State (z s : BitString n) : EuclideanSpace ℂ (BitString n) :=
  (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • (ket z + ket (z + s))

/-- Compiling witness for the normalization typo in Eq. (3) (`main.tex` line 111): for `n ≥ 2` and
`s ≠ 0`, `2^(-n/2) (|z⟩ + |z ⊕ s⟩)` has squared norm `2 / 2^n ≠ 1` (the true normalization factor
is `1 / √2`, as used immediately in Eq. (4)). -/
theorem norm_paperEq3State_ne_one {z s : BitString n} (hn : 2 ≤ n) (hs : s ≠ 0) :
    ‖paperEq3State z s‖ ≠ 1 := by
  have hrel : paperEq3State z s =
      (((Real.sqrt 2 / Real.sqrt (2 ^ n)) : ℝ) : ℂ) • simonCollapsedState z s := by
    unfold paperEq3State simonCollapsedState
    rw [smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [hrel, norm_smul, norm_simonCollapsedState hs, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  intro heq
  have hsq : Real.sqrt 2 ^ 2 = Real.sqrt (2 ^ n) ^ 2 := by
    have hEq' : Real.sqrt 2 = Real.sqrt (2 ^ n) := by
      have hpos : 0 < Real.sqrt (2 ^ n) := by positivity
      exact (div_eq_one_iff_eq hpos.ne').mp heq
    rw [hEq']
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this ⊢
    exact this
  linarith

/-- Step (iv) of Simon's subroutine (corrected Eq. (4) of `arXiv:2310.02924`, fixing `y · z` to
`y · s` in the parenthesized factor): applying `H^{⊗ n}` to `2^(-1/2)(|z⟩ + |z ⊕ s⟩)` yields
amplitude `2^(-1/2) 2^(-n/2) (-1)^(y · z) (1 + (-1)^(y · s))` at `|y⟩`. -/
theorem hadamard_simonCollapsedState (z s y : BitString n) :
    (hadamardTransform (simonSingleRegEquiv n) (simonCollapsedState z s)).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ((signVal (y ⬝ᵥ z) : ℝ) : ℂ) * (1 + ((signVal (y ⬝ᵥ s) : ℝ) : ℂ)) := by
  rw [simonCollapsedState, map_smul, map_add, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hadamardTransform_ket, hadamardTransform_ket]
  simp only [simonSingleRegEquiv, Equiv.coe_fn_mk, ite_true, Fintype.card_fin]
  have hdot : (z + s) ⬝ᵥ y = z ⬝ᵥ y + s ⬝ᵥ y := add_dotProduct z s y
  have hcomm1 : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm z y
  have hcomm2 : s ⬝ᵥ y = y ⬝ᵥ s := dotProduct_comm s y
  have hsign : signVal ((z + s) ⬝ᵥ y) = signVal (y ⬝ᵥ z) * signVal (y ⬝ᵥ s) := by
    rw [hdot, hcomm1, hcomm2]
    exact signVal_xor (y ⬝ᵥ z) (y ⬝ᵥ s)
  rw [hsign, hcomm1, Complex.ofReal_mul]
  ring

/-- Step (v) of Simon's subroutine (`main.tex` line 117): every vector `y` with `y · s = 1` has
zero amplitude after Step (iv). -/
theorem hadamard_simonCollapsedState_eq_zero_of_dot_true {z s y : BitString n}
    (hy : y ⬝ᵥ s = true) :
    (hadamardTransform (simonSingleRegEquiv n) (simonCollapsedState z s)).ofLp y = 0 := by
  rw [hadamard_simonCollapsedState, hy, signVal_true]
  norm_num

/-- Single-round `2n`-qubit Simon circuit in the XOR value-query model (`Cslib.Quantum.runValue`
with `addStep`): applies `H^{⊗ n}` before and after `1` quantum query to `f` (`main.tex` Fig. 3).
-/
noncomputable def simonOneRoundAlg (n : ℕ) :
    ℕ → ValueState (BitString n) (BitString n) Unit →ₗᵢ[ℂ]
      ValueState (BitString n) (BitString n) Unit :=
  fun _ => hadamardTransform (simonRegEquiv n)

/-- Exact final amplitudes of the `1`-value-query `2n`-qubit Simon subroutine:
`2^(-n) ∑_{x : f x = y} (-1)^{x · z}`. -/
theorem runValue_simonOneRoundAlg_apply (f : BitString n → BitString n) (z y : BitString n) :
    (runValue addStep (simonOneRoundAlg n)
        (ket ((0 : BitString n), (0 : BitString n), ())) f 1).ofLp (z, y, ()) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) *
        ∑ x : BitString n with f x = y, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ) := by
  change (hadamardTransform (simonRegEquiv n) (simonStep2State f)).ofLp (z, y, ()) = _
  rw [hadamardTransform_apply]
  simp only [simonRegEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.card_fin,
    simonStep2State_apply, mul_ite, mul_zero, sum_filter]
  have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← hsq, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : y = f x
  · subst h
    simp only [ite_true]
    ring
  · simp [h, Ne.symm h]

end SingleRoundSubroutine

/-! ### Exact Fourier analysis & non-strict Simon recovery on `Cslib.Quantum.simonAlg` -/

section ApproximateSimon

variable {N n m : ℕ}

/-- A function `f : BitString n → BitString n` has XOR period `s` when `f (x + s) = f x` for all
`x`. Unlike `Cslib.QueryComplexity.SimonPromise`, this allows additional accidental collisions. -/
@[expose] def IsPeriodic (f : BitString n → BitString n) (s : BitString n) : Prop :=
  ∀ x : BitString n, f (x + s) = f x

/-- The collision probability `Pr_x[f(x ⊕ t) = f(x)] = #{x | f(x + t) = f(x)} / 2^n` of `f` at
shift `t` (Kaplan–Leurent–Naya-Plasencia 2016; Shi et al. 2019). -/
noncomputable def collisionRate (f : BitString n → BitString n) (t : BitString n) : ℝ :=
  (#(univ.filter fun x : BitString n => f (x + t) = f x) : ℝ) / (2 : ℝ) ^ n

/-- Bounding `collisionRate f t` from a cardinality bound on colliding inputs. -/
theorem collisionRate_le_of_card_le {f : BitString n → BitString n} {t : BitString n} {k : ℕ}
    (hcard : #(univ.filter fun x : BitString n => f (x + t) = f x) ≤ k) :
    collisionRate f t ≤ (k : ℝ) / (2 : ℝ) ^ n := by
  unfold collisionRate
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- If no input collides at shift `t`, then `collisionRate f t = 0`. -/
theorem collisionRate_eq_zero_of_forall_ne {f : BitString n → BitString n} {t : BitString n}
    (hne : ∀ x : BitString n, f (x + t) ≠ f x) :
    collisionRate f t = 0 := by
  unfold collisionRate
  have hempty : (univ.filter fun x : BitString n => f (x + t) = f x) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ => hne x
  rw [hempty, card_empty]
  simp

theorem collisionRate_nonneg (f : BitString n → BitString n) (t : BitString n) :
    0 ≤ collisionRate f t := by
  unfold collisionRate
  positivity

theorem collisionRate_le_one (f : BitString n → BitString n) (t : BitString n) :
    collisionRate f t ≤ 1 := by
  unfold collisionRate
  rw [div_le_one (by positivity)]
  have hle : #(univ.filter fun x : BitString n => f (x + t) = f x) ≤ 2 ^ n := by
    calc #(univ.filter fun x : BitString n => f (x + t) = f x)
        ≤ #(univ : Finset (BitString n)) := card_le_card (filter_subset _ _)
      _ = 2 ^ n := by rw [card_univ, BitString.card]
  exact_mod_cast hle

private theorem signVal_add_true (x : Bool) : signVal (x + true) = -signVal x := by
  cases x <;> dsimp only [HAdd.hAdd, Add.add] <;> norm_num [signVal]

/-- Character sum over the hyperplane `{z | z ⬝ᵥ t = false}` for nonzero `t : BitString n`:
equals `2^(n - 1)` when `u ∈ {0, t}` and `0` otherwise. -/
private theorem sum_signVal_orth_eq {t : BitString n} (ht : t ≠ 0) (u : BitString n) :
    ∑ z : BitString n with z ⬝ᵥ t = false, signVal (u ⬝ᵥ z) =
      if u = 0 ∨ u = t then (2 : ℝ) ^ (n - 1) else 0 := by
  classical
  by_cases hu0 : u = 0
  · subst hu0
    simp only [true_or, ite_true, zero_dotProduct, Bool.zero_eq_false, signVal_false, sum_const,
      nsmul_eq_mul, mul_one]
    exact_mod_cast card_dotProduct_eq_false ht
  · by_cases hut : u = t
    · subst hut
      simp only [or_true, ite_true]
      have h1 : ∀ z ∈ univ.filter (fun z : BitString n => z ⬝ᵥ u = false),
          signVal (u ⬝ᵥ z) = 1 := by
        intro z hz
        rw [dotProduct_comm, (mem_filter.mp hz).2, signVal_false]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_dotProduct_eq_false ht
    · simp only [hu0, hut, or_self, ite_false]
      have hsplit := sum_filter_add_sum_filter_not
        (univ.filter fun z : BitString n => z ⬝ᵥ t = false)
        (fun z : BitString n => z ⬝ᵥ u = false) (fun z => signVal (u ⬝ᵥ z))
      have hpos_sum : ∑ z ∈ (univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
          (fun z : BitString n => z ⬝ᵥ u = false), signVal (u ⬝ᵥ z) =
          (#(univ.filter fun z : BitString n => z ⬝ᵥ t = false ∧ z ⬝ᵥ u = false) : ℝ) := by
        rw [filter_filter]
        have h1 : ∀ z ∈ univ.filter (fun z : BitString n => z ⬝ᵥ t = false ∧ z ⬝ᵥ u = false),
            signVal (u ⬝ᵥ z) = 1 := by
          intro z hz
          rw [dotProduct_comm, (mem_filter.mp hz).2.2, signVal_false]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      have hneg_sum : ∑ z ∈ (univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
          (fun z : BitString n => ¬ z ⬝ᵥ u = false), signVal (u ⬝ᵥ z) =
          -(#((univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
            (fun z : BitString n => ¬ z ⬝ᵥ u = false)) : ℝ) := by
        have hm1 : ∀ z ∈ (univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
            (fun z : BitString n => ¬ z ⬝ᵥ u = false), signVal (u ⬝ᵥ z) = -1 := by
          intro z hz
          have htrue : z ⬝ᵥ u = true := by
            cases h : z ⬝ᵥ u
            · exact absurd h (mem_filter.mp hz).2
            · rfl
          rw [dotProduct_comm, htrue, signVal_true]
        rw [sum_congr rfl hm1, sum_const, nsmul_eq_mul, mul_neg_one]
      have hcard_tot : #(univ.filter fun z : BitString n => z ⬝ᵥ t = false) = 2 ^ (n - 1) :=
        card_dotProduct_eq_false ht
      have hcard_both : #(univ.filter fun z : BitString n => z ⬝ᵥ t = false ∧ z ⬝ᵥ u = false) *
          4 = 2 ^ n :=
        card_dotProduct_eq_false_and_eq_false ht hu0 (Ne.symm hut)
      have hn : 1 ≤ n := by
        by_contra h
        have hn0 : n = 0 := by omega
        subst hn0
        exact ht (Subsingleton.elim _ _)
      have hcard_half : 2 * #(univ.filter fun z : BitString n =>
          z ⬝ᵥ t = false ∧ z ⬝ᵥ u = false) = 2 ^ (n - 1) := by
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        omega
      have hpart : #((univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
            (fun z : BitString n => z ⬝ᵥ u = false)) +
          #((univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
            (fun z : BitString n => ¬ z ⬝ᵥ u = false)) =
          #(univ.filter fun z : BitString n => z ⬝ᵥ t = false) :=
        card_filter_add_card_filter_not _
      rw [filter_filter] at hpart
      have hneg_card : #((univ.filter fun z : BitString n => z ⬝ᵥ t = false).filter
          (fun z : BitString n => ¬ z ⬝ᵥ u = false)) =
          #(univ.filter fun z : BitString n => z ⬝ᵥ t = false ∧ z ⬝ᵥ u = false) := by
        omega
      rw [← hsplit, hpos_sum, hneg_sum, hneg_card, add_neg_cancel]

/-- Exact single-round Fourier collision identity: summing squared Simon amplitudes over all
outputs `y` and all `z` orthogonal to a nonzero `t` equals `((1 + collisionRate f t) / 2)`. -/
private theorem single_round_orth_prob (f : BitString n → BitString n) {t : BitString n}
    (ht : t ≠ 0) :
    ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ y : BitString n, ∑ z : BitString n with z ⬝ᵥ t = false,
        ‖∑ x : BitString n with f x = y, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2 =
      (1 + collisionRate f t) / 2 := by
  classical
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact ht (Subsingleton.elim _ _)
  have hnorm_sq : ∀ (y z : BitString n),
      ‖∑ x : BitString n with f x = y, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2 =
        ∑ x : BitString n with f x = y, ∑ x' : BitString n with f x' = y,
          signVal ((x + x') ⬝ᵥ z) := by
    intro y z
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    rw [add_dotProduct]
    exact (signVal_xor (x ⬝ᵥ z) (x' ⬝ᵥ z)).symm
  simp only [hnorm_sq]
  -- Swap sums to bring `y` inside and collapse `f x = y ∧ f x' = y` to `f x = f x'`.
  have hswap :
      ∑ y : BitString n, ∑ z : BitString n with z ⬝ᵥ t = false,
        ∑ x : BitString n with f x = y, ∑ x' : BitString n with f x' = y,
          signVal ((x + x') ⬝ᵥ z) =
      ∑ x : BitString n, ∑ x' : BitString n,
        if f x' = f x then ∑ z : BitString n with z ⬝ᵥ t = false, signVal ((x + x') ⬝ᵥ z)
        else 0 := by
    rw [sum_comm]
    have hinner : ∀ z : BitString n,
        ∑ y : BitString n, ∑ x : BitString n with f x = y,
          ∑ x' : BitString n with f x' = y, signVal ((x + x') ⬝ᵥ z) =
        ∑ x : BitString n, ∑ x' : BitString n,
          if f x' = f x then signVal ((x + x') ⬝ᵥ z) else 0 := by
      intro z
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (f x) (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [ite_true]
    calc ∑ z : BitString n with z ⬝ᵥ t = false, ∑ y : BitString n,
            ∑ x : BitString n with f x = y, ∑ x' : BitString n with f x' = y,
              signVal ((x + x') ⬝ᵥ z)
        = ∑ z : BitString n with z ⬝ᵥ t = false, ∑ x : BitString n, ∑ x' : BitString n,
            if f x' = f x then signVal ((x + x') ⬝ᵥ z) else 0 :=
          sum_congr rfl fun z _ => hinner z
      _ = ∑ x : BitString n, ∑ x' : BitString n,
            ∑ z : BitString n with z ⬝ᵥ t = false,
              if f x' = f x then signVal ((x + x') ⬝ᵥ z) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => sum_comm
      _ = ∑ x : BitString n, ∑ x' : BitString n,
            if f x' = f x then
              ∑ z : BitString n with z ⬝ᵥ t = false, signVal ((x + x') ⬝ᵥ z)
            else 0 := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
          split_ifs <;> simp
  rw [hswap]
  -- Reindex `x' = x + u` so `x + x' = u`.
  have hreindex :
      ∑ x : BitString n, ∑ x' : BitString n,
        (if f x' = f x then
          ∑ z : BitString n with z ⬝ᵥ t = false, signVal ((x + x') ⬝ᵥ z)
        else 0) =
      ∑ x : BitString n, ∑ u : BitString n,
        if f (x + u) = f x then
          if u = 0 ∨ u = t then (2 : ℝ) ^ (n - 1) else 0
        else 0 := by
    refine sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun u => ?_
    have hsymm : (Equiv.addLeft x).symm u = x + u := by
      change -x + u = x + u
      rw [neg_eq_iff_add_eq_zero.mpr (BitString.add_self x)]
    have hxx : x + (x + u) = u := by
      rw [← add_assoc, BitString.add_self, zero_add]
    simp only [hsymm, hxx]
    rw [sum_signVal_orth_eq ht (x + u)]
  rw [hreindex, sum_comm]
  have hu_sum :
      ∑ u : BitString n, ∑ x : BitString n,
        (if f (x + u) = f x then if u = 0 ∨ u = t then (2 : ℝ) ^ (n - 1) else 0 else 0) =
      ((2 : ℝ) ^ n + (#(univ.filter fun x : BitString n => f (x + t) = f x) : ℝ)) *
        (2 : ℝ) ^ (n - 1) := by
    have hsplit_u :
        ∑ u : BitString n, ∑ x : BitString n,
          (if f (x + u) = f x then if u = 0 ∨ u = t then (2 : ℝ) ^ (n - 1) else 0 else 0) =
        ∑ u ∈ ({0, t} : Finset (BitString n)), ∑ x : BitString n,
          if f (x + u) = f x then (2 : ℝ) ^ (n - 1) else 0 := by
      symm
      rw [← sum_subset (subset_univ ({0, t} : Finset (BitString n)))]
      · refine sum_congr rfl fun u hu => sum_congr rfl fun x _ => ?_
        have hor : u = 0 ∨ u = t := by simpa using hu
        simp [hor]
      · intro u _ hu
        have hnor : ¬ (u = 0 ∨ u = t) := by simpa using hu
        simp [hnor]
    rw [hsplit_u, sum_pair (Ne.symm ht)]
    have h0 : ∑ x : BitString n, (if f (x + 0) = f x then (2 : ℝ) ^ (n - 1) else 0) =
        (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) := by
      simp only [add_zero, ite_true, sum_const, card_univ, BitString.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have ht' : ∑ x : BitString n, (if f (x + t) = f x then (2 : ℝ) ^ (n - 1) else 0) =
        (#(univ.filter fun x : BitString n => f (x + t) = f x) : ℝ) * (2 : ℝ) ^ (n - 1) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [h0, ht', add_mul]
  rw [hu_sum, collisionRate]
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2mpos : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [h2n]
  field_simp [h2mpos]

/-- Under periodicity `IsPeriodic f s`, any row matrix having a row not orthogonal to `s` has zero
amplitude in `Cslib.Quantum.simonAlg`. (Generalizes `Simon.lean`'s private lemma from strict
`SimonPromise` to arbitrary periodic functions `IsPeriodic`.) -/
private theorem sum_signVal_eq_zero_of_periodic {E : Fin N ≃ (Fin n → Bool) × Fin n}
    {f : BitString n → BitString n} {s : BitString n} (hf : IsPeriodic f s)
    {zs ys : Fin m × Fin n → Bool} {r₀ : Fin m} (hr : Function.curry zs r₀ ⬝ᵥ s = true) :
    ∑ a with simonG E (simonInput E f) a = ys, ((signVal (a ⬝ᵥ zs) : ℝ) : ℂ) = 0 := by
  set δ : Fin m × Fin n → Bool := fun k => if k.1 = r₀ then s k.2 else false with hδ
  have hδz : δ ⬝ᵥ zs = true := by
    rw [← hr, dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [hδ, Function.curry_apply, ite_mul]
    rw [sum_eq_single r₀ (fun r _ hr => sum_eq_zero fun j _ => by simp only [hr, ite_false]; rfl)
      (by simp)]
    exact sum_congr rfl fun j _ => by simp [mul_comm]
  have hG : ∀ a, simonG E (simonInput E f) (a + δ) = simonG E (simonInput E f) a := by
    intro a
    funext ⟨r, j⟩
    simp only [simonG_apply, simonFun_simonInput]
    by_cases hk : r = r₀
    · subst hk
      have hc : Function.curry (a + δ) r = Function.curry a r + s := funext fun i => by simp [hδ]
      rw [hc, hf]
    · exact congrArg (f · j) (funext fun i => by simp [hδ, hk, Bool.zero_eq_false])
  set F : (Fin m × Fin n → Bool) → ℂ := fun a =>
    if simonG E (simonInput E f) a = ys then ((signVal (a ⬝ᵥ zs) : ℝ) : ℂ) else 0 with hF
  have hFδ : ∀ a, F (a + δ) = -F a := by
    intro a
    simp only [hF, hG, add_dotProduct, hδz, signVal_add_true, Complex.ofReal_neg]
    split_ifs <;> simp
  have hS : ∑ a, F a = -∑ a, F a := by
    rw [← sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.addRight δ) _ _ fun a => by simp [hFδ]
  rw [sum_filter]
  linear_combination hS / 2

private def simonWorkPairEquiv (m n : ℕ) :
    SimonWork m n ≃ (Fin m × Fin n → Bool) × (Fin m × Fin n → Bool) where
  toFun w := (w.xs, w.ys)
  invFun | (xs, ys) => ⟨xs, ys⟩
  left_inv | ⟨_, _⟩ => rfl
  right_inv | (_, _) => rfl

/-- **Exact `m`-round Fourier orthogonality probability of `Cslib.Quantum.simonAlg`**: for ANY
function `f : BitString n → BitString n` (with no promise required) and ANY nonzero
`t : BitString n`, the probability that all `m` measured rows of `simonAlg m` are orthogonal to `t`
is exactly `((1 + collisionRate f t) / 2) ^ m`. -/
theorem measureProb_simonAlg_orth_all_rows (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (f : BitString n → BitString n) {t : BitString n} (ht : t ≠ 0) :
    measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (univ.filter fun (_, _, w) => ∀ r, Function.curry w.xs r ⬝ᵥ t = false) =
      ((1 + collisionRate f t) / 2) ^ m := by
  classical
  set c : ℝ := (Real.sqrt (2 ^ Fintype.card (Fin m × Fin n)))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc4 : c ^ 4 = (((2 : ℝ) ^ n)⁻¹ ^ 2) ^ m := by
    rw [(pow_mul c 2 2 : c ^ 4 = (c ^ 2) ^ 2), hc, inv_pow, Real.sq_sqrt (by positivity),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm m n, pow_mul, inv_pow,
      ← pow_mul, mul_comm m 2, pow_mul, inv_pow, inv_pow]
  -- Reduce the `measureProb` sum to the `(i₀, false)` sector over `zs` orthogonal to `t` and all
  -- `ys`.
  have hsector :
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
          (univ.filter fun (_, _, w) => ∀ r, Function.curry w.xs r ⬝ᵥ t = false) =
      c ^ 4 * ∑ ys : Fin m → BitString n,
        ∑ zs : Fin m → BitString n with ∀ r, zs r ⬝ᵥ t = false,
          ‖∑ a : Fin m → BitString n with ∀ r, f (a r) = ys r,
            ((signVal (∑ r : Fin m, a r ⬝ᵥ zs r) : ℝ) : ℂ)‖ ^ 2 := by
    rw [measureProb, sum_filter]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single i₀ (fun i hi => sum_eq_zero fun ⟨b, w⟩ _ => by
      simp [run_simonAlg_apply, hi])]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single false (fun b hb => sum_eq_zero fun w _ => by
      simp [run_simonAlg_apply, hb])]
    rw [Fintype.sum_equiv (simonWorkPairEquiv m n) _
      (fun q => if ∀ r, Function.curry q.1 r ⬝ᵥ t = false then
        ‖(run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n)).ofLp
          (i₀, false, ⟨q.1, q.2⟩)‖ ^ 2 else 0)
      (fun ⟨_, _⟩ => rfl)]
    rw [Fintype.sum_prod_type_right]
    rw [← (Equiv.curry (Fin m) (Fin n) Bool).symm.sum_comp]
    rw [mul_sum]
    refine sum_congr rfl fun ys _ => ?_
    rw [← (Equiv.curry (Fin m) (Fin n) Bool).symm.sum_comp]
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl fun zs _ => ?_
    rw [run_simonAlg_apply]
    simp only [and_self, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hc,
      abs_of_nonneg hc0]
    have hpow4 : (c * c * ‖∑ a with simonG E (simonInput E f) a =
          (Equiv.curry (Fin m) (Fin n) Bool).symm ys,
        ((signVal (a ⬝ᵥ (Equiv.curry (Fin m) (Fin n) Bool).symm zs) : ℝ) : ℂ)‖) ^ 2 =
        c ^ 4 * ‖∑ a with simonG E (simonInput E f) a =
          (Equiv.curry (Fin m) (Fin n) Bool).symm ys,
        ((signVal (a ⬝ᵥ (Equiv.curry (Fin m) (Fin n) Bool).symm zs) : ℝ) : ℂ)‖ ^ 2 := by
      ring
    rw [hpow4]
    congr 3
    refine Fintype.sum_equiv (Equiv.curry (Fin m) (Fin n) Bool)
      (fun a => if simonG E (simonInput E f) a = (Equiv.curry (Fin m) (Fin n) Bool).symm ys then
        ((signVal (a ⬝ᵥ (Equiv.curry (Fin m) (Fin n) Bool).symm zs) : ℝ) : ℂ) else 0)
      (fun a => if ∀ r, f (a r) = ys r then
        ((signVal (∑ r : Fin m, a r ⬝ᵥ zs r) : ℝ) : ℂ) else 0)
      (fun a => ?_) |> fun h => by simpa [sum_filter] using h
    have hcond : (simonG E (simonInput E f) a = (Equiv.curry (Fin m) (Fin n) Bool).symm ys) ↔
        (∀ r, f (Function.curry a r) = ys r) := by
      constructor
      · intro h r
        funext j
        have := congrFun h (r, j)
        simpa [simonG_apply, simonFun_simonInput] using this
      · intro h
        funext ⟨r, j⟩
        simpa [simonG_apply, simonFun_simonInput] using congrFun (h r) j
    have hdot : a ⬝ᵥ (Equiv.curry (Fin m) (Fin n) Bool).symm zs =
        ∑ r : Fin m, Function.curry a r ⬝ᵥ zs r := by
      simp only [dotProduct, Fintype.sum_prod_type]
      rfl
    rw [hdot]
    simp only [Equiv.curry_apply]
    by_cases h1 : simonG E (simonInput E f) a = (Equiv.curry (Fin m) (Fin n) Bool).symm ys
    · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hcond.mpr h2))]
  -- Factor the inner sum over `a : Fin m → BitString n` into a product over `r : Fin m`.
  have hfactor : ∀ (ys zs : Fin m → BitString n),
      ‖∑ a : Fin m → BitString n with ∀ r, f (a r) = ys r,
        ((signVal (∑ r : Fin m, a r ⬝ᵥ zs r) : ℝ) : ℂ)‖ ^ 2 =
      ∏ r : Fin m, ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ zs r) : ℝ) : ℂ)‖ ^ 2 := by
    intro ys zs
    have hprod_sum :
        (∑ a : Fin m → BitString n with ∀ r, f (a r) = ys r,
          ((signVal (∑ r : Fin m, a r ⬝ᵥ zs r) : ℝ) : ℂ)) =
        ∏ r : Fin m, ∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ zs r) : ℝ) : ℂ) := by
      have hsign_sum : ∀ (a : Fin m → BitString n),
          ((signVal (∑ r : Fin m, a r ⬝ᵥ zs r) : ℝ) : ℂ) =
          ∏ r : Fin m, ((signVal (a r ⬝ᵥ zs r) : ℝ) : ℂ) := by
        intro a
        rw [← Complex.ofReal_prod]
        congr 1
        have hgen : ∀ (S : Finset (Fin m)),
            signVal (∑ r ∈ S, a r ⬝ᵥ zs r) = ∏ r ∈ S, signVal (a r ⬝ᵥ zs r) := by
          intro S
          refine Finset.induction_on S (by simp [Bool.zero_eq_false]) fun r S hr ih => ?_
          rw [sum_insert hr, prod_insert hr, ← ih]
          exact signVal_xor _ _
        exact hgen univ
      simp only [sum_filter, hsign_sum]
      rw [Fintype.prod_sum (fun r x => if f x = ys r then ((signVal (x ⬝ᵥ zs r) : ℝ) : ℂ) else 0)]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : ∀ r, f (a r) = ys r
      · rw [ite_eq_left h]
        refine prod_congr rfl fun r _ => ite_eq_left (h r) |>.symm
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨r₀, hr₀⟩ := h
        symm
        exact prod_eq_zero (mem_univ r₀) (ite_eq_right hr₀)
    rw [hprod_sum, norm_prod, prod_pow]
  -- Now factor the outer sum over `ys` and `zs` into an `m`-th power.
  rw [hsector, hc4]
  simp only [hfactor]
  have houter :
      (∑ ys : Fin m → BitString n, ∑ zs : Fin m → BitString n with ∀ r, zs r ⬝ᵥ t = false,
        ∏ r : Fin m, ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ zs r) : ℝ) : ℂ)‖ ^ 2) =
      (∑ y : BitString n, ∑ z : BitString n with z ⬝ᵥ t = false,
        ‖∑ x : BitString n with f x = y, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2) ^ m := by
    have hinner_ys : ∀ ys : Fin m → BitString n,
        (∑ zs : Fin m → BitString n with ∀ r, zs r ⬝ᵥ t = false,
          ∏ r : Fin m,
            ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ zs r) : ℝ) : ℂ)‖ ^ 2) =
        ∏ r : Fin m, ∑ z : BitString n with z ⬝ᵥ t = false,
          ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2 := by
      intro ys
      rw [sum_filter]
      have hprod_rhs :
          (∏ r : Fin m, ∑ z : BitString n with z ⬝ᵥ t = false,
            ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2) =
          ∏ r : Fin m, ∑ z : BitString n, if z ⬝ᵥ t = false then
            ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2 else 0 :=
        prod_congr rfl fun r _ => sum_filter _ _
      rw [hprod_rhs, Fintype.prod_sum (fun r z => if z ⬝ᵥ t = false then
        ‖∑ x : BitString n with f x = ys r, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2 else 0)]
      refine sum_congr rfl fun zs _ => ?_
      by_cases h : ∀ r, zs r ⬝ᵥ t = false
      · rw [ite_eq_left h]
        refine prod_congr rfl fun r _ => (ite_eq_left (h r)).symm
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨r₀, hr₀⟩ := h
        symm
        exact prod_eq_zero (mem_univ r₀) (ite_eq_right hr₀)
    simp only [hinner_ys]
    rw [← Fintype.prod_sum (fun (_ : Fin m) y => ∑ z : BitString n with z ⬝ᵥ t = false,
      ‖∑ x : BitString n with f x = y, ((signVal (x ⬝ᵥ z) : ℝ) : ℂ)‖ ^ 2),
      prod_const, card_univ, Fintype.card_fin]
  rw [houter, ← mul_pow, single_round_orth_prob f ht]

/-- **Unconditional non-strict Simon recovery theorem** (Kaplan–Leurent–Naya-Plasencia 2016,
Theorem 2; Shi et al. 2019): if `f : BitString n → BitString n` has nonzero period `s` and its
unwanted collision rate satisfies `collisionRate f t ≤ p₀` for every `t ∉ {0, s}`,
then `m` rounds of `Cslib.Quantum.simonAlg` recover `s` with probability at least
`1 - (2^n - 2) * ((1 + p₀) / 2)^m`. -/
theorem le_measureProb_simonFound_of_periodic_sharp
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n} (hs : s ≠ 0) (hf : IsPeriodic f s)
    {p₀ : ℝ} (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionRate f t ≤ p₀) :
    1 - ((2 : ℝ) ^ n - 2) * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (simonFound m s) := by
  classical
  set ψ := run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n)
  have hnorm : ‖ψ‖ = 1 := by
    rw [norm_run, norm_simonInit]
  -- Complement of `simonFound m s` lies in the union of:
  -- (a) outcomes with some row not orthogonal to `s` (which have probability 0), and
  -- (b) for some `t ∉ {0, s}`, all rows orthogonal to `t`.
  let BadS : Finset (Fin N × Bool × SimonWork m n) :=
    univ.filter fun (_, _, w) => ∃ r, Function.curry w.xs r ⬝ᵥ s = true
  let OrthT (t : BitString n) : Finset (Fin N × Bool × SimonWork m n) :=
    univ.filter fun (_, _, w) => ∀ r, Function.curry w.xs r ⬝ᵥ t = false
  let W : Finset (BitString n) := (univ.erase (0 : BitString n)).erase s
  have hbadS_zero : measureProb ψ BadS = 0 := by
    rw [measureProb]
    refine sum_eq_zero fun ⟨i, b, w⟩ hw => ?_
    obtain ⟨r₀, hr₀⟩ := (mem_filter.mp hw).2
    rw [run_simonAlg_apply, sum_signVal_eq_zero_of_periodic hf hr₀]
    simp
  have hcompl_sub : (simonFound m s)ᶜ ⊆ BadS ∪ W.biUnion OrthT := by
    intro ⟨i, b, w⟩ hp
    rw [mem_compl, mem_simonFound] at hp
    by_cases hrows : ∀ r, Function.curry w.xs r ⬝ᵥ s = false
    · have hnd : ¬ SimonDetermines w.xs s := fun hd => hp (simonSolve_eq hd)
      obtain ⟨t, ht⟩ := not_forall.mp hnd
      have hback : t = 0 ∨ t = s → ∀ r, Function.curry w.xs r ⬝ᵥ t = false := by
        rintro (rfl | rfl) <;>
          simp only [dotProduct_zero, Bool.zero_eq_false, hrows, implies_true]
      have hnQ : ¬ (t = 0 ∨ t = s) := fun hQ => ht ⟨fun _ => hQ, hback⟩
      have hto : ∀ r, Function.curry w.xs r ⬝ᵥ t = false :=
        by_contra fun hP => ht (iff_of_false hP hnQ)
      refine mem_union_right _ (mem_biUnion.mpr ⟨t, ?_, mem_filter.mpr ⟨mem_univ _, hto⟩⟩)
      exact mem_erase.mpr ⟨(not_or.mp hnQ).2, mem_erase.mpr ⟨(not_or.mp hnQ).1, mem_univ _⟩⟩
    · push Not at hrows
      obtain ⟨r₀, hr₀⟩ := hrows
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨r₀, ?_⟩⟩)
      cases h : Function.curry w.xs r₀ ⬝ᵥ s
      · exact absurd h hr₀
      · rfl
  have hunion : measureProb ψ (BadS ∪ W.biUnion OrthT) ≤
      measureProb ψ BadS + ∑ t ∈ W, measureProb ψ (OrthT t) := by
    have hpair : ∀ (A B : Finset (Fin N × Bool × SimonWork m n)),
        measureProb ψ (A ∪ B) ≤ measureProb ψ A + measureProb ψ B := by
      intro A B
      simp only [measureProb]
      have hi := sum_union_inter (s₁ := A) (s₂ := B) (f := fun p => ‖ψ.ofLp p‖ ^ 2)
      have hnn : 0 ≤ ∑ p ∈ A ∩ B, ‖ψ.ofLp p‖ ^ 2 := sum_nonneg fun _ _ => by positivity
      linarith
    have h1 := hpair BadS (W.biUnion OrthT)
    have h2 : ∀ (S : Finset (BitString n)),
        measureProb ψ (S.biUnion OrthT) ≤ ∑ t ∈ S, measureProb ψ (OrthT t) := by
      intro S
      refine Finset.induction_on S (by simp [measureProb]) fun t S ht ih => ?_
      rw [biUnion_insert, sum_insert ht]
      exact (hpair (OrthT t) (S.biUnion OrthT)).trans (by linarith)
    linarith [h2 W]
  have hsumW : ∑ t ∈ W, measureProb ψ (OrthT t) ≤ ((2 : ℝ) ^ n - 2) * ((1 + p₀) / 2) ^ m := by
    have hpt : ∀ t ∈ W, measureProb ψ (OrthT t) ≤ ((1 + p₀) / 2) ^ m := by
      intro t htW
      obtain ⟨hts, ht0⟩ := mem_erase.mp htW
      have ht0' : t ≠ 0 := (mem_erase.mp ht0).1
      rw [measureProb_simonAlg_orth_all_rows E i₀ f ht0']
      exact pow_le_pow_left₀ (by linarith [collisionRate_nonneg f t])
        (by linarith [hcoll t ht0' hts]) m
    have hcardW : (#W : ℝ) = (2 : ℝ) ^ n - 2 := by
      have hmem0 : (0 : BitString n) ∈ (univ : Finset (BitString n)) := mem_univ _
      have hmems : s ∈ (univ : Finset (BitString n)).erase 0 := mem_erase.mpr ⟨hs, mem_univ _⟩
      have hge2 : 2 ≤ 2 ^ n := by
        have hpos : 1 ≤ n := by
          by_contra h
          have hn0 : n = 0 := by omega
          subst hn0
          exact hs (Subsingleton.elim _ _)
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hpos
      have hnat : #W = 2 ^ n - 2 := by
        rw [card_erase_of_mem hmems, card_erase_of_mem hmem0, card_univ, BitString.card]
        omega
      rw [hnat, Nat.cast_sub hge2]
      norm_num
    calc ∑ t ∈ W, measureProb ψ (OrthT t)
        ≤ ∑ _t ∈ W, ((1 + p₀) / 2) ^ m := sum_le_sum hpt
      _ = (#W : ℝ) * ((1 + p₀) / 2) ^ m := by rw [sum_const, nsmul_eq_mul]
      _ = ((2 : ℝ) ^ n - 2) * ((1 + p₀) / 2) ^ m := by rw [hcardW]
  have hcompl_eq := measureProb_compl ψ (simonFound m s)
  rw [hnorm, one_pow] at hcompl_eq
  have hfail : measureProb ψ (simonFound m s)ᶜ ≤ ((2 : ℝ) ^ n - 2) * ((1 + p₀) / 2) ^ m :=
    (measureProb_mono ψ hcompl_sub).trans (hunion.trans (by linarith))
  linarith

/-- Non-strict Simon recovery bound in the form `1 - 2^n * ((1 + p₀) / 2)^m` matching Section 5 of
`arXiv:2310.02924`. -/
theorem le_measureProb_simonFound_of_periodic (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n} (hs : s ≠ 0) (hf : IsPeriodic f s)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionRate f t ≤ p₀) :
    1 - (2 : ℝ) ^ n * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (simonFound m s) := by
  refine le_trans ?_ (le_measureProb_simonFound_of_periodic_sharp E i₀ hs hf hcoll)
  have hpow : 0 ≤ ((1 + p₀) / 2) ^ m := by positivity
  nlinarith

/-- Section 5 (Shi et al. 2019) specialization: whenever `(1 + collisionRate f t) / 2 ≤ 0.6454`
for all `t ∉ {0, s}` (equivalently `collisionRate f t ≤ 0.2908`), `c * n` rounds of
`Cslib.Quantum.simonAlg` recover `s` with probability at least
`shiSuccessProb n c = 1 - 2^n * (0.6454)^(c * n)`. -/
theorem shiSuccessProb_le_measureProb_simonFound (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n} (hs : s ≠ 0) (hf : IsPeriodic f s)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionRate f t ≤ (0.2908 : ℝ)) (c : ℕ) :
    shiSuccessProb n c ≤
      measureProb (run (simonAlg (c * n) E i₀) (simonInit i₀) (simonInput E f) (c * n * n))
        (simonFound (c * n) s) := by
  have h := le_measureProb_simonFound_of_periodic (m := c * n) E i₀ hs hf (p₀ := (0.2908 : ℝ))
    (by norm_num) hcoll
  have hbase : ((1 + (0.2908 : ℝ)) / 2) = (0.6454 : ℝ) := by norm_num
  rw [hbase] at h
  exact h

/-- Section 5, Eq. (25) end-to-end bound: for `c ≥ 4` and `collisionRate f t ≤ 0.2908` off
`{0, s}`, `c * n` rounds of `Cslib.Quantum.simonAlg` recover `s` with probability at least
`1 - 2^(-n)`. -/
theorem one_sub_two_pow_neg_le_measureProb_simonFound (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (i₀ : Fin N) {f : BitString n → BitString n} {s : BitString n} (hs : s ≠ 0)
    (hf : IsPeriodic f s)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionRate f t ≤ (0.2908 : ℝ))
    {c : ℕ} (hc : 4 ≤ c) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤
      measureProb (run (simonAlg (c * n) E i₀) (simonInit i₀) (simonInput E f) (c * n * n))
        (simonFound (c * n) s) :=
  (one_sub_two_pow_neg_le_shiSuccessProb hc n).trans
    (shiSuccessProb_le_measureProb_simonFound E i₀ hs hf hcoll c)

/-- Recall of the exponential quantum–classical query separation for Simon's search problem
(`main.tex` Section 2.2, line 98): `O(n)` quantum rounds (`n (n + 2)` bit queries) succeed with
probability `> 3/4`, whereas any classical randomized decision tree with error `≤ 1/3` requires
depth `q` with `2^n ≤ (q + 2 n)^2` (`Ω(2^(n/2))`). Directly cites
`Cslib.Quantum.simon_search_separation`. -/
theorem simon_quantum_classical_separation (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (hn : 1 ≤ n) :
    (∀ X s, SimonPromise (simonFun E X) s →
      3 / 4 < measureProb (run (simonAlg (n + 2) E i₀) (simonInit i₀) X ((n + 2) * n))
        (simonFound (n + 2) s)) ∧
    ∀ (μ : RandomizedDecisionTree (Fin N) (Fin n → Bool)) (S : (Fin N → Bool) → Fin n → Bool),
      (∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → S X = s) →
      (∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → μ.errorProb S X ≤ 1 / 3) →
      2 ^ n ≤ (μ.depth + 2 * n) ^ 2 :=
  Cslib.Quantum.simon_search_separation E i₀ hn

end ApproximateSimon

end Papers.arxiv_2310_02924
