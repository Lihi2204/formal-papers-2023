module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10508.Formulation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Transseries Formulation and Transasymptotic Resummation (`arXiv:2307.10508`)

Formalizes Section 4 of Lustri, Aniceto, VandenHeuvel, and McCue (`arXiv:2307.10508`) under
standard Lean axioms:
- **Section 4.1 (`TransseriesHierarchy`)**: `transseriesExpTerm`, `transseriesPartialSum`,
  `IsTransseriesHierarchyOn`, `riccatiResidual_transseriesPartialSum`, WKB dominant balance
  (`hasDerivAt_wkbLeading1`, `wkbLeading1_ode_eq`, `wkbPrefactor`,
  `wkbPrefactor_dominant_balance`, `wkbLeadingTerm_dominant_balance`), and witnesses.
- **Two-index transseries (`TransseriesCoefficients`)**: `transTau`, `transCoeff` (`a_m^(n)`
  recurrence and closed-form values through `a_3^(1)`, `a_2^(2)`), `transDoublePartialSum`,
  `riccatiResidual_transDoublePartialSum_eq`, and
  `norm_riccatiResidual_transDoublePartialSum_two_three_le`.
- **Section 4.2 (`TransasymptoticResummation`)**: `hasDerivAt_comp_transTau`, `resumA0Param`,
  `resumA0`, `resumA1`, `resumA2`, ODEs, Taylor matching (`O(τ^3)`), Sector ① reduction, and
  the uniform `O(‖ξ‖⁻²)` Riccati residual bound (`isBigO_riccatiResidual_transasymptoticApprox2`).

## Formalization Notes
1. Eq. `(44)`: printed $(-1)^{n+1} K_1$ omits exponent $n$
   (`not_wkbPrefactorLiteral_dominant_balance`).
2. Eq. `(61)`: $-\tau\,dA_k/d\tau$ should be $-\tau\,dA_{k+1}/d\tau$
   (`not_resumA2_ode_source_literal`).
3. Eq. `(66)` (unlabelled display before Eq. `(67)`): $A_1(\tau)$ expansion prints $1$
   instead of $-\mathrm{i}/2$ (`not_resumA1_zero_eq_one`).
4. Eq. `(68)`: denominator $128\mu^2(1+\tau^3)$ should be
   $128\mu^2(1+\tau)^3$ (`not_resumA2Literal_ode`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Filter Set Topology
open scoped Asymptotics

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num
private lemma eventually_one_add_ne_zero : ∀ᶠ τ : ℂ in 𝓝 0, 1 + τ ≠ 0 :=
  (tendsto_const_nhds.add tendsto_id).eventually_ne (by norm_num)

private lemma sq_sum_split_le {α : Type*} [CommRing α] (N : ℕ) (f : ℕ → ℕ → α) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), f j k) =
      (∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (n + 1), f j (n - j)) +
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if N < j + k then f j k else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p ↦ p.1 + p.2 ≤ N)]
  refine congrArg₂ (· + ·) ?_ (by
    rw [Finset.sum_filter,
      Finset.sum_product' (f := fun j k ↦ if ¬j + k ≤ N then f j k else 0)]
    simp only [not_le])
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ (q.2, q.1 - q.2))
    (fun _ h ↦ ?_) (fun _ h ↦ ?_) (fun _ _ ↦ by simp) (fun _ h ↦ ?_) (fun _ _ ↦ by simp) <;>
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma,
      Nat.lt_succ_iff] at h ⊢
  · exact ⟨by omega, by omega⟩
  · exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp [Nat.add_sub_cancel' h.2]

/-! ### 1. Transseries hierarchy and WKB dominant balance -/

section TransseriesHierarchy

/-- Exponential transseries term $\sigma^n \mathrm{e}^{-n\xi^2/(4\mu)} U_n(\xi)$. -/
def transseriesExpTerm (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (n : ℕ) (ξ : ℂ) : ℂ :=
  σ ^ n * Complex.exp (-(n : ℂ) * ξ ^ 2 / (4 * μ)) * U n ξ
/-- Defining formula for `transseriesExpTerm`. -/
theorem transseriesExpTerm_def (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (n : ℕ) : transseriesExpTerm σ μ U n =
    fun ξ : ℂ ↦ σ ^ n * Complex.exp (-(n : ℂ) * ξ ^ 2 / (4 * μ)) * U n ξ := by rfl
/-- Pointwise evaluation of `transseriesExpTerm`. -/
@[simp, grind =] theorem transseriesExpTerm_apply (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (n : ℕ) (ξ : ℂ) :
    transseriesExpTerm σ μ U n ξ =
      σ ^ n * Complex.exp (-(n : ℂ) * ξ ^ 2 / (4 * μ)) * U n ξ := by rfl
/-- At $n = 0$, `transseriesExpTerm` reduces to $U_0(\xi)$. -/
theorem transseriesExpTerm_zero (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (ξ : ℂ) :
    transseriesExpTerm σ μ U 0 ξ = U 0 ξ := by simp

/-- Finite transseries partial sum. -/
def transseriesPartialSum (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (N : ℕ) (ξ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), transseriesExpTerm σ μ U n ξ
/-- Defining formula for `transseriesPartialSum`. -/
theorem transseriesPartialSum_def (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (N : ℕ) :
    transseriesPartialSum σ μ U N =
      fun ξ : ℂ ↦ ∑ n ∈ Finset.range (N + 1), transseriesExpTerm σ μ U n ξ := by rfl
/-- Pointwise evaluation of `transseriesPartialSum`. -/
@[simp, grind =] theorem transseriesPartialSum_apply (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (N : ℕ) (ξ : ℂ) :
    transseriesPartialSum σ μ U N ξ =
      ∑ n ∈ Finset.range (N + 1), transseriesExpTerm σ μ U n ξ := by rfl
/-- Truncating at $N = 0$ recovers $U_0(\xi)$. -/
theorem transseriesPartialSum_zero (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (ξ : ℂ) :
    transseriesPartialSum σ μ U 0 ξ = U 0 ξ := by simp
/-- Inductive step for `transseriesPartialSum`. -/
theorem transseriesPartialSum_succ (σ μ : ℂ) (U : ℕ → ℂ → ℂ) (N : ℕ) (ξ : ℂ) :
    transseriesPartialSum σ μ U (N + 1) ξ =
      transseriesPartialSum σ μ U N ξ + transseriesExpTerm σ μ U (N + 1) ξ := by
  rw [transseriesPartialSum_apply, Finset.sum_range_succ, transseriesPartialSum_apply]

/-- Coupled differential hierarchy for the transseries components on $S$. -/
def IsTransseriesHierarchyOn (μ : ℂ) (U : ℕ → ℂ → ℂ) (S : Set ℂ) : Prop :=
  IsInnerRiccatiSolOn μ (U 0) S ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ξ ∈ S, HasDerivWithinAt (U n)
      ((((n : ℂ) - 1) / 2 * ξ * U n ξ +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), U j ξ * U (n - j) ξ) / μ) S ξ
/-- Defining formula for `IsTransseriesHierarchyOn`. -/
theorem isTransseriesHierarchyOn_def (μ : ℂ) (U : ℕ → ℂ → ℂ) (S : Set ℂ) :
    IsTransseriesHierarchyOn μ U S = (IsInnerRiccatiSolOn μ (U 0) S ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ξ ∈ S, HasDerivWithinAt (U n)
        ((((n : ℂ) - 1) / 2 * ξ * U n ξ +
          (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), U j ξ * U (n - j) ξ) / μ) S ξ) := by rfl
/-- Characterization of `IsTransseriesHierarchyOn`. -/
@[grind =] theorem isTransseriesHierarchyOn_iff {μ : ℂ} {U : ℕ → ℂ → ℂ} {S : Set ℂ} :
    IsTransseriesHierarchyOn μ U S ↔ IsInnerRiccatiSolOn μ (U 0) S ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ξ ∈ S, HasDerivWithinAt (U n)
        ((((n : ℂ) - 1) / 2 * ξ * U n ξ +
          (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), U j ξ * U (n - j) ξ) / μ) S ξ := by rfl
/-- Subset monotonicity of `IsTransseriesHierarchyOn`. -/
theorem IsTransseriesHierarchyOn.mono {μ : ℂ} {U : ℕ → ℂ → ℂ} {S T : Set ℂ}
    (hU : IsTransseriesHierarchyOn μ U T) (hST : S ⊆ T) : IsTransseriesHierarchyOn μ U S :=
  ⟨hU.1.mono hST, fun n hn ξ hξ ↦ (hU.2 n hn ξ (hST hξ)).mono hST⟩

private lemma transseriesExpTerm_mul_complement (σ μ : ℂ) (U : ℕ → ℂ → ℂ) {n j : ℕ}
    (hj : j ≤ n) (ξ : ℂ) :
    transseriesExpTerm σ μ U j ξ * transseriesExpTerm σ μ U (n - j) ξ =
      σ ^ n * Complex.exp (-(n : ℂ) * ξ ^ 2 / (4 * μ)) * (U j ξ * U (n - j) ξ) := by
  simp only [transseriesExpTerm_apply]
  rw [mul_mul_mul_comm, show σ ^ j * Complex.exp (-(j : ℂ) * ξ ^ 2 / (4 * μ)) *
      (σ ^ (n - j) * Complex.exp (-((n - j : ℕ) : ℂ) * ξ ^ 2 / (4 * μ))) =
      σ ^ n * Complex.exp (-(n : ℂ) * ξ ^ 2 / (4 * μ)) by
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj, ← Complex.exp_add]
    congr 2; rw [Nat.cast_sub hj]; ring]

/-- Within-$S$ derivative of each transseries term $E_n(\xi)$ for a transseries hierarchy. -/
theorem hasDerivWithinAt_transseriesExpTerm {σ μ : ℂ} {U : ℕ → ℂ → ℂ} {S : Set ℂ}
    (hU : IsTransseriesHierarchyOn μ U S) (n : ℕ) {ξ : ℂ} (hξ : ξ ∈ S) :
    HasDerivWithinAt (transseriesExpTerm σ μ U n)
      (((if n = 0 then -Complex.I / 4 else 0) -
        (1 / 2 : ℂ) * ξ * transseriesExpTerm σ μ U n ξ +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1),
          transseriesExpTerm σ μ U j ξ * transseriesExpTerm σ μ U (n - j) ξ) / μ) S ξ := by
  rw [isTransseriesHierarchyOn_iff, isInnerRiccatiSolOn_iff, ODE.isRiccatiSolOn_iff] at hU
  obtain ⟨⟨hμ, h0⟩, hrec⟩ := hU; rcases n with _ | m
  · rw [show transseriesExpTerm σ μ U 0 = U 0 from funext fun _ ↦ transseriesExpTerm_zero ..]
    refine (h0 ξ hξ).congr_deriv ?_; simp; field_simp [hμ]; ring
  · have harg : HasDerivAt (fun z : ℂ ↦ -((m + 1 : ℕ) : ℂ) * z ^ 2 / (4 * μ))
        (-((m + 1 : ℕ) : ℂ) * ξ / (2 * μ)) ξ :=
      (((hasDerivAt_pow 2 ξ).const_mul (-((m + 1 : ℕ) : ℂ))).div_const
        (4 * μ)).congr_deriv (by field_simp [hμ]; ring)
    refine (((harg.cexp.const_mul (σ ^ (m + 1))).hasDerivWithinAt).mul
      (hrec (m + 1) (Nat.succ_pos m) ξ hξ)).congr_deriv ?_
    rw [show ∑ j ∈ Finset.range (m + 2),
        transseriesExpTerm σ μ U j ξ * transseriesExpTerm σ μ U (m + 1 - j) ξ =
        σ ^ (m + 1) * Complex.exp (-((m + 1 : ℕ) : ℂ) * ξ ^ 2 / (4 * μ)) *
          ∑ j ∈ Finset.range (m + 2), U j ξ * U (m + 1 - j) ξ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
        transseriesExpTerm_mul_complement σ μ U (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ξ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub,
      transseriesExpTerm_apply, Nat.cast_add, Nat.cast_one]
    field_simp [hμ]; ring

/-- Within-$S$ derivative of the $N$-term transseries partial sum. -/
theorem hasDerivWithinAt_transseriesPartialSum {σ μ : ℂ} {U : ℕ → ℂ → ℂ} {S : Set ℂ}
    (hU : IsTransseriesHierarchyOn μ U S) (N : ℕ) {ξ : ℂ} (hξ : ξ ∈ S) :
    HasDerivWithinAt (transseriesPartialSum σ μ U N)
      ((-Complex.I / 4 - (1 / 2 : ℂ) * ξ * transseriesPartialSum σ μ U N ξ +
        (1 / 2 : ℂ) * transseriesPartialSum σ μ U N ξ ^ 2 -
        (1 / 2 : ℂ) * ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if N < j + k then
            transseriesExpTerm σ μ U j ξ * transseriesExpTerm σ μ U k ξ else 0) / μ) S ξ := by
  refine ((HasDerivWithinAt.fun_sum fun n _ ↦
    hasDerivWithinAt_transseriesExpTerm (σ := σ) hU n hξ) :
      HasDerivWithinAt (transseriesPartialSum σ μ U N) _ S ξ).congr_deriv ?_
  rw [← Finset.sum_div, transseriesPartialSum_apply, sq, Finset.sum_mul_sum, sq_sum_split_le N]
  congr 1; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq']; simp; ring

/-- **Exact finite-truncation Riccati residual identity**: on any open set $S$, the inner
Riccati residual applied to `transseriesPartialSum` equals minus one half of the
higher-exponential tail $\sum_{j,k \le N,\, j+k > N} E_j E_k$. -/
theorem riccatiResidual_transseriesPartialSum {σ μ : ℂ} {U : ℕ → ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hU : IsTransseriesHierarchyOn μ U S) (N : ℕ) {ξ : ℂ} (hξ : ξ ∈ S) :
    μ * deriv (transseriesPartialSum σ μ U N) ξ +
        (1 / 2 : ℂ) * ξ * transseriesPartialSum σ μ U N ξ -
        (1 / 2 : ℂ) * transseriesPartialSum σ μ U N ξ ^ 2 + Complex.I / 4 =
      -(1 / 2 : ℂ) * ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if N < j + k then transseriesExpTerm σ μ U j ξ * transseriesExpTerm σ μ U k ξ else 0 := by
  have hμ := (isInnerRiccatiSolOn_iff.mp hU.1).1
  rw [((hasDerivWithinAt_transseriesPartialSum hU N hξ).hasDerivAt (hS.mem_nhds hξ)).deriv]
  field_simp [hμ]; ring

/-- Positive witness: at $\mu = \mathrm{i}/4$, $U_0(\xi) = -\mathrm{i}/(2\xi)$ with $U_n \equiv 0$
for $n \ge 1$ satisfies `IsTransseriesHierarchyOn` on $\{\xi \in \mathbb{C} \mid \xi \neq 0\}$. -/
theorem isTransseriesHierarchyOn_neg_I_div_two_witness :
    IsTransseriesHierarchyOn (Complex.I / 4)
      (fun n ξ ↦ if n = 0 then -Complex.I / (2 * ξ) else 0) {ξ : ℂ | ξ ≠ 0} := by
  refine ⟨by simpa using isInnerRiccatiSolOn_neg_I_div_two, fun n hn ξ _ ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [show (fun ξ : ℂ ↦ if n = 0 then -Complex.I / (2 * ξ) else (0 : ℂ)) = fun _ ↦ 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim,
    ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj0 : j = 0 <;> simp [hj0, hn0]]
  simpa using hasDerivWithinAt_const ξ {ξ : ℂ | ξ ≠ 0} (0 : ℂ)

/-- Negative witness: $U_n \equiv 1$ fails `IsTransseriesHierarchyOn` on any nonempty open set. -/
theorem not_isTransseriesHierarchyOn_const_one {μ : ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSne : S.Nonempty) : ¬ IsTransseriesHierarchyOn μ (fun _ _ ↦ 1) S := by
  intro hU
  rw [isTransseriesHierarchyOn_iff, isInnerRiccatiSolOn_iff, ODE.isRiccatiSolOn_iff] at hU
  obtain ⟨⟨hμ, h0⟩, _⟩ := hU; obtain ⟨ξ₀, hξ₀⟩ := hSne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS ξ₀ hξ₀
  let ξ₁ : ℂ := if ξ₀ = 1 - Complex.I / 2 then ξ₀ + ((r / 2 : ℝ) : ℂ) else ξ₀
  have hξ₁ : ξ₁ ∈ S := hball <| by
    dsimp [ξ₁]; split_ifs
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr
    · simpa using hr
  have hne : ξ₁ ≠ 1 - Complex.I / 2 := by
    dsimp [ξ₁]; split_ifs with h
    · intro heq; have := congrArg Complex.re (heq.trans h.symm); simp at this; linarith
    · exact h
  have hmul := congrArg (· * (4 * μ))
    (((h0 ξ₁ hξ₁).hasDerivAt (hS.mem_nhds hξ₁)).unique (hasDerivAt_const ξ₁ 1))
  field_simp [hμ] at hmul; exact hne (by linear_combination -(hmul / 4))

/-- Repaired WKB dominant-balance prefactor $K_n = (-1)^{n+1} K_1^n$. -/
def wkbPrefactor (K₁ : ℂ) (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 1) * K₁ ^ n
/-- Defining formula for `wkbPrefactor`. -/
theorem wkbPrefactor_def (K₁ : ℂ) (n : ℕ) :
    wkbPrefactor K₁ n = (-1 : ℂ) ^ (n + 1) * K₁ ^ n := by rfl
/-- Pointwise evaluation of `wkbPrefactor`. -/
@[simp, grind =] theorem wkbPrefactor_apply (K₁ : ℂ) (n : ℕ) :
    wkbPrefactor K₁ n = (-1 : ℂ) ^ (n + 1) * K₁ ^ n := by rfl
/-- At $n = 0$, `wkbPrefactor` evaluates to $-1$. -/
theorem wkbPrefactor_zero (K₁ : ℂ) : wkbPrefactor K₁ 0 = -1 := by simp
/-- At $n = 1$, `wkbPrefactor` recovers $K_1$. -/
theorem wkbPrefactor_one (K₁ : ℂ) : wkbPrefactor K₁ 1 = K₁ := by simp

/-- Derivative of $U_1(\xi) = K_1 \xi^{-\mathrm{i}/(2\mu)}$ on `Complex.slitPlane`. -/
theorem hasDerivAt_wkbLeading1 (K₁ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ K₁ * z ^ (-Complex.I / (2 * μ)))
      ((-Complex.I / (2 * μ * ξ)) * (K₁ * ξ ^ (-Complex.I / (2 * μ)))) ξ := by
  refine (((Complex.hasStrictDerivAt_cpow_const
    (c := -Complex.I / (2 * μ)) hξ).hasDerivAt).const_mul K₁).congr_deriv ?_
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hξ), Complex.cpow_one]
  field_simp [hμ, Complex.slitPlane_ne_zero hξ]

/-- Exact $n = 1$ homogeneous ODE cancellation: $\mu U_1'(\xi) = U_0(\xi) U_1(\xi)$ on
`Complex.slitPlane`. -/
theorem wkbLeading1_ode_eq (K₁ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ∈ Complex.slitPlane) :
    μ * deriv (fun z : ℂ ↦ K₁ * z ^ (-Complex.I / (2 * μ))) ξ =
      (-Complex.I / (2 * ξ)) * (K₁ * ξ ^ (-Complex.I / (2 * μ))) := by
  rw [(hasDerivAt_wkbLeading1 K₁ hμ hξ).deriv]; field_simp [hμ, Complex.slitPlane_ne_zero hξ]

/-- Exact algebraic dominant-balance recurrence for $n \ge 2$. -/
theorem wkbPrefactor_dominant_balance (K₁ : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℂ) - 1) * wkbPrefactor K₁ n +
      ∑ j ∈ Finset.Ico 1 n, wkbPrefactor K₁ j * wkbPrefactor K₁ (n - j) = 0 := by
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      wkbPrefactor K₁ j * wkbPrefactor K₁ (n - j) = (-1 : ℂ) ^ n * K₁ ^ n := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; simp only [wkbPrefactor_apply]
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hj.2.le,
      show j + 1 + (n - j + 1) = n + 2 by omega, pow_add]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, wkbPrefactor_apply, pow_succ]; ring

/-- Analytic dominant-balance cancellation for $U_n(\xi) = K_n \xi^{1 - n(1 + \mathrm{i}/(2\mu))}$
on `Complex.slitPlane` for $n \ge 2$ and $\mu \neq 0$. -/
theorem wkbLeadingTerm_dominant_balance (K₁ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0)
    (hξ : ξ ∈ Complex.slitPlane) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℂ) - 1) / 2 * ξ *
        (wkbPrefactor K₁ n * ξ ^ (1 - (n : ℂ) * (1 + Complex.I / (2 * μ)))) +
      (1 / 2 : ℂ) * ∑ j ∈ Finset.Ico 1 n,
        (wkbPrefactor K₁ j * ξ ^ (1 - (j : ℂ) * (1 + Complex.I / (2 * μ)))) *
          (wkbPrefactor K₁ (n - j) *
            ξ ^ (1 - ((n - j : ℕ) : ℂ) * (1 + Complex.I / (2 * μ)))) = 0 := by
  have hξ_ne := Complex.slitPlane_ne_zero hξ; set α : ℂ := 1 + Complex.I / (2 * μ)
  have hpow : ∀ k : ℕ, k ≤ n → ξ ^ (1 - (k : ℂ) * α) * ξ ^ (1 - ((n - k : ℕ) : ℂ) * α) =
      ξ ^ (2 - (n : ℂ) * α) := fun k hk ↦ by
    rw [← Complex.cpow_add _ _ hξ_ne, Nat.cast_sub hk]; congr 1; ring
  have h1 : ((n : ℂ) - 1) / 2 * ξ * (wkbPrefactor K₁ n * ξ ^ (1 - (n : ℂ) * α)) =
      (1 / 2 : ℂ) * ξ ^ (2 - (n : ℂ) * α) * (((n : ℂ) - 1) * wkbPrefactor K₁ n) := by
    have hξp : ξ * ξ ^ (1 - (n : ℂ) * α) = ξ ^ (2 - (n : ℂ) * α) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one ξ]
      rw [← Complex.cpow_add _ _ hξ_ne]; congr 1; dsimp [α]; field_simp [hμ]; ring
    linear_combination (((n : ℂ) - 1) / 2 * wkbPrefactor K₁ n) * hξp
  have h2 : ∑ j ∈ Finset.Ico 1 n, (wkbPrefactor K₁ j * ξ ^ (1 - (j : ℂ) * α)) *
        (wkbPrefactor K₁ (n - j) * ξ ^ (1 - ((n - j : ℕ) : ℂ) * α)) = ξ ^ (2 - (n : ℂ) * α) *
        ∑ j ∈ Finset.Ico 1 n, wkbPrefactor K₁ j * wkbPrefactor K₁ (n - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_mul_mul_comm, hpow j (Finset.mem_Ico.mp hj).2.le, mul_comm (ξ ^ _)]
  rw [h1, h2]
  linear_combination ((1 / 2 : ℂ) * ξ ^ (2 - (n : ℂ) * α)) * wkbPrefactor_dominant_balance K₁ hn

/-- Literal un-repaired WKB prefactor formula $K_n = (-1)^{n+1} K_1$. -/
def wkbPrefactorLiteral (K₁ : ℂ) (n : ℕ) : ℂ := (-1 : ℂ) ^ (n + 1) * K₁
/-- Defining formula for `wkbPrefactorLiteral`. -/
theorem wkbPrefactorLiteral_def (K₁ : ℂ) (n : ℕ) :
    wkbPrefactorLiteral K₁ n = (-1 : ℂ) ^ (n + 1) * K₁ := by rfl
/-- Pointwise evaluation of `wkbPrefactorLiteral`. -/
@[simp, grind =] theorem wkbPrefactorLiteral_apply (K₁ : ℂ) (n : ℕ) :
    wkbPrefactorLiteral K₁ n = (-1 : ℂ) ^ (n + 1) * K₁ := by rfl
/-- **Exponent counterexample**: literal $K_n = (-1)^{n+1} K_1$ fails at $n = 2$, $K_1 = 2$. -/
theorem not_wkbPrefactorLiteral_dominant_balance :
    ((2 : ℂ) - 1) * wkbPrefactorLiteral 2 2 +
      ∑ j ∈ Finset.Ico 1 2, wkbPrefactorLiteral 2 j * wkbPrefactorLiteral 2 (2 - j) ≠ 0 := by
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]; simp; norm_num

end TransseriesHierarchy

/-! ### 2. Two-index transseries variable and coefficients (`\eqref{eq.tau}`–`\eqref{eq.a02}`) -/

section TransseriesCoefficients

/-- Transseries variable $\tau(\xi) = \sigma \xi^{-(1 + \mathrm{i}/(2\mu))}
\mathrm{e}^{-\xi^2/(4\mu)}$. -/
def transTau (σ μ ξ : ℂ) : ℂ :=
  σ * ξ ^ (-(1 : ℂ) - Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ))
/-- Defining formula for `transTau`. -/
theorem transTau_def (σ μ : ℂ) : transTau σ μ = fun ξ : ℂ ↦
    σ * ξ ^ (-(1 : ℂ) - Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ)) := by rfl
/-- Pointwise evaluation of `transTau`. -/
@[simp, grind =] theorem transTau_apply (σ μ ξ : ℂ) : transTau σ μ ξ =
    σ * ξ ^ (-(1 : ℂ) - Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ)) := by rfl
/-- In the zero-multiplier regime ($\sigma = 0$), `transTau` vanishes identically. -/
theorem transTau_zero_sigma (μ ξ : ℂ) : transTau 0 μ ξ = 0 := by simp

/-- Leading exponential matching identity:
$\tau \xi \cdot 1 = \sigma \xi^{-\mathrm{i}/(2\mu)} \mathrm{e}^{-\xi^2/(4\mu)}$. -/
theorem transTau_mul_xi (σ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    transTau σ μ ξ * ξ * 1 =
      σ * ξ ^ (-Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ)) := by
  have hpow : ξ ^ (-(1 : ℂ) - Complex.I / (2 * μ)) * ξ = ξ ^ (-Complex.I / (2 * μ)) := by
    conv_lhs => arg 2; rw [← Complex.cpow_one ξ]
    rw [← Complex.cpow_add _ _ hξ]; congr 1; field_simp [hμ]; ring
  rw [transTau_apply, mul_one, mul_right_comm _ (Complex.exp _), mul_assoc σ, hpow]

/-- Exact determination of $\sigma = 2\pi \mathrm{i} \Lambda$ from leading exponential matching
with $a_0^{(1)} = 1$ for $\mu, \xi \neq 0$. -/
theorem transTau_sigma_matching_iff (σ Λ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    transTau σ μ ξ * ξ * 1 = 2 * (Real.pi : ℂ) * Complex.I * Λ *
        ξ ^ (-Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ)) ↔
      σ = 2 * (Real.pi : ℂ) * Complex.I * Λ := by
  have hfac : ξ ^ (-Complex.I / (2 * μ)) * Complex.exp (-ξ ^ 2 / (4 * μ)) ≠ 0 :=
    mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hξ]; exact Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _)
  rw [transTau_mul_xi σ hμ hξ, mul_assoc _ (ξ ^ _), mul_assoc (2 * _ * Complex.I * Λ)]
  exact mul_left_inj' hfac

private lemma sum_fin_add_one_eq_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i : Fin n, f ((i : ℕ) + 1)) = ∑ i ∈ Finset.Ico 1 (n + 1), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1)), Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

/-- Recursive two-index transseries coefficients $a_m^{(n)}$ generated by substituting the double
transseries into the inner Riccati ODE. -/
def transCoeff (μ : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 0
  | 0, 1 => -Complex.I / 2
  | 0, m + 2 =>
      2 * μ * (2 * ((m + 2 : ℕ) : ℂ) - 3) * transCoeff μ 0 (m + 1) +
        ∑ l : Fin (m + 1), transCoeff μ 0 ((l : ℕ) + 1) * transCoeff μ 0 (m + 1 - (l : ℕ))
  | 1, 0 => 1
  | 1, m + 1 =>
      -(∑ r : Fin (m + 1), transCoeff μ 0 ((r : ℕ) + 2) * transCoeff μ 1 (m - (r : ℕ))) /
        (2 * ((m + 1 : ℕ) : ℂ) * μ)
  | n + 2, m =>
      let prev : ℂ := if _ : m = 0 then 0 else
        ((n + 2 : ℂ) * Complex.I / 2 + μ * (2 * (m : ℂ) + (n + 2 : ℂ) - 3)) *
          transCoeff μ (n + 2) (m - 1)
      let s0 : ℂ := ∑ l : Fin m,
        transCoeff μ 0 ((l : ℕ) + 1) * transCoeff μ (n + 2) (m - ((l : ℕ) + 1))
      let smid : ℂ := ∑ j : Fin (n + 1), ∑ l ∈ Finset.range (m + 1),
        transCoeff μ ((j : ℕ) + 1) l * transCoeff μ (n + 1 - (j : ℕ)) (m - l)
      let sn : ℂ := ∑ l : Fin m, transCoeff μ (n + 2) (l : ℕ) * transCoeff μ 0 (m - (l : ℕ))
      (2 / ((n + 1 : ℕ) : ℂ)) * (-prev - (1 / 2 : ℂ) * (s0 + smid + sn))
termination_by n m => (n, m)
decreasing_by
  all_goals simp_wf
  all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)

/-- Base value $a_0^{(0)} = 0$. -/
@[simp] theorem transCoeff_zero_zero (μ : ℂ) : transCoeff μ 0 0 = 0 := by simp [transCoeff]
/-- Leading algebraic value $a_1^{(0)} = -\mathrm{i}/2$. -/
@[simp] theorem transCoeff_zero_one (μ : ℂ) : transCoeff μ 0 1 = -Complex.I / 2 := by
  simp [transCoeff]

/-- Algebraic recurrence for $a_{m+2}^{(0)}$. -/
theorem transCoeff_zero_succ_succ (μ : ℂ) (m : ℕ) :
    transCoeff μ 0 (m + 2) =
      2 * μ * (2 * ((m + 2 : ℕ) : ℂ) - 3) * transCoeff μ 0 (m + 1) +
        ∑ l ∈ Finset.Ico 1 (m + 2), transCoeff μ 0 l * transCoeff μ 0 (m + 2 - l) := by
  rw [transCoeff]; congr 1
  simp_rw [show ∀ l : Fin (m + 1), m + 1 - (l : ℕ) = m + 2 - ((l : ℕ) + 1) from fun _ ↦ by omega]
  exact sum_fin_add_one_eq_Ico (fun l ↦ transCoeff μ 0 l * transCoeff μ 0 (m + 2 - l)) (m + 1)

/-- Normalization value $a_0^{(1)} = 1$. -/
@[simp] theorem transCoeff_one_zero (μ : ℂ) : transCoeff μ 1 0 = 1 := by simp [transCoeff]

/-- First-exponential recurrence for $a_{m+1}^{(1)}$. -/
theorem transCoeff_one_succ (μ : ℂ) (m : ℕ) :
    transCoeff μ 1 (m + 1) =
      -(∑ r ∈ Finset.Ico 1 (m + 2), transCoeff μ 0 (r + 1) * transCoeff μ 1 (m + 1 - r)) /
        (2 * ((m + 1 : ℕ) : ℂ) * μ) := by
  rw [transCoeff]; congr 2
  simp_rw [show ∀ r : Fin (m + 1), (r : ℕ) + 2 = ((r : ℕ) + 1) + 1 from fun _ ↦ rfl,
    show ∀ r : Fin (m + 1), m - (r : ℕ) = m + 1 - ((r : ℕ) + 1) from fun _ ↦ by omega]
  exact sum_fin_add_one_eq_Ico
    (fun r ↦ transCoeff μ 0 (r + 1) * transCoeff μ 1 (m + 1 - r)) (m + 1)

/-- Higher-exponential recurrence for $a_m^{(n+2)}$. -/
theorem transCoeff_ge_two (μ : ℂ) (n m : ℕ) :
    ((n + 1 : ℕ) : ℂ) / 2 * transCoeff μ (n + 2) m =
      -(if m = 0 then 0 else
          (((n + 2 : ℕ) : ℂ) * Complex.I / 2 + μ * (2 * (m : ℂ) + ((n + 2 : ℕ) : ℂ) - 3)) *
            transCoeff μ (n + 2) (m - 1)) -
        (1 / 2 : ℂ) *
          ((∑ l ∈ Finset.Ico 1 (m + 1), transCoeff μ 0 l * transCoeff μ (n + 2) (m - l)) +
            (∑ j ∈ Finset.Ico 1 (n + 2), ∑ l ∈ Finset.range (m + 1),
              transCoeff μ j l * transCoeff μ (n + 2 - j) (m - l)) +
            ∑ l ∈ Finset.range m, transCoeff μ (n + 2) l * transCoeff μ 0 (m - l)) := by
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [transCoeff]; dsimp
  simp_rw [show ∀ j : Fin (n + 1), n + 1 - (j : ℕ) = n + 2 - ((j : ℕ) + 1) from fun _ ↦ by omega]
  rw [sum_fin_add_one_eq_Ico (fun l ↦ transCoeff μ 0 l * transCoeff μ (n + 2) (m - l)) m,
    sum_fin_add_one_eq_Ico (fun j ↦ ∑ l ∈ Finset.range (m + 1),
      transCoeff μ j l * transCoeff μ (n + 2 - j) (m - l)) (n + 1),
    Fin.sum_univ_eq_sum_range (fun l ↦ transCoeff μ (n + 2) l * transCoeff μ 0 (m - l)) m,
    show ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 by push_cast; ring]
  field_simp [hn1]

private def transDerivCoeff (μ : ℂ) (n k : ℕ) : ℂ :=
  ((n : ℂ) - 1) / 2 * transCoeff μ n k + if k = 0 then 0
  else ((n : ℂ) * Complex.I / 2 + μ * (2 * (k : ℂ) + (n : ℂ) - 3)) * transCoeff μ n (k - 1)

private lemma transCoeff_riccati_coeff_eq {μ : ℂ} (hμ : μ ≠ 0) (n k : ℕ) :
    transDerivCoeff μ n k + (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1),
      ∑ l ∈ Finset.range (k + 1), transCoeff μ j l * transCoeff μ (n - j) (k - l) =
      if n = 0 ∧ k = 1 then Complex.I / 4 else 0 := by
  rcases n with _ | _ | n
  · rcases k with _ | _ | k
    · simp [transDerivCoeff]
    · simp [transDerivCoeff, Finset.sum_range_succ]; ring
    · rw [transDerivCoeff, Nat.cast_zero, zero_sub, ite_eq_right_iff.mpr (by simp),
        ite_eq_right_iff.mpr (by simp), Nat.add_one_sub_one, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, show ∑ l ∈ Finset.range (k + 3),
          transCoeff μ 0 l * transCoeff μ 0 (k + 2 - l) = ∑ l ∈ Finset.Ico 1 (k + 2),
          transCoeff μ 0 l * transCoeff μ 0 (k + 2 - l) by
          rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega)]; simp,
        transCoeff_zero_succ_succ μ k]; push_cast; ring
  · rcases k with _ | k
    · simp [transDerivCoeff, Finset.sum_range_succ]
    · have hdouble : ∑ j ∈ Finset.range 2, ∑ l ∈ Finset.range (k + 2),
          transCoeff μ j l * transCoeff μ (1 - j) (k + 1 - l) =
          2 * ∑ l ∈ Finset.range (k + 2), transCoeff μ 0 l * transCoeff μ 1 (k + 1 - l) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
          ← Finset.sum_range_reflect (fun l ↦ transCoeff μ 1 l * transCoeff μ 0 (k + 1 - l))
            (k + 2), show (∑ x ∈ Finset.range (k + 2),
              transCoeff μ 1 (k + 2 - 1 - x) * transCoeff μ 0 (k + 1 - (k + 2 - 1 - x))) =
              ∑ l ∈ Finset.range (k + 2), transCoeff μ 0 l * transCoeff μ 1 (k + 1 - l) from
            Finset.sum_congr rfl fun l hl ↦ by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              rw [show k + 2 - 1 - l = k + 1 - l by omega,
                show k + 1 - (k + 1 - l) = l by omega]; ring]; ring
      rw [transDerivCoeff, Nat.cast_one, sub_self, zero_div, zero_mul, zero_add,
        ite_eq_right_iff.mpr (by simp), ite_eq_right_iff.mpr (by simp),
        Nat.add_one_sub_one, hdouble]
      rcases k with _ | m
      · simp [Finset.sum_range_succ]; ring
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.sub_zero, Nat.add_one_sub_one, transCoeff_zero_zero,
          zero_mul, add_zero, transCoeff_zero_one,
          show ∀ r : ℕ, m + 2 - (r + 1 + 1) = m - r from fun _ ↦ by omega]
        have hmul : 2 * ((m + 1 : ℕ) : ℂ) * μ * transCoeff μ 1 (m + 1) =
            -(∑ r ∈ Finset.range (m + 1), transCoeff μ 0 (r + 2) * transCoeff μ 1 (m - r)) := by
          rw [transCoeff, Fin.sum_univ_eq_sum_range
            (fun r ↦ transCoeff μ 0 (r + 2) * transCoeff μ 1 (m - r)) (m + 1)]
          field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m), hμ]
        rw [show ((m + 2 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 by push_cast; ring]
        linear_combination hmul
  · have hsplit_j : ∑ j ∈ Finset.range (n + 3), ∑ l ∈ Finset.range (k + 1),
        transCoeff μ j l * transCoeff μ (n + 2 - j) (k - l) =
        (∑ l ∈ Finset.Ico 1 (k + 1), transCoeff μ 0 l * transCoeff μ (n + 2) (k - l)) +
          (∑ j ∈ Finset.Ico 1 (n + 2), ∑ l ∈ Finset.range (k + 1),
            transCoeff μ j l * transCoeff μ (n + 2 - j) (k - l)) +
          ∑ l ∈ Finset.range k, transCoeff μ (n + 2) l * transCoeff μ 0 (k - l) := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega),
        Finset.sum_range_eq_add_Ico (fun l ↦ transCoeff μ 0 l * transCoeff μ (n + 2 - 0) (k - l))
          (by omega), Finset.sum_range_succ (fun l ↦ transCoeff μ (n + 2) l *
          transCoeff μ (n + 2 - (n + 2)) (k - l))]; simp [add_assoc]
    have hrhs : (if n + 2 = 0 ∧ k = 1 then Complex.I / 4 else (0 : ℂ)) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.succ_ne_zero _)
    rw [transDerivCoeff, hrhs, hsplit_j,
      show (((n + 2 : ℕ) : ℂ) - 1) / 2 = ((n + 1 : ℕ) : ℂ) / 2 by push_cast; ring,
      transCoeff_ge_two μ n k]
    by_cases hk : k = 0; · subst hk; simp
    · simp only [hk, ↓reduceIte]; ring

/-- Closed-form value $a_2^{(0)} = -\frac{1}{4} - \mathrm{i}\mu$. -/
theorem transCoeff_zero_two (μ : ℂ) : transCoeff μ 0 2 = -(1 / 4 : ℂ) - Complex.I * μ := by
  rw [transCoeff_zero_succ_succ μ 0, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    transCoeff_zero_one]; norm_num; ring_nf; simp [Complex.I_sq]; ring
/-- Closed-form value
$a_3^{(0)} = \frac{\mathrm{i}}{4} - \frac{5\mu}{2} - 6\mathrm{i}\mu^2$. -/
theorem transCoeff_zero_three (μ : ℂ) :
    transCoeff μ 0 3 = Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2 := by
  rw [transCoeff_zero_succ_succ μ 1, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide), transCoeff_zero_one, transCoeff_zero_two]
  norm_num; ring_nf; simp [Complex.I_sq]; ring
/-- Closed-form value $a_1^{(1)} = \frac{\mathrm{i}}{2} + \frac{1}{8\mu}$ for $\mu \neq 0$. -/
theorem transCoeff_one_one {μ : ℂ} (hμ : μ ≠ 0) :
    transCoeff μ 1 1 = Complex.I / 2 + 1 / (8 * μ) := by
  rw [transCoeff_one_succ μ 0, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    transCoeff_zero_two, transCoeff_one_zero]; field_simp [hμ]; ring
/-- Closed-form value $a_2^{(1)}$ for $\mu \neq 0$. -/
theorem transCoeff_one_two {μ : ℂ} (hμ : μ ≠ 0) :
    transCoeff μ 1 2 = 3 * Complex.I * μ / 2 + 1 / 2 + 1 / (128 * μ ^ 2) := by
  rw [transCoeff_one_succ μ 1, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide), transCoeff_zero_two, transCoeff_zero_three,
    transCoeff_one_zero, transCoeff_one_one hμ]
  field_simp [hμ]; ring_nf; simp [Complex.I_sq]; ring
private lemma transCoeff_zero_four (μ : ℂ) : transCoeff μ 0 4 =
    -60 * Complex.I * μ ^ 3 - 32 * μ ^ 2 + 11 * Complex.I * μ / 2 + 5 / 16 := by
  rw [transCoeff_zero_succ_succ μ 2, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), transCoeff_zero_one,
    transCoeff_zero_two, transCoeff_zero_three]; norm_num; ring_nf; simp [Complex.I_sq]; ring
/-- Closed-form value $a_3^{(1)}$ for $\mu \neq 0$. -/
theorem transCoeff_one_three {μ : ℂ} (hμ : μ ≠ 0) :
    transCoeff μ 1 3 = 10 * Complex.I * μ ^ 2 + 55 * μ / 12 - 7 * Complex.I / 16 +
      1 / (24 * μ) - Complex.I / (256 * μ ^ 2) + 1 / (3072 * μ ^ 3) := by
  rw [transCoeff_one_succ μ 2, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), transCoeff_zero_two,
    transCoeff_zero_three, transCoeff_zero_four, transCoeff_one_zero,
    transCoeff_one_one hμ, transCoeff_one_two hμ]
  field_simp [hμ]; ring_nf; simp [Complex.I_sq]; ring
/-- Closed-form value $a_0^{(2)} = -1$. -/
@[simp] theorem transCoeff_two_zero (μ : ℂ) : transCoeff μ 2 0 = -1 := by
  have h := transCoeff_ge_two μ 0 0
  rw [show Finset.Ico 1 1 = ∅ by decide, show Finset.Ico 1 2 = {1} by decide] at h
  simp only [↓reduceIte, Finset.sum_empty, Finset.sum_singleton, Finset.range_zero, add_zero] at h
  norm_num at h; linear_combination 2 * h
/-- Closed-form value $a_1^{(2)} = 2\mu - \frac{1}{4\mu}$ for $\mu \neq 0$. -/
theorem transCoeff_two_one {μ : ℂ} (hμ : μ ≠ 0) : transCoeff μ 2 1 = 2 * μ - 1 / (4 * μ) := by
  have h := transCoeff_ge_two μ 0 1; rw [show Finset.Ico 1 2 = {1} by decide] at h; norm_num at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_self,
    transCoeff_one_zero, transCoeff_one_one hμ] at h
  rw [show transCoeff μ 2 1 = 2 * ((1 / 2 : ℂ) * transCoeff μ 2 1) by ring, h]
  field_simp [hμ]; ring
/-- Closed-form value $a_2^{(2)}$ for $\mu \neq 0$. -/
theorem transCoeff_two_two {μ : ℂ} (hμ : μ ≠ 0) :
    transCoeff μ 2 2 =
      -12 * μ ^ 2 - 7 * Complex.I * μ + 1 / 4 + Complex.I / (8 * μ) - 1 / (32 * μ ^ 2) := by
  have h := transCoeff_ge_two μ 0 2
  rw [show Finset.Ico 1 2 = {1} by decide, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h; simp only [transCoeff_zero_two, transCoeff_two_one hμ, transCoeff_one_one hμ,
    transCoeff_one_two hμ] at h
  rw [show transCoeff μ 2 2 = 2 * ((1 / 2 : ℂ) * transCoeff μ 2 2) by ring, h]
  field_simp [hμ]; ring_nf; simp [Complex.I_sq]

/-- Truncated double transseries partial sum. -/
def transDoublePartialSum (σ μ : ℂ) (N M : ℕ) (ξ : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), transTau σ μ ξ ^ n *
    ∑ m ∈ Finset.range (M + 1), transCoeff μ n m * ξ ^ (1 - 2 * (m : ℤ))
/-- Defining formula for `transDoublePartialSum`. -/
theorem transDoublePartialSum_def (σ μ : ℂ) (N M : ℕ) : transDoublePartialSum σ μ N M =
    fun ξ : ℂ ↦ ∑ n ∈ Finset.range (N + 1), transTau σ μ ξ ^ n *
      ∑ m ∈ Finset.range (M + 1), transCoeff μ n m * ξ ^ (1 - 2 * (m : ℤ)) := by rfl
/-- Pointwise evaluation of `transDoublePartialSum`. -/
@[simp, grind =] theorem transDoublePartialSum_apply (σ μ : ℂ) (N M : ℕ) (ξ : ℂ) :
    transDoublePartialSum σ μ N M ξ = ∑ n ∈ Finset.range (N + 1), transTau σ μ ξ ^ n *
      ∑ m ∈ Finset.range (M + 1), transCoeff μ n m * ξ ^ (1 - 2 * (m : ℤ)) := by rfl

/-- Chain-rule derivative of `transTau` on `Complex.slitPlane` for $\mu \neq 0$. -/
theorem hasDerivAt_transTau (σ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (transTau σ μ)
      (-transTau σ μ ξ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ)) ξ := by
  have hξ_ne := Complex.slitPlane_ne_zero hξ
  have harg : HasDerivAt (fun z : ℂ ↦ -z ^ 2 / (4 * μ)) (-ξ / (2 * μ)) ξ :=
    (((hasDerivAt_pow 2 ξ).neg).div_const (4 * μ)).congr_deriv (by field_simp [hμ]; ring)
  refine ((((Complex.hasStrictDerivAt_cpow_const (c := -(1 : ℂ) - Complex.I / (2 * μ))
    hξ).hasDerivAt).const_mul σ).mul harg.cexp).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hξ_ne, Complex.cpow_one, transTau_apply]; field_simp [hμ, hξ_ne]; ring

private def transPoly (μ : ℂ) (n M : ℕ) (ξ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), transCoeff μ n m * ξ ^ (1 - 2 * (m : ℤ))

private lemma hasDerivAt_transDoublePartialSum_aux (σ : ℂ) (N M : ℕ) {μ ξ : ℂ} (hμ : μ ≠ 0)
    (hξ : ξ ∈ Complex.slitPlane) : HasDerivAt (transDoublePartialSum σ μ N M)
      (∑ n ∈ Finset.range (N + 1), transTau σ μ ξ ^ n *
        (-(n : ℂ) * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) * transPoly μ n M ξ +
          ∑ m ∈ Finset.range (M + 1),
            transCoeff μ n m * ((1 - 2 * (m : ℤ) : ℂ) * ξ ^ (-2 * (m : ℤ))))) ξ := by
  have hξ_ne := Complex.slitPlane_ne_zero hξ; have hτ := hasDerivAt_transTau σ hμ hξ
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hs := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.range (M + 1)) ↦
    (hasDerivAt_zpow (1 - 2 * (m : ℤ)) ξ (Or.inl hξ_ne)).const_mul (transCoeff μ n m)
  have hP : HasDerivAt (transPoly μ n M) (∑ m ∈ Finset.range (M + 1),
      transCoeff μ n m * ((1 - 2 * (m : ℤ) : ℂ) * ξ ^ (-2 * (m : ℤ)))) ξ :=
    (hs : HasDerivAt (transPoly μ n M) _ ξ).congr_deriv (Finset.sum_congr rfl fun m _ ↦ by
      simp only [show (1 - 2 * (m : ℤ) - 1) = -2 * (m : ℤ) by ring]; push_cast; ring)
  refine ((hτ.pow n).mul hP).congr_deriv ?_
  rcases n with _ | k; · simp
  · simp only [Nat.add_one_sub_one, pow_succ, Pi.pow_apply]; ring

private lemma transPoly_lin_eq {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) (n M : ℕ) :
    μ * (-(n : ℂ) * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) * transPoly μ n M ξ +
        ∑ m ∈ Finset.range (M + 1),
          transCoeff μ n m * ((1 - 2 * (m : ℤ) : ℂ) * ξ ^ (-2 * (m : ℤ)))) +
      (1 / 2 : ℂ) * ξ * transPoly μ n M ξ =
    -(∑ k ∈ Finset.range (M + 1), transDerivCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) -
      ((n : ℂ) * Complex.I / 2 + μ * (2 * (M : ℂ) + (n : ℂ) - 1)) *
        transCoeff μ n M * ξ ^ (-2 * (M : ℤ)) := by
  let g : ℕ → ℂ := fun m ↦ ((n : ℂ) * Complex.I / 2 + μ * (2 * (m : ℂ) + (n : ℂ) - 1)) *
    transCoeff μ n m * ξ ^ (-2 * (m : ℤ))
  have hP1 : ξ * transPoly μ n M ξ = ∑ m ∈ Finset.range (M + 1),
      transCoeff μ n m * ξ ^ (2 - 2 * (m : ℤ)) := by
    rw [transPoly, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_left_comm, ← zpow_one_add₀ hξ]; congr 2; ring
  have hP2 : transPoly μ n M ξ / ξ = ∑ m ∈ Finset.range (M + 1),
      transCoeff μ n m * ξ ^ (-2 * (m : ℤ)) := by
    rw [transPoly, Finset.sum_div]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_div_assoc, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hξ]; congr 2; ring
  have hcalc : μ * (-(n : ℂ) * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
        transPoly μ n M ξ) + (1 / 2 : ℂ) * ξ * transPoly μ n M ξ =
      (-((n : ℂ) - 1) / 2) * (ξ * transPoly μ n M ξ) -
        (n : ℂ) * (μ + Complex.I / 2) * (transPoly μ n M ξ / ξ) := by field_simp [hμ, hξ]; ring
  have htd : (∑ k ∈ Finset.range (M + 1), transDerivCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) =
      (∑ k ∈ Finset.range (M + 1), ((n : ℂ) - 1) / 2 * transCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) +
        ∑ k ∈ Finset.range M, g k := by
    rw [show (∑ k ∈ Finset.range (M + 1), transDerivCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) =
        (∑ k ∈ Finset.range (M + 1), ((n : ℂ) - 1) / 2 * transCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) +
        ∑ k ∈ Finset.range (M + 1), (if k = 0 then 0 else ((n : ℂ) * Complex.I / 2 +
          μ * (2 * (k : ℂ) + (n : ℂ) - 3)) * transCoeff μ n (k - 1)) * ξ ^ (2 - 2 * (k : ℤ)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [transDerivCoeff, add_mul]]
    congr 1; rw [Finset.sum_range_succ']; simp only [↓reduceIte, zero_mul, add_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [show ξ ^ (2 - 2 * ((k : ℤ) + 1)) = ξ ^ (-2 * (k : ℤ)) by ring]
    push_cast; ring
  have hsub : (∑ m ∈ Finset.range (M + 1), ((n : ℂ) * (μ + Complex.I / 2) *
      (transCoeff μ n m * ξ ^ (-2 * (m : ℤ))) -
      μ * (transCoeff μ n m * ((1 - 2 * (m : ℤ) : ℂ) * ξ ^ (-2 * (m : ℤ)))))) =
      ∑ m ∈ Finset.range (M + 1), g m :=
    Finset.sum_congr rfl fun m _ ↦ by dsimp [g]; push_cast; ring
  have hneg : (∑ i ∈ Finset.range (M + 1), -((n : ℂ) - 1) / 2 *
      (transCoeff μ n i * ξ ^ (2 - 2 * (i : ℤ)))) =
      -(∑ k ∈ Finset.range (M + 1),
        ((n : ℂ) - 1) / 2 * transCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mul_add, Finset.mul_sum, add_right_comm, hcalc, hP1, hP2, Finset.mul_sum, Finset.mul_sum,
    show ∀ a b c : ℂ, a - b + c = a - (b - c) from fun _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib, hsub, hneg, Finset.sum_range_succ g M, htd]; dsimp [g]; ring

private lemma transPoly_prod_split {ξ : ℂ} (hξ : ξ ≠ 0) (μ : ℂ) (j r M : ℕ) :
    transPoly μ j M ξ * transPoly μ r M ξ =
      (∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (k + 1),
        transCoeff μ j l * transCoeff μ r (k - l) * ξ ^ (2 - 2 * (k : ℤ))) +
      ∑ l ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1), if M < l + s then
        transCoeff μ j l * transCoeff μ r s * ξ ^ (2 - 2 * ((l + s : ℕ) : ℤ)) else 0 := by
  have hp : ∀ l s : ℕ, (transCoeff μ j l * ξ ^ (1 - 2 * (l : ℤ))) *
      (transCoeff μ r s * ξ ^ (1 - 2 * (s : ℤ))) =
      transCoeff μ j l * transCoeff μ r s * ξ ^ (2 - 2 * ((l + s : ℕ) : ℤ)) := fun l s ↦ by
    rw [mul_mul_mul_comm, ← zpow_add₀ hξ]; congr 2; push_cast; ring
  rw [transPoly, transPoly, Finset.sum_mul_sum, sq_sum_split_le M]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [hp, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))])
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      split_ifs <;> [exact hp l s; rfl])

private lemma transCoeff_riccati_sum_zero {μ : ℂ} (ξ : ℂ) (hμ : μ ≠ 0) (n M : ℕ) :
    -(∑ k ∈ Finset.range (M + 1), transDerivCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) -
      (1 / 2 : ℂ) * ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (k + 1),
          transCoeff μ j l * transCoeff μ (n - j) (k - l) * ξ ^ (2 - 2 * (k : ℤ)) +
      ∑ k ∈ Finset.range (M + 1),
        (if n = 0 ∧ k = 1 then Complex.I / 4 else 0) * ξ ^ (2 - 2 * (k : ℤ)) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h := congrArg (· * ξ ^ (2 - 2 * (k : ℤ)))
    (show transDerivCoeff μ n k + (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (k + 1), transCoeff μ j l * transCoeff μ (n - j) (k - l) -
      (if n = 0 ∧ k = 1 then Complex.I / 4 else 0) = 0 by
        rw [transCoeff_riccati_coeff_eq hμ n k]; ring)
  rw [sub_mul, add_mul, mul_assoc] at h; simp_rw [Finset.sum_mul] at h; linear_combination -h

/-- **Exact Riccati residual identity for `transDoublePartialSum`**: for $N \ge 0$, $M \ge 1$,
$\mu \neq 0$, and $\xi \in \mathbb{C} \setminus (-\infty, 0]$, all coefficients at orders
$\tau^n \xi^{2 - 2k}$ ($0 \le n \le N$, $0 \le k \le M$) cancel identically. -/
theorem riccatiResidual_transDoublePartialSum_eq (σ : ℂ) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ∈ Complex.slitPlane) :
    μ * deriv (transDoublePartialSum σ μ N M) ξ +
        (1 / 2 : ℂ) * ξ * transDoublePartialSum σ μ N M ξ -
        (1 / 2 : ℂ) * transDoublePartialSum σ μ N M ξ ^ 2 + Complex.I / 4 =
      (∑ n ∈ Finset.range (N + 1), transTau σ μ ξ ^ n *
        (-((n : ℂ) * Complex.I / 2 + μ * (2 * (M : ℂ) + (n : ℂ) - 1)) *
          transCoeff μ n M * ξ ^ (-2 * (M : ℤ)) -
        (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (M + 1),
          ∑ r ∈ Finset.range (M + 1),
            if M < l + r then
              transCoeff μ j l * transCoeff μ (n - j) r * ξ ^ (2 - 2 * ((l + r : ℕ) : ℤ))
            else 0)) -
      (1 / 2 : ℂ) * ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        if N < j + r then
          transTau σ μ ξ ^ (j + r) *
            ((∑ l ∈ Finset.range (M + 1), transCoeff μ j l * ξ ^ (1 - 2 * (l : ℤ))) *
              (∑ r' ∈ Finset.range (M + 1), transCoeff μ r r' * ξ ^ (1 - 2 * (r' : ℤ))))
        else 0 := by
  have hξ_ne := Complex.slitPlane_ne_zero hξ; set τ : ℂ := transTau σ μ ξ
  have hτ_mul : ∀ j r : ℕ, (τ ^ j * transPoly μ j M ξ) * (τ ^ r * transPoly μ r M ξ) =
      τ ^ (j + r) * (transPoly μ j M ξ * transPoly μ r M ξ) := fun _ _ ↦ by
    rw [mul_mul_mul_comm, ← pow_add]
  have hlin : μ * deriv (transDoublePartialSum σ μ N M) ξ +
        (1 / 2 : ℂ) * ξ * transDoublePartialSum σ μ N M ξ = ∑ n ∈ Finset.range (N + 1), τ ^ n *
        (-(∑ k ∈ Finset.range (M + 1), transDerivCoeff μ n k * ξ ^ (2 - 2 * (k : ℤ))) -
          ((n : ℂ) * Complex.I / 2 + μ * (2 * (M : ℂ) + (n : ℂ) - 1)) *
            transCoeff μ n M * ξ ^ (-2 * (M : ℤ))) := by
    rw [(hasDerivAt_transDoublePartialSum_aux σ N M hμ hξ).deriv, transDoublePartialSum_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change μ * (τ ^ n * _) + (1 / 2 : ℂ) * ξ * (τ ^ n * transPoly μ n M ξ) = _
    rw [← transPoly_lin_eq hμ hξ_ne n M]; ring
  have hprod : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
        (τ ^ j * transPoly μ j M ξ) * (τ ^ (n - j) * transPoly μ (n - j) M ξ)) =
      τ ^ n * ((∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (k + 1),
          transCoeff μ j l * transCoeff μ (n - j) (k - l) * ξ ^ (2 - 2 * (k : ℤ))) +
        ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
          if M < l + s then
            transCoeff μ j l * transCoeff μ (n - j) s * ξ ^ (2 - 2 * ((l + s : ℕ) : ℤ))
          else 0) := fun n ↦ by
    rw [show (∑ j ∈ Finset.range (n + 1), (τ ^ j * transPoly μ j M ξ) *
        (τ ^ (n - j) * transPoly μ (n - j) M ξ)) =
        τ ^ n * ∑ j ∈ Finset.range (n + 1), transPoly μ j M ξ * transPoly μ (n - j) M ξ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hτ_mul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]
    congr 1; simp_rw [transPoly_prod_split hξ_ne, Finset.sum_add_distrib]; congr 1
    exact Finset.sum_comm
  have hI : Complex.I / 4 = ∑ n ∈ Finset.range (N + 1), τ ^ n * ∑ k ∈ Finset.range (M + 1),
      (if n = 0 ∧ k = 1 then Complex.I / 4 else 0) * ξ ^ (2 - 2 * (k : ℤ)) := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add, pow_zero,
      one_mul, Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
  rw [hlin, show transDoublePartialSum σ μ N M ξ = ∑ n ∈ Finset.range (N + 1),
      τ ^ n * transPoly μ n M ξ from rfl, sq, Finset.sum_mul_sum, sq_sum_split_le N,
    Finset.sum_congr rfl fun n _ ↦ hprod n,
    show (∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        if N < j + r then (τ ^ j * transPoly μ j M ξ) * (τ ^ r * transPoly μ r M ξ) else 0) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N + 1),
        if N < j + r then τ ^ (j + r) * (transPoly μ j M ξ * transPoly μ r M ξ) else 0 from
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        split_ifs <;> [exact hτ_mul j r; rfl]]
  conv_lhs => arg 2; rw [hI]
  rw [mul_add, sub_add_eq_sub_sub,
    show ∀ a b c d : ℂ, a - b - c + d = (a - b + d) - c from fun _ _ _ _ ↦ by ring]
  congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have htn := congrArg (τ ^ n * ·) (transCoeff_riccati_sum_zero ξ hμ n M)
  rw [mul_zero] at htn; linear_combination htn

private def dblTail (μ : ℂ) (n : ℕ) (ξ : ℂ) : ℂ :=
  -((n : ℂ) * Complex.I / 2 + μ * (2 * (3 : ℂ) + (n : ℂ) - 1)) *
      transCoeff μ n 3 * ξ ^ (-2 * (3 : ℤ)) -
    (1 / 2 : ℂ) * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range 4, ∑ r ∈ Finset.range 4,
      if 3 < l + r then
        transCoeff μ j l * transCoeff μ (n - j) r * ξ ^ (2 - 2 * ((l + r : ℕ) : ℤ)) else 0
private def dblTailBd (μ : ℂ) (n : ℕ) : ℝ :=
  ‖((n : ℂ) * Complex.I / 2 + μ * (2 * (3 : ℂ) + (n : ℂ) - 1)) * transCoeff μ n 3‖ +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range 4, ∑ r ∈ Finset.range 4,
      if 3 < l + r then ‖transCoeff μ j l * transCoeff μ (n - j) r‖ else 0

private lemma norm_dblTail_le {μ ξ : ℂ} (hξ1 : 1 ≤ ‖ξ‖) (n : ℕ) :
    ‖dblTail μ n ξ‖ ≤ dblTailBd μ n * ‖ξ‖ ^ (-6 : ℤ) := by
  rw [dblTail, dblTailBd, add_mul]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [show -((n : ℂ) * Complex.I / 2 + μ * (2 * (3 : ℂ) + (n : ℂ) - 1)) * transCoeff μ n 3 *
        ξ ^ (-2 * (3 : ℤ)) = -(((n : ℂ) * Complex.I / 2 + μ * (2 * (3 : ℂ) + (n : ℂ) - 1)) *
        transCoeff μ n 3) * ξ ^ (-6 : ℤ) by ring, norm_mul, norm_neg, norm_zpow]
  · rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); simp_rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)))
    split_ifs with hlr
    · rw [norm_mul, norm_zpow]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hξ1 (by omega)) (norm_nonneg _)
    · simp

/-- Explicit asymptotic Riccati residual bound for `transDoublePartialSum σ μ 2 3` (`n ≤ 2`,
`m ≤ 3`) when `‖ξ‖ ≥ 1` and `‖τ‖ ≤ C`. -/
theorem norm_riccatiResidual_transDoublePartialSum_two_three_le {μ : ℂ} (hμ : μ ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ C₀ C₁ C₂ C₃ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ (σ ξ : ℂ), ξ ∈ Complex.slitPlane → 1 ≤ ‖ξ‖ → ‖transTau σ μ ξ‖ ≤ C →
        ‖μ * deriv (transDoublePartialSum σ μ 2 3) ξ +
            (1 / 2 : ℂ) * ξ * transDoublePartialSum σ μ 2 3 ξ -
            (1 / 2 : ℂ) * transDoublePartialSum σ μ 2 3 ξ ^ 2 + Complex.I / 4‖ ≤
          C₀ * ‖ξ‖ ^ (-6 : ℤ) + C₁ * ‖transTau σ μ ξ‖ * ‖ξ‖ ^ (-4 : ℤ) +
            C₂ * ‖transTau σ μ ξ‖ ^ 2 * ‖ξ‖ ^ (-4 : ℤ) +
            C₃ * ‖transTau σ μ ξ‖ ^ 3 * ‖ξ‖ ^ (2 : ℤ) := by
  let polyBd : ℕ → ℝ := fun n ↦ ∑ m ∈ Finset.range 4, ‖transCoeff μ n m‖
  let C₃ : ℝ := (1 / 2 : ℝ) * ∑ j ∈ Finset.range 3, ∑ r ∈ Finset.range 3,
    if 2 < j + r then (C + 1) * (polyBd j * polyBd r) else 0
  have htnn : ∀ n, 0 ≤ dblTailBd μ n := fun _ ↦ add_nonneg (norm_nonneg _) (mul_nonneg
    (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
  have hpnn : ∀ n, 0 ≤ polyBd n := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC₃ : 0 ≤ C₃ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun r _ ↦ by
      split_ifs <;> [exact mul_nonneg (by linarith) (mul_nonneg (hpnn j) (hpnn r)); exact le_rfl])
  refine ⟨dblTailBd μ 0, dblTailBd μ 1, dblTailBd μ 2, C₃, htnn 0, htnn 1, htnn 2, hC₃,
    fun σ ξ hξ hξ1 hτC ↦ ?_⟩
  rw [riccatiResidual_transDoublePartialSum_eq σ 2 (by norm_num) hμ hξ]; set τ := transTau σ μ ξ
  have hp_norm : ∀ j, ‖transPoly μ j 3 ξ‖ ≤ polyBd j * ‖ξ‖ := fun j ↦ by
    dsimp [polyBd, transPoly]; rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_mul, norm_zpow]; simpa using mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ hξ1 (by linarith [Int.natCast_nonneg l] : (1 - 2 * (l : ℤ) : ℤ) ≤ 1))
      (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hb : ∀ n, ‖τ ^ n * dblTail μ n ξ‖ ≤ dblTailBd μ n * ‖τ‖ ^ n * ‖ξ‖ ^ (-6 : ℤ) := fun n ↦ by
      rw [norm_mul, norm_pow]; exact (mul_le_mul_of_nonneg_left
        (norm_dblTail_le (μ := μ) hξ1 n) (by positivity)).trans_eq (by ring)
    have h64 : ‖ξ‖ ^ (-6 : ℤ) ≤ ‖ξ‖ ^ (-4 : ℤ) := zpow_le_zpow_right₀ hξ1 (by norm_num)
    have h0 : ‖τ ^ 0 * dblTail μ 0 ξ‖ ≤ dblTailBd μ 0 * ‖ξ‖ ^ (-6 : ℤ) := by simpa using hb 0
    have h1 : ‖τ ^ 1 * dblTail μ 1 ξ‖ ≤ dblTailBd μ 1 * ‖τ‖ * ‖ξ‖ ^ (-4 : ℤ) :=
      (hb 1).trans (by have := htnn 1; simp only [pow_one]; gcongr)
    have h2 : ‖τ ^ 2 * dblTail μ 2 ξ‖ ≤ dblTailBd μ 2 * ‖τ‖ ^ 2 * ‖ξ‖ ^ (-4 : ℤ) :=
      (hb 2).trans (by have := htnn 2; gcongr)
    rw [show (∑ n ∈ Finset.range (2 + 1), τ ^ n * _) = ∑ n ∈ Finset.range 3, τ ^ n * dblTail μ n ξ
      from Finset.sum_congr rfl fun n _ ↦ by simp [dblTail]]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; linarith
  · have hξ2 : ‖ξ‖ ^ (2 : ℤ) = ‖ξ‖ ^ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hterm : ∀ j ∈ Finset.range 3, ∀ r ∈ Finset.range 3,
        ‖if 2 < j + r then τ ^ (j + r) * (transPoly μ j 3 ξ * transPoly μ r 3 ξ) else 0‖ ≤
        (if 2 < j + r then (C + 1) * (polyBd j * polyBd r) else 0) * (‖τ‖ ^ 3 * ‖ξ‖ ^ (2 : ℤ)) :=
      fun j hj r hr ↦ by
        have hj2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hr2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        split_ifs with hjr
        · have hextra : ‖τ‖ ^ (j + r - 3) ≤ C + 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j + r - 3 ≤ 1) with h0 | h1
            · rw [h0, pow_zero]; linarith
            · rw [h1, pow_one]; linarith
          have hpjr : (polyBd j * ‖ξ‖) * (polyBd r * ‖ξ‖) =
              (polyBd j * polyBd r) * ‖ξ‖ ^ (2 : ℤ) := by rw [hξ2]; ring
          have hpr := (mul_le_mul (hp_norm j) (hp_norm r)
            (norm_nonneg _) (by positivity)).trans_eq hpjr
          rw [norm_mul, norm_mul, norm_pow, show ‖τ‖ ^ (j + r) = ‖τ‖ ^ 3 * ‖τ‖ ^ (j + r - 3) by
            rw [← pow_add, show 3 + (j + r - 3) = j + r by omega]]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hextra (by positivity))
            hpr (by positivity) (by positivity)).trans_eq (by ring)
        · simp
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    simp only [show (2 + 1 : ℕ) = 3 by rfl, show (3 + 1 : ℕ) = 4 by rfl]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ hterm j hj r hr)))
        (by norm_num)).trans_eq (by dsimp [C₃]; simp_rw [← Finset.sum_mul]; ring)

end TransseriesCoefficients

/-! ### 3. Transasymptotic resummation (`\eqref{eq.dAmdx}`–`\eqref{eq.Fs}`) -/

section TransasymptoticResummation

/-- Transasymptotic chain rule for differentiation via `transTau`. -/
theorem hasDerivAt_comp_transTau (A : ℂ → ℂ) (σ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0)
    (hξ : ξ ∈ Complex.slitPlane) (hA : DifferentiableAt ℂ A (transTau σ μ ξ)) :
    HasDerivAt (fun z : ℂ ↦ A (transTau σ μ z))
      (-transTau σ μ ξ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
        deriv A (transTau σ μ ξ)) ξ :=
  (hA.hasDerivAt.comp ξ (hasDerivAt_transTau σ hμ hξ)).congr_deriv (by ring)

/-- One-parameter family $A_0(\tau) = \tau / (k + \tau)$ of leading resummation solutions. -/
def resumA0Param (k τ : ℂ) : ℂ := τ / (k + τ)
/-- Defining formula for `resumA0Param`. -/
theorem resumA0Param_def (k : ℂ) : resumA0Param k = fun τ : ℂ ↦ τ / (k + τ) := by rfl
/-- Pointwise evaluation of `resumA0Param`. -/
@[simp, grind =] theorem resumA0Param_apply (k τ : ℂ) : resumA0Param k τ = τ / (k + τ) := by rfl

/-- Derivative of `resumA0Param` away from $k + \tau = 0$. -/
theorem hasDerivAt_resumA0Param (k : ℂ) {τ : ℂ} (hτ : k + τ ≠ 0) :
    HasDerivAt (resumA0Param k) (k / (k + τ) ^ 2) τ := by
  rw [resumA0Param_def]
  refine ((hasDerivAt_id τ).div ((hasDerivAt_id τ).const_add k) hτ).congr_deriv ?_
  simp only [id_eq]; field_simp [hτ]; ring

/-- `resumA0Param` solves the zeroth-order resummation ODE away from $k + \tau = 0$. -/
theorem resumA0Param_ode (k : ℂ) {τ : ℂ} (hτ : k + τ ≠ 0) :
    resumA0Param k τ - resumA0Param k τ ^ 2 - τ * deriv (resumA0Param k) τ = 0 := by
  rw [(hasDerivAt_resumA0Param k hτ).deriv, resumA0Param_apply]; field_simp [hτ]; ring

/-- Leading resummed coefficient $A_0(\tau) = \tau / (1 + \tau)$. -/
def resumA0 (τ : ℂ) : ℂ := τ / (1 + τ)
/-- Defining formula for `resumA0`. -/
theorem resumA0_def : resumA0 = fun τ : ℂ ↦ τ / (1 + τ) := by rfl
/-- Pointwise evaluation of `resumA0`. -/
@[simp, grind =] theorem resumA0_apply (τ : ℂ) : resumA0 τ = τ / (1 + τ) := by rfl
/-- Identification of `resumA0` with `resumA0Param 1`. -/
theorem resumA0_eq_resumA0Param_one : resumA0 = resumA0Param 1 := by ext τ; simp
/-- At $\tau = 0$, $A_0(0) = 0 = a_0^{(0)}$. -/
theorem resumA0_zero : resumA0 0 = 0 := by simp
/-- Derivative of `resumA0` away from $1 + \tau = 0$. -/
theorem hasDerivAt_resumA0 {τ : ℂ} (hτ : 1 + τ ≠ 0) : HasDerivAt resumA0 (1 / (1 + τ) ^ 2) τ :=
  resumA0_eq_resumA0Param_one.symm ▸ hasDerivAt_resumA0Param 1 hτ
/-- `resumA0` satisfies the zeroth-order resummation ODE away from $1 + \tau = 0$. -/
theorem resumA0_ode {τ : ℂ} (hτ : 1 + τ ≠ 0) :
    resumA0 τ - resumA0 τ ^ 2 - τ * deriv resumA0 τ = 0 :=
  resumA0_eq_resumA0Param_one.symm ▸ resumA0Param_ode 1 hτ

/-- First-order resummed coefficient $A_1(\tau)$. -/
def resumA1 (μ τ : ℂ) : ℂ := (1 / (1 + τ) ^ 2) *
  (τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) - Complex.I / 2)
/-- Defining formula for `resumA1`. -/
theorem resumA1_def (μ : ℂ) : resumA1 μ = fun τ : ℂ ↦ (1 / (1 + τ) ^ 2) *
    (τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) -
      Complex.I / 2) := by rfl
/-- Pointwise evaluation of `resumA1`. -/
@[simp, grind =] theorem resumA1_apply (μ τ : ℂ) : resumA1 μ τ = (1 / (1 + τ) ^ 2) *
    (τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) -
      Complex.I / 2) := by rfl
/-- At $\tau = 0$, $A_1(0) = -\mathrm{i}/2 = a_1^{(0)}$. -/
theorem resumA1_zero (μ : ℂ) : resumA1 μ 0 = -Complex.I / 2 := by simp; ring

/-- Derivative of `resumA1` for $\mu \neq 0$ and $1 + \tau \neq 0$. -/
theorem hasDerivAt_resumA1 {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    HasDerivAt (resumA1 μ)
      (((1 - 4 * μ * Complex.I) * (1 + 8 * μ * Complex.I * τ) / (8 * μ) * (1 + τ) -
        2 * (τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) -
          Complex.I / 2)) / (1 + τ) ^ 3) τ := by
  have heq : resumA1 μ = fun z : ℂ ↦
      (z * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * z) / (8 * μ) - Complex.I / 2) /
        (1 + z) ^ 2 := by ext z; simp [div_eq_mul_inv]; ring
  have h1 := (hasDerivAt_id τ).mul_const (1 - 4 * μ * Complex.I)
  have h2 := ((hasDerivAt_id τ).const_mul (4 * μ * Complex.I)).const_add 1
  rw [heq]; refine ((((h1.mul h2).div_const (8 * μ)).sub_const (Complex.I / 2)).div
    (((hasDerivAt_id τ).const_add 1).pow 2) (pow_ne_zero 2 hτ)).congr_deriv ?_
  dsimp; field_simp [hμ, hτ]; ring

/-- `resumA1` satisfies the first-order resummation ODE for $\mu \neq 0$ and $1 + \tau \neq 0$. -/
theorem resumA1_ode {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    resumA1 μ τ + 2 * μ * resumA0 τ - 2 * resumA0 τ * resumA1 μ τ -
      τ * deriv (resumA1 μ) τ - (Complex.I + 2 * μ) * τ * deriv resumA0 τ +
      Complex.I / 2 = 0 := by
  rw [(hasDerivAt_resumA1 hμ hτ).deriv, (hasDerivAt_resumA0 hτ).deriv,
    resumA0_apply, resumA1_apply]
  field_simp [hμ, hτ]; ring_nf; simp [Complex.I_sq]

private def resumA2Num (μ τ : ℂ) : ℂ :=
  32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
    32 * μ ^ 2 * (1 + 4 * Complex.I * μ) + (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
    (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) * τ ^ 2

private lemma hasDerivAt_neg_resumA2Num (μ τ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ -resumA2Num μ z)
      (-(3 * (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1)) * τ ^ 2 +
        (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) +
        2 * (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
          τ)) τ := by
  unfold resumA2Num
  refine ((((((hasDerivAt_pow 3 τ).const_mul _).add_const _).add
    ((hasDerivAt_id τ).const_mul _)).add ((hasDerivAt_pow 2 τ).const_mul _)).neg).congr_deriv ?_
  ring

/-- Second-order resummed coefficient $A_2(\tau)$ with repaired cubic denominator factor
$128\mu^2 (1 + \tau)^3$. -/
def resumA2 (μ τ : ℂ) : ℂ := -(1 / (128 * μ ^ 2 * (1 + τ) ^ 3)) * resumA2Num μ τ
/-- Defining formula for `resumA2`. -/
theorem resumA2_def (μ : ℂ) : resumA2 μ = fun τ : ℂ ↦ -(1 / (128 * μ ^ 2 * (1 + τ) ^ 3)) *
    (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
      32 * μ ^ 2 * (1 + 4 * Complex.I * μ) + (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
      (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
        τ ^ 2) := by rfl
/-- Pointwise evaluation of `resumA2`. -/
@[simp, grind =] theorem resumA2_apply (μ τ : ℂ) :
    resumA2 μ τ = -(1 / (128 * μ ^ 2 * (1 + τ) ^ 3)) *
      (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
        32 * μ ^ 2 * (1 + 4 * Complex.I * μ) + (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
        (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
          τ ^ 2) := by rfl
/-- At $\tau = 0$, $A_2(0) = -1/4 - \mathrm{i}\mu = a_2^{(0)}$ for $\mu \neq 0$. -/
theorem resumA2_zero {μ : ℂ} (hμ : μ ≠ 0) : resumA2 μ 0 = -(1 / 4 : ℂ) - Complex.I * μ := by
  rw [resumA2_apply]; field_simp [hμ]; ring

/-- Derivative of `resumA2` for $\mu \neq 0$ and $1 + \tau \neq 0$. -/
theorem hasDerivAt_resumA2 {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    HasDerivAt (resumA2 μ)
      (-((3 * (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1)) * τ ^ 2 +
            (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) +
            2 * (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
              τ) * (1 + τ) -
          3 * (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
            32 * μ ^ 2 * (1 + 4 * Complex.I * μ) +
            (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
            (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
              τ ^ 2)) / (128 * μ ^ 2 * (1 + τ) ^ 4)) τ := by
  have heq : resumA2 μ = fun z : ℂ ↦ -resumA2Num μ z / (128 * μ ^ 2 * (1 + z) ^ 3) := by
    ext z; simp only [resumA2, div_eq_mul_inv]; ring
  have hden : 128 * μ ^ 2 * (1 + τ) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hμ)) (pow_ne_zero 3 hτ)
  rw [heq]; refine ((hasDerivAt_neg_resumA2Num μ τ).div
    ((((hasDerivAt_id τ).const_add 1).pow 3).const_mul (128 * μ ^ 2)) hden).congr_deriv ?_
  dsimp [resumA2Num]; field_simp [hμ, hτ]; ring_nf

/-- `resumA2` satisfies the repaired $k = 1$ resummation ODE (with $-\tau\,dA_2/d\tau$) for
$\mu \neq 0$ and $1 + \tau \neq 0$. -/
theorem resumA2_ode {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    resumA2 μ τ - 2 * μ * resumA1 μ τ - (2 * resumA0 τ * resumA2 μ τ + resumA1 μ τ ^ 2) -
      τ * deriv (resumA2 μ) τ - (Complex.I + 2 * μ) * τ * deriv (resumA1 μ) τ = 0 := by
  rw [(hasDerivAt_resumA2 hμ hτ).deriv, (hasDerivAt_resumA1 hμ hτ).deriv,
    resumA0_apply, resumA1_apply, resumA2_apply]
  field_simp [hμ, hτ]; ring_nf; simp only [Complex.I_sq, I_pow_three, I_pow_four]; ring

private lemma isBigO_pow_mul_of_continuousAt_zero {k : ℕ} {P : ℂ → ℂ} (hP : ContinuousAt P 0) :
    (fun τ : ℂ ↦ τ ^ k * P τ) =O[𝓝 0] (fun τ : ℂ ↦ τ ^ k) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨‖P 0‖ + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hP.tendsto 1 zero_lt_one] with τ hτ
  have hle : ‖P τ‖ ≤ ‖P 0‖ + 1 :=
    ((norm_add_le (P τ - P 0) (P 0)).trans' (by rw [sub_add_cancel])).trans
      (by rw [dist_eq_norm] at hτ; linarith)
  rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Exact rational remainder of `resumA0` minus its degree-2 Taylor expansion at $\tau = 0$. -/
theorem resumA0_sub_taylor2_eq (μ : ℂ) {τ : ℂ} (hτ : 1 + τ ≠ 0) :
    resumA0 τ - (transCoeff μ 0 0 + τ * transCoeff μ 1 0 + τ ^ 2 * transCoeff μ 2 0) =
      τ ^ 3 / (1 + τ) := by
  rw [resumA0_apply, transCoeff_zero_zero, transCoeff_one_zero, transCoeff_two_zero]
  field_simp [hτ]; ring

/-- Small-$\tau$ Taylor matching for `resumA0` up to $\mathcal{O}(\tau^3)$. -/
theorem resumA0_sub_taylor2_isBigO (μ : ℂ) :
    (fun τ : ℂ ↦ resumA0 τ -
        (transCoeff μ 0 0 + τ * transCoeff μ 1 0 + τ ^ 2 * transCoeff μ 2 0)) =O[𝓝 0]
      (fun τ : ℂ ↦ τ ^ 3) :=
  (isBigO_pow_mul_of_continuousAt_zero (k := 3) (P := fun τ ↦ (1 + τ)⁻¹)
    (by fun_prop (disch := norm_num))).congr' (eventually_one_add_ne_zero.mono fun _ hne ↦ by
      dsimp only; rw [resumA0_sub_taylor2_eq μ hne, div_eq_mul_inv]) EventuallyEq.rfl

/-- Small-$\tau$ Taylor matching for `resumA0` at $\mathcal{O}(\tau^2)$. -/
theorem resumA0_sub_taylor1_isBigO (μ : ℂ) :
    (fun τ : ℂ ↦ resumA0 τ - (transCoeff μ 0 0 + τ * transCoeff μ 1 0)) =O[𝓝 0]
      (fun τ : ℂ ↦ τ ^ 2) :=
  (isBigO_pow_mul_of_continuousAt_zero (k := 2) (P := fun τ ↦ -(1 + τ)⁻¹)
    (by fun_prop (disch := norm_num))).congr' (eventually_one_add_ne_zero.mono fun _ hne ↦ by
      dsimp only; rw [resumA0_apply, transCoeff_zero_zero, transCoeff_one_zero]
      field_simp [hne]; ring) EventuallyEq.rfl

/-- Exact rational remainder of `resumA1` minus its degree-2 Taylor expansion at $\tau = 0$. -/
theorem resumA1_sub_taylor2_eq {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    resumA1 μ τ - (transCoeff μ 0 1 + τ * transCoeff μ 1 1 + τ ^ 2 * transCoeff μ 2 1) =
      τ ^ 3 * (-((32 * μ ^ 2 + 4 * Complex.I * μ - 3) + (16 * μ ^ 2 - 2) * τ) /
        (8 * μ * (1 + τ) ^ 2)) := by
  rw [resumA1_apply, transCoeff_zero_one, transCoeff_one_one hμ, transCoeff_two_one hμ]
  field_simp [hμ, hτ]; ring_nf; simp [Complex.I_sq]

/-- Small-$\tau$ Taylor matching for `resumA1` up to $\mathcal{O}(\tau^3)$. -/
theorem resumA1_sub_taylor2_isBigO {μ : ℂ} (hμ : μ ≠ 0) :
    (fun τ : ℂ ↦ resumA1 μ τ -
        (transCoeff μ 0 1 + τ * transCoeff μ 1 1 + τ ^ 2 * transCoeff μ 2 1)) =O[𝓝 0]
      (fun τ : ℂ ↦ τ ^ 3) :=
  (isBigO_pow_mul_of_continuousAt_zero (k := 3) (by fun_prop (disch := simp [hμ]))).congr'
    (eventually_one_add_ne_zero.mono fun _ hne ↦ (resumA1_sub_taylor2_eq hμ hne).symm)
    EventuallyEq.rfl

/-- Exact rational remainder of `resumA2` minus its degree-2 Taylor expansion at $\tau = 0$. -/
theorem resumA2_sub_taylor2_eq {μ τ : ℂ} (hμ : μ ≠ 0) (hτ : 1 + τ ≠ 0) :
    resumA2 μ τ - (transCoeff μ 0 2 + τ * transCoeff μ 1 2 + τ ^ 2 * transCoeff μ 2 2) =
      τ ^ 3 * (-((32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) +
        (3 * (128 * μ ^ 2 * transCoeff μ 2 2) + 3 * (128 * μ ^ 2 * transCoeff μ 1 2) +
          128 * μ ^ 2 * transCoeff μ 0 2)) +
        (3 * (128 * μ ^ 2 * transCoeff μ 2 2) + 128 * μ ^ 2 * transCoeff μ 1 2) * τ +
        (128 * μ ^ 2 * transCoeff μ 2 2) * τ ^ 2) / (128 * μ ^ 2 * (1 + τ) ^ 3)) := by
  rw [resumA2_apply, transCoeff_zero_two, transCoeff_one_two hμ, transCoeff_two_two hμ]
  field_simp [hμ, hτ]; ring

/-- Small-$\tau$ Taylor matching for `resumA2` up to $\mathcal{O}(\tau^3)$. -/
theorem resumA2_sub_taylor2_isBigO {μ : ℂ} (hμ : μ ≠ 0) :
    (fun τ : ℂ ↦ resumA2 μ τ -
        (transCoeff μ 0 2 + τ * transCoeff μ 1 2 + τ ^ 2 * transCoeff μ 2 2)) =O[𝓝 0]
      (fun τ : ℂ ↦ τ ^ 3) :=
  (isBigO_pow_mul_of_continuousAt_zero (k := 3) (by fun_prop (disch := simp [hμ]))).congr'
    (eventually_one_add_ne_zero.mono fun _ hne ↦ (resumA2_sub_taylor2_eq hμ hne).symm)
    EventuallyEq.rfl

/-- **Order-shift counterexample**: the un-repaired ODE with $-\tau\,dA_k/d\tau$ instead of
$-\tau\,dA_{k+1}/d\tau$ fails at $k = 1$, $\mu = 1$, $\tau = 1$. -/
theorem not_resumA2_ode_source_literal :
    resumA2 1 1 - 2 * 1 * (2 * (1 : ℂ) - 1) * resumA1 1 1 -
      (2 * resumA0 1 * resumA2 1 1 + resumA1 1 1 ^ 2) -
      1 * deriv (resumA1 1) 1 - (Complex.I + 2 * 1) * 1 * deriv (resumA1 1) 1 ≠ 0 := by
  rw [(hasDerivAt_resumA1 (by norm_num) (by norm_num)).deriv,
    resumA0_apply, resumA1_apply, resumA2_apply]
  intro h0; have hre := congrArg Complex.re h0
  simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im] at hre; norm_num at hre

/-- **Leading-value counterexample**: $A_1(0) = -\mathrm{i}/2 \neq 1$. -/
theorem not_resumA1_zero_eq_one (μ : ℂ) : resumA1 μ 0 ≠ 1 := by
  rw [resumA1_zero]; intro h0; have him := congrArg Complex.im h0; norm_num at him

/-- The un-repaired expansion $1 + (\mathrm{i}/2 + 1/(8\mu))\tau$ fails to approximate
$A_1(\tau)$ as $\tau \to 0$ for $\mu \neq 0$. -/
theorem not_resumA1_sub_source_literal_tendsto_zero {μ : ℂ} (hμ : μ ≠ 0) :
    ¬ Tendsto (fun τ : ℂ ↦ resumA1 μ τ - (1 + (Complex.I / 2 + 1 / (8 * μ)) * τ))
        (𝓝 0) (𝓝 0) := by
  intro ht; have hlim := tendsto_nhds_unique ht
    ((hasDerivAt_resumA1 hμ (by norm_num)).continuousAt.sub (by fun_prop)).tendsto
  simp only [Pi.sub_apply, resumA1_zero, mul_zero, add_zero] at hlim
  have him := congrArg Complex.im hlim; norm_num at him

/-- Literal un-repaired formula for $A_2(\tau)$ with cubic denominator factor `1 + τ^3`. -/
def resumA2Literal (μ τ : ℂ) : ℂ := -(1 / (128 * μ ^ 2 * (1 + τ ^ 3))) * resumA2Num μ τ
/-- Defining formula for `resumA2Literal`. -/
theorem resumA2Literal_def (μ : ℂ) : resumA2Literal μ =
    fun τ : ℂ ↦ -(1 / (128 * μ ^ 2 * (1 + τ ^ 3))) *
      (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
        32 * μ ^ 2 * (1 + 4 * Complex.I * μ) + (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
        (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
          τ ^ 2) := by rfl
/-- Pointwise evaluation of `resumA2Literal`. -/
@[simp, grind =] theorem resumA2Literal_apply (μ τ : ℂ) :
    resumA2Literal μ τ = -(1 / (128 * μ ^ 2 * (1 + τ ^ 3))) *
      (32 * μ ^ 2 * (32 * μ ^ 2 + 12 * Complex.I * μ - 1) * τ ^ 3 +
        32 * μ ^ 2 * (1 + 4 * Complex.I * μ) + (192 * Complex.I * μ ^ 3 + 32 * μ ^ 2 - 1) * τ +
        (1536 * μ ^ 4 + 704 * Complex.I * μ ^ 3 - 128 * μ ^ 2 - 16 * Complex.I * μ + 1) *
          τ ^ 2) := by rfl

/-- Un-repaired `resumA2Literal` disagrees with `resumA2` at $\mu = 1, \tau = 1$. -/
theorem resumA2Literal_one_one_ne_resumA2 : resumA2Literal 1 1 ≠ resumA2 1 1 := by
  simp only [resumA2Literal_apply, resumA2_apply]
  intro h; have hre := congrArg Complex.re h; norm_num [Complex.I_sq] at hre

/-- **Cubic-denominator counterexample**: `resumA2Literal` (using $1 + \tau^3$ instead of
$(1 + \tau)^3$) fails the $k = 1$ resummation ODE at $\mu = 1$, $\tau = 1$. -/
theorem not_resumA2Literal_ode :
    resumA2Literal 1 1 - 2 * 1 * resumA1 1 1 -
      (2 * resumA0 1 * resumA2Literal 1 1 + resumA1 1 1 ^ 2) -
      1 * deriv (resumA2Literal 1) 1 - (Complex.I + 2 * 1) * 1 * deriv (resumA1 1) 1 ≠ 0 := by
  have hd2 := (hasDerivAt_neg_resumA2Num 1 1).div
    (((hasDerivAt_pow 3 (1 : ℂ)).const_add 1).const_mul (128 * (1 : ℂ) ^ 2)) (by norm_num)
  have heq : (fun z : ℂ ↦ -resumA2Num 1 z) / (fun y : ℂ ↦ 128 * (1 : ℂ) ^ 2 * (1 + y ^ 3)) =
      resumA2Literal 1 := by ext z; simp only [Pi.div_apply, resumA2Literal, div_eq_mul_inv]; ring
  rw [heq] at hd2
  rw [hd2.deriv, (hasDerivAt_resumA1 (by norm_num) (by norm_num)).deriv,
    resumA0_apply, resumA1_apply, resumA2Literal_apply]
  intro h0; have hre := congrArg Complex.re h0
  simp [resumA2Num, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re,
    Complex.div_im, Complex.add_im, Complex.sub_im, Complex.mul_im] at hre; norm_num at hre

/-- Two-term transasymptotic approximation:
$A_0(\tau(\xi)) \xi + A_1(\tau(\xi)) / \xi$. -/
def transasymptoticApprox2 (σ μ ξ : ℂ) : ℂ :=
  resumA0 (transTau σ μ ξ) * ξ + resumA1 μ (transTau σ μ ξ) / ξ
/-- Defining formula for `transasymptoticApprox2`. -/
theorem transasymptoticApprox2_def (σ μ : ℂ) : transasymptoticApprox2 σ μ =
    fun ξ : ℂ ↦ resumA0 (transTau σ μ ξ) * ξ + resumA1 μ (transTau σ μ ξ) / ξ := by rfl
/-- Pointwise evaluation of `transasymptoticApprox2`. -/
@[simp, grind =] theorem transasymptoticApprox2_apply (σ μ ξ : ℂ) :
    transasymptoticApprox2 σ μ ξ =
      resumA0 (transTau σ μ ξ) * ξ + resumA1 μ (transTau σ μ ξ) / ξ := by rfl

/-- Zero-multiplier specialization ($\sigma = 0$): `transasymptoticApprox2` reduces to
$-\mathrm{i}/(2\xi)$ for $\mu, \xi \neq 0$. -/
theorem transasymptoticApprox2_zero_sigma {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    transasymptoticApprox2 0 μ ξ = -Complex.I / (2 * ξ) := by
  rw [transasymptoticApprox2_apply, transTau_zero_sigma, resumA0_zero, resumA1_apply]
  field_simp [hμ, hξ]; ring

/-- In the zero-multiplier regime ($\sigma = 0$), adding $A_2(0)/\xi^3$ recovers the
algebraic inner expansion through $\xi^{-3}$ for $\mu, \xi \neq 0$. -/
theorem transasymptoticApprox2_zero_sigma_add_resumA2 {μ ξ : ℂ} (hμ : μ ≠ 0) (hξ : ξ ≠ 0) :
    transasymptoticApprox2 0 μ ξ + resumA2 μ (transTau 0 μ ξ) / ξ ^ 3 =
      -Complex.I / (2 * ξ) + (-(1 / 4 : ℂ) - Complex.I * μ) / ξ ^ 3 := by
  rw [transasymptoticApprox2_zero_sigma hμ hξ, transTau_zero_sigma, resumA2_zero hμ]

/-- Derivative of `transasymptoticApprox2` on `Complex.slitPlane` where $\mu \neq 0$ and
$1 + \tau(\xi) \neq 0$. -/
theorem hasDerivAt_transasymptoticApprox2 (σ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0)
    (hξ : ξ ∈ Complex.slitPlane) (hτ : 1 + transTau σ μ ξ ≠ 0) :
    HasDerivAt (transasymptoticApprox2 σ μ)
      (resumA0 (transTau σ μ ξ) +
        ξ * (-transTau σ μ ξ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
          deriv resumA0 (transTau σ μ ξ)) +
        ((-transTau σ μ ξ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
            deriv (resumA1 μ) (transTau σ μ ξ)) * ξ - resumA1 μ (transTau σ μ ξ)) / ξ ^ 2) ξ := by
  have hA0 := hasDerivAt_comp_transTau resumA0 σ hμ hξ (hasDerivAt_resumA0 hτ).differentiableAt
  have hA1 := hasDerivAt_comp_transTau (resumA1 μ) σ hμ hξ
    (hasDerivAt_resumA1 hμ hτ).differentiableAt
  refine ((hA0.mul (hasDerivAt_id ξ)).add
    (hA1.div (hasDerivAt_id ξ) (Complex.slitPlane_ne_zero hξ))).congr_deriv ?_
  simp only [id_eq, mul_one]; ring

/-- **Exact Riccati residual identity for `transasymptoticApprox2`**: by `resumA0_ode` and
`resumA1_ode`, all $\xi^2$ and $\xi^0$ terms cancel identically. -/
theorem riccatiResidual_transasymptoticApprox2_eq (σ : ℂ) {μ ξ : ℂ} (hμ : μ ≠ 0)
    (hξ : ξ ∈ Complex.slitPlane) (hτ : 1 + transTau σ μ ξ ≠ 0) :
    μ * deriv (transasymptoticApprox2 σ μ) ξ +
        (1 / 2 : ℂ) * ξ * transasymptoticApprox2 σ μ ξ -
        (1 / 2 : ℂ) * transasymptoticApprox2 σ μ ξ ^ 2 + Complex.I / 4 =
      (-μ * resumA1 μ (transTau σ μ ξ) -
        (μ + Complex.I / 2) * transTau σ μ ξ * deriv (resumA1 μ) (transTau σ μ ξ) -
        (1 / 2 : ℂ) * resumA1 μ (transTau σ μ ξ) ^ 2) / ξ ^ 2 := by
  have hξ_ne := Complex.slitPlane_ne_zero hξ
  rw [(hasDerivAt_transasymptoticApprox2 σ hμ hξ hτ).deriv, transasymptoticApprox2_apply]
  set τ := transTau σ μ ξ
  have h0 : τ * deriv resumA0 τ = resumA0 τ - resumA0 τ ^ 2 := by
    linear_combination -resumA0_ode hτ
  have h1 : τ * deriv (resumA1 μ) τ = resumA1 μ τ + 2 * μ * resumA0 τ -
      2 * resumA0 τ * resumA1 μ τ - (Complex.I + 2 * μ) * (τ * deriv resumA0 τ) +
      Complex.I / 2 := by linear_combination -resumA1_ode hμ hτ
  have hmul : μ * (resumA0 τ + ξ * (-τ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
      deriv resumA0 τ) + ((-τ * (ξ / (2 * μ) + (1 + Complex.I / (2 * μ)) / ξ) *
      deriv (resumA1 μ) τ) * ξ - resumA1 μ τ) / ξ ^ 2) =
      μ * resumA0 τ - (1 / 2 : ℂ) * ξ ^ 2 * (τ * deriv resumA0 τ) -
        (μ + Complex.I / 2) * (τ * deriv resumA0 τ) - (1 / 2 : ℂ) * (τ * deriv (resumA1 μ) τ) -
        (μ * resumA1 μ τ + (μ + Complex.I / 2) * (τ * deriv (resumA1 μ) τ)) / ξ ^ 2 := by
    field_simp [hμ, hξ_ne]; ring
  rw [hmul, show (-μ * resumA1 μ τ - (μ + Complex.I / 2) * τ * deriv (resumA1 μ) τ -
      (1 / 2 : ℂ) * resumA1 μ τ ^ 2) / ξ ^ 2 = (-μ * resumA1 μ τ -
      (μ + Complex.I / 2) * (τ * deriv (resumA1 μ) τ) -
      (1 / 2 : ℂ) * resumA1 μ τ ^ 2) / ξ ^ 2 by ring, h1, h0]
  field_simp [hξ_ne]; ring_nf

private lemma norm_one_add_mul_I_le (k : ℝ) (hk : 0 ≤ k) (μ : ℂ) {τ : ℂ} {C : ℝ} (hτ : ‖τ‖ ≤ C) :
    ‖1 + (k : ℂ) * μ * Complex.I * τ‖ ≤ 1 + k * ‖μ‖ * C := by
  refine (norm_add_le 1 _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk,
    Complex.norm_I]
  linarith [mul_le_mul_of_nonneg_left hτ (by positivity : 0 ≤ k * ‖μ‖)]

/-- Uniform $\mathcal{O}(\|\xi\|^{-2})$ bound for the Riccati residual of
`transasymptoticApprox2` where $\|1 + \tau\| \ge c > 0$ and $\|\tau\| \le C$. -/
theorem norm_riccatiResidual_transasymptoticApprox2_le {μ : ℂ} (hμ : μ ≠ 0)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ ξ : ℂ), ξ ∈ Complex.slitPlane →
      c ≤ ‖1 + transTau σ μ ξ‖ → ‖transTau σ μ ξ‖ ≤ C →
        ‖μ * deriv (transasymptoticApprox2 σ μ) ξ +
            (1 / 2 : ℂ) * ξ * transasymptoticApprox2 σ μ ξ -
            (1 / 2 : ℂ) * transasymptoticApprox2 σ μ ξ ^ 2 + Complex.I / 4‖ ≤
          B * ‖ξ‖ ^ (-2 : ℤ) := by
  let k1 := ‖1 - 4 * μ * Complex.I‖
  let mN1 := C * k1 * (1 + 4 * ‖μ‖ * C) / (8 * ‖μ‖) + 1 / 2
  let mD1 := k1 * (1 + 8 * ‖μ‖ * C) / (8 * ‖μ‖) * (1 + C) + 2 * mN1
  let B1 := mN1 / c ^ 2; let B2 := mD1 / c ^ 3
  let B : ℝ := ‖μ‖ * B1 + (‖μ‖ + 1 / 2) * C * B2 + (1 / 2 : ℝ) * B1 ^ 2
  refine ⟨B, by positivity, fun σ ξ hξ hcτ hτC ↦ ?_⟩; set τ := transTau σ μ ξ
  have hτ_ne : 1 + τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hcτ)
  have h1τ : ‖1 + τ‖ ≤ 1 + C :=
    (norm_add_le 1 τ).trans (by simp only [norm_one, add_le_add_iff_left]; exact hτC)
  have hN1 : ‖τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) -
      Complex.I / 2‖ ≤ mN1 := by
    have h4 := norm_one_add_mul_I_le 4 (by norm_num) μ hτC; norm_num at h4
    have hprod : ‖τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ)‖ ≤
        C * k1 * (1 + 4 * ‖μ‖ * C) / (8 * ‖μ‖) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]; gcongr
    exact (norm_sub_le _ _).trans (add_le_add hprod (by rw [norm_div, Complex.norm_I]; norm_num))
  have hA1_le : ‖resumA1 μ τ‖ ≤ B1 := by
    rw [resumA1_apply, norm_mul, norm_div, norm_one, norm_pow]
    exact (mul_le_mul (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc.le hcτ 2))
      hN1 (norm_nonneg _) (by positivity)).trans_eq (by dsimp [B1]; ring)
  have hdA1_le : ‖deriv (resumA1 μ) τ‖ ≤ B2 := by
    rw [(hasDerivAt_resumA1 hμ hτ_ne).deriv, norm_div, norm_pow]
    have h8 := norm_one_add_mul_I_le 8 (by norm_num) μ hτC; norm_num at h8
    have ht1 : ‖(1 - 4 * μ * Complex.I) * (1 + 8 * μ * Complex.I * τ) / (8 * μ) * (1 + τ)‖ ≤
        k1 * (1 + 8 * ‖μ‖ * C) / (8 * ‖μ‖) * (1 + C) := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, show ‖(8 : ℂ)‖ = 8 by norm_num]; gcongr
    have ht2 : ‖2 * (τ * (1 - 4 * μ * Complex.I) * (1 + 4 * μ * Complex.I * τ) / (8 * μ) -
        Complex.I / 2)‖ ≤ 2 * mN1 := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add ht1 ht2))
      (by positivity) (pow_le_pow_left₀ hc.le hcτ 3)
  have hnum_res : ‖-μ * resumA1 μ τ - (μ + Complex.I / 2) * τ * deriv (resumA1 μ) τ -
      (1 / 2 : ℂ) * resumA1 μ τ ^ 2‖ ≤ B := by
    have hμI : ‖μ + Complex.I / 2‖ ≤ ‖μ‖ + 1 / 2 :=
      (norm_add_le _ _).trans (by rw [norm_div, Complex.norm_I]; norm_num)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left hA1_le (norm_nonneg _)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hμI hτC (norm_nonneg _) (by positivity))
        hdA1_le (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA1_le 2) (by norm_num)
  rw [riccatiResidual_transasymptoticApprox2_eq σ hμ hξ hτ_ne, norm_div, norm_pow,
    div_eq_mul_inv, show (‖ξ‖ ^ 2)⁻¹ = ‖ξ‖ ^ (-2 : ℤ) by rw [zpow_neg]; norm_cast]
  exact mul_le_mul_of_nonneg_right hnum_res (by positivity)

/-- **Asymptotic Riccati residual bound for `transasymptoticApprox2`**: as $\|\xi\| \to \infty$
inside any region $\{\xi \in \mathbb{C} \setminus (-\infty, 0] \mid c \le \|1 + \tau(\xi)\| \land
\|\tau(\xi)\| \le C\}$ ($c > 0$), the Riccati residual is $\mathcal{O}(\|\xi\|^{-2})$. -/
theorem isBigO_riccatiResidual_transasymptoticApprox2 (σ : ℂ) {μ : ℂ} (hμ : μ ≠ 0)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    (fun ξ : ℂ ↦ μ * deriv (transasymptoticApprox2 σ μ) ξ +
        (1 / 2 : ℂ) * ξ * transasymptoticApprox2 σ μ ξ -
        (1 / 2 : ℂ) * transasymptoticApprox2 σ μ ξ ^ 2 + Complex.I / 4)
      =O[Filter.comap norm atTop ⊓
        𝓟 {ξ : ℂ | ξ ∈ Complex.slitPlane ∧ c ≤ ‖1 + transTau σ μ ξ‖ ∧
          ‖transTau σ μ ξ‖ ≤ C}]
      (fun ξ : ℂ ↦ ‖ξ‖ ^ (-2 : ℤ)) := by
  obtain ⟨B, _, hbound⟩ := norm_riccatiResidual_transasymptoticApprox2_le hμ hc hC
  rw [Asymptotics.isBigO_iff]; refine ⟨B, Filter.mem_inf_of_right ?_⟩
  filter_upwards [Filter.mem_principal_self _] with ξ ⟨hξ, hcτ, hτC⟩
  rw [Real.norm_of_nonneg (by positivity)]; exact hbound σ ξ hξ hcτ hτC

end TransasymptoticResummation

end Papers.arxiv_2307_10508

end
