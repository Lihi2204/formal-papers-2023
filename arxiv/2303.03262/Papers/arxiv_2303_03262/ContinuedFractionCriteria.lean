module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, "The
   mathematical foundations of the asymptotic iteration method", arXiv:2303.03262 (v1),
   https://arxiv.org/abs/2303.03262, DOI: https://doi.org/10.1002/mma.9154. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03262.ContinuedFractionLink
public import PaperLib.Algebra.ContinuedFractions.Convergence
public import PaperLib.Algebra.ContinuedFractions.Equivalence
public import PaperLib.Analysis.DifferenceEquation.PoincarePerron

import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued-Fraction Convergence Criteria, Pincherle's Theorem, and AIM Asymptotics

Formalization of the convergence criteria in Section 4 of Davide Batic and Marek Nowakowski,
*The mathematical foundations of the asymptotic iteration method* (`arXiv:2303.03262`): the
Seidel–Stern convergence criterion via canonical equivalence normalization (Theorem 4.2),
Pincherle's minimal-solution convergence theorem (Theorem 4.3), and the unit-numerator and
Pringsheim convergence criteria for the AIM difference condition (Theorem 4.4), together with
repaired statements and verified counterexamples to the compiled source discrepancies.

## Main declarations

* `aimContFract`, `aimContFract_coe`, `aimContFract_partDens_get?`, `aimContFract_convs_succ`:
  canonical regular `ContFract ℝ` realization of `(aimGenContFract p q).toSimp` for positive
  sequences `p, q`.
* `theorem_4_2_repaired_pos`, `theorem_4_2_repaired_const_q`, `theorem_4_2_repaired_aim`:
  repaired Seidel–Stern necessary and sufficient convergence criteria for positive `p, q`, constant
  positive `q`, and pointwise AIM ratios `s_n / λ_n`.
* `theorem_4_2_erratum_aim_ode_counterexample`,
  `theorem_4_2_erratum_pos_q_divergent_counterexample`,
  `theorem_4_2_erratum_pos_q_convergent_counterexample`: counterexamples refuting the unscaled
  Seidel–Stern claim in Theorem 4.2 for negative `q` (smooth AIM ODE `λ₀ ≡ 1, s₀ ≡ -2`) and for
  non-constant positive `q` in both directions.
* `aimPartNumAux_eq_cfNum`, `aimPartDenAux_eq_cfDen`, `theorem_4_3_repaired_pincherle`,
  `theorem_4_3_converse_pincherle`, `theorem_4_3_repaired_aim`: continuant identification and
  forward/converse Pincherle criteria for continued-fraction approximants and AIM ratios.
* `theorem_4_3_erratum_psi_minus_one_counterexample`, `theorem_4_3_erratum_sign_counterexample`:
  counterexamples refuting the `ψ_{-1} ≠ 0` hypothesis and the limit sign / denominator-negation
  claims in Theorem 4.3.
* `aimPartDen_mul_prev_eq_sum_sq`, `sum_le_aimPartDen_mul_prev`,
  `theorem_4_4_repaired_unit_q`, `theorem_4_4_repaired_unit_q_aim`,
  `theorem_4_4_repaired_pringsheim`, `theorem_4_4_repaired_pringsheim_aim`: unit-numerator
  `B_n B_{n-1} ≥ ∑_{k=0}^n p_k` bound and Pringsheim dominance criteria for the AIM difference
  condition.
* `theorem_4_4_erratum_aim_ode_counterexample`, `theorem_4_4_erratum_pos_q_counterexample`:
  counterexamples refuting the unguarded `p_n ≥ 1` AIM difference claim on `𝔎` for both the smooth
  AIM ODE `λ₀ ≡ 1, s₀ ≡ -2` and positive non-unit `q`.

## Source correspondence

- `main.tex`, Section 4, Theorem 4.2 (`\label{Ena}`, lines 389–454):
  `aimContFract`, `theorem_4_2_repaired_pos`, `theorem_4_2_repaired_const_q`,
  `theorem_4_2_repaired_aim`, `theorem_4_2_erratum_aim_ode_counterexample`,
  `theorem_4_2_erratum_pos_q_divergent_counterexample`,
  `theorem_4_2_erratum_pos_q_convergent_counterexample`.
- `main.tex`, Section 4, Theorem 4.3 (`\label{TH3}`, lines 464–527):
  `aimPartNumAux_eq_cfNum`, `aimPartDenAux_eq_cfDen`, `theorem_4_3_repaired_pincherle`,
  `theorem_4_3_converse_pincherle`, `theorem_4_3_repaired_aim`,
  `theorem_4_3_erratum_psi_minus_one_counterexample`, `theorem_4_3_erratum_sign_counterexample`.
- `main.tex`, Section 4, Theorem 4.4 (lines 726–755, `\ref{nic}` on
  `\mathfrak{K}`): `aimPartDen_mul_prev_eq_sum_sq`, `sum_le_aimPartDen_mul_prev`,
  `theorem_4_4_repaired_unit_q`, `theorem_4_4_repaired_unit_q_aim`,
  `theorem_4_4_repaired_pringsheim`, `theorem_4_4_repaired_pringsheim_aim`,
  `theorem_4_4_erratum_aim_ode_counterexample`, `theorem_4_4_erratum_pos_q_counterexample`.

## Formalization Notes

- In Theorem 4.2 (`\label{Ena}`, lines 389–454), the equivalence transformation on lines 401–403
  sets `γ_{n-1} = 1 / q_n` and omits both the recursive scaling factor `σ_n` multiplying `p_n` and
  the positivity requirement `q_n > 0`. The unscaled criterion fails for negative `q` on the smooth
  AIM ODE `λ₀ ≡ 1, s₀ ≡ -2` (`theorem_4_2_erratum_aim_ode_counterexample`) and fails in both
  directions even when `q_n > 0` (`theorem_4_2_erratum_pos_q_divergent_counterexample`,
  `theorem_4_2_erratum_pos_q_convergent_counterexample`). The sharp Seidel–Stern criterion holds
  with `0 < q_n` and the scaled series `∑ σ_n p_n` (`theorem_4_2_repaired_pos`), reducing to
  `¬ Summable p` for constant `q_n = c > 0` (`theorem_4_2_repaired_const_q`).
- In Theorem 4.3 (`\label{TH3}`, lines 464–527), the nonvanishing hypothesis is stated as
  `ψ_{-1} ≠ 0` rather than `ψ_{-2} ≠ 0` (`ψ 0 ≠ 0` in `0`-based indexing), and lines 522–525
  assert that `K(a_n / -b_n)` shares the same limit as `K(a_n / b_n)` and conclude
  `lim C_n = ψ_{-1}` instead of `-(ψ_{-1} / ψ_{-2})`. These are refuted by
  `theorem_4_3_erratum_psi_minus_one_counterexample` and
  `theorem_4_3_erratum_sign_counterexample`, while `theorem_4_3_repaired_pincherle` and
  `theorem_4_3_converse_pincherle` establish the exact Pincherle equivalence.
- In Theorem 4.4 (lines 726–755), reducing `K(q_n / p_n)` to `K(1 / p_n)` inherits the broken
  equivalence of Theorem 4.2, so `p_n ≥ 1` alone does not guarantee `C_{n+1} - C_n → 0`
  (`theorem_4_4_erratum_aim_ode_counterexample`, `theorem_4_4_erratum_pos_q_counterexample`). The
  bound holds when `q_n = 1` (`theorem_4_4_repaired_unit_q`) or under Pringsheim dominance
  `|q_n| + 1 ≤ |p_n|` (`theorem_4_4_repaired_pringsheim`).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2303_03262

/-! ### 1. Regular Continued-Fraction Realization and Seidel–Stern Criteria -/

/-- The `n`-th partial numerator of `aimGenContFract p q` is `some (q n)`. -/
@[simp, grind =]
theorem aimGenContFract_partNums_get? (p q : ℕ → ℝ) (n : ℕ) :
    (aimGenContFract p q).partNums.get? n = some (q n) :=
  GenContFract.partNum_eq_s_a (aimGenContFract_s_get? p q n)

/-- The `n`-th partial denominator of `aimGenContFract p q` is `some (p n)`. -/
@[simp, grind =]
theorem aimGenContFract_partDens_get? (p q : ℕ → ℝ) (n : ℕ) :
    (aimGenContFract p q).partDens.get? n = some (p n) :=
  GenContFract.partDen_eq_s_b (aimGenContFract_s_get? p q n)

/-- Base value of `simpScale` on `aimGenContFract p q`. -/
theorem aimGenContFract_simpScale_zero (p q : ℕ → ℝ) :
    (aimGenContFract p q).simpScale 0 = (q 0)⁻¹ := by
  simp [GenContFract.simpScale_zero]

/-- Recursive step of `simpScale` on `aimGenContFract p q`. -/
theorem aimGenContFract_simpScale_succ (p q : ℕ → ℝ) (n : ℕ) :
    (aimGenContFract p q).simpScale (n + 1) =
      ((aimGenContFract p q).simpScale n * q (n + 1))⁻¹ := by
  simp [GenContFract.simpScale_succ]

/-- Positivity of the canonical normalizing gauge sequence `simpScale` when `0 < q n` for all `n`.
-/
theorem aimGenContFract_simpScale_pos {p q : ℕ → ℝ} (hq : ∀ n : ℕ, 0 < q n) :
    ∀ n : ℕ, 0 < (aimGenContFract p q).simpScale n
  | 0 => by rw [aimGenContFract_simpScale_zero]; exact inv_pos.mpr (hq 0)
  | n + 1 => by
    rw [aimGenContFract_simpScale_succ]
    exact inv_pos.mpr (mul_pos (aimGenContFract_simpScale_pos hq n) (hq (n + 1)))

/-- The `n`-th partial denominator of `(aimGenContFract p q).toSimp` is
`some ((aimGenContFract p q).simpScale n * p n)`. -/
@[simp, grind =]
theorem aimGenContFract_toSimp_partDens_get? (p q : ℕ → ℝ) (n : ℕ) :
    (aimGenContFract p q).toSimp.partDens.get? n =
      some ((aimGenContFract p q).simpScale n * p n) := by
  rw [GenContFract.toSimp_def]
  cases n with
  | zero => simp [GenContFract.partDen_equivTransform_zero]
  | succ k => simp [GenContFract.partDen_equivTransform_succ]

/-- Whenever `q` never vanishes, the `(N + 1)`-st convergent of `(aimGenContFract p q).toSimp`
equals `aimApprox p q N`. -/
theorem aimGenContFract_toSimp_convs_succ {p q : ℕ → ℝ} (hq : ∀ n : ℕ, q n ≠ 0) (N : ℕ) :
    (aimGenContFract p q).toSimp.convs (N + 1) = aimApprox p q N := by
  have hconvs : (aimGenContFract p q).toSimp.convs = (aimGenContFract p q).convs :=
    GenContFract.convs_toSimp fun n a ha ↦ by
      rw [aimGenContFract_partNums_get?, Option.some.injEq] at ha
      exact ha ▸ hq n
  rw [hconvs, ← (theorem_4_1_continuant_recurrence p q).2.2.2.2.2.1 N]

/-- Canonical regular continued fraction (`ContFract ℝ`) associated to
`(aimGenContFract p q).toSimp` when `p` and `q` are everywhere positive. -/
noncomputable def aimContFract {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 0 < p n) (hq : ∀ n : ℕ, 0 < q n) :
    ContFract ℝ :=
  ⟨⟨(aimGenContFract p q).toSimp, GenContFract.isSimpContFract_toSimp fun n a ha ↦ by
      rw [aimGenContFract_partNums_get?, Option.some.injEq] at ha
      exact ha ▸ (hq n).ne'⟩,
    fun n b hb ↦ by
      rw [aimGenContFract_toSimp_partDens_get?, Option.some.injEq] at hb
      exact hb ▸ mul_pos (aimGenContFract_simpScale_pos hq n) (hp n)⟩

/-- Coercing `aimContFract hp hq` back to `GenContFract ℝ` recovers `(aimGenContFract p q).toSimp`.
-/
@[simp, grind =]
theorem aimContFract_coe {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 0 < p n) (hq : ∀ n : ℕ, 0 < q n) :
    ((aimContFract hp hq : ContFract ℝ) : GenContFract ℝ) = (aimGenContFract p q).toSimp := by
  rfl

/-- Explicit partial-denominator characterization of `aimContFract hp hq`. -/
theorem aimContFract_partDens_get? {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 0 < p n) (hq : ∀ n : ℕ, 0 < q n)
    (n : ℕ) :
    ((aimContFract hp hq : ContFract ℝ) : GenContFract ℝ).partDens.get? n =
      some ((aimGenContFract p q).simpScale n * p n) :=
  aimGenContFract_toSimp_partDens_get? p q n

/-- Exact convergent equality `((aimContFract hp hq).convs (N + 1)) = aimApprox p q N`. -/
theorem aimContFract_convs_succ {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 0 < p n) (hq : ∀ n : ℕ, 0 < q n)
    (N : ℕ) :
    ((aimContFract hp hq : ContFract ℝ) : GenContFract ℝ).convs (N + 1) = aimApprox p q N :=
  aimGenContFract_toSimp_convs_succ (fun n ↦ (hq n).ne') N

/-- **Repaired Seidel–Stern criterion for positive sequences**: when `0 < p n` and `0 < q n` for
all `n`, `aimApprox p q` converges in `ℝ` if and only if the gauge-scaled partial-denominator
series `∑ (aimGenContFract p q).simpScale n * p n` diverges. -/
theorem theorem_4_2_repaired_pos {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 0 < p n) (hq : ∀ n : ℕ, 0 < q n) :
    (∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L)) ↔
      ¬ Summable (fun n ↦ (aimGenContFract p q).simpScale n * p n) := by
  let c := aimContFract hp hq
  have hshift : (∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L)) ↔
      ∃ L : ℝ, Tendsto (c : GenContFract ℝ).convs atTop (𝓝 L) := by
    refine exists_congr fun L ↦ ?_
    rw [← tendsto_add_atTop_iff_nat (f := (c : GenContFract ℝ).convs) 1]
    exact tendsto_congr fun N ↦ (aimContFract_convs_succ hp hq N).symm
  exact hshift.trans (ContFract.exists_tendsto_convs_iff_not_summable
    (aimContFract_partDens_get? hp hq))

private lemma aimGenContFract_simpScale_const_mem (p : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∀ n : ℕ, (aimGenContFract p (fun _ ↦ c)).simpScale n = c⁻¹ ∨
      (aimGenContFract p (fun _ ↦ c)).simpScale n = 1
  | 0 => Or.inl (by simp)
  | n + 1 => by
    rcases aimGenContFract_simpScale_const_mem p hc n with h | h
    · right; rw [aimGenContFract_simpScale_succ, h, inv_mul_cancel₀ hc, inv_one]
    · left; rw [aimGenContFract_simpScale_succ, h, one_mul]

/-- **Repaired Seidel–Stern criterion for constant positive `q`**: when `0 < p n` for all `n` and
`q ≡ c > 0`, `aimApprox p (fun _ ↦ c)` converges in `ℝ` if and only if `∑ p n` diverges. -/
theorem theorem_4_2_repaired_const_q {p : ℕ → ℝ} {c : ℝ} (hp : ∀ n : ℕ, 0 < p n) (hc : 0 < c) :
    (∃ L : ℝ, Tendsto (aimApprox p (fun _ ↦ c)) atTop (𝓝 L)) ↔ ¬ Summable p := by
  rw [theorem_4_2_repaired_pos hp (fun _ ↦ hc)]
  refine not_congr ⟨fun hσ ↦ ?_, fun hp_sum ↦ ?_⟩
  · let m : ℝ := min 1 c⁻¹
    have hm_pos : 0 < m := lt_min one_pos (inv_pos.mpr hc)
    refine Summable.of_nonneg_of_le (fun n ↦ (hp n).le) (fun n ↦ ?_) (hσ.mul_left m⁻¹)
    have hle : m ≤ (aimGenContFract p (fun _ ↦ c)).simpScale n := by
      rcases aimGenContFract_simpScale_const_mem p hc.ne' n with h | h
      · exact h ▸ min_le_right 1 c⁻¹
      · exact h ▸ min_le_left 1 c⁻¹
    calc p n = m⁻¹ * (m * p n) := by field_simp [hm_pos.ne']
      _ ≤ m⁻¹ * ((aimGenContFract p (fun _ ↦ c)).simpScale n * p n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (hp n).le) (by positivity)
  · let M : ℝ := max 1 c⁻¹
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg
      (aimGenContFract_simpScale_pos (fun _ ↦ hc) n).le (hp n).le) (fun n ↦ ?_)
      (hp_sum.mul_left M)
    have hle : (aimGenContFract p (fun _ ↦ c)).simpScale n ≤ M := by
      rcases aimGenContFract_simpScale_const_mem p hc.ne' n with h | h
      · exact h ▸ le_max_right 1 c⁻¹
      · exact h ▸ le_max_left 1 c⁻¹
    exact mul_le_mul_of_nonneg_right hle (hp n).le

/-- **Pointwise AIM ODE Seidel–Stern criterion**: for smooth coefficients `lam₀, s₀` on an open set
`I` with nonvanishing `aimQ` on `I`, at every point `x ∈ ℐ ⊆ I` where `aimP` and `aimQ` are
strictly positive, `aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x` converges in `ℝ` if and only if the
gauge-scaled series `∑ simpScale n * aimP lam₀ s₀ n x` diverges. -/
theorem theorem_4_2_repaired_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, 0 < aimP lam₀ s₀ n x)
    (hq : ∀ x ∈ ℐ, ∀ n : ℕ, 0 < aimQ lam₀ s₀ n x) :
    ∀ x ∈ ℐ,
      (∃ L : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 L)) ↔
        ¬ Summable (fun n ↦
          (aimGenContFract (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x)).simpScale n *
            aimP lam₀ s₀ n x) := by
  intro x hx
  have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
      aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) :=
    funext fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n (fun k _ ↦ hq_ne k) (hℐ hx)).symm
  rw [heq]
  exact theorem_4_2_repaired_pos (hp x hx) (hq x hx)

/-! ### 2. Seidel–Stern Counterexamples (`λ₀ ≡ 1, s₀ ≡ -2` and Positive Non-Constant `q`) -/

private lemma aimPQ_const (c₁ c₂ : ℝ) :
    ∀ n : ℕ, aimP (fun _ ↦ c₁) (fun _ ↦ c₂) n = (fun _ ↦ c₁) ∧
      aimQ (fun _ ↦ c₁) (fun _ ↦ c₂) n = (fun _ ↦ c₂)
  | 0 => ⟨aimP_zero _ _, aimQ_zero _ _⟩
  | n + 1 => by
    obtain ⟨ihp, ihq⟩ := aimPQ_const c₁ c₂ n
    exact ⟨by ext x; simp [ihp, ihq], by ext x; simp [ihp, ihq]⟩

private lemma aimPQ_const_apply (c₁ c₂ : ℝ) (n : ℕ) (x : ℝ) :
    aimP (fun _ ↦ c₁) (fun _ ↦ c₂) n x = c₁ ∧ aimQ (fun _ ↦ c₁) (fun _ ↦ c₂) n x = c₂ :=
  ⟨congrFun (aimPQ_const c₁ c₂ n).1 x, congrFun (aimPQ_const c₁ c₂ n).2 x⟩

private def negTwoDenInt : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => negTwoDenInt (n + 1) - 2 * negTwoDenInt n

private lemma negTwoDenInt_odd : ∀ n : ℕ, Odd (negTwoDenInt (n + 1))
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := negTwoDenInt_odd n
    refine ⟨m - negTwoDenInt n, ?_⟩
    simp only [negTwoDenInt, hm]; ring

private lemma negTwoDenInt_cast :
    ∀ k : ℕ, (negTwoDenInt k : ℝ) = aimPartDenAux (fun _ ↦ 1) (fun _ ↦ -2) k
  | 0 => by simp [negTwoDenInt]
  | 1 => by simp [negTwoDenInt]
  | k + 2 => by
    simp only [negTwoDenInt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      aimPartDenAux_succ_succ, ← negTwoDenInt_cast (k + 1), ← negTwoDenInt_cast k]
    ring

private lemma negTwo_partDen_ne_zero (n : ℕ) :
    aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) n ≠ 0 := by
  rw [aimPartDen_def, ← negTwoDenInt_cast (n + 2)]
  obtain ⟨m, hm⟩ := negTwoDenInt_odd (n + 1)
  rw [hm]
  exact_mod_cast (by omega : 2 * m + 1 ≠ (0 : ℤ))

private lemma negTwo_energy :
    ∀ k : ℕ,
      let b := aimPartDenAux (fun _ ↦ 1) (fun _ ↦ -2)
      2 * (b k) ^ 2 - b k * b (k + 1) + (b (k + 1)) ^ 2 = (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := negTwo_energy k
    dsimp only at ih ⊢
    set b₀ := aimPartDenAux (fun _ ↦ 1) (fun _ ↦ -2) k
    set b₁ := aimPartDenAux (fun _ ↦ 1) (fun _ ↦ -2) (k + 1)
    have hrec : aimPartDenAux (fun _ ↦ 1) (fun _ ↦ -2) (k + 2) = b₁ - 2 * b₀ := by
      rw [aimPartDenAux_succ_succ]; ring
    rw [hrec, pow_succ (2 : ℝ) k]
    linarith [show 2 * b₁ ^ 2 - b₁ * (b₁ - 2 * b₀) + (b₁ - 2 * b₀) ^ 2 =
      2 * (2 * b₀ ^ 2 - b₀ * b₁ + b₁ ^ 2) by ring]

private lemma one_le_abs_negTwo_approx_diff (n : ℕ) :
    1 ≤ |aimApprox (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) -
      aimApprox (fun _ ↦ 1) (fun _ ↦ -2) n| := by
  have hB0 : aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) n ≠ 0 := negTwo_partDen_ne_zero n
  have hB1 : aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) ≠ 0 := negTwo_partDen_ne_zero (n + 1)
  rw [aimApprox_sub_prev _ _ n hB0 hB1, Finset.prod_const, Finset.card_range, abs_div, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden_pos : 0 < |aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) *
      aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) n| := abs_pos.mpr (mul_ne_zero hB1 hB0)
  rw [one_le_div hden_pos]
  have hE := negTwo_energy (n + 2)
  dsimp only at hE
  set u := aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) n
  set v := aimPartDen (fun _ ↦ 1) (fun _ ↦ -2) (n + 1)
  have hE' : 2 * u ^ 2 - u * v + v ^ 2 = (2 : ℝ) ^ (n + 2) := by
    simpa only [u, v, aimPartDen_def] using hE
  have habs : |v * u| ≤ 2 * u ^ 2 - u * v + v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u - v)]
  linarith

private lemma negTwo_not_tendsto_diff :
    ¬ Tendsto (fun n ↦ aimApprox (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) -
      aimApprox (fun _ ↦ 1) (fun _ ↦ -2) n) atTop (𝓝 0) := by
  intro h
  have habs : Tendsto (fun n ↦ |aimApprox (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) -
      aimApprox (fun _ ↦ 1) (fun _ ↦ -2) n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using h.abs
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds habs one_le_abs_negTwo_approx_diff
  linarith

private lemma negTwo_not_exists_tendsto :
    ¬ ∃ L : ℝ, Tendsto (aimApprox (fun _ ↦ 1) (fun _ ↦ -2)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact negTwo_not_tendsto_diff (by
    simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hL).sub hL)

private lemma negTwo_aimRatio_eq (x : ℝ) :
    (fun n ↦ aimS (fun _ ↦ 1) (fun _ ↦ -2) n x / aimLambda (fun _ ↦ 1) (fun _ ↦ -2) n x) =
      aimApprox (fun _ ↦ 1) (fun _ ↦ -2) := by
  have hp : ∀ n t, aimP (fun _ ↦ 1) (fun _ ↦ -2) n t = 1 :=
    fun n t ↦ (aimPQ_const_apply 1 (-2) n t).1
  have hq : ∀ n t, aimQ (fun _ ↦ 1) (fun _ ↦ -2) n t = -2 :=
    fun n t ↦ (aimPQ_const_apply 1 (-2) n t).2
  ext n
  rw [← aimApprox_eq_aimRatio isOpen_univ contDiffOn_const contDiffOn_const n
    (fun k _ t _ ↦ by rw [hq k t]; norm_num) (Set.mem_univ x)]
  simp only [hp, hq]

/-- **Counterexample to the unguarded negative-`q` Seidel–Stern claim**: on the smooth AIM ODE
`λ₀ ≡ 1, s₀ ≡ -2` over `ℝ`, every `aimP n x = 1 > 0` (so `∑ aimP n x` diverges), every
`aimQ n x = -2 ≠ 0`, and every `aimLambda n x ≠ 0`, yet both `aimApprox` and
`aimS n x / aimLambda n x` fail to converge. -/
theorem theorem_4_2_erratum_aim_ode_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ -2
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ x : ℝ, lam₀ x ≠ 0) ∧
      (∀ n : ℕ, ∀ x : ℝ, aimP lam₀ s₀ n x = 1 ∧ 0 < aimP lam₀ s₀ n x) ∧
      (∀ n : ℕ, ∀ x : ℝ, aimQ lam₀ s₀ n x = -2 ∧ aimQ lam₀ s₀ n x ≠ 0) ∧
      (∀ x : ℝ, ¬ Summable (fun n ↦ aimP lam₀ s₀ n x)) ∧
      (∀ n : ℕ, ∀ x : ℝ, aimLambda lam₀ s₀ n x ≠ 0) ∧
      (∀ x : ℝ, ¬ ∃ L : ℝ, Tendsto
        (aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x)) atTop (𝓝 L)) ∧
      (∀ x : ℝ, ¬ ∃ L : ℝ, Tendsto
        (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 L)) := by
  intro lam₀ s₀
  have hlam : ContDiffOn ℝ ∞ lam₀ Set.univ := contDiffOn_const
  have hs : ContDiffOn ℝ ∞ s₀ Set.univ := contDiffOn_const
  have hp : ∀ n x, aimP lam₀ s₀ n x = 1 := fun n x ↦ (aimPQ_const_apply 1 (-2) n x).1
  have hq : ∀ n x, aimQ lam₀ s₀ n x = -2 := fun n x ↦ (aimPQ_const_apply 1 (-2) n x).2
  refine ⟨hlam, hs, fun _ ↦ one_ne_zero,
    fun n x ↦ ⟨hp n x, by rw [hp n x]; exact one_pos⟩,
    fun n x ↦ ⟨hq n x, by rw [hq n x]; norm_num⟩,
    fun x hs ↦ by
      simp only [hp] at hs
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero),
    fun n x ↦ by
      rw [← aimPartDen_eq_aimLambda isOpen_univ hlam hs n
        (fun k _ t _ ↦ by rw [hq k t]; norm_num) (Set.mem_univ x)]
      simp only [hp, hq]; exact negTwo_partDen_ne_zero n,
    fun x ↦ by simp only [hp, hq]; exact negTwo_not_exists_tendsto,
    fun x ↦ by
      rw [show (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
          aimApprox (fun _ ↦ 1) (fun _ ↦ -2) from negTwo_aimRatio_eq x]
      exact negTwo_not_exists_tendsto⟩

private def fastGrowQ : ℕ → ℝ
  | 0 => 1
  | n + 1 => (4 : ℝ) ^ (2 * n + 1)

private lemma fastGrowQ_pos : ∀ n : ℕ, 0 < fastGrowQ n
  | 0 => one_pos
  | n + 1 => by dsimp only [fastGrowQ]; positivity

private lemma simpScale_fastGrowQ (p : ℕ → ℝ) :
    ∀ n : ℕ, (aimGenContFract p fastGrowQ).simpScale n = (4 : ℝ)⁻¹ ^ n
  | 0 => by simp [fastGrowQ]
  | n + 1 => by
    rw [aimGenContFract_simpScale_succ, simpScale_fastGrowQ p n]
    dsimp only [fastGrowQ]
    have hmul : (4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ (n + 1) := by
      rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_mul]
    rw [hmul, inv_pow]

/-- **Counterexample (divergent direction, positive `q`)**: the positive sequences `p n = 1` and
`q 0 = 1, q (n + 1) = 4^(2n + 1)` have divergent `∑ p n`, yet `aimApprox p q` diverges because the
gauge-scaled sequence `simpScale n * p n = 4⁻¹ ^ n` is summable. -/
theorem theorem_4_2_erratum_pos_q_divergent_counterexample :
    let p : ℕ → ℝ := fun _ ↦ 1
    let q : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => (4 : ℝ) ^ (2 * k + 1)
    (∀ n : ℕ, 0 < p n) ∧ (∀ n : ℕ, 0 < q n) ∧ ¬ Summable p ∧
      ¬ ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L) := by
  intro p q
  have hq_eq : q = fastGrowQ := funext fun n ↦ by cases n <;> rfl
  rw [hq_eq]
  refine ⟨fun _ ↦ one_pos, fastGrowQ_pos,
    fun hs ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero), ?_⟩
  rw [theorem_4_2_repaired_pos (fun _ ↦ one_pos) fastGrowQ_pos, not_not]
  have hfun : (fun n ↦ (aimGenContFract p fastGrowQ).simpScale n * p n) =
      fun n ↦ (4 : ℝ)⁻¹ ^ n := funext fun n ↦ by rw [simpScale_fastGrowQ, mul_one]
  rw [hfun]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private noncomputable def fastDecayQ : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((4 : ℝ) ^ (2 * n + 1))⁻¹

private lemma fastDecayQ_pos : ∀ n : ℕ, 0 < fastDecayQ n
  | 0 => one_pos
  | n + 1 => by dsimp only [fastDecayQ]; positivity

private lemma simpScale_fastDecayQ (p : ℕ → ℝ) :
    ∀ n : ℕ, (aimGenContFract p fastDecayQ).simpScale n = (4 : ℝ) ^ n
  | 0 => by simp [fastDecayQ]
  | n + 1 => by
    rw [aimGenContFract_simpScale_succ, simpScale_fastDecayQ p n]
    dsimp only [fastDecayQ]
    have hmul : (4 : ℝ) ^ n * ((4 : ℝ) ^ (2 * n + 1))⁻¹ = ((4 : ℝ) ^ (n + 1))⁻¹ := by
      rw [show 2 * n + 1 = n + (n + 1) by omega, pow_add, mul_inv,
        mul_inv_cancel_left₀ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]
    rw [hmul, inv_inv]

/-- **Counterexample (convergent direction, positive `q`)**: the positive sequences `p n = 2⁻¹ ^ n`
and `q 0 = 1, q (n + 1) = (4^(2n + 1))⁻¹` have summable `p`, yet `aimApprox p q` converges in `ℝ`
because the gauge-scaled sequence `simpScale n * p n = 2 ^ n` is not summable. -/
theorem theorem_4_2_erratum_pos_q_convergent_counterexample :
    let p : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
    let q : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => ((4 : ℝ) ^ (2 * k + 1))⁻¹
    (∀ n : ℕ, 0 < p n) ∧ (∀ n : ℕ, 0 < q n) ∧ Summable p ∧
      ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L) := by
  intro p q
  have hq_eq : q = fastDecayQ := funext fun n ↦ by cases n <;> rfl
  have hp_pos : ∀ n : ℕ, 0 < p n := fun n ↦ by dsimp only [p]; positivity
  rw [hq_eq]
  refine ⟨hp_pos, fastDecayQ_pos, summable_geometric_of_lt_one (by norm_num) (by norm_num), ?_⟩
  rw [theorem_4_2_repaired_pos hp_pos fastDecayQ_pos]
  have hfun : (fun n ↦ (aimGenContFract p fastDecayQ).simpScale n * p n) =
      fun n ↦ (2 : ℝ) ^ n := funext fun n ↦ by
    rw [simpScale_fastDecayQ]; dsimp only [p]; rw [← mul_pow]; norm_num
  rw [hfun]
  intro hs
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero
    fun n ↦ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-! ### 3. Pincherle's Criterion and Minimal-Solution Convergence -/

/-- Exact identification of `aimPartNumAux p q` with `DifferenceEquation.cfNum p q`. -/
theorem aimPartNumAux_eq_cfNum (p q : ℕ → ℝ) :
    ∀ k : ℕ, aimPartNumAux p q k = DifferenceEquation.cfNum p q k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [aimPartNumAux_succ_succ, DifferenceEquation.cfNum_succ_succ,
      aimPartNumAux_eq_cfNum p q (k + 1), aimPartNumAux_eq_cfNum p q k]

/-- Exact identification of `aimPartDenAux p q` with `DifferenceEquation.cfDen p q`. -/
theorem aimPartDenAux_eq_cfDen (p q : ℕ → ℝ) :
    ∀ k : ℕ, aimPartDenAux p q k = DifferenceEquation.cfDen p q k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [aimPartDenAux_succ_succ, DifferenceEquation.cfDen_succ_succ,
      aimPartDenAux_eq_cfDen p q (k + 1), aimPartDenAux_eq_cfDen p q k]

/-- Exact identification `aimApprox p q n = cfNum p q (n + 2) / cfDen p q (n + 2)`. -/
theorem aimApprox_eq_cfNum_div_cfDen (p q : ℕ → ℝ) (n : ℕ) :
    aimApprox p q n =
      DifferenceEquation.cfNum p q (n + 2) / DifferenceEquation.cfDen p q (n + 2) := by
  rw [aimApprox_def, aimPartNum_def, aimPartDen_def, aimPartNumAux_eq_cfNum, aimPartDenAux_eq_cfDen]

/-- **Repaired Pincherle criterion (forward direction)**: if `ψ` is a minimal solution of
`x (n + 2) = p n * x (n + 1) + q n * x n` with `ψ 0 ≠ 0`, then `aimPartDen p q n` is eventually
nonzero and `aimApprox p q n → -(ψ 1 / ψ 0)`. -/
theorem theorem_4_3_repaired_pincherle {p q ψ : ℕ → ℝ}
    (hψ : DifferenceEquation.IsMinimalSol p q ψ) (hψ0 : ψ 0 ≠ 0) :
    (∀ᶠ n in atTop, aimPartDen p q n ≠ 0) ∧
      Tendsto (aimApprox p q) atTop (𝓝 (-(ψ 1 / ψ 0))) := by
  obtain ⟨hden, hlim⟩ := DifferenceEquation.pincherle_tendsto_cf hψ hψ0
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hden
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [aimPartDen_def, aimPartDenAux_eq_cfDen]
    exact hN (n + 2) (by omega)
  · simpa only [← aimApprox_eq_cfNum_div_cfDen] using hlim

/-- **Pincherle criterion (converse direction)**: if `aimPartDen p q n` is eventually nonzero and
`aimApprox p q n → L`, then `n ↦ aimPartNumAux p q n - L * aimPartDenAux p q n` is a minimal
solution of `x (n + 2) = p n * x (n + 1) + q n * x n`. -/
theorem theorem_4_3_converse_pincherle {p q : ℕ → ℝ} {L : ℝ}
    (hden : ∀ᶠ n in atTop, aimPartDen p q n ≠ 0)
    (htend : Tendsto (aimApprox p q) atTop (𝓝 L)) :
    DifferenceEquation.IsMinimalSol p q
      (fun n ↦ aimPartNumAux p q n - L * aimPartDenAux p q n) := by
  have hden' : ∀ᶠ n in atTop, DifferenceEquation.cfDen p q n ≠ 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hden
    refine eventually_atTop.mpr ⟨N + 2, fun n hn ↦ ?_⟩
    have hm : n = (n - 2) + 2 := by omega
    rw [hm, ← aimPartDenAux_eq_cfDen, ← aimPartDen_def]
    exact hN (n - 2) (by omega)
  have htend' : Tendsto (fun n : ℕ ↦ DifferenceEquation.cfNum p q (n + 2) /
      DifferenceEquation.cfDen p q (n + 2)) atTop (𝓝 L) := by
    simpa only [← aimApprox_eq_cfNum_div_cfDen] using htend
  have hmin := DifferenceEquation.isMinimalSol_of_tendsto_cf hden' htend'
  have hfun : (fun n ↦ DifferenceEquation.cfNum p q n - L * DifferenceEquation.cfDen p q n) =
      fun n ↦ aimPartNumAux p q n - L * aimPartDenAux p q n :=
    funext fun n ↦ by rw [aimPartNumAux_eq_cfNum, aimPartDenAux_eq_cfDen]
  exact hfun ▸ hmin

/-- **Pointwise AIM ODE Pincherle criterion**: for smooth coefficients `lam₀, s₀` on an open set
`I` with nonvanishing `aimQ` on `I`, if at each `x ∈ ℐ ⊆ I` the recurrence for `(aimP, aimQ)` has a
minimal solution `ψ x` with `ψ x 0 ≠ 0`, then `aimLambda lam₀ s₀ n x` is eventually nonzero and
`aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x → -(ψ x 1 / ψ x 0)`. -/
theorem theorem_4_3_repaired_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    {ψ : ℝ → ℕ → ℝ}
    (hmin : ∀ x ∈ ℐ, DifferenceEquation.IsMinimalSol
      (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (ψ x))
    (hψ0 : ∀ x ∈ ℐ, ψ x 0 ≠ 0) :
    ∀ x ∈ ℐ,
      (∀ᶠ n in atTop, aimLambda lam₀ s₀ n x ≠ 0) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
          atTop (𝓝 (-(ψ x 1 / ψ x 0))) := by
  intro x hx
  have hxI : x ∈ I := hℐ hx
  obtain ⟨hden, hlim⟩ := theorem_4_3_repaired_pincherle (hmin x hx) (hψ0 x hx)
  refine ⟨?_, ?_⟩
  · filter_upwards [hden] with n hn
    rwa [← aimPartDen_eq_aimLambda hI hlam hs n (fun k _ ↦ hq_ne k) hxI]
  · have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
        aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) :=
      funext fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n (fun k _ ↦ hq_ne k) hxI).symm
    exact heq ▸ hlim

/-! ### 4. Pincherle Erratum Counterexamples -/

private noncomputable def psiZeroP : ℕ → ℝ
  | 0 => 1
  | 1 => 3 / 2
  | _ + 2 => 5 / 2

private lemma psiZeroP_pos : ∀ n : ℕ, 0 < psiZeroP n
  | 0 => by norm_num [psiZeroP]
  | 1 => by norm_num [psiZeroP]
  | _ + 2 => by norm_num [psiZeroP]

private lemma cfDen_psiZeroP :
    ∀ n : ℕ, DifferenceEquation.cfDen psiZeroP (fun _ ↦ -1) (n + 2) = (2 : ℝ)⁻¹ ^ n
  | 0 => by simp [psiZeroP]
  | 1 => by simp [psiZeroP]; norm_num
  | n + 2 => by
    rw [DifferenceEquation.cfDen_succ_succ, cfDen_psiZeroP (n + 1), cfDen_psiZeroP n]
    change (5 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) + -1 * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 2)
    rw [pow_succ, pow_succ, pow_succ]
    ring

private lemma cfNum_psiZeroP :
    ∀ n : ℕ, DifferenceEquation.cfNum psiZeroP (fun _ ↦ -1) (n + 2) =
      -(1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n - (2 / 3 : ℝ) * (2 : ℝ) ^ n
  | 0 => by simp [psiZeroP]; norm_num
  | 1 => by simp [psiZeroP]; norm_num
  | n + 2 => by
    rw [DifferenceEquation.cfNum_succ_succ, cfNum_psiZeroP (n + 1), cfNum_psiZeroP n]
    change (5 / 2 : ℝ) * (-(1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) - (2 / 3 : ℝ) * (2 : ℝ) ^ (n + 1)) +
        -1 * (-(1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ n - (2 / 3 : ℝ) * (2 : ℝ) ^ n) =
      -(1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 2) - (2 / 3 : ℝ) * (2 : ℝ) ^ (n + 2)
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]
    ring

private lemma aimApprox_psiZeroP (n : ℕ) :
    aimApprox psiZeroP (fun _ ↦ -1) n = -1 / 3 - (2 / 3 : ℝ) * (4 : ℝ) ^ n := by
  rw [aimApprox_eq_cfNum_div_cfDen, cfNum_psiZeroP n, cfDen_psiZeroP n]
  have hne : (2 : ℝ)⁻¹ ^ n ≠ 0 := by positivity
  have h4 : (2 : ℝ) ^ n / (2 : ℝ)⁻¹ ^ n = (4 : ℝ) ^ n := by
    rw [← div_pow]; norm_num
  rw [sub_div, mul_div_cancel_right₀ _ hne, mul_div_assoc, h4]
  ring

/-- **Counterexample refuting the `ψ_{-1} ≠ 0` hypothesis in Pincherle's theorem**: for
`p 0 = 1, p 1 = 3/2, p (n + 2) = 5/2` and `q ≡ -1`, `ψ = cfDen p q` is a minimal solution with
`ψ 0 = 0` (`ψ_{-2} = 0`) and `ψ 1 = 1 ≠ 0` (`ψ_{-1} ≠ 0`), yet
`aimApprox p q n = -1/3 - (2/3) * 4^n` diverges. -/
theorem theorem_4_3_erratum_psi_minus_one_counterexample :
    let p : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then 3 / 2 else 5 / 2
    let q : ℕ → ℝ := fun _ ↦ -1
    let ψ : ℕ → ℝ := DifferenceEquation.cfDen p q
    (∀ n : ℕ, 0 < p n) ∧ (∀ n : ℕ, q n ≠ 0) ∧
      DifferenceEquation.IsMinimalSol p q ψ ∧
      ψ 0 = 0 ∧ ψ 1 = 1 ∧ ψ 1 ≠ 0 ∧
      (∀ n : ℕ, aimApprox p q n = -1 / 3 - (2 / 3) * (4 : ℝ) ^ n) ∧
      ¬ ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L) := by
  intro p q ψ
  have hp_eq : p = psiZeroP := funext fun n ↦ by
    match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  have hq_eq : q = fun _ ↦ -1 := rfl
  change (∀ n : ℕ, 0 < p n) ∧ (∀ n : ℕ, q n ≠ 0) ∧
      DifferenceEquation.IsMinimalSol p q (DifferenceEquation.cfDen p q) ∧
      DifferenceEquation.cfDen p q 0 = 0 ∧ DifferenceEquation.cfDen p q 1 = 1 ∧
      DifferenceEquation.cfDen p q 1 ≠ 0 ∧
      (∀ n : ℕ, aimApprox p q n = -1 / 3 - (2 / 3) * (4 : ℝ) ^ n) ∧
      ¬ ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L)
  rw [hp_eq, hq_eq]
  have hA_neg : ∀ n : ℕ, DifferenceEquation.cfNum psiZeroP (fun _ ↦ -1) (n + 2) < 0 := fun n ↦ by
    rw [cfNum_psiZeroP n]
    have h1 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have hA_ev : ∀ᶠ n in atTop, DifferenceEquation.cfNum psiZeroP (fun _ ↦ -1) n ≠ 0 :=
    eventually_atTop.mpr ⟨2, fun n hn ↦ by
      have hm : n = (n - 2) + 2 := by omega
      rw [hm]; exact (hA_neg (n - 2)).ne⟩
  have hpow4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  have happrox_atBot : Tendsto (aimApprox psiZeroP (fun _ ↦ -1)) atTop atBot := by
    have hfun : aimApprox psiZeroP (fun _ ↦ -1) =
        fun n ↦ -1 / 3 + -((2 / 3 : ℝ) * (4 : ℝ) ^ n) :=
      funext fun n ↦ by rw [aimApprox_psiZeroP n]; ring
    rw [hfun]
    have h1 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (4 : ℝ) ^ n) atTop atTop :=
      hpow4.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
    have hneg : Tendsto (fun n : ℕ ↦ -((2 / 3 : ℝ) * (4 : ℝ) ^ n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    exact tendsto_const_nhds.add_atBot hneg
  have hratio_zero : Tendsto (fun n ↦ DifferenceEquation.cfDen psiZeroP (fun _ ↦ -1) n /
      DifferenceEquation.cfNum psiZeroP (fun _ ↦ -1) n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    have heq : (fun n ↦ DifferenceEquation.cfDen psiZeroP (fun _ ↦ -1) (n + 2) /
        DifferenceEquation.cfNum psiZeroP (fun _ ↦ -1) (n + 2)) =
        fun n ↦ (aimApprox psiZeroP (fun _ ↦ -1) n)⁻¹ := funext fun n ↦ by
      rw [aimApprox_eq_cfNum_div_cfDen, inv_div]
    rw [heq]
    exact happrox_atBot.inv_tendsto_atBot
  refine ⟨psiZeroP_pos, fun _ ↦ by norm_num,
    DifferenceEquation.isMinimalSol_of_tendsto_div_zero
      (DifferenceEquation.isOrderTwoSol_cfDen _ _) (DifferenceEquation.isOrderTwoSol_cfNum _ _)
      ⟨1, by simp⟩ hA_ev hratio_zero,
    rfl, rfl, one_ne_zero, aimApprox_psiZeroP, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atBot happrox_atBot L hL

private lemma aimPartNumAux_neg_left (p q : ℕ → ℝ) :
    ∀ k : ℕ, aimPartNumAux (fun j ↦ -p j) q k = (-1) ^ k * aimPartNumAux p q k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [aimPartNumAux_succ_succ, aimPartNumAux_succ_succ,
      aimPartNumAux_neg_left p q (k + 1), aimPartNumAux_neg_left p q k]
    rw [pow_succ, pow_succ]
    ring

private lemma aimPartDenAux_neg_left (p q : ℕ → ℝ) :
    ∀ k : ℕ, aimPartDenAux (fun j ↦ -p j) q k = (-1) ^ (k + 1) * aimPartDenAux p q k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [aimPartDenAux_succ_succ, aimPartDenAux_succ_succ,
      aimPartDenAux_neg_left p q (k + 1), aimPartDenAux_neg_left p q k]
    rw [pow_succ, pow_succ]
    ring

/-- Negating all partial denominators negates every continued-fraction approximant:
`aimApprox (-p) q n = -aimApprox p q n`. -/
theorem aimApprox_neg_left (p q : ℕ → ℝ) (n : ℕ) :
    aimApprox (fun j ↦ -p j) q n = -aimApprox p q n := by
  rw [aimApprox_def, aimApprox_def, aimPartNum_def, aimPartNum_def, aimPartDen_def, aimPartDen_def,
    aimPartNumAux_neg_left, aimPartDenAux_neg_left, pow_succ (-1 : ℝ) (n + 2)]
  have hne : (-1 : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_assoc, mul_div_mul_left _ _ hne, neg_one_mul, div_neg]

/-- **Counterexample refuting the limit sign and denominator-negation claims in Pincherle's limit**:
on the smooth golden-ratio AIM ODE `λ₀ ≡ 1, s₀ ≡ 1`, the unique minimal solution normalized by
`ψ 0 = 1` has `ψ 1 = (1 - √5) / 2`, whereas `aimS n x / aimLambda n x → (√5 - 1) / 2 = -ψ 1 ≠ ψ 1`
and the negated-denominator continued fraction `K(1 / -1)` converges to
`-(√5 - 1) / 2 ≠ (√5 - 1) / 2`. -/
theorem theorem_4_3_erratum_sign_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ 1
    let r₁ : ℝ := (1 - Real.sqrt 5) / 2
    let ψ : ℕ → ℝ := fun n ↦ r₁ ^ n
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, ∀ x : ℝ, aimP lam₀ s₀ n x = 1 ∧ aimQ lam₀ s₀ n x = 1) ∧
      DifferenceEquation.IsMinimalSol (fun _ ↦ 1) (fun _ ↦ 1) ψ ∧
      ψ 0 = 1 ∧ ψ 1 = (1 - Real.sqrt 5) / 2 ∧
      (∀ φ : ℕ → ℝ, DifferenceEquation.IsMinimalSol (fun _ ↦ 1) (fun _ ↦ 1) φ →
        φ 0 = 1 → φ = ψ) ∧
      (∀ x : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
        atTop (𝓝 ((Real.sqrt 5 - 1) / 2))) ∧
      (Real.sqrt 5 - 1) / 2 = -ψ 1 ∧ (Real.sqrt 5 - 1) / 2 ≠ ψ 1 ∧
      Tendsto (aimApprox (fun _ ↦ -1) (fun _ ↦ 1)) atTop (𝓝 (-((Real.sqrt 5 - 1) / 2))) ∧
      -((Real.sqrt 5 - 1) / 2) ≠ (Real.sqrt 5 - 1) / 2 := by
  intro lam₀ s₀ r₁ ψ
  let r₂ : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, hsqrt5_sq]
  have hr₁_sq : r₁ ^ 2 = r₁ + 1 := by
    dsimp only [r₁]
    linarith [show ((1 - Real.sqrt 5) / 2) ^ 2 = (1 - 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4
      by ring]
  have hr₂_sq : r₂ ^ 2 = r₂ + 1 := by
    dsimp only [r₂]
    linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4
      by ring]
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hψ_sol : DifferenceEquation.IsOrderTwoSol (fun _ ↦ 1) (fun _ ↦ 1) ψ := fun n ↦ by
    dsimp only [ψ]; rw [one_mul, one_mul, pow_add, hr₁_sq]; ring
  have hu_sol : DifferenceEquation.IsOrderTwoSol (fun _ ↦ 1) (fun _ ↦ 1) (fun n ↦ r₂ ^ n) :=
    fun n ↦ by dsimp only; rw [one_mul, one_mul, pow_add, hr₂_sq]; ring
  have hdiv_lt : ‖r₁ / r₂‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr₂_pos, div_lt_one hr₂_pos, abs_lt]
    dsimp only [r₁, r₂]; constructor <;> linarith
  have hdiv_tend : Tendsto (fun n ↦ ψ n / r₂ ^ n) atTop (𝓝 0) := by
    have hfun : (fun n ↦ ψ n / r₂ ^ n) = fun n ↦ (r₁ / r₂) ^ n :=
      funext fun n ↦ (div_pow r₁ r₂ n).symm
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hdiv_lt
  have hψ_min : DifferenceEquation.IsMinimalSol (fun _ ↦ 1) (fun _ ↦ 1) ψ :=
    DifferenceEquation.isMinimalSol_of_tendsto_div_zero hψ_sol hu_sol ⟨0, by simp [ψ]⟩
      (Eventually.of_forall fun n ↦ pow_ne_zero n hr₂_pos.ne') hdiv_tend
  have huniq : ∀ φ : ℕ → ℝ, DifferenceEquation.IsMinimalSol (fun _ ↦ 1) (fun _ ↦ 1) φ →
      φ 0 = 1 → φ = ψ := fun φ hφ hφ0 ↦ by
    obtain ⟨c, _, hc⟩ := hψ_min.unique_up_to_const hφ
    have hc1 : c = 1 := by
      have h0 := congrFun hc 0
      simp only [ψ, pow_zero, mul_one, hφ0] at h0
      exact h0.symm
    ext n; rw [congrFun hc n, hc1, one_mul]
  have hlim_approx : Tendsto (aimApprox (fun _ ↦ 1) (fun _ ↦ 1))
      atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := by
    have h := (theorem_4_3_repaired_pincherle hψ_min (by simp [ψ])).2
    have hval : -(ψ 1 / ψ 0) = (Real.sqrt 5 - 1) / 2 := by
      simp only [ψ, pow_one, pow_zero, div_one, r₁]; ring
    exact hval ▸ h
  have hlam : ContDiffOn ℝ ∞ lam₀ Set.univ := contDiffOn_const
  have hs : ContDiffOn ℝ ∞ s₀ Set.univ := contDiffOn_const
  have hp : ∀ n x, aimP lam₀ s₀ n x = 1 := fun n x ↦ (aimPQ_const_apply 1 1 n x).1
  have hq : ∀ n x, aimQ lam₀ s₀ n x = 1 := fun n x ↦ (aimPQ_const_apply 1 1 n x).2
  have hlim_aim : ∀ x : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x)
      atTop (𝓝 ((Real.sqrt 5 - 1) / 2)) := fun x ↦ by
    have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
        aimApprox (fun _ ↦ 1) (fun _ ↦ 1) := funext fun n ↦ by
      rw [← aimApprox_eq_aimRatio isOpen_univ hlam hs n
        (fun k _ t _ ↦ by rw [hq k t]; exact one_ne_zero) (Set.mem_univ x)]
      simp only [hp, hq]
    exact heq ▸ hlim_approx
  have hlim_neg : Tendsto (aimApprox (fun _ ↦ -1) (fun _ ↦ 1))
      atTop (𝓝 (-((Real.sqrt 5 - 1) / 2))) := by
    have heq : aimApprox (fun _ ↦ -1) (fun _ ↦ 1) =
        fun n ↦ -aimApprox (fun _ ↦ 1) (fun _ ↦ 1) n :=
      funext fun n ↦ aimApprox_neg_left (fun _ ↦ 1) (fun _ ↦ 1) n
    rw [heq]
    exact hlim_approx.neg
  refine ⟨hlam, hs, fun n x ↦ ⟨hp n x, hq n x⟩,
    hψ_min, by simp [ψ], by simp [ψ, r₁], huniq, hlim_aim,
    by simp only [ψ, pow_one, r₁]; ring,
    by simp only [ψ, pow_one, r₁]; linarith,
    hlim_neg, by linarith⟩

/-! ### 5. Unit-Numerator Bounds, Pringsheim Dominance, and AIM Difference Criteria -/

/-- Exact telescoping quadratic identity `B_n B_{n-1} = ∑_{k=0}^n p_k B_{k-1}^2` when `q ≡ 1`. -/
theorem aimPartDen_mul_prev_eq_sum_sq {p q : ℕ → ℝ} (hq : ∀ n : ℕ, q n = 1) :
    ∀ n : ℕ, aimPartDen p q n * aimPartDenAux p q (n + 1) =
      ∑ k ∈ Finset.range (n + 1), p k * (aimPartDenAux p q (k + 1)) ^ 2
  | 0 => by simp [aimPartDen_def, aimPartDenAux_succ_succ]
  | n + 1 => by
    rw [Finset.sum_range_succ, ← aimPartDen_mul_prev_eq_sum_sq hq n]
    simp only [aimPartDen_def]
    conv_lhs => rw [aimPartDenAux_succ_succ, hq (n + 1)]
    ring

/-- Under `1 ≤ p n` and `q n = 1`, every shifted denominator `aimPartDenAux p q (k + 1)` is at
least `1`. -/
theorem one_le_aimPartDenAux_succ {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 1 ≤ p n) (hq : ∀ n : ℕ, q n = 1) :
    ∀ k : ℕ, 1 ≤ aimPartDenAux p q (k + 1)
  | 0 => by simp
  | 1 => by simpa [aimPartDenAux_succ_succ] using hp 0
  | k + 2 => by
    rw [aimPartDenAux_succ_succ, hq (k + 1), one_mul]
    have h1 := one_le_aimPartDenAux_succ hp hq (k + 1)
    have h0 := one_le_aimPartDenAux_succ hp hq k
    nlinarith [hp (k + 1)]

/-- Lower bound `∑_{k=0}^n p_k ≤ B_n B_{n-1}` when `1 ≤ p n` and `q n = 1` for all `n`. -/
theorem sum_le_aimPartDen_mul_prev {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 1 ≤ p n) (hq : ∀ n : ℕ, q n = 1)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), p k ≤ aimPartDen p q n * aimPartDenAux p q (n + 1) := by
  rw [aimPartDen_mul_prev_eq_sum_sq hq n]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : 1 ≤ aimPartDenAux p q (k + 1) := one_le_aimPartDenAux_succ hp hq k
  have hsq : 1 ≤ (aimPartDenAux p q (k + 1)) ^ 2 := by nlinarith
  nlinarith [hp k]

/-- **Repaired unit-numerator criterion**: if `1 ≤ p n` and `q n = 1` for all `n`, then every
denominator `aimPartDen p q n` is positive, consecutive approximants satisfy
`|aimApprox p q (n + 1) - aimApprox p q n| ≤ 1 / (n + 2)` (and hence tend to `0`), and
`aimApprox p q` converges in `ℝ`. -/
theorem theorem_4_4_repaired_unit_q {p q : ℕ → ℝ} (hp : ∀ n : ℕ, 1 ≤ p n) (hq : ∀ n : ℕ, q n = 1) :
    (∀ n : ℕ, 0 < aimPartDen p q n) ∧
      (∀ n : ℕ, |aimApprox p q (n + 1) - aimApprox p q n| ≤ 1 / ((n : ℝ) + 2)) ∧
      Tendsto (fun n ↦ aimApprox p q (n + 1) - aimApprox p q n) atTop (𝓝 0) ∧
      ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L) := by
  have hden_pos : ∀ n : ℕ, 0 < aimPartDen p q n := fun n ↦ by
    rw [aimPartDen_def]
    exact lt_of_lt_of_le one_pos (one_le_aimPartDenAux_succ hp hq (n + 1))
  have hdiff_le : ∀ n : ℕ, |aimApprox p q (n + 1) - aimApprox p q n| ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    rw [aimApprox_sub_prev p q n (hden_pos n).ne' (hden_pos (n + 1)).ne']
    have hprod : ∏ j ∈ Finset.range (n + 2), q j = 1 :=
      Finset.prod_eq_one fun j _ ↦ hq j
    rw [hprod, mul_one, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos (hden_pos (n + 1)) (hden_pos n))]
    have hsum_ge : (n : ℝ) + 2 ≤ ∑ k ∈ Finset.range (n + 2), p k := by
      calc (n : ℝ) + 2 = ∑ _k ∈ Finset.range (n + 2), (1 : ℝ) := by
            simp [Finset.sum_const, Finset.card_range]
        _ ≤ ∑ k ∈ Finset.range (n + 2), p k := Finset.sum_le_sum fun k _ ↦ hp k
    have hden_ge : (n : ℝ) + 2 ≤ aimPartDen p q (n + 1) * aimPartDen p q n := by
      rw [aimPartDen_def p q n]
      exact hsum_ge.trans (sum_le_aimPartDen_mul_prev hp hq (n + 1))
    exact one_div_le_one_div_of_le (by positivity) hden_ge
  have hdiff_tend : Tendsto (fun n ↦ aimApprox p q (n + 1) - aimApprox p q n) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hupper : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd
    exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hdiff_le n) hupper
  have hconv : ∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L) := by
    have hq_eq : q = fun _ ↦ 1 := funext hq
    rw [hq_eq, theorem_4_2_repaired_const_q (fun n ↦ lt_of_lt_of_le one_pos (hp n)) one_pos]
    intro hs
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero hp
    linarith
  exact ⟨hden_pos, hdiff_le, hdiff_tend, hconv⟩

/-- **Pointwise AIM ODE unit-numerator criterion**: if `aimP ≥ 1` and `aimQ = 1` on `ℐ ⊆ I`, then
both the AIM difference condition and convergence of `aimS / aimLambda` hold pointwise on `ℐ`. -/
theorem theorem_4_4_repaired_unit_q_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    (hp : ∀ x ∈ ℐ, ∀ n : ℕ, 1 ≤ aimP lam₀ s₀ n x)
    (hq : ∀ x ∈ ℐ, ∀ n : ℕ, aimQ lam₀ s₀ n x = 1) :
    ∀ x ∈ ℐ,
      (∀ n : ℕ, |aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
        aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x| ≤ 1 / ((n : ℝ) + 2)) ∧
      Tendsto (fun n ↦ aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
        aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 0) ∧
      ∃ L : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 L) := by
  intro x hx
  have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
      aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) :=
    funext fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n (fun k _ ↦ hq_ne k) (hℐ hx)).symm
  obtain ⟨_, hbd, hdiff, hconv⟩ := theorem_4_4_repaired_unit_q (hp x hx) (hq x hx)
  exact ⟨fun n ↦ by simpa only [← congrFun heq] using hbd n,
    by simpa only [← congrFun heq] using hdiff,
    by simpa only [heq] using hconv⟩

/-- **Repaired Pringsheim criterion**: under Pringsheim dominance `|q n| + 1 ≤ |p n|` for all `n`,
`aimGenContFract p q` satisfies `GenContFract.IsPringsheim`, `aimApprox p q` converges in `ℝ`, and
consecutive approximant differences `aimApprox p q (n + 1) - aimApprox p q n` tend to `0`. -/
theorem theorem_4_4_repaired_pringsheim {p q : ℕ → ℝ} (hP : ∀ n : ℕ, |q n| + 1 ≤ |p n|) :
    (aimGenContFract p q).IsPringsheim ∧
      (∃ L : ℝ, Tendsto (aimApprox p q) atTop (𝓝 L)) ∧
      Tendsto (fun n ↦ aimApprox p q (n + 1) - aimApprox p q n) atTop (𝓝 0) := by
  have hg : (aimGenContFract p q).IsPringsheim := by
    rw [GenContFract.isPringsheim_iff]
    intro n gp hgp
    rw [aimGenContFract_s_get?, Option.some.injEq] at hgp
    subst hgp
    simpa only [Real.norm_eq_abs] using hP n
  have hlim : Tendsto (aimApprox p q) atTop
      (𝓝 ((aimGenContFract p q).h + ∑' i, (aimGenContFract p q).eulerTerm i)) := by
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hg.tendsto_convs
    exact hshift.congr fun N ↦ ((theorem_4_1_continuant_recurrence p q).2.2.2.2.2.1 N).symm
  refine ⟨hg, ⟨_, hlim⟩, ?_⟩
  simpa only [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hlim).sub hlim

/-- **Pointwise AIM ODE Pringsheim criterion**: for smooth coefficients `lam₀, s₀` on an open set
`I` with nonvanishing `aimQ` on `I`, at every point `x ∈ ℐ ⊆ I` satisfying Pringsheim dominance
`|aimQ n x| + 1 ≤ |aimP n x|`, both convergence of `aimS / aimLambda` and the AIM difference
condition hold. -/
theorem theorem_4_4_repaired_pringsheim_aim {I ℐ : Set ℝ} (hI : IsOpen I) (hℐ : ℐ ⊆ I)
    {lam₀ s₀ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam₀ I) (hs : ContDiffOn ℝ ∞ s₀ I)
    (hq_ne : ∀ k : ℕ, ∀ t ∈ I, aimQ lam₀ s₀ k t ≠ 0)
    (hP : ∀ x ∈ ℐ, ∀ n : ℕ, |aimQ lam₀ s₀ n x| + 1 ≤ |aimP lam₀ s₀ n x|) :
    ∀ x ∈ ℐ,
      (∃ L : ℝ, Tendsto (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 L)) ∧
        Tendsto (fun n ↦ aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
          aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 0) := by
  intro x hx
  have heq : (fun n ↦ aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
      aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) :=
    funext fun n ↦ (aimApprox_eq_aimRatio hI hlam hs n (fun k _ ↦ hq_ne k) (hℐ hx)).symm
  obtain ⟨_, hconv, hdiff⟩ := theorem_4_4_repaired_pringsheim (hP x hx)
  exact ⟨by simpa only [heq] using hconv, by simpa only [← congrFun heq] using hdiff⟩

/-! ### 6. Counterexamples to the Unguarded `p_n ≥ 1` AIM Difference Claim -/

/-- **Counterexample on the smooth AIM ODE `λ₀ ≡ 1, s₀ ≡ -2`**: every `x ∈ ℝ` satisfies
`1 ≤ aimP lam₀ s₀ n x` (with `aimQ lam₀ s₀ n x = -2 ≠ 0` and `aimLambda lam₀ s₀ n x ≠ 0`), yet the
consecutive differences of both `aimApprox` and `aimS / aimLambda` fail to tend to `0`. -/
theorem theorem_4_4_erratum_aim_ode_counterexample :
    let lam₀ : ℝ → ℝ := fun _ ↦ 1
    let s₀ : ℝ → ℝ := fun _ ↦ -2
    ContDiffOn ℝ ∞ lam₀ Set.univ ∧ ContDiffOn ℝ ∞ s₀ Set.univ ∧
      (∀ n : ℕ, ∀ x : ℝ, 1 ≤ aimP lam₀ s₀ n x) ∧
      (∀ n : ℕ, ∀ x : ℝ, aimQ lam₀ s₀ n x ≠ 0) ∧
      (∀ n : ℕ, ∀ x : ℝ, aimLambda lam₀ s₀ n x ≠ 0) ∧
      (∀ x : ℝ, ¬ Tendsto (fun n ↦
        aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) (n + 1) -
          aimApprox (fun k ↦ aimP lam₀ s₀ k x) (fun k ↦ aimQ lam₀ s₀ k x) n) atTop (𝓝 0)) ∧
      (∀ x : ℝ, ¬ Tendsto (fun n ↦
        aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
          aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) atTop (𝓝 0)) := by
  intro lam₀ s₀
  have hlam : ContDiffOn ℝ ∞ lam₀ Set.univ := contDiffOn_const
  have hs : ContDiffOn ℝ ∞ s₀ Set.univ := contDiffOn_const
  have hp : ∀ n x, aimP lam₀ s₀ n x = 1 := fun n x ↦ (aimPQ_const_apply 1 (-2) n x).1
  have hq : ∀ n x, aimQ lam₀ s₀ n x = -2 := fun n x ↦ (aimPQ_const_apply 1 (-2) n x).2
  refine ⟨hlam, hs,
    fun n x ↦ by rw [hp n x],
    fun n x ↦ by rw [hq n x]; norm_num,
    fun n x ↦ by
      rw [← aimPartDen_eq_aimLambda isOpen_univ hlam hs n
        (fun k _ t _ ↦ by rw [hq k t]; norm_num) (Set.mem_univ x)]
      simp only [hp, hq]; exact negTwo_partDen_ne_zero n,
    fun x ↦ by simp only [hp, hq]; exact negTwo_not_tendsto_diff,
    fun x ↦ by
      have hrat := negTwo_aimRatio_eq x
      have hdiff : (fun n ↦ aimS lam₀ s₀ (n + 1) x / aimLambda lam₀ s₀ (n + 1) x -
          aimS lam₀ s₀ n x / aimLambda lam₀ s₀ n x) =
          fun n ↦ aimApprox (fun _ ↦ 1) (fun _ ↦ -2) (n + 1) -
            aimApprox (fun _ ↦ 1) (fun _ ↦ -2) n :=
        funext fun n ↦ by rw [congrFun hrat (n + 1), congrFun hrat n]
      rw [hdiff]; exact negTwo_not_tendsto_diff⟩

/-- **Counterexample with positive non-unit `q`**: for `p n = 1` and
`q 0 = 1, q (n + 1) = 4^(2n + 1)`, both `1 ≤ p n` and `0 < q n` hold for all `n`, yet the even and
odd convergent subsequences have strictly separated limits, so
`aimApprox p q (n + 1) - aimApprox p q n` does not tend to `0`. -/
theorem theorem_4_4_erratum_pos_q_counterexample :
    let p : ℕ → ℝ := fun _ ↦ 1
    let q : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | k + 1 => (4 : ℝ) ^ (2 * k + 1)
    (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 0 < q n) ∧
      ¬ Tendsto (fun n ↦ aimApprox p q (n + 1) - aimApprox p q n) atTop (𝓝 0) := by
  intro p q
  have hq_eq : q = fastGrowQ := funext fun n ↦ by cases n <;> rfl
  rw [hq_eq]
  refine ⟨fun _ ↦ le_rfl, fastGrowQ_pos, ?_⟩
  let c := aimContFract (p := p) (q := fastGrowQ) (fun _ ↦ one_pos) fastGrowQ_pos
  have hsum : Summable (fun n ↦ (aimGenContFract p fastGrowQ).simpScale n * p n) := by
    have hfun : (fun n ↦ (aimGenContFract p fastGrowQ).simpScale n * p n) =
        fun n ↦ (4 : ℝ)⁻¹ ^ n := funext fun n ↦ by rw [simpScale_fastGrowQ, mul_one]
    rw [hfun]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlt : c.evenLimit < c.oddLimit :=
    ContFract.evenLimit_lt_oddLimit_of_summable
      (aimContFract_partDens_get? (fun _ ↦ one_pos) fastGrowQ_pos) hsum
  have heven : Tendsto (fun k ↦ aimApprox p fastGrowQ (2 * k + 1)) atTop (𝓝 c.evenLimit) := by
    have hfun : (fun k ↦ aimApprox p fastGrowQ (2 * k + 1)) =
        fun k ↦ (c : GenContFract ℝ).convs (2 * (k + 1)) := funext fun k ↦ by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact (aimContFract_convs_succ (fun _ ↦ one_pos) fastGrowQ_pos (2 * k + 1)).symm
    rw [hfun]
    exact c.tendsto_convs_even.comp (tendsto_add_atTop_nat 1)
  have hodd : Tendsto (fun k ↦ aimApprox p fastGrowQ (2 * k)) atTop (𝓝 c.oddLimit) := by
    have hfun : (fun k ↦ aimApprox p fastGrowQ (2 * k)) =
        fun k ↦ (c : GenContFract ℝ).convs (2 * k + 1) := funext fun k ↦
      (aimContFract_convs_succ (fun _ ↦ one_pos) fastGrowQ_pos (2 * k)).symm
    rw [hfun]
    exact c.tendsto_convs_odd
  intro hdiff
  have hsub : Tendsto (fun k ↦ aimApprox p fastGrowQ (2 * k + 1) - aimApprox p fastGrowQ (2 * k))
      atTop (𝓝 0) :=
    hdiff.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hzero : c.evenLimit - c.oddLimit = 0 := tendsto_nhds_unique (heven.sub hodd) hsub
  linarith

end Papers.arxiv_2303_03262
