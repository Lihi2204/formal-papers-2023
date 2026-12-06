module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On a
   conjecture of Levesque and Waldschmidt", arXiv:2306.11331, https://arxiv.org/abs/2306.11331v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2306_11331.Separation

import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
import PaperLib.NumberTheory.UnitEquation.SubsumPartition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finiteness for Fixed and Bounded Parameter `n`

Unconditional finiteness (under standard Lean axioms) of integer solutions `(x, y, s, t)` to the
twisted cubic Thue equation $|F(x, y; n, s, t)| = 1$ with $|y| \ge 2$ and $(s, t) \ne (0, 0)$ for
each fixed parameter $n \ge 2$, and the resulting uniform bound over all $3 \le n < N_0$, for
Tobias Hilgart and Volker Ziegler, *On a conjecture of Levesque and Waldschmidt*
(`arXiv:2306.11331`).

## Main declarations

* `Papers.arxiv_2306_11331.finite_solutions_fixed_n`: for every fixed integer $n \ge 2$, the set
  of solutions $(x, y, s, t) \in \mathbb{Z}^4$ of $|F(x, y; n, s, t)| = 1$ with $|y| \ge 2$ and
  $(s, t) \ne (0, 0)$ is finite, proved via the Evertse–Schlickewei–Schmidt theorem on the 6-term
  Siegel unit equation in the finitely generated subgroup
  $\Gamma_n = \langle -1, \lambda_0(n), \lambda_2(n) \rangle \le \mathbb{R}^\times$.
* `Papers.arxiv_2306_11331.exists_bound_of_lt_threshold`: for every integer threshold $N_0$,
  there exists $K > 0$ bounding $\max(|x|, |y|, n, |s|, |t|) < K$ uniformly over all solutions with
  $3 \le n < N_0$, $|y| \ge 2$, and $(s, t) \ne (0, 0)$.

## Source correspondence

* Section 1, Theorem 1 (small-$n$ regime $3 \le n < N_0(\varepsilon)$):
  `finite_solutions_fixed_n`, `exists_bound_of_lt_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_11331

/-! ### 1. Finitely Generated Unit Subgroup and 6-Term Siegel Terms -/

private noncomputable def uNeg : ℝˣ :=
  Units.mk0 (-1 : ℝ) (by norm_num)

private noncomputable def uRoot₀ (n : ℤ) (hn : 2 ≤ n) : ℝˣ :=
  Units.mk0 (root₀ n) (root₀_pos hn).ne'

private noncomputable def uRoot₁ (n : ℤ) (hn : 2 ≤ n) : ℝˣ :=
  Units.mk0 (root₁ n) (root₁_neg hn).ne

private noncomputable def uRoot₂ (n : ℤ) (hn : 2 ≤ n) : ℝˣ :=
  Units.mk0 (root₂ n) ((root₂_lt_neg_one hn).trans (by norm_num)).ne

private noncomputable def unitSubgroup (n : ℤ) (hn : 2 ≤ n) : Subgroup ℝˣ :=
  Subgroup.closure ({uNeg, uRoot₀ n hn, uRoot₂ n hn} : Set ℝˣ)

private lemma unitSubgroup_fg {n : ℤ} (hn : 2 ≤ n) : (unitSubgroup n hn).FG :=
  (Subgroup.fg_iff _).mpr ⟨{uNeg, uRoot₀ n hn, uRoot₂ n hn}, rfl, by simp⟩

private lemma uNeg_mem {n : ℤ} (hn : 2 ≤ n) : uNeg ∈ unitSubgroup n hn :=
  Subgroup.subset_closure (by simp)

private lemma uRoot₀_mem {n : ℤ} (hn : 2 ≤ n) : uRoot₀ n hn ∈ unitSubgroup n hn :=
  Subgroup.subset_closure (by simp)

private lemma uRoot₂_mem {n : ℤ} (hn : 2 ≤ n) : uRoot₂ n hn ∈ unitSubgroup n hn :=
  Subgroup.subset_closure (by simp)

private lemma uRoot₁_eq_inv_mul {n : ℤ} (hn : 2 ≤ n) :
    uRoot₁ n hn = (uRoot₀ n hn * uRoot₂ n hn)⁻¹ := by
  apply Units.ext
  simp only [uRoot₁, uRoot₀, uRoot₂, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_mul]
  exact eq_inv_of_mul_eq_one_left (by linarith [root_prod_eq_one hn])

private lemma uRoot₁_mem {n : ℤ} (hn : 2 ≤ n) : uRoot₁ n hn ∈ unitSubgroup n hn := by
  rw [uRoot₁_eq_inv_mul hn]
  exact inv_mem (mul_mem (uRoot₀_mem hn) (uRoot₂_mem hn))

private noncomputable def signUnit (ε : ℤ) : ℝˣ :=
  if ε = 1 then 1 else uNeg

private lemma signUnit_mem {n : ℤ} (hn : 2 ≤ n) (ε : ℤ) :
    signUnit ε ∈ unitSubgroup n hn := by
  unfold signUnit
  split_ifs
  · exact one_mem _
  · exact uNeg_mem hn

private lemma coe_signUnit {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ((signUnit ε : ℝˣ) : ℝ) = (ε : ℝ) := by
  rcases hε with rfl | rfl <;> simp [signUnit, uNeg]

private noncomputable def betaExp (n a b : ℤ) (i : Fin 3) : ℝ :=
  ![root₀ n ^ a * root₂ n ^ b,
    root₀ n ^ (-a + b) * root₂ n ^ (-a),
    root₀ n ^ (-b) * root₂ n ^ (a - b)] i

private lemma betaExp_ne_zero {n : ℤ} (hn : 2 ≤ n) (a b : ℤ) (i : Fin 3) :
    betaExp n a b i ≠ 0 := by
  have hr0 : root₀ n ≠ 0 := (root₀_pos hn).ne'
  have hr2 : root₂ n ≠ 0 := ((root₂_lt_neg_one hn).trans (by norm_num)).ne
  fin_cases i <;> exact mul_ne_zero (zpow_ne_zero _ hr0) (zpow_ne_zero _ hr2)

private noncomputable def betaExpUnit (n : ℤ) (hn : 2 ≤ n) (a b : ℤ) (i : Fin 3) : ℝˣ :=
  ![uRoot₀ n hn ^ a * uRoot₂ n hn ^ b,
    uRoot₀ n hn ^ (-a + b) * uRoot₂ n hn ^ (-a),
    uRoot₀ n hn ^ (-b) * uRoot₂ n hn ^ (a - b)] i

private lemma betaExpUnit_mem {n : ℤ} (hn : 2 ≤ n) (a b : ℤ) (i : Fin 3) :
    betaExpUnit n hn a b i ∈ unitSubgroup n hn := by
  fin_cases i <;>
    exact mul_mem (zpow_mem (uRoot₀_mem hn) _) (zpow_mem (uRoot₂_mem hn) _)

private lemma coe_betaExpUnit {n : ℤ} (hn : 2 ≤ n) (a b : ℤ) (i : Fin 3) :
    ((betaExpUnit n hn a b i : ℝˣ) : ℝ) = betaExp n a b i := by
  fin_cases i <;> simp [betaExpUnit, betaExp, uRoot₀, uRoot₂]

private noncomputable def alphaUnit (n : ℤ) (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) : ℝˣ :=
  ![uRoot₀ n hn ^ s * uRoot₁ n hn ^ t,
    uRoot₁ n hn ^ s * uRoot₂ n hn ^ t,
    uRoot₂ n hn ^ s * uRoot₀ n hn ^ t] i

private lemma alphaUnit_mem {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) :
    alphaUnit n hn s t i ∈ unitSubgroup n hn := by
  fin_cases i
  · exact mul_mem (zpow_mem (uRoot₀_mem hn) _) (zpow_mem (uRoot₁_mem hn) _)
  · exact mul_mem (zpow_mem (uRoot₁_mem hn) _) (zpow_mem (uRoot₂_mem hn) _)
  · exact mul_mem (zpow_mem (uRoot₂_mem hn) _) (zpow_mem (uRoot₀_mem hn) _)

private lemma coe_alphaUnit {n : ℤ} (hn : 2 ≤ n) (s t : ℤ) (i : Fin 3) :
    ((alphaUnit n hn s t i : ℝˣ) : ℝ) = alpha n s t i := by
  fin_cases i <;> simp [alphaUnit, uRoot₀, uRoot₁, uRoot₂]

private def betaIdx : Fin 6 → Fin 3 :=
  ![0, 0, 1, 1, 2, 2]

private def alphaIdx : Fin 6 → Fin 3 :=
  ![1, 2, 2, 0, 0, 1]

private def siegelCoeff : Fin 6 → ℝ :=
  ![1, -1, 1, -1, 1, -1]

private lemma siegelCoeff_ne_zero (i : Fin 6) : siegelCoeff i ≠ 0 := by
  fin_cases i <;> norm_num [siegelCoeff]

private def ExtSol (n : ℤ) : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  {q | |twistedThueForm n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1| = 1 ∧
    2 ≤ |q.1.2.1| ∧ (q.1.2.2.1 ≠ 0 ∨ q.1.2.2.2 ≠ 0) ∧
    (q.2.1 = 1 ∨ q.2.1 = -1) ∧
    ∀ i : Fin 3, beta n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1 i =
      (q.2.1 : ℝ) * betaExp n q.2.2.1 q.2.2.2 i}

private noncomputable def siegelUnit (n : ℤ) (hn : 2 ≤ n)
    (q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (i : Fin 6) : unitSubgroup n hn :=
  ⟨signUnit q.2.1 * betaExpUnit n hn q.2.2.1 q.2.2.2 (betaIdx i) *
      alphaUnit n hn q.1.2.2.1 q.1.2.2.2 (alphaIdx i),
    mul_mem (mul_mem (signUnit_mem hn _) (betaExpUnit_mem hn _ _ _)) (alphaUnit_mem hn _ _ _)⟩

private lemma coe_siegelUnit {n : ℤ} (hn : 2 ≤ n)
    (q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (i : Fin 6) :
    (((siegelUnit n hn q i : unitSubgroup n hn) : ℝˣ) : ℝ) =
      ((signUnit q.2.1 : ℝˣ) : ℝ) * betaExp n q.2.2.1 q.2.2.2 (betaIdx i) *
        alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx i) := by
  simp [siegelUnit, coe_betaExpUnit, coe_alphaUnit]

private lemma coe_siegelUnit_of_mem {n : ℤ} (hn : 2 ≤ n)
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSol n) (i : Fin 6) :
    (((siegelUnit n hn q i : unitSubgroup n hn) : ℝˣ) : ℝ) =
      beta n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1 (betaIdx i) *
        alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx i) := by
  rw [coe_siegelUnit, coe_signUnit hq.2.2.2.1, hq.2.2.2.2]

private lemma siegelUnit_ratio {n : ℤ} (hn : 2 ≤ n)
    (q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (p r : Fin 6) :
    (((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
        (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ) =
      (betaExp n q.2.2.1 q.2.2.2 (betaIdx p) / betaExp n q.2.2.1 q.2.2.2 (betaIdx r)) *
        (alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx p) / alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r)) := by
  rw [coe_siegelUnit, coe_siegelUnit]
  have hs : ((signUnit q.2.1 : ℝˣ) : ℝ) ≠ 0 := Units.ne_zero _
  have hb : betaExp n q.2.2.1 q.2.2.2 (betaIdx r) ≠ 0 := betaExp_ne_zero hn _ _ _
  have ha : alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r) ≠ 0 := alpha_ne_zero hn _ _ _
  field_simp

/-! ### 2. Injectivity and Solution Recovery Lemmas -/

private lemma log_abs_root_zpow_mul {n : ℤ} (hn : 2 ≤ n) (k l : ℤ) :
    Real.log |root₀ n ^ k * root₂ n ^ l| =
      (k : ℝ) * Real.log (root₀ n) + (l : ℝ) * Real.log |root₂ n| := by
  have hr0 : 0 < root₀ n := root₀_pos hn
  have hr2 : root₂ n ≠ 0 := ((root₂_lt_neg_one hn).trans (by norm_num)).ne
  rw [abs_mul, Real.log_mul (abs_ne_zero.mpr (zpow_ne_zero _ hr0.ne'))
    (abs_ne_zero.mpr (zpow_ne_zero _ hr2)), abs_zpow, abs_zpow, Real.log_zpow, Real.log_zpow,
    abs_of_pos hr0]

private lemma alpha_ratio_inj {n : ℤ} (hn : 2 ≤ n) {i j : Fin 3} (hij : i ≠ j) :
    Function.Injective (fun st : ℤ × ℤ ↦ alpha n st.1 st.2 i / alpha n st.1 st.2 j) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
  have hlog : Real.log |alpha n s₁ t₁ i / alpha n s₁ t₁ j| =
      Real.log |alpha n s₂ t₂ i / alpha n s₂ t₂ j| := congrArg (fun x ↦ Real.log |x|) h
  have hind := @log_simplestCubicRoot_int_linearIndependent n hn
  rw [← root₀_def, ← root₂_def] at hind
  have ha : ∀ (s t : ℤ) (k : Fin 3), |alpha n s t k| ≠ 0 :=
    fun s t k ↦ abs_ne_zero.mpr (alpha_ne_zero hn s t k)
  rw [abs_div, abs_div, Real.log_div (ha s₁ t₁ i) (ha s₁ t₁ j),
    Real.log_div (ha s₂ t₂ i) (ha s₂ t₂ j)] at hlog
  have h0₁ := log_abs_alpha_zero hn s₁ t₁
  have h1₁ := log_abs_alpha_one hn s₁ t₁
  have h2₁ := log_abs_alpha_two hn s₁ t₁
  have h0₂ := log_abs_alpha_zero hn s₂ t₂
  have h1₂ := log_abs_alpha_one hn s₂ t₂
  have h2₂ := log_abs_alpha_two hn s₂ t₂
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlog hij
  · exact (hij rfl).elim
  · obtain ⟨ha0, hb0⟩ := hind (a := 2 * (s₁ - s₂) - (t₁ - t₂)) (b := (s₁ - s₂) - 2 * (t₁ - t₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := (s₁ - s₂) - 2 * (t₁ - t₂)) (b := -(s₁ - s₂) - (t₁ - t₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := 2 * (s₁ - s₂) - (t₁ - t₂)) (b := (s₁ - s₂) - 2 * (t₁ - t₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · exact (hij rfl).elim
  · obtain ⟨ha0, hb0⟩ := hind (a := -(s₁ - s₂) - (t₁ - t₂)) (b := (t₁ - t₂) - 2 * (s₁ - s₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := (s₁ - s₂) - 2 * (t₁ - t₂)) (b := -(s₁ - s₂) - (t₁ - t₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := -(s₁ - s₂) - (t₁ - t₂)) (b := (t₁ - t₂) - 2 * (s₁ - s₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · exact (hij rfl).elim

private lemma alpha_two_cube_inv_inj {n : ℤ} (hn : 2 ≤ n) :
    Function.Injective
      (fun st : ℤ × ℤ ↦ alpha n st.1 st.2 0 * alpha n st.1 st.2 1 / alpha n st.1 st.2 2 ^ 2) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
  have hlog : Real.log |alpha n s₁ t₁ 0 * alpha n s₁ t₁ 1 / alpha n s₁ t₁ 2 ^ 2| =
      Real.log |alpha n s₂ t₂ 0 * alpha n s₂ t₂ 1 / alpha n s₂ t₂ 2 ^ 2| :=
    congrArg (fun x ↦ Real.log |x|) h
  have hform : ∀ s t : ℤ,
      Real.log |alpha n s t 0 * alpha n s t 1 / alpha n s t 2 ^ 2| =
        (-3 * (t : ℝ)) * Real.log (root₀ n) + (-3 * (s : ℝ)) * Real.log |root₂ n| := by
    intro s t
    have h0 := abs_ne_zero.mpr (alpha_ne_zero hn s t 0)
    have h1 := abs_ne_zero.mpr (alpha_ne_zero hn s t 1)
    have h2 := abs_ne_zero.mpr (alpha_ne_zero hn s t 2)
    rw [abs_div, abs_mul, abs_pow, Real.log_div (mul_ne_zero h0 h1) (pow_ne_zero 2 h2),
      Real.log_mul h0 h1, Real.log_pow, log_abs_alpha_zero hn s t, log_abs_alpha_one hn s t,
      log_abs_alpha_two hn s t]
    push_cast
    ring
  rw [hform, hform] at hlog
  have hind := @log_simplestCubicRoot_int_linearIndependent n hn
  rw [← root₀_def, ← root₂_def] at hind
  obtain ⟨ht0, hs0⟩ := hind (a := -3 * (t₁ - t₂)) (b := -3 * (s₁ - s₂)) (by push_cast; linarith)
  exact Prod.ext (by omega) (by omega)

private lemma betaExp_ratio_inj {n : ℤ} (hn : 2 ≤ n) {i j : Fin 3} (hij : i ≠ j) :
    Function.Injective (fun ab : ℤ × ℤ ↦ betaExp n ab.1 ab.2 i / betaExp n ab.1 ab.2 j) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hlog : Real.log |betaExp n a₁ b₁ i / betaExp n a₁ b₁ j| =
      Real.log |betaExp n a₂ b₂ i / betaExp n a₂ b₂ j| := congrArg (fun x ↦ Real.log |x|) h
  have hind := @log_simplestCubicRoot_int_linearIndependent n hn
  rw [← root₀_def, ← root₂_def] at hind
  have hb : ∀ (a b : ℤ) (k : Fin 3), |betaExp n a b k| ≠ 0 :=
    fun a b k ↦ abs_ne_zero.mpr (betaExp_ne_zero hn a b k)
  rw [abs_div, abs_div, Real.log_div (hb a₁ b₁ i) (hb a₁ b₁ j),
    Real.log_div (hb a₂ b₂ i) (hb a₂ b₂ j)] at hlog
  have h0₁ : Real.log |betaExp n a₁ b₁ 0| =
      (a₁ : ℝ) * Real.log (root₀ n) + (b₁ : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn a₁ b₁
  have h1₁ : Real.log |betaExp n a₁ b₁ 1| =
      ((-a₁ + b₁ : ℤ) : ℝ) * Real.log (root₀ n) + ((-a₁ : ℤ) : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn (-a₁ + b₁) (-a₁)
  have h2₁ : Real.log |betaExp n a₁ b₁ 2| =
      ((-b₁ : ℤ) : ℝ) * Real.log (root₀ n) + ((a₁ - b₁ : ℤ) : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn (-b₁) (a₁ - b₁)
  have h0₂ : Real.log |betaExp n a₂ b₂ 0| =
      (a₂ : ℝ) * Real.log (root₀ n) + (b₂ : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn a₂ b₂
  have h1₂ : Real.log |betaExp n a₂ b₂ 1| =
      ((-a₂ + b₂ : ℤ) : ℝ) * Real.log (root₀ n) + ((-a₂ : ℤ) : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn (-a₂ + b₂) (-a₂)
  have h2₂ : Real.log |betaExp n a₂ b₂ 2| =
      ((-b₂ : ℤ) : ℝ) * Real.log (root₀ n) + ((a₂ - b₂ : ℤ) : ℝ) * Real.log |root₂ n| :=
    log_abs_root_zpow_mul hn (-b₂) (a₂ - b₂)
  push_cast at h1₁ h2₁ h1₂ h2₂
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlog hij
  · exact (hij rfl).elim
  · obtain ⟨ha0, hb0⟩ := hind (a := 2 * (a₁ - a₂) - (b₁ - b₂)) (b := (a₁ - a₂) + (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := (a₁ - a₂) + (b₁ - b₂)) (b := -(a₁ - a₂) + 2 * (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := 2 * (a₁ - a₂) - (b₁ - b₂)) (b := (a₁ - a₂) + (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · exact (hij rfl).elim
  · obtain ⟨ha0, hb0⟩ := hind (a := -(a₁ - a₂) + 2 * (b₁ - b₂)) (b := -2 * (a₁ - a₂) + (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := (a₁ - a₂) + (b₁ - b₂)) (b := -(a₁ - a₂) + 2 * (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · obtain ⟨ha0, hb0⟩ := hind (a := -(a₁ - a₂) + 2 * (b₁ - b₂)) (b := -2 * (a₁ - a₂) + (b₁ - b₂))
      (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  · exact (hij rfl).elim

private def extProj (q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : (ℤ × ℤ) × ℤ × (ℤ × ℤ) :=
  ((q.1.2.2.1, q.1.2.2.2), q.2.1, q.2.2)

private lemma extProj_injOn {n : ℤ} (hn : 2 ≤ n) : Set.InjOn extProj (ExtSol n) := by
  rintro ⟨⟨x₁, y₁, s₁, t₁⟩, ⟨ε₁, a₁, b₁⟩⟩ h₁ ⟨⟨x₂, y₂, s₂, t₂⟩, ⟨ε₂, a₂, b₂⟩⟩ h₂ hEq
  simp only [extProj, Prod.mk.injEq] at hEq
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hEq
  have hb0 : beta n s₁ t₁ x₁ y₁ 0 = beta n s₁ t₁ x₂ y₂ 0 :=
    (h₁.2.2.2.2 0).trans (h₂.2.2.2.2 0).symm
  have hb1 : beta n s₁ t₁ x₁ y₁ 1 = beta n s₁ t₁ x₂ y₂ 1 :=
    (h₁.2.2.2.2 1).trans (h₂.2.2.2.2 1).symm
  simp only [beta_def] at hb0 hb1
  have hdiff : (alpha n s₁ t₁ 1 - alpha n s₁ t₁ 0) * ((y₁ : ℝ) - (y₂ : ℝ)) = 0 := by linarith
  have hne : alpha n s₁ t₁ 1 - alpha n s₁ t₁ 0 ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ absurd (alpha_injective hn h₁.2.2.1 heq) (by decide)
  have hy_real : (y₁ : ℝ) = (y₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hy : y₁ = y₂ := Int.cast_injective hy_real
  subst hy
  have hx_real : (x₁ : ℝ) = (x₂ : ℝ) := by linarith
  have hx : x₁ = x₂ := Int.cast_injective hx_real
  subst hx
  rfl

private lemma finite_of_st_and_ab_finite {n : ℤ} (hn : 2 ≤ n)
    {T : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))} (hT : T ⊆ ExtSol n)
    (hst : ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' T).Finite)
    (hab : ((fun q ↦ q.2.2) '' T).Finite) : T.Finite := by
  have hsign : ({1, -1} : Set ℤ).Finite := (Set.finite_singleton _).insert _
  refine Set.Finite.of_finite_image (f := extProj) ?_ ((extProj_injOn hn).mono hT)
  refine (hst.prod (hsign.prod hab)).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨⟨q, hq, rfl⟩, (hT hq).2.2.2.1, ⟨q, hq, rfl⟩⟩

/-! ### 3. 6-Term Siegel Equation and Partition Block Classification -/

private lemma siegel_sum_eq_zero {n : ℤ} (hn : 2 ≤ n)
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSol n) :
    ∑ i ∈ (Finset.univ : Finset (Fin 6)),
      siegelCoeff i * (((siegelUnit n hn q i : unitSubgroup n hn) : ℝˣ) : ℝ) = 0 := by
  have hvals : ∀ i : Fin 6,
      (((siegelUnit n hn q i : unitSubgroup n hn) : ℝˣ) : ℝ) =
        beta n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1 (betaIdx i) *
          alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx i) :=
    coe_siegelUnit_of_mem hn hq
  simp_rw [hvals]
  rw [Fin.sum_univ_six]
  have hs := eq_siegel n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1 0 1 2
  simp only [siegelCoeff, betaIdx, alphaIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linarith

private def ExtSolPart (n : ℤ) (hn : 2 ≤ n) (P : Finset (Finset (Fin 6))) :
    Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  {q ∈ ExtSol n |
    TauCeti.IsNondegenerateZeroSumPartition siegelCoeff
      (fun i ↦ (((siegelUnit n hn q i : unitSubgroup n hn) : ℝˣ) : ℝ)) Finset.univ P}

private lemma block_card_ge_two {n : ℤ} (hn : 2 ≤ n) {P : Finset (Finset (Fin 6))}
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSolPart n hn P)
    {B : Finset (Fin 6)} (hB : B ∈ P) : 2 ≤ B.card := by
  have hne : 1 ≤ B.card := Finset.Nonempty.card_pos (hq.2.nonempty_of_mem hB)
  by_contra hlt
  have hcard1 : B.card = 1 := by omega
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hsum := hq.2.sum_block_eq_zero hB
  rw [Finset.sum_singleton] at hsum
  exact mul_ne_zero (siegelCoeff_ne_zero p) (Units.ne_zero (siegelUnit n hn q p : ℝˣ)) hsum

private lemma fin6_opp_parity_cases {p r : Fin 6} (hpar : p.val % 2 ≠ r.val % 2) :
    (betaIdx p = betaIdx r ∧ alphaIdx p ≠ alphaIdx r) ∨
    (alphaIdx p = alphaIdx r ∧ betaIdx p ≠ betaIdx r) ∨
    (betaIdx p ≠ betaIdx r ∧ alphaIdx p = betaIdx r ∧ betaIdx p = alphaIdx r) := by
  fin_cases p <;> fin_cases r <;> simp_all [betaIdx, alphaIdx]

private lemma siegelCoeff_eq_neg_of_opp_parity {p r : Fin 6} (hpar : p.val % 2 ≠ r.val % 2) :
    siegelCoeff r = -siegelCoeff p := by
  fin_cases p <;> fin_cases r <;> simp_all [siegelCoeff]

private lemma x_ne_zero_of_mem_extSol {n : ℤ} (hn : 2 ≤ n)
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSol n) : q.1.1 ≠ 0 := by
  intro hx0
  have hF := hq.1
  rw [hx0, twistedThueForm_eq_mul_beta, beta_def, beta_def, beta_def] at hF
  have hprod : alpha n q.1.2.2.1 q.1.2.2.2 0 * alpha n q.1.2.2.1 q.1.2.2.2 1 *
      alpha n q.1.2.2.1 q.1.2.2.2 2 = 1 := by
    have hp := alpha_prod_eq_one hn q.1.2.2.1 q.1.2.2.2
    rwa [Fin.prod_univ_three] at hp
  have hcalc : ((0 : ℤ) - alpha n q.1.2.2.1 q.1.2.2.2 0 * (q.1.2.1 : ℝ)) *
      ((0 : ℤ) - alpha n q.1.2.2.1 q.1.2.2.2 1 * (q.1.2.1 : ℝ)) *
      ((0 : ℤ) - alpha n q.1.2.2.1 q.1.2.2.2 2 * (q.1.2.1 : ℝ)) =
      -(alpha n q.1.2.2.1 q.1.2.2.2 0 * alpha n q.1.2.2.1 q.1.2.2.2 1 *
        alpha n q.1.2.2.1 q.1.2.2.2 2) * (q.1.2.1 : ℝ) ^ 3 := by
    push_cast
    ring
  rw [hcalc, hprod, neg_one_mul, abs_neg, abs_pow] at hF
  have hy2 : (2 : ℝ) ≤ |(q.1.2.1 : ℝ)| := by exact_mod_cast hq.2.1
  have hy8 : (8 : ℝ) ≤ |(q.1.2.1 : ℝ)| ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ |(q.1.2.1 : ℝ)| ^ 3 := pow_le_pow_left₀ (by norm_num) hy2 3
  linarith

private def evenIdx : Finset (Fin 6) := {0, 2, 4}
private def oddIdx : Finset (Fin 6) := {1, 3, 5}

private lemma size_two_block_subset_parity {n : ℤ} (hn : 2 ≤ n) {P : Finset (Finset (Fin 6))}
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSolPart n hn P)
    {B : Finset (Fin 6)} (hB : B ∈ P) (hcard : B.card = 2) :
    B ⊆ evenIdx ∨ B ⊆ oddIdx := by
  obtain ⟨p, r, hpr, rfl⟩ := Finset.card_eq_two.mp hcard
  have hsum := hq.2.sum_block_eq_zero hB
  rw [Finset.sum_pair hpr] at hsum
  have hpar : p.val % 2 = r.val % 2 := by
    by_contra hne
    have hcoeff := siegelCoeff_eq_neg_of_opp_parity hne
    rw [hcoeff] at hsum
    have hfact : siegelCoeff p *
        ((((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) -
          (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ)) = 0 := by linarith
    have hueq : (((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) =
        (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left (siegelCoeff_ne_zero p))
    rw [coe_siegelUnit_of_mem hn hq.1, coe_siegelUnit_of_mem hn hq.1] at hueq
    rcases fin6_opp_parity_cases hne with ⟨hb, ha⟩ | ⟨ha, hb⟩ | ⟨hb, h1, h2⟩
    · rw [hb] at hueq
      have hβ : beta n q.1.2.2.1 q.1.2.2.2 q.1.1 q.1.2.1 (betaIdx r) ≠ 0 :=
        beta_ne_zero _ _ _ _ _ hq.1.1 _
      exact ha (alpha_injective hn hq.1.2.2.1 (mul_left_cancel₀ hβ hueq))
    · rw [ha] at hueq
      have hα : alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r) ≠ 0 := alpha_ne_zero hn _ _ _
      have hβeq := mul_right_cancel₀ hα hueq
      simp only [beta_def] at hβeq
      have hmul : (alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx r) -
          alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx p)) * (q.1.2.1 : ℝ) = 0 := by linarith
      have hsub : alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx r) -
          alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx p) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hb (alpha_injective hn hq.1.2.2.1 h).symm
      have hy0 : (q.1.2.1 : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_left hsub
      have hy2 : (2 : ℝ) ≤ |(q.1.2.1 : ℝ)| := by exact_mod_cast hq.1.2.1
      rw [hy0, abs_zero] at hy2
      linarith
    · rw [h1, h2] at hueq
      simp only [beta_def] at hueq
      have hmul : (q.1.1 : ℝ) * (alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx r) -
          alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx p)) = 0 := by rw [h2]; linarith
      have hsub : alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx r) -
          alpha n q.1.2.2.1 q.1.2.2.2 (betaIdx p) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hb (alpha_injective hn hq.1.2.2.1 h).symm
      have hx0 : (q.1.1 : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_right hsub
      exact x_ne_zero_of_mem_extSol hn hq.1 (Int.cast_eq_zero.mp hx0)
  have hmem : ∀ i : Fin 6, (i.val % 2 = 0 → i ∈ evenIdx) ∧ (i.val % 2 ≠ 0 → i ∈ oddIdx) := by
    intro i; fin_cases i <;> decide
  by_cases hp0 : p.val % 2 = 0
  · left
    intro i hi
    rcases Finset.mem_insert.mp hi with hi' | hi'
    · rw [hi']; exact (hmem p).1 hp0
    · rw [Finset.mem_singleton.mp hi']
      exact (hmem r).1 (hpar.symm.trans hp0)
  · right
    intro i hi
    rcases Finset.mem_insert.mp hi with hi' | hi'
    · rw [hi']; exact (hmem p).2 hp0
    · rw [Finset.mem_singleton.mp hi']
      exact (hmem r).2 (fun h ↦ hp0 (hpar.trans h))

private lemma exists_block_card_ge_three {n : ℤ} (hn : 2 ≤ n) {P : Finset (Finset (Fin 6))}
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSolPart n hn P) :
    ∃ B ∈ P, 3 ≤ B.card := by
  by_contra hall
  push Not at hall
  have hcard2 : ∀ B ∈ P, B.card = 2 := fun B hB ↦
    le_antisymm (Nat.lt_succ_iff.mp (hall B hB)) (block_card_ge_two hn hq hB)
  let Pe := P.filter (fun B ↦ B ⊆ evenIdx)
  let Po := P.filter (fun B ↦ B ⊆ oddIdx)
  have hPe_le : Pe.card ≤ 1 := by
    have hdisj : (Pe : Set (Finset (Fin 6))).PairwiseDisjoint id :=
      hq.2.pairwiseDisjoint.subset (Finset.filter_subset _ P)
    have hsub : Pe.biUnion id ⊆ evenIdx :=
      Finset.biUnion_subset.mpr fun B hB ↦ (Finset.mem_filter.mp hB).2
    have hsum : ∑ B ∈ Pe, B.card ≤ evenIdx.card := by
      have hcb := Finset.card_biUnion hdisj
      dsimp only [id_eq] at hcb
      rw [← hcb]
      exact Finset.card_le_card hsub
    have hconst : ∑ B ∈ Pe, B.card = 2 * Pe.card := by
      rw [Finset.sum_congr rfl fun B hB ↦ hcard2 B (Finset.mem_filter.mp hB).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hev : evenIdx.card = 3 := by decide
    omega
  have hPo_le : Po.card ≤ 1 := by
    have hdisj : (Po : Set (Finset (Fin 6))).PairwiseDisjoint id :=
      hq.2.pairwiseDisjoint.subset (Finset.filter_subset _ P)
    have hsub : Po.biUnion id ⊆ oddIdx :=
      Finset.biUnion_subset.mpr fun B hB ↦ (Finset.mem_filter.mp hB).2
    have hsum : ∑ B ∈ Po, B.card ≤ oddIdx.card := by
      have hcb := Finset.card_biUnion hdisj
      dsimp only [id_eq] at hcb
      rw [← hcb]
      exact Finset.card_le_card hsub
    have hconst : ∑ B ∈ Po, B.card = 2 * Po.card := by
      rw [Finset.sum_congr rfl fun B hB ↦ hcard2 B (Finset.mem_filter.mp hB).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hod : oddIdx.card = 3 := by decide
    omega
  have hPsub : P ⊆ Pe ∪ Po := fun B hB ↦ by
    rcases size_two_block_subset_parity hn hq hB (hcard2 B hB) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h⟩)
  have hPcard : P.card ≤ 2 :=
    (Finset.card_le_card hPsub).trans ((Finset.card_union_le Pe Po).trans (by omega))
  have htot : ∑ B ∈ P, B.card = 6 := by
    have hcb := Finset.card_biUnion hq.2.pairwiseDisjoint
    dsimp only [id_eq] at hcb
    rw [← hcb, hq.2.biUnion_eq]
    decide
  have hconst : ∑ B ∈ P, B.card = 2 * P.card := by
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma exists_ne_betaIdx_of_card_ge_three {B : Finset (Fin 6)} (hB : 3 ≤ B.card) :
    ∃ p ∈ B, ∃ r ∈ B, betaIdx p ≠ betaIdx r := by
  by_contra h
  push Not at h
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hsub : B ⊆ Finset.univ.filter (fun i : Fin 6 ↦ betaIdx i = betaIdx p₀) :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi p₀ hp₀⟩
  have hle : (Finset.univ.filter (fun i : Fin 6 ↦ betaIdx i = betaIdx p₀)).card ≤ 2 := by
    fin_cases p₀ <;> decide
  have := (Finset.card_le_card hsub).trans hle
  omega

private lemma exists_ne_alphaIdx_of_card_ge_three {B : Finset (Fin 6)} (hB : 3 ≤ B.card) :
    ∃ p ∈ B, ∃ r ∈ B, alphaIdx p ≠ alphaIdx r := by
  by_contra h
  push Not at h
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hsub : B ⊆ Finset.univ.filter (fun i : Fin 6 ↦ alphaIdx i = alphaIdx p₀) :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi p₀ hp₀⟩
  have hle : (Finset.univ.filter (fun i : Fin 6 ↦ alphaIdx i = alphaIdx p₀)).card ≤ 2 := by
    fin_cases p₀ <;> decide
  have := (Finset.card_le_card hsub).trans hle
  omega

private lemma block_card_ge_three_trichotomy {B : Finset (Fin 6)} (hB : 3 ≤ B.card) :
    (∃ p ∈ B, ∃ r ∈ B, betaIdx p = betaIdx r ∧ alphaIdx p ≠ alphaIdx r) ∨
    (∃ p ∈ B, ∃ r ∈ B, alphaIdx p = alphaIdx r ∧ betaIdx p ≠ betaIdx r) ∨
    B = evenIdx ∨ B = oddIdx := by
  by_cases hα : ∃ p ∈ B, ∃ r ∈ B, betaIdx p = betaIdx r ∧ alphaIdx p ≠ alphaIdx r
  · exact Or.inl hα
  by_cases hβ : ∃ p ∈ B, ∃ r ∈ B, alphaIdx p = alphaIdx r ∧ betaIdx p ≠ betaIdx r
  · exact Or.inr (Or.inl hβ)
  right; right
  have hinj : Set.InjOn betaIdx (B : Set (Fin 6)) := by
    intro p hp r hr hEq
    by_contra hne
    have hαne : alphaIdx p ≠ alphaIdx r := by
      revert hEq hne; fin_cases p <;> fin_cases r <;> decide
    exact hα ⟨p, hp, r, hr, hEq, hαne⟩
  have himg_card : (B.image betaIdx).card = B.card := Finset.card_image_of_injOn hinj
  have himg_univ : B.image betaIdx = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      have hle : (B.image betaIdx).card ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
      have h3 : Fintype.card (Fin 3) = 3 := by decide
      omega)
  have hhit0 : (0 : Fin 6) ∈ B ∨ (1 : Fin 6) ∈ B := by
    have : (0 : Fin 3) ∈ B.image betaIdx := himg_univ ▸ Finset.mem_univ 0
    obtain ⟨i, hiB, hi0⟩ := Finset.mem_image.mp this
    fin_cases i
    · exact Or.inl hiB
    · exact Or.inr hiB
    all_goals simp [betaIdx] at hi0
  have hhit1 : (2 : Fin 6) ∈ B ∨ (3 : Fin 6) ∈ B := by
    have : (1 : Fin 3) ∈ B.image betaIdx := himg_univ ▸ Finset.mem_univ 1
    obtain ⟨i, hiB, hi1⟩ := Finset.mem_image.mp this
    fin_cases i
    · simp [betaIdx] at hi1
    · simp [betaIdx] at hi1
    · exact Or.inl hiB
    · exact Or.inr hiB
    all_goals simp [betaIdx] at hi1
  have hhit2 : (4 : Fin 6) ∈ B ∨ (5 : Fin 6) ∈ B := by
    have : (2 : Fin 3) ∈ B.image betaIdx := himg_univ ▸ Finset.mem_univ 2
    obtain ⟨i, hiB, hi2⟩ := Finset.mem_image.mp this
    fin_cases i
    · simp [betaIdx] at hi2
    · simp [betaIdx] at hi2
    · simp [betaIdx] at hi2
    · simp [betaIdx] at hi2
    · exact Or.inl hiB
    · exact Or.inr hiB
  have hcard3 : B.card = 3 := by
    have hle : (B.image betaIdx).card ≤ 3 := by
      rw [himg_univ]; decide
    omega
  rcases hhit0 with h0 | h1
  · left
    have h5 : (5 : Fin 6) ∉ B := fun h5 ↦ hβ ⟨0, h0, 5, h5, by decide, by decide⟩
    have h4 : (4 : Fin 6) ∈ B := hhit2.resolve_right h5
    have h3 : (3 : Fin 6) ∉ B := fun h3 ↦ hβ ⟨3, h3, 4, h4, by decide, by decide⟩
    have h2 : (2 : Fin 6) ∈ B := hhit1.resolve_right h3
    have hsub : evenIdx ⊆ B := by
      intro i hi
      fin_cases i <;> simp_all [evenIdx]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)).symm
  · right
    have h2 : (2 : Fin 6) ∉ B := fun h2 ↦ hβ ⟨1, h1, 2, h2, by decide, by decide⟩
    have h3 : (3 : Fin 6) ∈ B := hhit1.resolve_left h2
    have h4 : (4 : Fin 6) ∉ B := fun h4 ↦ hβ ⟨3, h3, 4, h4, by decide, by decide⟩
    have h5 : (5 : Fin 6) ∈ B := hhit2.resolve_left h4
    have hsub : oddIdx ⊆ B := by
      intro i hi
      fin_cases i <;> simp_all [oddIdx]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)).symm

private lemma compl_mem_of_mem_card_three {n : ℤ} (hn : 2 ≤ n) {P : Finset (Finset (Fin 6))}
    {q : (ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} (hq : q ∈ ExtSolPart n hn P)
    {B : Finset (Fin 6)} (hB : B ∈ P) (hcard : B.card = 3) : Bᶜ ∈ P := by
  have hBc_card : Bᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Bᶜ.card)
  obtain ⟨C, hCP, hi₀C⟩ := (hq.2.mem_iff i₀).mp (Finset.mem_univ i₀)
  have hCB : C ≠ B := fun h ↦ (Finset.mem_compl.mp hi₀) (h ▸ hi₀C)
  have hCsub : C ⊆ Bᶜ := Finset.subset_compl_iff_disjoint_right.mpr
    (hq.2.pairwiseDisjoint hCP hB hCB)
  by_cases hCeq : C = Bᶜ
  · exact hCeq ▸ hCP
  · exfalso
    have hCge : 2 ≤ C.card := block_card_ge_two hn hq hCP
    have hClt : C.card < Bᶜ.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCsub, hCeq⟩)
    have hsdiff_card : (Bᶜ \ C).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCsub]; omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (Bᶜ \ C).card)
    obtain ⟨D, hDP, hj₀D⟩ := (hq.2.mem_iff j₀).mp (Finset.mem_univ j₀)
    have hDB : D ≠ B := fun h ↦ (Finset.mem_compl.mp (Finset.mem_sdiff.mp hj₀).1) (h ▸ hj₀D)
    have hDC : D ≠ C := fun h ↦ (Finset.mem_sdiff.mp hj₀).2 (h ▸ hj₀D)
    have hDsub : D ⊆ Bᶜ \ C := Finset.subset_sdiff.mpr
      ⟨Finset.subset_compl_iff_disjoint_right.mpr (hq.2.pairwiseDisjoint hDP hB hDB),
        hq.2.pairwiseDisjoint hDP hCP hDC⟩
    have hDge : 2 ≤ D.card := block_card_ge_two hn hq hDP
    have hDle : D.card ≤ (Bᶜ \ C).card := Finset.card_le_card hDsub
    omega

/-! ### 4. Ratio Finiteness, Partition Finiteness, and Main Theorems -/

private lemma ratio_image_finite {n : ℤ} (hn : 2 ≤ n) (P : Finset (Finset (Fin 6)))
    {B : Finset (Fin 6)} (hB : B ∈ P) {p r : Fin 6} (hp : p ∈ B) (hr : r ∈ B) :
    ((fun q ↦ (((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
        (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ)) '' ExtSolPart n hn P).Finite := by
  have hrat := TauCeti.hasFiniteNondegenerateHomogeneousRatios_of_fg (unitSubgroup_fg hn) B.card
  have hfin := hrat.finite_of_card_eq (ι := B) (Fintype.card_coe B)
    (α := fun i : B ↦ siegelCoeff i) (fun i ↦ siegelCoeff_ne_zero i) ⟨p, hp⟩ ⟨r, hr⟩
  refine hfin.subset ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨fun i : B ↦ siegelUnit n hn q i, hq.2.nondegenerate_of_mem hB, rfl⟩

private lemma finite_st_of_alpha_ratio_finite {n : ℤ} (hn : 2 ≤ n)
    {T : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))} {i j : Fin 3} (hij : i ≠ j)
    (hfin : ((fun q ↦ alpha n q.1.2.2.1 q.1.2.2.2 i / alpha n q.1.2.2.1 q.1.2.2.2 j) '' T).Finite) :
    ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' T).Finite := by
  refine Set.Finite.of_finite_image
    (f := fun st : ℤ × ℤ ↦ alpha n st.1 st.2 i / alpha n st.1 st.2 j) ?_
    (alpha_ratio_inj hn hij).injOn
  rwa [Set.image_image]

private lemma finite_ab_of_beta_ratio_finite {n : ℤ} (hn : 2 ≤ n)
    {T : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))} {i j : Fin 3} (hij : i ≠ j)
    (hfin : ((fun q ↦ betaExp n q.2.2.1 q.2.2.2 i / betaExp n q.2.2.1 q.2.2.2 j) '' T).Finite) :
    ((fun q ↦ q.2.2) '' T).Finite := by
  refine Set.Finite.of_finite_image
    (f := fun ab : ℤ × ℤ ↦ betaExp n ab.1 ab.2 i / betaExp n ab.1 ab.2 j) ?_
    (betaExp_ratio_inj hn hij).injOn
  rwa [Set.image_image]

private lemma finite_ab_of_st_finite_and_ratio {n : ℤ} (hn : 2 ≤ n)
    {T : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))} {p r : Fin 6} (hpr : betaIdx p ≠ betaIdx r)
    (hst : ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' T).Finite)
    (hrat : ((fun q ↦ (((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
        (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ)) '' T).Finite) :
    ((fun q ↦ q.2.2) '' T).Finite := by
  refine finite_ab_of_beta_ratio_finite hn hpr ?_
  have hαfin :
      ((fun st : ℤ × ℤ ↦ alpha n st.1 st.2 (alphaIdx r) / alpha n st.1 st.2 (alphaIdx p)) ''
        ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' T)).Finite :=
    hst.image _
  refine ((hrat.prod hαfin).image fun z : ℝ × ℝ ↦ z.1 * z.2).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨((((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
      (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ),
      alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r) / alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx p)),
    ⟨⟨q, hq, rfl⟩, ⟨(q.1.2.2.1, q.1.2.2.2), ⟨q, hq, rfl⟩, rfl⟩⟩, ?_⟩
  rw [siegelUnit_ratio hn q p r]
  have hαp : alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx p) ≠ 0 := alpha_ne_zero hn _ _ _
  have hαr : alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r) ≠ 0 := alpha_ne_zero hn _ _ _
  have hβr : betaExp n q.2.2.1 q.2.2.2 (betaIdx r) ≠ 0 := betaExp_ne_zero hn _ _ _
  field_simp

private lemma finite_st_of_ab_finite_and_ratio {n : ℤ} (hn : 2 ≤ n)
    {T : Set ((ℤ × ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))} {p r : Fin 6} (hpr : alphaIdx p ≠ alphaIdx r)
    (hab : ((fun q ↦ q.2.2) '' T).Finite)
    (hrat : ((fun q ↦ (((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
        (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ)) '' T).Finite) :
    ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' T).Finite := by
  refine finite_st_of_alpha_ratio_finite hn hpr ?_
  have hβfin :
      ((fun ab : ℤ × ℤ ↦ betaExp n ab.1 ab.2 (betaIdx r) / betaExp n ab.1 ab.2 (betaIdx p)) ''
        ((fun q ↦ q.2.2) '' T)).Finite :=
    hab.image _
  refine ((hrat.prod hβfin).image fun z : ℝ × ℝ ↦ z.1 * z.2).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨((((siegelUnit n hn q p : unitSubgroup n hn) : ℝˣ) : ℝ) /
      (((siegelUnit n hn q r : unitSubgroup n hn) : ℝˣ) : ℝ),
      betaExp n q.2.2.1 q.2.2.2 (betaIdx r) / betaExp n q.2.2.1 q.2.2.2 (betaIdx p)),
    ⟨⟨q, hq, rfl⟩, ⟨q.2.2, ⟨q, hq, rfl⟩, rfl⟩⟩, ?_⟩
  rw [siegelUnit_ratio hn q p r]
  have hβp : betaExp n q.2.2.1 q.2.2.2 (betaIdx p) ≠ 0 := betaExp_ne_zero hn _ _ _
  have hβr : betaExp n q.2.2.1 q.2.2.2 (betaIdx r) ≠ 0 := betaExp_ne_zero hn _ _ _
  have hαr : alpha n q.1.2.2.1 q.1.2.2.2 (alphaIdx r) ≠ 0 := alpha_ne_zero hn _ _ _
  field_simp

private lemma finite_extSolPart {n : ℤ} (hn : 2 ≤ n) (P : Finset (Finset (Fin 6))) :
    (ExtSolPart n hn P).Finite := by
  by_cases hne : (ExtSolPart n hn P).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨B, hBP, hB3⟩ := exists_block_card_ge_three hn hq₀
    have hsub : ExtSolPart n hn P ⊆ ExtSol n := fun _ hq ↦ hq.1
    rcases block_card_ge_three_trichotomy hB3 with
        ⟨p, hp, r, hr, hβeq, hαne⟩ | ⟨p, hp, r, hr, hαeq, hβne⟩ | hParity
    · have hst : ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' ExtSolPart n hn P).Finite := by
        refine finite_st_of_alpha_ratio_finite hn hαne ?_
        refine (ratio_image_finite hn P hBP hp hr).subset ?_
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        dsimp only
        rw [siegelUnit_ratio hn q p r, hβeq, div_self (betaExp_ne_zero hn _ _ _), one_mul]
      obtain ⟨p', hp', r', hr', hβne'⟩ := exists_ne_betaIdx_of_card_ge_three hB3
      have hab := finite_ab_of_st_finite_and_ratio hn hβne' hst
        (ratio_image_finite hn P hBP hp' hr')
      exact finite_of_st_and_ab_finite hn hsub hst hab
    · have hab : ((fun q ↦ q.2.2) '' ExtSolPart n hn P).Finite := by
        refine finite_ab_of_beta_ratio_finite hn hβne ?_
        refine (ratio_image_finite hn P hBP hp hr).subset ?_
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        dsimp only
        rw [siegelUnit_ratio hn q p r, hαeq, div_self (alpha_ne_zero hn _ _ _), mul_one]
      obtain ⟨p', hp', r', hr', hαne'⟩ := exists_ne_alphaIdx_of_card_ge_three hB3
      have hst := finite_st_of_ab_finite_and_ratio hn hαne' hab
        (ratio_image_finite hn P hBP hp' hr')
      exact finite_of_st_and_ab_finite hn hsub hst hab
    · have hBoth : evenIdx ∈ P ∧ oddIdx ∈ P := by
        rcases hParity with hBeven | hBodd
        · have hEvP : evenIdx ∈ P := hBeven ▸ hBP
          have hc := compl_mem_of_mem_card_three hn hq₀ hEvP (by decide)
          rw [show evenIdxᶜ = oddIdx by decide] at hc
          exact ⟨hEvP, hc⟩
        · have hOdP : oddIdx ∈ P := hBodd ▸ hBP
          have hc := compl_mem_of_mem_card_three hn hq₀ hOdP (by decide)
          rw [show oddIdxᶜ = evenIdx by decide] at hc
          exact ⟨hc, hOdP⟩
      have h02 := ratio_image_finite hn P hBoth.1 (p := 0) (r := 2) (by decide) (by decide)
      have h13 := ratio_image_finite hn P hBoth.2 (p := 1) (r := 3) (by decide) (by decide)
      have hst : ((fun q ↦ (q.1.2.2.1, q.1.2.2.2)) '' ExtSolPart n hn P).Finite := by
        refine Set.Finite.of_finite_image
          (f := fun st : ℤ × ℤ ↦
            alpha n st.1 st.2 0 * alpha n st.1 st.2 1 / alpha n st.1 st.2 2 ^ 2)
          ?_ (alpha_two_cube_inv_inj hn).injOn
        rw [Set.image_image]
        refine ((h02.prod h13).image fun z : ℝ × ℝ ↦ z.1 / z.2).subset ?_
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨((((siegelUnit n hn q 0 : unitSubgroup n hn) : ℝˣ) : ℝ) /
            (((siegelUnit n hn q 2 : unitSubgroup n hn) : ℝˣ) : ℝ),
            (((siegelUnit n hn q 1 : unitSubgroup n hn) : ℝˣ) : ℝ) /
            (((siegelUnit n hn q 3 : unitSubgroup n hn) : ℝˣ) : ℝ)),
          ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩, ?_⟩
        dsimp only
        rw [siegelUnit_ratio hn q 0 2, siegelUnit_ratio hn q 1 3]
        simp only [betaIdx, alphaIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hβ0 : betaExp n q.2.2.1 q.2.2.2 0 ≠ 0 := betaExp_ne_zero hn _ _ _
        have hβ1 : betaExp n q.2.2.1 q.2.2.2 1 ≠ 0 := betaExp_ne_zero hn _ _ _
        have hα0 : alpha n q.1.2.2.1 q.1.2.2.2 0 ≠ 0 := alpha_ne_zero hn _ _ _
        have hα2 : alpha n q.1.2.2.1 q.1.2.2.2 2 ≠ 0 := alpha_ne_zero hn _ _ _
        field_simp
      have hab := finite_ab_of_st_finite_and_ratio hn (p := 0) (r := 2) (by decide) hst h02
      exact finite_of_st_and_ab_finite hn hsub hst hab
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- For each fixed integer `n ≥ 2`, there are only finitely many integer tuples `(x, y, s, t)`
solving `|twistedThueForm n s t x y| = 1` with `|y| ≥ 2` and `(s, t) ≠ (0, 0)`. -/
theorem finite_solutions_fixed_n {n : ℤ} (hn : 2 ≤ n) :
    {p : ℤ × ℤ × ℤ × ℤ |
      |twistedThueForm n p.2.2.1 p.2.2.2 p.1 p.2.1| = 1 ∧
        2 ≤ |p.2.1| ∧ (p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0)}.Finite := by
  have hExt : (ExtSol n).Finite := by
    refine (Set.finite_iUnion fun P : Finset (Finset (Fin 6)) ↦ finite_extSolPart hn P).subset ?_
    intro q hq
    obtain ⟨P, hP⟩ := TauCeti.exists_isNondegenerateZeroSumPartition (siegel_sum_eq_zero hn hq)
    exact Set.mem_iUnion.mpr ⟨P, hq, hP⟩
  refine (hExt.image Prod.fst).subset ?_
  rintro ⟨x, y, s, t⟩ ⟨hF, hy, hst⟩
  obtain ⟨ε, a, b, hε, h0, h1, h2⟩ := beta_unit_zpow hn hF
  refine ⟨((x, y, s, t), (ε, a, b)), ⟨hF, hy, hst, hε, fun i ↦ ?_⟩, rfl⟩
  fin_cases i
  · simpa [betaExp, mul_assoc] using h0
  · simpa [betaExp, mul_assoc] using h1
  · simpa [betaExp, mul_assoc] using h2

/-- For every integer threshold `N₀`, there is a positive real bound `K` strictly exceeding
`max |x| (max |y| (max n (max |s| |t|)))` for every solution `(n, s, t, x, y)` of
`|twistedThueForm n s t x y| = 1` with `3 ≤ n < N₀`, `|y| ≥ 2`, and `(s, t) ≠ (0, 0)`. -/
theorem exists_bound_of_lt_threshold (N₀ : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n s t x y : ℤ}, 3 ≤ n → n < N₀ →
      |twistedThueForm n s t x y| = 1 → 2 ≤ |y| → (s ≠ 0 ∨ t ≠ 0) →
      max |(x : ℝ)| (max |(y : ℝ)| (max (n : ℝ) (max |(s : ℝ)| |(t : ℝ)|))) < K := by
  classical
  let allSol : Set (ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {q | 3 ≤ q.1 ∧ q.1 < N₀ ∧
      |twistedThueForm q.1 q.2.2.2.1 q.2.2.2.2 q.2.1 q.2.2.1| = 1 ∧
      2 ≤ |q.2.2.1| ∧ (q.2.2.2.1 ≠ 0 ∨ q.2.2.2.2 ≠ 0)}
  have hall : allSol.Finite := by
    have hfin : (⋃ n ∈ (Finset.Ico 3 N₀ : Set ℤ),
        (fun p : ℤ × ℤ × ℤ × ℤ ↦ (n, p)) ''
          {p : ℤ × ℤ × ℤ × ℤ |
            |twistedThueForm n p.2.2.1 p.2.2.2 p.1 p.2.1| = 1 ∧
              2 ≤ |p.2.1| ∧ (p.2.2.1 ≠ 0 ∨ p.2.2.2 ≠ 0)}).Finite :=
      (Finset.Ico 3 N₀).finite_toSet.biUnion fun n hn ↦ by
        have hn2 : 2 ≤ n := by
          have hmem := Finset.mem_Ico.mp (Finset.mem_coe.mp hn)
          omega
        exact (finite_solutions_fixed_n hn2).image (fun p ↦ (n, p))
    refine hfin.subset fun q hq ↦ ?_
    exact Set.mem_iUnion₂.mpr
      ⟨q.1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hq.1, hq.2.1⟩), q.2, hq.2.2, rfl⟩
  let f : ℤ × ℤ × ℤ × ℤ × ℤ → ℝ := fun q ↦
    max |(q.2.1 : ℝ)| (max |(q.2.2.1 : ℝ)|
      (max (q.1 : ℝ) (max |(q.2.2.2.1 : ℝ)| |(q.2.2.2.2 : ℝ)|)))
  let S : Finset ℝ := insert 0 (hall.toFinset.image f)
  refine ⟨S.max' (Finset.insert_nonempty _ _) + 1, ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ S.max' (Finset.insert_nonempty _ _) :=
      Finset.le_max' S 0 (Finset.mem_insert_self _ _)
    linarith
  · intro n s t x y hn3 hnlt hF hy hst
    have hmem : (n, x, y, s, t) ∈ hall.toFinset :=
      hall.mem_toFinset.mpr ⟨hn3, hnlt, hF, hy, hst⟩
    have hfmem : f (n, x, y, s, t) ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hmem)
    have hle : f (n, x, y, s, t) ≤ S.max' (Finset.insert_nonempty _ _) :=
      Finset.le_max' S _ hfmem
    linarith

end Papers.arxiv_2306_11331

end
