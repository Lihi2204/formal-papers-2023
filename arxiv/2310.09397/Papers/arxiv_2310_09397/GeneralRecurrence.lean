module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2310_09397.Model
public import Papers.arxiv_2310_09397.UniformPoly

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# General-Prior Bivariate Recurrence Polynomials, Line Restriction, and Root Interlacing

Formalizes Sections 3.2–3.4: bivariate recurrences `genR` and `genPShift` ($r_1 = \gamma$),
splitting (`P12`), curve/common-zero exclusions (`L14`, `L15`), restriction to
$\mathbf{x} = \gamma/2$ (`lineS`, `C21`, `T422`), and negative simple root interlacing (`lsn`,
`lem:int`) under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial

/-! ### Bivariate recurrences and change of variables -/

/-- Bivariate recurrence $r_0 = 1$, $r_1 = \gamma$,
$r_{n+2} = 2\mathbf{x}\,r_{n+1} - (\mathbf{x}^2 - \mathbf{y}) r_n$. -/
def genR (γ : ℝ) : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 1
  | 1 => MvPolynomial.C γ
  | n + 2 => 2 * MvPolynomial.X 0 * genR γ (n + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genR γ n

/-- Base case $r_0(\mathbf{x}, \mathbf{y}) = 1$. -/
@[simp] lemma genR_zero (γ : ℝ) : genR γ 0 = 1 := by rfl

/-- Base case $r_1(\mathbf{x}, \mathbf{y}) = \gamma$. -/
@[simp] lemma genR_one (γ : ℝ) : genR γ 1 = MvPolynomial.C γ := by rfl

/-- Three-term recurrence step for `genR`. -/
@[simp] lemma genR_succ_succ (γ : ℝ) (n : ℕ) : genR γ (n + 2) = 2 * MvPolynomial.X 0 *
    genR γ (n + 1) - (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genR γ n := by rfl

/-- Shifted sequence `genPShift γ k` representing $p_{k-1}(\mathbf{x}, \mathbf{y})$. -/
def genPShift (_γ : ℝ) : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 1
  | 1 => 2 * MvPolynomial.X 0
  | n + 2 => 2 * MvPolynomial.X 0 * genPShift _γ (n + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genPShift _γ n

/-- Base case $p_{-1}(\mathbf{x}, \mathbf{y}) = 1$. -/
@[simp] lemma genPShift_zero (γ : ℝ) : genPShift γ 0 = 1 := by rfl

/-- Base case $p_0(\mathbf{x}, \mathbf{y}) = 2\mathbf{x}$. -/
@[simp] lemma genPShift_one (γ : ℝ) : genPShift γ 1 = 2 * MvPolynomial.X 0 := by rfl

/-- Three-term recurrence step for `genPShift`. -/
@[simp] lemma genPShift_succ_succ (γ : ℝ) (n : ℕ) : genPShift γ (n + 2) = 2 * MvPolynomial.X 0 *
    genPShift γ (n + 1) - (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genPShift γ n := by rfl

/-- Change-of-variables map $(\alpha_0, \alpha_1, \pi) \mapsto (\mathbf{x}, \mathbf{y})$. -/
def genParamsOfModel (γ α₀ α₁ π : ℝ) : Fin 2 → ℝ :=
  ![γ - (2 * π - 1) * ((α₁ - α₀) / 2), ((α₁ - α₀) / 2) ^ 2]

/-- Unapplied formula for `genParamsOfModel`. -/
theorem genParamsOfModel_def : genParamsOfModel =
    fun γ α₀ α₁ π ↦ ![γ - (2 * π - 1) * ((α₁ - α₀) / 2), ((α₁ - α₀) / 2) ^ 2] := by rfl

/-- Evaluation of `genParamsOfModel`. -/
@[simp] theorem genParamsOfModel_apply (γ α₀ α₁ π : ℝ) : genParamsOfModel γ α₀ α₁ π =
    ![γ - (2 * π - 1) * ((α₁ - α₀) / 2), ((α₁ - α₀) / 2) ^ 2] := by rfl

/-- Hyperoctahedral flip invariance of `genParamsOfModel`. -/
theorem genParamsOfModel_flip (γ α₀ α₁ π : ℝ) :
    genParamsOfModel γ α₁ α₀ (1 - π) = genParamsOfModel γ α₀ α₁ π := by
  ext i; fin_cases i <;> simp <;> ring

/-- Invariance of `genParamsOfModel` under the full hyperoctahedral action. -/
theorem genParamsOfModel_hyperoctahedral {ℓ : ℕ} (γ : ℝ) (τ : Fin ℓ → Bool)
    (σ : Equiv.Perm (Fin ℓ)) (α : Fin ℓ → Bool → ℝ) (π : Fin ℓ → ℝ) (j : Fin ℓ) :
    genParamsOfModel γ (hyperoctahedralActAlpha τ σ α j false)
        (hyperoctahedralActAlpha τ σ α j true) (hyperoctahedralActPrior τ σ π j) =
      genParamsOfModel γ (α (σ j) false) (α (σ j) true) (π (σ j)) := by
  simp only [hyperoctahedralActAlpha_apply, hyperoctahedralActPrior_apply]
  cases τ (σ j); · rfl
  · simpa using genParamsOfModel_flip γ (α (σ j) false) (α (σ j) true) (π (σ j))

/-- Under `singleGeneralMoment α₀ α₁ π 1 = γ`, `singleGeneralMoment α₀ α₁ π n` equals
`MvPolynomial.eval (genParamsOfModel γ α₀ α₁ π) (genR γ n)`. -/
theorem singleGeneralMoment_eq_eval_genR {γ α₀ α₁ π : ℝ}
    (hγ : singleGeneralMoment α₀ α₁ π 1 = γ) (n : ℕ) : singleGeneralMoment α₀ α₁ π n =
      MvPolynomial.eval (genParamsOfModel γ α₀ α₁ π) (genR γ n) := by
  rw [singleGeneralMoment_eq] at hγ
  have hx : genParamsOfModel γ α₀ α₁ π 0 = (α₀ + α₁) / 2 := by
    simp only [genParamsOfModel_apply, Matrix.cons_val_zero]; rw [← hγ]; ring
  have hy : genParamsOfModel γ α₀ α₁ π 0 ^ 2 - genParamsOfModel γ α₀ α₁ π 1 = α₀ * α₁ := by
    rw [hx]; simp only [genParamsOfModel_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · simp [singleGeneralMoment_eq]
    · simp [singleGeneralMoment_eq]; simpa using hγ
    · rw [genR_succ_succ]; simp only [map_sub, map_mul, MvPolynomial.eval_ofNat,
        MvPolynomial.eval_X, map_pow]
      rw [hx, ← ih (n + 1) (by omega), ← ih n (by omega),
        show ((α₀ + α₁) / 2) ^ 2 - genParamsOfModel γ α₀ α₁ π 1 = α₀ * α₁ by simpa [hx] using hy,
        singleGeneralMoment_eq, singleGeneralMoment_eq, singleGeneralMoment_eq]; ring

/-- Product factorization of `generalMoment α π n` via `genR γ n`. -/
theorem generalMoment_eq_prod_genR {ℓ : ℕ} {α : Fin ℓ → Bool → ℝ} {π : Fin ℓ → ℝ} {γ : ℝ}
    (hγ : ∀ j, singleGeneralMoment (α j false) (α j true) (π j) 1 = γ) (n : ℕ) :
    generalMoment α π n = ∏ j : Fin ℓ,
      MvPolynomial.eval (genParamsOfModel γ (α j false) (α j true) (π j)) (genR γ n) := by
  rw [generalMoment_def]
  exact Finset.prod_congr rfl fun j _ ↦ singleGeneralMoment_eq_eval_genR (hγ j) n

/-- At $\mathbf{y} = 0$, `genParamsOfModel` forces $\mathbf{x} = \gamma$. -/
theorem genParamsOfModel_eq_of_snd_eq_zero {γ α₀ α₁ π : ℝ}
    (hy : genParamsOfModel γ α₀ α₁ π 1 = 0) : genParamsOfModel γ α₀ α₁ π 0 = γ := by
  simp [genParamsOfModel_apply] at hy; simp [genParamsOfModel_apply, hy]

/-- Inverse change of variables on $\{\mathbf{y} \ge 0\} \cap (\mathbf{y} = 0 \implies
\mathbf{x} = \gamma)$. -/
theorem exists_model_of_genParams (γ x y : ℝ) (hy : 0 ≤ y) (hy0 : y = 0 → x = γ) :
    ∃ α₀ α₁ π : ℝ, singleGeneralMoment α₀ α₁ π 1 = γ ∧
      genParamsOfModel γ α₀ α₁ π = ![x, y] := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · have hxγ := hy0 rfl; subst hxγ
    refine ⟨x, x, 1 / 2, by simp [singleGeneralMoment_eq]; ring, by ext i; fin_cases i <;> simp⟩
  · set d : ℝ := Real.sqrt y; have hd_ne : d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hypos)
    refine ⟨x - d, x + d, (d + γ - x) / (2 * d), by rw [singleGeneralMoment_eq]; field_simp; ring,
      ?_⟩
    rw [genParamsOfModel_apply]; ext i; fin_cases i
    · dsimp; field_simp; ring
    · dsimp; rw [show ((x + d - (x - d)) / 2) ^ 2 = d ^ 2 by ring, Real.sq_sqrt hy]

/-- Inverse change of variables for strictly positive $\mathbf{y} > 0$. -/
theorem exists_model_of_genParams_pos (γ x y : ℝ) (hy : 0 < y) : ∃ α₀ α₁ π : ℝ,
    singleGeneralMoment α₀ α₁ π 1 = γ ∧ genParamsOfModel γ α₀ α₁ π = ![x, y] :=
  exists_model_of_genParams γ x y (le_of_lt hy) fun h ↦ absurd h (ne_of_gt hy)

/-! ### Splitting identities and boundary counterexample -/

private lemma mvSplit_of_recurrence (f g : ℕ → MvPolynomial (Fin 2) ℝ) (hg0 : g 0 = 1)
    (hg1 : g 1 = 2 * MvPolynomial.X 0)
    (hf : ∀ n, f (n + 2) = 2 * MvPolynomial.X 0 * f (n + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * f n)
    (hg : ∀ n, g (n + 2) = 2 * MvPolynomial.X 0 * g (n + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * g n) :
    ∀ {k n : ℕ}, k + 2 ≤ n → f n = g (k + 1) * f (n - k - 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * g k * f (n - k - 2) := by
  intro k; induction k with
  | zero => intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            rw [zero_add, hg1, hg0, show m + 2 - 0 - 1 = m + 1 by omega,
              show m + 2 - 0 - 2 = m by omega, hf m]; ring
  | succ k ih =>
    intro n hn
    rw [ih (by omega), show n - k - 1 = (n - k - 3) + 2 by omega, hf,
      show (n - k - 3) + 1 = n - k - 2 by omega, hg, show n - (k + 1) - 1 = n - k - 2 by omega,
      show n - (k + 1) - 2 = n - k - 3 by omega]; ring

/-- Splitting identity for `genR` (`P12`) for $k + 2 \le n$. -/
theorem genR_split (γ : ℝ) {k n : ℕ} (hk : k + 2 ≤ n) :
    genR γ n = genPShift γ (k + 1) * genR γ (n - k - 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genPShift γ k * genR γ (n - k - 2) :=
  mvSplit_of_recurrence (genR γ) (genPShift γ) (genPShift_zero γ) (genPShift_one γ)
    (genR_succ_succ γ) (genPShift_succ_succ γ) hk

/-- Splitting identity for `genPShift` (`P12`) for $k + 1 \le n$. -/
theorem genPShift_split (γ : ℝ) {k n : ℕ} (hk : k + 1 ≤ n) :
    genPShift γ (n + 1) = genPShift γ (k + 1) * genPShift γ (n - k) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genPShift γ k * genPShift γ (n - k - 1) := by
  have h := mvSplit_of_recurrence (genPShift γ) (genPShift γ) (genPShift_zero γ)
    (genPShift_one γ) (genPShift_succ_succ γ) (genPShift_succ_succ γ)
    (show k + 2 ≤ n + 1 by omega)
  rwa [show n + 1 - k - 1 = n - k by omega, show n + 1 - k - 2 = n - k - 1 by omega] at h

/-- Boundary obstruction for `P12` at $k = n - 1$ when $\gamma \ne 2x$ and $y = x^2$. -/
theorem P12_boundary_counterexample {γ x y : ℝ} (hγ : γ ≠ 2 * x) (hy : y = x ^ 2) :
    ¬ ∃ rNeg1 : ℝ, γ = 2 * x * 1 - (x ^ 2 - y) * 1 * rNeg1 := by
  rintro ⟨rNeg1, h⟩; apply hγ; rw [hy] at h; linarith

/-- Concrete `P12` boundary witness at $\gamma = 1$, $(x, y) = (0, 0)$ via `genR` and
`genPShift`. -/
theorem P12_boundary_counterexample_concrete : ¬ ∃ rNeg1 : ℝ,
    MvPolynomial.eval ![0, 0] (genR 1 1) = MvPolynomial.eval ![0, 0] (genPShift 1 1 * genR 1 0 -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * genPShift 1 0 * MvPolynomial.C rNeg1) := by
  rintro ⟨rNeg1, h⟩; simp at h

/-! ### Curve and pairwise common-zero exclusions -/

/-- Exact evaluation of `genR γ n` along $\mathbf{x} = 0$. -/
theorem genR_eval_zero_left (γ y : ℝ) (n : ℕ) : MvPolynomial.eval ![0, y] (genR γ n) =
    if Even n then y ^ (n / 2) else γ * y ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n <;> [simp; simp; skip]
    rw [genR_succ_succ]; simp only [map_sub, map_mul, MvPolynomial.eval_ofNat,
      MvPolynomial.eval_X, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_mul,
      sub_neg_eq_add, zero_add, ih n (by omega),
      show Even (n + 2) ↔ Even n by simp [Nat.even_add], show (n + 2) / 2 = n / 2 + 1 by omega]
    by_cases hn : Even n <;> simp [hn, pow_succ']; ring

/-- Counterexample to the swapped parity cases in `L14` (`231012.tex:381-383`):
for $\gamma \ne 1$ and $y \ne 0$, $r_2(0, y) = y \ne \gamma y$ and $r_3(0, y) = \gamma y \ne y$. -/
theorem L14_parity_counterexample {γ y : ℝ} (hγ : γ ≠ 1) (hy : y ≠ 0) :
    MvPolynomial.eval ![0, y] (genR γ 2) ≠ γ * y ^ (2 / 2) ∧
      MvPolynomial.eval ![0, y] (genR γ 3) ≠ y ^ (3 / 2) := by
  simp only [genR_eval_zero_left, show Even 2 by decide, show ¬ Even 3 by decide, ↓reduceIte,
    Nat.reduceDiv, pow_one]
  exact ⟨fun h ↦ hγ (mul_right_cancel₀ hy (by simpa using h.symm)),
    fun h ↦ hγ (mul_right_cancel₀ hy (by simpa using h))⟩

/-- Evaluation of `genR γ n` along $\mathbf{y} = \mathbf{x}^2$ for $n \ge 1$. -/
theorem genR_eval_sq (γ x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.eval ![x, x ^ 2] (genR γ n) = γ * (2 * x) ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n <;> [omega; simp; skip]
    rw [genR_succ_succ]; simp only [map_sub, map_mul, MvPolynomial.eval_ofNat,
      MvPolynomial.eval_X, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      zero_mul, sub_zero]
    rw [ih (n + 1) (by omega) (by omega)]; simp [pow_succ']; ring

/-- Lemma `L14`: for $\gamma \ne 0$ and $i \ge 2$, the only zero of $r_i$ on $\mathbf{x} = 0$
or $\mathbf{x}^2 = \mathbf{y}$ is $(0, 0)$. -/
theorem L14_zeros_on_curves {γ x y : ℝ} (hγ : γ ≠ 0) {i : ℕ} (hi : 2 ≤ i)
    (hc : x = 0 ∨ x ^ 2 = y) (hz : MvPolynomial.eval ![x, y] (genR γ i) = 0) :
    x = 0 ∧ y = 0 := by
  rcases hc with rfl | hy
  · rw [genR_eval_zero_left] at hz
    by_cases hev : Even i <;> simp only [hev, ↓reduceIte, mul_eq_zero] at hz
    · exact ⟨rfl, eq_zero_of_pow_eq_zero hz⟩
    · exact ⟨rfl, eq_zero_of_pow_eq_zero (hz.resolve_left hγ)⟩
  · rw [← hy, genR_eval_sq γ x (by omega)] at hz
    have hx0 : x = 0 := by
      have := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hγ); linarith
    exact ⟨hx0, by simp [← hy, hx0]⟩

/-- Lemma `L15`: for $\gamma \ne 0$, no $(x, y) \ne (0, 0)$ annihilates $r_i$ and
$r_{i+1}$ or $r_{i+2}$. -/
theorem L15_no_nontrivial_common_zero {γ x y : ℝ} (hγ : γ ≠ 0) (i : ℕ)
    (h0 : MvPolynomial.eval ![x, y] (genR γ i) = 0)
    (h12 : MvPolynomial.eval ![x, y] (genR γ (i + 1)) = 0 ∨
      MvPolynomial.eval ![x, y] (genR γ (i + 2)) = 0) : x = 0 ∧ y = 0 := by
  by_contra hne
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i; · simp at h0
    · simp [hγ] at h0
    · have hx0 : x ≠ 0 := fun h ↦ hne (L14_zeros_on_curves hγ (by omega) (Or.inl h) h0)
      have hsq : x ^ 2 ≠ y := fun h ↦ hne (L14_zeros_on_curves hγ (by omega) (Or.inr h) h0)
      have h3 : MvPolynomial.eval ![x, y] (genR γ (i + 3)) = 0 := by
        rcases h12 with h3 | h4; · exact h3
        rw [genR_succ_succ] at h4; simp only [map_sub, map_mul, MvPolynomial.eval_ofNat,
          MvPolynomial.eval_X, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, h0, mul_zero,
          sub_zero] at h4
        exact (mul_eq_zero.mp h4).resolve_left fun h2 ↦ hx0 (by linarith)
      have h1 : MvPolynomial.eval ![x, y] (genR γ (i + 1)) = 0 := by
        rw [genR_succ_succ] at h3; simp only [map_sub, map_mul, MvPolynomial.eval_ofNat,
          MvPolynomial.eval_X, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, h0, mul_zero,
          zero_sub, neg_eq_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_left fun hsub ↦ hsq (sub_eq_zero.mp hsub)
      exact ih (i + 1) (by omega) h1 (Or.inl h0)

/-! ### Line restriction `lineS` and GCD theorem -/

/-- Univariate sequence $s_n(\mathbf{y}) \in \mathbb{R}[X]$ from $\mathbf{x} = \gamma / 2$. -/
def lineS (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => C γ * lineS γ (n + 1) - (C (γ ^ 2 / 4) - X) * lineS γ n

/-- Base case $s_0(\mathbf{y}) = 0$. -/
@[simp] lemma lineS_zero (γ : ℝ) : lineS γ 0 = 0 := by rfl

/-- Base case $s_1(\mathbf{y}) = 1$. -/
@[simp] lemma lineS_one (γ : ℝ) : lineS γ 1 = 1 := by rfl

/-- Three-term recurrence step for `lineS`. -/
@[simp] lemma lineS_succ_succ (γ : ℝ) (n : ℕ) :
    lineS γ (n + 2) = C γ * lineS γ (n + 1) - (C (γ ^ 2 / 4) - X) * lineS γ n := by rfl

private lemma mvEval_lineS_of_recurrence (γ y : ℝ) (f : ℕ → MvPolynomial (Fin 2) ℝ)
    (hf0 : MvPolynomial.eval ![γ / 2, y] (f 0) = (lineS γ 1).eval y)
    (hf1 : MvPolynomial.eval ![γ / 2, y] (f 1) = (lineS γ 2).eval y)
    (hrec : ∀ n, f (n + 2) = 2 * MvPolynomial.X 0 * f (n + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * f n) :
    ∀ {n : ℕ}, 1 ≤ n → MvPolynomial.eval ![γ / 2, y] (f (n - 1)) = (lineS γ n).eval y := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; rw [Nat.add_sub_cancel]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m; · exact hf0
    · exact hf1
    · have ih1 := ih (m + 1) (by omega); have ih0 := ih m (by omega)
      rw [hrec m, show m + 2 + 1 = (m + 1) + 2 by omega, lineS_succ_succ]
      simp only [map_sub, map_mul, MvPolynomial.eval_ofNat, MvPolynomial.eval_X, map_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih1, ih0]; ring

/-- Restriction of `genR γ (n - 1)` to $\mathbf{x} = \gamma / 2$ equals `(lineS γ n).eval y`. -/
theorem genR_eval_line (γ y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.eval ![γ / 2, y] (genR γ (n - 1)) = (lineS γ n).eval y :=
  mvEval_lineS_of_recurrence γ y (genR γ) (by simp) (by simp) (genR_succ_succ γ) hn

/-- Restriction of `genPShift γ (n - 1)` to $\mathbf{x} = \gamma / 2$ equals
`(lineS γ n).eval y`. -/
theorem genPShift_eval_line (γ y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    MvPolynomial.eval ![γ / 2, y] (genPShift γ (n - 1)) = (lineS γ n).eval y :=
  mvEval_lineS_of_recurrence γ y (genPShift γ) (by simp) (by simp; ring)
    (genPShift_succ_succ γ) hn

/-- Corollary `C21`: $s_n = s_k s_{n - k + 1} - (\gamma^2 / 4 - X) s_{k-1} s_{n - k}$. -/
theorem C21_lineS_split (γ : ℝ) {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    lineS γ n = lineS γ k * lineS γ (n - k + 1) -
      (C (γ ^ 2 / 4) - X) * lineS γ (k - 1) * lineS γ (n - k) := by
  refine Polynomial.funext fun y ↦ ?_
  have hsplit := congrArg (MvPolynomial.eval ![γ / 2, y])
    (genR_split γ (k := k - 2) (n := n - 1) (by omega))
  simp only [map_sub, map_mul, MvPolynomial.eval_X, map_pow, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hsplit
  rw [show k - 2 + 1 = k - 1 by omega, show n - 1 - (k - 2) - 1 = (n - k + 1) - 1 by omega,
    show n - 1 - (k - 2) - 2 = (n - k) - 1 by omega, show k - 2 = (k - 1) - 1 by omega,
    genR_eval_line γ y (by omega), genPShift_eval_line γ y (by omega),
    genR_eval_line γ y (by omega), genPShift_eval_line γ y (by omega),
    genR_eval_line γ y (by omega)] at hsplit
  simp only [eval_sub, eval_mul, eval_C, eval_X]; rw [hsplit]; ring

/-- Evaluation of $s_i$ at $\gamma^2 / 4$: $s_i(\gamma^2 / 4) = \gamma^{i-1}$ for $i \ge 1$. -/
theorem lineS_eval_sq_quarter (γ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (lineS γ i).eval (γ ^ 2 / 4) = γ ^ (i - 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i <;> [omega; simp; skip]
    rw [lineS_succ_succ]; simp only [eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul,
      sub_zero]
    rw [show i + 1 + 1 - 1 = i + 1 by omega, ih (i + 1) (by omega) (by omega),
      show i + 1 - 1 = i by omega, pow_succ']

private lemma isCoprime_C_sub_X_of_eval_ne_zero {a : ℝ} {p : ℝ[X]} (hp : p.eval a ≠ 0) :
    IsCoprime (C a - X) p := by
  have hcop := ((Polynomial.irreducible_X_sub_C a).isCoprime_or_dvd p).resolve_right
    (by rw [Polynomial.dvd_iff_isRoot]; exact hp)
  rw [show C a - X = -(X - C a) by ring]; exact hcop.neg_left

/-- Consecutive polynomials $s_i$ and $s_{i+1}$ are coprime in $\mathbb{R}[X]$ for $\gamma \ne 0$
and $i \ge 1$. -/
theorem lineS_coprime_succ {γ : ℝ} (hγ : γ ≠ 0) {i : ℕ} (hi : 1 ≤ i) :
    IsCoprime (lineS γ i) (lineS γ (i + 1)) := by
  induction i, hi using Nat.le_induction with
  | base => simp [isCoprime_one_left]
  | succ k hk ih =>
    rw [lineS_succ_succ]
    have hcop_line : IsCoprime (lineS γ (k + 1)) (C (γ ^ 2 / 4) - X) :=
      (isCoprime_C_sub_X_of_eval_ne_zero (by
        rw [lineS_eval_sq_quarter γ (by omega)]; exact pow_ne_zero _ hγ)).symm
    rcases hcop_line.mul_right ih.symm with ⟨a, b, hab⟩
    exact ⟨a + b * C γ, -b, by linear_combination hab⟩

private lemma T422_dvd_step {γ : ℝ} (hγ : γ ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 < b)
    (d : ℝ[X]) : (d ∣ lineS γ a ∧ d ∣ lineS γ b) ↔ (d ∣ lineS γ a ∧ d ∣ lineS γ (b - a)) := by
  have hsplit := C21_lineS_split γ (k := a + 1) (n := b) (by omega) (by omega)
  rw [show b - (a + 1) + 1 = b - a by omega, show a + 1 - 1 = a by omega,
    show b - (a + 1) = b - a - 1 by omega] at hsplit
  refine ⟨fun ⟨hda, hdb⟩ ↦ ⟨hda, ?_⟩, fun ⟨hda, hdba⟩ ↦ ⟨hda, ?_⟩⟩
  · have hmul : d ∣ lineS γ (a + 1) * lineS γ (b - a) := by
      rw [show lineS γ (a + 1) * lineS γ (b - a) = lineS γ b +
        (C (γ ^ 2 / 4) - X) * lineS γ a * lineS γ (b - a - 1) by linear_combination -hsplit]
      exact dvd_add hdb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hda _) _)
    rcases lineS_coprime_succ hγ ha with ⟨u, v, huv⟩; rcases hda with ⟨c, hc⟩
    exact IsCoprime.dvd_of_dvd_mul_left
      ⟨u * c, v, by rw [mul_assoc, mul_comm c d, ← hc, huv]⟩ hmul
  · rw [hsplit]; exact dvd_sub (dvd_mul_of_dvd_right hdba _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hda _) _)

private lemma nat_gcd_sub_eq {a b : ℕ} (hab : a ≤ b) : Nat.gcd a b = Nat.gcd a (b - a) :=
  Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left a b) (Nat.dvd_sub (Nat.gcd_dvd_right a b)
    (Nat.gcd_dvd_left a b))) (Nat.dvd_gcd (Nat.gcd_dvd_left a (b - a)) (by
      simpa [Nat.sub_add_cancel hab] using Nat.dvd_add (Nat.gcd_dvd_right a (b - a))
        (Nat.gcd_dvd_left a (b - a))))

/-- Theorem `T422` (divisibility form): $d \mid s_i \land d \mid s_j \iff d \mid s_{\gcd(i, j)}$
for $\gamma \ne 0$. -/
theorem T422_dvd_iff {γ : ℝ} (hγ : γ ≠ 0) (i j : ℕ) (d : ℝ[X]) :
    d ∣ lineS γ i ∧ d ∣ lineS γ j ↔ d ∣ lineS γ (Nat.gcd i j) := by
  have hsucc : ∀ a, 1 ≤ a → (d ∣ lineS γ a ∧ d ∣ lineS γ (a + 1) ↔ d ∣ 1) := fun a ha ↦
    ⟨fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ by
      rcases lineS_coprime_succ hγ ha with ⟨u, v, huv⟩
      exact ⟨u * c₁ + v * c₂, by rw [← huv, hc₁, hc₂]; ring⟩,
    fun h1 ↦ ⟨h1.trans (one_dvd _), h1.trans (one_dvd _)⟩⟩
  induction hsum : i + j using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    subst hsum; rcases eq_or_ne i 0 with rfl | hi0; · simp
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    rcases lt_trichotomy i j with hij | rfl | hij
    · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hij2
      · simpa using hsucc i (by omega)
      · rw [T422_dvd_step hγ (by omega) hij2 d, nat_gcd_sub_eq (le_of_lt hij)]
        exact ih (i + (j - i)) (by omega) i (j - i) rfl
    · simp
    · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with rfl | hji2
      · rw [and_comm, Nat.gcd_comm]; simpa using hsucc j (by omega)
      · rw [and_comm, T422_dvd_step hγ (by omega) hji2 d, Nat.gcd_comm,
          nat_gcd_sub_eq (le_of_lt hij)]
        exact ih (j + (i - j)) (by omega) j (i - j) rfl

/-- Theorem `T422`: `EuclideanDomain.gcd (lineS γ i) (lineS γ j)` is associated to
`lineS γ (Nat.gcd i j)` in $\mathbb{R}[X]$ for $\gamma \ne 0$. -/
theorem T422_associated_gcd_lineS {γ : ℝ} (hγ : γ ≠ 0) (i j : ℕ) :
    Associated (EuclideanDomain.gcd (lineS γ i) (lineS γ j)) (lineS γ (Nat.gcd i j)) := by
  refine associated_of_dvd_dvd ((T422_dvd_iff hγ i j _).mp
    ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩) ?_
  obtain ⟨h1, h2⟩ := (T422_dvd_iff hγ i j _).mpr dvd_rfl; exact EuclideanDomain.dvd_gcd h1 h2

/-! ### Degree, zero evaluation, leading coefficient sign, and root interlacing -/

/-- Lemma `lsn` (zero evaluation): $s_n(0) = n (\gamma / 2)^{n - 1}$. -/
theorem lsn_eval_zero (γ : ℝ) (n : ℕ) : (lineS γ n).eval 0 = (n : ℝ) * (γ / 2) ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n <;> [simp; simp; (simp; ring); skip]
    rw [show n + 3 = (n + 1) + 2 by omega, lineS_succ_succ]
    simp only [eval_sub, eval_mul, eval_C, eval_X, sub_zero, ih (n + 2) (by omega),
      ih (n + 1) (by omega), show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega,
      show n + 3 - 1 = n + 2 by omega]
    push_cast; rw [show (γ / 2) ^ (n + 2) = (γ / 2) ^ 2 * (γ / 2) ^ n by ring,
      show (γ / 2) ^ (n + 1) = (γ / 2) * (γ / 2) ^ n by ring]; ring

private lemma lsn_natDegree_and_topCoeff_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (lineS γ n).natDegree = (n - 1) / 2 ∧ 0 < (lineS γ n).coeff ((n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m <;> [omega; simp; simp [hγ]; skip]
    obtain ⟨hdeg1, htc1⟩ := ih (m + 2) (by omega) (by omega)
    obtain ⟨hdeg0, htc0⟩ := ih (m + 1) (by omega) (by omega)
    have hcoeff_rec : ∀ k, (lineS γ (m + 3)).coeff k = γ * (lineS γ (m + 2)).coeff k +
        (if k = 0 then 0 else (lineS γ (m + 1)).coeff (k - 1)) -
        (γ ^ 2 / 4) * (lineS γ (m + 1)).coeff k := fun k ↦ by
      rw [show m + 3 = (m + 1) + 2 by omega, lineS_succ_succ, coeff_sub, coeff_C_mul,
        sub_mul, coeff_sub, coeff_C_mul]; rcases k with _ | k <;> [simp; (simp; ring)]
    have hle_deg : (lineS γ (m + 3)).natDegree ≤ (m + 2) / 2 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [hcoeff_rec,
          coeff_eq_zero_of_natDegree_lt (by omega : (lineS γ (m + 2)).natDegree < k),
          coeff_eq_zero_of_natDegree_lt (by omega : (lineS γ (m + 1)).natDegree < k),
          coeff_eq_zero_of_natDegree_lt (by omega : (lineS γ (m + 1)).natDegree < k - 1)]; simp
    have htop_pos : 0 < (lineS γ (m + 3)).coeff ((m + 2) / 2) := by
      rw [hcoeff_rec, ite_eq_right_iff.mpr (fun h ↦ by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : (lineS γ (m + 1)).natDegree < (m + 2) / 2),
        mul_zero, sub_zero]
      rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show (j + j + 2) / 2 = j + 1 by omega,
          coeff_eq_zero_of_natDegree_lt (by omega : (lineS γ (j + j + 2)).natDegree < j + 1),
          mul_zero, zero_add, Nat.add_sub_cancel]
        rwa [show (j + j + 1 - 1) / 2 = j by omega] at htc0
      · rw [show (2 * j + 1 + 2) / 2 = j + 1 by omega, Nat.add_sub_cancel]
        rw [show (2 * j + 1 + 2 - 1) / 2 = j + 1 by omega] at htc1
        exact add_pos (mul_pos hγ htc1)
          (by rwa [show (2 * j + 1 + 1 - 1) / 2 = j by omega] at htc0)
    rw [show m + 3 - 1 = m + 2 by omega]
    exact ⟨le_antisymm hle_deg (le_natDegree_of_ne_zero (ne_of_gt htop_pos)), htop_pos⟩

/-- Lemma `lsn` (degree): $\deg s_n = \lfloor (n - 1) / 2 \rfloor$ for $\gamma > 0$, $n \ge 1$. -/
theorem lsn_natDegree {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (lineS γ n).natDegree = (n - 1) / 2 := (lsn_natDegree_and_topCoeff_pos hγ hn).1

/-- Lemma `lsn` (leading coefficient): $\mathrm{lc}(s_n) > 0$ for $\gamma > 0$ and $n \ge 1$. -/
theorem lsn_leadingCoeff_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    0 < (lineS γ n).leadingCoeff := by
  have ⟨hdeg, htc⟩ := lsn_natDegree_and_topCoeff_pos hγ hn; rw [leadingCoeff, hdeg]; exact htc

/-- For $\gamma > 0$ and $n \ge 1$, the polynomial $s_n$ is nonzero. -/
theorem lineS_ne_zero {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) : lineS γ n ≠ 0 := fun h0 ↦ by
  have h := lsn_leadingCoeff_pos hγ hn; rw [h0, leadingCoeff_zero] at h; exact lt_irrefl 0 h

/-- Interlacing condition between the $\lfloor (k - 1)/2 \rfloor$ roots of $s_k$ and the
$\lfloor (k - 2)/2 \rfloor$ roots of $s_{k-1}$. -/
def InterlacesLineRoots (k : ℕ) (rCurr : Fin ((k - 1) / 2) → ℝ)
    (rPrev : Fin ((k - 2) / 2) → ℝ) : Prop :=
  (Odd k → ∀ (i : ℕ) (hp : i < (k - 2) / 2) (hc1 : i + 1 < (k - 1) / 2),
    rCurr ⟨i, by omega⟩ < rPrev ⟨i, hp⟩ ∧ rPrev ⟨i, hp⟩ < rCurr ⟨i + 1, hc1⟩) ∧
  (Even k →
    (∀ (i : ℕ) (hc : i < (k - 1) / 2) (hp : i < (k - 2) / 2), rPrev ⟨i, hp⟩ < rCurr ⟨i, hc⟩) ∧
    (∀ (i : ℕ) (hc : i < (k - 1) / 2) (hp1 : i + 1 < (k - 2) / 2),
      rCurr ⟨i, hc⟩ < rPrev ⟨i + 1, hp1⟩))

/-- Unfolding characterization of `InterlacesLineRoots`. -/
lemma interlacesLineRoots_iff (k : ℕ) (rCurr : Fin ((k - 1) / 2) → ℝ)
    (rPrev : Fin ((k - 2) / 2) → ℝ) : InterlacesLineRoots k rCurr rPrev ↔
      (Odd k → ∀ (i : ℕ) (hp : i < (k - 2) / 2) (hc1 : i + 1 < (k - 1) / 2),
        rCurr ⟨i, by omega⟩ < rPrev ⟨i, hp⟩ ∧ rPrev ⟨i, hp⟩ < rCurr ⟨i + 1, hc1⟩) ∧
      (Even k →
        (∀ (i : ℕ) (hc : i < (k - 1) / 2) (hp : i < (k - 2) / 2), rPrev ⟨i, hp⟩ < rCurr ⟨i, hc⟩) ∧
        (∀ (i : ℕ) (hc : i < (k - 1) / 2) (hp1 : i + 1 < (k - 2) / 2),
          rCurr ⟨i, hc⟩ < rPrev ⟨i + 1, hp1⟩)) := by rfl

private lemma eval_sign_at_cut_posLead {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    (hlc : 0 < P.leadingCoeff) (r : Fin d → ℝ)
    (hroots : P.roots = Multiset.ofList (List.ofFn r)) {cut : ℕ} (hcut : cut ≤ d) {x : ℝ}
    (hlt : ∀ i : Fin d, i.1 < cut → r i < x) (hgt : ∀ i : Fin d, cut ≤ i.1 → x < r i) :
    0 < (-1 : ℝ) ^ (d - cut) * P.eval x := by
  let s : ℝ := (-1 : ℝ) ^ d; have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : ∀ m, (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := fun m ↦ by rw [← mul_pow]; norm_num
  have hlc_Q : 0 < (-1 : ℝ) ^ d * (C s * P).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]; dsimp [s]; rw [← mul_assoc, hsq d, one_mul]; exact hlc
  have hQ := eval_sign_at_cut (P := C s * P) (by rw [natDegree_C_mul hs, hdeg]) hlc_Q r
    (by rw [roots_C_mul P hs, hroots]) hcut hlt hgt
  have hc : (-1 : ℝ) ^ cut * s = (-1 : ℝ) ^ (d - cut) := by
    dsimp [s]; conv_lhs => rw [← Nat.add_sub_cancel' hcut, pow_add]
    rw [← mul_assoc, hsq cut, one_mul]
  rwa [eval_mul, eval_C, ← mul_assoc, hc] at hQ

private lemma lineS_eval_large_neg_sign {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) (b : ℝ) :
    ∃ M : ℝ, M < b ∧ 0 < (-1 : ℝ) ^ ((k - 1) / 2) * (lineS γ k).eval M := by
  let Q : ℝ[X] := (lineS γ k).comp (-X)
  have hq0 : Q ≠ 0 := fun h0 ↦ lineS_ne_zero hγ hk <| Polynomial.funext fun x ↦ by
    have := congrArg (eval (-x)) h0; simpa [Q] using this
  obtain ⟨R, _, hR⟩ := exists_large_pos_same_sign_leadingCoeff hq0
  set M : ℝ := -(max R (-b) + 1)
  have hQ_lc : Q.leadingCoeff = (lineS γ k).leadingCoeff * (-1 : ℝ) ^ ((k - 1) / 2) := by
    dsimp [Q]; rw [Polynomial.leadingCoeff_comp (by simp), leadingCoeff_neg, leadingCoeff_X,
      lsn_natDegree hγ hk]
  have hprod : 0 < Q.leadingCoeff * Q.eval (-M) := hR (-M) (by
    dsimp [M]; simp only [neg_neg]; exact lt_of_le_of_lt (le_max_left R (-b)) (lt_add_one _))
  rw [hQ_lc, show Q.eval (-M) = (lineS γ k).eval M by simp [Q], mul_assoc] at hprod
  exact ⟨M, by dsimp [M]; have := lt_of_le_of_lt (le_max_right R (-b)) (lt_add_one _); linarith,
    pos_of_mul_pos_right hprod (le_of_lt (lsn_leadingCoeff_pos hγ hk))⟩

private lemma mul_neg_of_alt_pow_sub {a b : ℝ} {n : ℕ}
    (ha : 0 < (-1 : ℝ) ^ (n + 1) * a) (hb : 0 < (-1 : ℝ) ^ n * b) : a * b < 0 := by
  have hprod := mul_pos ha hb
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [pow_succ, show (-1 : ℝ) ^ n * -1 * a * ((-1 : ℝ) ^ n * b) =
      -(((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (a * b)) by ring, hsq, one_mul] at hprod; linarith

private lemma eq_of_strictMono_ofFn_eq_line {d : ℕ} {f g : Fin d → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (h : Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g)) :
    f = g := by
  have step : ∀ {f g : Fin d → ℝ}, StrictMono f → StrictMono g →
      Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g) → ∀ {i : ℕ} (hi : i < d),
      (∀ j < i, ∀ (hj : j < d), f ⟨j, hj⟩ = g ⟨j, hj⟩) → f ⟨i, hi⟩ ≤ g ⟨i, hi⟩ :=
    fun hf hg hfg i hi ih ↦ by
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (by
        rw [hfg, Multiset.mem_coe, List.mem_ofFn]; exact ⟨⟨i, hi⟩, rfl⟩))
      have hik : i ≤ k.1 := by
        by_contra hlt; have : k.1 = i := Fin.mk.inj (hg.injective
          (by rw [← ih k.1 (by omega) k.2, hk])); omega
      rw [← hk]; exact hf.monotone (Fin.le_def.mpr hik)
  have hcoord : ∀ i : ℕ, ∀ hi : i < d, f ⟨i, hi⟩ = g ⟨i, hi⟩ := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; exact le_antisymm (step hf hg h hi ih)
        (step hg hf h.symm hi fun j hj hj' ↦ (ih j hj hj').symm)
  exact funext fun i ↦ hcoord i.1 i.2

private lemma lineS_sign_at_prev_roots {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk5 : 5 ≤ k)
    {r1 : Fin ((k - 2) / 2) → ℝ} (hr1_mono : StrictMono r1) (hr1_neg : ∀ i, r1 i < 0)
    (hr1_root : ∀ i, (lineS γ (k - 1)).eval (r1 i) = 0) {r2 : Fin ((k - 3) / 2) → ℝ}
    (hr2_mono : StrictMono r2)
    (hroots2 : (lineS γ (k - 2)).roots = Multiset.ofList (List.ofFn r2))
    (hinter : InterlacesLineRoots (k - 1) r1 r2) :
    ∀ i : Fin ((k - 2) / 2), 0 < (-1 : ℝ) ^ ((k - 2) / 2 - i.1) * (lineS γ k).eval (r1 i) := by
  intro i
  have heval : (lineS γ k).eval (r1 i) = -(γ ^ 2 / 4 - r1 i) * (lineS γ (k - 2)).eval (r1 i) := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, lineS_succ_succ]
    simp only [eval_sub, eval_mul, eval_C, eval_X, show (k - 2) + 1 = k - 1 by omega,
      hr1_root i, mul_zero, zero_sub]; ring
  rw [heval]
  have hpos_c : 0 < γ ^ 2 / 4 - r1 i := sub_pos.mpr (lt_trans (hr1_neg i) (by positivity))
  have finish : ∀ (c : ℕ), (k - 2) / 2 - i.1 = c + 1 →
      0 < (-1 : ℝ) ^ c * (lineS γ (k - 2)).eval (r1 i) →
      0 < (-1 : ℝ) ^ ((k - 2) / 2 - i.1) *
        (-(γ ^ 2 / 4 - r1 i) * (lineS γ (k - 2)).eval (r1 i)) := fun c hc hpos ↦ by
    rw [hc, pow_succ, show (-1 : ℝ) ^ c * -1 *
        (-(γ ^ 2 / 4 - r1 i) * (lineS γ (k - 2)).eval (r1 i)) =
      (γ ^ 2 / 4 - r1 i) * ((-1 : ℝ) ^ c * (lineS γ (k - 2)).eval (r1 i)) by ring]
    exact mul_pos hpos_c hpos
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hcut : 0 < (-1 : ℝ) ^ ((m + m - 3) / 2 - i.1) * (lineS γ (m + m - 2)).eval (r1 i) :=
      eval_sign_at_cut_posLead (lsn_natDegree hγ (by omega : 1 ≤ m + m - 2))
        (lsn_leadingCoeff_pos hγ (by omega : 1 ≤ m + m - 2)) r2 hroots2
        (cut := i.1) (by have := i.2; omega)
        (fun j hj ↦ lt_of_lt_of_le (hinter.1 ⟨m - 1, by omega⟩ j.1 j.2
          (by have := i.2; omega)).2 (hr1_mono.monotone (Fin.le_def.mpr (by dsimp; omega))))
        (fun j hj ↦ lt_of_lt_of_le (hinter.1 ⟨m - 1, by omega⟩ i.1 (by have := j.2; omega)
          (by have := i.2; omega)).1 (hr2_mono.monotone (Fin.le_def.mpr (by dsimp; omega))))
    exact finish _ (by have := i.2; omega) hcut
  · have hcut : 0 < (-1 : ℝ) ^ ((2 * m + 1 - 3) / 2 - (i.1 + 1)) *
        (lineS γ (2 * m + 1 - 2)).eval (r1 i) :=
      eval_sign_at_cut_posLead (lsn_natDegree hγ (by omega : 1 ≤ 2 * m + 1 - 2))
        (lsn_leadingCoeff_pos hγ (by omega : 1 ≤ 2 * m + 1 - 2)) r2 hroots2
        (cut := i.1 + 1) (by have := i.2; omega)
        (fun j hj ↦ lt_of_le_of_lt (hr2_mono.monotone (Fin.le_def.mpr (by dsimp; omega)))
          ((hinter.2 ⟨m, by omega⟩).1 i.1 i.2 (by have := i.2; omega)))
        (fun j hj ↦ lt_of_lt_of_le ((hinter.2 ⟨m, by omega⟩).2 i.1 i.2 (by have := j.2; omega))
          (hr2_mono.monotone (Fin.le_def.mpr (by dsimp; omega))))
    exact finish _ (by have := i.2; omega) hcut

private lemma exists_lineS_root_in_slot {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk5 : 5 ≤ k)
    {r1 : Fin ((k - 2) / 2) → ℝ} (hr1_mono : StrictMono r1) (hr1_neg : ∀ i, r1 i < 0)
    (hsign_r1 : ∀ i : Fin ((k - 2) / 2),
      0 < (-1 : ℝ) ^ ((k - 2) / 2 - i.1) * (lineS γ k).eval (r1 i))
    (i : Fin ((k - 1) / 2)) : ∃ x : ℝ, (lineS γ k).eval x = 0 ∧ x < 0 ∧
      (Odd k → (∀ hi1 : 1 ≤ i.1, r1 ⟨i.1 - 1, by omega⟩ < x) ∧
        (∀ hid : i.1 < (k - 2) / 2, x < r1 ⟨i.1, hid⟩)) ∧
      (∀ hk : Even k, r1 ⟨i.1, by have := Nat.even_iff.mp hk; have := i.2; omega⟩ < x ∧
        (∀ hid : i.1 + 1 < (k - 2) / 2, x < r1 ⟨i.1 + 1, hid⟩)) := by
  have hz0 : 0 < (lineS γ k).eval 0 := by rw [lsn_eval_zero]; positivity
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hno : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    by_cases hlast : i.1 + 1 < (m + m - 2) / 2
    · have hs1 := hsign_r1 ⟨i.1, by have := i.2; omega⟩
      rw [show (m + m - 2) / 2 - i.1 = ((m + m - 2) / 2 - (i.1 + 1)) + 1 by omega] at hs1
      obtain ⟨x, hx, hr⟩ := exists_root_Ioo_of_mul_neg (lineS γ (m + m))
        (hr1_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
        (mul_neg_of_alt_pow_sub hs1 (hsign_r1 ⟨i.1 + 1, hlast⟩))
      exact ⟨x, hr, lt_trans hx.2 (hr1_neg _), fun ho ↦ absurd ho hno,
        fun _ ↦ ⟨hx.1, fun _ ↦ hx.2⟩⟩
    · have hs := hsign_r1 ⟨i.1, by have := i.2; omega⟩
      rw [show (m + m - 2) / 2 - i.1 = 1 by have := i.2; omega, pow_one] at hs
      obtain ⟨x, hx, hr⟩ := exists_root_Ioo_of_mul_neg (lineS γ (m + m))
        (hr1_neg ⟨i.1, by have := i.2; omega⟩) (mul_neg_of_neg_of_pos (by linarith) hz0)
      exact ⟨x, hr, hx.2, fun ho ↦ absurd ho hno, fun _ ↦ ⟨hx.1, fun h ↦ absurd h hlast⟩⟩
  · have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi1
    · obtain ⟨M, hM, hMs⟩ := lineS_eval_large_neg_sign hγ (by omega : 1 ≤ 2 * m + 1) _
      rw [show (2 * m + 1 - 1) / 2 = ((2 * m + 1 - 2) / 2 - 0) + 1 by omega] at hMs
      obtain ⟨x, hx, hr⟩ := exists_root_Ioo_of_mul_neg (lineS γ (2 * m + 1)) hM
        (mul_neg_of_alt_pow_sub hMs (hsign_r1 ⟨0, by omega⟩))
      exact ⟨x, hr, lt_trans hx.2 (hr1_neg _), fun _ ↦ ⟨fun h ↦ by omega,
        fun hid ↦ lt_of_lt_of_eq hx.2 (congrArg r1 (Fin.ext hi0))⟩, fun he ↦ absurd he hne⟩
    · by_cases hid : i.1 < (2 * m + 1 - 2) / 2
      · have hs1 := hsign_r1 ⟨i.1 - 1, by omega⟩
        rw [show (2 * m + 1 - 2) / 2 - (i.1 - 1) =
          ((2 * m + 1 - 2) / 2 - i.1) + 1 by omega] at hs1
        obtain ⟨x, hx, hr⟩ := exists_root_Ioo_of_mul_neg (lineS γ (2 * m + 1))
          (hr1_mono (Fin.mk_lt_mk.mpr (by omega)))
          (mul_neg_of_alt_pow_sub hs1 (hsign_r1 ⟨i.1, hid⟩))
        exact ⟨x, hr, lt_trans hx.2 (hr1_neg _), fun _ ↦ ⟨fun _ ↦ hx.1, fun _ ↦ hx.2⟩,
          fun he ↦ absurd he hne⟩
      · have hs := hsign_r1 ⟨i.1 - 1, by have := i.2; omega⟩
        rw [show (2 * m + 1 - 2) / 2 - (i.1 - 1) = 1 by have := i.2; omega, pow_one] at hs
        obtain ⟨x, hx, hr⟩ := exists_root_Ioo_of_mul_neg (lineS γ (2 * m + 1))
          (hr1_neg ⟨i.1 - 1, by have := i.2; omega⟩) (mul_neg_of_neg_of_pos (by linarith) hz0)
        exact ⟨x, hr, hx.2, fun _ ↦ ⟨fun _ ↦ hx.1, fun h ↦ absurd h hid⟩, fun he ↦ absurd he hne⟩

private lemma exists_lineS_roots_base {γ : ℝ} (hγ : 0 < γ) :
    (∃ r : Fin ((3 - 1) / 2) → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ i, (lineS γ 3).eval (r i) = 0) ∧ (lineS γ 3).roots = Multiset.ofList (List.ofFn r) ∧
      ∀ (_hk4 : 4 ≤ 3) (rPrev : Fin ((3 - 2) / 2) → ℝ),
        (lineS γ 2).roots = Multiset.ofList (List.ofFn rPrev) → StrictMono rPrev →
        InterlacesLineRoots 3 r rPrev) ∧
    (∃ r : Fin ((4 - 1) / 2) → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ i, (lineS γ 4).eval (r i) = 0) ∧ (lineS γ 4).roots = Multiset.ofList (List.ofFn r) ∧
      ∀ (_hk4 : 4 ≤ 4) (rPrev : Fin ((4 - 2) / 2) → ℝ),
        (lineS γ 3).roots = Multiset.ofList (List.ofFn rPrev) → StrictMono rPrev →
        InterlacesLineRoots 4 r rPrev) := by
  have hr3 : ∀ _ : Fin 1, (lineS γ 3).eval (-(3 * γ ^ 2 / 4)) = 0 := fun _ ↦ by simp; ring
  have hr4 : ∀ _ : Fin 1, (lineS γ 4).eval (-(γ ^ 2 / 4)) = 0 := fun _ ↦ by simp; ring
  refine ⟨⟨fun _ ↦ -(3 * γ ^ 2 / 4), fun i j hij ↦ by omega,
      fun _ ↦ neg_neg_of_pos (by positivity), hr3, roots_eq_of_strictMono_roots
        (lineS_ne_zero hγ (n := 3) (by decide)) (lsn_natDegree hγ (n := 3) (by decide)) _
        (fun i j hij ↦ by omega) hr3, fun hk4 ↦ by omega⟩,
    ⟨fun _ ↦ -(γ ^ 2 / 4), fun i j hij ↦ by omega, fun _ ↦ neg_neg_of_pos (by positivity), hr4,
      roots_eq_of_strictMono_roots (lineS_ne_zero hγ (n := 4) (by decide))
        (lsn_natDegree hγ (n := 4) (by decide)) _ (fun i j hij ↦ by omega) hr4,
      fun _ rPrev hrootsPrev _ ↦ ⟨fun ho ↦ absurd ho (by decide),
        fun _ ↦ ⟨fun i hc hp ↦ ?_, fun i hc hp1 ↦ by omega⟩⟩⟩⟩
  have hev := (Polynomial.mem_roots (lineS_ne_zero hγ (n := 3) (by decide))).mp
    (by rw [hrootsPrev, Multiset.mem_coe, List.mem_ofFn]; exact ⟨⟨i, hp⟩, rfl⟩)
  simp [Polynomial.IsRoot.def] at hev
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ; linarith

/-- Existence and strict interlacing of the $\lfloor (k - 1)/2 \rfloor$ strictly negative simple
real roots of $s_k(\mathbf{y})$ for all $k \ge 3$ and $\gamma > 0$. -/
theorem exists_lineS_interlacing_roots {γ : ℝ} (hγ : 0 < γ) :
    ∀ k : ℕ, 3 ≤ k → ∃ r : Fin ((k - 1) / 2) → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ i, (lineS γ k).eval (r i) = 0) ∧ (lineS γ k).roots = Multiset.ofList (List.ofFn r) ∧
      ∀ (_hk4 : 4 ≤ k) (rPrev : Fin ((k - 2) / 2) → ℝ),
        (lineS γ (k - 1)).roots = Multiset.ofList (List.ofFn rPrev) → StrictMono rPrev →
        InterlacesLineRoots k r rPrev := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rcases eq_or_lt_of_le hk with rfl | hk4; · exact (exists_lineS_roots_base hγ).1
    rcases eq_or_lt_of_le (show 4 ≤ k by omega) with rfl | hk5
    · exact (exists_lineS_roots_base hγ).2
    obtain ⟨r1, hr1_mono, hr1_neg, hr1_root, hroots1, hinter1⟩ := ih (k - 1) (by omega) (by omega)
    obtain ⟨r2, hr2_mono, _, _, hroots2, _⟩ := ih (k - 2) (by omega) (by omega)
    have hex_slot := exists_lineS_root_in_slot hγ hk5 hr1_mono hr1_neg
      (lineS_sign_at_prev_roots hγ hk5 hr1_mono hr1_neg hr1_root hr2_mono hroots2
        (hinter1 (by omega) r2 hroots2 hr2_mono))
    let r : Fin ((k - 1) / 2) → ℝ := fun i ↦ Classical.choose (hex_slot i)
    have hr_spec := fun i ↦ Classical.choose_spec (hex_slot i)
    have hr_mono : StrictMono r := fun i j hij ↦ by
      rw [Fin.lt_def] at hij; rcases Nat.even_or_odd k with hk_even | hk_odd
      · have := Nat.even_iff.mp hk_even; have hid : i.1 + 1 < (k - 2) / 2 := by have := j.2; omega
        exact lt_trans (lt_of_lt_of_le (((hr_spec i).2.2.2 hk_even).2 hid) (hr1_mono.monotone
          (Fin.le_def.mpr (by dsimp; omega) : (⟨i.1 + 1, hid⟩ : Fin _) ≤ ⟨j.1, by omega⟩)))
          ((hr_spec j).2.2.2 hk_even).1
      · have := Nat.odd_iff.mp hk_odd; have hid : i.1 < (k - 2) / 2 := by have := j.2; omega
        exact lt_trans (lt_of_lt_of_le (((hr_spec i).2.2.1 hk_odd).2 hid) (hr1_mono.monotone
          (Fin.le_def.mpr (by dsimp; omega) : (⟨i.1, hid⟩ : Fin _) ≤ ⟨j.1 - 1, by omega⟩)))
          (((hr_spec j).2.2.1 hk_odd).1 (by omega))
    refine ⟨r, hr_mono, fun i ↦ (hr_spec i).2.1, fun i ↦ (hr_spec i).1,
      roots_eq_of_strictMono_roots (lineS_ne_zero hγ (by omega)) (lsn_natDegree hγ (by omega)) r
        hr_mono fun i ↦ (hr_spec i).1, fun _ rPrev hrootsPrev hrPrev_mono ↦ ?_⟩
    obtain rfl : rPrev = r1 :=
      eq_of_strictMono_ofFn_eq_line hrPrev_mono hr1_mono (hrootsPrev.symm.trans hroots1)
    refine ⟨fun hk_odd i hp hc1 ↦ ⟨((hr_spec ⟨i, by omega⟩).2.2.1 hk_odd).2 hp,
        ((hr_spec ⟨i + 1, hc1⟩).2.2.1 hk_odd).1 (Nat.succ_pos i)⟩,
      fun hk_even ↦ ⟨fun i hc hp ↦ ((hr_spec ⟨i, hc⟩).2.2.2 hk_even).1,
        fun i hc hp1 ↦ ((hr_spec ⟨i, hc⟩).2.2.2 hk_even).2 hp1⟩⟩

/-- Chosen $i$-th strictly negative root $\beta_{k, i}$ of $s_k(\mathbf{y})$ for $\gamma > 0$,
$k \ge 3$, and $i < \lfloor (k - 1)/2 \rfloor$. -/
def lineRoot {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) : Fin ((k - 1) / 2) → ℝ :=
  Classical.choose (exists_lineS_interlacing_roots hγ k hk)

/-- Lemma `lem:int`: for $\gamma > 0$ and $k \ge 3$, $s_k(\mathbf{y})$ has $\lfloor (k - 1)/2
\rfloor$ distinct simple strictly negative roots, splits over $\mathbb{R}$, and strictly
interlaces the roots of $s_{k-1}(\mathbf{y})$ for $k \ge 4$. -/
theorem lem_int_interlacing {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) :
    StrictMono (lineRoot hγ k hk) ∧ (∀ i, lineRoot hγ k hk i < 0) ∧
    (∀ i, (lineS γ k).eval (lineRoot hγ k hk i) = 0) ∧
    (∀ i, (lineS γ k).rootMultiplicity (lineRoot hγ k hk i) = 1) ∧ (lineS γ k).Splits ∧
    (∀ (hk4 : 4 ≤ k), InterlacesLineRoots k (lineRoot hγ k hk)
      (lineRoot hγ (k - 1) (by omega))) := by
  obtain ⟨hmono, hneg, hroot, hroots, hinter⟩ :=
    Classical.choose_spec (exists_lineS_interlacing_roots hγ k hk)
  refine ⟨hmono, hneg, hroot, fun i ↦ ?_, ?_, fun hk4 ↦ ?_⟩
  · rw [← Polynomial.count_roots, hroots]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr
      hmono.injective)) (by rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨i, rfl⟩)
  · rw [Polynomial.splits_iff_card_roots, hroots, lsn_natDegree hγ (by omega)]; simp
  · obtain ⟨hmono', _, _, hroots', _⟩ :=
      Classical.choose_spec (exists_lineS_interlacing_roots hγ (k - 1) (by omega))
    exact hinter hk4 (lineRoot hγ (k - 1) (by omega)) hroots' hmono'

/-- Counterexample to the unscaled base roots $-3/4, -1/4$ in `231012.tex:478`: for
$\gamma > 0, \gamma \ne 1$, $s_3(-3/4) \ne 0$ and $s_4(-1/4) \ne 0$, while the true roots are
$-3\gamma^2/4$ and $-\gamma^2/4$. -/
theorem lem_int_base_roots_counterexample {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    ((lineS γ 3).eval (-(3 / 4 : ℝ)) ≠ 0 ∧ (lineS γ 4).eval (-(1 / 4 : ℝ)) ≠ 0) ∧
      ((lineS γ 3).eval (-(3 * γ ^ 2 / 4)) = 0 ∧ (lineS γ 4).eval (-(γ ^ 2 / 4)) = 0) := by
  have hsq : γ ^ 2 ≠ 1 := fun h ↦ hγ1 (by nlinarith)
  refine ⟨⟨fun h ↦ hsq (by simp at h; linarith), fun h ↦ hsq ?_⟩,
    ⟨by simp; ring, by simp; ring⟩⟩
  have h1 : γ * (γ ^ 2 - 1) = 0 := by simp at h; linarith
  rcases mul_eq_zero.mp h1 with h0 | h0 <;> linarith

/-- Strict monotonicity of `lineRoot`. -/
theorem lineRoot_strictMono {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) :
    StrictMono (lineRoot hγ k hk) := (lem_int_interlacing hγ k hk).1
/-- Strict negativity of `lineRoot`. -/
theorem lineRoot_neg {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) (i : Fin ((k - 1) / 2)) :
    lineRoot hγ k hk i < 0 := (lem_int_interlacing hγ k hk).2.1 i
/-- Root evaluation of `lineRoot`. -/
theorem lineRoot_eval {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) (i : Fin ((k - 1) / 2)) :
    (lineS γ k).eval (lineRoot hγ k hk i) = 0 := (lem_int_interlacing hγ k hk).2.2.1 i
/-- Simplicity (`rootMultiplicity = 1`) of `lineRoot`. -/
theorem lineRoot_rootMultiplicity {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k)
    (i : Fin ((k - 1) / 2)) : (lineS γ k).rootMultiplicity (lineRoot hγ k hk i) = 1 :=
  (lem_int_interlacing hγ k hk).2.2.2.1 i
/-- Splitting of `lineS γ k` over $\mathbb{R}$ for $\gamma > 0$ and $k \ge 3$. -/
theorem lineS_splits {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) : (lineS γ k).Splits :=
  (lem_int_interlacing hγ k hk).2.2.2.2.1
/-- Roots multiset of `lineS γ k` for $\gamma > 0$ and $k \ge 3$. -/
theorem lineS_roots {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk : 3 ≤ k) :
    (lineS γ k).roots = Multiset.ofList (List.ofFn (lineRoot hγ k hk)) :=
  (Classical.choose_spec (exists_lineS_interlacing_roots hγ k hk)).2.2.2.1
/-- Strict interlacing of `lineRoot hγ k` and `lineRoot hγ (k - 1)` for $k \ge 4$. -/
theorem lineRoot_interlaces {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hk4 : 4 ≤ k) :
    InterlacesLineRoots k (lineRoot hγ k (by omega)) (lineRoot hγ (k - 1) (by omega)) :=
  (lem_int_interlacing hγ k (by omega)).2.2.2.2.2 hk4

end Papers.arxiv_2310_09397
