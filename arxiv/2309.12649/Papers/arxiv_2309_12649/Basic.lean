module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rényi-Type Continued Fraction Transformations, Invariant and Doeblin Measures, and Cylinders

Foundational carriers, symbolic dynamics, invariant and conditional measures, fundamental
cylinders, the generalized Brodén–Borel–Lévy disintegration formula, and past/future
$\sigma$-algebras for Rényi-type continued fractions on `I = Set.Icc (0 : ℝ) 1`:

1. **Map and incomplete quotients** (`renyiMap`, `renyiDigit₁`, `renyiDigit`, `renyiNatDigit`):
   $R_N(x) = \{N / (1 - x)\}$ ($R_N(1) = 0$), $R_N(x) < 1$, 1-indexed digits $a_n(x)$, fiber
   intervals $[1 - N / i, 1 - N / (i + 1))$, and Borel measurability.
2. **Inverse branches and evaluation** (`renyiBranch`, `renyiExtBranch`, `renyiFiniteEval`,
   `renyiContFractEval`): $u_{N, i}(x) = 1 - N / (x + i)$, strict monotonicity, $(1 / N)$
   contraction, branch inversion on $[0, 1)$, convergent limits, and expansion of $x \in [0, 1)$.
3. **Invariant and Doeblin measures** (`renyiDensity`, `renyiMeasure`, `renyiCDF`,
   `renyiTransProb`, `renyiCondDensity`, `renyiCondMeasure`): invariant probability measure
   $\rho_N$, CDF $G_N$, `MeasurePreserving`, weights $P_{N, i}$ summing to $1$, Doeblin family
   $\rho^t_N$ ($\rho^1_N = \lambda$), and $\int_I \rho^t_N(E)\,\mathrm{d}\rho_N(t) = \rho_N(E)$.
4. **States, cylinders, and Brodén–Borel–Lévy** (`renyiState`, `renyiWordState`, `renyiCylinder`):
   states $s^t_{N, n}$, cylinders $I(w) = [l, r)$, admissibility, partition of $I \setminus \{1\}$,
   and $\rho^t_N(I(w) \cap R_N^{-n}(E)) = \rho^t_N(I(w)) \cdot \rho^{s^t_{N, n}(w)}_N(E)$.
5. **Past and future $\sigma$-algebras** (`renyiPastSigma`, `renyiFutureSigma`): $\mathcal{B}^k_1$,
   $\mathcal{B}^\infty_k$, cylinder partition characterization, and
   $\mathcal{B}^\infty_k = R_N^{-(k - 1)}(\mathcal{B}_I)$.

## Main declarations

- `renyiMap`, `renyiDigit₁`, `renyiDigit`, `renyiNatDigit`, `renyiBranch`, `renyiExtBranch`,
  `renyiFiniteEval`, `renyiContFractEval` (in `Papers.arxiv_2309_12649`)
- `renyiDensity`, `renyiMeasure`, `renyiCDF`, `renyiTransProb`, `renyiCondDensity`,
  `renyiCondMeasure`
- `renyiState`, `renyiWordState`, `renyiCylinder`,
  `renyiCondMeasure_real_cylinder_inter_preimage`,
  `renyiCondMeasure_real_cylinder_inter_preimage_Iio`, `renyiPastSigma`, `renyiFutureSigma`,
  `measurableSet_renyiPastSigma_iff`, `renyiFutureSigma_eq_comap`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 2.1, eq. `(2.01)` and incomplete quotients `a_n`: `renyiMap`, `renyiDigit₁`,
  `renyiDigit`, `renyiNatDigit`, `renyiDigit₁_eq_coe_iff`, `le_renyiNatDigit`.
- Section 2.1, eq. `(2.02)` and Section 2.2, eqs. `(2.1)`, `(2.4)`: `renyiBranch`,
  `renyiExtBranch`, `renyiMap_renyiBranch`, `renyiBranch_renyiNatDigit_renyiMap`,
  `renyiFiniteEval`, `renyiContFractEval`, `renyiContFractEval_renyiNatDigit`.
- Section 2.1, eq. `(2.03)`, Section 3, eq. `(3.3)`, and Section 4, eq. `(4.4)`:
  `renyiDensity`, `renyiMeasure`, `renyiCDF`, `isProbabilityMeasure_renyiMeasure`,
  `renyiCDF_eq_log`, `measurePreserving_renyiMap`.
- Section 2.2, eqs. `(2.0000)`, `(2.12)`, `(2.13)`, `(2.14)`, `(2.014)` and Section 3, eq. `(3.5)`:
  `renyiTransProb`, `hasSum_renyiTransProb`, `renyiCondDensity`, `renyiCondMeasure`,
  `renyiCondMeasure_real_Iic`, `renyiCondMeasure_one`, `integral_renyiCondMeasure_real`,
  `renyiState`, `renyiWordState`, `renyiCylinder`.
- Section 2.2, `Theorem 2.5` (`(2.15)`) and `Corollary 2.6` (`(2.18)`):
  `renyiCondMeasure_real_cylinder_inter_preimage_Iio`,
  `renyiCondMeasure_real_cylinder_inter_preimage`.
- Section 4 (lines 782–785): `renyiPastSigma`, `renyiFutureSigma`,
  `measurableSet_renyiPastSigma_iff`, `renyiFutureSigma_eq_comap`.

## Formalization Notes

In `arXiv:2309.12649v1`, Section 2.2 (following eq. `(2.1)`, line 183), $(R_N \circ u_{N, i})(x) =
x$ is stated for all $x \in I = [0, 1]$. At the endpoint $x = 1$, $u_{N, i}(1) = 1 - N / (i + 1)$,
so $N / (1 - u_{N, i}(1)) = i + 1 \in \mathbb{Z}$, giving $R_N(u_{N, i}(1)) = 0 \neq 1$ and
$a_1(u_{N, i}(1)) = i + 1$ (`renyiMap_renyiBranch_one`, `renyiDigit₁_renyiBranch_one`). For every
$x \in [0, 1)$ ($x \neq 1$), $(R_N \circ u_{N, i})(x) = x$ and $a_1(u_{N, i}(x)) = i$ hold
(`renyiMap_renyiBranch`, `renyiDigit₁_renyiBranch`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

private lemma coe_lt_one_of_ne_one {x : I} (hx : x ≠ 1) : (x : ℝ) < 1 :=
  lt_of_le_of_ne x.2.2 fun h ↦ hx (Subtype.ext h)
private lemma lt_one_of_ne_one {x : I} (hx : x ≠ 1) : x < (1 : I) :=
  Subtype.coe_lt_coe.1 (coe_lt_one_of_ne_one hx)
private lemma zero_le_I (x : I) : (0 : I) ≤ x := Subtype.coe_le_coe.1 x.2.1
private lemma le_one_I (x : I) : x ≤ (1 : I) := Subtype.coe_le_coe.1 x.2.2
private lemma ne_one_of_coe_lt_one {x : I} (h : (x : ℝ) < 1) : x ≠ 1 :=
  fun hx ↦ by rw [hx] at h; exact lt_irrefl (1 : ℝ) h
private lemma univ_eq_Icc_zero_one : (Set.univ : Set I) = Set.Icc 0 1 := by
  ext x; exact ⟨fun _ ↦ ⟨zero_le_I x, le_one_I x⟩, fun _ ↦ trivial⟩
private lemma Iic_eq_Icc_zero (s : I) : Set.Iic s = Set.Icc 0 s := by
  ext x; exact ⟨fun h ↦ ⟨zero_le_I x, h⟩, fun h ↦ h.2⟩
private lemma Iic_one_eq_univ : Set.Iic (1 : I) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_one_I x⟩

/-! ### 1. Rényi-Type Transformation and Incomplete Quotients -/

/-- The Rényi-type continued fraction transformation $R_N : I \to I$, mapping $1 \mapsto 0$ and
$x \neq 1$ to $(N / (1 - x)) - \lfloor N / (1 - x) \rfloor$. -/
@[nolint defsWithUnderscore]
def renyiMap (N : ℕ) (x : I) : I :=
  if x = 1 then 0
  else ⟨(N : ℝ) / (1 - (x : ℝ)) - ⌊(N : ℝ) / (1 - (x : ℝ))⌋,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
theorem renyiMap_def (N : ℕ) (x : I) :
    renyiMap N x = if x = 1 then 0
      else ⟨(N : ℝ) / (1 - (x : ℝ)) - ⌊(N : ℝ) / (1 - (x : ℝ))⌋,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ := by rfl
@[simp, grind =] theorem renyiMap_one (N : ℕ) : renyiMap N 1 = 0 := by simp [renyiMap]
/-- On $x \neq 1$, `renyiMap N x` evaluates to $(N / (1 - x)) - \lfloor N / (1 - x) \rfloor$. -/
theorem coe_renyiMap_of_ne_one (N : ℕ) {x : I} (hx : x ≠ 1) :
    (renyiMap N x : ℝ) = (N : ℝ) / (1 - (x : ℝ)) - ⌊(N : ℝ) / (1 - (x : ℝ))⌋ := by
  simp [renyiMap, hx]
/-- For every $x \in I$, `(renyiMap N x : ℝ)` agrees with `Int.fract ((N : ℝ) / (1 - (x : ℝ)))`. -/
theorem coe_renyiMap_eq_fract (N : ℕ) (x : I) :
    (renyiMap N x : ℝ) = Int.fract ((N : ℝ) / (1 - (x : ℝ))) := by
  by_cases hx : x = 1
  · subst hx; simp
  · rw [coe_renyiMap_of_ne_one N hx, Int.fract]
@[simp, grind =] theorem renyiMap_zero (N : ℕ) : renyiMap N 0 = 0 := by
  ext; rw [coe_renyiMap_eq_fract]; simp [Int.fract_natCast]
/-- Every value of `renyiMap N` is strictly less than $1$. -/
theorem coe_renyiMap_lt_one (N : ℕ) (x : I) : (renyiMap N x : ℝ) < 1 := by
  rw [coe_renyiMap_eq_fract]; exact Int.fract_lt_one _
/-- `renyiMap N` never takes the value $1$. -/
theorem renyiMap_ne_one (N : ℕ) (x : I) : renyiMap N x ≠ 1 :=
  ne_one_of_coe_lt_one (coe_renyiMap_lt_one N x)
/-- Positive iterates of `renyiMap N` lie strictly below $1$. -/
theorem coe_iterate_renyiMap_lt_one (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : I) :
    ((renyiMap N)^[n] x : ℝ) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']; exact coe_renyiMap_lt_one N _
/-- Positive iterates of `renyiMap N` never equal $1$. -/
theorem iterate_renyiMap_ne_one (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : I) :
    (renyiMap N)^[n] x ≠ 1 := ne_one_of_coe_lt_one (coe_iterate_renyiMap_lt_one N hn x)
/-- `renyiMap N` is Borel measurable on $I$. -/
@[fun_prop] theorem measurable_renyiMap (N : ℕ) : Measurable (renyiMap N) := by
  rw [← unitInterval.measurableEmbedding_coe.measurable_comp_iff,
    show ((↑) : I → ℝ) ∘ renyiMap N = fun x : I ↦ Int.fract ((N : ℝ) / (1 - (x : ℝ))) from
      funext (coe_renyiMap_eq_fract N)]
  exact measurable_fract.comp (measurable_const.div (measurable_const.sub measurable_subtype_coe))
/-- First incomplete quotient $a_1(x) \in \mathbb{N}_\infty$, equal to $\top$ at $x = 1$ and
$\lfloor N / (1 - x) \rfloor$ for $x \neq 1$. -/
@[nolint defsWithUnderscore]
def renyiDigit₁ (N : ℕ) (x : I) : ℕ∞ :=
  if x = 1 then ⊤ else (⌊(N : ℝ) / (1 - (x : ℝ))⌋₊ : ℕ∞)
theorem renyiDigit₁_def (N : ℕ) (x : I) :
    renyiDigit₁ N x = if x = 1 then ⊤ else (⌊(N : ℝ) / (1 - (x : ℝ))⌋₊ : ℕ∞) := by rfl
@[simp, grind =] theorem renyiDigit₁_one (N : ℕ) : renyiDigit₁ N 1 = ⊤ := by simp [renyiDigit₁]
theorem renyiDigit₁_of_ne_one (N : ℕ) {x : I} (hx : x ≠ 1) :
    renyiDigit₁ N x = (⌊(N : ℝ) / (1 - (x : ℝ))⌋₊ : ℕ∞) := by simp [renyiDigit₁, hx]
@[simp, grind =] theorem renyiDigit₁_eq_top_iff (N : ℕ) (x : I) : renyiDigit₁ N x = ⊤ ↔ x = 1 := by
  by_cases hx : x = 1 <;> simp [renyiDigit₁, hx]
/-- Incomplete quotient $a_n(x) = a_1(R_N^{n-1}(x)) \in \mathbb{N}_\infty$ for $1 \le n$. -/
@[nolint defsWithUnderscore]
def renyiDigit (N : ℕ) (n : ℕ) (x : I) : ℕ∞ := renyiDigit₁ N ((renyiMap N)^[n - 1] x)
theorem renyiDigit_def (N : ℕ) (n : ℕ) (x : I) :
    renyiDigit N n x = renyiDigit₁ N ((renyiMap N)^[n - 1] x) := by rfl
@[simp, grind =] theorem renyiDigit_one_eq (N : ℕ) (x : I) :
    renyiDigit N 1 x = renyiDigit₁ N x := by rfl
/-- Shift relation $a_{n+1}(x) = a_n(R_N(x))$ for $1 \le n$. -/
theorem renyiDigit_succ_of_pos (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : I) :
    renyiDigit N (n + 1) x = renyiDigit N n (renyiMap N x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [renyiDigit, Function.iterate_succ_apply]
/-- Natural-valued $n$-th incomplete quotient $\lfloor N / (1 - R_N^{n-1}(x)) \rfloor_+$. -/
@[nolint defsWithUnderscore]
def renyiNatDigit (N : ℕ) (n : ℕ) (x : I) : ℕ :=
  ⌊(N : ℝ) / (1 - ((renyiMap N)^[n - 1] x : ℝ))⌋₊
theorem renyiNatDigit_def (N : ℕ) (n : ℕ) (x : I) :
    renyiNatDigit N n x = ⌊(N : ℝ) / (1 - ((renyiMap N)^[n - 1] x : ℝ))⌋₊ := by rfl
@[simp] theorem renyiNatDigit_one_eq (N : ℕ) (x : I) :
    renyiNatDigit N 1 x = ⌊(N : ℝ) / (1 - (x : ℝ))⌋₊ := by rfl
/-- Shift relation for `renyiNatDigit` when $1 \le n$. -/
theorem renyiNatDigit_succ_of_pos (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : I) :
    renyiNatDigit N (n + 1) x = renyiNatDigit N n (renyiMap N x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [renyiNatDigit, Function.iterate_succ_apply]
private lemma iterate_sub_one_ne_one (N : ℕ) {n : ℕ} {x : I} (h : x ≠ 1 ∨ 2 ≤ n) :
    (renyiMap N)^[n - 1] x ≠ 1 := by
  rcases le_or_gt 2 n with hn | hn
  · exact iterate_renyiMap_ne_one N (by omega) x
  · rcases h with hx | hn2
    · simpa [show n - 1 = 0 by omega] using hx
    · omega
/-- For $2 \le n$, `renyiDigit N n x` is always finite ($\neq \top$). -/
theorem renyiDigit_ne_top_of_two_le (N : ℕ) {n : ℕ} (hn : 2 ≤ n) (x : I) :
    renyiDigit N n x ≠ ⊤ := by
  rw [renyiDigit, Ne, renyiDigit₁_eq_top_iff]; exact iterate_sub_one_ne_one N (Or.inr hn)
/-- When $x \neq 1$ or $2 \le n$, `renyiDigit N n x` equals `(renyiNatDigit N n x : ℕ∞)`. -/
theorem renyiDigit_eq_coe_renyiNatDigit (N : ℕ) {n : ℕ} {x : I} (h : x ≠ 1 ∨ 2 ≤ n) :
    renyiDigit N n x = (renyiNatDigit N n x : ℕ∞) := by
  rw [renyiDigit, renyiDigit₁_of_ne_one N (iterate_sub_one_ne_one N h), renyiNatDigit]
/-- Lower bound $N \le a_n(x)$ on incomplete quotients for $1 \le N$ and $x \neq 1 \vee 2 \le n$. -/
theorem le_renyiNatDigit {N n : ℕ} (hN : 1 ≤ N) {x : I} (hx : x ≠ 1 ∨ 2 ≤ n) :
    N ≤ renyiNatDigit N n x := by
  set y : I := (renyiMap N)^[n - 1] x
  have h1y_pos : 0 < 1 - (y : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one (iterate_sub_one_ne_one N hx))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  exact Nat.le_floor ((le_div_iff₀ h1y_pos).2 (by nlinarith [y.2.1, hN_pos]))
/-- Interval fiber characterization of $a_1$: for $1 \le N \le i$, $a_1(x) = i$ iff
$1 - N / i \le x < 1 - N / (i + 1)$. -/
theorem renyiDigit₁_eq_coe_iff {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) (x : I) :
    renyiDigit₁ N x = (i : ℕ∞) ↔
      1 - (N : ℝ) / i ≤ (x : ℝ) ∧ (x : ℝ) < 1 - (N : ℝ) / (i + 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  by_cases hx : x = 1
  · subst hx
    simp only [renyiDigit₁_one, ENat.top_ne_natCast, Set.Icc.coe_one, false_iff, not_and]
    intro _; linarith [div_pos hN_pos hi1_pos]
  · have h1x_pos : 0 < 1 - (x : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hx)
    rw [renyiDigit₁_of_ne_one N hx, Nat.cast_inj,
      Nat.floor_eq_iff (div_nonneg hN_pos.le h1x_pos.le), le_div_iff₀ h1x_pos, div_lt_iff₀ h1x_pos]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [sub_le_comm, le_div_iff₀ hi_pos]; linarith,
        by rw [lt_sub_comm, div_lt_iff₀ hi1_pos]; linarith⟩
    · rintro ⟨h1, h2⟩
      have h1' := (le_div_iff₀ hi_pos).1 (show 1 - (x : ℝ) ≤ (N : ℝ) / i by linarith)
      have h2' := (div_lt_iff₀ hi1_pos).1 (show (N : ℝ) / ((i : ℝ) + 1) < 1 - (x : ℝ) by linarith)
      exact ⟨by linarith, by linarith⟩
/-- `renyiNatDigit N n` is Borel measurable on $I$. -/
@[fun_prop] theorem measurable_renyiNatDigit (N n : ℕ) : Measurable (renyiNatDigit N n) :=
  (Nat.measurable_floor.comp (measurable_const.div
    (measurable_const.sub measurable_subtype_coe))).comp ((measurable_renyiMap N).iterate (n - 1))
/-- `renyiDigit₁ N` is Borel measurable on $I$. -/
@[fun_prop] theorem measurable_renyiDigit₁ (N : ℕ) : Measurable (renyiDigit₁ N) :=
  Measurable.ite (measurableSet_singleton (1 : I)) measurable_const
    ((measurable_of_countable (Nat.cast : ℕ → ℕ∞)).comp (measurable_renyiNatDigit N 1))
/-- `renyiDigit N n` is Borel measurable on $I$. -/
@[fun_prop] theorem measurable_renyiDigit (N n : ℕ) : Measurable (renyiDigit N n) :=
  (measurable_renyiDigit₁ N).comp ((measurable_renyiMap N).iterate (n - 1))

/-! ### 2. Inverse Branches and Rényi-Type Continued Fraction Expansion -/

/-- Inverse branch $u_{N, i} : I \to I$ given by $x \mapsto 1 - N / (x + i)$ projected onto $I$. -/
@[nolint defsWithUnderscore]
def renyiBranch (N i : ℕ) (x : I) : I :=
  Set.projIcc 0 1 zero_le_one (1 - (N : ℝ) / ((x : ℝ) + (i : ℝ)))
theorem renyiBranch_def (N i : ℕ) (x : I) :
    renyiBranch N i x = Set.projIcc 0 1 zero_le_one (1 - (N : ℝ) / ((x : ℝ) + (i : ℝ))) := by rfl
/-- Extended inverse branch on $\mathbb{N}_\infty \times I$, mapping $\top \mapsto 1$ and
$(i : \mathbb{N}) \mapsto u_{N, i}(x)$. -/
@[nolint defsWithUnderscore]
def renyiExtBranch (N : ℕ) (d : ℕ∞) (x : I) : I :=
  match d with | ⊤ => 1 | (i : ℕ) => renyiBranch N i x
theorem renyiExtBranch_def (N : ℕ) (d : ℕ∞) (x : I) :
    renyiExtBranch N d x = match d with | ⊤ => 1 | (i : ℕ) => renyiBranch N i x := by rfl
@[simp, grind =] theorem renyiExtBranch_top (N : ℕ) (x : I) : renyiExtBranch N ⊤ x = 1 := by rfl
@[simp, grind =] theorem renyiExtBranch_coe (N i : ℕ) (x : I) :
    renyiExtBranch N (i : ℕ∞) x = renyiBranch N i x := by rfl
@[simp, grind =] theorem coe_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) (x : I) :
    (renyiBranch N i x : ℝ) = 1 - (N : ℝ) / ((x : ℝ) + (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  have hden : 0 < (x : ℝ) + (i : ℝ) := add_pos_of_nonneg_of_pos x.2.1 hi_pos
  have hNi : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hmem : 1 - (N : ℝ) / ((x : ℝ) + (i : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hden).2 (show (N : ℝ) ≤ (x : ℝ) + i by linarith [x.2.1])],
     by linarith [div_nonneg (Nat.cast_nonneg N) hden.le]⟩
  rw [renyiBranch, Set.projIcc_of_mem zero_le_one hmem]
/-- For $1 \le N \le i$, every image point of `renyiBranch N i` is strictly less than $1$. -/
theorem coe_renyiBranch_lt_one {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) (x : I) :
    (renyiBranch N i x : ℝ) < 1 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  rw [coe_renyiBranch hN hi]
  linarith [div_pos hN_pos (add_pos_of_nonneg_of_pos x.2.1 hi_pos)]
theorem renyiBranch_ne_one {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) (x : I) :
    renyiBranch N i x ≠ 1 := ne_one_of_coe_lt_one (coe_renyiBranch_lt_one hN hi x)
/-- For $1 \le N \le i$, `renyiBranch N i` is strictly increasing on $I$. -/
theorem strictMono_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) :
    StrictMono (renyiBranch N i) := by
  intro x y hxy
  have hxyR : (x : ℝ) < (y : ℝ) := hxy
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  rw [← Subtype.coe_lt_coe, coe_renyiBranch hN hi, coe_renyiBranch hN hi]
  have hdiv : (N : ℝ) / ((y : ℝ) + i) < (N : ℝ) / ((x : ℝ) + i) :=
    div_lt_div_of_pos_left hN_pos (add_pos_of_nonneg_of_pos x.2.1 hi_pos) (by linarith)
  linarith
/-- For $1 \le N \le i$, `renyiBranch N i` is continuous on $I$. -/
@[fun_prop] theorem continuous_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) :
    Continuous (renyiBranch N i) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  exact continuous_projIcc.comp (continuous_const.sub (continuous_const.div
    (continuous_subtype_val.add continuous_const) fun x ↦
      (add_pos_of_nonneg_of_pos x.2.1 hi_pos).ne'))
/-- `renyiBranch N i` is Borel measurable on $I$ for all $N, i \in \mathbb{N}$. -/
@[fun_prop] theorem measurable_renyiBranch (N i : ℕ) : Measurable (renyiBranch N i) :=
  continuous_projIcc.measurable.comp (measurable_const.sub
    (measurable_const.div (measurable_subtype_coe.add measurable_const)))
/-- `renyiExtBranch N` is jointly measurable on $\mathbb{N}_\infty \times I$. -/
@[fun_prop] theorem measurable_renyiExtBranch (N : ℕ) :
    Measurable (fun p : ℕ∞ × I ↦ renyiExtBranch N p.1 p.2) := by
  intro s hs
  rw [show (fun p : ℕ∞ × I ↦ renyiExtBranch N p.1 p.2) ⁻¹' s =
    ⋃ d : ℕ∞, ({d} : Set ℕ∞) ×ˢ (renyiExtBranch N d ⁻¹' s) by ext ⟨d, x⟩; simp]
  refine MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod ?_
  cases d with
  | top => exact measurable_const hs
  | coe i => exact measurable_renyiBranch N i hs
/-- Left-inverse identity $R_N(u_{N, i}(x)) = x$ for $1 \le N \le i$ and $x \neq 1$. -/
theorem renyiMap_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) {x : I} (hx : x ≠ 1) :
    renyiMap N (renyiBranch N i x) = x := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  ext
  rw [coe_renyiMap_eq_fract, coe_renyiBranch hN hi, sub_sub_cancel, div_div_cancel₀ hN_ne,
    Int.fract_add_natCast, Int.fract_eq_self.2 ⟨x.2.1, coe_lt_one_of_ne_one hx⟩]
/-- First digit of an inverse branch: $a_1(u_{N, i}(x)) = i$ for $1 \le N \le i$ and $x \neq 1$. -/
theorem renyiDigit₁_renyiBranch {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) {x : I} (hx : x ≠ 1) :
    renyiDigit₁ N (renyiBranch N i x) = (i : ℕ∞) := by
  have hx_lt := coe_lt_one_of_ne_one hx
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hN.trans hi
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [renyiDigit₁_eq_coe_iff hN hi, coe_renyiBranch hN hi]
  have h1 : (N : ℝ) / ((x : ℝ) + i) ≤ (N : ℝ) / i :=
    div_le_div_of_nonneg_left hN_pos.le hi_pos (by linarith [x.2.1])
  have h2 : (N : ℝ) / ((i : ℝ) + 1) < (N : ℝ) / ((x : ℝ) + i) :=
    div_lt_div_of_pos_left hN_pos (add_pos_of_nonneg_of_pos x.2.1 hi_pos) (by linarith)
  exact ⟨by linarith, by linarith⟩
/-- At the boundary point $x = 1$, $R_N(u_{N, i}(1)) = 0$ rather than $1$. -/
theorem renyiMap_renyiBranch_one {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) :
    renyiMap N (renyiBranch N i 1) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  ext
  rw [coe_renyiMap_eq_fract, coe_renyiBranch hN hi, Set.Icc.coe_one, sub_sub_cancel,
    div_div_cancel₀ hN_ne, add_comm, ← Nat.cast_add_one, Int.fract_natCast, Set.Icc.coe_zero]
/-- At the boundary point $x = 1$, $a_1(u_{N, i}(1)) = i + 1$ rather than $i$. -/
theorem renyiDigit₁_renyiBranch_one {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) :
    renyiDigit₁ N (renyiBranch N i 1) = ((i + 1 : ℕ) : ℕ∞) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [renyiDigit₁_of_ne_one N (renyiBranch_ne_one hN hi 1), coe_renyiBranch hN hi,
    Set.Icc.coe_one, sub_sub_cancel, div_div_cancel₀ hN_ne, add_comm, ← Nat.cast_add_one,
    Nat.floor_natCast]
/-- Right-inverse identity $u_{N, a_1(x)}(R_N(x)) = x$ for $1 \le N$ and $x \neq 1$. -/
theorem renyiBranch_renyiNatDigit_renyiMap {N : ℕ} (hN : 1 ≤ N) {x : I} (hx : x ≠ 1) :
    renyiBranch N (renyiNatDigit N 1 x) (renyiMap N x) = x := by
  have hi : N ≤ renyiNatDigit N 1 x := le_renyiNatDigit hN (Or.inl hx)
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1x_pos : 0 < 1 - (x : ℝ) := sub_pos.2 (coe_lt_one_of_ne_one hx)
  set r : ℝ := (N : ℝ) / (1 - (x : ℝ))
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg N) h1x_pos.le
  have hfl : ⌊r⌋ = (⌊r⌋₊ : ℤ) := Int.floor_eq_iff.2
    ⟨by exact_mod_cast Nat.floor_le hr, by exact_mod_cast Nat.lt_floor_add_one r⟩
  ext
  rw [coe_renyiBranch hN hi, coe_renyiMap_of_ne_one N hx, renyiNatDigit_one_eq,
    show (⌊r⌋ : ℝ) = (⌊r⌋₊ : ℝ) by exact_mod_cast hfl, sub_add_cancel,
    div_div_cancel₀ hN_ne, sub_sub_cancel]
/-- Right-inverse identity when $a_1(x) = i$: `renyiBranch N i (renyiMap N x) = x`. -/
theorem renyiBranch_renyiMap_of_renyiDigit₁_eq {N i : ℕ} (hN : 1 ≤ N) {x : I}
    (hd : renyiDigit₁ N x = (i : ℕ∞)) : renyiBranch N i (renyiMap N x) = x := by
  have hx : x ≠ 1 := by rintro rfl; simp at hd
  rw [renyiDigit₁_of_ne_one N hx, Nat.cast_inj] at hd
  exact hd ▸ renyiBranch_renyiNatDigit_renyiMap hN hx
/-- Uniform contraction: for $2 \le N \le i$, `renyiBranch N i` is $(1 / N)$-Lipschitz on $I$. -/
theorem abs_coe_renyiBranch_sub_le {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) (x y : I) :
    |(renyiBranch N i x : ℝ) - (renyiBranch N i y : ℝ)| ≤
      (1 / (N : ℝ)) * |(x : ℝ) - (y : ℝ)| := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hx_den : (N : ℝ) ≤ (x : ℝ) + i := by linarith [x.2.1]
  have hy_den : (N : ℝ) ≤ (y : ℝ) + i := by linarith [y.2.1]
  have hx_pos : 0 < (x : ℝ) + i := lt_of_lt_of_le hN_pos hx_den
  have hy_pos : 0 < (y : ℝ) + i := lt_of_lt_of_le hN_pos hy_den
  rw [coe_renyiBranch hN1 hi, coe_renyiBranch hN1 hi,
    show (1 - (N : ℝ) / ((x : ℝ) + i)) - (1 - (N : ℝ) / ((y : ℝ) + i)) =
      (N : ℝ) * ((x : ℝ) - (y : ℝ)) / (((x : ℝ) + i) * ((y : ℝ) + i)) by field_simp; ring,
    abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos (mul_pos hx_pos hy_pos)]
  exact (div_le_div_of_nonneg_left (mul_nonneg hN_pos.le (abs_nonneg _)) (mul_pos hN_pos hN_pos)
    (mul_le_mul hx_den hy_den hN_pos.le hx_pos.le)).trans_eq (by field_simp)
/-- Finite Rényi continued fraction evaluation folding `w` from right to left onto $z \in I$. -/
@[nolint defsWithUnderscore]
def renyiFiniteEval (N : ℕ) (w : List ℕ) (z : I) : I := w.foldr (renyiBranch N) z
theorem renyiFiniteEval_def (N : ℕ) (w : List ℕ) (z : I) :
    renyiFiniteEval N w z = w.foldr (renyiBranch N) z := by rfl
@[simp, grind =] theorem renyiFiniteEval_nil (N : ℕ) (z : I) : renyiFiniteEval N [] z = z := by rfl
@[simp, grind =] theorem renyiFiniteEval_cons (N d : ℕ) (w : List ℕ) (z : I) :
    renyiFiniteEval N (d :: w) z = renyiBranch N d (renyiFiniteEval N w z) := by rfl
@[simp, grind =] theorem renyiFiniteEval_append (N : ℕ) (w₁ w₂ : List ℕ) (z : I) :
    renyiFiniteEval N (w₁ ++ w₂) z =
      renyiFiniteEval N w₁ (renyiFiniteEval N w₂ z) := List.foldr_append
/-- Strict monotonicity of `renyiFiniteEval N w` when $1 \le N$ and $\forall d \in w,\, N \le d$. -/
theorem strictMono_renyiFiniteEval {N : ℕ} (hN : 1 ≤ N) {w : List ℕ}
    (hw : ∀ d ∈ w, N ≤ d) : StrictMono (renyiFiniteEval N w) := by
  induction w with
  | nil => exact fun _ _ h ↦ h
  | cons d w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    exact (strictMono_renyiBranch hN hw.1).comp (ih hw.2)
/-- Iterated geometric contraction of `renyiFiniteEval N w` for $2 \le N$. -/
theorem abs_coe_renyiFiniteEval_sub_le {N : ℕ} (hN : 2 ≤ N) {w : List ℕ}
    (hw : ∀ d ∈ w, N ≤ d) (x y : I) :
    |(renyiFiniteEval N w x : ℝ) - (renyiFiniteEval N w y : ℝ)| ≤
      (1 / (N : ℝ)) ^ w.length * |(x : ℝ) - (y : ℝ)| := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hw
    simp only [renyiFiniteEval_cons, List.length_cons, pow_succ']
    exact (abs_coe_renyiBranch_sub_le hN hw.1 _ _).trans
      ((mul_le_mul_of_nonneg_left (ih hw.2) (by positivity)).trans_eq (by ring))
/-- Infinite Rényi continued fraction evaluation $[d_0, d_1, d_2, \ldots]_R \in I$. -/
@[nolint defsWithUnderscore]
def renyiContFractEval (N : ℕ) (d : ℕ → ℕ) : I :=
  limUnder atTop (fun k ↦ renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) 0)
theorem renyiContFractEval_def (N : ℕ) (d : ℕ → ℕ) :
    renyiContFractEval N d =
      limUnder atTop (fun k ↦ renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) 0) := by rfl
private lemma mem_ofFn_forall_le {N : ℕ} (k : ℕ) {d : ℕ → ℕ} (hd : ∀ j, N ≤ d j) :
    ∀ m ∈ List.ofFn (fun j : Fin k ↦ d j), N ≤ m := by
  rintro m hm; rcases List.mem_ofFn.1 hm with ⟨j, rfl⟩; exact hd j
private lemma renyiFiniteEval_ofFn_succ_right (N : ℕ) (d : ℕ → ℕ) (k : ℕ) (z : I) :
    renyiFiniteEval N (List.ofFn (fun j : Fin (k + 1) ↦ d j)) z =
      renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) (renyiBranch N (d k) z) := by
  rw [List.ofFn_succ', List.concat_eq_append, renyiFiniteEval_append]; rfl
/-- Convergence of finite Rényi continued fraction truncations at tail $0$ when $2 \le N$ and
$\forall k,\, N \le d_k$. -/
theorem tendsto_renyiFiniteEval_zero {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ} (hd : ∀ k, N ≤ d k) :
    Tendsto (fun k ↦ renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) 0)
      atTop (𝓝 (renyiContFractEval N d)) := by
  have hr : (1 / (N : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hN)
  refine (cauchySeq_of_le_geometric (1 / (N : ℝ)) 1 hr fun k ↦ ?_).tendsto_limUnder
  rw [renyiFiniteEval_ofFn_succ_right N d k 0, Subtype.dist_eq, Real.dist_eq]
  have h1 := abs_coe_renyiFiniteEval_sub_le hN (mem_ofFn_forall_le k hd) 0 (renyiBranch N (d k) 0)
  rw [List.length_ofFn, Set.Icc.coe_zero] at h1
  have habs : |(0 : ℝ) - (renyiBranch N (d k) 0 : ℝ)| ≤ 1 := by
    rw [zero_sub, abs_neg, abs_of_nonneg (renyiBranch N (d k) 0).2.1]
    exact (renyiBranch N (d k) 0).2.2
  have hp : 0 ≤ (1 / (N : ℝ)) ^ k := by positivity
  exact h1.trans (by nlinarith)
/-- Convergence of finite Rényi continued fraction truncations for an arbitrary tail sequence
`z : ℕ → I` when $2 \le N$ and $\forall k,\, N \le d_k$. -/
theorem tendsto_renyiFiniteEval {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ} (hd : ∀ k, N ≤ d k)
    (z : ℕ → I) :
    Tendsto (fun k ↦ renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) (z k))
      atTop (𝓝 (renyiContFractEval N d)) := by
  have h0 := tendsto_iff_dist_tendsto_zero.1 (tendsto_renyiFiniteEval_zero hN hd)
  rw [tendsto_iff_dist_tendsto_zero]
  have hr : |(1 / (N : ℝ))| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]; exact_mod_cast hN
  have hsum0 : Tendsto (fun k : ℕ ↦ (1 / (N : ℝ)) ^ k +
      dist (renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) 0) (renyiContFractEval N d))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).add h0
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsum0
  refine (dist_triangle _ (renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d j)) 0) _).trans ?_
  gcongr
  rw [Subtype.dist_eq, Real.dist_eq]
  have h1 := abs_coe_renyiFiniteEval_sub_le hN (mem_ofFn_forall_le k hd) (z k) 0
  rw [List.length_ofFn, Set.Icc.coe_zero] at h1
  have hz : |(z k : ℝ) - (0 : ℝ)| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg (z k).2.1]; exact (z k).2.2
  have hp : 0 ≤ (1 / (N : ℝ)) ^ k := by positivity
  exact h1.trans (by nlinarith)
/-- Fixed-point unfolding $[d_0, d_1, \ldots]_R = u_{N, d_0}([d_1, d_2, \ldots]_R)$ for $2 \le N$
and $\forall k,\, N \le d_k$. -/
theorem renyiContFractEval_eq_renyiBranch {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ}
    (hd : ∀ k, N ≤ d k) :
    renyiContFractEval N d =
      renyiBranch N (d 0) (renyiContFractEval N (fun k ↦ d (k + 1))) := by
  have h2 := (continuous_renyiBranch (Nat.one_le_of_lt hN) (hd 0)).continuousAt.tendsto.comp
    (tendsto_renyiFiniteEval_zero hN fun k ↦ hd (k + 1))
  have h1 : Tendsto (fun k ↦ renyiBranch N (d 0)
      (renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ d (j + 1))) 0))
      atTop (𝓝 (renyiContFractEval N d)) :=
    ((tendsto_renyiFiniteEval_zero hN hd).comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by simp [List.ofFn_succ]
  exact tendsto_nhds_unique h1 h2
/-- Every admissible infinite Rényi continued fraction ($2 \le N$, $\forall k,\, N \le d_k$) is
strictly less than $1$. -/
theorem coe_renyiContFractEval_lt_one {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ} (hd : ∀ k, N ≤ d k) :
    (renyiContFractEval N d : ℝ) < 1 := by
  rw [renyiContFractEval_eq_renyiBranch hN hd]
  exact coe_renyiBranch_lt_one (Nat.one_le_of_lt hN) (hd 0) _
theorem renyiContFractEval_ne_one {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ} (hd : ∀ k, N ≤ d k) :
    renyiContFractEval N d ≠ 1 := ne_one_of_coe_lt_one (coe_renyiContFractEval_lt_one hN hd)
/-- Action of `renyiMap N` on an infinite Rényi continued fraction shifts the digit sequence. -/
theorem renyiMap_renyiContFractEval {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ} (hd : ∀ k, N ≤ d k) :
    renyiMap N (renyiContFractEval N d) = renyiContFractEval N (fun k ↦ d (k + 1)) := by
  rw [renyiContFractEval_eq_renyiBranch hN hd]
  exact renyiMap_renyiBranch (Nat.one_le_of_lt hN) (hd 0)
    (renyiContFractEval_ne_one hN fun k ↦ hd (k + 1))
/-- Iterated action $R_N^k([d_0, d_1, \ldots]_R) = [d_k, d_{k+1}, \ldots]_R$ for $2 \le N$. -/
theorem iterate_renyiMap_renyiContFractEval {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ}
    (hd : ∀ k, N ≤ d k) (k : ℕ) :
    (renyiMap N)^[k] (renyiContFractEval N d) = renyiContFractEval N (fun j ↦ d (j + k)) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, renyiMap_renyiContFractEval hN hd,
      ih (fun j ↦ hd (j + 1))]
    simp only [Nat.add_assoc]
/-- Exact digit recovery $a_{k+1}([d_0, d_1, \ldots]_R) = d_k$ for $2 \le N$ and
$\forall j,\, N \le d_j$. -/
theorem renyiDigit_renyiContFractEval {N : ℕ} (hN : 2 ≤ N) {d : ℕ → ℕ}
    (hd : ∀ j, N ≤ d j) (k : ℕ) :
    renyiDigit N (k + 1) (renyiContFractEval N d) = (d k : ℕ∞) := by
  rw [renyiDigit, Nat.add_sub_cancel, iterate_renyiMap_renyiContFractEval hN hd k,
    renyiContFractEval_eq_renyiBranch hN (fun j ↦ hd (j + k))]
  simpa using renyiDigit₁_renyiBranch (Nat.one_le_of_lt hN) (hd (0 + k))
    (renyiContFractEval_ne_one hN fun j ↦ hd (j + 1 + k))
private lemma renyiFiniteEval_renyiNatDigit_iterate_renyiMap {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) {x : I} (hx : x ≠ 1) :
    renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ renyiNatDigit N (j.1 + 1) x))
      ((renyiMap N)^[k] x) = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, Fin.val_zero, zero_add, renyiFiniteEval_cons, Function.iterate_succ_apply]
    have htail : (List.ofFn fun i : Fin k ↦ renyiNatDigit N (i.succ.1 + 1) x) =
        List.ofFn fun j : Fin k ↦ renyiNatDigit N (j.1 + 1) (renyiMap N x) :=
      congr_arg List.ofFn (funext fun j ↦ renyiNatDigit_succ_of_pos N (Nat.succ_pos j.1) x)
    rw [htail, ih (renyiMap_ne_one N x), renyiBranch_renyiNatDigit_renyiMap hN hx]
/-- Exact Rényi-type continued fraction expansion: for $2 \le N$, every $x \in I$ with $x \neq 1$
equals $[a_1(x), a_2(x), a_3(x), \ldots]_R$. -/
theorem renyiContFractEval_renyiNatDigit {N : ℕ} (hN : 2 ≤ N) {x : I} (hx : x ≠ 1) :
    renyiContFractEval N (fun k ↦ renyiNatDigit N (k + 1) x) = x := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hd : ∀ k, N ≤ renyiNatDigit N (k + 1) x := fun _ ↦ le_renyiNatDigit hN1 (Or.inl hx)
  have htend := (tendsto_renyiFiniteEval hN hd (fun k ↦ (renyiMap N)^[k] x)).congr
    fun k ↦ renyiFiniteEval_renyiNatDigit_iterate_renyiMap hN1 k hx
  exact tendsto_nhds_unique htend tendsto_const_nhds
/-- Every irrational point $x \in I$ equals $[a_1(x), a_2(x), a_3(x), \ldots]_R$ for $2 \le N$. -/
theorem renyiContFractEval_renyiNatDigit_of_irrational {N : ℕ} (hN : 2 ≤ N) {x : I}
    (hx : Irrational (x : ℝ)) :
    renyiContFractEval N (fun k ↦ renyiNatDigit N (k + 1) x) = x :=
  renyiContFractEval_renyiNatDigit hN (by rintro rfl; exact hx ⟨1, by simp⟩)
private lemma measurable_renyiFiniteEval_max_shift (N k m : ℕ) :
    Measurable (fun d : ℕ → ℕ ↦
      renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ max N (d (m + j.1)))) 0) := by
  induction k generalizing m with
  | zero => exact measurable_const
  | succ k ih =>
    have heq : (fun d : ℕ → ℕ ↦
        renyiFiniteEval N (List.ofFn (fun j : Fin (k + 1) ↦ max N (d (m + j.1)))) 0) =
        (fun p : ℕ∞ × I ↦ renyiExtBranch N p.1 p.2) ∘ fun d : ℕ → ℕ ↦
          (((max N (d m) : ℕ) : ℕ∞),
            renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ max N (d (m + 1 + j.1)))) 0) := by
      ext d
      simp only [List.ofFn_succ, Fin.val_zero, add_zero, renyiFiniteEval_cons, Function.comp_apply,
        renyiExtBranch_coe]
      have hl : (List.ofFn fun i : Fin k ↦ max N (d (m + i.succ.1))) =
          List.ofFn fun j : Fin k ↦ max N (d (m + 1 + j.1)) :=
        congr_arg List.ofFn (funext fun j ↦ congr_arg (fun r ↦ max N (d r)) (by simp; omega))
      rw [hl]
    rw [heq]
    exact (measurable_renyiExtBranch N).comp (Measurable.prodMk
      ((measurable_of_countable (fun r : ℕ ↦ ((max N r : ℕ) : ℕ∞))).comp (measurable_pi_apply m))
      (ih (m + 1)))
/-- Measurability of `d ↦ renyiContFractEval N (fun k ↦ max N (d k))` on sequence space. -/
@[fun_prop] theorem measurable_renyiContFractEval_max (N : ℕ) :
    Measurable (fun d : ℕ → ℕ ↦ renyiContFractEval N (fun k ↦ max N (d k))) := by
  let f : ℕ → (ℕ → ℕ) → I := fun k d ↦
    renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ max N (d j))) 0
  have hf : ∀ k, Measurable (f k) := fun k ↦ by
    simpa [f] using measurable_renyiFiniteEval_max_shift N k 0
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun d ↦ ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have hbr0 : ∀ i (z : I), renyiBranch 0 i z = 1 := fun i z ↦ by
      ext; rw [renyiBranch, Set.projIcc_of_mem zero_le_one (by simp)]; simp
    have ht1 : Tendsto (fun k ↦ f k d) atTop (𝓝 (1 : I)) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [f, List.ofFn_succ, hbr0])
    rw [renyiContFractEval_def, ht1.limUnder_eq]; exact ht1
  · have hmono : Monotone (fun k ↦ (f k d : ℝ)) := monotone_nat_of_le_succ fun k ↦ by
      have hd := mem_ofFn_forall_le k fun j ↦ le_max_left N (d j)
      rw [show f (k + 1) d = renyiFiniteEval N (List.ofFn (fun j : Fin k ↦ max N (d j)))
        (renyiBranch N (max N (d k)) 0) from
          renyiFiniteEval_ofFn_succ_right N (fun j ↦ max N (d j)) k 0, Subtype.coe_le_coe]
      exact (strictMono_renyiFiniteEval hN1 hd).monotone (zero_le_I _)
    have htR : Tendsto (fun k ↦ (f k d : ℝ)) atTop (𝓝 (⨆ k, (f k d : ℝ))) :=
      tendsto_atTop_ciSup hmono ⟨1, by rintro _ ⟨k, rfl⟩; exact (f k d).2.2⟩
    have hmem : (⨆ k, (f k d : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto htR (Eventually.of_forall fun k ↦ (f k d).2)
    have htI : Tendsto (fun k ↦ f k d) atTop (𝓝 ⟨⨆ k, (f k d : ℝ), hmem⟩) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 htR
    rw [renyiContFractEval_def, htI.limUnder_eq]; exact htI

/-! ### 3. Invariant Measure, Transition Weights, and Doeblin Conditional Measures -/

private lemma withDensity_unitInterval_Icc_eq_of_hasDerivAt {f F : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y) (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f y) y) (a b : I) (hab : a ≤ b) :
    ((volume : Measure I).withDensity (fun x : I ↦ ENNReal.ofReal (f (x : ℝ)))) (Set.Icc a b) =
      ENNReal.ofReal (F (b : ℝ) - F (a : ℝ)) := by
  have habR : (a : ℝ) ≤ (b : ℝ) := hab
  have hsub : Set.Icc (a : ℝ) (b : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc a.2.1 b.2.2
  have hpre : ((↑) : I → ℝ) ⁻¹' Set.Icc (a : ℝ) (b : ℝ) = Set.Icc a b := by
    ext x; simp [← Subtype.coe_le_coe]
  rw [withDensity_apply _ measurableSet_Icc, ← hpre]
  change ∫⁻ x in ((↑) : I → ℝ) ⁻¹' Set.Icc (a : ℝ) (b : ℝ), (ENNReal.ofReal ∘ f) (x : ℝ) ∂volume = _
  rw [← setLIntegral_map measurableSet_Icc (ENNReal.measurable_ofReal.comp hf_meas)
      measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  dsimp only [Function.comp_def]
  have hint : IntegrableOn f (Set.Icc (a : ℝ) (b : ℝ)) volume :=
    (hf_cont.mono hsub).integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (a : ℝ) (b : ℝ))] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hf_nonneg y (hsub hy)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le habR]
  have hF_uIcc : ∀ y ∈ Set.uIcc (a : ℝ) (b : ℝ), HasDerivAt F (f y) y := by
    rw [Set.uIcc_of_le habR]; exact fun y hy ↦ hF y (hsub hy)
  exact congr_arg ENNReal.ofReal (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_uIcc
    ((hf_cont.mono hsub).intervalIntegrable_of_Icc habR))
private instance instNullSingletonWithDensityUnitInterval (g : I → ℝ≥0∞) :
    NullSingletonClass ((volume : Measure I).withDensity g) where
  measure_singleton x := by rw [withDensity_apply _ (measurableSet_singleton x)]; simp
/-- Density $\nu_N(x) = (\log(N / (N - 1)))^{-1} / (x + N - 1)$ of the invariant measure
$\rho_N$. -/
@[nolint defsWithUnderscore]
def renyiDensity (N : ℕ) (x : ℝ) : ℝ :=
  (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ / (x + (N : ℝ) - 1)
theorem renyiDensity_def (N : ℕ) (x : ℝ) :
    renyiDensity N x = (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ / (x + (N : ℝ) - 1) := by rfl
/-- The Gröchenig–Haas invariant measure $\rho_N$ on $I$ with Lebesgue density `renyiDensity N`. -/
@[nolint defsWithUnderscore]
def renyiMeasure (N : ℕ) : Measure I :=
  (volume : Measure I).withDensity (fun x : I ↦ ENNReal.ofReal (renyiDensity N (x : ℝ)))
theorem renyiMeasure_def (N : ℕ) :
    renyiMeasure N = (volume : Measure I).withDensity
      (fun x : I ↦ ENNReal.ofReal (renyiDensity N (x : ℝ))) := by rfl
/-- Cumulative distribution function $G_N(s) = \rho_N([0, s])$ of `renyiMeasure N`. -/
@[nolint defsWithUnderscore]
def renyiCDF (N : ℕ) (s : I) : ℝ := (renyiMeasure N).real (Set.Iic s)
theorem renyiCDF_def (N : ℕ) (s : I) : renyiCDF N s = (renyiMeasure N).real (Set.Iic s) := by rfl
/-- `renyiMeasure N` is atomless (`NullSingletonClass`) for all $N \in \mathbb{N}$. -/
instance instNullSingletonClassRenyiMeasure (N : ℕ) : NullSingletonClass (renyiMeasure N) :=
  instNullSingletonWithDensityUnitInterval _
private lemma log_div_pred_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
private lemma renyiDensity_pos {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    0 < renyiDensity N x := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_pos (inv_pos.2 (log_div_pred_pos hN)) (by linarith)
private lemma renyiMeasure_Icc_eq {N : ℕ} (hN : 2 ≤ N) (a b : I) (hab : a ≤ b) :
    (renyiMeasure N) (Set.Icc a b) =
      ENNReal.ofReal ((Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
        (Real.log (((b : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) -
         Real.log (((a : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
  let F : ℝ → ℝ := fun y ↦ c * Real.log ((y + (N : ℝ) - 1) / ((N : ℝ) - 1))
  have hf_meas : Measurable (renyiDensity N) :=
    measurable_const.div ((measurable_id.add measurable_const).sub measurable_const)
  have hf_cont : ContinuousOn (renyiDensity N) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).sub continuousOn_const)
      fun y hy ↦ by linarith [hy.1]
  have hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (renyiDensity N y) y := fun y hy ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ (z + (N : ℝ) - 1) / ((N : ℝ) - 1))
        (((N : ℝ) - 1)⁻¹) y := by
      simpa [add_sub_assoc] using
        ((hasDerivAt_id y).add_const ((N : ℝ) - 1)).div_const ((N : ℝ) - 1)
    refine ((hd1.log (div_pos (by linarith [hy.1]) hN1).ne').const_mul c).congr_deriv ?_
    rw [renyiDensity]; dsimp [c]; field_simp
  simpa [renyiMeasure, F, c, mul_sub] using withDensity_unitInterval_Icc_eq_of_hasDerivAt hf_meas
    (fun y hy ↦ (renyiDensity_pos hN hy.1).le) hf_cont hF a b hab
/-- For $2 \le N$, `renyiMeasure N` is a probability measure on $I$. -/
theorem isProbabilityMeasure_renyiMeasure {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (renyiMeasure N) where
  measure_univ := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have h0 : ((0 : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) = 1 := by rw [zero_add, div_self hN1]
    have h1 : ((1 : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) = (N : ℝ) / ((N : ℝ) - 1) := by
      congr 1; ring
    rw [univ_eq_Icc_zero_one, renyiMeasure_Icc_eq hN 0 1 zero_le_one, Set.Icc.coe_zero,
      Set.Icc.coe_one, h0, h1, Real.log_one, sub_zero, inv_mul_cancel₀ (log_div_pred_pos hN).ne',
      ENNReal.ofReal_one]
/-- Explicit logarithmic formula for `renyiCDF N s` when $2 \le N$. -/
theorem renyiCDF_eq_log {N : ℕ} (hN : 2 ≤ N) (s : I) :
    renyiCDF N s = (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
      Real.log (((s : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  rw [renyiCDF, measureReal_def, Iic_eq_Icc_zero s, renyiMeasure_Icc_eq hN 0 s (zero_le_I s),
    Set.Icc.coe_zero, show ((0 : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) = 1 by
      rw [zero_add, div_self hN1.ne'], Real.log_one, sub_zero]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le)
    (Real.log_nonneg ((one_le_div hN1).2 (by linarith [s.2.1]))))
/-- Since `renyiMeasure N` has no atoms, $\rho_N([0, s)) = G_N(s)$. -/
@[simp, grind =] theorem renyiMeasure_real_Iio_eq_renyiCDF (N : ℕ) (s : I) :
    (renyiMeasure N).real (Set.Iio s) = renyiCDF N s := by
  rw [renyiCDF, measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
private lemma renyiMeasure_branch_Icc_eq {N : ℕ} (hN : 2 ≤ N) (s : I) (k : ℕ) :
    (renyiMeasure N) (Set.Icc (renyiBranch N (N + k) 0) (renyiBranch N (N + k) s)) =
      ENNReal.ofReal ((Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ *
        (Real.log (((s : ℝ) + (N + k : ℕ) - 1) / ((N + k : ℕ) - 1)) -
         Real.log (((s : ℝ) + (N + (k + 1) : ℕ) - 1) / ((N + (k + 1) : ℕ) - 1)))) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk_ge : (2 : ℝ) ≤ (N + k : ℕ) := by
    have : (N : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast Nat.le_add_right N k
    linarith
  rw [renyiMeasure_Icc_eq hN _ _
    ((strictMono_renyiBranch hN1 (Nat.le_add_right N k)).monotone (zero_le_I s))]
  congr 2
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNk_pos : (0 : ℝ) < (N + k : ℕ) := by linarith
  have hNk1_pos : (0 : ℝ) < (N + k : ℕ) - 1 := by linarith
  have hsNk_pos : (0 : ℝ) < (s : ℝ) + (N + k : ℕ) := by linarith [s.2.1]
  have hsNk1_pos : (0 : ℝ) < (s : ℝ) + (N + k : ℕ) - 1 := by linarith [s.2.1]
  have hN_pos : (0 : ℝ) < N := by linarith
  have hbr_s : ((renyiBranch N (N + k) s : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) =
      (N : ℝ) / ((N : ℝ) - 1) * (((s : ℝ) + (N + k : ℕ) - 1) / ((s : ℝ) + (N + k : ℕ))) := by
    rw [coe_renyiBranch hN1 (Nat.le_add_right N k)]; field_simp; ring
  have hbr_0 : ((renyiBranch N (N + k) 0 : ℝ) + (N : ℝ) - 1) / ((N : ℝ) - 1) =
      (N : ℝ) / ((N : ℝ) - 1) * (((N + k : ℕ) - 1 : ℝ) / (N + k : ℕ)) := by
    rw [coe_renyiBranch hN1 (Nat.le_add_right N k), Set.Icc.coe_zero, zero_add]; field_simp; ring
  rw [hbr_s, hbr_0, show (N + (k + 1) : ℕ) = (N + k) + 1 by omega, Nat.cast_add_one,
    add_sub_cancel_right, show (s : ℝ) + ((N + k : ℕ) + 1) - 1 = (s : ℝ) + (N + k : ℕ) by ring,
    Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hsNk1_pos hsNk_pos).ne',
    Real.log_mul (div_pos hN_pos hN1_pos).ne' (div_pos hNk1_pos hNk_pos).ne',
    Real.log_div hsNk1_pos.ne' hsNk_pos.ne', Real.log_div hNk1_pos.ne' hNk_pos.ne',
    Real.log_div hsNk1_pos.ne' hNk1_pos.ne', Real.log_div hsNk_pos.ne' hNk_pos.ne']
  ring
/-- For $2 \le N$, the Rényi-type map $R_N$ preserves the Gröchenig–Haas measure $\rho_N$. -/
theorem measurePreserving_renyiMap {N : ℕ} (hN : 2 ≤ N) :
    MeasurePreserving (renyiMap N) (renyiMeasure N) (renyiMeasure N) := by
  have := isProbabilityMeasure_renyiMeasure hN
  refine ⟨measurable_renyiMap N, Measure.ext_of_Iic _ _ fun s ↦ ?_⟩
  rw [Measure.map_apply (measurable_renyiMap N) measurableSet_Iic]
  by_cases hs1 : s = 1
  · subst hs1; simp [Iic_one_eq_univ]
  · have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
    let B : ℕ → Set I := fun k ↦ Set.Icc (renyiBranch N (N + k) 0) (renyiBranch N (N + k) s)
    have hB_sub : ∀ k, B k ⊆ {x : I | renyiDigit₁ N x = ((N + k : ℕ) : ℕ∞)} := fun k x hx ↦ by
      rw [Set.mem_ofPred_eq, renyiDigit₁_eq_coe_iff hN1 (Nat.le_add_right N k)]
      have hlt_b := strictMono_renyiBranch hN1 (Nat.le_add_right N k) (lt_one_of_ne_one hs1)
      have h0_eq : (renyiBranch N (N + k) 0 : ℝ) = 1 - (N : ℝ) / (N + k : ℕ) := by
        simp [coe_renyiBranch hN1 (Nat.le_add_right N k)]
      have h1_eq : (renyiBranch N (N + k) 1 : ℝ) = 1 - (N : ℝ) / ((N + k : ℕ) + 1) := by
        rw [coe_renyiBranch hN1 (Nat.le_add_right N k), Set.Icc.coe_one, add_comm]
      exact ⟨h0_eq ▸ hx.1, (Subtype.coe_lt_coe.2 (lt_of_le_of_lt hx.2 hlt_b)).trans_eq h1_eq⟩
    have hpre : renyiMap N ⁻¹' Set.Iic s = {(1 : I)} ∪ ⋃ k : ℕ, B k := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion]
      by_cases hx1 : x = 1
      · subst hx1; simp [zero_le_I s]
      · simp only [hx1, false_or]
        constructor
        · intro hxs
          have hi : N ≤ renyiNatDigit N 1 x := le_renyiNatDigit hN1 (Or.inl hx1)
          let k0 : ℕ := renyiNatDigit N 1 x - N
          refine ⟨k0, ?_⟩
          have hbx : renyiBranch N (N + k0) (renyiMap N x) = x := by
            dsimp [k0]; rw [Nat.add_sub_of_le hi]; exact renyiBranch_renyiNatDigit_renyiMap hN1 hx1
          have h0le := (strictMono_renyiBranch hN1 (Nat.le_add_right N k0)).monotone
            (zero_le_I (renyiMap N x))
          have hsle := (strictMono_renyiBranch hN1 (Nat.le_add_right N k0)).monotone hxs
          rw [hbx] at h0le hsle
          exact ⟨h0le, hsle⟩
        · rintro ⟨k, hxB⟩
          have hbx := renyiBranch_renyiMap_of_renyiDigit₁_eq hN1 (hB_sub k hxB)
          have hle := hxB.2; rw [← hbx] at hle
          exact (strictMono_renyiBranch hN1 (Nat.le_add_right N k)).le_iff_le.1 hle
    have hdisj : Pairwise (fun j k : ℕ ↦ Disjoint (B j) (B k)) := fun j k hjk ↦
      Set.disjoint_left.2 fun x hxj hxk ↦ hjk <| Nat.add_left_cancel <|
        Nat.cast_inj.1 ((hB_sub j hxj).symm.trans (hB_sub k hxk))
    have hunion : (renyiMeasure N) ({(1 : I)} ∪ ⋃ k : ℕ, B k) =
        (renyiMeasure N) (⋃ k : ℕ, B k) :=
      le_antisymm ((measure_union_le _ _).trans (by rw [measure_singleton, zero_add]))
        (measure_mono Set.subset_union_right)
    rw [hpre, hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_Icc)]
    let c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹
    let g : ℕ → ℝ := fun k ↦ Real.log (((s : ℝ) + (N + k : ℕ) - 1) / ((N + k : ℕ) - 1))
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [B]; simp_rw [renyiMeasure_branch_Icc_eq hN s]
    have hnn : ∀ k : ℕ, 0 ≤ c * (g k - g (k + 1)) := fun k ↦ by
      refine mul_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le) (sub_nonneg.2 ?_)
      have hk_ge : (2 : ℝ) ≤ (N + k : ℕ) := by
        have : (N : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast Nat.le_add_right N k
        linarith
      refine Real.log_le_log (div_pos (by push_cast; linarith [s.2.1]) (by push_cast; linarith)) ?_
      rw [div_le_div_iff₀ (by push_cast; linarith) (by linarith)]
      push_cast; nlinarith [s.2.1]
    have hg_tendsto : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 + (s : ℝ) / ((k : ℝ) + ((N : ℝ) - 1))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hcongr : ∀ k : ℕ, g k = Real.log (1 + (s : ℝ) / ((k : ℝ) + ((N : ℝ) - 1))) := fun k ↦ by
        dsimp [g]; congr 1
        have hden : (k : ℝ) + ((N : ℝ) - 1) ≠ 0 := by
          linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
        push_cast; rw [show (N : ℝ) + (k : ℝ) - 1 = (k : ℝ) + ((N : ℝ) - 1) by ring]
        field_simp; ring
      rw [← Real.log_one]
      exact ((Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1)).congr
        fun k ↦ (hcongr k).symm
    have hhas : HasSum (fun k : ℕ ↦ c * (g k - g (k + 1))) (c * g 0) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ?_
      have hsum_eq : ∀ K : ℕ,
          (∑ k ∈ Finset.range K, c * (g k - g (k + 1))) = c * (g 0 - g K) := fun K ↦ by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
      simp_rw [hsum_eq]; simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hg_tendsto)
    change (∑' k : ℕ, ENNReal.ofReal (c * (g k - g (k + 1)))) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq,
      Iic_eq_Icc_zero s, renyiMeasure_Icc_eq hN 0 s (zero_le_I s)]
    simp [c, g]
/-- Transition probability weight $P_{N, i}(x) = (x + N - 1) / ((x + i)(x + i - 1))$. -/
@[nolint defsWithUnderscore]
def renyiTransProb (N i : ℕ) (x : ℝ) : ℝ :=
  (x + (N : ℝ) - 1) / ((x + (i : ℝ)) * (x + (i : ℝ) - 1))
theorem renyiTransProb_def (N i : ℕ) (x : ℝ) :
    renyiTransProb N i x = (x + (N : ℝ) - 1) / ((x + (i : ℝ)) * (x + (i : ℝ) - 1)) := by rfl
/-- Positivity of $P_{N, i}(x)$ for $2 \le N \le i$ and $0 \le x$. -/
theorem renyiTransProb_pos {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) {x : ℝ} (hx : 0 ≤ x) :
    0 < renyiTransProb N i x := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
theorem renyiTransProb_nonneg {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ renyiTransProb N i x := (renyiTransProb_pos hN hi hx).le
/-- Partial-fraction telescoping identity $\sum_{k=0}^\infty P_{N, N+k}(s) = 1$ for $2 \le N$ and
$0 \le s$. -/
theorem hasSum_renyiTransProb {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun k : ℕ ↦ renyiTransProb N (N + k) s) 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ renyiTransProb N (N + k) s :=
    fun k ↦ renyiTransProb_nonneg hN (Nat.le_add_right N k) hs
  refine (hasSum_iff_tendsto_nat_of_nonneg hnn 1).2 ?_
  let u : ℕ → ℝ := fun k ↦ (s + (N : ℝ) - 1) / ((k : ℝ) + (s + (N : ℝ) - 1))
  have hstep : ∀ k : ℕ, renyiTransProb N (N + k) s = u k - u (k + 1) := fun k ↦ by
    have hk1 : 0 < (k : ℝ) + (s + (N : ℝ) - 1) := by
      linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have hk2 : 0 < ((k : ℝ) + 1) + (s + (N : ℝ) - 1) := by linarith
    rw [renyiTransProb]; dsimp [u]; push_cast
    rw [show s + ((N : ℝ) + (k : ℝ)) - 1 = (k : ℝ) + (s + (N : ℝ) - 1) by ring,
      show s + ((N : ℝ) + (k : ℝ)) = ((k : ℝ) + 1) + (s + (N : ℝ) - 1) by ring]
    field_simp; ring
  have hsum : ∀ K : ℕ, (∑ k ∈ Finset.range K, renyiTransProb N (N + k) s) = u 0 - u K := fun K ↦ by
    simp_rw [hstep]; exact Finset.sum_range_sub' u K
  simp_rw [hsum]
  rw [show u 0 = 1 by dsimp [u]; rw [Nat.cast_zero, zero_add, div_self (by linarith)]]
  have hu_t : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := s + (N : ℝ) - 1)))
  simpa using tendsto_const_nhds.sub hu_t
@[simp] theorem tsum_renyiTransProb {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℕ, renyiTransProb N (N + k) s) = 1 := (hasSum_renyiTransProb hN hs).tsum_eq
/-- Conditional Doeblin density $h^t_N(x) = N(N - 1 + t) / (N - (1 - x)(1 - t))^2$. -/
@[nolint defsWithUnderscore]
def renyiCondDensity (N : ℕ) (t x : ℝ) : ℝ :=
  (N : ℝ) * ((N : ℝ) - 1 + t) / ((N : ℝ) - (1 - x) * (1 - t)) ^ 2
theorem renyiCondDensity_def (N : ℕ) (t x : ℝ) :
    renyiCondDensity N t x =
      (N : ℝ) * ((N : ℝ) - 1 + t) / ((N : ℝ) - (1 - x) * (1 - t)) ^ 2 := by rfl
/-- Doeblin conditional probability measure $\rho^t_N$ on $I$ with density
`renyiCondDensity N t`. -/
@[nolint defsWithUnderscore]
def renyiCondMeasure (N : ℕ) (t : I) : Measure I :=
  (volume : Measure I).withDensity
    (fun x : I ↦ ENNReal.ofReal (renyiCondDensity N (t : ℝ) (x : ℝ)))
theorem renyiCondMeasure_def (N : ℕ) (t : I) :
    renyiCondMeasure N t = (volume : Measure I).withDensity
      (fun x : I ↦ ENNReal.ofReal (renyiCondDensity N (t : ℝ) (x : ℝ))) := by rfl
/-- `renyiCondMeasure N t` is atomless (`NullSingletonClass`) for all $N \in \mathbb{N}$ and
$t \in I$. -/
instance instNullSingletonClassRenyiCondMeasure (N : ℕ) (t : I) :
    NullSingletonClass (renyiCondMeasure N t) := instNullSingletonWithDensityUnitInterval _
private lemma renyiCondDenom_pos {N : ℕ} (hN : 2 ≤ N) {t x : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (N : ℝ) - (1 - x) * (1 - t) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [ht.1, ht.2, hx.1, hx.2]
private lemma renyiCondMeasure_Icc_eq {N : ℕ} (hN : 2 ≤ N) (t a b : I) (hab : a ≤ b) :
    (renyiCondMeasure N t) (Set.Icc a b) =
      ENNReal.ofReal ((N : ℝ) * (b : ℝ) / ((N : ℝ) - (1 - (b : ℝ)) * (1 - (t : ℝ))) -
        (N : ℝ) * (a : ℝ) / ((N : ℝ) - (1 - (a : ℝ)) * (1 - (t : ℝ)))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let F : ℝ → ℝ := fun y ↦ (N : ℝ) * y / ((N : ℝ) - (1 - y) * (1 - (t : ℝ)))
  have hf_meas : Measurable (renyiCondDensity N (t : ℝ)) :=
    measurable_const.div ((measurable_const.sub
      ((measurable_const.sub measurable_id).mul measurable_const)).pow_const 2)
  have hf_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ renyiCondDensity N (t : ℝ) y := fun y _ ↦
    div_nonneg (mul_nonneg (by positivity) (by linarith [t.2.1])) (sq_nonneg _)
  have hf_cont : ContinuousOn (renyiCondDensity N (t : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div ((continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul
      continuousOn_const)).pow 2) fun y hy ↦ (pow_pos (renyiCondDenom_pos hN t.2 hy) 2).ne'
  have hF : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (renyiCondDensity N (t : ℝ) y) y := fun y hy ↦ by
    have hnum : HasDerivAt (fun z : ℝ ↦ (N : ℝ) * z) (N : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (N : ℝ)
    have hden : HasDerivAt (fun z : ℝ ↦ (N : ℝ) - (1 - z) * (1 - (t : ℝ))) (1 - (t : ℝ)) y := by
      simpa using (((hasDerivAt_id y).const_sub 1).mul_const (1 - (t : ℝ))).const_sub (N : ℝ)
    refine (hnum.div hden (renyiCondDenom_pos hN t.2 hy).ne').congr_deriv ?_
    rw [renyiCondDensity]; congr 1; ring
  simpa [renyiCondMeasure, F] using
    withDensity_unitInterval_Icc_eq_of_hasDerivAt hf_meas hf_nn hf_cont hF a b hab
/-- For $2 \le N$ and $t \in I$, `renyiCondMeasure N t` is a probability measure on $I$. -/
theorem isProbabilityMeasure_renyiCondMeasure {N : ℕ} (hN : 2 ≤ N) (t : I) :
    IsProbabilityMeasure (renyiCondMeasure N t) where
  measure_univ := by
    rw [univ_eq_Icc_zero_one, renyiCondMeasure_Icc_eq hN t 0 1 zero_le_one]
    simp [div_self (by positivity : (N : ℝ) ≠ 0)]
/-- Explicit CDF formula $\rho^t_N([0, x]) = N x / (N - (1 - x)(1 - t))$ for $2 \le N$. -/
theorem renyiCondMeasure_real_Iic {N : ℕ} (hN : 2 ≤ N) (t x : I) :
    (renyiCondMeasure N t).real (Set.Iic x) =
      (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) := by
  rw [measureReal_def, Iic_eq_Icc_zero x, renyiCondMeasure_Icc_eq hN t 0 x (zero_le_I x)]
  simp only [Set.Icc.coe_zero, mul_zero, zero_div, sub_zero]
  exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg N) x.2.1)
    (renyiCondDenom_pos hN t.2 x.2).le)
/-- Open-endpoint CDF formula $\rho^t_N([0, x)) = N x / (N - (1 - x)(1 - t))$ for $2 \le N$. -/
theorem renyiCondMeasure_real_Iio {N : ℕ} (hN : 2 ≤ N) (t x : I) :
    (renyiCondMeasure N t).real (Set.Iio x) =
      (N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (t : ℝ))) := by
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, ← measureReal_def,
    renyiCondMeasure_real_Iic hN t x]
/-- Half-open interval measure formula under `renyiCondMeasure N t` for $2 \le N$ and $a \le b$. -/
theorem renyiCondMeasure_real_Ico {N : ℕ} (hN : 2 ≤ N) (t a b : I) (hab : a ≤ b) :
    (renyiCondMeasure N t).real (Set.Ico a b) =
      (N : ℝ) * (b : ℝ) / ((N : ℝ) - (1 - (b : ℝ)) * (1 - (t : ℝ))) -
      (N : ℝ) * (a : ℝ) / ((N : ℝ) - (1 - (a : ℝ)) * (1 - (t : ℝ))) := by
  rw [measureReal_def, measure_congr Ico_ae_eq_Icc, renyiCondMeasure_Icc_eq hN t a b hab]
  have hmono : (N : ℝ) * (a : ℝ) / ((N : ℝ) - (1 - (a : ℝ)) * (1 - (t : ℝ))) ≤
      (N : ℝ) * (b : ℝ) / ((N : ℝ) - (1 - (b : ℝ)) * (1 - (t : ℝ))) := by
    rw [div_le_div_iff₀ (renyiCondDenom_pos hN t.2 a.2) (renyiCondDenom_pos hN t.2 b.2),
      ← sub_nonneg, show (N : ℝ) * (b : ℝ) * ((N : ℝ) - (1 - (a : ℝ)) * (1 - (t : ℝ))) -
        (N : ℝ) * (a : ℝ) * ((N : ℝ) - (1 - (b : ℝ)) * (1 - (t : ℝ))) =
        (N : ℝ) * ((b : ℝ) - (a : ℝ)) * ((N : ℝ) - 1 + (t : ℝ)) by ring]
    have habR : (a : ℝ) ≤ (b : ℝ) := hab
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.2 habR)) (by linarith [t.2.1])
  exact ENNReal.toReal_ofReal (sub_nonneg.2 hmono)
/-- At $t = 1$, $\rho^1_N$ equals Lebesgue `volume` on $I$ for $1 \le N$. -/
@[simp, grind =] theorem renyiCondMeasure_one {N : ℕ} (hN : 1 ≤ N) :
    renyiCondMeasure N 1 = volume := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [renyiCondMeasure, show (fun x : I ↦ ENNReal.ofReal (renyiCondDensity N ((1 : I) : ℝ) (x : ℝ)))
    = 1 by
      ext x; rw [Pi.one_apply, Set.Icc.coe_one, renyiCondDensity,
        show (N : ℝ) * ((N : ℝ) - 1 + 1) = (N : ℝ) ^ 2 by ring,
        show ((N : ℝ) - (1 - (x : ℝ)) * (1 - 1)) ^ 2 = (N : ℝ) ^ 2 by ring,
        div_self (pow_ne_zero 2 hN_ne), ENNReal.ofReal_one], withDensity_one]
/-- Averaging the Doeblin measures $\rho^t_N(E)$ against $\rho_N(\mathrm{d}t)$ recovers $\rho_N(E)$
for every measurable $E \subseteq I$ and $2 \le N$. -/
theorem integral_renyiCondMeasure_real {N : ℕ} (hN : 2 ≤ N) {E : Set I} (hE : MeasurableSet E) :
    ∫ t : I, (renyiCondMeasure N t).real E ∂(renyiMeasure N) = (renyiMeasure N).real E := by
  have := isProbabilityMeasure_renyiMeasure hN
  have hc_cond : Continuous fun p : I × I ↦ renyiCondDensity N (p.1 : ℝ) (p.2 : ℝ) :=
    (continuous_const.mul (continuous_const.add (continuous_subtype_val.comp continuous_fst))).div
      ((continuous_const.sub (((continuous_const.sub
        (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))).pow 2)
      fun p ↦ (pow_pos (renyiCondDenom_pos hN p.1.2 p.2.2) 2).ne'
  have hmeas_E : Measurable fun t : I ↦ (renyiCondMeasure N t) E := by
    rw [show (fun t : I ↦ (renyiCondMeasure N t) E) =
      fun t : I ↦ ∫⁻ x in E, ENNReal.ofReal (renyiCondDensity N (t : ℝ) (x : ℝ)) ∂volume from
        funext fun _ ↦ withDensity_apply _ hE]
    exact (ENNReal.measurable_ofReal.comp hc_cond.measurable).lintegral_prod_right'
  have hlt_top : ∀ᵐ t ∂(renyiMeasure N), (renyiCondMeasure N t) E < ⊤ :=
    Eventually.of_forall fun t ↦ by
      have := isProbabilityMeasure_renyiCondMeasure hN t
      exact measure_lt_top (renyiCondMeasure N t) E
  simp_rw [measureReal_def]; rw [integral_toReal hmeas_E.aemeasurable hlt_top]; congr 1
  have hmeas_dens : Measurable fun t : I ↦ ENNReal.ofReal (renyiDensity N (t : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      ((measurable_subtype_coe.add measurable_const).sub measurable_const))
  rw [renyiMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hmeas_E]
  have h_inner : ∀ t : I, ENNReal.ofReal (renyiDensity N (t : ℝ)) * (renyiCondMeasure N t) E =
      ∫⁻ x in E, ENNReal.ofReal (renyiDensity N (t : ℝ) * renyiCondDensity N (t : ℝ) (x : ℝ))
        ∂volume := fun t ↦ by
    have hcm : Measurable fun x : I ↦ ENNReal.ofReal (renyiCondDensity N (t : ℝ) (x : ℝ)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.sub
        ((measurable_const.sub measurable_subtype_coe).mul measurable_const)).pow_const 2))
    rw [renyiCondMeasure, withDensity_apply _ hE, ← lintegral_const_mul _ hcm]
    exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul (renyiDensity_pos hN t.2.1).le).symm
  simp_rw [Pi.mul_apply, h_inner]
  have hjoint2 : Measurable (Function.uncurry fun (t x : I) ↦
      ENNReal.ofReal (renyiDensity N (t : ℝ) * renyiCondDensity N (t : ℝ) (x : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.div
      (((measurable_subtype_coe.comp measurable_fst).add measurable_const).sub
        measurable_const)).mul hc_cond.measurable)
  rw [lintegral_lintegral_swap hjoint2.aemeasurable, withDensity_apply _ hE]
  refine setLIntegral_congr_fun hE fun x _ ↦ ?_
  set c : ℝ := (Real.log ((N : ℝ) / ((N : ℝ) - 1)))⁻¹ with hc_def
  let f_x : ℝ → ℝ := fun t ↦ c * (N : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - t)) ^ 2
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod_eq : ∀ t : I, renyiDensity N (t : ℝ) * renyiCondDensity N (t : ℝ) (x : ℝ) =
      f_x (t : ℝ) := fun t ↦ by
    rw [renyiDensity, renyiCondDensity, ← hc_def]; dsimp only [f_x]
    have : (t : ℝ) + (N : ℝ) - 1 ≠ 0 := by linarith [t.2.1]
    field_simp; ring
  simp_rw [hprod_eq]
  rw [← setLIntegral_univ, univ_eq_Icc_zero_one, ← withDensity_apply _ measurableSet_Icc]
  let K : ℝ → ℝ := fun t ↦
    c * (N : ℝ) * t / (((x : ℝ) + (N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - t)))
  have hfx_meas : Measurable f_x := measurable_const.div
    ((measurable_const.sub (measurable_const.mul (measurable_const.sub measurable_id))).pow_const 2)
  have hfx_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f_x t := fun _ _ ↦
    div_nonneg (mul_nonneg (inv_nonneg.2 (log_div_pred_pos hN).le) (by positivity)) (sq_nonneg _)
  have hfx_cont : ContinuousOn f_x (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id))).pow 2)
      fun _ ht ↦ (pow_pos (renyiCondDenom_pos hN ht x.2) 2).ne'
  have hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt K (f_x t) t := fun t ht ↦ by
    have hxpos : (x : ℝ) + (N : ℝ) - 1 ≠ 0 := by linarith [x.2.1]
    have hBpos : (N : ℝ) - (1 - (x : ℝ)) * (1 - t) ≠ 0 := (renyiCondDenom_pos hN ht x.2).ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ c * (N : ℝ) * s) (c * (N : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (c * (N : ℝ))
    have hden_in : HasDerivAt (fun s : ℝ ↦ (N : ℝ) - (1 - (x : ℝ)) * (1 - s)) (1 - (x : ℝ)) t := by
      simpa using (((hasDerivAt_id t).const_sub 1).const_mul (1 - (x : ℝ))).const_sub (N : ℝ)
    have hden : HasDerivAt
        (fun s : ℝ ↦ ((x : ℝ) + (N : ℝ) - 1) * ((N : ℝ) - (1 - (x : ℝ)) * (1 - s)))
        (((x : ℝ) + (N : ℝ) - 1) * (1 - (x : ℝ))) t := by
      simpa using hden_in.const_mul ((x : ℝ) + (N : ℝ) - 1)
    refine (hnum.div hden (mul_ne_zero hxpos hBpos)).congr_deriv ?_
    dsimp only [f_x]; field_simp; ring
  rw [withDensity_unitInterval_Icc_eq_of_hasDerivAt hfx_meas hfx_nn hfx_cont hK 0 1 zero_le_one]
  congr 1; rw [renyiDensity, ← hc_def]; dsimp only [K]
  have h01 : ((0 : I) : ℝ) = 0 := rfl
  have h11 : ((1 : I) : ℝ) = 1 := rfl
  rw [h01, h11]
  simp only [mul_zero, zero_div, sub_zero, sub_self, mul_one]
  exact mul_div_mul_right c ((x : ℝ) + (N : ℝ) - 1) (by positivity : (N : ℝ) ≠ 0)

/-! ### 4. Markov States, Fundamental Cylinders, and Brodén–Borel–Lévy Identity -/

/-- Markov state sequence $s^t_{N, n} : I \to I$ starting at $t$ via $u_{N, a_{n+1}}$. -/
@[nolint defsWithUnderscore]
def renyiState (N : ℕ) (t : I) : ℕ → I → I
  | 0 => fun _ ↦ t
  | n + 1 => fun x ↦ renyiExtBranch N (renyiDigit N (n + 1) x) (renyiState N t n x)
theorem renyiState_def (N : ℕ) (t : I) (n : ℕ) (x : I) :
    renyiState N t n x = match n with
      | 0 => t
      | m + 1 => renyiExtBranch N (renyiDigit N (m + 1) x) (renyiState N t m x) := by
  cases n <;> rfl
@[simp, grind =] theorem renyiState_zero (N : ℕ) (t x : I) : renyiState N t 0 x = t := by rfl
@[simp, grind =] theorem renyiState_succ (N : ℕ) (t : I) (n : ℕ) (x : I) :
    renyiState N t (n + 1) x =
      renyiExtBranch N (renyiDigit N (n + 1) x) (renyiState N t n x) := by rfl
/-- Explicit recurrence $s^t_{N, n+1}(x) = 1 - N / (a_{n+1}(x) + s^t_{N, n}(x))$ for $1 \le N$,
$x \neq 1$. -/
theorem coe_renyiState_succ_of_ne_one {N : ℕ} (hN : 1 ≤ N) (t : I) (n : ℕ) {x : I} (hx : x ≠ 1) :
    (renyiState N t (n + 1) x : ℝ) =
      1 - (N : ℝ) / ((renyiNatDigit N (n + 1) x : ℝ) + (renyiState N t n x : ℝ)) := by
  rw [renyiState_succ, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx), renyiExtBranch_coe,
    coe_renyiBranch hN (le_renyiNatDigit hN (Or.inl hx)), add_comm]
/-- `renyiState N t n` is Borel measurable on $I$. -/
@[fun_prop] theorem measurable_renyiState (N : ℕ) (t : I) (n : ℕ) :
    Measurable (renyiState N t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_renyiExtBranch N).comp ((measurable_renyiDigit N (n + 1)).prodMk ih)
/-- Deterministic state `renyiWordState N t w` folding a finite word `w` onto $t \in I$. -/
@[nolint defsWithUnderscore]
def renyiWordState (N : ℕ) (t : I) {n : ℕ} (w : Fin n → ℕ) : I :=
  (List.ofFn w).foldl (fun s d ↦ renyiBranch N d s) t
theorem renyiWordState_def (N : ℕ) (t : I) {n : ℕ} (w : Fin n → ℕ) :
    renyiWordState N t w = (List.ofFn w).foldl (fun s d ↦ renyiBranch N d s) t := by rfl
@[simp, grind =] theorem renyiWordState_zero (N : ℕ) (t : I) (w : Fin 0 → ℕ) :
    renyiWordState N t w = t := by simp [renyiWordState]
theorem renyiWordState_succ_tail (N : ℕ) (t : I) {n : ℕ} (w : Fin (n + 1) → ℕ) :
    renyiWordState N t w = renyiWordState N (renyiBranch N (w 0) t) (Fin.tail w) := by
  rw [renyiWordState, renyiWordState, List.ofFn_succ, List.foldl_cons]; rfl
theorem renyiWordState_succ_init (N : ℕ) (t : I) {n : ℕ} (w : Fin (n + 1) → ℕ) :
    renyiWordState N t w = renyiBranch N (w (Fin.last n)) (renyiWordState N t (Fin.init w)) := by
  rw [renyiWordState, renyiWordState, List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl
theorem renyiWordState_eq_renyiFiniteEval_reverse (N : ℕ) (t : I) {n : ℕ} (w : Fin n → ℕ) :
    renyiWordState N t w = renyiFiniteEval N (List.ofFn w).reverse t := by
  rw [renyiWordState, renyiFiniteEval, ← List.foldr_reverse]
/-- The $n$-th order Rényi cylinder $I(w) = \{x \in I \mid \forall k,\, a_{k+1}(x) = w_k\}$. -/
@[nolint defsWithUnderscore]
def renyiCylinder (N : ℕ) {n : ℕ} (w : Fin n → ℕ) : Set I :=
  {x : I | ∀ k : Fin n, renyiDigit N (k.1 + 1) x = (w k : ℕ∞)}
theorem renyiCylinder_def (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    renyiCylinder N w = {x : I | ∀ k : Fin n, renyiDigit N (k.1 + 1) x = (w k : ℕ∞)} := by rfl
@[simp, grind =] theorem mem_renyiCylinder_iff {N n : ℕ} {w : Fin n → ℕ} {x : I} :
    x ∈ renyiCylinder N w ↔ ∀ k : Fin n, renyiDigit N (k.1 + 1) x = (w k : ℕ∞) := Iff.rfl
@[simp, grind =] theorem renyiCylinder_zero (N : ℕ) (w : Fin 0 → ℕ) :
    renyiCylinder N w = Set.univ := by ext x; simp [renyiCylinder]
/-- Recursive decomposition of an $(n+1)$-th order cylinder along $a_1$ and `renyiMap N`. -/
theorem renyiCylinder_succ_eq (N : ℕ) {n : ℕ} (w : Fin (n + 1) → ℕ) :
    renyiCylinder N w =
      {x : I | renyiDigit₁ N x = (w 0 : ℕ∞)} ∩ renyiMap N ⁻¹' renyiCylinder N (Fin.tail w) := by
  ext x
  simp only [mem_renyiCylinder_iff, Fin.forall_fin_succ, Fin.val_zero, zero_add, renyiDigit_one_eq,
    Fin.val_succ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Fin.tail]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
    rw [renyiDigit_succ_of_pos N (Nat.succ_pos j.1) x]
/-- Every $n$-th order cylinder is Borel measurable. -/
@[measurability] theorem measurableSet_renyiCylinder (N : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    MeasurableSet (renyiCylinder N w) := by
  rw [show renyiCylinder N w = ⋂ k : Fin n, renyiDigit N (k.1 + 1) ⁻¹' {(w k : ℕ∞)} by
    ext x; simp [renyiCylinder]]
  exact MeasurableSet.iInter fun k ↦ (measurable_renyiDigit N (k.1 + 1)) (measurableSet_singleton _)
/-- On `renyiCylinder N w`, `renyiState N t n` agrees with `renyiWordState N t w`. -/
theorem renyiState_eq_renyiWordState_of_mem {N n : ℕ} (t : I) {w : Fin n → ℕ} {x : I}
    (hx : x ∈ renyiCylinder N w) : renyiState N t n x = renyiWordState N t w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlast : renyiDigit N (n + 1) x = (w (Fin.last n) : ℕ∞) := hx (Fin.last n)
    rw [renyiState_succ, hlast, renyiExtBranch_coe, ih (w := Fin.init w) fun k ↦ hx k.castSucc,
      renyiWordState_succ_init]
/-- For $1 \le n$, the endpoint $1$ never belongs to `renyiCylinder N w`. -/
theorem one_notMem_renyiCylinder (N : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) :
    (1 : I) ∉ renyiCylinder N w := fun h ↦ by have h0 := h ⟨0, hn⟩; simp at h0
/-- Admissibility equivalence: for $2 \le N$, `renyiCylinder N w` is nonempty iff
$\forall k,\, N \le w_k$. -/
theorem forall_le_iff_renyiCylinder_nonempty {N n : ℕ} (hN : 2 ≤ N) (w : Fin n → ℕ) :
    (∀ k : Fin n, N ≤ w k) ↔ (renyiCylinder N w).Nonempty := by
  constructor
  · intro hw
    let d : ℕ → ℕ := fun j ↦ if h : j < n then w ⟨j, h⟩ else N
    have hd : ∀ j, N ≤ d j := fun j ↦ by dsimp [d]; split_ifs with h; exacts [hw ⟨j, h⟩, le_rfl]
    exact ⟨renyiContFractEval N d, fun k ↦ by
      rw [renyiDigit_renyiContFractEval hN hd k.1]; simp [d, k.2]⟩
  · rintro ⟨x, hx⟩ k
    have hn : 1 ≤ n := by have := k.2; omega
    have hx1 : x ≠ 1 := by rintro rfl; exact one_notMem_renyiCylinder N hn w hx
    have hdig := hx k
    rw [renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1), Nat.cast_inj] at hdig
    exact hdig ▸ le_renyiNatDigit (Nat.one_le_of_lt hN) (Or.inl hx1)
private lemma renyiDigit₁_inter_preimage_Ico_eq {N i : ℕ} (hN : 1 ≤ N) (hi : N ≤ i) (a b : I) :
    {x : I | renyiDigit₁ N x = (i : ℕ∞)} ∩ renyiMap N ⁻¹' Set.Ico a b =
      Set.Ico (renyiBranch N i a) (renyiBranch N i b) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro ⟨hdig, ha, hb⟩
    rw [← renyiBranch_renyiMap_of_renyiDigit₁_eq hN hdig]
    exact ⟨(strictMono_renyiBranch hN hi).monotone ha, strictMono_renyiBranch hN hi hb⟩
  · rintro ⟨ha, hb⟩
    have h0a := (strictMono_renyiBranch hN hi).monotone (zero_le_I a)
    have hb1 := (strictMono_renyiBranch hN hi).monotone (le_one_I b)
    have h0_eq : (renyiBranch N i 0 : ℝ) = 1 - (N : ℝ) / i := by simp [coe_renyiBranch hN hi]
    have h1_eq : (renyiBranch N i 1 : ℝ) = 1 - (N : ℝ) / ((i : ℝ) + 1) := by
      rw [coe_renyiBranch hN hi, Set.Icc.coe_one, add_comm]
    have hdig : renyiDigit₁ N x = (i : ℕ∞) := (renyiDigit₁_eq_coe_iff hN hi x).2
      ⟨h0_eq ▸ (Subtype.coe_le_coe.2 (h0a.trans ha)),
       (Subtype.coe_lt_coe.2 (hb.trans_le hb1)).trans_eq h1_eq⟩
    have hbx := renyiBranch_renyiMap_of_renyiDigit₁_eq hN hdig
    have ha' := ha; rw [← hbx] at ha'
    have hb' := hb; rw [← hbx] at hb'
    exact ⟨hdig, (strictMono_renyiBranch hN hi).le_iff_le.1 ha',
      (strictMono_renyiBranch hN hi).lt_iff_lt.1 hb'⟩
private lemma renyiCylinder_diff_one_inter_preimage_Iio_eq {N n : ℕ} (hN : 1 ≤ N)
    {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) (z : I) :
    (renyiCylinder N w \ {(1 : I)}) ∩ (renyiMap N)^[n] ⁻¹' Set.Iio z =
      Set.Ico (renyiFiniteEval N (List.ofFn w) 0) (renyiFiniteEval N (List.ofFn w) z) := by
  induction n with
  | zero =>
    ext x
    simp only [renyiCylinder_zero, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Function.iterate_zero, id_eq, Set.preimage_id_eq, Set.mem_Iio,
      List.ofFn_zero, renyiFiniteEval_nil, Set.mem_Ico]
    exact ⟨fun ⟨_, hxz⟩ ↦ ⟨zero_le_I x, hxz⟩,
      fun ⟨_, hxz⟩ ↦ ⟨ne_of_lt (lt_of_lt_of_le hxz (le_one_I z)), hxz⟩⟩
  | succ n ih =>
    rw [Set.sdiff_singleton_eq_self (one_notMem_renyiCylinder N (Nat.succ_pos n) w),
      renyiCylinder_succ_eq]
    have hset : ({x : I | renyiDigit₁ N x = (w 0 : ℕ∞)} ∩
        renyiMap N ⁻¹' renyiCylinder N (Fin.tail w)) ∩ (renyiMap N)^[n + 1] ⁻¹' Set.Iio z =
        {x : I | renyiDigit₁ N x = (w 0 : ℕ∞)} ∩
          renyiMap N ⁻¹' ((renyiCylinder N (Fin.tail w) \ {(1 : I)}) ∩
            (renyiMap N)^[n] ⁻¹' Set.Iio z) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff,
        Set.mem_singleton_iff, renyiMap_ne_one N x, not_false_eq_true, and_true,
        Function.iterate_succ_apply]
      tauto
    rw [hset, ih (w := Fin.tail w) (fun k ↦ hw k.succ),
      renyiDigit₁_inter_preimage_Ico_eq hN (hw 0), List.ofFn_succ, renyiFiniteEval_cons,
      renyiFiniteEval_cons]; rfl
/-- Half-open interval characterization of `renyiCylinder N w` for $1 \le N$, $1 \le n$, and
$\forall k,\, N \le w_k$. -/
theorem renyiCylinder_eq_Ico {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {w : Fin n → ℕ}
    (hw : ∀ k, N ≤ w k) : renyiCylinder N w =
      Set.Ico (renyiFiniteEval N (List.ofFn w) 0) (renyiFiniteEval N (List.ofFn w) 1) := by
  have h := renyiCylinder_diff_one_inter_preimage_Iio_eq hN hw 1
  rw [Set.sdiff_singleton_eq_self (one_notMem_renyiCylinder N hn w),
    Set.inter_eq_self_of_subset_left fun x _ ↦
      Subtype.coe_lt_coe.1 (coe_iterate_renyiMap_lt_one N hn x)] at h
  exact h
/-- Strict ordering of the endpoints of an admissible cylinder when $1 \le N$. -/
theorem renyiFiniteEval_zero_lt_one {N n : ℕ} (hN : 1 ≤ N) {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) :
    renyiFiniteEval N (List.ofFn w) 0 < renyiFiniteEval N (List.ofFn w) 1 := by
  refine strictMono_renyiFiniteEval hN ?_ (show (0 : I) < 1 from zero_lt_one)
  rintro m hm; rcases List.mem_ofFn.1 hm with ⟨k, rfl⟩; exact hw k
/-- Distinct words of length $n$ determine disjoint $n$-th order cylinders. -/
theorem disjoint_renyiCylinder (N : ℕ) {n : ℕ} {w₁ w₂ : Fin n → ℕ} (hne : w₁ ≠ w₂) :
    Disjoint (renyiCylinder N w₁) (renyiCylinder N w₂) :=
  Set.disjoint_left.2 fun _ hx1 hx2 ↦ hne <| funext fun k ↦
    Nat.cast_inj.1 ((hx1 k).symm.trans (hx2 k))
/-- Pairwise disjointness of the family of $n$-th order cylinders. -/
theorem pairwise_disjoint_renyiCylinder (N n : ℕ) :
    Pairwise (fun w₁ w₂ : Fin n → ℕ ↦ Disjoint (renyiCylinder N w₁) (renyiCylinder N w₂)) :=
  fun _ _ hne ↦ disjoint_renyiCylinder N hne
/-- For $1 \le n$, the $n$-th order cylinders form a countable partition of $I \setminus \{1\}$. -/
theorem iUnion_renyiCylinder_eq_compl_singleton_one (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (⋃ w : Fin n → ℕ, renyiCylinder N w) = Set.univ \ {(1 : I)} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨w, hx⟩ rfl; exact one_notMem_renyiCylinder N hn w hx,
    fun hx ↦ ⟨fun k ↦ renyiNatDigit N (k.1 + 1) x,
      fun _ ↦ renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx)⟩⟩
/-- For $1 \le N$ and $1 \le n$, admissible $n$-th order cylinders partition $I \setminus \{1\}$. -/
theorem biUnion_renyiCylinder_admissible_eq_compl_singleton_one {N n : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) :
    (⋃ (w : Fin n → ℕ) (_ : ∀ k, N ≤ w k), renyiCylinder N w) = Set.univ \ {(1 : I)} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨w, _, hx⟩ rfl; exact one_notMem_renyiCylinder N hn w hx,
    fun hx ↦ ⟨fun k ↦ renyiNatDigit N (k.1 + 1) x, fun _ ↦ le_renyiNatDigit hN (Or.inl hx),
      fun _ ↦ renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx)⟩⟩
private lemma renyiCondMeasure_branch_Ico_algebra {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) (t z : I) :
    (renyiCondMeasure N t).real (Set.Ico (renyiBranch N i 0) (renyiBranch N i z)) =
      renyiTransProb N i (t : ℝ) * (renyiCondMeasure N (renyiBranch N i t)).real (Set.Iic z) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  rw [renyiCondMeasure_real_Ico hN t _ _ ((strictMono_renyiBranch hN1 hi).monotone (zero_le_I z)),
    renyiCondMeasure_real_Iic hN (renyiBranch N i t) z, coe_renyiBranch hN1 hi z,
    coe_renyiBranch hN1 hi 0, coe_renyiBranch hN1 hi t, Set.Icc.coe_zero, zero_add, sub_sub_cancel,
    sub_sub_cancel, sub_sub_cancel, renyiTransProb]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hden_z : (z : ℝ) + (i : ℝ) ≠ 0 := by linarith [z.2.1]
  have hden_0 : (i : ℝ) ≠ 0 := by linarith
  have hden_t : (t : ℝ) + (i : ℝ) ≠ 0 := by linarith [t.2.1]
  have hden_t1 : (t : ℝ) + (i : ℝ) - 1 ≠ 0 := by linarith [t.2.1]
  have hden_zti : (z : ℝ) + i - 1 + (t : ℝ) ≠ 0 := by linarith [z.2.1, t.2.1]
  have hden_ti : (i : ℝ) - 1 + (t : ℝ) ≠ 0 := by linarith [t.2.1]
  rw [show (N : ℝ) - (N : ℝ) / ((z : ℝ) + i) * (1 - (t : ℝ)) =
      (N : ℝ) * ((z : ℝ) + i - 1 + (t : ℝ)) / ((z : ℝ) + i) by field_simp; ring,
    show (N : ℝ) - (N : ℝ) / (i : ℝ) * (1 - (t : ℝ)) =
      (N : ℝ) * ((i : ℝ) - 1 + (t : ℝ)) / (i : ℝ) by field_simp; ring,
    show (N : ℝ) - (1 - (z : ℝ)) * ((N : ℝ) / ((t : ℝ) + i)) =
      (N : ℝ) * ((z : ℝ) + i - 1 + (t : ℝ)) / ((t : ℝ) + i) by field_simp; ring]
  field_simp; ring
private lemma renyiCondMeasure_first_digit_preimage {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) (t : I)
    {E : Set I} (hE : MeasurableSet E) :
    (renyiCondMeasure N t).real ({x : I | renyiDigit₁ N x = (i : ℕ∞)} ∩ renyiMap N ⁻¹' E) =
      renyiTransProb N i (t : ℝ) * (renyiCondMeasure N (renyiBranch N i t)).real E := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  have := isProbabilityMeasure_renyiCondMeasure hN (renyiBranch N i t)
  let μ₁ : Measure I :=
    ((renyiCondMeasure N t).restrict {x : I | renyiDigit₁ N x = (i : ℕ∞)}).map (renyiMap N)
  let μ₂ : Measure I :=
    ENNReal.ofReal (renyiTransProb N i (t : ℝ)) • renyiCondMeasure N (renyiBranch N i t)
  have hμ₁_fin : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine Measure.ext_of_Iic μ₁ μ₂ fun z ↦ ?_
    dsimp [μ₁, μ₂]
    rw [Measure.map_apply (measurable_renyiMap N) measurableSet_Iic,
      Measure.restrict_apply ((measurable_renyiMap N) measurableSet_Iic),
      Set.inter_comm, smul_apply, smul_eq_mul]
    have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
    by_cases hz1 : z = 1
    · subst hz1
      have hset : {x : I | renyiDigit₁ N x = (i : ℕ∞)} ∩ renyiMap N ⁻¹' Set.univ =
          Set.Ico (renyiBranch N i 0) (renyiBranch N i 1) := by
        rw [← renyiDigit₁_inter_preimage_Ico_eq hN1 hi 0 1]
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ,
          and_true, Set.mem_Ico]
        exact ⟨fun h ↦ ⟨h, zero_le_I _, Subtype.coe_lt_coe.1 (coe_renyiMap_lt_one N y)⟩,
          fun h ↦ h.1⟩
      rw [Iic_one_eq_univ, hset]
      have halg := renyiCondMeasure_branch_Ico_algebra hN hi t 1
      simp only [Iic_one_eq_univ, probReal_univ, mul_one] at halg
      rw [show (renyiCondMeasure N (renyiBranch N i t)) Set.univ = 1 from measure_univ, mul_one,
        ← halg, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hset : {x : I | renyiDigit₁ N x = (i : ℕ∞)} ∩ renyiMap N ⁻¹' Set.Iic z =
          Set.Icc (renyiBranch N i 0) (renyiBranch N i z) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
          Set.mem_Icc]
        constructor
        · rintro ⟨hdig, hyz⟩
          rw [← renyiBranch_renyiMap_of_renyiDigit₁_eq hN1 hdig]
          exact ⟨(strictMono_renyiBranch hN1 hi).monotone (zero_le_I _),
            (strictMono_renyiBranch hN1 hi).monotone hyz⟩
        · rintro ⟨h0y, hyz⟩
          have hmem : y ∈ Set.Ico (renyiBranch N i 0) (renyiBranch N i 1) :=
            ⟨h0y, lt_of_le_of_lt hyz (strictMono_renyiBranch hN1 hi (lt_one_of_ne_one hz1))⟩
          rw [← renyiDigit₁_inter_preimage_Ico_eq hN1 hi 0 1] at hmem
          have hby := renyiBranch_renyiMap_of_renyiDigit₁_eq hN1 hmem.1
          have hyz' := hyz; rw [← hby] at hyz'
          exact ⟨hmem.1, (strictMono_renyiBranch hN1 hi).le_iff_le.1 hyz'⟩
      rw [hset, ← measure_congr Ico_ae_eq_Icc,
        ← ENNReal.ofReal_toReal (measure_ne_top (renyiCondMeasure N t) _), ← measureReal_def,
        renyiCondMeasure_branch_Ico_algebra hN hi t z,
        ENNReal.ofReal_mul (renyiTransProb_nonneg hN hi t.2.1), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have happ := congr_arg (fun μ : Measure I ↦ μ.real E) hμ₁_eq_μ₂
  simp only [μ₁, μ₂, measureReal_def, Measure.map_apply (measurable_renyiMap N) hE,
    Measure.restrict_apply ((measurable_renyiMap N) hE), smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (renyiTransProb_nonneg hN hi t.2.1)] at happ
  rw [Set.inter_comm] at happ
  simpa [measureReal_def] using happ
/-- Generalized Brodén–Borel–Lévy disintegration formula on cylinders: for $2 \le N$, $t \in I$,
$\forall k,\, N \le w_k$, and Borel $E \subseteq I$,
$\rho^t_N(I(w) \cap R_N^{-n}(E)) = \rho^t_N(I(w)) \cdot \rho^{s^t_{N, n}(w)}_N(E)$. -/
theorem renyiCondMeasure_real_cylinder_inter_preimage {N n : ℕ} (hN : 2 ≤ N) (t : I)
    {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) {E : Set I} (hE : MeasurableSet E) :
    (renyiCondMeasure N t).real (renyiCylinder N w ∩ (renyiMap N)^[n] ⁻¹' E) =
      (renyiCondMeasure N t).real (renyiCylinder N w) *
        (renyiCondMeasure N (renyiWordState N t w)).real E := by
  induction n generalizing t with
  | zero => have := isProbabilityMeasure_renyiCondMeasure hN t; simp
  | succ n ih =>
    have hset_E : renyiCylinder N w ∩ (renyiMap N)^[n + 1] ⁻¹' E =
        {x : I | renyiDigit₁ N x = (w 0 : ℕ∞)} ∩
          renyiMap N ⁻¹' (renyiCylinder N (Fin.tail w) ∩ (renyiMap N)^[n] ⁻¹' E) := by
      rw [renyiCylinder_succ_eq]
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.iterate_succ_apply, and_assoc]
    have hmeas_tail_E : MeasurableSet (renyiCylinder N (Fin.tail w) ∩ (renyiMap N)^[n] ⁻¹' E) :=
      (measurableSet_renyiCylinder N _).inter (((measurable_renyiMap N).iterate n) hE)
    rw [hset_E, renyiCondMeasure_first_digit_preimage hN (hw 0) t hmeas_tail_E,
      ih (renyiBranch N (w 0) t) (w := Fin.tail w) (fun k ↦ hw k.succ), renyiCylinder_succ_eq,
      renyiCondMeasure_first_digit_preimage hN (hw 0) t (measurableSet_renyiCylinder N _),
      ← renyiWordState_succ_tail, mul_assoc]
/-- One-step cylinder measure $\rho^t_N(a_1 = i) = P_{N, i}(t)$ for $2 \le N \le i$. -/
theorem renyiCondMeasure_real_renyiCylinder_one {N i : ℕ} (hN : 2 ≤ N) (hi : N ≤ i) (t : I) :
    (renyiCondMeasure N t).real (renyiCylinder N ![i]) = renyiTransProb N i (t : ℝ) := by
  have := isProbabilityMeasure_renyiCondMeasure hN (renyiBranch N i t)
  rw [renyiCylinder_succ_eq]
  change (renyiCondMeasure N t).real
    ({x : I | renyiDigit₁ N x = (i : ℕ∞)} ∩ renyiMap N ⁻¹' renyiCylinder N (Fin.tail ![i])) = _
  rw [renyiCondMeasure_first_digit_preimage hN hi t (measurableSet_renyiCylinder N _)]; simp
/-- Positivity of cylinder measure: for $2 \le N$, $t \in I$, and $\forall k,\, N \le w_k$,
$0 < \rho^t_N(I(w))$. -/
theorem renyiCondMeasure_real_renyiCylinder_pos {N n : ℕ} (hN : 2 ≤ N) (t : I)
    {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) :
    0 < (renyiCondMeasure N t).real (renyiCylinder N w) := by
  induction n generalizing t with
  | zero => have := isProbabilityMeasure_renyiCondMeasure hN t; simp
  | succ n ih =>
    rw [renyiCylinder_succ_eq, renyiCondMeasure_first_digit_preimage hN (hw 0) t
      (measurableSet_renyiCylinder N _)]
    exact mul_pos (renyiTransProb_pos hN (hw 0) t.2.1)
      (ih (renyiBranch N (w 0) t) fun k ↦ hw k.succ)
/-- Generalized Brodén–Borel–Lévy formula for sublevel events $\{R_N^n < x\}$ on cylinders. -/
theorem renyiCondMeasure_real_cylinder_inter_preimage_Iio {N n : ℕ} (hN : 2 ≤ N) (t : I)
    {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) (x : I) :
    (renyiCondMeasure N t).real (renyiCylinder N w ∩ (renyiMap N)^[n] ⁻¹' Set.Iio x) =
      (renyiCondMeasure N t).real (renyiCylinder N w) *
        ((N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (renyiWordState N t w : ℝ)))) := by
  rw [renyiCondMeasure_real_cylinder_inter_preimage hN t hw measurableSet_Iio,
    renyiCondMeasure_real_Iio hN (renyiWordState N t w) x]
/-- Closed sublevel version of the Generalized Brodén–Borel–Lévy formula on cylinders. -/
theorem renyiCondMeasure_real_cylinder_inter_preimage_Iic {N n : ℕ} (hN : 2 ≤ N) (t : I)
    {w : Fin n → ℕ} (hw : ∀ k, N ≤ w k) (x : I) :
    (renyiCondMeasure N t).real (renyiCylinder N w ∩ (renyiMap N)^[n] ⁻¹' Set.Iic x) =
      (renyiCondMeasure N t).real (renyiCylinder N w) *
        ((N : ℝ) * (x : ℝ) / ((N : ℝ) - (1 - (x : ℝ)) * (1 - (renyiWordState N t w : ℝ)))) := by
  rw [renyiCondMeasure_real_cylinder_inter_preimage hN t hw measurableSet_Iic,
    renyiCondMeasure_real_Iic hN (renyiWordState N t w) x]

/-! ### 5. Past and Future $\sigma$-Algebras -/

/-- The past $\sigma$-algebra $\mathcal{B}^k_1 = \sigma(a_1, \ldots, a_k)$ on $I$. -/
@[instance_reducible, nolint defsWithUnderscore]
def renyiPastSigma (N k : ℕ) : MeasurableSpace I :=
  ⨆ j : Fin k, MeasurableSpace.comap (renyiDigit N (j.1 + 1)) inferInstance
theorem renyiPastSigma_def (N k : ℕ) :
    renyiPastSigma N k =
      ⨆ j : Fin k, MeasurableSpace.comap (renyiDigit N (j.1 + 1)) inferInstance := by rfl
/-- The future $\sigma$-algebra $\mathcal{B}^\infty_k = \sigma(a_k, a_{k+1}, \ldots)$ on $I$. -/
@[instance_reducible, nolint defsWithUnderscore]
def renyiFutureSigma (N k : ℕ) : MeasurableSpace I :=
  ⨆ m : ℕ, MeasurableSpace.comap (renyiDigit N (k + m)) inferInstance
theorem renyiFutureSigma_def (N k : ℕ) :
    renyiFutureSigma N k =
      ⨆ m : ℕ, MeasurableSpace.comap (renyiDigit N (k + m)) inferInstance := by rfl
/-- Every set in `renyiPastSigma N k` is Borel measurable on $I$. -/
theorem renyiPastSigma_le (N k : ℕ) : renyiPastSigma N k ≤ (inferInstance : MeasurableSpace I) :=
  iSup_le fun j ↦ (measurable_renyiDigit N (j.1 + 1)).comap_le
/-- Every set in `renyiFutureSigma N k` is Borel measurable on $I$. -/
theorem renyiFutureSigma_le (N k : ℕ) :
    renyiFutureSigma N k ≤ (inferInstance : MeasurableSpace I) :=
  iSup_le fun m ↦ (measurable_renyiDigit N (k + m)).comap_le
/-- Monotonicity of the filtration `k ↦ renyiPastSigma N k`. -/
theorem renyiPastSigma_mono (N : ℕ) : Monotone (renyiPastSigma N) := fun _ _ hk ↦
  iSup_le fun j ↦ le_iSup_of_le ⟨j.1, j.2.trans_le hk⟩ le_rfl
/-- Antitonicity of the tail $\sigma$-algebras `k ↦ renyiFutureSigma N k`. -/
theorem renyiFutureSigma_anti (N : ℕ) : Antitone (renyiFutureSigma N) := fun k₁ k₂ hk ↦
  iSup_le fun m ↦ by
    rw [show k₂ + m = k₁ + (k₂ - k₁ + m) by omega]; exact le_iSup_of_le (k₂ - k₁ + m) le_rfl
private lemma measurableSet_biUnion_of_countable {α β : Type*} [MeasurableSpace α] [Countable β]
    (W : Set β) {f : β → Set α} (hf : ∀ w ∈ W, MeasurableSet (f w)) :
    MeasurableSet (⋃ w ∈ W, f w) := MeasurableSet.biUnion (Set.to_countable W) hf
/-- Every $k$-th order cylinder is measurable with respect to `renyiPastSigma N k`. -/
theorem measurableSet_renyiPastSigma_renyiCylinder (N : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    @MeasurableSet I (renyiPastSigma N k) (renyiCylinder N w) := by
  rw [show renyiCylinder N w = ⋂ j : Fin k, renyiDigit N (j.1 + 1) ⁻¹' {(w j : ℕ∞)} by
    ext x; simp [renyiCylinder]]
  exact @MeasurableSet.iInter I (Fin k) (renyiPastSigma N k) _ _ fun j ↦
    le_iSup (fun i : Fin k ↦ MeasurableSpace.comap (renyiDigit N (i.1 + 1)) inferInstance) j
      _ ⟨{(w j : ℕ∞)}, measurableSet_singleton _, rfl⟩
/-- Cylinder partition characterization of $\mathcal{B}^k_1$: for $1 \le N$ and $1 \le k$, a set
$A \subseteq I$ is measurable with respect to `renyiPastSigma N k` iff $A \setminus \{1\}$ is a
union of admissible $k$-th order cylinders. -/
theorem measurableSet_renyiPastSigma_iff {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (A : Set I) :
    @MeasurableSet I (renyiPastSigma N k) A ↔
      ∃ W : Set (Fin k → ℕ), (∀ w ∈ W, ∀ j : Fin k, N ≤ w j) ∧
        A \ {(1 : I)} = ⋃ w ∈ W, renyiCylinder N w := by
  let D : I → Fin k → ℕ∞ := fun x j ↦ renyiDigit N (j.1 + 1) x
  have hcomap_eq : renyiPastSigma N k = MeasurableSpace.comap D inferInstance := by
    rw [renyiPastSigma_def, show (inferInstance : MeasurableSpace (Fin k → ℕ∞)) =
      ⨆ j : Fin k, MeasurableSpace.comap (Function.eval j) inferInstance from rfl,
      MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]; rfl
  constructor
  · intro hA
    rw [hcomap_eq] at hA; rcases hA with ⟨S, _, rfl⟩
    refine ⟨{w : Fin k → ℕ | (∀ j, N ≤ w j) ∧ (fun j ↦ (w j : ℕ∞)) ∈ S}, fun _ hw ↦ hw.1, ?_⟩
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    by_cases hx1 : x = 1
    · subst hx1
      simp only [not_true_eq_false, and_false, false_iff, not_exists]
      intro w _ hmem; exact one_notMem_renyiCylinder N hk w hmem
    · simp only [hx1, not_false_eq_true, and_true]
      constructor
      · intro hxS
        refine ⟨fun j ↦ renyiNatDigit N (j.1 + 1) x,
          ⟨fun _ ↦ le_renyiNatDigit hN (Or.inl hx1), ?_⟩,
          fun _ ↦ renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1)⟩
        rwa [show (fun j : Fin k ↦ (renyiNatDigit N (j.1 + 1) x : ℕ∞)) = D x from
          funext fun _ ↦ (renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1)).symm]
      · rintro ⟨w, ⟨_, hwS⟩, hxw⟩
        rwa [show D x = fun j ↦ (w j : ℕ∞) from funext hxw]
  · rintro ⟨W, _, hAW⟩
    have h1_meas : @MeasurableSet I (renyiPastSigma N k) {(1 : I)} := by
      rw [show {(1 : I)} = renyiDigit N 1 ⁻¹' {(⊤ : ℕ∞)} by ext x; simp]
      exact le_iSup (fun j : Fin k ↦ MeasurableSpace.comap (renyiDigit N (j.1 + 1)) inferInstance)
        ⟨0, hk⟩ _ ⟨{⊤}, measurableSet_singleton _, rfl⟩
    have hunion_meas : @MeasurableSet I (renyiPastSigma N k) (⋃ w ∈ W, renyiCylinder N w) :=
      @measurableSet_biUnion_of_countable I (Fin k → ℕ) (renyiPastSigma N k) _ W _
        fun w _ ↦ measurableSet_renyiPastSigma_renyiCylinder N w
    by_cases h1A : (1 : I) ∈ A
    · rw [(Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 h1A)).symm, hAW]
      exact @MeasurableSet.union I (renyiPastSigma N k) _ _ hunion_meas h1_meas
    · rw [(Set.sdiff_singleton_eq_self h1A).symm, hAW]; exact hunion_meas
private lemma renyiFutureSigma_one_eq {N : ℕ} (hN : 2 ≤ N) :
    renyiFutureSigma N 1 = (inferInstance : MeasurableSpace I) := by
  refine le_antisymm (renyiFutureSigma_le N 1) ?_
  let toNatSeq : (ℕ → ℕ∞) → (ℕ → ℕ) := fun u m ↦ (u m).toNat
  have h_toNat : Measurable toNatSeq :=
    measurable_pi_iff.2 fun m ↦ (measurable_of_countable ENat.toNat).comp (measurable_pi_apply m)
  let Ψ : (ℕ → ℕ∞) → I := fun u ↦
    if u 0 = ⊤ then 1 else renyiContFractEval N (fun m ↦ max N (toNatSeq u m))
  have hΨ : Measurable Ψ := Measurable.ite
    (measurable_pi_apply 0 (measurableSet_singleton ⊤)) measurable_const
    ((measurable_renyiContFractEval_max N).comp h_toNat)
  let E : I → (ℕ → ℕ∞) := fun x m ↦ renyiDigit N (1 + m) x
  have hE : Measurable[renyiFutureSigma N 1, inferInstance] E :=
    (@measurable_pi_iff I ℕ (fun _ ↦ ℕ∞) (renyiFutureSigma N 1) _ E).2 fun m ↦
      @Measurable.of_comap_le I ℕ∞ (renyiFutureSigma N 1) _ (renyiDigit N (1 + m))
        (le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (renyiDigit N (1 + r)) inferInstance) m)
  have hid : Ψ ∘ E = id := by
    ext x; simp only [Function.comp_apply, id_eq, Ψ, E, toNatSeq]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · have h0 : renyiDigit N (1 + 0) x ≠ ⊤ := by simp [hx1]
      simp only [h0, ↓reduceIte]
      have hseq : (fun m ↦ max N (renyiDigit N (1 + m) x).toNat) =
          fun m ↦ renyiNatDigit N (m + 1) x := funext fun m ↦ by
        rw [Nat.add_comm 1 m, renyiDigit_eq_coe_renyiNatDigit N (Or.inl hx1), ENat.toNat_natCast,
          max_eq_right (le_renyiNatDigit (Nat.one_le_of_lt hN) (Or.inl hx1))]
      rw [hseq, renyiContFractEval_renyiNatDigit hN hx1]
  have hmeas_id : Measurable[renyiFutureSigma N 1, inferInstance] (id : I → I) :=
    hid ▸ hΨ.comp (mα := renyiFutureSigma N 1) hE
  simpa [MeasurableSpace.comap_id] using hmeas_id.comap_le
/-- Exact characterization of the future $\sigma$-algebra $\mathcal{B}^\infty_k$ as
$R_N^{-(k-1)}(\mathcal{B}_I)$ for $2 \le N$ and $1 \le k$. -/
theorem renyiFutureSigma_eq_comap {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) :
    renyiFutureSigma N k =
      MeasurableSpace.comap ((renyiMap N)^[k - 1]) (inferInstance : MeasurableSpace I) := by
  have hshift : ∀ m : ℕ, renyiDigit N (k + m) =
      (renyiDigit N (1 + m)) ∘ ((renyiMap N)^[k - 1]) := fun m ↦ funext fun x ↦ by
    rw [Function.comp_apply, renyiDigit_def, renyiDigit_def, show k + m - 1 = m + (k - 1) by omega,
      Nat.add_sub_cancel_left, Function.iterate_add_apply]
  rw [renyiFutureSigma_def]; simp_rw [hshift, ← MeasurableSpace.comap_comp]
  rw [← MeasurableSpace.comap_iSup, ← renyiFutureSigma_def, renyiFutureSigma_one_eq hN]

end Papers.arxiv_2309_12649
