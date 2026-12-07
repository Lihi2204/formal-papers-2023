module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanshui Zhang, Hongxia Wang, "Optimization
   Methods Rooting in Optimal Control", arXiv:2312.01334v3, https://arxiv.org/abs/2312.01334v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit OCP-Based Optimization Algorithm and Algebraic Properties

This module formalizes the linearized coupled recursion (Eqs. (7)–(8)), the
decoupled explicit gain recursion (Eqs. (9)–(10)), Algorithm 1, the Newton
limit $R = 0$ (Remark 4), and singular-Hessian well-posedness ($f^{(2)}(x) = 0$, Remark 9) from
Section 3 of Zhang and Wang (`arXiv:2312.01334v3`).

## Main declarations

* `coupledLinearizedGain`: coupled backward gain recursion $g_k$ (Eq. (8)).
* `coupledLinearizedGain_of_taylor_implicit`: derivation of Eq. (8) from the first-order
  Taylor linearization of the implicit OCP update Eq. (6).
* `explicitGain`: decoupled backward gain recursion $\bar g_l(x)$ (Eq. (10)).
* `explicitGain_eq_coupled_frozen`: equivalence with the coupled sum recursion at frozen $x$.
* `explicitGain_eq_geom_sum` / `explicitGain_eq_closed_form`: finite geometric series and
  closed-form formulas for $\bar g_l(x)$.
* `fixedGainStep` / `fixedGainIter`: fixed-step iteration $x_{k+1} = x_k - \bar g_0(x_k)$
  (Eq. (11)).
* `alg1Step` / `alg1Iter`: varying-step Algorithm 1 iteration $x_{k+1} = x_k - \bar g_k(x_k)$
  (Eq. (9)).
* `fixedGainStep_zero_weight` / `alg1Step_zero_weight`: recovery of Newton's method at $R = 0$.
* `explicitGain_singular_hessian`: well-posedness when $f^{(2)}(x) = 0$ and $R \neq 0$.

## Source correspondence

* `main.tex:169-174` (Eqs. (7)–(8)): linearized coupled recursion.
* `main.tex:177-181` (Eqs. (9)–(10)): decoupled explicit recursion.
* `main.tex:195-203` (Algorithm 1 & Remark 4): algorithm definition and $R = 0$ Newton limit.
* `main.tex:366-367`, `main.tex:495` (Eqs. (11)–(12), Eq. (26)):
  iteration maps $\phi(x) = x - \bar g_0(x)$ and $\psi_i(x) = x - \bar g_i(x)$.
* `main.tex:517-520` (Remark 9): non-singularity of $R + f^{(2)}(x)$ when $f^{(2)}(x) = 0$ and
  $R > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2312_01334

/-- Auxiliary backward recursion for `coupledLinearizedGain`, indexed by `m = N - k`. -/
noncomputable def coupledLinearizedGainAux (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => deriv f (x N) / (R + deriv (deriv f) (x N))
  | m + 1 =>
    (deriv f (x (N - (m + 1))) + ∑ i ∈ Finset.Icc (N - (m + 1) + 1) N,
      (deriv f (x i) - deriv (deriv f) (x i) *
        if _hi : N - (m + 1) < i then coupledLinearizedGainAux f R N x (N - i) else 0)) /
      (R + deriv (deriv f) (x (N - (m + 1))))
termination_by m => m
decreasing_by
  omega

/-- Coupled backward gain $g_k$ (Eq. (8)) obtained by first-order Taylor expansion of
$f'(x_i)$ around $x_{i-1}$ in the implicit OCP update Eq. (6). -/
noncomputable def coupledLinearizedGain (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  coupledLinearizedGainAux f R N x (N - k)

lemma coupledLinearizedGain_def (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    coupledLinearizedGain f R N x k = coupledLinearizedGainAux f R N x (N - k) :=
  rfl

@[simp]
lemma coupledLinearizedGain_top (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℕ → ℝ) :
    coupledLinearizedGain f R N x N = deriv f (x N) / (R + deriv (deriv f) (x N)) := by
  rw [coupledLinearizedGain_def, Nat.sub_self, coupledLinearizedGainAux.eq_1]

theorem coupledLinearizedGain_of_lt (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℕ → ℝ)
    {k : ℕ} (hk : k < N) :
    coupledLinearizedGain f R N x k =
      (deriv f (x k) + ∑ i ∈ Finset.Icc (k + 1) N,
        (deriv f (x i) - deriv (deriv f) (x i) * coupledLinearizedGain f R N x i)) /
        (R + deriv (deriv f) (x k)) := by
  have hsub : N - k = (N - k - 1) + 1 := by omega
  have hsub' : N - ((N - k - 1) + 1) = k := by omega
  rw [coupledLinearizedGain_def, hsub, coupledLinearizedGainAux.eq_2, hsub']
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hki : k < i := by
    have := (Finset.mem_Icc.mp hi).1
    omega
  rw [dite_eq_left hki, ← coupledLinearizedGain_def]

/-- Algebraic derivation of Eq. (8) from the first-order Taylor linearization of
Eq. (6): if
$R(x_k - x_{k+1}) = \sum_{i=k+1}^{N+1} (f'(x_{i-1}) + f^{(2)}(x_{i-1})(x_i - x_{i-1}))$
with $g_j = x_j - x_{j+1}$ and $R + f^{(2)}(x_k) \neq 0$, then $g_k$ satisfies Eq. (8). -/
theorem coupledLinearizedGain_of_taylor_implicit (f : ℝ → ℝ) (R : ℝ) (N : ℕ)
    (x g : ℕ → ℝ) {k : ℕ} (hk : k ≤ N)
    (hstep : ∀ j ≤ N, g j = x j - x (j + 1))
    (hlin : R * (x k - x (k + 1)) =
      ∑ i ∈ Finset.Icc (k + 1) (N + 1),
        (deriv f (x (i - 1)) + deriv (deriv f) (x (i - 1)) * (x i - x (i - 1))))
    (hden : R + deriv (deriv f) (x k) ≠ 0) :
    g k = (deriv f (x k) + ∑ i ∈ Finset.Icc (k + 1) N,
      (deriv f (x i) - deriv (deriv f) (x i) * g i)) / (R + deriv (deriv f) (x k)) := by
  have hshift :
      ∑ i ∈ Finset.Icc (k + 1) (N + 1),
        (deriv f (x (i - 1)) + deriv (deriv f) (x (i - 1)) * (x i - x (i - 1))) =
      ∑ j ∈ Finset.Icc k N, (deriv f (x j) - deriv (deriv f) (x j) * g j) := by
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hjle : i - 1 ≤ N := by omega
      have hsucc : (i - 1) + 1 = i := by omega
      have hdiff : x i - x (i - 1) = -g (i - 1) := by
        rw [hstep (i - 1) hjle, hsucc]
        ring
      rw [hdiff]
      ring
  have hsplit : ∑ j ∈ Finset.Icc k N, (deriv f (x j) - deriv (deriv f) (x j) * g j) =
      (deriv f (x k) - deriv (deriv f) (x k) * g k) +
        ∑ i ∈ Finset.Icc (k + 1) N, (deriv f (x i) - deriv (deriv f) (x i) * g i) := by
    have hkmem : k ∈ Finset.Icc k N := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    rw [← Finset.add_sum_erase _ _ hkmem]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← hstep k hk, hshift, hsplit] at hlin
  rw [eq_div_iff hden]
  linarith

/-- Auxiliary backward recursion for `explicitGain`, indexed by `m = N - l`. -/
noncomputable def explicitGainAux (f : ℝ → ℝ) (R : ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => deriv f x / (R + deriv (deriv f) x)
  | m + 1 => (deriv f x + R * explicitGainAux f R x m) / (R + deriv (deriv f) x)

/-- Decoupled explicit gain $\bar g_l(x)$ (Eq. (10) / Eq. (12)) obtained by
freezing $x_i = x$ for $i \ge l + 1$ in Eq. (8). -/
noncomputable def explicitGain (f : ℝ → ℝ) (R : ℝ) (N l : ℕ) (x : ℝ) : ℝ :=
  explicitGainAux f R x (N - l)

lemma explicitGain_def (f : ℝ → ℝ) (R : ℝ) (N l : ℕ) (x : ℝ) :
    explicitGain f R N l x = explicitGainAux f R x (N - l) :=
  rfl

@[simp]
lemma explicitGain_ge (f : ℝ → ℝ) (R : ℝ) {N l : ℕ} (hl : N ≤ l) (x : ℝ) :
    explicitGain f R N l x = deriv f x / (R + deriv (deriv f) x) := by
  have h0 : N - l = 0 := Nat.sub_eq_zero_of_le hl
  rw [explicitGain_def, h0, explicitGainAux]

theorem explicitGain_of_lt (f : ℝ → ℝ) (R : ℝ) {N l : ℕ} (hl : l < N) (x : ℝ) :
    explicitGain f R N l x =
      (deriv f x + R * explicitGain f R N (l + 1) x) / (R + deriv (deriv f) x) := by
  have hsub : N - l = (N - (l + 1)) + 1 := by omega
  rw [explicitGain_def, hsub, explicitGainAux, ← explicitGain_def]

@[simp]
theorem explicitGain_eq_zero_of_deriv_zero {f : ℝ → ℝ} {x : ℝ} (hf : deriv f x = 0)
    (R : ℝ) (N l : ℕ) :
    explicitGain f R N l x = 0 := by
  rw [explicitGain_def]
  induction N - l with
  | zero => simp [explicitGainAux, hf]
  | succ m ih => simp [explicitGainAux, hf, ih]

/-- Equivalence between `explicitGain` (Eq. (10)) and the coupled sum recursion
(Eq. (8)) evaluated at a frozen state $x$. -/
theorem explicitGain_eq_coupled_frozen (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℝ)
    (hden : R + deriv (deriv f) x ≠ 0) {l : ℕ} (hl : l ≤ N) :
    explicitGain f R N l x =
      (deriv f x + ∑ i ∈ Finset.Icc (l + 1) N,
        (deriv f x - deriv (deriv f) x * explicitGain f R N i x)) /
        (R + deriv (deriv f) x) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
  induction m generalizing l with
  | zero =>
    have hlN : l = N := by omega
    subst hlN
    simp
  | succ m ih =>
    have hlt : l < N := by omega
    have hl1 : l + 1 ≤ N := by omega
    have hsum_split :
        ∑ i ∈ Finset.Icc (l + 1) N,
          (deriv f x - deriv (deriv f) x * explicitGain f R N i x) =
        (deriv f x - deriv (deriv f) x * explicitGain f R N (l + 1) x) +
          ∑ i ∈ Finset.Icc (l + 2) N,
            (deriv f x - deriv (deriv f) x * explicitGain f R N i x) := by
      have hmem : l + 1 ∈ Finset.Icc (l + 1) N := Finset.mem_Icc.mpr ⟨le_rfl, hl1⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    have ih1 := ih hl1 (by omega)
    have hmul : (R + deriv (deriv f) x) * explicitGain f R N (l + 1) x =
        deriv f x + ∑ i ∈ Finset.Icc (l + 2) N,
          (deriv f x - deriv (deriv f) x * explicitGain f R N i x) := by
      rw [ih1]
      exact mul_div_cancel₀ _ hden
    rw [explicitGain_of_lt f R hlt x, hsum_split]
    congr 1
    linarith

/-- Finite geometric series expansion of `explicitGain`:
$\bar g_l(x) = f'(x) \sum_{j=0}^{N-l} \frac{R^j}{(R + f^{(2)}(x))^{j+1}}$. -/
theorem explicitGain_eq_geom_sum (f : ℝ → ℝ) (R : ℝ) (N l : ℕ) (x : ℝ) :
    explicitGain f R N l x =
      deriv f x * ∑ j ∈ Finset.range (N - l + 1),
        R ^ j / (R + deriv (deriv f) x) ^ (j + 1) := by
  rw [explicitGain_def]
  generalize N - l = m
  induction m with
  | zero =>
    simp [explicitGainAux, div_eq_mul_inv]
  | succ m ih =>
    set d := R + deriv (deriv f) x
    rw [explicitGainAux, ih]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        R * (R ^ j / d ^ (j + 1)) / d = R ^ (j + 1) / d ^ (j + 1 + 1) := by
      intro j _
      rw [pow_succ' R j, pow_succ d (j + 1)]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hsum_shift :
        1 / d + ∑ j ∈ Finset.range (m + 1), R ^ (j + 1) / d ^ (j + 1 + 1) =
          ∑ j ∈ Finset.range (m + 1 + 1), R ^ j / d ^ (j + 1) := by
      rw [Finset.sum_range_succ' (fun j ↦ R ^ j / d ^ (j + 1)) (m + 1)]
      simp [add_comm, add_left_comm]
    have hmul_sum :
        R * (deriv f x * ∑ j ∈ Finset.range (m + 1), R ^ j / d ^ (j + 1)) =
          deriv f x * ∑ j ∈ Finset.range (m + 1), R * (R ^ j / d ^ (j + 1)) := by
      rw [← mul_assoc, mul_comm R (deriv f x), mul_assoc, Finset.mul_sum]
    rw [hmul_sum, ← hsum_shift, mul_add, add_div]
    congr 1
    · ring
    · have hsum1 : (∑ j ∈ Finset.range (m + 1), R * (R ^ j / d ^ (j + 1))) * d⁻¹ =
          ∑ j ∈ Finset.range (m + 1), (R * (R ^ j / d ^ (j + 1))) * d⁻¹ :=
        Finset.sum_mul _ _ _
      have hsum2 : deriv f x * ∑ j ∈ Finset.range (m + 1), (R * (R ^ j / d ^ (j + 1))) * d⁻¹ =
          ∑ j ∈ Finset.range (m + 1), deriv f x * ((R * (R ^ j / d ^ (j + 1))) * d⁻¹) :=
        Finset.mul_sum _ _ _
      have hsum3 : deriv f x * ∑ j ∈ Finset.range (m + 1), R ^ (j + 1) / d ^ (j + 1 + 1) =
          ∑ j ∈ Finset.range (m + 1), deriv f x * (R ^ (j + 1) / d ^ (j + 1 + 1)) :=
        Finset.mul_sum _ _ _
      rw [div_eq_mul_inv, mul_assoc, hsum1, hsum2, hsum3]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← div_eq_mul_inv, hterm j hj]

/-- Closed-form expression for `explicitGain` when $f^{(2)}(x) \neq 0$ and
$R + f^{(2)}(x) \neq 0$:
$\bar g_l(x) = \frac{f'(x)}{f^{(2)}(x)}
\left(1 - \left(\frac{R}{R + f^{(2)}(x)}\right)^{N-l+1}\right)$. -/
theorem explicitGain_eq_closed_form (f : ℝ → ℝ) (R : ℝ) (N l : ℕ) {x : ℝ}
    (hf2 : deriv (deriv f) x ≠ 0) (hden : R + deriv (deriv f) x ≠ 0) :
    explicitGain f R N l x =
      (deriv f x / deriv (deriv f) x) *
        (1 - (R / (R + deriv (deriv f) x)) ^ (N - l + 1)) := by
  rw [explicitGain_eq_geom_sum f R N l x]
  set d := R + deriv (deriv f) x
  set r := R / d
  have hr1 : r ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hden] at h
    apply hf2
    linarith
  have hsum_eq : ∑ j ∈ Finset.range (N - l + 1), R ^ j / d ^ (j + 1) =
      (1 / d) * ∑ j ∈ Finset.range (N - l + 1), r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [r, pow_succ, div_eq_mul_inv, mul_inv]
    ring
  have h1r : 1 - r = deriv (deriv f) x / d := by
    have hmul : (1 - R / d) * d = deriv (deriv f) x := by
      rw [sub_mul, div_mul_cancel₀ _ hden]
      simp only [d]
      ring
    rw [eq_div_iff hden]
    exact hmul
  rw [hsum_eq, geom_sum_eq hr1]
  have hgeom_rewrite :
      (r ^ (N - l + 1) - 1) / (r - 1) = (1 - r ^ (N - l + 1)) / (1 - r) := by
    rw [← neg_sub (1 : ℝ) (r ^ (N - l + 1)), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
  rw [hgeom_rewrite, h1r]
  field_simp [hf2, hden]

/-- Fixed-gain iteration map $\phi(x) = x - \bar g_0(x)$ (Eqs. (11) and (14),
`main.tex:366,381`). -/
noncomputable def fixedGainStep (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  x - explicitGain f R N 0 x

lemma fixedGainStep_def (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x : ℝ) :
    fixedGainStep f R N x = x - explicitGain f R N 0 x :=
  rfl

/-- Fixed-gain iteration sequence $x_{k+1} = x_k - \bar g_0(x_k)$ (Eq. (11)). -/
noncomputable def fixedGainIter (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) (k : ℕ) : ℝ :=
  (fixedGainStep f R N)^[k] x₀

lemma fixedGainIter_def (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) (k : ℕ) :
    fixedGainIter f R N x₀ k = (fixedGainStep f R N)^[k] x₀ :=
  rfl

@[simp]
lemma fixedGainIter_zero (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) :
    fixedGainIter f R N x₀ 0 = x₀ :=
  rfl

@[simp]
lemma fixedGainIter_succ (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) (k : ℕ) :
    fixedGainIter f R N x₀ (k + 1) = fixedGainStep f R N (fixedGainIter f R N x₀ k) :=
  Function.iterate_succ_apply' (fixedGainStep f R N) k x₀

/-- Varying-step iteration map $\psi_k(x) = x - \bar g_k(x)$ (Eq. (9), Eq. (26)). -/
noncomputable def alg1Step (f : ℝ → ℝ) (R : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  x - explicitGain f R N k x

lemma alg1Step_def (f : ℝ → ℝ) (R : ℝ) (N k : ℕ) (x : ℝ) :
    alg1Step f R N k x = x - explicitGain f R N k x :=
  rfl

/-- Algorithm 1 sequence $x_{k+1} = x_k - \bar g_k(x_k)$ (Eqs. (9)–(10)). -/
noncomputable def alg1Iter (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => alg1Step f R N k (alg1Iter f R N x₀ k)

@[simp]
lemma alg1Iter_zero (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) :
    alg1Iter f R N x₀ 0 = x₀ :=
  rfl

@[simp]
lemma alg1Iter_succ (f : ℝ → ℝ) (R : ℝ) (N : ℕ) (x₀ : ℝ) (k : ℕ) :
    alg1Iter f R N x₀ (k + 1) = alg1Step f R N k (alg1Iter f R N x₀ k) :=
  rfl

/-- Remark 4 (`main.tex:201-203`): when $R = 0$, $\bar g_l(x) = f'(x) / f^{(2)}(x)$ for every
stage $l$. -/
@[simp]
theorem explicitGain_zero_weight (f : ℝ → ℝ) (N l : ℕ) (x : ℝ) :
    explicitGain f 0 N l x = deriv f x / deriv (deriv f) x := by
  rw [explicitGain_def]
  cases N - l <;> simp [explicitGainAux]

/-- When $R = 0$, `fixedGainStep` recovers the classical Newton step $x - f'(x)/f^{(2)}(x)$. -/
theorem fixedGainStep_zero_weight (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    fixedGainStep f 0 N x = x - deriv f x / deriv (deriv f) x := by
  simp [fixedGainStep_def]

/-- When $R = 0$, Algorithm 1 recovers the classical Newton step $x - f'(x)/f^{(2)}(x)$. -/
theorem alg1Step_zero_weight (f : ℝ → ℝ) (N k : ℕ) (x : ℝ) :
    alg1Step f 0 N k x = x - deriv f x / deriv (deriv f) x := by
  simp [alg1Step_def]

/-- Remark 9 (`main.tex:517-520`): even at a singular Hessian point $f^{(2)}(x) = 0$, the explicit
gain remains well-defined whenever $R \neq 0$, evaluating to $(N - l + 1) f'(x) / R$. -/
theorem explicitGain_singular_hessian {f : ℝ → ℝ} {x : ℝ} (hf2 : deriv (deriv f) x = 0)
    {R : ℝ} (hR : R ≠ 0) (N l : ℕ) :
    explicitGain f R N l x = ((N - l + 1 : ℕ) : ℝ) * deriv f x / R := by
  rw [explicitGain_eq_geom_sum f R N l x, hf2]
  have hterm : ∀ j ∈ Finset.range (N - l + 1), R ^ j / (R + 0) ^ (j + 1) = 1 / R := by
    intro j _
    rw [add_zero, pow_succ]
    field_simp [hR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

end Papers.arxiv_2312_01334

end
