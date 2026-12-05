module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Mean Squared Linking Number of Monotonic Cycles

This module formalizes the generating-function derivative lemma, the exact mean squared linking
number for disjoint monotonic cycles with $i$ interior edges, and the $\Theta(n)$ asymptotic
growth of the overall mean squared linking number across pairs of disjoint $n$-cycles in $K_{2n}$.

## Main declarations

- `iteratedDeriv_x_pow_div_one_sub_pow`: exact formula
  $g^{(k)}(0) = k! \binom{k - n + m - 1}{m - 1}$ (and $0$ when $k < n$) for
  $g(x) = x^n / (1 - x)^m$ with $m \ge 1$ and $k \ge 0$.
- `iteratedDeriv_linkingEGF_zero`: $(2i - 1)$-st derivative evaluation at $x = 0$ of the
  second-moment Eulerian exponential generating function limit, yielding $(2i - 1)! (i / 6)$
  for $i \ge 2$.
- `eulerianLinkingCount`, `eulerianLinkingProb`, `meanSquaredLinkingOfInteriorEdges`:
  Eulerian-number distribution of linking numbers $\ell \in [-(i - 1), i - 1]$ for disjoint
  cycles with $i$ interior edges and its second moment $\mathbb{E}[\ell(P \cup Q)^2]$.
- `meanSquaredLinkingOfInteriorEdges_one`, `meanSquaredLinkingOfInteriorEdges_eq`: exact
  evaluation $\mathbb{E}[\ell(P \cup Q)^2] = 0$ for $i = 1$ and $\mathbb{E}[\ell(P \cup Q)^2] =
  i / 6$ for $i \ge 2$.
- `totalMeanSquaredLinking`, `totalMeanSquaredLinking_eq`, `totalMeanSquaredLinking_bounds`,
  `totalMeanSquaredLinking_isTheta`, `tendsto_totalMeanSquaredLinking_div`: closed-form
  Vandermonde evaluation
  $\frac{n}{6}\left(\frac{n}{2n - 1} - \binom{2n - 1}{n - 1}^{-1}\right)$, sharp two-sided bounds
  $\frac{n}{12} \le f(n) \le \frac{n}{6}$ for $n \ge 3$, $\Theta(n)$ asymptotic order, and
  asymptotic slope $f(n) / n \to 1 / 12$.

## Source correspondence

- Section 4, Lemma 9 (, `rev4.tex` lines 796–816):
  `iteratedDeriv_x_pow_div_one_sub_pow`.
- Section 4, Theorem 10 (, `rev4.tex` lines 823–934):
  `iteratedDeriv_linkingEGF_zero`, `eulerianLinkingCount`, `eulerianLinkingProb`,
  `meanSquaredLinkingOfInteriorEdges`, `meanSquaredLinkingOfInteriorEdges_one`, and
  `meanSquaredLinkingOfInteriorEdges_eq`.
- Section 4, Theorem 11 (, `rev4.tex` lines 942–1005) and asymptotic
  slope (`rev4.tex` lines 1007–1010): `totalMeanSquaredLinking`, `totalMeanSquaredLinking_eq`,
  `totalMeanSquaredLinking_bounds`, `totalMeanSquaredLinking_isTheta`, and
  `tendsto_totalMeanSquaredLinking_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

/-! ### Generating-function iterated derivative identity -/

section IteratedDerivative

private lemma succ_mul_choose_succ (m k : ℕ) :
    (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
  by_cases hkm : k ≤ m
  · have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
    have h2 := Nat.choose_mul_factorial_mul_factorial hkm
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub, Nat.factorial_succ m, Nat.factorial_succ k] at h1
    refine Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))) ?_
    calc
      (k + 1) * (m + 1).choose (k + 1) * (k.factorial * (m - k).factorial)
          = (m + 1).choose (k + 1) * ((k + 1) * k.factorial) * (m - k).factorial := by ring
      _ = (m + 1) * m.factorial := h1
      _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [h2]
      _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
  · have h1 : (m + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma prod_range_add_eq_factorial_mul_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (∏ j ∈ Finset.range k, (m + j)) = k.factorial * (k + m - 1).choose (m - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have h1 : k + 1 + m - 1 = (k + m - 1) + 1 := by omega
    have h2 : m + k = (k + m - 1) + 1 := by omega
    rw [h1, h2]
    have hchoose : (k + 1) * ((k + m - 1) + 1).choose (m - 1) =
        ((k + m - 1) + 1) * (k + m - 1).choose (m - 1) := by
      have hsymm1 : ((k + m - 1) + 1).choose (k + 1) = ((k + m - 1) + 1).choose (m - 1) := by
        have h := Nat.choose_symm (n := (k + m - 1) + 1) (k := m - 1) (by omega)
        have hsub : (k + m - 1) + 1 - (m - 1) = k + 1 := by omega
        rwa [hsub] at h
      have hsymm2 : (k + m - 1).choose k = (k + m - 1).choose (m - 1) := by
        have h := Nat.choose_symm (n := k + m - 1) (k := m - 1) (by omega)
        have hsub : k + m - 1 - (m - 1) = k := by omega
        rwa [hsub] at h
      rw [← hsymm1, ← hsymm2, succ_mul_choose_succ]
    calc
      k.factorial * (k + m - 1).choose (m - 1) * ((k + m - 1) + 1)
          = k.factorial * (((k + m - 1) + 1) * (k + m - 1).choose (m - 1)) := by ring
      _ = k.factorial * ((k + 1) * ((k + m - 1) + 1).choose (m - 1)) := by rw [← hchoose]
      _ = (k + 1) * k.factorial * ((k + m - 1) + 1).choose (m - 1) := by ring

private lemma iteratedDeriv_one_div_one_sub_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ (1 : ℝ) / (1 - x) ^ m) 0 =
      (k.factorial : ℝ) * ((k + m - 1).choose (m - 1) : ℝ) := by
  have hfun : (fun x : ℝ ↦ (1 : ℝ) / (1 - x) ^ m) = fun x : ℝ ↦ (1 - x) ^ (-(m : ℤ)) := by
    ext x
    simp [zpow_neg]
  rw [hfun, iteratedDeriv_comp_const_sub k (fun y : ℝ ↦ y ^ (-(m : ℤ))) 1]
  dsimp only
  rw [sub_zero, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  simp only [smul_eq_mul, one_zpow, mul_one, Int.cast_neg, Int.cast_natCast]
  have hprod : (-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (-(m : ℝ) - (j : ℝ))) =
      ∏ j ∈ Finset.range k, ((m + j : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      push_cast
      ring
  rw [hprod, ← Nat.cast_prod, prod_range_add_eq_factorial_mul_choose hm k, Nat.cast_mul]

private lemma contDiffAt_x_pow_div_one_sub_pow (n m : ℕ) :
    ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ n / (1 - x) ^ m) 0 := by
  have hnum : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ n) 0 := contDiffAt_id.pow n
  have hden : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (1 - x) ^ m) 0 :=
    (contDiffAt_const.sub contDiffAt_id).pow m
  exact hnum.div hden (by simp)

private lemma iteratedDeriv_x_pow_div_one_sub_pow_all {n m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ x ^ n / (1 - x) ^ m) 0 =
      (k.factorial : ℝ) * (if n ≤ k then ((k - n + m - 1).choose (m - 1) : ℝ) else 0) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact iteratedDeriv_one_div_one_sub_pow hm k
  | succ n ih =>
    have hfun : (fun x : ℝ ↦ x ^ (n + 1) / (1 - x) ^ m) =
        id * (fun x : ℝ ↦ x ^ n / (1 - x) ^ m) := by
      ext x
      simp only [Pi.mul_apply, id_eq]
      rw [pow_succ', mul_div_assoc]
    rw [hfun, iteratedDeriv_mul (contDiffAt_id.of_le le_top)
      ((contDiffAt_x_pow_div_one_sub_pow n m).of_le le_top)]
    simp only [iteratedDeriv_id]
    rcases k with _ | k
    · simp
    · rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range k,
          (((k + 1).choose (x + 1 + 1) : ℝ) *
            (if x + 1 + 1 = 0 then (0 : ℝ) else if x + 1 + 1 = 1 then 1 else 0) *
            iteratedDeriv (k + 1 - (x + 1 + 1)) (fun x : ℝ ↦ x ^ n / (1 - x) ^ m) 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hrest, zero_add]
      simp only [one_ne_zero, ↓reduceIte, zero_add, Nat.choose_one_right, Nat.cast_add,
        Nat.cast_one, mul_one, Nat.add_sub_cancel]
      rw [ih k, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hcond : (n ≤ k) ↔ (n + 1 ≤ k + 1) := Nat.succ_le_succ_iff.symm
      by_cases hnk : n ≤ k
      · have hnk' : n + 1 ≤ k + 1 := hcond.mp hnk
        simp only [hnk, hnk', ↓reduceIte, Nat.add_sub_add_right]
        ring
      · have hnk' : ¬ (n + 1 ≤ k + 1) := mt hcond.mpr hnk
        simp [hnk, hnk']

/-- Derivative evaluation at $x = 0$ for $g(x) = x^n / (1 - x)^m$: for $m \ge 1$ and all
$k \ge 0$ (and in particular $k \ge 1$ as in Lemma 9),
$g^{(k)}(0) = k! \binom{k - n + m - 1}{m - 1}$ when $n \le k$, and $0$ when $k < n$. -/
theorem iteratedDeriv_x_pow_div_one_sub_pow {n m k : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv k (fun x : ℝ ↦ x ^ n / (1 - x) ^ m) 0 =
      (k.factorial : ℝ) * (if n ≤ k then ((k - n + m - 1).choose (m - 1) : ℝ) else 0) :=
  iteratedDeriv_x_pow_div_one_sub_pow_all hm k

/-- Evaluation at $x = 0$ of the $(2i - 1)$-st derivative of the limiting second-moment Eulerian
exponential generating function
$\frac{i(i - 1)}{1 - x} + \frac{(-i + 1) x^2}{(1 - x)^2} + \frac{x^3 / 3 + x^4 / 6}{(1 - x)^3}$
for $i \ge 2$, yielding $(2i - 1)! \cdot \frac{i}{6}$. -/
theorem iteratedDeriv_linkingEGF_zero {i : ℕ} (hi : 2 ≤ i) :
    iteratedDeriv (2 * i - 1)
      (fun x : ℝ ↦ (i * (i - 1) : ℝ) / (1 - x) +
        ((-(i : ℝ) + 1) * x ^ 2) / (1 - x) ^ 2 +
        (x ^ 3 / 3 + x ^ 4 / 6) / (1 - x) ^ 3) 0 =
      ((2 * i - 1).factorial : ℝ) * ((i : ℝ) / 6) := by
  set k : ℕ := 2 * i - 1
  have hk3 : 3 ≤ k := by omega
  have hdecomp :
      (fun x : ℝ ↦ (i * (i - 1) : ℝ) / (1 - x) +
        ((-(i : ℝ) + 1) * x ^ 2) / (1 - x) ^ 2 +
        (x ^ 3 / 3 + x ^ 4 / 6) / (1 - x) ^ 3) =
      fun x : ℝ ↦
        ((i * (i - 1) : ℝ) * (x ^ 0 / (1 - x) ^ 1) +
         (-(i : ℝ) + 1) * (x ^ 2 / (1 - x) ^ 2)) +
        ((1 / 3 : ℝ) * (x ^ 3 / (1 - x) ^ 3) +
         (1 / 6 : ℝ) * (x ^ 4 / (1 - x) ^ 3)) := by
    ext x
    simp only [pow_zero, pow_one]
    ring
  have hs0 : ContDiffAt ℝ k (fun x : ℝ ↦ (i * (i - 1) : ℝ) * (x ^ 0 / (1 - x) ^ 1)) 0 :=
    contDiffAt_const.mul ((contDiffAt_x_pow_div_one_sub_pow 0 1).of_le le_top)
  have hs2 : ContDiffAt ℝ k (fun x : ℝ ↦ (-(i : ℝ) + 1) * (x ^ 2 / (1 - x) ^ 2)) 0 :=
    contDiffAt_const.mul ((contDiffAt_x_pow_div_one_sub_pow 2 2).of_le le_top)
  have hs3 : ContDiffAt ℝ k (fun x : ℝ ↦ (1 / 3 : ℝ) * (x ^ 3 / (1 - x) ^ 3)) 0 :=
    contDiffAt_const.mul ((contDiffAt_x_pow_div_one_sub_pow 3 3).of_le le_top)
  have hs4 : ContDiffAt ℝ k (fun x : ℝ ↦ (1 / 6 : ℝ) * (x ^ 4 / (1 - x) ^ 3)) 0 :=
    contDiffAt_const.mul ((contDiffAt_x_pow_div_one_sub_pow 4 3).of_le le_top)
  rw [hdecomp, iteratedDeriv_fun_add (hs0.add hs2) (hs3.add hs4),
    iteratedDeriv_fun_add hs0 hs2, iteratedDeriv_fun_add hs3 hs4,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_x_pow_div_one_sub_pow (by omega : 1 ≤ 1),
    iteratedDeriv_x_pow_div_one_sub_pow (by omega : 1 ≤ 2),
    iteratedDeriv_x_pow_div_one_sub_pow (by omega : 1 ≤ 3),
    iteratedDeriv_x_pow_div_one_sub_pow (by omega : 1 ≤ 3)]
  have h0 : 0 ≤ k := Nat.zero_le k
  have h2 : 2 ≤ k := by omega
  have h3 : 3 ≤ k := hk3
  simp only [h0, h2, h3, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
  rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  have hsub21 : k - 2 + 2 - 1 = 2 * i - 2 := by omega
  have hsub32 : k - 3 + 3 - 1 = 2 * i - 2 := by omega
  rw [hsub21, hsub32]
  have hterm4 :
      (if 4 ≤ k then ((k - 4 + 3 - 1).choose 2 : ℝ) else 0) = ((2 * i - 3).choose 2 : ℝ) := by
    by_cases h4 : 4 ≤ k
    · have hsub42 : k - 4 + 3 - 1 = 2 * i - 3 := by omega
      simp [h4, hsub42]
    · have hi2 : i = 2 := by omega
      subst hi2
      simp [h4]
  rw [hterm4]
  have hch1 : 2 * ((2 * i - 2).choose 2) = (2 * i - 2) * (2 * i - 3) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self _))
  have hch2 : 2 * ((2 * i - 3).choose 2) = (2 * i - 3) * (2 * i - 4) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self _))
  have hch1R : ((2 * i - 2).choose 2 : ℝ) = ((2 * i - 2 : ℕ) : ℝ) * ((2 * i - 3 : ℕ) : ℝ) / 2 := by
    have := congrArg (fun x : ℕ ↦ (x : ℝ)) hch1
    push_cast at this
    linarith
  have hch2R : ((2 * i - 3).choose 2 : ℝ) = ((2 * i - 3 : ℕ) : ℝ) * ((2 * i - 4 : ℕ) : ℝ) / 2 := by
    have := congrArg (fun x : ℕ ↦ (x : ℝ)) hch2
    push_cast at this
    linarith
  rw [hch1R, hch2R]
  have hc1 : ((2 * i - 2 : ℕ) : ℝ) = 2 * (i : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hc2 : ((2 * i - 3 : ℕ) : ℝ) = 2 * (i : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hc3 : ((2 * i - 4 : ℕ) : ℝ) = 2 * (i : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hc1, hc2, hc3]
  ring

end IteratedDerivative

/-! ### Mean squared linking number for $i$ interior edges -/

section MeanSquaredLinking

/-- Number of book-embedding permutations realizing linking number $l \in \mathbb{Z}$ for two
disjoint monotonic cycles with $i$ interior edges each, given by the Eulerian number
$A(2i - 1, i + l - 1)$ when $i + l - 1 \ge 0$ and $0$ otherwise. -/
def eulerianLinkingCount (i : ℕ) (l : ℤ) : ℕ :=
  if 1 ≤ (i : ℤ) + l then
    (2 * i - 1).eulerianNumber ((i : ℤ) + l - 1).toNat
  else 0

/-- Definitional formula for `eulerianLinkingCount`. -/
theorem eulerianLinkingCount_def (i : ℕ) (l : ℤ) :
    eulerianLinkingCount i l =
      if 1 ≤ (i : ℤ) + l then
        (2 * i - 1).eulerianNumber ((i : ℤ) + l - 1).toNat
      else 0 := rfl

/-- Evaluation of `eulerianLinkingCount` when `1 ≤ (i : ℤ) + l`. -/
@[simp, grind =]
theorem eulerianLinkingCount_of_one_le {i : ℕ} {l : ℤ} (h : 1 ≤ (i : ℤ) + l) :
    eulerianLinkingCount i l = (2 * i - 1).eulerianNumber ((i : ℤ) + l - 1).toNat :=
  ite_eq_left h

/-- Vanishing of `eulerianLinkingCount` when `(i : ℤ) + l < 1`. -/
@[simp, grind =]
theorem eulerianLinkingCount_of_lt_one {i : ℕ} {l : ℤ} (h : (i : ℤ) + l < 1) :
    eulerianLinkingCount i l = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- Probability $\frac{A(2i - 1, i + l - 1)}{(2i - 1)!}$ of observing linking number $l$ for
disjoint monotonic cycles with $i$ interior edges each. -/
def eulerianLinkingProb (i : ℕ) (l : ℤ) : ℚ :=
  (eulerianLinkingCount i l : ℚ) / ((2 * i - 1).factorial : ℚ)

/-- Definitional formula for `eulerianLinkingProb`. -/
theorem eulerianLinkingProb_def (i : ℕ) (l : ℤ) :
    eulerianLinkingProb i l = (eulerianLinkingCount i l : ℚ) / ((2 * i - 1).factorial : ℚ) := rfl

/-- Mean squared linking number $\sum_{l = -(i - 1)}^{i - 1} l^2 \cdot
\frac{A(2i - 1, i + l - 1)}{(2i - 1)!}$ for two disjoint monotonic cycles with $i$ interior
edges each. -/
def meanSquaredLinkingOfInteriorEdges (i : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1), (l : ℚ) ^ 2 * eulerianLinkingProb i l

/-- Definitional formula for `meanSquaredLinkingOfInteriorEdges`. -/
theorem meanSquaredLinkingOfInteriorEdges_def (i : ℕ) :
    meanSquaredLinkingOfInteriorEdges i =
      ∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1), (l : ℚ) ^ 2 * eulerianLinkingProb i l := rfl

private lemma sum_perm_descentCount_succ (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), (σ.descentCount : ℚ)) =
      (n : ℚ) * (∑ e : Equiv.Perm (Fin n), (e.descentCount : ℚ)) +
        (n : ℚ) * (n.factorial : ℚ) := by
  rw [Equiv.Perm.sum_perm_succ_descentCount (fun c : ℕ ↦ (c : ℚ))]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hterm : ∀ e : Equiv.Perm (Fin n),
      (((e.descentCount : ℚ) + 1) * (e.descentCount : ℚ) +
        ((n - e.descentCount : ℕ) : ℚ) * ((e.descentCount : ℚ) + 1)) =
      (n : ℚ) * (e.descentCount : ℚ) + (n : ℚ) := by
    intro e
    have hle : e.descentCount ≤ n := e.descentCount_le_pred.trans (Nat.sub_le n 1)
    rw [Nat.cast_sub hle]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_perm_descentCount_eq {N : ℕ} (hN : 1 ≤ N) :
    (∑ σ : Equiv.Perm (Fin N), (σ.descentCount : ℚ)) =
      (N.factorial : ℚ) * ((N : ℚ) - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction m with
  | zero => simp [Finset.univ_unique]
  | succ m ih =>
    have hstep : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hstep, sum_perm_descentCount_succ (1 + m), ih (by omega), Nat.factorial_succ (1 + m)]
    push_cast
    ring

private lemma sum_perm_descentCount_falling_succ (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), (σ.descentCount : ℚ) * ((σ.descentCount : ℚ) - 1)) =
      ((n : ℚ) - 1) *
        (∑ e : Equiv.Perm (Fin n), (e.descentCount : ℚ) * ((e.descentCount : ℚ) - 1)) +
      2 * ((n : ℚ) - 1) * (∑ e : Equiv.Perm (Fin n), (e.descentCount : ℚ)) := by
  rw [Equiv.Perm.sum_perm_succ_descentCount (fun c : ℕ ↦ (c : ℚ) * ((c : ℚ) - 1))]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hterm : ∀ e : Equiv.Perm (Fin n),
      (((e.descentCount : ℚ) + 1) * ((e.descentCount : ℚ) * ((e.descentCount : ℚ) - 1)) +
        ((n - e.descentCount : ℕ) : ℚ) *
          (((e.descentCount : ℚ) + 1) * ((e.descentCount : ℚ) + 1 - 1))) =
      ((n : ℚ) - 1) * ((e.descentCount : ℚ) * ((e.descentCount : ℚ) - 1)) +
        2 * ((n : ℚ) - 1) * (e.descentCount : ℚ) := by
    intro e
    have hle : e.descentCount ≤ n := e.descentCount_le_pred.trans (Nat.sub_le n 1)
    rw [Nat.cast_sub hle]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sum_perm_descentCount_falling_eq {N : ℕ} (hN : 2 ≤ N) :
    (∑ σ : Equiv.Perm (Fin N), (σ.descentCount : ℚ) * ((σ.descentCount : ℚ) - 1)) =
      (N.factorial : ℚ) * (((N : ℚ) - 2) * (3 * (N : ℚ) - 5)) / 12 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction m with
  | zero =>
    rw [sum_perm_descentCount_falling_succ 1]
    simp
  | succ m ih =>
    have hstep : 2 + (m + 1) = (2 + m) + 1 := by omega
    rw [hstep, sum_perm_descentCount_falling_succ (2 + m), ih (by omega),
      sum_perm_descentCount_eq (by omega), Nat.factorial_succ (2 + m)]
    push_cast
    ring

private lemma sum_perm_descentCount_sq_eq {N : ℕ} (hN : 2 ≤ N) :
    (∑ σ : Equiv.Perm (Fin N), ((σ.descentCount : ℚ)) ^ 2) =
      (N.factorial : ℚ) * (3 * (N : ℚ) ^ 2 - 5 * (N : ℚ) + 4) / 12 := by
  have hsplit : (∑ σ : Equiv.Perm (Fin N), ((σ.descentCount : ℚ)) ^ 2) =
      (∑ σ : Equiv.Perm (Fin N), (σ.descentCount : ℚ) * ((σ.descentCount : ℚ) - 1)) +
      (∑ σ : Equiv.Perm (Fin N), (σ.descentCount : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  rw [hsplit, sum_perm_descentCount_falling_eq hN, sum_perm_descentCount_eq (by omega)]
  ring

private lemma sum_perm_centered_descentCount_sq {i : ℕ} (hi : 2 ≤ i) :
    (∑ σ : Equiv.Perm (Fin (2 * i - 1)), ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2) =
      ((2 * i - 1).factorial : ℚ) * ((i : ℚ) / 6) := by
  have hN : 2 ≤ 2 * i - 1 := by omega
  have hexp :
      (∑ σ : Equiv.Perm (Fin (2 * i - 1)), ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2) =
      (∑ σ : Equiv.Perm (Fin (2 * i - 1)), ((σ.descentCount : ℚ)) ^ 2) -
        2 * ((i : ℚ) - 1) * (∑ σ : Equiv.Perm (Fin (2 * i - 1)), (σ.descentCount : ℚ)) +
        ((i : ℚ) - 1) ^ 2 * ((2 * i - 1).factorial : ℚ) := by
    have h1 : ∀ σ : Equiv.Perm (Fin (2 * i - 1)),
        ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2 =
          ((σ.descentCount : ℚ)) ^ 2 - 2 * ((i : ℚ) - 1) * (σ.descentCount : ℚ) +
            ((i : ℚ) - 1) ^ 2 := fun σ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_comm ((2 * i - 1).factorial : ℚ)]
  rw [hexp, sum_perm_descentCount_sq_eq hN, sum_perm_descentCount_eq (by omega)]
  have hcast : ((2 * i - 1 : ℕ) : ℚ) = 2 * (i : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hcast]
  ring

private lemma sum_Icc_eulerianLinkingCount_mul_sq {i : ℕ} (hi : 1 ≤ i) :
    (∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1),
      (eulerianLinkingCount i l : ℚ) * (l : ℚ) ^ 2) =
    ∑ σ : Equiv.Perm (Fin (2 * i - 1)), ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2 := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * i - 1)))),
      σ.descentCount ∈ Finset.range (2 * i - 1) := by
    intro σ _
    have hle := σ.descentCount_le_pred
    exact Finset.mem_range.mpr (by omega)
  rw [(Finset.sum_fiberwise_of_maps_to hmaps
    (fun σ : Equiv.Perm (Fin (2 * i - 1)) ↦ ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2)).symm]
  have hfib : (∑ m ∈ Finset.range (2 * i - 1),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * i - 1)) ↦ σ.descentCount = m),
        ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2) =
      ∑ m ∈ Finset.range (2 * i - 1),
        (((2 * i - 1).eulerianNumber m : ℚ) * ((m : ℚ) - ((i : ℚ) - 1)) ^ 2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * i - 1)) ↦ σ.descentCount = m),
          ((σ.descentCount : ℚ) - ((i : ℚ) - 1)) ^ 2) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * i - 1)) ↦ σ.descentCount = m),
          ((m : ℚ) - ((i : ℚ) - 1)) ^ 2 :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
  rw [hfib]
  refine Finset.sum_bij (fun l _ ↦ ((i : ℤ) + l - 1).toNat) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_Icc] at hl₁ hl₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    refine ⟨(m : ℤ) - ((i : ℤ) - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    have hnonneg : 0 ≤ (i : ℤ) + l - 1 := by omega
    rw [eulerianLinkingCount_of_one_le (by omega)]
    congr 2
    have hcast : ((((i : ℤ) + l - 1).toNat : ℕ) : ℚ) = (i : ℚ) + (l : ℚ) - 1 := by
      have h1 : ((((i : ℤ) + l - 1).toNat : ℤ) : ℚ) = (((i : ℤ) + l - 1 : ℤ) : ℚ) :=
        congrArg (fun z : ℤ ↦ (z : ℚ)) (Int.toNat_of_nonneg hnonneg)
      simpa using h1
    rw [hcast]
    ring

/-- When $i = 1$ interior edge is present, the linking number is identically $0$ and the mean
squared linking number vanishes. -/
theorem meanSquaredLinkingOfInteriorEdges_one :
    meanSquaredLinkingOfInteriorEdges 1 = 0 := by
  rw [meanSquaredLinkingOfInteriorEdges_def]
  norm_num

/-- For disjoint monotonic cycles with $i \ge 2$ interior edges each, the mean squared linking
number in a uniform random book embedding is $i / 6$. -/
theorem meanSquaredLinkingOfInteriorEdges_eq {i : ℕ} (hi : 2 ≤ i) :
    meanSquaredLinkingOfInteriorEdges i = (i : ℚ) / 6 := by
  rw [meanSquaredLinkingOfInteriorEdges_def]
  have hsum :
      (∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1), (l : ℚ) ^ 2 * eulerianLinkingProb i l) =
      (∑ l ∈ Finset.Icc (-(i : ℤ) + 1) ((i : ℤ) - 1),
        (eulerianLinkingCount i l : ℚ) * (l : ℚ) ^ 2) / ((2 * i - 1).factorial : ℚ) := by
    simp_rw [eulerianLinkingProb_def, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    refine congrArg (· * ((2 * i - 1).factorial : ℚ)⁻¹) (Finset.sum_congr rfl fun l _ ↦ ?_)
    ring
  rw [hsum, sum_Icc_eulerianLinkingCount_mul_sq (by omega), sum_perm_centered_descentCount_sq hi]
  have hfac : ((2 * i - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

end MeanSquaredLinking

/-! ### Overall mean squared linking number for disjoint $n$-cycles in $K_{2n}$ -/

section TotalMeanSquaredLinking

/-- Mean squared linking number of two disjoint monotonic $n$-cycles averaged uniformly over all
$\binom{2n - 1}{n - 1}$ unordered pairs of disjoint monotonic $n$-cycles and all random book
embeddings of $K_{2n}$. -/
def totalMeanSquaredLinking (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.Icc 1 n,
    (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ) *
      meanSquaredLinkingOfInteriorEdges i) / ((2 * n - 1).choose (n - 1) : ℚ)

/-- Definitional formula for `totalMeanSquaredLinking`. -/
theorem totalMeanSquaredLinking_def (n : ℕ) :
    totalMeanSquaredLinking n =
      (∑ i ∈ Finset.Icc 1 n,
        (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ) *
          meanSquaredLinkingOfInteriorEdges i) / ((2 * n - 1).choose (n - 1) : ℚ) := rfl

private lemma sum_Icc_two_choose_sq {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ Finset.Icc 2 n, ((n - 1).choose (i - 1) : ℚ) ^ 2) =
      ((2 * n - 2).choose (n - 1) : ℚ) - 1 := by
  have hnat : (∑ i ∈ Finset.Icc 2 n, ((n - 1).choose (i - 1)) ^ 2) + 1 =
      (2 * n - 2).choose (n - 1) := by
    have hshift : (∑ i ∈ Finset.Icc 2 n, ((n - 1).choose (i - 1)) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (n - 1), ((n - 1).choose j) ^ 2 := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _
        rfl
    rw [hshift]
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hvand := Nat.sum_range_choose_sq (n - 1)
    have hsub : n - 1 + 1 = n := by omega
    have htwo : 2 * (n - 1) = 2 * n - 2 := by omega
    rw [hsub, htwo, hrange, Finset.sum_insert (by simp), Nat.choose_zero_right, one_pow,
      add_comm] at hvand
    exact hvand
  have hpos : 1 ≤ (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
  have hcast := congrArg (fun x : ℕ ↦ (x : ℚ)) hnat
  push_cast at hcast
  linarith

private lemma two_mul_two_mul_sub_one_le_choose {n : ℕ} (hn : 3 ≤ n) :
    2 * (2 * n - 1) ≤ (2 * n - 1).choose (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (3 + (m + 1)) - 1 = (2 * (3 + m) - 1) + 2 := by omega
    have h2 : (3 + (m + 1)) - 1 = ((3 + m) - 1) + 1 := by omega
    rw [h1, h2]
    set a : ℕ := 2 * (3 + m) - 1
    set b : ℕ := (3 + m) - 1
    have hpas1 : (a + 2).choose (b + 1) = (a + 1).choose b + (a + 1).choose (b + 1) :=
      Nat.choose_succ_succ (a + 1) b
    have hpas2 : (a + 1).choose b = a.choose (b - 1) + a.choose b := by
      have hb : b = (b - 1) + 1 := by omega
      conv_lhs => rw [hb]
      rw [Nat.choose_succ_succ a (b - 1), Nat.succ_eq_add_one, ← hb]
    have hpas3 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
      Nat.choose_succ_succ a b
    have ha : 5 ≤ a := by omega
    have hih : 2 * a ≤ a.choose b := ih (by omega)
    omega

/-- Exact closed-form evaluation of `totalMeanSquaredLinking n` for $n \ge 3$:
$f(n) = \frac{n}{6} \left( \frac{n}{2n - 1} - \frac{1}{\binom{2n - 1}{n - 1}} \right)$. -/
theorem totalMeanSquaredLinking_eq {n : ℕ} (hn : 3 ≤ n) :
    totalMeanSquaredLinking n =
      ((n : ℚ) / 6) * (((n : ℚ) / (2 * n - 1)) - 1 / ((2 * n - 1).choose (n - 1) : ℚ)) := by
  rw [totalMeanSquaredLinking_def]
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), meanSquaredLinkingOfInteriorEdges_one, mul_zero, zero_add]
  have hterm : ∀ i ∈ Finset.Icc 2 n,
      (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ) *
        meanSquaredLinkingOfInteriorEdges i =
      ((n : ℚ) / 6) * ((n - 1).choose (i - 1) : ℚ) ^ 2 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [meanSquaredLinkingOfInteriorEdges_eq hi.1, Nat.choose_symm hi.2]
    have hsymm : (n - 1).choose (n - i) = (n - 1).choose (i - 1) := by
      have h := Nat.choose_symm (n := n - 1) (k := i - 1) (by omega)
      have hsub : n - 1 - (i - 1) = n - i := by omega
      rwa [hsub] at h
    rw [hsymm]
    have habs : i * n.choose i = n * (n - 1).choose (i - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hi1 : i = (i - 1) + 1 := by omega
      calc
        i * n.choose i = ((i - 1) + 1) * ((n - 1) + 1).choose ((i - 1) + 1) := by
          rw [← hi1, ← hn1]
        _ = ((n - 1) + 1) * (n - 1).choose (i - 1) := succ_mul_choose_succ (n - 1) (i - 1)
        _ = n * (n - 1).choose (i - 1) := by rw [← hn1]
    have habsQ := congrArg (fun x : ℕ ↦ (x : ℚ)) habs
    push_cast at habsQ
    calc
      (n.choose i : ℚ) * ((n - 1).choose (i - 1) : ℚ) * ((i : ℚ) / 6)
          = ((i : ℚ) * (n.choose i : ℚ)) * ((n - 1).choose (i - 1) : ℚ) / 6 := by ring
      _ = ((n : ℚ) * ((n - 1).choose (i - 1) : ℚ)) * ((n - 1).choose (i - 1) : ℚ) / 6 := by
          rw [habsQ]
      _ = ((n : ℚ) / 6) * ((n - 1).choose (i - 1) : ℚ) ^ 2 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_two_choose_sq (by omega)]
  have hratio_nat : n * (2 * n - 1).choose (n - 1) =
      (2 * n - 1) * (2 * n - 2).choose (n - 1) := by
    have hsymm : (2 * n - 1).choose (n - 1) = (2 * n - 1).choose n := by
      have h := Nat.choose_symm (n := 2 * n - 1) (k := n) (by omega)
      have hsub : 2 * n - 1 - n = n - 1 := by omega
      rwa [hsub] at h
    rw [hsymm]
    have h2n1 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have hn1 : n = (n - 1) + 1 := by omega
    calc
      n * (2 * n - 1).choose n
          = ((n - 1) + 1) * ((2 * n - 2) + 1).choose ((n - 1) + 1) := by rw [← hn1, ← h2n1]
      _ = ((2 * n - 2) + 1) * (2 * n - 2).choose (n - 1) := succ_mul_choose_succ _ _
      _ = (2 * n - 1) * (2 * n - 2).choose (n - 1) := by rw [← h2n1]
  have hratioQ := congrArg (fun x : ℕ ↦ (x : ℚ)) hratio_nat
  have h2n1_cast : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  push_cast at hratioQ
  rw [h2n1_cast] at hratioQ
  have hden1 : ((2 * n - 1).choose (n - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hden2 : (2 * (n : ℚ) - 1) ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hdiv : (((2 * n - 2).choose (n - 1) : ℚ) - 1) / ((2 * n - 1).choose (n - 1) : ℚ) =
      (n : ℚ) / (2 * (n : ℚ) - 1) - 1 / ((2 * n - 1).choose (n - 1) : ℚ) := by
    rw [div_eq_iff hden1, sub_mul, div_mul_cancel₀ _ hden1, div_mul_eq_mul_div, hratioQ,
      mul_div_cancel_left₀ _ hden2]
  rw [mul_div_assoc, hdiv]

/-- Sharp linear bounds $\frac{n}{12} \le \mathrm{totalMeanSquaredLinking}(n) \le \frac{n}{6}$
for all $n \ge 3$. -/
theorem totalMeanSquaredLinking_bounds {n : ℕ} (hn : 3 ≤ n) :
    (n : ℚ) / 12 ≤ totalMeanSquaredLinking n ∧ totalMeanSquaredLinking n ≤ (n : ℚ) / 6 := by
  rw [totalMeanSquaredLinking_eq hn]
  have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h2n1_pos : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
  have hch_ge_nat : 2 * (2 * n - 1) ≤ (2 * n - 1).choose (n - 1) :=
    two_mul_two_mul_sub_one_le_choose hn
  have hch_ge : 2 * (2 * (n : ℚ) - 1) ≤ ((2 * n - 1).choose (n - 1) : ℚ) := by
    have hcast : ((2 * (2 * n - 1) : ℕ) : ℚ) ≤ ((2 * n - 1).choose (n - 1) : ℚ) := by
      exact_mod_cast hch_ge_nat
    have hsub : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    push_cast at hcast
    rw [hsub] at hcast
    exact hcast
  have hch_pos : (0 : ℚ) < ((2 * n - 1).choose (n - 1) : ℚ) := by linarith
  constructor
  · have hinv : 1 / ((2 * n - 1).choose (n - 1) : ℚ) ≤ 1 / (2 * (2 * (n : ℚ) - 1)) :=
      one_div_le_one_div_of_le (by linarith) hch_ge
    have hid : (n : ℚ) / (2 * (n : ℚ) - 1) - 1 / (2 * (2 * (n : ℚ) - 1)) = 1 / 2 := by
      rw [div_sub_div _ _ h2n1_pos.ne' (by positivity), div_eq_iff (by positivity)]
      ring
    have hinner :
        (1 : ℚ) / 2 ≤ (n : ℚ) / (2 * (n : ℚ) - 1) - 1 / ((2 * n - 1).choose (n - 1) : ℚ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : (0 : ℚ) ≤ (n : ℚ) / 6)
    linarith
  · have hinv_nonneg : (0 : ℚ) ≤ 1 / ((2 * n - 1).choose (n - 1) : ℚ) :=
      div_nonneg zero_le_one hch_pos.le
    have hfrac_le : (n : ℚ) / (2 * (n : ℚ) - 1) ≤ 1 := by
      rw [div_le_one h2n1_pos]
      linarith
    have hinner : (n : ℚ) / (2 * (n : ℚ) - 1) - 1 / ((2 * n - 1).choose (n - 1) : ℚ) ≤ 1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : (0 : ℚ) ≤ (n : ℚ) / 6)
    linarith

/-- Asymptotic $\Theta(n)$ growth of `totalMeanSquaredLinking`: there exist positive constants
$a, A > 0$ and threshold $N \in \mathbb{N}$ such that $a n \le \mathrm{totalMeanSquaredLinking}(n)
\le A n$ for all $n > N$. -/
theorem totalMeanSquaredLinking_isTheta :
    ∃ (a A : ℚ) (N : ℕ), 0 < a ∧ 0 < A ∧
      ∀ n : ℕ, N < n →
        a * (n : ℚ) ≤ totalMeanSquaredLinking n ∧ totalMeanSquaredLinking n ≤ A * (n : ℚ) := by
  refine ⟨1 / 12, 1 / 6, 2, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  have ⟨hlo, hhi⟩ := totalMeanSquaredLinking_bounds (by omega : 3 ≤ n)
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic slope (`rev4.tex` lines 1007–1010): `totalMeanSquaredLinking n / n → 1 / 12`
as `n → ∞`. -/
theorem tendsto_totalMeanSquaredLinking_div :
    Filter.Tendsto (fun n : ℕ ↦ (totalMeanSquaredLinking n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  have hh : Filter.Tendsto (fun n : ℕ ↦ (1 / 12 : ℝ) + (1 / 12 : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 12 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hlo : (n : ℝ) / 12 ≤ (totalMeanSquaredLinking n : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr (totalMeanSquaredLinking_bounds hn).1
      push_cast at h
      exact h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hn_pos]
    linarith
  · refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
    have hupQ : totalMeanSquaredLinking n ≤ ((n : ℚ) + 1) / 12 := by
      rw [totalMeanSquaredLinking_eq hn]
      have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have h2n1_pos : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
      have hch_nonneg : (0 : ℚ) ≤ 1 / ((2 * n - 1).choose (n - 1) : ℚ) := by positivity
      have h1 : ((n : ℚ) / 6) * (((n : ℚ) / (2 * (n : ℚ) - 1)) -
          1 / ((2 * n - 1).choose (n - 1) : ℚ)) ≤
          ((n : ℚ) / 6) * ((n : ℚ) / (2 * (n : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hch_nonneg) (by positivity)
      have h2 : ((n : ℚ) / 6) * ((n : ℚ) / (2 * (n : ℚ) - 1)) ≤ ((n : ℚ) + 1) / 12 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by norm_num) h2n1_pos) (by norm_num)]
        nlinarith
      exact h1.trans h2
    have hup : (totalMeanSquaredLinking n : ℝ) ≤ ((n : ℝ) + 1) / 12 := by
      have h := Rat.cast_le (K := ℝ).mpr hupQ
      push_cast at h
      exact h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hid : ((1 / 12 : ℝ) + (1 / 12 : ℝ) / (n : ℝ)) * (n : ℝ) = ((n : ℝ) + 1) / 12 := by
      field_simp [hn_pos.ne']
    rw [div_le_iff₀ hn_pos]
    linarith

end TotalMeanSquaredLinking

end Papers.arxiv_2301_02082
