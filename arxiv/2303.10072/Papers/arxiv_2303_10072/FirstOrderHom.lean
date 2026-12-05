module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam Stability For A Type Of Discrete Hill Equation", arXiv:2303.10072,
   https://arxiv.org/abs/2303.10072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_10072.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous First-Order Periodic $h$-Difference Equations: Hyers-Ulam Stability

Formalization of the homogeneous first-order $n$-cycle theory in Section 2 of Anderson and
Onitsuka (`arXiv:2303.10072`), establishing period and prefix-product identities for $e_\lambda(t)$,
positivity and minimality of $K_0(\lambda)$, Hyers-Ulam stability of
$\Delta_h x(t) - \lambda(t) x(t) = 0$ on $\mathcal{H}$ when $|e_\lambda(nh)| \ne 1$, failure of
Hyers-Ulam stability when $|e_\lambda(nh)| = 1$, and a non-degenerate $2$-cycle witness.

## Main declarations
- `Papers.arxiv_2303_10072.discreteExp_period`: period identity $e_\lambda(nh) = \prod_{j=0}^{n-1}
  (1 + h c_j)$.
- `Papers.arxiv_2303_10072.abs_discreteExp_prefix`: prefix modulus identity $|e_\lambda(kh)|$.
- `Papers.arxiv_2303_10072.hyersUlamConst0_pos`: positivity $0 < K_0(\lambda)$.
- `Papers.arxiv_2303_10072.firstOrderHom_hus_const`: Hyers-Ulam stability with constant
  $K_0(\lambda)$.
- `Papers.arxiv_2303_10072.firstOrderHom_hus`: existential Hyers-Ulam stability when
  $|e_\lambda(nh)| \ne 1$.
- `Papers.arxiv_2303_10072.firstOrderHom_hus_min_const`: minimality of $K_0(\lambda)$ when
  $|e_\lambda(nh)| > 1$.
- `Papers.arxiv_2303_10072.firstOrderHom_not_hus_of_abs_cycleProd_eq_one`: failure of
  Hyers-Ulam stability when $|e_\lambda(nh)| = 1$.
- `Papers.arxiv_2303_10072.firstOrderHom_hus_nonvacuous`: unconditional non-degenerate witness for
  Theorem 2.3 on a non-constant $2$-cycle.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 2,
  Theorem `thm2.3` (equations `\eqref{neq}`, `\eqref{nKmax0}`) and Remark 4.1 (`[Remark 4.1]{aor}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2303_10072

noncomputable section

private theorem mod_add_sub_mod (m j n : ℕ) (hn : 0 < n) :
    ((m + j) % n + (n - m % n)) % n = j % n := by
  rw [Nat.add_mod ((m + j) % n), Nat.mod_mod, ← Nat.add_mod]
  have hm := Nat.mod_lt m hn; have hdiv := Nat.div_add_mod' m n
  have hmul : (m / n + 1) * n = m / n * n + n := by ring
  have hsum : m + j + (n - m % n) = j + (m / n + 1) * n := by omega
  rw [hsum, Nat.add_mul_mod_self_right]

private theorem add_mod_sub_mod (m j n : ℕ) (hn : 0 < n) :
    (m + (j + (n - m % n)) % n) % n = j % n := by
  rw [Nat.add_mod m, Nat.mod_mod, ← Nat.add_mod]
  have hm := Nat.mod_lt m hn; have hdiv := Nat.div_add_mod' m n
  have hmul : (m / n + 1) * n = m / n * n + n := by ring
  have hsum : m + (j + (n - m % n)) = j + (m / n + 1) * n := by omega
  rw [hsum, Nat.add_mul_mod_self_right]

private def addShiftEquiv (m n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun j := ⟨(m + j.1) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.1 + (n - m % n)) % n, Nat.mod_lt _ hn⟩
  left_inv j := Fin.ext ((mod_add_sub_mod m j.1 n hn).trans (Nat.mod_eq_of_lt j.2))
  right_inv j := Fin.ext ((add_mod_sub_mod m j.1 n hn).trans (Nat.mod_eq_of_lt j.2))

private theorem cycleProd_ne_zero {h : ℝ} {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) : cycleProd h n c ≠ 0 := by
  rw [cycleProd_def]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hc i

private theorem discreteExpAt_ne_zero {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (m : ℕ) :
    discreteExpAt h lam m ≠ 0 := by
  rw [discreteExpAt_def]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [hlam.2 k hlam.1]; exact hc _

private theorem discreteExpAt_add {h : ℝ} (lam : meshSet h → ℝ) (a b : ℕ) :
    discreteExpAt h lam (a + b) =
      discreteExpAt h lam a * ∏ j ∈ Finset.range b, (1 + h * lam (meshPoint h (a + j))) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, discreteExpAt_succ, Finset.prod_range_succ, ih]; ring

private theorem discreteExpAt_add_period {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (m : ℕ) :
    discreteExpAt h lam (m + n) = cycleProd h n c * discreteExpAt h lam m := by
  rw [discreteExpAt_add, mul_comm]
  congr 1
  have hshift :
      ∏ j ∈ Finset.range n, (1 + h * lam (meshPoint h (m + j))) =
        ∏ j : Fin n, (1 + h * c (addShiftEquiv m n hlam.1 j)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by rw [hlam.2 (m + j.1) hlam.1]; rfl
  rw [hshift, cycleProd_def]
  exact Fintype.prod_bijective (addShiftEquiv m n hlam.1)
    (addShiftEquiv m n hlam.1).bijective _ _ fun _ => rfl

private theorem discreteExpAt_add_mul_period {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (m q : ℕ) :
    discreteExpAt h lam (m + q * n) = (cycleProd h n c) ^ q * discreteExpAt h lam m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : m + (q + 1) * n = m + q * n + n := by ring
    rw [hidx, discreteExpAt_add_period hlam, ih, pow_succ']; ring

private theorem discreteExpAt_block_ratio {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (m q u : ℕ) :
    |discreteExpAt h lam m / discreteExpAt h lam (m + q * n + u + 1)| =
      (|cycleProd h n c|⁻¹) ^ q *
        (1 / ∏ i ∈ Finset.range (u + 1),
          |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
  have h1 : m + q * n + u + 1 = m + (u + 1) + q * n := by ring
  rw [h1, discreteExpAt_add_mul_period hlam, discreteExpAt_add]
  have hprod : ∏ j ∈ Finset.range (u + 1), (1 + h * lam (meshPoint h (m + j))) =
      ∏ i ∈ Finset.range (u + 1), (1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩) :=
    Finset.prod_congr rfl fun i _ => by rw [hlam.2 (m + i) hlam.1]
  rw [hprod]
  have hE := discreteExpAt_ne_zero hlam hc m
  have hP := cycleProd_ne_zero hc
  have hB : ∏ i ∈ Finset.range (u + 1), (1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hc _
  rw [abs_div, abs_mul, abs_mul, abs_pow, Finset.abs_prod]
  field_simp [hE, hP, hB]
  rw [one_div_pow, mul_one_div_cancel (pow_ne_zero q (abs_ne_zero.mpr hP))]

private theorem discreteExpAt_backward_ratio {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    {m q u : ℕ} (hu : u < n) (hle : q * n + u < m) :
    |discreteExpAt h lam m / discreteExpAt h lam (m - (q * n + u))| =
      |cycleProd h n c| ^ q *
        (|cycleProd h n c| /
          ∏ i ∈ Finset.range (n - u), |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
  set a := m - (q * n + u)
  have ha_add : a + (q * n + u) = m := Nat.sub_add_cancel (Nat.le_of_lt hle)
  have hperiod :
      ∏ i ∈ Finset.range n, |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩| = |cycleProd h n c| := by
    rw [← Finset.abs_prod, ← Fin.prod_univ_eq_prod_range, cycleProd_def]
    exact congrArg abs (Fintype.prod_bijective (addShiftEquiv m n hlam.1)
      (addShiftEquiv m n hlam.1).bijective _ _ fun _ => rfl)
  have hsplit_raw := Finset.prod_range_add
    (fun i => |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) (n - u) u
  have hrange : Finset.range n = Finset.range ((n - u) + u) := by congr 1; omega
  rw [← hrange] at hsplit_raw
  have htail : ∏ i ∈ Finset.range u, |1 + h * c ⟨(m + (n - u + i)) % n, Nat.mod_lt _ hlam.1⟩| =
      ∏ j ∈ Finset.range u, |1 + h * lam (meshPoint h (a + j))| := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj; rw [hlam.2 (a + j) hlam.1]
    refine congrArg (fun idx => |1 + h * c idx|) (Fin.ext ?_); dsimp only
    have hmul : (q + 1) * n = q * n + n := by ring
    have hidx : m + (n - u + j) = a + j + (q + 1) * n := by omega
    rw [hidx, Nat.add_mul_mod_self_right]
  have hEm : |discreteExpAt h lam m| =
      |discreteExpAt h lam a| * |cycleProd h n c| ^ q *
        ∏ j ∈ Finset.range u, |1 + h * lam (meshPoint h (a + j))| := by
    have hm' : m = a + u + q * n := by omega
    rw [hm', discreteExpAt_add_mul_period hlam, discreteExpAt_add, abs_mul, abs_mul, abs_pow,
      Finset.abs_prod]; ring
  have hEa := discreteExpAt_ne_zero hlam hc a
  have hB : ∏ i ∈ Finset.range (n - u), |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩| ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => abs_ne_zero.mpr (hc _)
  rw [abs_div, hEm, ← htail, ← hperiod, hsplit_raw]; field_simp [hEa, hB]

private theorem cycleSum_pos {h : ℝ} {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (k : Fin n) : 0 < cycleSum h n c k := by
  rw [cycleSum_def]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_range_iff.mpr hn.ne')
  exact div_pos zero_lt_one (Finset.prod_pos fun m _ => abs_pos.mpr (hc _))

private theorem maxCycleSum_pos {h : ℝ} {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) : 0 < maxCycleSum h n hn c := by
  rw [maxCycleSum_def]
  have hmem := Finset.mem_image_of_mem (cycleSum h n c) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  exact lt_of_lt_of_le (cycleSum_pos hn c hc ⟨0, hn⟩) (Finset.le_max' _ _ hmem)

private theorem cycleSum_le_maxCycleSum {h : ℝ} {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ)
    (k : Fin n) : cycleSum h n c k ≤ maxCycleSum h n hn c := by
  rw [maxCycleSum_def]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

private theorem sum_shift_block_eq_cycleSum {h : ℝ} {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) (m : ℕ) :
    ∑ u ∈ Finset.range n,
      (1 / ∏ i ∈ Finset.range (u + 1), |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hn⟩|) =
    cycleSum h n c ⟨m % n, Nat.mod_lt _ hn⟩ := by
  rw [cycleSum_def]
  refine Finset.sum_congr rfl fun u _ => congrArg (1 / ·) (Finset.prod_congr rfl fun i _ => ?_)
  refine congrArg (fun idx => |1 + h * c idx|) (Fin.ext ?_)
  dsimp only; rw [Nat.add_mod (m % n), Nat.mod_mod, ← Nat.add_mod]

/-- Period identity $e_\lambda(nh) = \prod_{j=0}^{n-1} (1 + h c_j)$ for an $n$-cycle $\lambda$. -/
theorem discreteExp_period {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) :
    discreteExp h lam (meshPoint h n) = cycleProd h n c := by
  rw [discreteExp_meshPoint hh, discreteExpAt_period hlam]

/-- Prefix modulus identity $|e_\lambda(kh)| = \prod_{j=0}^{k-1} |1 + h c_{j \bmod n}|$ for an
$n$-cycle $\lambda$. -/
theorem abs_discreteExp_prefix {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (k : ℕ) :
    |discreteExp h lam (meshPoint h k)| =
      ∏ j ∈ Finset.range k, |1 + h * c ⟨j % n, Nat.mod_lt j hlam.1⟩| := by
  rw [discreteExp_meshPoint hh, discreteExpAt_def, Finset.abs_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [hlam.2 j hlam.1]

/-- Positivity of the Hyers-Ulam constant $K_0(\lambda)$ when $h > 0$, $n \ge 1$,
$1 + h c_i \ne 0$, and $|e_\lambda(nh)| \ne 1$. -/
theorem hyersUlamConst0_pos {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (hne : |cycleProd h n c| ≠ 1) :
    0 < hyersUlamConst0 h n hn c := by
  rw [hyersUlamConst0_def]
  have hP : 0 < |cycleProd h n c| := abs_pos.mpr (cycleProd_ne_zero hc)
  have hden : 0 < |1 - (|cycleProd h n c|)| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  exact mul_pos (div_pos (mul_pos hh hP) hden) (maxCycleSum_pos hn c hc)

private theorem telescoping_quotient {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (ψ : meshSet h → ℝ) (m : ℕ) :
    ψ (meshPoint h m) / discreteExpAt h lam m - ψ (meshPoint h 0) =
      ∑ j ∈ Finset.range m,
        h * (fwdDiff h ψ (meshPoint h j) - lam (meshPoint h j) * ψ (meshPoint h j)) /
          discreteExpAt h lam (j + 1) := by
  have hstep : ∀ j : ℕ, ψ (meshPoint h (j + 1)) / discreteExpAt h lam (j + 1) -
      ψ (meshPoint h j) / discreteExpAt h lam j =
      h * (fwdDiff h ψ (meshPoint h j) - lam (meshPoint h j) * ψ (meshPoint h j)) /
        discreteExpAt h lam (j + 1) := by
    intro j; rw [fwdDiff_meshPoint, discreteExpAt_succ]
    have hEj := discreteExpAt_ne_zero hlam hc j
    have ha : 1 + h * lam (meshPoint h j) ≠ 0 := by rw [hlam.2 j hlam.1]; exact hc _
    field_simp [hh.ne', hEj, ha]; ring
  have hsum := Finset.sum_range_sub (fun j => ψ (meshPoint h j) / discreteExpAt h lam j) m
  simp only [discreteExpAt_zero, div_one] at hsum
  rw [← hsum]; exact Finset.sum_congr rfl fun j _ => hstep j

private theorem summable_inv_discreteExpAt {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hgt : 1 < |cycleProd h n c|) :
    Summable (fun j : ℕ => |discreteExpAt h lam (j + 1)|⁻¹) := by
  classical
  set P := |cycleProd h n c|; have hP0 : 0 < P := lt_trans zero_lt_one hgt
  set r := P⁻¹; have hr0 : 0 < r := inv_pos.mpr hP0; have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hgt
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hlam.1
  set ρ := r ^ ((1 : ℝ) / n)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hr0.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr0.le hr1 (div_pos zero_lt_one hn0)
  have hB_pos : ∀ u : ℕ, 0 < ∏ i ∈ Finset.range (u + 1), |1 + h * c ⟨i % n, Nat.mod_lt _ hlam.1⟩| :=
    fun u => Finset.prod_pos fun i _ => abs_pos.mpr (hc _)
  let fB : Fin n → ℝ := fun u =>
    1 / ∏ i ∈ Finset.range (u.1 + 1), |1 + h * c ⟨i % n, Nat.mod_lt _ hlam.1⟩|
  let M : ℝ := (Finset.univ.image fB).max'
    (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlam.1⟩⟩))
  refine Summable.of_nonneg_of_le (fun _ => inv_nonneg.mpr (abs_nonneg _)) (fun j => ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * P))
  have hj_decomp : j + 1 = 0 + (j / n) * n + (j % n) + 1 := by
    have hdiv := Nat.div_add_mod' j n; omega
  have hrat : |discreteExpAt h lam (j + 1)|⁻¹ =
      |discreteExpAt h lam 0 / discreteExpAt h lam (0 + (j / n) * n + (j % n) + 1)| := by
    rw [← hj_decomp, discreteExpAt_zero, one_div, abs_inv]
  rw [hrat, discreteExpAt_block_ratio hlam hc 0 (j / n) (j % n)]; simp only [zero_add]
  have hBu : fB ⟨j % n, Nat.mod_lt j hlam.1⟩ ≤ M :=
    Finset.le_max' (Finset.univ.image fB) _ (Finset.mem_image_of_mem fB (Finset.mem_univ _))
  have hpow_le : r ^ (j / n) ≤ P * ρ ^ j := by
    have h1 : (r ^ (j / n) : ℝ) = r ^ ((j / n : ℕ) : ℝ) := (Real.rpow_natCast r (j / n)).symm
    have h2 : ρ ^ j = r ^ ((j : ℝ) / n) := by
      dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; ring_nf
    have h3 : P * r ^ ((j : ℝ) / n) = r ^ ((j : ℝ) / n - 1) := by
      have : P = r⁻¹ := (inv_inv P).symm; rw [this, Real.rpow_sub hr0, Real.rpow_one]; ring
    rw [h1, h2, h3]; refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ?_
    have hdivR : (j : ℝ) < ((j / n * n + n : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_div_mul_add hlam.1)
    push_cast at hdivR; rw [div_sub_one hn0.ne', div_le_iff₀ hn0]; linarith
  calc
    r ^ (j / n) * (1 / ∏ i ∈ Finset.range (j % n + 1), |1 + h * c ⟨i % n, Nat.mod_lt _ hlam.1⟩|)
      ≤ (P * ρ ^ j) * M := mul_le_mul hpow_le hBu (div_nonneg zero_le_one (hB_pos _).le)
          (mul_nonneg hP0.le (pow_nonneg hρ0 _))
    _ = M * P * ρ ^ j := by ring

private theorem summable_weighted_inv_discreteExpAt {h : ℝ} (hh : 0 < h) {n : ℕ}
    {lam : meshSet h → ℝ} {c : Fin n → ℝ} (hlam : IsNCycle h n lam c)
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (hgt : 1 < |cycleProd h n c|)
    {g : ℕ → ℝ} {B : ℝ} (hg : ∀ j : ℕ, |g j| ≤ B) :
    Summable (fun j : ℕ => |h * g j / discreteExpAt h lam (j + 1)|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
    ((summable_inv_discreteExpAt hlam hc hgt).mul_left (h * B))
  rw [abs_div, abs_mul, abs_of_pos hh, div_eq_mul_inv]
  gcongr; exact hg j

private theorem sum_range_mul_blocks (f : ℕ → ℝ) (Q n : ℕ) :
    ∑ j ∈ Finset.range (Q * n), f j =
      ∑ q ∈ Finset.range Q, ∑ u ∈ Finset.range n, f (q * n + u) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have h1 : (Q + 1) * n = Q * n + n := by ring
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem geom_tsum_inv_eq {P : ℝ} (hgt : 1 < P) :
    (∑' q : ℕ, (P⁻¹) ^ q) = P / |1 - P| := by
  have hP0 : 0 < P := lt_trans zero_lt_one hgt
  have hne2 : -(1 - P) ≠ 0 := by linarith
  rw [tsum_geometric_of_lt_one (inv_nonneg.mpr hP0.le) (inv_lt_one_of_one_lt₀ hgt),
    abs_of_neg (sub_neg.mpr hgt), eq_div_iff hne2]
  field_simp [hP0.ne']; ring

private theorem geom_tsum_lt_one_eq {P : ℝ} (hP0 : 0 < P) (hlt : P < 1) :
    P * (∑' q : ℕ, P ^ q) = P / |1 - P| := by
  rw [tsum_geometric_of_lt_one hP0.le hlt, abs_of_pos (sub_pos.mpr hlt)]; ring

private theorem tendsto_mul_period {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun q : ℕ => q * n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ hab => Nat.mul_le_mul_right n hab)
    fun b => ⟨b, Nat.le_mul_of_pos_right b hn⟩

private theorem tsum_le_of_block_bound {a : ℕ → ℝ} (ha : Summable a) {n : ℕ} (hn : 0 < n)
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hblock : ∀ q : ℕ, ∑ u ∈ Finset.range n, a (q * n + u) ≤ C * r ^ q) :
    ∑' j : ℕ, a j ≤ C * ∑' q : ℕ, r ^ q := by
  refine le_of_tendsto' (ha.hasSum.tendsto_sum_nat.comp (tendsto_mul_period hn)) fun Q => ?_
  dsimp only [Function.comp_apply]
  rw [sum_range_mul_blocks]
  calc
    ∑ q ∈ Finset.range Q, ∑ u ∈ Finset.range n, a (q * n + u)
      ≤ ∑ q ∈ Finset.range Q, C * r ^ q := Finset.sum_le_sum fun q _ => hblock q
    _ = C * ∑ q ∈ Finset.range Q, r ^ q := by rw [← Finset.mul_sum]
    _ ≤ C * ∑' q : ℕ, r ^ q := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range Q)
          fun q _ => pow_nonneg hr0 q) hC

private theorem tsum_eq_of_block_eq {a : ℕ → ℝ} (ha : Summable a) {n : ℕ} (hn : 0 < n)
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hblock : ∀ q : ℕ, ∑ u ∈ Finset.range n, a (q * n + u) = C * r ^ q) :
    ∑' j : ℕ, a j = C * ∑' q : ℕ, r ^ q := by
  have h1 := ha.hasSum.tendsto_sum_nat.comp (tendsto_mul_period hn)
  have h2 := ((summable_geometric_of_lt_one hr0 hr1).hasSum.tendsto_sum_nat).const_mul C
  have heq : (fun Q : ℕ => ∑ j ∈ Finset.range (Q * n), a j) =
      fun Q : ℕ => C * ∑ q ∈ Finset.range Q, r ^ q := by
    ext Q; rw [sum_range_mul_blocks, Finset.sum_congr rfl fun q _ => hblock q, ← Finset.mul_sum]
  change Filter.Tendsto (fun Q : ℕ => ∑ j ∈ Finset.range (Q * n), a j) Filter.atTop
    (nhds (∑' j : ℕ, a j)) at h1
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Hyers-Ulam stability of the first-order homogeneous $n$-cycle equation
$\Delta_h x(t) - \lambda(t) x(t) = 0$ on $\mathcal{H}$ with stability constant $K_0(\lambda)$. -/
theorem firstOrderHom_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hne : |cycleProd h n c| ≠ 1) :
    IsFirstOrderHomHUSConst h lam (hyersUlamConst0 h n hlam.1 c) := by
  refine ⟨hyersUlamConst0_pos hh hlam.1 hc hne, fun ε hε ψ hψ => ?_⟩
  let g : ℕ → ℝ := fun j => fwdDiff h ψ (meshPoint h j) - lam (meshPoint h j) * ψ (meshPoint h j)
  have hg : ∀ j : ℕ, |g j| ≤ ε := fun j => hψ (meshPoint h j)
  set P := |cycleProd h n c|
  have hP0 : 0 < P := abs_pos.mpr (cycleProd_ne_zero hc)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨fun t => ψ (meshPoint h 0) * discreteExp h lam t, fun t => ?_, fun t => ?_⟩
    · rw [fwdDiff_def, discreteExp_step hh]; field_simp [hh.ne']; ring
    · rcases t.2 with ⟨m, hm⟩
      have ht : t = meshPoint h m := Subtype.ext hm.symm
      subst ht; simp only [discreteExp_meshPoint hh]
      have htel := telescoping_quotient hh hlam hc ψ m
      have hEm : discreteExpAt h lam m ≠ 0 := discreteExpAt_ne_zero hlam hc m
      have hdiff : ψ (meshPoint h m) - ψ (meshPoint h 0) * discreteExpAt h lam m =
          discreteExpAt h lam m * ∑ j ∈ Finset.range m, h * g j / discreteExpAt h lam (j + 1) := by
        have hmul := congrArg (discreteExpAt h lam m * ·) htel
        have hsimp : discreteExpAt h lam m *
            (ψ (meshPoint h m) / discreteExpAt h lam m - ψ (meshPoint h 0)) =
            ψ (meshPoint h m) - ψ (meshPoint h 0) * discreteExpAt h lam m := by field_simp [hEm]
        rw [hsimp] at hmul; exact hmul
      rw [hdiff, abs_mul]
      let f_rev : ℕ → ℝ := fun k =>
        if k < m then
          |discreteExpAt h lam m| * |h * g (m - 1 - k) / discreteExpAt h lam (m - 1 - k + 1)|
        else 0
      let Q := m / n + 1
      have hm_le : m ≤ Q * n := by
        dsimp [Q]; have : m < (m / n + 1) * n := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hlam.1
        omega
      have habs_le : |discreteExpAt h lam m| *
          |∑ j ∈ Finset.range m, h * g j / discreteExpAt h lam (j + 1)| ≤
          ∑ k ∈ Finset.range (Q * n), f_rev k := by
        calc
          |discreteExpAt h lam m| * |∑ j ∈ Finset.range m, h * g j / discreteExpAt h lam (j + 1)|
            ≤ |discreteExpAt h lam m| *
                ∑ j ∈ Finset.range m, |h * g j / discreteExpAt h lam (j + 1)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ k ∈ Finset.range m, |discreteExpAt h lam m| *
                |h * g (m - 1 - k) / discreteExpAt h lam (m - 1 - k + 1)| := by
              rw [Finset.mul_sum, ← Finset.sum_range_reflect]
          _ = ∑ k ∈ Finset.range (Q * n), f_rev k := by
              rw [← Finset.sum_subset (Finset.range_mono hm_le)]
              · exact Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; simp [f_rev,
                hk]
              · intro k _ hkn; rw [Finset.mem_range, not_lt] at hkn; simp [f_rev, not_lt.mpr hkn]
      have hblock : ∀ q ∈ Finset.range Q,
          ∑ u ∈ Finset.range n, f_rev (q * n + u) ≤
            h * ε * P * maxCycleSum h n hlam.1 c * P ^ q := by
        intro q _
        have hterm : ∀ u ∈ Finset.range n, f_rev (q * n + u) ≤
            h * ε * P ^ q * (P / ∏ i ∈ Finset.range (n - u),
              |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
          intro u hu; rw [Finset.mem_range] at hu
          by_cases hlt_m : q * n + u < m
          · simp only [f_rev, hlt_m, ↓reduceIte]
            have hrat := discreteExpAt_backward_ratio hlam hc hu hlt_m
            have hidx2 : m - 1 - (q * n + u) + 1 = m - (q * n + u) := by omega
            rw [hidx2, abs_div, abs_mul, abs_of_pos hh, ← mul_div_assoc,
              mul_div_right_comm |discreteExpAt h lam m|, ← abs_div, hrat]
            calc
              P ^ q * (P / ∏ i ∈ Finset.range (n - u),
                  |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) *
                (h * |g (m - 1 - (q * n + u))|)
                ≤ P ^ q * (P / ∏ i ∈ Finset.range (n - u),
                    |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) * (h * ε) := by
                  gcongr; exact hg _
              _ = h * ε * P ^ q * (P / ∏ i ∈ Finset.range (n - u),
                    |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by ring
          · simp only [f_rev, hlt_m, ↓reduceIte]
            exact mul_nonneg (mul_nonneg (mul_nonneg hh.le hε.le) (pow_nonneg hP0.le _))
              (div_nonneg hP0.le (Finset.prod_nonneg fun i _ => abs_nonneg _))
        calc
          ∑ u ∈ Finset.range n, f_rev (q * n + u)
            ≤ ∑ u ∈ Finset.range n, h * ε * P ^ q * (P / ∏ i ∈ Finset.range (n - u),
                |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := Finset.sum_le_sum hterm
          _ = h * ε * P * P ^ q * ∑ u ∈ Finset.range n, (1 / ∏ i ∈ Finset.range (n - u),
                |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
          _ = h * ε * P * P ^ q * cycleSum h n c ⟨m % n, Nat.mod_lt _ hlam.1⟩ := by
              congr 1; rw [← Finset.sum_range_reflect]
              have hrw : ∀ v ∈ Finset.range n,
                  (1 / ∏ i ∈ Finset.range (n - (n - 1 - v)),
                    |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) =
                  (1 / ∏ i ∈ Finset.range (v + 1),
                    |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := fun v hv => by
                rw [Finset.mem_range] at hv; have hsub : n - (n - 1 - v) = v + 1 := by omega
                rw [hsub]
              rw [Finset.sum_congr rfl hrw, sum_shift_block_eq_cycleSum hlam.1 c m]
          _ ≤ h * ε * P * P ^ q * maxCycleSum h n hlam.1 c := by
              gcongr; exact cycleSum_le_maxCycleSum hlam.1 c _
          _ = h * ε * P * maxCycleSum h n hlam.1 c * P ^ q := by ring
      calc
        |discreteExpAt h lam m| * |∑ j ∈ Finset.range m, h * g j / discreteExpAt h lam (j + 1)|
          ≤ ∑ q ∈ Finset.range Q, ∑ u ∈ Finset.range n, f_rev (q * n + u) :=
            habs_le.trans_eq (sum_range_mul_blocks f_rev Q n)
        _ ≤ ∑ q ∈ Finset.range Q, h * ε * P * maxCycleSum h n hlam.1 c * P ^ q :=
            Finset.sum_le_sum hblock
        _ = h * ε * maxCycleSum h n hlam.1 c * (P * ∑ q ∈ Finset.range Q, P ^ q) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ h * ε * maxCycleSum h n hlam.1 c * (P * ∑' q : ℕ, P ^ q) := by
            gcongr
            · exact mul_nonneg (mul_nonneg hh.le hε.le) (maxCycleSum_pos hlam.1 c hc).le
            · exact (summable_geometric_of_lt_one hP0.le hlt).sum_le_tsum (Finset.range Q)
                (fun q _ => pow_nonneg hP0.le q)
        _ = hyersUlamConst0 h n hlam.1 c * ε := by
            rw [geom_tsum_lt_one_eq hP0 hlt, hyersUlamConst0_def]; ring
  · have hsum_abs_g := summable_weighted_inv_discreteExpAt hh hlam hc hgt hg
    have hsum_g := hsum_abs_g.of_abs
    let C0 := ψ (meshPoint h 0) + ∑' j : ℕ, h * g j / discreteExpAt h lam (j + 1)
    refine ⟨fun t => C0 * discreteExp h lam t, fun t => ?_, fun t => ?_⟩
    · rw [fwdDiff_def, discreteExp_step hh]; field_simp [hh.ne']; ring
    · rcases t.2 with ⟨m, hm⟩
      have ht : t = meshPoint h m := Subtype.ext hm.symm
      subst ht; simp only [discreteExp_meshPoint hh]
      have htel := telescoping_quotient hh hlam hc ψ m
      have hEm : discreteExpAt h lam m ≠ 0 := discreteExpAt_ne_zero hlam hc m
      have htsum_split := hsum_g.sum_add_tsum_nat_add m
      have hdiff : ψ (meshPoint h m) - C0 * discreteExpAt h lam m =
          -discreteExpAt h lam m *
            ∑' j : ℕ, h * g (j + m) / discreteExpAt h lam (j + m + 1) := by
        have h1 : ψ (meshPoint h m) / discreteExpAt h lam m - C0 =
            -∑' j : ℕ, h * g (j + m) / discreteExpAt h lam (j + m + 1) := by
          have hc0 : C0 = ψ (meshPoint h 0) + ∑' j : ℕ, h * g j / discreteExpAt h lam (j + 1) :=
            rfl
          linarith [htel, htsum_split, hc0]
        have h2 := congrArg (discreteExpAt h lam m * ·) h1
        have hmul : discreteExpAt h lam m * (ψ (meshPoint h m) / discreteExpAt h lam m - C0) =
            ψ (meshPoint h m) - C0 * discreteExpAt h lam m := by field_simp [hEm]
        rw [hmul] at h2; linarith
      rw [hdiff, abs_mul, abs_neg]
      let a : ℕ → ℝ := fun j =>
        |discreteExpAt h lam m| * |h * g (j + m) / discreteExpAt h lam (j + m + 1)|
      have hshift_abs : Summable (fun j : ℕ => |h * g (j + m) / discreteExpAt h lam (j + m + 1)|) :=
        (summable_nat_add_iff m).mpr hsum_abs_g
      have hshift_norm :
          Summable (fun j : ℕ => ‖h * g (j + m) / discreteExpAt h lam (j + m + 1)‖) := by
        simpa only [Real.norm_eq_abs] using hshift_abs
      have hnorm : |∑' j : ℕ, h * g (j + m) / discreteExpAt h lam (j + m + 1)| ≤
          ∑' j : ℕ, |h * g (j + m) / discreteExpAt h lam (j + m + 1)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_norm
      have hblock : ∀ q : ℕ,
          ∑ u ∈ Finset.range n, a (q * n + u) ≤
            h * ε * maxCycleSum h n hlam.1 c * (P⁻¹) ^ q := by
        intro q
        have hterm : ∀ u ∈ Finset.range n, a (q * n + u) ≤
            h * ε * (P⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
              |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
          intro u _; dsimp [a]
          have hidx : q * n + u + m + 1 = m + q * n + u + 1 := by ring
          rw [hidx, abs_div, abs_mul, abs_of_pos hh, ← mul_div_assoc,
            mul_div_right_comm |discreteExpAt h lam m|, ← abs_div,
            discreteExpAt_block_ratio hlam hc m q u]
          calc
            (P⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) * (h * |g (q * n + u + m)|)
              ≤ (P⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                  |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) * (h * ε) := by
                gcongr; exact hg _
            _ = h * ε * (P⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                  |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := by ring
        calc
          ∑ u ∈ Finset.range n, a (q * n + u)
            ≤ ∑ u ∈ Finset.range n, h * ε * (P⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                |1 + h * c ⟨(m + i) % n, Nat.mod_lt _ hlam.1⟩|) := Finset.sum_le_sum hterm
          _ = h * ε * (P⁻¹) ^ q * cycleSum h n c ⟨m % n, Nat.mod_lt _ hlam.1⟩ := by
              rw [← Finset.mul_sum, sum_shift_block_eq_cycleSum hlam.1 c m]
          _ ≤ h * ε * (P⁻¹) ^ q * maxCycleSum h n hlam.1 c := by
              gcongr; exact cycleSum_le_maxCycleSum hlam.1 c _
          _ = h * ε * maxCycleSum h n hlam.1 c * (P⁻¹) ^ q := by ring
      have htsum_bound :=
        tsum_le_of_block_bound (hshift_abs.mul_left |discreteExpAt h lam m|) hlam.1
        (mul_nonneg (mul_nonneg hh.le hε.le) (maxCycleSum_pos hlam.1 c hc).le)
        (inv_nonneg.mpr hP0.le) (inv_lt_one_of_one_lt₀ hgt) hblock
      rw [geom_tsum_inv_eq hgt] at htsum_bound
      calc
        |discreteExpAt h lam m| * |∑' j : ℕ, h * g (j + m) / discreteExpAt h lam (j + m + 1)|
          ≤ ∑' j : ℕ, a j := by
            rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
        _ ≤ h * ε * maxCycleSum h n hlam.1 c * (P / |1 - P|) := htsum_bound
        _ = hyersUlamConst0 h n hlam.1 c * ε := by rw [hyersUlamConst0_def]; ring

/-- Existential Hyers-Ulam stability of $\Delta_h x(t) - \lambda(t) x(t) = 0$ on $\mathcal{H}$. -/
theorem firstOrderHom_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hne : |cycleProd h n c| ≠ 1) :
    IsFirstOrderHomHUS h lam :=
  ⟨hyersUlamConst0 h n hlam.1 c, firstOrderHom_hus_const hh hlam hc hne⟩

private theorem abs_discreteExpAt_mul_period {h : ℝ} {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (q : ℕ) :
    |discreteExpAt h lam (q * n)| = |cycleProd h n c| ^ q := by
  have h0 := discreteExpAt_add_mul_period hlam 0 q
  simp only [zero_add, discreteExpAt_zero, mul_one] at h0; rw [h0, abs_pow]

private def signReal (z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else -1

private theorem abs_signReal (z : ℝ) : |signReal z| = 1 := by
  dsimp [signReal]; split_ifs <;> norm_num

private theorem signReal_div (z : ℝ) : signReal z / z = |z|⁻¹ := by
  dsimp [signReal]; split_ifs with hz
  · rw [abs_of_nonneg hz, one_div]
  · push Not at hz; rw [abs_of_neg hz]; field_simp [hz.ne]

private def varOfConstSeq (h : ℝ) (lam : meshSet h → ℝ) (g : ℕ → ℝ) (t : meshSet h) : ℝ :=
  discreteExpAt h lam (meshIndex h t) *
    ∑ j ∈ Finset.range (meshIndex h t), h * g j / discreteExpAt h lam (j + 1)

private theorem varOfConstSeq_sub_mul {h : ℝ} (hh : 0 < h) (lam : meshSet h → ℝ) (g : ℕ → ℝ)
    (x0 : ℝ) (m : ℕ) :
    varOfConstSeq h lam g (meshPoint h m) - x0 * discreteExpAt h lam m =
      discreteExpAt h lam m *
        (∑ j ∈ Finset.range m, h * g j / discreteExpAt h lam (j + 1) - x0) := by
  dsimp [varOfConstSeq]; rw [meshIndex_meshPoint hh]; ring

private theorem fwdDiff_varOfConstSeq {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (g : ℕ → ℝ) (t : meshSet h) :
    fwdDiff h (varOfConstSeq h lam g) t - lam t * varOfConstSeq h lam g t =
      g (meshIndex h t) := by
  rcases t.2 with ⟨m, hm⟩
  have ht : t = meshPoint h m := Subtype.ext hm.symm
  subst ht; rw [fwdDiff_meshPoint]; dsimp [varOfConstSeq]; simp only [meshIndex_meshPoint hh]
  rw [Finset.sum_range_succ, discreteExpAt_succ]
  have hEm : discreteExpAt h lam m ≠ 0 := discreteExpAt_ne_zero hlam hc m
  have ha : 1 + h * lam (meshPoint h m) ≠ 0 := by rw [hlam.2 m hlam.1]; exact hc _
  field_simp [hh.ne', hEm, ha]; ring

private theorem hom_sol_eq {h : ℝ} (hh : 0 < h) {lam : meshSet h → ℝ} {x : meshSet h → ℝ}
    (hx : ∀ t : meshSet h, fwdDiff h x t - lam t * x t = 0) (m : ℕ) :
    x (meshPoint h m) = x (meshPoint h 0) * discreteExpAt h lam m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 := hx (meshPoint h m); rw [fwdDiff_meshPoint] at h0
    have h1 : x (meshPoint h (m + 1)) = (1 + h * lam (meshPoint h m)) * x (meshPoint h m) := by
      field_simp [hh.ne'] at h0; linarith
    rw [h1, ih, discreteExpAt_succ]; ring

/-- Minimality of $K_0(\lambda)$ as a Hyers-Ulam stability constant for
$\Delta_h x(t) - \lambda(t) x(t) = 0$ when $|e_\lambda(nh)| > 1$. -/
theorem firstOrderHom_hus_min_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hgt : 1 < |cycleProd h n c|) {K : ℝ} (hK : IsFirstOrderHomHUSConst h lam K) :
    hyersUlamConst0 h n hlam.1 c ≤ K := by
  obtain ⟨kStar, _, hkStar⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (cycleSum h n c)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlam.1⟩⟩)
  have hmax_eq : maxCycleSum h n hlam.1 c = cycleSum h n c kStar := by
    refine le_antisymm ?_ (cycleSum_le_maxCycleSum hlam.1 c kStar)
    rw [maxCycleSum_def]; exact Finset.max'_le _ _ _ fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hkStar i (Finset.mem_univ i)
  let g : ℕ → ℝ := fun j => if kStar.1 ≤ j then signReal (discreteExpAt h lam (j + 1)) else 0
  have hg_le : ∀ j : ℕ, |g j| ≤ 1 := fun j => by
    by_cases hj : kStar.1 ≤ j <;> simp [g, hj, abs_signReal]
  let ψ : meshSet h → ℝ := varOfConstSeq h lam g
  have hψ_res : ∀ t : meshSet h, |fwdDiff h ψ t - lam t * ψ t| ≤ 1 := fun t => by
    rw [fwdDiff_varOfConstSeq hh hlam hc g t]; exact hg_le _
  obtain ⟨x, hx_sol, hx_bound⟩ := hK.2 1 zero_lt_one ψ hψ_res
  have hx_form := hom_sol_eq hh hx_sol
  have hsum_inv := summable_inv_discreteExpAt hlam hc hgt
  have hsum_g := (summable_weighted_inv_discreteExpAt hh hlam hc hgt hg_le).of_abs
  set S_inf := ∑' j : ℕ, h * g j / discreteExpAt h lam (j + 1)
  have hx0_eq : x (meshPoint h 0) = S_inf := by
    by_contra hne0
    have hpos_diff : 0 < |S_inf - x (meshPoint h 0)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne0))
    set P := |cycleProd h n c|
    have htend_part : Filter.Tendsto (fun q : ℕ =>
        |∑ j ∈ Finset.range (q * n), h * g j / discreteExpAt h lam (j + 1) - x (meshPoint h 0)|)
        Filter.atTop (nhds |S_inf - x (meshPoint h 0)|) :=
      ((hsum_g.hasSum.tendsto_sum_nat.comp (tendsto_mul_period hlam.1)).sub_const _).abs
    obtain ⟨Q1, hQ1⟩ := Filter.eventually_atTop.mp (htend_part.eventually
      (eventually_gt_nhds (by linarith : |S_inf - x (meshPoint h 0)| / 2 < _)))
    obtain ⟨Q2, hQ2⟩ :=
      Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
      (Filter.eventually_gt_atTop (2 * K / |S_inf - x (meshPoint h 0)|)))
    set Q := max Q1 Q2
    have hboundQ := hx_bound (meshPoint h (Q * n))
    rw [mul_one, hx_form (Q * n), varOfConstSeq_sub_mul hh, abs_mul,
      abs_discreteExpAt_mul_period hlam] at hboundQ
    have hmul_gt : K < P ^ Q *
        |∑ j ∈ Finset.range (Q * n), h * g j / discreteExpAt h lam (j + 1) -
          x (meshPoint h 0)| := by
      calc
        K = (2 * K / |S_inf - x (meshPoint h 0)|) * (|S_inf - x (meshPoint h 0)| / 2) := by
          field_simp [hpos_diff.ne']
        _ < P ^ Q * |∑ j ∈ Finset.range (Q * n), h * g j / discreteExpAt h lam (j + 1) -
              x (meshPoint h 0)| :=
          mul_lt_mul'' (hQ2 Q (le_max_right Q1 Q2)) (hQ1 Q (le_max_left Q1 Q2))
            (div_nonneg (mul_nonneg zero_le_two hK.1.le) hpos_diff.le) (half_pos hpos_diff).le
    linarith
  have hkBound := hx_bound (meshPoint h kStar.1)
  rw [mul_one, hx_form kStar.1, hx0_eq] at hkBound
  have hpre : ∑ j ∈ Finset.range kStar.1, h * g j / discreteExpAt h lam (j + 1) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [Finset.mem_range] at hj; simp [g, not_le.mpr hj]
  have hψ_kStar : ψ (meshPoint h kStar.1) = 0 := by
    dsimp [ψ, varOfConstSeq]; rw [meshIndex_meshPoint hh, hpre, mul_zero]
  rw [hψ_kStar, zero_sub, abs_neg, abs_mul] at hkBound
  have hS_kStar : |discreteExpAt h lam kStar.1| * |S_inf| = hyersUlamConst0 h n hlam.1 c := by
    have hsplit := hsum_g.sum_add_tsum_nat_add kStar.1
    have htail : S_inf = ∑' j : ℕ, h * |discreteExpAt h lam (j + kStar.1 + 1)|⁻¹ := by
      dsimp [S_inf]; rw [← hsplit, hpre, zero_add]
      refine tsum_congr fun j => ?_
      have hgj : g (j + kStar.1) = signReal (discreteExpAt h lam (j + kStar.1 + 1)) := by simp [g]
      rw [hgj, mul_div_assoc, signReal_div]
    rw [htail,
      abs_of_nonneg (tsum_nonneg fun j => mul_nonneg hh.le (inv_nonneg.mpr (abs_nonneg _)))]
    let a : ℕ → ℝ := fun j =>
      |discreteExpAt h lam kStar.1| * (h * |discreteExpAt h lam (j + kStar.1 + 1)|⁻¹)
    have ha_sum : Summable a :=
      (((summable_nat_add_iff kStar.1).mpr hsum_inv).mul_left h).mul_left
        |discreteExpAt h lam kStar.1|
    rw [← tsum_mul_left]
    have hblock : ∀ q : ℕ,
        ∑ u ∈ Finset.range n, a (q * n + u) =
          h * cycleSum h n c kStar * (|cycleProd h n c|⁻¹) ^ q := by
      intro q
      have hterm : ∀ u ∈ Finset.range n, a (q * n + u) =
          h * (|cycleProd h n c|⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
            |1 + h * c ⟨(kStar.1 + i) % n, Nat.mod_lt _ hlam.1⟩|) := by
        intro u _; dsimp [a]
        have hidx : q * n + u + kStar.1 + 1 = kStar.1 + q * n + u + 1 := by ring
        have hrat : |discreteExpAt h lam kStar.1| * |discreteExpAt h lam (q * n + u + kStar.1 +
          1)|⁻¹ =
            |discreteExpAt h lam kStar.1 / discreteExpAt h lam (kStar.1 + q * n + u + 1)| := by
          rw [hidx, abs_div, div_eq_mul_inv]
        calc
          |discreteExpAt h lam kStar.1| * (h * |discreteExpAt h lam (q * n + u + kStar.1 + 1)|⁻¹)
            = h * (|discreteExpAt h lam kStar.1| *
                |discreteExpAt h lam (q * n + u + kStar.1 + 1)|⁻¹) := by ring
          _ = h * ((|cycleProd h n c|⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                |1 + h * c ⟨(kStar.1 + i) % n, Nat.mod_lt _ hlam.1⟩|)) := by
              rw [hrat, discreteExpAt_block_ratio hlam hc kStar.1 q u]
          _ = h * (|cycleProd h n c|⁻¹) ^ q * (1 / ∏ i ∈ Finset.range (u + 1),
                |1 + h * c ⟨(kStar.1 + i) % n, Nat.mod_lt _ hlam.1⟩|) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← cycleSum_def]; ring
    have hP0' : 0 < |cycleProd h n c| := lt_trans zero_lt_one hgt
    rw [tsum_eq_of_block_eq ha_sum hlam.1 (inv_nonneg.mpr hP0'.le)
      (inv_lt_one_of_one_lt₀ hgt) hblock, geom_tsum_inv_eq hgt, ← hmax_eq]
    change h * maxCycleSum h n hlam.1 c * (|cycleProd h n c| / |1 - (|cycleProd h n c|)|) =
      hyersUlamConst0 h n hlam.1 c
    rw [hyersUlamConst0_def]; ring
  linarith

/-- Failure of Hyers-Ulam stability for the homogeneous first-order $n$-cycle equation
$\Delta_h x(t) - \lambda(t) x(t) = 0$ on $\mathcal{H}$ when $|e_\lambda(nh)| = 1$. -/
theorem firstOrderHom_not_hus_of_abs_cycleProd_eq_one {h : ℝ} (hh : 0 < h) {n : ℕ}
    {lam : meshSet h → ℝ} {c : Fin n → ℝ} (hlam : IsNCycle h n lam c)
    (hc : ∀ i : Fin n, 1 + h * c i ≠ 0) (heq1 : |cycleProd h n c| = 1) :
    ¬ IsFirstOrderHomHUS h lam := by
  classical
  rintro ⟨K, hK⟩
  let g : ℕ → ℝ := fun j => signReal (discreteExpAt h lam (j + 1))
  let ψ : meshSet h → ℝ := varOfConstSeq h lam g
  have hψ_res : ∀ t : meshSet h, |fwdDiff h ψ t - lam t * ψ t| ≤ 1 := fun t => by
    rw [fwdDiff_varOfConstSeq hh hlam hc g t, abs_signReal]
  obtain ⟨x, hx_sol, hx_bound⟩ := hK.2 1 zero_lt_one ψ hψ_res
  have hx_form := hom_sol_eq hh hx_sol
  let fE : Fin n → ℝ := fun u => |discreteExpAt h lam (u.1 + 1)|
  have hS_ne : (Finset.univ.image fE).Nonempty :=
    Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hlam.1⟩⟩)
  let M : ℝ := (Finset.univ.image fE).max' hS_ne
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (abs_pos.mpr (discreteExpAt_ne_zero hlam hc 1))
      (Finset.le_max' _ _ (Finset.mem_image_of_mem fE (Finset.mem_univ (⟨0, hlam.1⟩ : Fin n))))
  have hE_le : ∀ j : ℕ, |discreteExpAt h lam (j + 1)| ≤ M := by
    intro j
    have hidx : j + 1 = (j % n + 1) + (j / n) * n := by
      have hdiv : (j / n) * n + j % n = j := Nat.div_add_mod' j n; omega
    rw [hidx, discreteExpAt_add_mul_period hlam, abs_mul, abs_pow, heq1, one_pow, one_mul]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem fE (Finset.mem_univ (⟨j % n, Nat.mod_lt j hlam.1⟩ : Fin n)))
  have hterm_ge : ∀ j : ℕ, h / M ≤ h * |discreteExpAt h lam (j + 1)|⁻¹ := fun j => by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (abs_pos.mpr (discreteExpAt_ne_zero hlam hc (j + 1))) (hE_le j)) hh.le
  have hq_bound : ∀ q : ℕ, (q : ℝ) * (h / M) - |x (meshPoint h 0)| ≤ K := by
    intro q
    have hboundQ := hx_bound (meshPoint h (q * n))
    rw [mul_one, hx_form (q * n), varOfConstSeq_sub_mul hh, abs_mul,
      abs_discreteExpAt_mul_period hlam, heq1, one_pow, one_mul] at hboundQ
    have hsum_eq : ∑ j ∈ Finset.range (q * n), h * g j / discreteExpAt h lam (j + 1) =
        ∑ j ∈ Finset.range (q * n), h * |discreteExpAt h lam (j + 1)|⁻¹ :=
      Finset.sum_congr rfl fun j _ => by dsimp [g]; rw [mul_div_assoc, signReal_div]
    rw [hsum_eq] at hboundQ
    have hsum_ge : (q : ℝ) * (h / M) ≤
        ∑ j ∈ Finset.range (q * n), h * |discreteExpAt h lam (j + 1)|⁻¹ := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (q * n)) => hterm_ge j
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at h1
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlam.1
      have hhm : 0 ≤ h / M := (div_pos hh hM_pos).le
      have hbil : (q : ℝ) * (h / M) ≤ (q : ℝ) * (n : ℝ) * (h / M) := by
        calc (q : ℝ) * (h / M) = (q : ℝ) * 1 * (h / M) := by ring
          _ ≤ (q : ℝ) * (n : ℝ) * (h / M) := by gcongr
      linarith
    have htri := abs_add_le
      ((∑ j ∈ Finset.range (q * n), h * |discreteExpAt h lam (j + 1)|⁻¹) - x (meshPoint h 0))
      (x (meshPoint h 0))
    rw [sub_add_cancel] at htri
    have hle_abs := le_abs_self (∑ j ∈ Finset.range (q * n), h * |discreteExpAt h lam (j + 1)|⁻¹)
    linarith
  obtain ⟨q, hq⟩ := exists_nat_gt ((K + |x (meshPoint h 0)|) / (h / M))
  have hq_mul : K + |x (meshPoint h 0)| < (q : ℝ) * (h / M) :=
    (div_lt_iff₀ (div_pos hh hM_pos)).mp hq
  linarith [hq_bound q]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.3 on a genuine
non-constant $2$-cycle ($h = 1$, $n = 2$, $c = (1, 2)$). -/
theorem firstOrderHom_hus_nonvacuous :
    let c : Fin 2 → ℝ := ![1, 2]
    let lam : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 1 else 2
    IsNCycle 1 2 lam c ∧ c 0 ≠ c 1 ∧
      IsFirstOrderHomHUSConst 1 lam (hyersUlamConst0 1 2 (by omega) c) ∧
      (∀ K : ℝ, IsFirstOrderHomHUSConst 1 lam K → hyersUlamConst0 1 2 (by omega) c ≤ K) := by
  intro c lam
  have hlam : IsNCycle 1 2 lam c := by
    refine ⟨by omega, fun k _ => ?_⟩
    dsimp [lam, c]; rw [meshIndex_meshPoint zero_lt_one]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hneq : c 0 ≠ c 1 := by dsimp [c]; norm_num
  have hc : ∀ i : Fin 2, 1 + 1 * c i ≠ 0 := by intro i; fin_cases i <;> dsimp [c] <;> norm_num
  have hgt : 1 < |cycleProd 1 2 c| := by rw [cycleProd_def, Fin.prod_univ_two]; dsimp [c]; norm_num
  exact ⟨hlam, hneq, firstOrderHom_hus_const zero_lt_one hlam hc hgt.ne',
    fun K hK => firstOrderHom_hus_min_const zero_lt_one hlam hc hgt hK⟩

end

end Papers.arxiv_2303_10072
