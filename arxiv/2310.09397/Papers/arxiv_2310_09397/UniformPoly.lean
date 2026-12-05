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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate Recurrence Polynomials and Root Interlacing for Uniform Priors

This module formalizes the univariate polynomial sequence $\mathbf{p}_m(a)$ governing the
observable moments of a uniform-prior Product of Experts model under the gauge normalization
$\alpha_{j,0} + \alpha_{j,1} = \gamma > 0$, together with its degree, zero-evaluation, leading
coefficient sign, Chebyshev specialization at $a = 1/4$, and positive real root interlacing.

## Main declarations

* `unifPoly`: three-term recurrence polynomial $\mathbf{p}_m(\gamma; X) \in \mathbb{R}[X]$
  satisfying $\mathbf{p}_0 = 1$, $\mathbf{p}_1 = \gamma/2$, and
  $\mathbf{p}_m = \gamma \mathbf{p}_{m-1} - X \mathbf{p}_{m-2}$.
* `prop_recur`: Newton-type power sum identity
  $(\alpha_0^m + \alpha_1^m)/2 = \mathbf{p}_m(\alpha_0 + \alpha_1; \alpha_0 \alpha_1)$.
* `unifPoly_eval_quarter_chebyshev`: Chebyshev relation
  $2^m \mathbf{p}_m(\gamma; 1/4) = T_m(\gamma)$ for $m \ge 1$.
* `obsp_natDegree`, `obsp_eval_zero`, and `obsp_leadingCoeff_sign`: degree $\lfloor m/2 \rfloor$,
  constant term $\gamma^m/2$, and leading coefficient sign $(-1)^{\lfloor m/2 \rfloor}$.
* `InterlacesUnifRoots`, `exists_unifPoly_interlacing_roots`, `unifRoot`, and
  `prop_characterizing_univariate_polynomials`: existence, simplicity, positivity, splitting,
  and strict interlacing of the $\lfloor m/2 \rfloor$ real roots of $\mathbf{p}_m$ for $m \ge 2$.

## Source correspondence

* Section 2.2, Lemma `prop-recur` and Equation `recur3`: `unifPoly`, `prop_recur`,
  `unifPoly_eval_quarter_chebyshev`.
* Section 2.2, Observation `obsp`: `obsp_natDegree`, `obsp_eval_zero`, `obsp_leadingCoeff_sign`.
* Section 2.2, Proposition `prop:characterizing univariate polynomials`:
  `exists_unifPoly_interlacing_roots`, `prop_characterizing_univariate_polynomials`.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial

/-- Univariate polynomial sequence $\mathbf{p}_m(\gamma; X) \in \mathbb{R}[X]$ defined by
$\mathbf{p}_0 = 1$, $\mathbf{p}_1 = \gamma / 2$, and
$\mathbf{p}_{m+2} = \gamma \mathbf{p}_{m+1} - X \mathbf{p}_m$. -/
def unifPoly (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (γ / 2)
  | m + 2 => C γ * unifPoly γ (m + 1) - X * unifPoly γ m

/-- Base case $\mathbf{p}_0(\gamma; X) = 1$. -/
@[simp]
lemma unifPoly_zero (γ : ℝ) : unifPoly γ 0 = 1 := by rfl

/-- Base case $\mathbf{p}_1(\gamma; X) = \gamma / 2$. -/
@[simp]
lemma unifPoly_one (γ : ℝ) : unifPoly γ 1 = C (γ / 2) := by rfl

/-- Three-term recurrence relation
$\mathbf{p}_{m+2}(\gamma; X) = \gamma \mathbf{p}_{m+1}(\gamma; X) - X \mathbf{p}_m(\gamma; X)$.
-/
lemma unifPoly_succ_succ (γ : ℝ) (m : ℕ) :
    unifPoly γ (m + 2) = C γ * unifPoly γ (m + 1) - X * unifPoly γ m := by rfl

/-- Explicit formula $\mathbf{p}_2(\gamma; X) = \frac{1}{2}\gamma^2 - X$. -/
lemma unifPoly_two (γ : ℝ) : unifPoly γ 2 = C (γ ^ 2 / 2) - X := by
  rw [unifPoly_succ_succ, unifPoly_one, unifPoly_zero, ← C_mul, mul_one]
  congr 2
  ring

/-- Explicit formula $\mathbf{p}_3(\gamma; X) = \frac{1}{2}\gamma^3 - \frac{3}{2}\gamma X$. -/
lemma unifPoly_three (γ : ℝ) : unifPoly γ 3 = C (γ ^ 3 / 2) - C (3 * γ / 2) * X := by
  rw [unifPoly_succ_succ, unifPoly_two, unifPoly_one]
  ext n
  simp only [coeff_sub, coeff_mul_C, coeff_C_mul, coeff_C, coeff_X]
  rcases n with _ | _ | n <;> simp <;> ring

/-- Three-term recurrence relation $(\alpha_0^m + \alpha_1^m)/2 =
\mathbf{p}_m(\alpha_0 + \alpha_1; \alpha_0 \alpha_1)$. -/
theorem prop_recur (α₀ α₁ : ℝ) (m : ℕ) :
    (α₀ ^ m + α₁ ^ m) / 2 = (unifPoly (α₀ + α₁) m).eval (α₀ * α₁) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · rw [unifPoly_succ_succ]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [← ih (m + 1) (by omega), ← ih m (by omega)]
      ring

/-- At $a = 1/4$, $2^m \mathbf{p}_m(\gamma; 1/4)$ equals the $m$-th Chebyshev polynomial of the
first kind $T_m(\gamma)$ for every $m \ge 1$. -/
theorem unifPoly_eval_quarter_chebyshev (γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ m * (unifPoly γ m).eval (1 / 4 : ℝ) = (Chebyshev.T ℝ m).eval γ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · omega
    · simp [Chebyshev.T_one]
      ring
    · rcases m with _ | m
      · rw [unifPoly_two, show ((2 : ℕ) : ℤ) = 2 by rfl, Chebyshev.T_two]
        simp only [eval_sub, eval_C, eval_X, eval_mul, eval_ofNat, eval_pow, eval_one]
        ring
      · have hcast : ((m + 3 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
        rw [unifPoly_succ_succ, hcast, Chebyshev.T_add_two]
        simp only [eval_sub, eval_mul, eval_C, eval_X, eval_ofNat]
        have h1 := ih (m + 2) (by omega) (by omega)
        have h2 := ih (m + 1) (by omega) (by omega)
        have hc2 : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hc2] at h1
        calc
          (2 : ℝ) ^ (m + 3) * (γ * (unifPoly γ (m + 2)).eval (1 / 4) -
              1 / 4 * (unifPoly γ (m + 1)).eval (1 / 4))
              = 2 * γ * ((2 : ℝ) ^ (m + 2) * (unifPoly γ (m + 2)).eval (1 / 4)) -
                  ((2 : ℝ) ^ (m + 1) * (unifPoly γ (m + 1)).eval (1 / 4)) := by ring
          _ = 2 * γ * (Chebyshev.T ℝ (((m + 1 : ℕ) : ℤ) + 1)).eval γ -
                (Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval γ := by
              rw [h1, h2]

/-- Constant-term evaluation $\mathbf{p}_m(\gamma; 0) = \gamma^m / 2$ for all $m \ge 1$. -/
theorem obsp_eval_zero (γ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (unifPoly γ m).eval 0 = γ ^ m / 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · omega
    · simp
    · rcases m with _ | m
      · rw [unifPoly_two]
        simp
      · rw [unifPoly_succ_succ]
        simp only [eval_sub, eval_mul, eval_C, eval_X, zero_mul, sub_zero]
        rw [ih (m + 2) (by omega) (by omega)]
        ring

private lemma obsp_natDegree_and_topCoeff_sign {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    (unifPoly γ m).natDegree = m / 2 ∧
      0 < (-1 : ℝ) ^ (m / 2) * (unifPoly γ m).coeff (m / 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp [half_pos hγ]
    · obtain ⟨hdeg1, htc1⟩ := ih (m + 1) (by omega)
      obtain ⟨hdeg0, htc0⟩ := ih m (by omega)
      have hcoeff_rec : ∀ n : ℕ,
          (unifPoly γ (m + 2)).coeff n =
            γ * (unifPoly γ (m + 1)).coeff n -
              if n = 0 then 0 else (unifPoly γ m).coeff (n - 1) := by
        intro n
        rw [unifPoly_succ_succ, coeff_sub, coeff_C_mul]
        rcases n with _ | n <;> simp
      have hle_deg : (unifPoly γ (m + 2)).natDegree ≤ (m + 2) / 2 := by
        refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        rw [hcoeff_rec]
        have hn1 : (unifPoly γ (m + 1)).natDegree < n := by omega
        have hn0 : (unifPoly γ m).natDegree < n - 1 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hn1, coeff_eq_zero_of_natDegree_lt hn0]
        simp
      have htop_pos :
          0 < (-1 : ℝ) ^ ((m + 2) / 2) * (unifPoly γ (m + 2)).coeff ((m + 2) / 2) := by
        rw [hcoeff_rec, ite_eq_right (by omega : (m + 2) / 2 ≠ 0)]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk0 : (k + k) / 2 = k := by omega
          have hk2 : (k + k + 2) / 2 = k + 1 := by omega
          have hzero1 : (unifPoly γ (k + k + 1)).coeff (k + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hk2, hzero1, Nat.add_sub_cancel]
          rw [hk0] at htc0
          have halg : (-1 : ℝ) ^ (k + 1) * (γ * 0 - (unifPoly γ (k + k)).coeff k) =
              (-1 : ℝ) ^ k * (unifPoly γ (k + k)).coeff k := by rw [pow_succ]; ring
          rwa [halg]
        · have hk0 : (2 * k + 1) / 2 = k := by omega
          have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have hk2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
          rw [hk2, Nat.add_sub_cancel]
          rw [hk1] at htc1; rw [hk0] at htc0
          have halg : (-1 : ℝ) ^ (k + 1) * (γ * (unifPoly γ (2 * k + 1 + 1)).coeff (k + 1) -
                (unifPoly γ (2 * k + 1)).coeff k) =
              γ * ((-1 : ℝ) ^ (k + 1) * (unifPoly γ (2 * k + 1 + 1)).coeff (k + 1)) +
                (-1 : ℝ) ^ k * (unifPoly γ (2 * k + 1)).coeff k := by rw [pow_succ]; ring
          rw [halg]
          exact add_pos (mul_pos hγ htc1) htc0
      have htop_ne : (unifPoly γ (m + 2)).coeff ((m + 2) / 2) ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at htop_pos; exact lt_irrefl 0 htop_pos
      exact ⟨le_antisymm hle_deg (le_natDegree_of_ne_zero htop_ne), htop_pos⟩

/-- Degree formula $\deg \mathbf{p}_m = \lfloor m / 2 \rfloor$ for $\gamma > 0$. -/
theorem obsp_natDegree {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    (unifPoly γ m).natDegree = m / 2 :=
  (obsp_natDegree_and_topCoeff_sign hγ m).1

/-- Leading coefficient sign: $(-1)^{\lfloor m / 2 \rfloor} \mathrm{lc}(\mathbf{p}_m) > 0$
for $\gamma > 0$. -/
theorem obsp_leadingCoeff_sign {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 < (-1 : ℝ) ^ (m / 2) * (unifPoly γ m).leadingCoeff := by
  have ⟨hdeg, htc⟩ := obsp_natDegree_and_topCoeff_sign hγ m
  rw [leadingCoeff, hdeg]
  exact htc

/-- For $\gamma > 0$, every polynomial $\mathbf{p}_m$ is nonzero. -/
theorem unifPoly_ne_zero {γ : ℝ} (hγ : 0 < γ) (m : ℕ) : unifPoly γ m ≠ 0 := fun h0 ↦ by
  have h := obsp_leadingCoeff_sign hγ m
  rw [h0, leadingCoeff_zero, mul_zero] at h
  exact lt_irrefl 0 h

/-- A nonzero real polynomial of degree $d$ with $d$ strictly increasing roots splits with
`roots` multiset equal to those $d$ roots. -/
lemma roots_eq_of_strictMono_roots {P : ℝ[X]} (hP0 : P ≠ 0) {d : ℕ} (hdeg : P.natDegree = d)
    (r : Fin d → ℝ) (hr_mono : StrictMono r) (hr_root : ∀ i, P.eval (r i) = 0) :
    P.roots = Multiset.ofList (List.ofFn r) := by
  classical
  have hnodup : (Multiset.ofList (List.ofFn r)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hr_mono.injective)
  have hsub : Multiset.ofList (List.ofFn r) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Multiset.ofList (List.ofFn r)
    · rw [Multiset.count_eq_one_of_mem hnodup hx]
      rw [Multiset.mem_coe, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hP0).mpr (hr_root i))
    · simp [Multiset.count_eq_zero.mpr hx]
  have hcard_le : P.roots.card ≤ (Multiset.ofList (List.ofFn r)).card := by
    simp only [Multiset.coe_card, List.length_ofFn, ← hdeg]
    exact Polynomial.card_roots' P
  exact (Multiset.eq_of_le_of_card_le hsub hcard_le).symm

/-- Factored evaluation of a real polynomial whose roots multiset equals `List.ofFn r`. -/
lemma eval_eq_leadingCoeff_prod_of_roots {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    (r : Fin d → ℝ) (hroots : P.roots = Multiset.ofList (List.ofFn r)) (x : ℝ) :
    P.eval x = P.leadingCoeff * ∏ i : Fin d, (x - r i) := by
  have hsplits : P.Splits := by rw [Polynomial.splits_iff_card_roots, hroots, hdeg]; simp
  rw [hsplits.eval_eq_prod_roots x, hroots]
  simp [Fin.prod_ofFn]

/-- Sign of a split polynomial at a point $x$ lying strictly after the first $k$ roots and
strictly before the remaining $d - k$ roots. -/
lemma eval_sign_at_cut {P : ℝ[X]} {d : ℕ} (hdeg : P.natDegree = d)
    (hlc : 0 < (-1 : ℝ) ^ d * P.leadingCoeff)
    (r : Fin d → ℝ) (hroots : P.roots = Multiset.ofList (List.ofFn r))
    {k : ℕ} (hk : k ≤ d) {x : ℝ}
    (hlt : ∀ i : Fin d, i.1 < k → r i < x)
    (hgt : ∀ i : Fin d, k ≤ i.1 → x < r i) :
    0 < (-1 : ℝ) ^ k * P.eval x := by
  classical
  rw [eval_eq_leadingCoeff_prod_of_roots hdeg r hroots x]
  have hprod : ∏ i : Fin d, (x - r i) = (-1 : ℝ) ^ (d - k) * ∏ i : Fin d, |x - r i| := by
    have hterm : ∀ i : Fin d, x - r i = (if k ≤ i.1 then (-1 : ℝ) else 1) * |x - r i| := by
      intro i
      by_cases hi : k ≤ i.1
      · rw [ite_eq_left hi, abs_of_neg (sub_neg.mpr (hgt i hi))]; ring
      · rw [ite_eq_right hi, abs_of_pos (sub_pos.mpr (hlt i (by omega)))]; ring
    calc ∏ i : Fin d, (x - r i)
        = ∏ i : Fin d, (if k ≤ i.1 then (-1 : ℝ) else 1) * |x - r i| :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
      _ = (∏ i : Fin d, if k ≤ i.1 then (-1 : ℝ) else 1) * ∏ i : Fin d, |x - r i| :=
          Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (d - k) * ∏ i : Fin d, |x - r i| := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2
          have hcard_eq : (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1)).card =
              (Finset.Ico k d).card :=
            Finset.card_bij (fun i _ ↦ i.1)
              (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.mp ha).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ha).1⟩, rfl⟩)
          rw [hcard_eq, Nat.card_Ico]
  have hpow : (-1 : ℝ) ^ k * (P.leadingCoeff * ((-1 : ℝ) ^ (d - k) * ∏ i : Fin d, |x - r i|)) =
      ((-1 : ℝ) ^ d * P.leadingCoeff) * ∏ i : Fin d, |x - r i| := by
    have hkd : k + (d - k) = d := by omega
    calc (-1 : ℝ) ^ k * (P.leadingCoeff * ((-1 : ℝ) ^ (d - k) * ∏ i : Fin d, |x - r i|))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (d - k)) * P.leadingCoeff * ∏ i : Fin d, |x - r i| := by
          ring
      _ = ((-1 : ℝ) ^ (k + (d - k)) * P.leadingCoeff) * ∏ i : Fin d, |x - r i| := by
          rw [← pow_add]
      _ = ((-1 : ℝ) ^ d * P.leadingCoeff) * ∏ i : Fin d, |x - r i| := by rw [hkd]
  rw [hprod, hpow]
  refine mul_pos hlc (Finset.prod_pos fun i _ ↦ abs_pos.mpr ?_)
  by_cases hi : k ≤ i.1
  · exact ne_of_lt (sub_neg.mpr (hgt i hi))
  · exact ne_of_gt (sub_pos.mpr (hlt i (by omega)))

/-- Intermediate Value Theorem helper: if $P(a) P(b) < 0$ for $a < b$, then $P$ has a root in
$(a, b)$. -/
lemma exists_root_Ioo_of_mul_neg (P : ℝ[X]) {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, P.eval x = 0 := by
  rcases mul_neg_iff.mp hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' (le_of_lt hab) P.continuous.continuousOn ⟨hb, ha⟩
  · exact intermediate_value_Ioo (le_of_lt hab) P.continuous.continuousOn ⟨ha, hb⟩

/-- For a nonzero real polynomial $P$, there exists $R > 0$ such that for all $x > R$,
$P(x)$ has the same strict sign as its leading coefficient. -/
lemma exists_large_pos_same_sign_leadingCoeff {P : ℝ[X]} (hP0 : P ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R < x → 0 < P.leadingCoeff * P.eval x := by
  set d := P.natDegree
  set S : ℝ := ∑ k ∈ Finset.range d, |P.coeff k| / |P.leadingCoeff|
  set B : ℝ := 1 + S
  have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by dsimp [B] at hx; linarith
  have hxpos : 0 < x := by linarith
  rw [eval_eq_sum_range]
  have hsplit : ∑ i ∈ Finset.range (d + 1), P.coeff i * x ^ i =
      P.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, P.coeff i * x ^ i := by
    rw [Finset.sum_range_succ, add_comm]; rfl
  rw [hsplit]
  have hsum_bound : |∑ i ∈ Finset.range d, P.coeff i * x ^ i| ≤
      |P.leadingCoeff| * x ^ d * S / x := by
    calc |∑ i ∈ Finset.range d, P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range d, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * x ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_pow, abs_of_pos hxpos]
          have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hx1) hid) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range d, |P.coeff i|) * x ^ (d - 1) := by rw [Finset.sum_mul]
      _ = |P.leadingCoeff| * x ^ d * S / x := by
          dsimp [S]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
          rcases eq_or_ne d 0 with hd0 | hd0
          · simp [hd0]
          · have hxd : x ^ d = x ^ (d - 1) * x := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            rw [hxd]
            have hlc_abs : |P.leadingCoeff| ≠ 0 := abs_ne_zero.mpr hlc_ne
            have hx_ne : x ≠ 0 := ne_of_gt hxpos
            field_simp [hlc_abs, hx_ne]
  have hlt_dom : |∑ i ∈ Finset.range d, P.coeff i * x ^ i| < |P.leadingCoeff| * x ^ d := by
    have h1 : S < x := by dsimp [B] at hx; linarith
    have hpos_dom : 0 < |P.leadingCoeff| * x ^ d := mul_pos (abs_pos.mpr hlc_ne) (pow_pos hxpos d)
    have h2 : |P.leadingCoeff| * x ^ d * S / x < |P.leadingCoeff| * x ^ d * x / x :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 hpos_dom) hxpos
    rw [mul_div_cancel_right₀ _ (ne_of_gt hxpos)] at h2
    exact lt_of_le_of_lt hsum_bound h2
  have hneg_bound := neg_lt_of_abs_lt hlt_dom
  by_cases hlc_pos : 0 < P.leadingCoeff
  · rw [abs_of_pos hlc_pos] at hneg_bound; exact mul_pos hlc_pos (by linarith)
  · push Not at hlc_pos
    have hlc_neg : P.leadingCoeff < 0 := lt_of_le_of_ne hlc_pos hlc_ne
    have habs_bound := lt_of_abs_lt hlt_dom
    rw [abs_of_neg hlc_neg] at habs_bound
    exact mul_pos_of_neg_of_neg hlc_neg (by linarith)

/-- Interlacing condition between the $\lfloor m/2 \rfloor$ roots of $\mathbf{p}_m$ and the
$\lfloor (m-1)/2 \rfloor$ roots of $\mathbf{p}_{m-1}$. -/
def InterlacesUnifRoots (m : ℕ) (rCurr : Fin (m / 2) → ℝ)
    (rPrev : Fin ((m - 1) / 2) → ℝ) : Prop :=
  (∀ (h0 : 0 < m / 2) (hp0 : 0 < (m - 1) / 2), rCurr ⟨0, h0⟩ < rPrev ⟨0, hp0⟩) ∧
  (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi_curr : i < m / 2) (hi_prev : i < (m - 1) / 2),
    rPrev ⟨i - 1, by omega⟩ < rCurr ⟨i, hi_curr⟩ ∧
      rCurr ⟨i, hi_curr⟩ < rPrev ⟨i, hi_prev⟩) ∧
  (Even m → ∀ (hlast_curr : 0 < m / 2) (hlast_prev : 0 < (m - 1) / 2),
    rPrev ⟨(m - 1) / 2 - 1, by omega⟩ < rCurr ⟨m / 2 - 1, by omega⟩)

/-- Unfolding characterization of `InterlacesUnifRoots`. -/
lemma interlacesUnifRoots_iff (m : ℕ) (rCurr : Fin (m / 2) → ℝ)
    (rPrev : Fin ((m - 1) / 2) → ℝ) :
    InterlacesUnifRoots m rCurr rPrev ↔
      (∀ (h0 : 0 < m / 2) (hp0 : 0 < (m - 1) / 2), rCurr ⟨0, h0⟩ < rPrev ⟨0, hp0⟩) ∧
      (∀ (i : ℕ) (hi1 : 1 ≤ i) (hi_curr : i < m / 2) (hi_prev : i < (m - 1) / 2),
        rPrev ⟨i - 1, by omega⟩ < rCurr ⟨i, hi_curr⟩ ∧
          rCurr ⟨i, hi_curr⟩ < rPrev ⟨i, hi_prev⟩) ∧
      (Even m → ∀ (hlast_curr : 0 < m / 2) (hlast_prev : 0 < (m - 1) / 2),
        rPrev ⟨(m - 1) / 2 - 1, by omega⟩ < rCurr ⟨m / 2 - 1, by omega⟩) := by
  rfl

private lemma strictMono_le_of_ofFn_eq {d : ℕ} {f g : Fin d → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hmem : ∀ j : Fin d, g j ∈ Multiset.ofList (List.ofFn f))
    {i : ℕ} (hi : i < d) (ih : ∀ j < i, ∀ (hj : j < d), f ⟨j, hj⟩ = g ⟨j, hj⟩) :
    f ⟨i, hi⟩ ≤ g ⟨i, hi⟩ := by
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp (hmem ⟨i, hi⟩))
  have hik : i ≤ k.1 := by
    by_contra hlt
    have hk_lt : k.1 < i := by omega
    have heq : g ⟨k.1, k.2⟩ = g ⟨i, hi⟩ := by rw [← ih k.1 hk_lt k.2, hk]
    have : k.1 = i := congrArg Fin.val (hg.injective heq)
    omega
  rw [← hk]
  exact hf.monotone (by rw [Fin.le_def]; exact hik)

private lemma eq_of_strictMono_ofFn_eq {d : ℕ} {f g : Fin d → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (h : Multiset.ofList (List.ofFn f) = Multiset.ofList (List.ofFn g)) : f = g := by
  have hmem_gf : ∀ j : Fin d, g j ∈ Multiset.ofList (List.ofFn f) := fun j ↦ by
    rw [h, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨j, rfl⟩
  have hmem_fg : ∀ j : Fin d, f j ∈ Multiset.ofList (List.ofFn g) := fun j ↦ by
    rw [← h, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨j, rfl⟩
  have hcoord : ∀ i : ℕ, (hi : i < d) → f ⟨i, hi⟩ = g ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      exact le_antisymm
        (strictMono_le_of_ofFn_eq hf hg hmem_gf hi ih)
        (strictMono_le_of_ofFn_eq hg hf hmem_fg hi fun j hj hj' ↦ (ih j hj hj').symm)
  exact funext fun i ↦ hcoord i.1 i.2

private lemma mul_neg_of_alt_sign {k : ℕ} {a b : ℝ}
    (ha : 0 < (-1 : ℝ) ^ k * a) (hb : 0 < (-1 : ℝ) ^ (k + 1) * b) : a * b < 0 := by
  have hprod : 0 < ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ (k + 1) * b) := mul_pos ha hb
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have halg : ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ (k + 1) * b) = -(a * b) := by
    calc
      ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ (k + 1) * b)
          = -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (a * b)) := by rw [pow_succ]; ring
      _ = -(a * b) := by rw [hsq, one_mul]
  linarith

private lemma unifPoly_eval_large_sign {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (a : ℝ) :
    ∃ M : ℝ, a < M ∧ 0 < (-1 : ℝ) ^ (m / 2) * (unifPoly γ m).eval M := by
  obtain ⟨R, _, hR⟩ := exists_large_pos_same_sign_leadingCoeff (unifPoly_ne_zero hγ m)
  refine ⟨max R a + 1, lt_of_le_of_lt (le_max_right R a) (lt_add_one _), ?_⟩
  have h1 := hR (max R a + 1) (lt_of_le_of_lt (le_max_left R a) (lt_add_one _))
  have hlc_m := obsp_leadingCoeff_sign hγ m
  have hlc_ne : (unifPoly γ m).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (unifPoly_ne_zero hγ m)
  have hlc_sq : 0 < (unifPoly γ m).leadingCoeff * (unifPoly γ m).leadingCoeff :=
    mul_self_pos.mpr hlc_ne
  have hprod : 0 < ((-1 : ℝ) ^ (m / 2) * (unifPoly γ m).leadingCoeff) *
      ((unifPoly γ m).leadingCoeff * (unifPoly γ m).eval (max R a + 1)) :=
    mul_pos hlc_m h1
  have halg :
      ((-1 : ℝ) ^ (m / 2) * (unifPoly γ m).leadingCoeff) *
        ((unifPoly γ m).leadingCoeff * (unifPoly γ m).eval (max R a + 1)) =
      ((unifPoly γ m).leadingCoeff * (unifPoly γ m).leadingCoeff) *
        ((-1 : ℝ) ^ (m / 2) * (unifPoly γ m).eval (max R a + 1)) := by ring
  rw [halg] at hprod
  exact pos_of_mul_pos_right hprod (le_of_lt hlc_sq)

private lemma unifPoly_sign_at_prev_roots {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm4 : 4 ≤ m)
    {r1 : Fin ((m - 1) / 2) → ℝ} (hr1_pos : ∀ i, 0 < r1 i)
    (hr1_root : ∀ i, (unifPoly γ (m - 1)).eval (r1 i) = 0)
    {r2 : Fin ((m - 2) / 2) → ℝ} (hr2_mono : StrictMono r2)
    (hroots2 : (unifPoly γ (m - 2)).roots = Multiset.ofList (List.ofFn r2))
    (hinter : InterlacesUnifRoots (m - 1) r1 r2) :
    ∀ i : Fin ((m - 1) / 2), 0 < (-1 : ℝ) ^ (i.1 + 1) * (unifPoly γ m).eval (r1 i) := by
  intro i
  have heval : (unifPoly γ m).eval (r1 i) = -r1 i * (unifPoly γ (m - 2)).eval (r1 i) := by
    have hm_eq : m = (m - 2) + 2 := by omega
    have hm1 : (m - 2) + 1 = m - 1 := by omega
    have hr1_i : (unifPoly γ ((m - 2) + 1)).eval (r1 i) = 0 := by rw [hm1]; exact hr1_root i
    conv_lhs => rw [hm_eq, unifPoly_succ_succ]
    simp only [eval_sub, eval_mul, eval_C, eval_X, hr1_i, mul_zero, zero_sub]
    ring
  rw [heval]
  have hd_pos : 0 < (m - 2) / 2 := by omega
  have hd1_pos : 0 < (m - 1) / 2 := by omega
  have hm11 : m - 1 - 1 = m - 2 := by omega
  have hcut : 0 < (-1 : ℝ) ^ i.1 * (unifPoly γ (m - 2)).eval (r1 i) := by
    refine eval_sign_at_cut (obsp_natDegree hγ (m - 2)) (obsp_leadingCoeff_sign hγ (m - 2))
      r2 hroots2 (by omega) ?_ ?_
    · intro j hj
      by_cases hi_lt : i.1 < (m - 2) / 2
      · have hi_lt' : i.1 < (m - 1 - 1) / 2 := by rw [hm11]; exact hi_lt
        have hj_le : j ≤ ⟨i.1 - 1, by omega⟩ := by
          rw [Fin.le_def]; exact show j.1 ≤ i.1 - 1 by omega
        exact lt_of_le_of_lt (hr2_mono.monotone hj_le) (hinter.2.1 i.1 (by omega) i.2 hi_lt').1
      · have heven_prev : Even (m - 1) := by rw [Nat.even_iff]; omega
        have hlast := hinter.2.2 heven_prev hd1_pos hd_pos
        have hi_eq : i = ⟨(m - 1) / 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj_le : j ≤ ⟨(m - 1 - 1) / 2 - 1, by omega⟩ := by
          rw [Fin.le_def]; exact show j.1 ≤ (m - 1 - 1) / 2 - 1 by rw [hm11]; omega
        rw [hi_eq]
        exact lt_of_le_of_lt (hr2_mono.monotone hj_le) hlast
    · intro j hj
      have hi_lt : i.1 < (m - 2) / 2 := by have := j.2; omega
      have hi_lt' : i.1 < (m - 1 - 1) / 2 := by rw [hm11]; exact hi_lt
      have hj_ge : ⟨i.1, hi_lt⟩ ≤ j := by rw [Fin.le_def]; exact show i.1 ≤ j.1 by omega
      have hlt_base : r1 i < r2 ⟨i.1, hi_lt⟩ := by
        rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
        · have hi_eq : i = ⟨0, hd1_pos⟩ := Fin.ext hi0.symm
          have hidx0 : (⟨i.1, hi_lt⟩ : Fin ((m - 2) / 2)) = ⟨0, hd_pos⟩ := Fin.ext hi0.symm
          rw [hidx0, hi_eq]
          exact hinter.1 hd1_pos hd_pos
        · exact (hinter.2.1 i.1 hipos i.2 hi_lt').2
      exact lt_of_lt_of_le hlt_base (hr2_mono.monotone hj_ge)
  have hpow : (-1 : ℝ) ^ (i.1 + 1) * (-r1 i * (unifPoly γ (m - 2)).eval (r1 i)) =
      r1 i * ((-1 : ℝ) ^ i.1 * (unifPoly γ (m - 2)).eval (r1 i)) := by rw [pow_succ]; ring
  rw [hpow]
  exact mul_pos (hr1_pos i) hcut

private lemma exists_unifPoly_root_in_slot {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hm4 : 4 ≤ m)
    {r1 : Fin ((m - 1) / 2) → ℝ} (hr1_mono : StrictMono r1) (hr1_pos : ∀ i, 0 < r1 i)
    (hsign_r1 : ∀ i : Fin ((m - 1) / 2), 0 < (-1 : ℝ) ^ (i.1 + 1) * (unifPoly γ m).eval (r1 i))
    (i : Fin (m / 2)) :
    ∃ x : ℝ, (unifPoly γ m).eval x = 0 ∧
      (i.1 = 0 → 0 < x) ∧
      (∀ hi1 : 1 ≤ i.1, r1 ⟨i.1 - 1, by omega⟩ < x) ∧
      (∀ hid1 : i.1 < (m - 1) / 2, x < r1 ⟨i.1, hid1⟩) := by
  have hd1_pos : 0 < (m - 1) / 2 := by omega
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi1
  · have hzero_pos : 0 < (unifPoly γ m).eval 0 := by rw [obsp_eval_zero γ (by omega)]; positivity
    have hr1_0_neg : (unifPoly γ m).eval (r1 ⟨0, hd1_pos⟩) < 0 := by
      have h0 := hsign_r1 ⟨0, hd1_pos⟩
      norm_num at h0
      exact h0
    obtain ⟨x, hx_mem, hx_root⟩ := exists_root_Ioo_of_mul_neg (unifPoly γ m)
      (hr1_pos ⟨0, hd1_pos⟩) (mul_neg_of_pos_of_neg hzero_pos hr1_0_neg)
    refine ⟨x, hx_root, fun _ ↦ hx_mem.1, fun h1 ↦ by omega, fun hid1 ↦ ?_⟩
    have hidx0 : (⟨i.1, hid1⟩ : Fin ((m - 1) / 2)) = ⟨0, hd1_pos⟩ := Fin.ext hi0.symm
    rw [hidx0]
    exact hx_mem.2
  · by_cases hid1 : i.1 < (m - 1) / 2
    · have hlt_r : r1 ⟨i.1 - 1, by omega⟩ < r1 ⟨i.1, hid1⟩ :=
        hr1_mono (by rw [Fin.lt_def]; exact show i.1 - 1 < i.1 by omega)
      have hs1 := hsign_r1 ⟨i.1 - 1, by omega⟩
      have hs2 := hsign_r1 ⟨i.1, hid1⟩
      have hidx : (i.1 - 1) + 1 = i.1 := by omega
      rw [hidx] at hs1
      obtain ⟨x, hx_mem, hx_root⟩ := exists_root_Ioo_of_mul_neg (unifPoly γ m) hlt_r
        (mul_neg_of_alt_sign hs1 hs2)
      exact ⟨x, hx_root, fun h0 ↦ by omega, fun _ ↦ hx_mem.1, fun _ ↦ hx_mem.2⟩
    · have heven : Even m := by rw [Nat.even_iff]; have := i.2; omega
      have hdm : m / 2 = (m - 2) / 2 + 1 := by omega
      obtain ⟨M, hlt_M, hM_sign⟩ :=
        unifPoly_eval_large_sign hγ m (r1 ⟨(m - 1) / 2 - 1, by omega⟩)
      have hs_prev := hsign_r1 ⟨(m - 1) / 2 - 1, by omega⟩
      have hidx_pow : ((m - 1) / 2 - 1) + 1 = (m - 2) / 2 := by omega
      have hM_sign' : 0 < (-1 : ℝ) ^ ((m - 2) / 2 + 1) * (unifPoly γ m).eval M := by
        rw [← hdm]; exact hM_sign
      rw [hidx_pow] at hs_prev
      obtain ⟨x, hx_mem, hx_root⟩ := exists_root_Ioo_of_mul_neg (unifPoly γ m) hlt_M
        (mul_neg_of_alt_sign hs_prev hM_sign')
      refine ⟨x, hx_root, fun h0 ↦ by omega, fun _ ↦ ?_, fun hlt ↦ absurd hlt hid1⟩
      have hidx_eq : (⟨i.1 - 1, by omega⟩ : Fin ((m - 1) / 2)) =
          ⟨(m - 1) / 2 - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
      rw [hidx_eq]
      exact hx_mem.1

private lemma exists_unifPoly_roots_two {γ : ℝ} (hγ : 0 < γ) :
    ∃ r : Fin (2 / 2) → ℝ,
      StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, (unifPoly γ 2).eval (r i) = 0) ∧
      (unifPoly γ 2).roots = Multiset.ofList (List.ofFn r) ∧
      ∀ (_hm3 : 3 ≤ 2) (rPrev : Fin ((2 - 1) / 2) → ℝ),
        (unifPoly γ (2 - 1)).roots = Multiset.ofList (List.ofFn rPrev) →
        StrictMono rPrev → InterlacesUnifRoots 2 r rPrev := by
  refine ⟨fun _ ↦ γ ^ 2 / 2, fun i j hij ↦ by omega, fun _ ↦ by positivity,
    fun _ ↦ by rw [unifPoly_two]; simp, ?_, fun hm3 ↦ by omega⟩
  exact roots_eq_of_strictMono_roots (unifPoly_ne_zero hγ 2) (obsp_natDegree hγ 2)
    (fun _ ↦ γ ^ 2 / 2) (fun i j hij ↦ by omega) (fun _ ↦ by rw [unifPoly_two]; simp)

private lemma exists_unifPoly_roots_three {γ : ℝ} (hγ : 0 < γ) :
    ∃ r : Fin (3 / 2) → ℝ,
      StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, (unifPoly γ 3).eval (r i) = 0) ∧
      (unifPoly γ 3).roots = Multiset.ofList (List.ofFn r) ∧
      ∀ (_hm3 : 3 ≤ 3) (rPrev : Fin ((3 - 1) / 2) → ℝ),
        (unifPoly γ (3 - 1)).roots = Multiset.ofList (List.ofFn rPrev) →
        StrictMono rPrev → InterlacesUnifRoots 3 r rPrev := by
  have hroot3 : (unifPoly γ 3).eval (γ ^ 2 / 3) = 0 := by
    rw [unifPoly_three]; simp only [eval_sub, eval_mul, eval_C, eval_X]; ring
  refine ⟨fun _ ↦ γ ^ 2 / 3, fun i j hij ↦ by omega, fun _ ↦ by positivity,
    fun _ ↦ hroot3, ?_, ?_⟩
  · exact roots_eq_of_strictMono_roots (unifPoly_ne_zero hγ 3) (obsp_natDegree hγ 3)
      (fun _ ↦ γ ^ 2 / 3) (fun i j hij ↦ by omega) (fun _ ↦ hroot3)
  · intro _ rPrev hrootsPrev _
    refine ⟨?_, fun i hi1 hi_curr ↦ by omega, fun heven ↦ absurd heven (by decide)⟩
    intro _ hp0
    have hmem2 : rPrev ⟨0, hp0⟩ ∈ (unifPoly γ 2).roots := by rw [hrootsPrev]; simp
    have hev2 : (unifPoly γ 2).eval (rPrev ⟨0, hp0⟩) = 0 :=
      (Polynomial.mem_roots (unifPoly_ne_zero hγ 2)).mp hmem2
    rw [unifPoly_two] at hev2
    simp only [eval_sub, eval_C, eval_X, sub_eq_zero] at hev2
    rw [← hev2]
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    linarith

/-- Existence and strict interlacing of the $\lfloor m/2 \rfloor$ positive simple real roots
of $\mathbf{p}_m(\gamma; X)$ for all $m \ge 2$ and $\gamma > 0$. -/
theorem exists_unifPoly_interlacing_roots {γ : ℝ} (hγ : 0 < γ) :
    ∀ m : ℕ, 2 ≤ m →
      ∃ r : Fin (m / 2) → ℝ,
        StrictMono r ∧
        (∀ i, 0 < r i) ∧
        (∀ i, (unifPoly γ m).eval (r i) = 0) ∧
        (unifPoly γ m).roots = Multiset.ofList (List.ofFn r) ∧
        ∀ (_hm3 : 3 ≤ m) (rPrev : Fin ((m - 1) / 2) → ℝ),
          (unifPoly γ (m - 1)).roots = Multiset.ofList (List.ofFn rPrev) →
          StrictMono rPrev →
          InterlacesUnifRoots m r rPrev := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases eq_or_lt_of_le hm with rfl | hm3
    · exact exists_unifPoly_roots_two hγ
    · rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hm4
      · exact exists_unifPoly_roots_three hγ
      · obtain ⟨r1, hr1_mono, hr1_pos, hr1_root, hroots1, hinter1⟩ :=
          ih (m - 1) (by omega) (by omega)
        obtain ⟨r2, hr2_mono, _, _, hroots2, _⟩ := ih (m - 2) (by omega) (by omega)
        have hinter_prev := hinter1 (by omega) r2 hroots2 hr2_mono
        have hsign_r1 := unifPoly_sign_at_prev_roots hγ (by omega) hr1_pos hr1_root
          hr2_mono hroots2 hinter_prev
        have hex_slot := exists_unifPoly_root_in_slot hγ (by omega) hr1_mono hr1_pos hsign_r1
        let r : Fin (m / 2) → ℝ := fun i ↦ Classical.choose (hex_slot i)
        have hr_spec := fun i ↦ Classical.choose_spec (hex_slot i)
        have hr_mono : StrictMono r := by
          intro i j hij
          rw [Fin.lt_def] at hij
          have hid1 : i.1 < (m - 1) / 2 := by have := j.2; omega
          have h1 : r i < r1 ⟨i.1, hid1⟩ := (hr_spec i).2.2.2 hid1
          have h2 : r1 ⟨i.1, hid1⟩ ≤ r1 ⟨j.1 - 1, by omega⟩ :=
            hr1_mono.monotone (by rw [Fin.le_def]; exact show i.1 ≤ j.1 - 1 by omega)
          have h3 : r1 ⟨j.1 - 1, by omega⟩ < r j := (hr_spec j).2.2.1 (by omega)
          linarith
        have hr_pos : ∀ i : Fin (m / 2), 0 < r i := by
          intro i
          rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hipos
          · exact (hr_spec i).2.1 hi0.symm
          · exact lt_trans (hr1_pos ⟨i.1 - 1, by omega⟩) ((hr_spec i).2.2.1 hipos)
        have hr_root : ∀ i : Fin (m / 2), (unifPoly γ m).eval (r i) = 0 := fun i ↦ (hr_spec i).1
        have hroots_m : (unifPoly γ m).roots = Multiset.ofList (List.ofFn r) :=
          roots_eq_of_strictMono_roots (unifPoly_ne_zero hγ m) (obsp_natDegree hγ m)
            r hr_mono hr_root
        refine ⟨r, hr_mono, hr_pos, hr_root, hroots_m, ?_⟩
        intro _ rPrev hrootsPrev hrPrev_mono
        have hrPrev_eq : rPrev = r1 :=
          eq_of_strictMono_ofFn_eq hrPrev_mono hr1_mono (hrootsPrev.symm.trans hroots1)
        subst hrPrev_eq
        refine ⟨fun h0 hp0 ↦ (hr_spec ⟨0, h0⟩).2.2.2 hp0,
          fun i hi1 hi_curr hi_prev ↦
            ⟨(hr_spec ⟨i, hi_curr⟩).2.2.1 hi1, (hr_spec ⟨i, hi_curr⟩).2.2.2 hi_prev⟩,
          fun heven _ _ ↦ ?_⟩
        have hidx : (⟨m / 2 - 1, by omega⟩ : Fin (m / 2)).1 - 1 = (m - 1) / 2 - 1 := by
          obtain ⟨k, rfl⟩ := heven; dsimp; omega
        have hfin : (⟨(⟨m / 2 - 1, by omega⟩ : Fin (m / 2)).1 - 1, by omega⟩ :
            Fin ((m - 1) / 2)) = ⟨(m - 1) / 2 - 1, by omega⟩ := Fin.ext hidx
        have hlast := (hr_spec ⟨m / 2 - 1, by omega⟩).2.2.1 (by dsimp; omega)
        rwa [hfin] at hlast

/-- Chosen $k$-th positive root $\beta_{m, k}$ of $\mathbf{p}_m(\gamma; X)$ for $m \ge 2$ and
$k < \lfloor m / 2 \rfloor$. -/
def unifRoot {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) : Fin (m / 2) → ℝ :=
  Classical.choose (exists_unifPoly_interlacing_roots hγ m hm)

/-- Characterization of the univariate polynomials $\mathbf{p}_m$: for $\gamma > 0$ and $m \ge 2$,
$\mathbf{p}_m$ has $\lfloor m/2 \rfloor$ distinct simple positive roots
$0 < \beta_{m,1} < \dots < \beta_{m,\lfloor m/2 \rfloor}$ that strictly interlace the roots of
$\mathbf{p}_{m-1}$ for all $m \ge 3$. -/
theorem prop_characterizing_univariate_polynomials {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) :
    StrictMono (unifRoot hγ m hm) ∧
    (∀ i, 0 < unifRoot hγ m hm i) ∧
    (∀ i, (unifPoly γ m).eval (unifRoot hγ m hm i) = 0) ∧
    (∀ i, (unifPoly γ m).rootMultiplicity (unifRoot hγ m hm i) = 1) ∧
    (unifPoly γ m).Splits ∧
    (∀ (hm3 : 3 ≤ m), InterlacesUnifRoots m (unifRoot hγ m hm)
      (unifRoot hγ (m - 1) (by omega))) := by
  obtain ⟨hmono, hpos, hroot, hroots, hinter⟩ :=
    Classical.choose_spec (exists_unifPoly_interlacing_roots hγ m hm)
  have hmult : ∀ i, (unifPoly γ m).rootMultiplicity (unifRoot hγ m hm i) = 1 := by
    intro i
    rw [← Polynomial.count_roots, hroots]
    refine Multiset.count_eq_one_of_mem
      (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hmono.injective)) ?_
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hsplits : (unifPoly γ m).Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, obsp_natDegree hγ m]
    simp
  refine ⟨hmono, hpos, hroot, hmult, hsplits, ?_⟩
  intro hm3
  obtain ⟨hmono', _, _, hroots', _⟩ :=
    Classical.choose_spec (exists_unifPoly_interlacing_roots hγ (m - 1) (by omega))
  exact hinter hm3 (unifRoot hγ (m - 1) (by omega)) hroots' hmono'

/-- The chosen roots `unifRoot hγ m hm` are strictly increasing for $\gamma > 0$ and
$m \ge 2$. -/
theorem unifRoot_strictMono {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) :
    StrictMono (unifRoot hγ m hm) :=
  (prop_characterizing_univariate_polynomials hγ m hm).1

/-- Every chosen root `unifRoot hγ m hm i` is strictly positive for $\gamma > 0$ and
$m \ge 2$. -/
theorem unifRoot_pos {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) (i : Fin (m / 2)) :
    0 < unifRoot hγ m hm i :=
  (prop_characterizing_univariate_polynomials hγ m hm).2.1 i

/-- Each `unifRoot hγ m hm i` is a root of $\mathbf{p}_m(\gamma; X)$ for $\gamma > 0$ and
$m \ge 2$. -/
theorem unifRoot_eval {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) (i : Fin (m / 2)) :
    (unifPoly γ m).eval (unifRoot hγ m hm i) = 0 :=
  (prop_characterizing_univariate_polynomials hγ m hm).2.2.1 i

/-- Each `unifRoot hγ m hm i` is a simple root of $\mathbf{p}_m(\gamma; X)$ for $\gamma > 0$
and $m \ge 2$. -/
theorem unifRoot_rootMultiplicity {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) (i : Fin (m / 2)) :
    (unifPoly γ m).rootMultiplicity (unifRoot hγ m hm i) = 1 :=
  (prop_characterizing_univariate_polynomials hγ m hm).2.2.2.1 i

/-- For $\gamma > 0$ and $m \ge 2$, $\mathbf{p}_m(\gamma; X)$ splits over $\mathbb{R}$. -/
theorem unifPoly_splits {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) :
    (unifPoly γ m).Splits :=
  (prop_characterizing_univariate_polynomials hγ m hm).2.2.2.2.1

/-- The roots multiset of $\mathbf{p}_m(\gamma; X)$ equals the list of its chosen roots
`unifRoot hγ m hm` for $\gamma > 0$ and $m \ge 2$. -/
theorem unifPoly_roots {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm : 2 ≤ m) :
    (unifPoly γ m).roots = Multiset.ofList (List.ofFn (unifRoot hγ m hm)) :=
  (Classical.choose_spec (exists_unifPoly_interlacing_roots hγ m hm)).2.2.2.1

/-- For $\gamma > 0$ and $m \ge 3$, the chosen roots of $\mathbf{p}_m(\gamma; X)$ strictly
interlace those of $\mathbf{p}_{m-1}(\gamma; X)$. -/
theorem unifRoot_interlaces {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (hm3 : 3 ≤ m) :
    InterlacesUnifRoots m (unifRoot hγ m (by omega)) (unifRoot hγ (m - 1) (by omega)) :=
  (prop_characterizing_univariate_polynomials hγ m (by omega)).2.2.2.2.2 hm3

end Papers.arxiv_2310_09397
