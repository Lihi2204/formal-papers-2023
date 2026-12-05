module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.Defs
public import Mathlib.NumberTheory.Divisors

import PaperLib.NumberTheory.Analytic.LargeSieve.MontgomeryVaughan
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserRobin
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting

/-!
# Sárközy's Lower Bound and Divisor-Constrained Square Covering (`arXiv:2302.00408`)

This module formalizes Section 1 and Subsection 1.1 of Norbert Hegyvári,
*Covering shrinking polynomials by quasi progressions* (`arXiv:2302.00408`,
`main.tex`), establishing the piecewise length-$2$ arithmetic
progression cover of $\mathcal{Q}_N$, the divisor-constrained upper bound on squares in an
arithmetic progression, the divisor-constrained lower bound on covering cost, and Sárközy's
unconditional $\frac{1}{700}\frac{N}{\log^2 N}$ lower bound on $F(\mathcal{Q}_N)$.

## Main declarations

- `isSquareArithProgCover_piecewise`, `erdosSquareCoverCost_le_two_mul`: piecewise
  length-$2$ arithmetic progression cover of $\mathcal{Q}_N$ with cost at most $2N$.
- `card_squaresUpTo_inter_arithProg_le_of_divisors`,
  `card_squaresUpTo_inter_arithProg_le_of_divisors_log`: upper bounds on the number of
  squares in $\mathcal{Q}_N$ hit by a $k$-term arithmetic progression $\{m j + r\}_{j=1}^k$ in
  terms of an upper bound $K$ on $\tau(m)$.
- `erdosSquareCover_cost_ge_of_divisor_bound`, `erdosSquareCover_cost_ge_sup_divisor`:
  lower bound $\frac{N}{4 K \log N} \le T \sum_{i=1}^T k_i$ for any cover whose moduli satisfy
  $\tau(m_i) \le K$.
- `exists_erdosSquareCoverCost_gt_sarkozy`: Sárközy's theorem, giving $N_0 \in \mathbb{N}$
  such that $\frac{1}{700}\frac{N}{\log^2 N} < F(\mathcal{Q}_N)$ for all $N > N_0$.

## Source correspondence

- `main.tex` Section 1 (line 105):
  `isSquareArithProgCover_piecewise`, `erdosSquareCoverCost_le_two_mul`.
- `main.tex` Section 1 (lines 108–113):
  `exists_erdosSquareCoverCost_gt_sarkozy`.
- `main.tex` Subsection 1.1 (lines 130–158):
  `card_squaresUpTo_inter_arithProg_le_of_divisors`,
  `card_squaresUpTo_inter_arithProg_le_of_divisors_log`.
- `main.tex` Subsection 1.1 (lines 126–128, 159–167):
  `erdosSquareCover_cost_ge_of_divisor_bound`, `erdosSquareCover_cost_ge_sup_divisor`.

## Formalization Notes

- In `main.tex` (lines 138–158), the proof bounds $|J|$ by
  $|J_1| + |J_2|$ (omitting the $+1$ from the last index since $t$ elements have $t - 1$
  consecutive gaps), writes $\sum_{x \le L} \tau(x) \le L \log L$ (which omits the $+1$ in the
  harmonic bound $\sum_{x \le L} \tau(x) \le L(\log L + 1)$), and bounds pairs $(x, y)$ with
  $(x - y)(x + y) = d m$ by $\tau(d m)$ instead of $\tau(d m)/2$ from $x - y < x + y$. Accounting
  for $|J| = 1 + |J_1| + |J_2|$, using $\tau(d m)/2$ and $\sum_{x \le M} \tau(x) \le M(\log M + 1)$,
  and checking small $k$ directly yields the stronger constant $149/100 < 2$ and proves the
  divisor-constrained lower bound unconditionally for all $N \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408


/-! ### Piecewise Length-2 Cover of Squares -/

/-- For $N \ge 2$, the $\lfloor\sqrt{N}\rfloor$ progressions of length $2$ given by $\{q, q+1\}$ for
squares $q < N$ and $\{N - 1, N\}$ when $q = N$ cover $\mathcal{Q}_N$ inside $\{1, \dots, N\}$. -/
theorem isSquareArithProgCover_piecewise {N : ℕ} (hN : 2 ≤ N) :
    IsSquareArithProgCover N N.sqrt (fun _ ↦ 1) (fun _ ↦ 2)
      (fun i ↦ if (i.1 + 1) ^ 2 < N then (((i.1 + 1) ^ 2 : ℕ) : ℤ) - 1 else (N : ℤ) - 2) := by
  rw [isSquareArithProgCover_iff]
  refine ⟨Nat.le_sqrt'.mpr (by omega), fun _ ↦ le_rfl, fun _ ↦ by decide, ?_, ?_⟩
  · intro i x hx
    rw [mem_arithProg] at hx
    rcases hx with ⟨j, hj1, hj2, rfl⟩
    let q : ℕ := (i.1 + 1) ^ 2
    have hq_le : q ≤ N := Nat.le_sqrt'.mp i.isLt
    have hq_ge : 1 ≤ q := Nat.one_le_pow 2 _ (by omega)
    change _ ∈ Finset.Icc (1 : ℤ) N
    split_ifs with hlt
    · have hq_lt : q < N := hlt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro q hq
    rw [mem_squaresUpTo] at hq
    rcases hq with ⟨n, hn1, hn_le, rfl⟩
    refine ⟨⟨n - 1, by omega⟩, mem_arithProg.mpr ?_⟩
    have hn_eq : (n - 1) + 1 = n := by omega
    have hq_le : n ^ 2 ≤ N := Nat.le_sqrt'.mp hn_le
    dsimp only
    rw [hn_eq]
    split_ifs with hlt
    · exact ⟨1, le_rfl, by decide, by ring⟩
    · have hq_eq : n ^ 2 = N := by omega
      exact ⟨2, by decide, by decide, by rw [hq_eq]; ring⟩

/-- Covering $\mathcal{Q}_N$ by $\lfloor\sqrt{N}\rfloor$ length-$2$ arithmetic progressions
gives $F(\mathcal{Q}_N) \le 2N$ for all $N \in \mathbb{N}$. -/
theorem erdosSquareCoverCost_le_two_mul (N : ℕ) : erdosSquareCoverCost N ≤ 2 * N := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · interval_cases N
    · exact (erdosSquareCoverCost_le_self 0).trans (by omega)
    · have hle := erdosSquareCoverCost_le_of_cover (isSquareArithProgCover_interval le_rfl)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at hle
      exact hle.trans (by omega)
  · have hle := erdosSquareCoverCost_le_of_cover (isSquareArithProgCover_piecewise hN2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hsq : N.sqrt * (N.sqrt * 2) ≤ 2 * N := by
      rw [show N.sqrt * (N.sqrt * 2) = 2 * (N.sqrt * N.sqrt) by ring]
      exact Nat.mul_le_mul_left 2 (Nat.sqrt_le N)
    exact hle.trans hsq

/-! ### Divisor-Constrained Bounds on Squares in an Arithmetic Progression -/

private def squareIndices (N m : ℕ) (r : ℤ) (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun j : ℕ ↦ ∃ q ∈ squaresUpTo N, (q : ℤ) = (m : ℤ) * j + r)

private lemma mem_squareIndices {N m : ℕ} {r : ℤ} {k j : ℕ} :
    j ∈ squareIndices N m r k ↔
      1 ≤ j ∧ j ≤ k ∧ ∃ q ∈ squaresUpTo N, (q : ℤ) = (m : ℤ) * j + r := by
  simp [squareIndices, and_assoc]

private lemma card_squareIndices_le (N m : ℕ) (r : ℤ) (k : ℕ) :
    (squareIndices N m r k).card ≤ k :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

private lemma card_squaresInterArithProg_eq_card_squareIndices (N m k : ℕ) (r : ℤ) (hm : 1 ≤ m) :
    ((arithProg m r k).filter (fun z ↦ ∃ q ∈ squaresUpTo N, (q : ℤ) = z)).card =
      (squareIndices N m r k).card := by
  have hm0 : (m : ℤ) ≠ 0 := by omega
  refine Finset.card_bij (fun z _ ↦ ((z - r) / (m : ℤ)).toNat) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter, mem_arithProg] at hz
    rcases hz with ⟨⟨j, hj1, hjk, rfl⟩, hsq⟩
    have hdiv : (((m : ℤ) * j + r - r) / (m : ℤ)).toNat = j.toNat := by
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left j hm0]
    have hj_nat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    rw [mem_squareIndices, hdiv]
    exact ⟨by omega, by omega, by simpa [hj_nat] using hsq⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_filter, mem_arithProg] at hz₁ hz₂
    rcases hz₁ with ⟨⟨j₁, hj₁1, _, rfl⟩, _⟩
    rcases hz₂ with ⟨⟨j₂, hj₂1, _, rfl⟩, _⟩
    rw [add_sub_cancel_right, Int.mul_ediv_cancel_left j₁ hm0,
      add_sub_cancel_right, Int.mul_ediv_cancel_left j₂ hm0] at heq
    have hjeq : j₁ = j₂ := by omega
    subst hjeq
    rfl
  · intro j hj
    rw [mem_squareIndices] at hj
    rcases hj with ⟨hj1, hjk, hsq⟩
    refine ⟨(m : ℤ) * j + r, Finset.mem_filter.mpr ⟨mem_arithProg.mpr
      ⟨j, by exact_mod_cast hj1, by exact_mod_cast hjk, rfl⟩, hsq⟩, ?_⟩
    rw [add_sub_cancel_right, Int.mul_ediv_cancel_left (j : ℤ) hm0, Int.toNat_natCast]

private lemma sqrt_le_sum_card_squareIndices {N T : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ}
    (hcov : IsSquareArithProgCover N T m k r) :
    N.sqrt ≤ ∑ i : Fin T, (squareIndices N (m i) (r i) (k i)).card := by
  rw [isSquareArithProgCover_iff] at hcov
  have hsub : squaresUpTo N ⊆
      Finset.univ.biUnion (fun i : Fin T ↦ (squareIndices N (m i) (r i) (k i)).image
        (fun j : ℕ ↦ ((m i : ℤ) * j + r i).toNat)) := by
    intro q hq
    obtain ⟨i, hi⟩ := hcov.2.2.2.2 q hq
    rw [mem_arithProg] at hi
    rcases hi with ⟨j, hj1, hjk, hq_eq⟩
    have hj_nat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
      ⟨j.toNat, mem_squareIndices.mpr ⟨by omega, by omega, q, hq, by rw [hj_nat, hq_eq]⟩, ?_⟩⟩
    rw [hj_nat, hq_eq, Int.toNat_natCast]
  calc
    N.sqrt = (squaresUpTo N).card := (card_squaresUpTo N).symm
    _ ≤ (Finset.univ.biUnion (fun i : Fin T ↦ (squareIndices N (m i) (r i) (k i)).image
          (fun j : ℕ ↦ ((m i : ℤ) * j + r i).toNat))).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin T, ((squareIndices N (m i) (r i) (k i)).image
          (fun j : ℕ ↦ ((m i : ℤ) * j + r i).toNat)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin T, (squareIndices N (m i) (r i) (k i)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le

private lemma card_divisorsAntidiagonal_filter_lt_mul_two_le (n : ℕ) :
    2 * (n.divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card ≤ n.divisors.card := by
  let A := n.divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let B := n.divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB ↦ by
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    omega
  have hcard_eq : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hp.1, hp.2⟩
    · rw [Finset.mem_filter] at hp ⊢
      exact ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hp.1, hp.2⟩
  calc
    2 * A.card = A.card + B.card := by rw [hcard_eq, two_mul]
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ n.divisorsAntidiagonal.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
    _ = n.divisors.card := by rw [← Nat.map_div_right_divisors, Finset.card_map]

private lemma sum_Icc_card_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hid : ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ∑ _a ∈ d.divisors, (1 : ℝ) := by simp
  rw [hid, Nat.sum_Icc_sum_divisors M (fun _ _ ↦ (1 : ℝ))]
  calc
    ∑ a ∈ Finset.Icc 1 M, ∑ _q ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self M a
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hM) (Nat.cast_nonneg M)

private lemma diff_sq_factor_pair {x y u m : ℕ} (hy1 : 1 ≤ y) (hu1 : 1 ≤ u) (hm1 : 1 ≤ m)
    (hdiff : (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = (u : ℤ) * m) :
    y < x ∧ (x - y, x + y) ∈ (u * m).divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.1 < p.2) := by
  have hum_pos : (0 : ℤ) < (u : ℤ) * m := by positivity
  have hlt_sq : y ^ 2 < x ^ 2 := by
    have : (y : ℤ) ^ 2 < (x : ℤ) ^ 2 := by linarith
    exact_mod_cast this
  have hyx : y < x := by
    by_contra h
    exact hlt_sq.not_ge (Nat.pow_le_pow_left (not_lt.mp h) 2)
  have hmul : (x - y) * (x + y) = u * m := by
    have hmulZ : ((x - y : ℕ) : ℤ) * ((x + y : ℕ) : ℤ) = ((u * m : ℕ) : ℤ) := by
      rw [Nat.cast_sub hyx.le, Nat.cast_add, Nat.cast_mul]
      linarith
    exact_mod_cast hmulZ
  rw [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  exact ⟨hyx, ⟨hmul, Nat.mul_ne_zero (by omega) (by omega)⟩, by omega⟩

private lemma sum_card_squareIndices_diff_le {N m k : ℕ} {r : ℤ}
    (ht2 : 2 ≤ (squareIndices N m r k).card) :
    let j := (squareIndices N m r k).orderEmbOfFin rfl
    ∑ s : Fin ((squareIndices N m r k).card - 1),
      (j ⟨s.1 + 1, by omega⟩ - j ⟨s.1, by omega⟩) ≤ k - 1 := by
  intro j
  let t := (squareIndices N m r k).card
  let g : ℕ → ℤ := fun s ↦ (j ⟨min s (t - 1), by omega⟩ : ℤ)
  have htele := Finset.sum_range_sub g (t - 1)
  have hterm : ∑ s ∈ Finset.range (t - 1), (g (s + 1) - g s) =
      ∑ s : Fin (t - 1), ((j ⟨s.1 + 1, by omega⟩ - j ⟨s.1, by omega⟩ : ℕ) : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs1 : min (s.1 + 1) (t - 1) = s.1 + 1 := min_eq_left (by omega)
    have hs0 : min s.1 (t - 1) = s.1 := min_eq_left (by omega)
    have hle : j ⟨s.1, by omega⟩ ≤ j ⟨s.1 + 1, by omega⟩ :=
      (j.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.1))).le
    dsimp [g]
    simp only [hs1, hs0]
    exact (Int.ofNat_sub hle).symm
  rw [hterm] at htele
  have h0_mem : j ⟨0, by omega⟩ ∈ squareIndices N m r k :=
    (squareIndices N m r k).orderEmbOfFin_mem rfl ⟨0, by omega⟩
  have ht_mem : j ⟨t - 1, by omega⟩ ∈ squareIndices N m r k :=
    (squareIndices N m r k).orderEmbOfFin_mem rfl ⟨t - 1, by omega⟩
  have h0_ge : 1 ≤ j ⟨0, by omega⟩ := (mem_squareIndices.mp h0_mem).1
  have ht_le : j ⟨t - 1, by omega⟩ ≤ k := (mem_squareIndices.mp ht_mem).2.1
  have hg0 : g 0 = (j ⟨0, by omega⟩ : ℤ) := by dsimp [g]; simp
  have hgt : g (t - 1) = (j ⟨t - 1, by omega⟩ : ℤ) := by dsimp [g]; simp
  have hcast :
      (∑ s : Fin (t - 1), ((j ⟨s.1 + 1, by omega⟩ - j ⟨s.1, by omega⟩ : ℕ) : ℤ)) ≤
        ((k - 1 : ℕ) : ℤ) := by
    rw [htele, hgt, hg0]
    omega
  exact_mod_cast hcast

private lemma card_squareIndices_cutoff_bound {N m k K : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hK : m.divisors.card ≤ K) (ht2 : 2 ≤ (squareIndices N m r k).card) (M : ℕ) :
    ∃ a b : ℕ, (squareIndices N m r k).card = 1 + a + b ∧
      a * (M + 1) ≤ k - 1 ∧ 2 * b ≤ K * ∑ d ∈ Finset.Icc 1 M, d.divisors.card := by
  let J := squareIndices N m r k
  let t := J.card
  let j : Fin t ↪o ℕ := J.orderEmbOfFin rfl
  let j0 : Fin (t - 1) → ℕ := fun s ↦ j ⟨s.1, by omega⟩
  let j1 : Fin (t - 1) → ℕ := fun s ↦ j ⟨s.1 + 1, by omega⟩
  let d : Fin (t - 1) → ℕ := fun s ↦ j1 s - j0 s
  have hj_mem : ∀ idx : Fin t, j idx ∈ J := fun idx ↦ J.orderEmbOfFin_mem rfl idx
  have hj_lt : ∀ s : Fin (t - 1), j0 s < j1 s := fun s ↦
    j.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s.1))
  have hd_pos : ∀ s : Fin (t - 1), 1 ≤ d s := fun s ↦ by
    have := hj_lt s; dsimp [d]; omega
  let I1 := Finset.univ.filter (fun s : Fin (t - 1) ↦ M + 1 ≤ d s)
  let I2 := Finset.univ.filter (fun s : Fin (t - 1) ↦ d s ≤ M)
  have hpart : I1.card + I2.card = t - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (t - 1))))
      (p := fun s ↦ M + 1 ≤ d s)
    have hI2 : (Finset.univ.filter (fun s : Fin (t - 1) ↦ ¬ M + 1 ≤ d s)) = I2 := by
      ext s; simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_succ_iff]
    rw [hI2, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hI1_bound : I1.card * (M + 1) ≤ k - 1 := calc
    I1.card * (M + 1) = ∑ _s ∈ I1, (M + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ I1, d s := Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.mp hs).2
    _ ≤ ∑ s : Fin (t - 1), d s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    _ ≤ k - 1 := sum_card_squareIndices_diff_le ht2
  have hI2_split : I2.card =
      ∑ u ∈ Finset.Icc 1 M, (I2.filter (fun s : Fin (t - 1) ↦ d s = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [I2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ,
        true_and]
      exact ⟨fun hs ↦ ⟨d s, ⟨hd_pos s, hs⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ ↦ hs⟩
    · intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun s hs1 hs2 ↦ huv ?_
      exact (Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2
  have hI2_bound : 2 * I2.card ≤ K * ∑ u ∈ Finset.Icc 1 M, u.divisors.card := by
    rw [hI2_split, Finset.mul_sum]
    calc
      ∑ u ∈ Finset.Icc 1 M, 2 * (I2.filter (fun s ↦ d s = u)).card
        ≤ ∑ u ∈ Finset.Icc 1 M, (u * m).divisors.card := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          let xOf : Fin (t - 1) → ℕ := fun s ↦ ((m : ℤ) * j1 s + r).toNat.sqrt
          let yOf : Fin (t - 1) → ℕ := fun s ↦ ((m : ℤ) * j0 s + r).toNat.sqrt
          have hxy : ∀ s ∈ I2.filter (fun s : Fin (t - 1) ↦ d s = u), yOf s < xOf s ∧
              (xOf s - yOf s, xOf s + yOf s) ∈
                (u * m).divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.1 < p.2) := by
            intro s hs
            have hdu : d s = u := (Finset.mem_filter.mp hs).2
            obtain ⟨_, _, q0, hq0, hq0_eq⟩ := mem_squareIndices.mp (hj_mem ⟨s.1, by omega⟩)
            obtain ⟨_, _, q1, hq1, hq1_eq⟩ := mem_squareIndices.mp (hj_mem ⟨s.1 + 1, by omega⟩)
            obtain ⟨y, hy1, _, rfl⟩ := mem_squaresUpTo.mp hq0
            obtain ⟨x, _, _, rfl⟩ := mem_squaresUpTo.mp hq1
            have hy_eq : yOf s = y := by
              dsimp [yOf, j0]; rw [← hq0_eq, Int.toNat_natCast, Nat.sqrt_eq']
            have hx_eq : xOf s = x := by
              dsimp [xOf, j1]; rw [← hq1_eq, Int.toNat_natCast, Nat.sqrt_eq']
            have hdiffZ : (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = (u : ℤ) * m := by
              have hj_diff : (j1 s : ℤ) - (j0 s : ℤ) = (u : ℤ) := by
                have := (hj_lt s).le; dsimp [d] at hdu; omega
              calc
                (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = ((m : ℤ) * j1 s + r) - ((m : ℤ) * j0 s + r) := by
                  rw [← hq1_eq, ← hq0_eq]; push_cast; ring
                _ = ((j1 s : ℤ) - (j0 s : ℤ)) * m := by ring
                _ = (u : ℤ) * m := by rw [hj_diff]
            rw [hy_eq, hx_eq]
            exact diff_sq_factor_pair hy1 hu1 hm hdiffZ
          have hFu_le : (I2.filter (fun s : Fin (t - 1) ↦ d s = u)).card ≤
              ((u * m).divisorsAntidiagonal.filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card := by
            refine Finset.card_le_card_of_injOn (fun s ↦ (xOf s - yOf s, xOf s + yOf s))
              (fun s hs ↦ (hxy s hs).2) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
            obtain ⟨hyx₁, _⟩ := hxy s₁ (Finset.mem_coe.mp hs₁)
            obtain ⟨hyx₂, _⟩ := hxy s₂ (Finset.mem_coe.mp hs₂)
            have heq1 : xOf s₁ - yOf s₁ = xOf s₂ - yOf s₂ := congrArg Prod.fst heq
            have heq2 : xOf s₁ + yOf s₁ = xOf s₂ + yOf s₂ := congrArg Prod.snd heq
            have hy_eq : yOf s₁ = yOf s₂ := by omega
            obtain ⟨_, _, q0₁, hq0₁, hq0₁_eq⟩ := mem_squareIndices.mp (hj_mem ⟨s₁.1, by omega⟩)
            obtain ⟨_, _, q0₂, hq0₂, hq0₂_eq⟩ := mem_squareIndices.mp (hj_mem ⟨s₂.1, by omega⟩)
            obtain ⟨y₁, _, _, rfl⟩ := mem_squaresUpTo.mp hq0₁
            obtain ⟨y₂, _, _, rfl⟩ := mem_squaresUpTo.mp hq0₂
            have hy₁' : yOf s₁ = y₁ := by
              dsimp [yOf, j0]; rw [← hq0₁_eq, Int.toNat_natCast, Nat.sqrt_eq']
            have hy₂' : yOf s₂ = y₂ := by
              dsimp [yOf, j0]; rw [← hq0₂_eq, Int.toNat_natCast, Nat.sqrt_eq']
            have hq_eq : ((y₁ : ℤ) ^ 2) = ((y₂ : ℤ) ^ 2) := by
              have : y₁ = y₂ := hy₁'.symm.trans (hy_eq.trans hy₂')
              rw [this]
            have hj0_eq : (j0 s₁ : ℤ) = (j0 s₂ : ℤ) := by
              have hm0 : (m : ℤ) ≠ 0 := by omega
              have hq1' : ((y₁ : ℤ) ^ 2) = (m : ℤ) * j0 s₁ + r := by exact_mod_cast hq0₁_eq
              have hq2' : ((y₂ : ℤ) ^ 2) = (m : ℤ) * j0 s₂ + r := by exact_mod_cast hq0₂_eq
              exact mul_left_cancel₀ hm0 (add_right_cancel (hq1'.symm.trans (hq_eq.trans hq2')))
            exact Fin.ext (Fin.mk.inj (j.injective (by exact_mod_cast hj0_eq)))
          exact (Nat.mul_le_mul_left 2 hFu_le).trans
            (card_divisorsAntidiagonal_filter_lt_mul_two_le (u * m))
      _ ≤ ∑ u ∈ Finset.Icc 1 M, u.divisors.card * m.divisors.card :=
          Finset.sum_le_sum fun u _ ↦ Nat.card_divisors_mul_le u m
      _ ≤ ∑ u ∈ Finset.Icc 1 M, u.divisors.card * K :=
          Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ hK
      _ = K * ∑ u ∈ Finset.Icc 1 M, u.divisors.card := by rw [← Finset.sum_mul, mul_comm]
  have hcard : J.card = 1 + I1.card + I2.card := by
    dsimp [J, t] at hpart ht2 ⊢
    omega
  exact ⟨I1.card, I2.card, hcard, hI1_bound, hI2_bound⟩

private lemma le_149_of_sq_le {J : Finset ℕ} {K k : ℕ} {C : ℝ} (hJC : (J.card : ℝ) ≤ C)
    (hCsq : C ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) * ((k : ℝ) * Real.log (k : ℝ))) :
    (J.card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  have hk_nn : 0 ≤ (k : ℝ) * Real.log (k : ℝ) :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
  have hsq : C ^ 2 ≤
      ((149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) ^ 2 := by
    refine hCsq.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), Real.sq_sqrt hk_nn]
  exact hJC.trans ((Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity)))

private lemma card_squareIndices_le_149_of_large {N m k K : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hk : 16 ≤ k) (hK : m.divisors.card ≤ K) :
    ((squareIndices N m r k).card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  let J := squareIndices N m r k
  have hK1 : 1 ≤ K := (Nat.succ_le_of_lt (Finset.card_pos.mpr
    (Nat.nonempty_divisors.mpr (by omega)))).trans hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog16 : (4 : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
    calc
      (4 : ℝ) * Real.log 2 = Real.log ((16 : ℕ) : ℝ) := by
        rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hkR
  have hlogk_gt : (2772 / 1000 : ℝ) < Real.log (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  rcases lt_or_ge J.card 2 with ht2 | ht2
  · refine le_149_of_sq_le (C := 1) (by exact_mod_cast Nat.le_of_lt_succ ht2) ?_
    calc
      (1 : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 1 * (16 * (2772 / 1000)) := by norm_num
      _ ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by gcongr
  · let L : ℝ := Real.sqrt (2 * (k : ℝ) / ((K : ℝ) * Real.log (k : ℝ)))
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    have hL_sq : L ^ 2 = 2 * (k : ℝ) / ((K : ℝ) * Real.log (k : ℝ)) := Real.sq_sqrt (by positivity)
    by_cases hL1 : L < 1
    · have hL_sq_lt : 2 * (k : ℝ) / ((K : ℝ) * Real.log (k : ℝ)) < 1 := by
        rw [← hL_sq]; exact (pow_lt_one₀ hL_pos.le hL1 (by decide))
      have h2k_lt : 2 * (k : ℝ) < (K : ℝ) * Real.log (k : ℝ) :=
        (div_lt_one (by positivity)).mp hL_sq_lt
      have hsq_lt : (k : ℝ) ^ 2 < (1 / 2 : ℝ) * (K : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by
        have hm := mul_lt_mul_of_pos_right h2k_lt (by positivity : (0 : ℝ) < k)
        linarith
      refine le_149_of_sq_le (C := k) (by exact_mod_cast card_squareIndices_le N m r k) ?_
      have hcoeff : (1 / 2 : ℝ) * (K : ℝ) ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg K)
      exact hsq_lt.le.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    · have hL_ge1 : 1 ≤ L := le_of_not_gt hL1
      let M : ℕ := ⌊L⌋₊
      have hM1 : 1 ≤ M := Nat.floor_pos.mpr hL_ge1
      have hM_le : (M : ℝ) ≤ L := Nat.floor_le hL_pos.le
      have hL_lt_M1 : L < (M : ℝ) + 1 := Nat.lt_floor_add_one L
      obtain ⟨a, b, hcard_eq, ha_le, hb_le⟩ := card_squareIndices_cutoff_bound hm hK ht2 M
      have haR : (a : ℝ) ≤ (k : ℝ) / L := by
        have haM : (a : ℝ) * ((M : ℝ) + 1) ≤ (k : ℝ) := by
          exact_mod_cast ha_le.trans (Nat.sub_le k 1)
        exact ((le_div_iff₀ (by positivity)).mpr haM).trans
          (div_le_div_of_nonneg_left (by positivity) hL_pos hL_lt_M1.le)
      have hbR : (b : ℝ) ≤ (1 / 2 : ℝ) * (K : ℝ) * (L * (Real.log L + 1)) := by
        have hb1 : (2 : ℝ) * b ≤ (K : ℝ) * ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) := by
          exact_mod_cast hb_le
        have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
        have hlog_pos : 0 ≤ Real.log (M : ℝ) + 1 :=
          add_nonneg (Real.log_natCast_nonneg M) zero_le_one
        have hlog_M_L : Real.log (M : ℝ) + 1 ≤ Real.log L + 1 :=
          by linarith [Real.log_le_log hMpos hM_le]
        have hb2 : ∑ d ∈ Finset.Icc 1 M, (d.divisors.card : ℝ) ≤ L * (Real.log L + 1) :=
          (sum_Icc_card_divisors_le M hM1).trans (mul_le_mul hM_le hlog_M_L hlog_pos hL_pos.le)
        have hKb := mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg K)
        linarith
      let S : ℝ := Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))
      have hS_eq : S = Real.sqrt ((K : ℝ) * ((k : ℝ) * Real.log (k : ℝ))) :=
        (Real.sqrt_mul (Nat.cast_nonneg K) _).symm
      have hS_pos : 0 < S := by positivity
      have hkL : (k : ℝ) / L = (1 / Real.sqrt 2) * S := by
        have hK0 : (K : ℝ) ≠ 0 := by linarith
        have hKL : (k : ℝ) ^ 2 / L ^ 2 =
            (1 / 2 : ℝ) * ((K : ℝ) * ((k : ℝ) * Real.log (k : ℝ))) := by
          rw [hL_sq]; field_simp [hK0, hlogk_pos.ne']
        rw [hS_eq, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) / L), div_pow, hKL,
          Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hL_lt_sqrtk : L < Real.sqrt (k : ℝ) := by
        have hden' : (2 : ℝ) < (K : ℝ) * Real.log (k : ℝ) := by
          calc
            (2 : ℝ) < 1 * (2772 / 1000) := by norm_num
            _ ≤ (K : ℝ) * Real.log (k : ℝ) :=
                mul_le_mul hKR hlogk_gt.le (by norm_num) (by positivity)
        have hsq : L ^ 2 < (k : ℝ) := by
          rw [hL_sq, div_lt_iff₀ (by positivity)]
          exact (mul_lt_mul_of_pos_right hden' (by positivity : (0 : ℝ) < k)).trans_eq (by ring)
        exact Real.lt_sqrt_of_sq_lt hsq
      have hlogL : Real.log L ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) := by
        calc
          Real.log L ≤ Real.log (Real.sqrt (k : ℝ)) := (Real.log_lt_log hL_pos hL_lt_sqrtk).le
          _ = (1 / 2 : ℝ) * Real.log (k : ℝ) := by rw [Real.log_sqrt (by positivity)]; ring
      have hKL_eq :
          (K : ℝ) * L = Real.sqrt 2 * Real.sqrt ((K : ℝ) * (k : ℝ) / Real.log (k : ℝ)) := by
        have hsq : ((K : ℝ) * L) ^ 2 = 2 * ((K : ℝ) * (k : ℝ) / Real.log (k : ℝ)) := by
          rw [mul_pow, hL_sq]; field_simp [hlogk_pos.ne']
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (K : ℝ) * L), hsq,
          Real.sqrt_mul (by norm_num)]
      have hb_S : (b : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt 2 * (1 / 2 + 1 / Real.log (k : ℝ)) * S := by
        have hmul_S : Real.sqrt ((K : ℝ) * (k : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) = S := by
          have hnn : 0 ≤ Real.sqrt ((K : ℝ) * (k : ℝ) / Real.log (k : ℝ)) * Real.log (k : ℝ) := by
            positivity
          rw [hS_eq, ← Real.sqrt_sq hnn, mul_pow, Real.sq_sqrt (by positivity)]
          congr 1; field_simp [hlogk_pos.ne']
        have h1 : (K : ℝ) * (L * (Real.log L + 1)) ≤
            ((K : ℝ) * L) * ((1 / 2 : ℝ) * Real.log (k : ℝ) + 1) := by
          calc
            (K : ℝ) * (L * (Real.log L + 1))
              ≤ (K : ℝ) * (L * ((1 / 2 : ℝ) * Real.log (k : ℝ) + 1)) := by gcongr
            _ = ((K : ℝ) * L) * ((1 / 2 : ℝ) * Real.log (k : ℝ) + 1) := by ring
        have h2 : ((K : ℝ) * L) * ((1 / 2 : ℝ) * Real.log (k : ℝ) + 1) =
            Real.sqrt 2 * (1 / 2 + 1 / Real.log (k : ℝ)) * S := by
          rw [hKL_eq, ← hmul_S]; field_simp [hlogk_pos.ne']
        linarith
      have hsqrt2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hsqrt2_lt : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1_S : (1 : ℝ) ≤ (10 / 66 : ℝ) * S := by
        have hS_sq : (66 / 10 : ℝ) ^ 2 ≤ S ^ 2 := by
          rw [hS_eq, Real.sq_sqrt (by positivity)]
          calc
            (66 / 10 : ℝ) ^ 2 ≤ 1 * (16 * (2772 / 1000)) := by norm_num
            _ ≤ (K : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by gcongr
        have hS_ge : (66 / 10 : ℝ) ≤ S :=
          (Real.le_sqrt_of_sq_le hS_sq).trans_eq (Real.sqrt_sq hS_pos.le)
        linarith
      have hinv_log : 1 / Real.log (k : ℝ) ≤ 1000 / 2772 :=
        div_le_of_le_mul₀ hlogk_pos.le (by norm_num) (by linarith)
      have hinv_sq2 : 1 / Real.sqrt 2 ≤ 1000 / 1414 :=
        div_le_of_le_mul₀ (Real.sqrt_pos.mpr two_pos).le (by norm_num) (by linarith)
      have hJ_cast : (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hcard_eq
      have ha_S : (a : ℝ) ≤ (1000 / 1414 : ℝ) * S :=
        haR.trans (hkL ▸ mul_le_mul_of_nonneg_right hinv_sq2 hS_pos.le)
      have hb_S' : (b : ℝ) ≤ (1 / 2 : ℝ) * (1415 / 1000) * (1 / 2 + 1000 / 2772) * S :=
        hb_S.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) hS_pos.le)
      calc
        (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := hJ_cast
        _ ≤ ((10 / 66 : ℝ) + 1000 / 1414 +
              (1 / 2 : ℝ) * (1415 / 1000) * (1 / 2 + 1000 / 2772)) * S := by linarith
        _ ≤ (149 / 100 : ℝ) * S := mul_le_mul_of_nonneg_right (by norm_num) hS_pos.le
        _ = (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
            dsimp [S]; ring

private lemma card_squareIndices_le_149_of_small_ge3 {N m k K : ℕ} {r : ℤ}
    (hk2 : 2 ≤ k) (hk15 : k ≤ 15) (hK3 : 3 ≤ K) :
    ((squareIndices N m r k).card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  have hKR : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3 : (1.0986 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlog_mono : ∀ {a : ℕ}, 1 ≤ a → a ≤ k → Real.log (a : ℝ) ≤ Real.log (k : ℝ) :=
    fun ha hak ↦ Real.log_le_log (by positivity) (by exact_mod_cast hak)
  have hlog_pow2 : ∀ (b c : ℕ), 1 ≤ b → b ^ c ≤ k →
      (c : ℝ) * Real.log (b : ℝ) ≤ Real.log (k : ℝ) := by
    intro b c _ hbc
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hbc)
  refine le_149_of_sq_le (C := k) (by exact_mod_cast card_squareIndices_le N m r k) ?_
  have hk_log : (k : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((k : ℝ) * Real.log (k : ℝ)) := by
    rcases le_or_gt k 2 with h2 | h3
    · have hk_eq : k = 2 := by omega
      subst hk_eq
      calc
        ((2 : ℕ) : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((2 : ℕ) * 0.6931) := by norm_num
        _ ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((2 : ℕ) * Real.log ((2 : ℕ) : ℝ)) := by
            norm_num; linarith
    · rcases le_or_gt k 7 with h7 | h8
      · have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
        have hkR7 : (k : ℝ) ≤ 7 := by exact_mod_cast h7
        have hq : 0 ≤ (7 - (k : ℝ)) * ((k : ℝ) - 3) := mul_nonneg (by linarith) (by linarith)
        ring_nf at hq
        have hlin : (k : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((k : ℝ) * 1.0986) := by linarith
        have hlg := hlog_mono (by norm_num) h3
        norm_num at hlg
        exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
          (Nat.cast_nonneg k)) (by positivity))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h8) with rfl | h9
        · have hlg := hlog_pow2 2 3 (by decide) (by decide)
          norm_num at hlg
          calc
            ((8 : ℕ) : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((8 : ℕ) * (3 * 0.6931)) := by norm_num
            _ ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((8 : ℕ) * Real.log ((8 : ℕ) : ℝ)) := by
              gcongr; norm_num; linarith
        · rcases le_or_gt k 11 with h11 | h12
          · have hkR9 : (9 : ℝ) ≤ k := by exact_mod_cast h9
            have hkR11 : (k : ℝ) ≤ 11 := by exact_mod_cast h11
            have hq : 0 ≤ (11 - (k : ℝ)) * ((k : ℝ) - 9) := mul_nonneg (by linarith) (by linarith)
            ring_nf at hq
            have hlin : (k : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 3 * ((k : ℝ) * (2 * 1.0986)) := by
              linarith
            have hlg := hlog_pow2 3 2 (by decide) (by omega)
            norm_num at hlg
            exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (Nat.cast_nonneg k)) (by positivity))
          · have hkR12 : (12 : ℝ) ≤ k := by exact_mod_cast h12
            have hkR15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
            have hq : 0 ≤ (15 - (k : ℝ)) * ((k : ℝ) - 12) :=
              mul_nonneg (by linarith) (by linarith)
            ring_nf at hq
            have hlog12 : 2 * Real.log 2 + Real.log 3 ≤ Real.log (k : ℝ) := by
              calc
                2 * Real.log 2 + Real.log 3 = Real.log ((12 : ℕ) : ℝ) := by
                  rw [show ((12 : ℕ) : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num,
                    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
                  norm_num
                _ ≤ Real.log (k : ℝ) := hlog_mono (by norm_num) h12
            have hlin : (k : ℝ) ^ 2 ≤
                (149 / 100 : ℝ) ^ 2 * 3 * ((k : ℝ) * (2 * 0.6931 + 1.0986)) := by linarith
            exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (Nat.cast_nonneg k)) (by positivity))
  exact hk_log.trans (by gcongr)

private lemma card_squareIndices_le_149_of_small {N m k K : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hk15 : k ≤ 15) (hK : m.divisors.card ≤ K) :
    ((squareIndices N m r k).card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  by_cases hK3 : 3 ≤ K
  · exact card_squareIndices_le_149_of_small_ge3 hk2 hk15 hK3
  · let J := squareIndices N m r k
    have hK1 : 1 ≤ K := (Nat.succ_le_of_lt (Finset.card_pos.mpr
      (Nat.nonempty_divisors.mpr (by omega)))).trans hK
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog3 : (1.0986 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlog_mono : ∀ {a : ℕ}, 1 ≤ a → a ≤ k → Real.log (a : ℝ) ≤ Real.log (k : ℝ) :=
      fun ha hak ↦ Real.log_le_log (by positivity) (by exact_mod_cast hak)
    have hlog_pow2 : ∀ (b c : ℕ), 1 ≤ b → b ^ c ≤ k →
        (c : ℝ) * Real.log (b : ℝ) ≤ Real.log (k : ℝ) := by
      intro b c _ hbc
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hbc)
    have hK12 : K = 1 ∨ K = 2 := by omega
    rcases lt_or_ge J.card 2 with ht2 | ht2
    · refine le_149_of_sq_le (C := 1) (by exact_mod_cast Nat.le_of_lt_succ ht2) ?_
      have hlg := hlog_mono (by norm_num) hk2
      norm_num at hlg
      have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      calc
        (1 : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 1 * (2 * 0.6931) := by norm_num
        _ ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) * ((k : ℝ) * Real.log (k : ℝ)) := by gcongr; linarith
    · rcases le_or_gt k 8 with hk8 | hk9
      · obtain ⟨a, b, hcard_eq, ha_le, hb_le⟩ := card_squareIndices_cutoff_bound hm hK ht2 1
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.divisors_one, Finset.card_singleton,
          mul_one] at hb_le
        have haR : (a : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
          have ha' : (a : ℝ) * 2 ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast ha_le
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          linarith
        rcases hK12 with rfl | rfl
        · have hb0 : b = 0 := by omega
          rcases eq_or_lt_of_le hk2 with rfl | hk3
          · have ha0 : a = 0 := by omega
            have hJ1 : J.card = 1 + a + b := hcard_eq
            omega
          · refine le_149_of_sq_le (C := ((k : ℝ) + 1) / 2) ?_ ?_
            · have : (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hcard_eq
              rw [hb0, Nat.cast_zero, add_zero] at this; linarith
            · rw [Nat.cast_one, mul_one]
              rcases eq_or_lt_of_le hk8 with rfl | hk7
              · have hlg := hlog_pow2 2 3 (by decide) (by decide)
                norm_num at hlg
                calc
                  ((((8 : ℕ) : ℝ) + 1) / 2) ^ 2 ≤
                      (149 / 100 : ℝ) ^ 2 * ((8 : ℕ) * (3 * 0.6931)) := by norm_num
                  _ ≤ (149 / 100 : ℝ) ^ 2 * ((8 : ℕ) * Real.log ((8 : ℕ) : ℝ)) := by
                    gcongr; norm_num; linarith
              · have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
                have hkR7 : (k : ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
                have hq : 0 ≤ (7 - (k : ℝ)) * ((k : ℝ) - 3) :=
                  mul_nonneg (by linarith) (by linarith)
                ring_nf at hq
                have hlin : (((k : ℝ) + 1) / 2) ^ 2 ≤
                    (149 / 100 : ℝ) ^ 2 * ((k : ℝ) * 1.0986) := by ring_nf; linarith
                have hlg := hlog_mono (by norm_num) hk3
                norm_num at hlg
                exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (by linarith) (Nat.cast_nonneg k)) (by positivity))
        · rcases eq_or_lt_of_le hk2 with rfl | hk3
          · refine le_149_of_sq_le (C := 2) (by exact_mod_cast card_squareIndices_le N m r 2) ?_
            calc
              (2 : ℝ) ^ 2 ≤ (149 / 100 : ℝ) ^ 2 * 2 * (2 * 0.6931) := by norm_num
              _ ≤ (149 / 100 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * ((2 : ℕ) * Real.log ((2 : ℕ) : ℝ)) := by
                norm_num; linarith
          · have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast (by omega : b ≤ 1)
            refine le_149_of_sq_le (C := ((k : ℝ) + 3) / 2) ?_ ?_
            · have : (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hcard_eq
              linarith
            · have hkR3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
              have hkR8 : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
              have hq : 0 ≤ (8 - (k : ℝ)) * ((k : ℝ) - 3) := mul_nonneg (by linarith) (by linarith)
              ring_nf at hq
              have hlin : (((k : ℝ) + 3) / 2) ^ 2 ≤
                  (149 / 100 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * ((k : ℝ) * 1.0986) := by
                rw [Nat.cast_ofNat]; ring_nf; linarith
              have hlg := hlog_mono (by norm_num) hk3
              norm_num at hlg
              exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (by linarith) (Nat.cast_nonneg k)) (by positivity))
      · obtain ⟨a, b, hcard_eq, ha_le, hb_le⟩ := card_squareIndices_cutoff_bound hm hK ht2 2
        have hsum2 : ∑ d ∈ Finset.Icc 1 2, d.divisors.card = 3 := by decide
        rw [hsum2] at hb_le
        have haR : (a : ℝ) ≤ ((k : ℝ) - 1) / 3 := by
          have ha' : (a : ℝ) * 3 ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast ha_le
          have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          linarith
        have hbR : (b : ℝ) ≤ (3 : ℝ) * (K : ℝ) / 2 := by
          have hb' : (2 : ℝ) * b ≤ (K : ℝ) * 3 := by exact_mod_cast hb_le
          linarith
        have hkR9 : (9 : ℝ) ≤ k := by exact_mod_cast hk9
        have hkR15 : (k : ℝ) ≤ 15 := by exact_mod_cast hk15
        have hq : 0 ≤ (15 - (k : ℝ)) * ((k : ℝ) - 9) := mul_nonneg (by linarith) (by linarith)
        ring_nf at hq
        have hlg := hlog_pow2 3 2 (by decide) (by omega)
        norm_num at hlg
        rcases hK12 with rfl | rfl
        · refine le_149_of_sq_le (C := 5 / 2 + ((k : ℝ) - 1) / 3) ?_ ?_
          · have : (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hcard_eq
            rw [Nat.cast_one] at hbR; linarith
          · have hlin : (5 / 2 + ((k : ℝ) - 1) / 3) ^ 2 ≤
                (149 / 100 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * ((k : ℝ) * (2 * 1.0986)) := by
              rw [Nat.cast_one]; ring_nf; linarith
            exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (Nat.cast_nonneg k)) (by positivity))
        · refine le_149_of_sq_le (C := 4 + ((k : ℝ) - 1) / 3) ?_ ?_
          · have : (J.card : ℝ) = 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hcard_eq
            rw [Nat.cast_ofNat] at hbR; linarith
          · have hlin : (4 + ((k : ℝ) - 1) / 3) ^ 2 ≤
                (149 / 100 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * ((k : ℝ) * (2 * 1.0986)) := by
              rw [Nat.cast_ofNat]; ring_nf; linarith
            exact hlin.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
              (Nat.cast_nonneg k)) (by positivity))

private lemma card_squareIndices_le_149 {N m k K : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hK : m.divisors.card ≤ K) :
    ((squareIndices N m r k).card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  by_cases hk16 : 16 ≤ k
  · exact card_squareIndices_le_149_of_large hm hk16 hK
  · exact card_squareIndices_le_149_of_small hm hk (by omega) hK

/-- For $1 \le m$, $k \ge 2$, and $\tau(m) \le K$, any $k$-term arithmetic progression
$\{m j + r\}_{j=1}^k$ hits at most $2 \sqrt{K} \sqrt{k \log k}$ squares in $\mathcal{Q}_N$. -/
theorem card_squaresUpTo_inter_arithProg_le_of_divisors
    {N m k K : ℕ} {r : ℤ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hK : m.divisors.card ≤ K) :
    (((arithProg m r k).filter (fun z ↦ ∃ q ∈ squaresUpTo N, (q : ℤ) = z)).card : ℝ) ≤
      2 * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
  rw [card_squaresInterArithProg_eq_card_squareIndices N m k r hm]
  refine (card_squareIndices_le_149 hm hk hK).trans ?_
  have hnn : 0 ≤ Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by positivity
  calc
    (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))
      = (149 / 100 : ℝ) * (Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) := by ring
    _ ≤ 2 * (Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 2 * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by ring

/-- Sharpened $\log N$ variant for all $k \ge 1$ and $N \ge 2$: if
$\{m j + r\}_{j=1}^k \subseteq \{1, \dots, N\}$ with $m \ge 1$ and $\tau(m) \le K$, then it hits
at most $\frac{149}{100} \sqrt{K} \sqrt{k \log N}$ squares in $\mathcal{Q}_N$. -/
theorem card_squaresUpTo_inter_arithProg_le_of_divisors_log
    {N m k K : ℕ} {r : ℤ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hsub : arithProg m r k ⊆ Finset.Icc (1 : ℤ) N) (hK : m.divisors.card ≤ K) :
    (((arithProg m r k).filter (fun z ↦ ∃ q ∈ squaresUpTo N, (q : ℤ) = z)).card : ℝ) ≤
      (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt ((k : ℝ) * Real.log (N : ℝ)) := by
  rw [card_squaresInterArithProg_eq_card_squareIndices N m k r hm]
  have hK1 : 1 ≤ K := (Nat.succ_le_of_lt (Finset.card_pos.mpr
    (Nat.nonempty_divisors.mpr (by omega)))).trans hK
  have hkN : k ≤ N := by
    have hcard := Finset.card_le_card hsub
    rw [card_arithProg_of_pos hm] at hcard
    simpa [Int.card_Icc] using hcard
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN : (0.6931 : ℝ) < Real.log (N : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hsq : (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) * ((1 : ℕ) * Real.log (N : ℝ)) := by
      rw [Nat.cast_one, one_mul]
      calc
        (1 : ℝ) ≤ (149 / 100 : ℝ) ^ 2 * 1 * 0.6931 := by norm_num
        _ ≤ (149 / 100 : ℝ) ^ 2 * (K : ℝ) * Real.log (N : ℝ) := by gcongr
    have h1_le := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)] at h1_le
    exact (by exact_mod_cast card_squareIndices_le N m r 1 :
      ((squareIndices N m r 1).card : ℝ) ≤ 1).trans (by linarith)
  · have hlog_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hkN)
    exact (card_squareIndices_le_149 hm hk2 hK).trans (by gcongr)

/-! ### Divisor-Constrained Lower Bound on Square Covering Cost -/

/-- If $T$ arithmetic progressions $\{m_i j + r_i\}_{j=1}^{k_i} \subseteq \{1, \dots, N\}$ cover
$\mathcal{Q}_N$ ($N \ge 2$) and $\tau(m_i) \le K$ for every $i$, then
$\frac{N}{4 K \log N} \le T \sum_{i=1}^T k_i$. -/
theorem erdosSquareCover_cost_ge_of_divisor_bound
    {N T K : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ} (hN : 2 ≤ N)
    (hcov : IsSquareArithProgCover N T m k r)
    (hK : ∀ i : Fin T, (m i).divisors.card ≤ K) :
    (N : ℝ) / (4 * (K : ℝ) * Real.log (N : ℝ)) ≤ ((T * ∑ i : Fin T, k i : ℕ) : ℝ) := by
  have hcov' := (isSquareArithProgCover_iff).mp hcov
  rcases hcov' with ⟨hT, hm, hk, hsub, _⟩
  let i0 : Fin T := ⟨0, hT⟩
  have hm0 : 1 ≤ m i0 := hm i0
  have hK1 : 1 ≤ K := (Nat.succ_le_of_lt (Finset.card_pos.mpr
    (Nat.nonempty_divisors.mpr (by omega)))).trans (hK i0)
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3 : (1.0986 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    (by linarith : (0 : ℝ) < 0.6931).trans (hlog2.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN)))
  have hden_pos : 0 < 4 * (K : ℝ) * Real.log (N : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  by_cases hN9 : 9 ≤ N
  · have hsqrt3 : 3 ≤ N.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hlt_sq : (N : ℝ) < ((N.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
    have h43 : (N.sqrt : ℝ) + 1 ≤ (4 / 3 : ℝ) * (N.sqrt : ℝ) := by
      have : (3 : ℝ) ≤ N.sqrt := by exact_mod_cast hsqrt3
      linarith
    have hsq43 : ((N.sqrt : ℝ) + 1) ^ 2 ≤ (16 / 9 : ℝ) * (N.sqrt : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) h43 2).trans_eq (by ring)
    have hsum_J : (N.sqrt : ℝ) ≤
        (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt (Real.log (N : ℝ)) *
          ∑ i : Fin T, Real.sqrt (k i : ℝ) := by
      have h1 : (N.sqrt : ℝ) ≤ ∑ i : Fin T, ((squareIndices N (m i) (r i) (k i)).card : ℝ) := by
        exact_mod_cast sqrt_le_sum_card_squareIndices hcov
      have h2 : ∑ i : Fin T, ((squareIndices N (m i) (r i) (k i)).card : ℝ) ≤
          ∑ i : Fin T, (149 / 100 : ℝ) * Real.sqrt (K : ℝ) *
            Real.sqrt ((k i : ℝ) * Real.log (N : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbd := card_squaresUpTo_inter_arithProg_le_of_divisors_log
          hN (hm i) (hk i) (hsub i) (hK i)
        rwa [card_squaresInterArithProg_eq_card_squareIndices N (m i) (k i) (r i) (hm i)] at hbd
      have h3 : (∑ i : Fin T, (149 / 100 : ℝ) * Real.sqrt (K : ℝ) *
            Real.sqrt ((k i : ℝ) * Real.log (N : ℝ))) =
          (149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt (Real.log (N : ℝ)) *
            ∑ i : Fin T, Real.sqrt (k i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      exact h1.trans (h2.trans_eq h3)
    have hCS : (∑ i : Fin T, Real.sqrt (k i : ℝ)) ^ 2 ≤ (T : ℝ) * ∑ i : Fin T, (k i : ℝ) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (k i : ℝ))
      simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using h
    have hsq_J : (N.sqrt : ℝ) ^ 2 ≤
        ((149 / 100 : ℝ) ^ 2 * (K : ℝ) * Real.log (N : ℝ)) *
          ((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_J 2
      have h2 : ((149 / 100 : ℝ) * Real.sqrt (K : ℝ) * Real.sqrt (Real.log (N : ℝ)) *
          ∑ i : Fin T, Real.sqrt (k i : ℝ)) ^ 2 =
          ((149 / 100 : ℝ) ^ 2 * (K : ℝ) * Real.log (N : ℝ)) *
            (∑ i : Fin T, Real.sqrt (k i : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
          Real.sq_sqrt hlogN_pos.le]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hCS (by positivity))
    have hcost_cast : ((T * ∑ i : Fin T, k i : ℕ) : ℝ) = (T : ℝ) * ∑ i : Fin T, (k i : ℝ) := by
      push_cast; rfl
    rw [hcost_cast]
    have hRHS_nn : 0 ≤ (K : ℝ) * Real.log (N : ℝ) * ((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) := by
      positivity
    calc
      (N : ℝ) ≤ (16 / 9 : ℝ) * (N.sqrt : ℝ) ^ 2 := by linarith
      _ ≤ (16 / 9 : ℝ) * (((149 / 100 : ℝ) ^ 2 * (K : ℝ) * Real.log (N : ℝ)) *
            ((T : ℝ) * ∑ i : Fin T, (k i : ℝ))) := by linarith
      _ = ((16 / 9 : ℝ) * (149 / 100 : ℝ) ^ 2) *
            ((K : ℝ) * Real.log (N : ℝ) * ((T : ℝ) * ∑ i : Fin T, (k i : ℝ))) := by ring
      _ ≤ 4 * ((K : ℝ) * Real.log (N : ℝ) * ((T : ℝ) * ∑ i : Fin T, (k i : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) hRHS_nn
      _ = ((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) * (4 * (K : ℝ) * Real.log (N : ℝ)) := by ring
  · have hsqrt_le_sum : N.sqrt ≤ ∑ i : Fin T, k i :=
      (sqrt_le_sum_card_squareIndices hcov).trans
        (Finset.sum_le_sum fun i _ ↦ card_squareIndices_le N (m i) (r i) (k i))
    have hcost_ge : N.sqrt ≤ T * ∑ i : Fin T, k i :=
      hsqrt_le_sum.trans (Nat.le_mul_of_pos_left _ hT)
    have hN8 : N ≤ 8 := by omega
    rcases lt_or_ge N 4 with hN3 | hN4
    · have h1 : (1 : ℝ) ≤ ((T * ∑ i : Fin T, k i : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_sqrt'.mpr (by omega) : 1 ≤ N.sqrt).trans hcost_ge
      have hN_le_4log : (N : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        interval_cases N <;> norm_num <;> linarith
      have hK_le : 4 * Real.log (N : ℝ) ≤ 4 * (K : ℝ) * Real.log (N : ℝ) := by
        calc
          4 * Real.log (N : ℝ) = 4 * 1 * Real.log (N : ℝ) := by ring
          _ ≤ 4 * (K : ℝ) * Real.log (N : ℝ) := by gcongr
      exact hN_le_4log.trans (hK_le.trans (le_mul_of_one_le_left hden_pos.le h1))
    · have h2 : (2 : ℝ) ≤ ((T * ∑ i : Fin T, k i : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_sqrt'.mpr (by omega) : 2 ≤ N.sqrt).trans hcost_ge
      have hlog4 : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
        calc
          2 * Real.log 2 = Real.log ((4 : ℕ) : ℝ) := by
            rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN4)
      have hNR : (N : ℝ) ≤ 8 := by exact_mod_cast hN8
      calc
        (N : ℝ) ≤ 8 * Real.log (N : ℝ) := by linarith
        _ = 2 * (4 * 1 * Real.log (N : ℝ)) := by ring
        _ ≤ 2 * (4 * (K : ℝ) * Real.log (N : ℝ)) := by gcongr
        _ ≤ ((T * ∑ i : Fin T, k i : ℕ) : ℝ) * (4 * (K : ℝ) * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hden_pos.le

/-- Specialization of `erdosSquareCover_cost_ge_of_divisor_bound` with
$K = \max_{i} \tau(m_i)$. -/
theorem erdosSquareCover_cost_ge_sup_divisor
    {N T : ℕ} {m k : Fin T → ℕ} {r : Fin T → ℤ} (hN : 2 ≤ N)
    (hcov : IsSquareArithProgCover N T m k r) :
    (N : ℝ) / (4 * ((Finset.univ.sup (fun i : Fin T ↦ (m i).divisors.card) : ℕ) : ℝ) *
        Real.log (N : ℝ)) ≤ ((T * ∑ i : Fin T, k i : ℕ) : ℝ) :=
  erdosSquareCover_cost_ge_of_divisor_bound hN hcov fun i ↦
    Finset.le_sup (f := fun j : Fin T ↦ (m j).divisors.card) (Finset.mem_univ i)

/-! ### Sárközy's Unconditional Lower Bound -/

private lemma monotoneOn_div_log :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x) (Set.Ici (Real.exp 1)) := by
  have hderiv : ∀ x ∈ Set.Ici (Real.exp 1),
      HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x := fun x hx ↦ by
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlog_ge : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    exact (hasDerivAt_id x).div (Real.hasDerivAt_log hx_pos.ne')
      (zero_lt_one.trans_le hlog_ge).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1))
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hmem : Real.exp 1 ≤ x := interior_subset hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hmem
  have hlog_ge : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hmem
  rw [(hderiv x hmem).deriv, mul_inv_cancel₀ hx_pos.ne']
  exact div_nonneg (by linarith) (sq_nonneg _)

private lemma card_image_sq_zmod_le {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    (Finset.univ.image (fun x : ZMod p ↦ x ^ 2)).card ≤ (p + 1) / 2 := by
  have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2
  let f : Fin ((p + 1) / 2) → ZMod p := fun t ↦ (t.1 : ZMod p) ^ 2
  have hsub : Finset.univ.image (fun x : ZMod p ↦ x ^ 2) ⊆ Finset.univ.image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    have hv : x.val < p := ZMod.val_lt x
    by_cases hlt : x.val < (p + 1) / 2
    · exact Finset.mem_image.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, by
        dsimp [f]; rw [ZMod.natCast_zmod_val]⟩
    · refine Finset.mem_image.mpr ⟨⟨p - x.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [f]
      have hx_neg : ((p - x.val : ℕ) : ZMod p) = -x := by
        rw [Nat.cast_sub hv.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hx_neg, neg_sq]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq
    (by simp only [Finset.card_univ, Fintype.card_fin])

private lemma card_zero_residueCountNat_ge {N m k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) :
    (p - 1) / 2 ≤
      ((Finset.range p).filter
        (fun h : ℕ ↦ LargeSieve.residueCountNat (squareIndices N m r k) p h = 0)).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : (m : ZMod p) ≠ 0 := fun h0 ↦ hpm ((ZMod.natCast_eq_zero_iff m p).mp h0)
  let Sqs : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
  let phi : ZMod p → ZMod p := fun z ↦ (m : ZMod p) * z + (r : ZMod p)
  let Good : Finset (ZMod p) := Finset.univ.filter (fun z : ZMod p ↦ phi z ∉ Sqs)
  have hphi_inj : Function.Injective phi := fun z₁ z₂ h ↦
    mul_left_cancel₀ hm0 (add_right_cancel h)
  have hmap_sub : Finset.univ \ Sqs ⊆ Good.image phi := by
    intro w hw
    let z : ZMod p := (m : ZMod p)⁻¹ * (w - (r : ZMod p))
    have hphi_z : phi z = w := by
      dsimp [phi, z]; rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul, sub_add_cancel]
    have hmem : z ∈ Good :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, by rw [hphi_z]; exact (Finset.mem_sdiff.mp hw).2⟩
    exact Finset.mem_image.mpr ⟨z, hmem, hphi_z⟩
  have hGood_card : (p - 1) / 2 ≤ Good.card := by
    have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2
    have hdiff_card : (Finset.univ \ Sqs).card = p - Sqs.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    have h1 : p - Sqs.card ≤ Good.card := by
      rw [← hdiff_card, ← Finset.card_image_of_injective Good hphi_inj]
      exact Finset.card_le_card hmap_sub
    have h3 := card_image_sq_zmod_le hp hp2
    change Sqs.card ≤ (p + 1) / 2 at h3
    omega
  refine hGood_card.trans (Finset.card_le_card_of_injOn (fun z : ZMod p ↦ z.val)
    (fun z hz ↦ ?_) (fun _ _ _ _ heq ↦ ZMod.val_injective p heq))
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  refine ⟨ZMod.val_lt z, ?_⟩
  rw [LargeSieve.residueCountNat_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu hmod
  obtain ⟨_, _, q, hq, hq_eq⟩ := mem_squareIndices.mp hu
  obtain ⟨n, _, _, rfl⟩ := mem_squaresUpTo.mp hq
  have hcast : ((n ^ 2 : ℕ) : ZMod p) = phi z := by
    have h2 := congrArg (Int.cast : ℤ → ZMod p) hq_eq
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h2
    rw [h2, hmod, ZMod.natCast_zmod_val]
  have hsq_mem : ((n : ZMod p) ^ 2) ∈ Sqs :=
    Finset.mem_image.mpr ⟨(n : ZMod p), Finset.mem_univ _, rfl⟩
  rw [← Nat.cast_pow, hcast] at hsq_mem
  exact (Finset.mem_filter.mp hz).2 hsq_mem

private lemma logN_div_loglogN_gt_1000 {N : ℕ} (hlogN : Real.exp 50 ≤ Real.log (N : ℝ)) :
    (25 : ℝ) < Real.log (N : ℝ) ∧ (50 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (1000 : ℝ) < Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  have hexp50 : (25 : ℝ) < Real.exp 50 := by
    have h50 : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2 : ℝ) ^ 50 < Real.exp 1 ^ 50 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    linarith [show (25 : ℝ) ≤ (2 : ℝ) ^ 50 by norm_num]
  have h25 : (25 : ℝ) < Real.log (N : ℝ) := by linarith
  have h50 : (50 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlogN
  have hsqrt_ll : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ)))
    have h2 := Real.log_sqrt (by linarith : 0 ≤ Real.log (N : ℝ))
    linarith
  have hexp25 : (4000000 : ℝ) < Real.sqrt (Real.log (N : ℝ)) := by
    have h25' : Real.exp 50 = (Real.exp 25) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp1 : (2 : ℝ) ^ 25 < Real.exp 25 := by
      rw [show Real.exp 25 = Real.exp 1 ^ 25 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    have hsqrt_exp : Real.exp 25 ≤ Real.sqrt (Real.log (N : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith [show (4000000 : ℝ) < (2 : ℝ) ^ 25 by norm_num]
  have hgt : (1000 : ℝ) < Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
    rw [lt_div_iff₀ (by linarith)]
    have hhalf : (2000 : ℝ) < Real.sqrt (Real.log (N : ℝ)) / 2 := by linarith
    have hmul :=
      mul_lt_mul_of_pos_right hhalf (Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ)))
    rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt (by linarith)] at hmul
    linarith
  exact ⟨h25, h50, hgt⟩

private lemma omega_le_four_log_div_log_log {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hlogN : Real.exp 50 ≤ Real.log (N : ℝ)) :
    (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
      4 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by
  obtain ⟨_, _, hgt⟩ := logN_div_loglogN_gt_1000 hlogN
  by_cases hm16 : 16 ≤ m
  · have hrob := Nat.hasRobinPrimeFactorBound_four m (by omega)
    have hlog2 : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogm_ge : Real.exp 1 ≤ Real.log (m : ℝ) := by
      have h16 : (4 : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
        calc
          (4 : ℝ) * Real.log 2 = Real.log ((16 : ℕ) : ℝ) := by
            rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
          _ ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm16)
      linarith [Real.exp_one_lt_d9]
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmN)
    have hmono := monotoneOn_div_log hlogm_ge (hlogm_ge.trans hlogm_le) hlogm_le
    calc
      (ArithmeticFunction.cardDistinctFactors m : ℝ)
        ≤ 4 * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
          rw [← mul_div_assoc]; exact hrob
      _ ≤ 4 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = 4 * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) := by ring
  · have hcard_le_m : ArithmeticFunction.cardDistinctFactors m ≤ m := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
      have hsub_m : m.primeFactors ⊆ Finset.Icc 1 m := fun p hp ↦ Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)⟩
      exact (Finset.card_le_card hsub_m).trans_eq (by simp)
    have hmR : (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ 15 := by
      exact_mod_cast hcard_le_m.trans (by omega)
    have h15 : (15 : ℝ) ≤ 4 * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by linarith
    rw [← mul_div_assoc] at h15
    linarith

private lemma card_good_primes_ge {N m k : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hlogN : Real.exp 50 ≤ Real.log (N : ℝ)) (hkN : 100 * Real.log (N : ℝ) ^ 2 < (k : ℝ)) :
    let P := ((Finset.Icc 1 ⌊Real.sqrt (k : ℝ)⌋₊).filter Nat.Prime).filter
      (fun p ↦ 11 ≤ p ∧ ¬ p ∣ m)
    (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) ≤ (P.card : ℝ) := by
  intro P
  obtain ⟨h25, h50, hgt1000⟩ := logN_div_loglogN_gt_1000 hlogN
  have hlog2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk_gt_62500 : (62500 : ℝ) < (k : ℝ) := by
    have hsq : (25 : ℝ) ^ 2 < Real.log (N : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h25 (by norm_num) (by decide)
    linarith
  have hk2 : 2 ≤ k := by
    have hlt : 62500 < k := by exact_mod_cast hk_gt_62500
    omega
  have hsqrtk_gt250 : (250 : ℝ) < Real.sqrt (k : ℝ) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hfl_ge250 : 250 ≤ ⌊Real.sqrt (k : ℝ)⌋₊ := Nat.le_floor hsqrtk_gt250.le
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hpi_ge : (138 / 100 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) ≤
      (Nat.primeCounting ⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ ⌊Real.sqrt (k : ℝ)⌋₊)
    have hfl_ge : (249 / 250 : ℝ) * Real.sqrt (k : ℝ) ≤ (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) := by
      have hlt : Real.sqrt (k : ℝ) - 1 < (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hfl_pos : (0 : ℝ) < (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (by omega : 0 < ⌊Real.sqrt (k : ℝ)⌋₊)
    have hlog_fl_pos : 0 < Real.log (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊Real.sqrt (k : ℝ)⌋₊))
    have hlog_fl_le : Real.log (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (k : ℝ) :=
      (Real.log_le_log hfl_pos (Nat.floor_le (Real.sqrt_nonneg _))).trans_eq
        (by rw [Real.log_sqrt (Nat.cast_nonneg _)]; ring)
    have hcoef : (138 / 100 : ℝ) ≤ 2 * (249 / 250 : ℝ) * Real.log 2 := by linarith
    calc
      (138 / 100 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ))
        ≤ (2 * (249 / 250 : ℝ) * Real.log 2) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) := by gcongr
      _ = ((249 / 250 : ℝ) * Real.sqrt (k : ℝ)) * Real.log 2 / ((1 / 2 : ℝ) * Real.log (k : ℝ)) :=
          by ring
      _ ≤ (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) * Real.log 2 / Real.log (⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hfl_ge (Real.log_nonneg (by norm_num)))
            hlog_fl_pos hlog_fl_le
      _ ≤ (Nat.primeCounting ⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) := hcheb
  have hpi_sub : Nat.primeCounting ⌊Real.sqrt (k : ℝ)⌋₊ ≤
      P.card + 4 + ArithmeticFunction.cardDistinctFactors m := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    let Qle := Nat.primesLE ⌊Real.sqrt (k : ℝ)⌋₊
    have hsplit : Qle.card = (Qle.filter (fun p ↦ 11 ≤ p ∧ ¬ p ∣ m)).card +
        (Qle.filter (fun p ↦ ¬ (11 ≤ p ∧ ¬ p ∣ m))).card := by
      simpa using (Finset.card_filter_add_card_filter_not (s := Qle)
        (p := fun p ↦ 11 ≤ p ∧ ¬ p ∣ m)).symm
    have hP_eq : Qle.filter (fun p ↦ 11 ≤ p ∧ ¬ p ∣ m) = P := by
      ext p; simp only [Qle, P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hp_le, hp⟩, h⟩ ↦ ⟨⟨⟨hp.one_le, hp_le⟩, hp⟩, h⟩,
        fun ⟨⟨⟨_, hp_le⟩, hp⟩, h⟩ ↦ ⟨⟨hp_le, hp⟩, h⟩⟩
    have hrest : (Qle.filter (fun p ↦ ¬ (11 ≤ p ∧ ¬ p ∣ m))).card ≤
        4 + ArithmeticFunction.cardDistinctFactors m := by
      have hsub_u : Qle.filter (fun p ↦ ¬ (11 ≤ p ∧ ¬ p ∣ m)) ⊆
          (Finset.Icc 1 10).filter Nat.Prime ∪ m.primeFactors := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp_pr := Nat.prime_of_mem_primesLE hp.1
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
        by_cases hp11 : 11 ≤ p
        · exact Or.inr ⟨hp_pr, by tauto, by omega⟩
        · exact Or.inl ⟨⟨hp_pr.one_le, by omega⟩, hp_pr⟩
      have h4 : ((Finset.Icc 1 10).filter Nat.Prime).card = 4 := by decide
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← h4]
      exact (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    rw [hsplit, hP_eq]; omega
  have hsqrtk_div_logk_ge : (100 / 21 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤
      Real.sqrt (k : ℝ) / Real.log (k : ℝ) := by
    have h10logN : Real.exp 1 ≤ 10 * Real.log (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hsqrtk_ge : 10 * Real.log (N : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.le_sqrt_of_sq_le (by
        have hsq : (10 * Real.log (N : ℝ)) ^ 2 = 100 * Real.log (N : ℝ) ^ 2 := by ring
        linarith)
    have hmono := monotoneOn_div_log h10logN (h10logN.trans hsqrtk_ge) hsqrtk_ge
    have hlogk_sqrt : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
      rw [Real.log_sqrt (Nat.cast_nonneg k)]; ring
    have hlog10_le : Real.log (10 : ℝ) ≤ (1 / 20 : ℝ) * Real.log (Real.log (N : ℝ)) := by
      rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hlog_10logN :
        Real.log (10 * Real.log (N : ℝ)) ≤ (21 / 20 : ℝ) * Real.log (Real.log (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have hlog_10logN_pos : 0 < Real.log (10 * Real.log (N : ℝ)) :=
      Real.log_pos (by linarith)
    calc
      (100 / 21 : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
        = (1 / 2 : ℝ) *
            (10 * Real.log (N : ℝ) / ((21 / 20 : ℝ) * Real.log (Real.log (N : ℝ)))) := by ring
      _ ≤ (1 / 2 : ℝ) * (10 * Real.log (N : ℝ) / Real.log (10 * Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hlog_10logN_pos hlog_10logN) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (Real.sqrt (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ = Real.sqrt (k : ℝ) / Real.log (k : ℝ) := by rw [hlogk_sqrt]; ring
  have homega := omega_le_four_log_div_log_log hm hmN hlogN
  rw [mul_div_assoc] at homega
  have hpi_subR : (Nat.primeCounting ⌊Real.sqrt (k : ℝ)⌋₊ : ℝ) ≤
      (P.card : ℝ) + 4 + (ArithmeticFunction.cardDistinctFactors m : ℝ) := by exact_mod_cast hpi_sub
  linarith

private lemma large_sieve_prime_term_ge {N m k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hpm : ¬ p ∣ m) :
    let J := squareIndices N m r k
    (5 / 11 : ℝ) * (J.card : ℝ) ^ 2 ≤
      (p : ℝ) * ∑ h ∈ Finset.range p,
        ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 := by
  intro J
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2
  let Zp := (Finset.range p).filter (fun h : ℕ ↦ LargeSieve.residueCountNat J p h = 0)
  have hZp_card : (p - 1) / 2 ≤ Zp.card := card_zero_residueCountNat_ge hp hp2 hpm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsum_Zp : ∑ h ∈ Zp, ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 =
      (Zp.card : ℝ) * ((J.card : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
    have hterm : ∀ h ∈ Zp,
        ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 =
          (J.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := fun h hh ↦ by
      rw [(Finset.mem_filter.mp hh).2, Nat.cast_zero, zero_sub, neg_sq, div_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hsum_ge : (Zp.card : ℝ) * ((J.card : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤
      ∑ h ∈ Finset.range p, ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 :=
    hsum_Zp ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ sq_nonneg _
  have hp_ge_11 : (11 : ℝ) ≤ p := by exact_mod_cast hp11
  have hhalf_eq : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have h2 : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * ((p - 1) / 2) = p - 1)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    linarith
  have hratio : (5 / 11 : ℝ) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  calc
    (5 / 11 : ℝ) * (J.card : ℝ) ^ 2
      ≤ (((p : ℝ) - 1) / (2 * (p : ℝ))) * (J.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    _ = (p : ℝ) * ((((p - 1) / 2 : ℕ) : ℝ) * ((J.card : ℝ) ^ 2 / (p : ℝ) ^ 2)) := by
        rw [hhalf_eq]; field_simp [hp_pos.ne']
    _ ≤ (p : ℝ) * ((Zp.card : ℝ) * ((J.card : ℝ) ^ 2 / (p : ℝ) ^ 2)) := by gcongr
    _ ≤ (p : ℝ) * ∑ h ∈ Finset.range p,
          ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_ge hp_pos.le

private lemma card_squareIndices_large_sieve_le {N m k : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hlogN : Real.exp 50 ≤ Real.log (N : ℝ))
    (hkN : 100 * Real.log (N : ℝ) ^ 2 < (k : ℝ))
    (hsub : arithProg m r k ⊆ Finset.Icc (1 : ℤ) N) :
    ((squareIndices N m r k).card : ℝ) ≤ (44 / 5 : ℝ) * Real.sqrt (k : ℝ) * Real.log (N : ℝ) := by
  let J := squareIndices N m r k
  obtain ⟨h25, _, _⟩ := logN_div_loglogN_gt_1000 hlogN
  have hk_gt_62500 : (62500 : ℝ) < (k : ℝ) := by
    have hsq : (25 : ℝ) ^ 2 < Real.log (N : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h25 (by norm_num) (by decide)
    linarith
  have hk2 : 2 ≤ k := by
    have hlt : 62500 < k := by exact_mod_cast hk_gt_62500
    omega
  have hmN : m ≤ N := by
    have h1 := Finset.mem_Icc.mp (hsub (mem_arithProg.mpr ⟨1, le_rfl, by omega, rfl⟩))
    have h2 := Finset.mem_Icc.mp (hsub (mem_arithProg.mpr ⟨2, by omega, by omega, rfl⟩))
    omega
  have hkN_le : k ≤ N := by
    have hcard := Finset.card_le_card hsub
    rw [card_arithProg_of_pos hm] at hcard
    simpa [Int.card_Icc] using hcard
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk_le_logN : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hkN_le)
  let P : Finset ℕ :=
    ((Finset.Icc 1 ⌊Real.sqrt (k : ℝ)⌋₊).filter Nat.Prime).filter (fun p ↦ 11 ≤ p ∧ ¬ p ∣ m)
  have hP_card_ge := card_good_primes_ge hm hmN hlogN hkN
  have hLS := LargeSieve.prime_residue_variance_large_sieve k (Real.sqrt (k : ℝ)) J
    (Finset.filter_subset _ _)
  have hP_sub : P ⊆ (Finset.Icc 1 ⌊Real.sqrt (k : ℝ)⌋₊).filter Nat.Prime :=
    Finset.filter_subset _ _
  have hLS_sub : ∑ p ∈ P, (p : ℝ) * ∑ h ∈ Finset.range p,
      ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 ≤
      2 * (k : ℝ) * (J.card : ℝ) := by
    have h1 : ∑ p ∈ P, (p : ℝ) * ∑ h ∈ Finset.range p,
          ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 ≤
        ∑ p ∈ (Finset.Icc 1 ⌊Real.sqrt (k : ℝ)⌋₊).filter Nat.Prime, (p : ℝ) *
          ∑ h ∈ Finset.range p, ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 : ((k : ℝ) + Real.sqrt (k : ℝ) ^ 2) * (J.card : ℝ) = 2 * (k : ℝ) * (J.card : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg k)]; ring
    exact h1.trans (hLS.trans_eq h2)
  have hP_sum_ge : (P.card : ℝ) * ((5 / 11 : ℝ) * (J.card : ℝ) ^ 2) ≤
      2 * (k : ℝ) * (J.card : ℝ) := by
    calc
      (P.card : ℝ) * ((5 / 11 : ℝ) * (J.card : ℝ) ^ 2)
        = ∑ _p ∈ P, (5 / 11 : ℝ) * (J.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, (p : ℝ) * ∑ h ∈ Finset.range p,
            ((LargeSieve.residueCountNat J p h : ℝ) - (J.card : ℝ) / p) ^ 2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp_I, hp11, hpm⟩ := Finset.mem_filter.mp hp
          exact large_sieve_prime_term_ge (Finset.mem_filter.mp hp_I).2 hp11 hpm
      _ ≤ 2 * (k : ℝ) * (J.card : ℝ) := hLS_sub
  rcases eq_or_lt_of_le (Nat.zero_le J.card) with hJ0 | hJ_pos
  · change (J.card : ℝ) ≤ (44 / 5 : ℝ) * Real.sqrt (k : ℝ) * Real.log (N : ℝ)
    rw [← hJ0, Nat.cast_zero]; positivity
  · have hJR_pos : (0 : ℝ) < J.card := by exact_mod_cast hJ_pos
    have hdiv : (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) *
        ((5 / 11 : ℝ) * (J.card : ℝ) ^ 2) ≤ 2 * (k : ℝ) * (J.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hP_card_ge (by positivity)).trans hP_sum_ge
    have hdiv' := div_le_div_of_nonneg_right hdiv hJR_pos.le
    rw [show (1 / 2 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) *
          ((5 / 11 : ℝ) * (J.card : ℝ) ^ 2) / (J.card : ℝ) =
          (J.card : ℝ) * ((5 / 22 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ))) by
            field_simp [hJR_pos.ne']; ring,
      mul_div_cancel_right₀ _ hJR_pos.ne'] at hdiv'
    have hcoef_pos : 0 < (5 / 22 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)) := by positivity
    have hle := (le_div_iff₀ hcoef_pos).mpr hdiv'
    have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hk_sq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm
    have heq : 2 * (k : ℝ) / ((5 / 22 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ))) =
        (44 / 5 : ℝ) * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      calc
        2 * (k : ℝ) / ((5 / 22 : ℝ) * (Real.sqrt (k : ℝ) / Real.log (k : ℝ)))
          = (44 / 5 : ℝ) * ((Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) / Real.sqrt (k : ℝ)) *
              Real.log (k : ℝ) := by
              rw [← hk_sq]; field_simp [hlogk_pos.ne', hsqrt_ne]; ring
        _ = (44 / 5 : ℝ) * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
              rw [mul_div_cancel_right₀ _ hsqrt_ne]
    exact (hle.trans_eq heq).trans (mul_le_mul_of_nonneg_left hlogk_le_logN (by positivity))

/-- Sárközy's theorem: there exists $N_0 \in \mathbb{N}$ such that for all $N > N_0$,
$\frac{1}{700}\frac{N}{\log^2 N} < F(\mathcal{Q}_N)$. -/
theorem exists_erdosSquareCoverCost_gt_sarkozy :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N →
      (1 / 700 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ^ 2 < (erdosSquareCoverCost N : ℝ) := by
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, Real.exp 50 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (Real.exp 50)
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 700 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ^ 2 < (erdosSquareCoverCost N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 100, hev_log] with N hN100 hlogN
    obtain ⟨T, m, k, r, hcov, hcost⟩ := exists_isSquareArithProgCover_eq_cost (by omega : 1 ≤ N)
    rw [hcost]
    have hcov' := (isSquareArithProgCover_iff).mp hcov
    rcases hcov' with ⟨_, hm, _, hsub, _⟩
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 50) hlogN
    have hlt_sqrt : Real.sqrt (N : ℝ) < (N.sqrt : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' N)
    have hsqrt_ge : (9 / 10 : ℝ) * Real.sqrt (N : ℝ) ≤ (N.sqrt : ℝ) := by
      have h10 : (10 : ℝ) ≤ (N.sqrt : ℝ) := by exact_mod_cast Nat.le_sqrt'.mpr (by omega)
      linarith
    let Ishort := Finset.univ.filter (fun i : Fin T ↦ (k i : ℝ) ≤ 100 * Real.log (N : ℝ) ^ 2)
    let Ilong := Finset.univ.filter (fun i : Fin T ↦ 100 * Real.log (N : ℝ) ^ 2 < (k i : ℝ))
    have hsum_all : (N.sqrt : ℝ) ≤
        ∑ i ∈ Ishort, ((squareIndices N (m i) (r i) (k i)).card : ℝ) +
        ∑ i ∈ Ilong, ((squareIndices N (m i) (r i) (k i)).card : ℝ) := by
      have h1 : (N.sqrt : ℝ) ≤ ∑ i : Fin T, ((squareIndices N (m i) (r i) (k i)).card : ℝ) := by
        exact_mod_cast sqrt_le_sum_card_squareIndices hcov
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
        (fun i ↦ (k i : ℝ) ≤ 100 * Real.log (N : ℝ) ^ 2)
        (fun i ↦ ((squareIndices N (m i) (r i) (k i)).card : ℝ))
      have hIlong_eq :
          Finset.univ.filter (fun i : Fin T ↦ ¬ (k i : ℝ) ≤ 100 * Real.log (N : ℝ) ^ 2) =
            Ilong := by
        ext i; simp only [Ilong, Finset.mem_filter, not_le]
      rw [hIlong_eq] at hsplit
      linarith
    have hcost_cast : ((T * ∑ i : Fin T, k i : ℕ) : ℝ) = (T : ℝ) * ∑ i : Fin T, (k i : ℝ) := by
      push_cast; rfl
    rw [hcost_cast]
    by_cases hcase : (9 / 20 : ℝ) * Real.sqrt (N : ℝ) ≤
        ∑ i ∈ Ishort, ((squareIndices N (m i) (r i) (k i)).card : ℝ)
    · have hsum_k_ge : (9 / 20 : ℝ) * Real.sqrt (N : ℝ) ≤ ∑ i ∈ Ishort, (k i : ℝ) :=
        hcase.trans (Finset.sum_le_sum fun i _ ↦ by
          exact_mod_cast card_squareIndices_le N (m i) (r i) (k i))
      have hsum_k_le : ∑ i ∈ Ishort, (k i : ℝ) ≤
          (Ishort.card : ℝ) * (100 * Real.log (N : ℝ) ^ 2) :=
        (Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hIT : (Ishort.card : ℝ) ≤ T := by
        exact_mod_cast (Finset.card_le_univ Ishort).trans_eq (Fintype.card_fin T)
      have hsum_sub : ∑ i ∈ Ishort, (k i : ℝ) ≤ ∑ i : Fin T, (k i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hsq : ((9 / 20 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤
          100 * (((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) * Real.log (N : ℝ) ^ 2) := by
        calc
          ((9 / 20 : ℝ) * Real.sqrt (N : ℝ)) ^ 2
            ≤ (∑ i ∈ Ishort, (k i : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum_k_ge 2
          _ = (∑ i ∈ Ishort, (k i : ℝ)) * (∑ i ∈ Ishort, (k i : ℝ)) := sq _
          _ ≤ (∑ i : Fin T, (k i : ℝ)) * ((Ishort.card : ℝ) * (100 * Real.log (N : ℝ) ^ 2)) :=
              mul_le_mul hsum_sub hsum_k_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          _ ≤ (∑ i : Fin T, (k i : ℝ)) * ((T : ℝ) * (100 * Real.log (N : ℝ) ^ 2)) := by gcongr
          _ = 100 * (((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) * Real.log (N : ℝ) ^ 2) := by ring
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
      rw [div_lt_iff₀ (sq_pos_of_pos hlogN_pos)]
      have hNpos : (0 : ℝ) < N := by positivity
      linarith
    · have hlong_ge : (9 / 20 : ℝ) * Real.sqrt (N : ℝ) ≤
          ∑ i ∈ Ilong, ((squareIndices N (m i) (r i) (k i)).card : ℝ) := by linarith
      have hlong_le : ∑ i ∈ Ilong, ((squareIndices N (m i) (r i) (k i)).card : ℝ) ≤
          (44 / 5 : ℝ) * Real.log (N : ℝ) * ∑ i ∈ Ilong, Real.sqrt (k i : ℝ) := by
        calc
          ∑ i ∈ Ilong, ((squareIndices N (m i) (r i) (k i)).card : ℝ)
            ≤ ∑ i ∈ Ilong, (44 / 5 : ℝ) * Real.sqrt (k i : ℝ) * Real.log (N : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ card_squareIndices_large_sieve_le (hm i) hlogN
                (Finset.mem_filter.mp hi).2 (hsub i)
          _ = (44 / 5 : ℝ) * Real.log (N : ℝ) * ∑ i ∈ Ilong, Real.sqrt (k i : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hCS : (∑ i ∈ Ilong, Real.sqrt (k i : ℝ)) ^ 2 ≤
          (Ilong.card : ℝ) * ∑ i ∈ Ilong, (k i : ℝ) := by
        have h :=
          Finset.sum_mul_sq_le_sq_mul_sq Ilong (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (k i : ℝ))
        simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using h
      have hIT : (Ilong.card : ℝ) ≤ T := by
        exact_mod_cast (Finset.card_le_univ Ilong).trans_eq (Fintype.card_fin T)
      have hsum_sub : ∑ i ∈ Ilong, (k i : ℝ) ≤ ∑ i : Fin T, (k i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hsq : ((9 / 20 : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤
          (44 / 5 : ℝ) ^ 2 * (((T : ℝ) * ∑ i : Fin T, (k i : ℝ)) * Real.log (N : ℝ) ^ 2) := by
        have h1 := pow_le_pow_left₀ (by positivity) (hlong_ge.trans hlong_le) 2
        have h2 : ((44 / 5 : ℝ) * Real.log (N : ℝ) * ∑ i ∈ Ilong, Real.sqrt (k i : ℝ)) ^ 2 =
            ((44 / 5 : ℝ) ^ 2 * Real.log (N : ℝ) ^ 2) * (∑ i ∈ Ilong, Real.sqrt (k i : ℝ)) ^ 2 := by
          ring
        rw [h2] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul hIT hsum_sub
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg T)))
          (by positivity)).trans_eq (by ring))
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
      rw [div_lt_iff₀ (sq_pos_of_pos hlogN_pos)]
      have hNpos : (0 : ℝ) < N := by positivity
      linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨N₀, fun N hN ↦ hN₀ N hN.le⟩

end Papers.arxiv_2302_00408
