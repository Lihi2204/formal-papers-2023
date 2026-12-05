module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01865.HigherOrderConvexity

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Higher-Order Bohr-Mollerup Theory and Hurwitz Zeta Uniqueness

Formalizes the Marichal-Zenaïdi higher-order Bohr-Mollerup theorem for all $p \in \mathbb{N}$
(`marichalZenaidi_of_eventuallyPConvex`, `marichalZenaidi_of_eventuallyPConcave`), its
additive-uniqueness corollaries and all-$p$ non-vacuity witnesses, and the eventual-monotonicity
uniqueness characterization of the Hurwitz zeta function from Section 1 of Fox and Karamchedu
(`arXiv:2302.01865`), building on `Papers.arxiv_2302_01865.HigherOrderConvexity`.

## Main declarations

- `marichalZenaidi_of_eventuallyPConvex`, `marichalZenaidi_of_eventuallyPConcave`: Theorem 2
  (`thm:maintheorem`) for all $p \in \mathbb{N}$.
- `eq_add_of_marichalZenaidi_eventuallyPConvex`,
  `eq_add_of_marichalZenaidi_eventuallyPConcave`: additive-uniqueness corollaries of Theorem 2.
- `exists_marichalZenaidi_eventuallyPConvex`, `exists_marichalZenaidi_eventuallyPConcave`:
  non-vacuity witnesses for Theorem 2 for all $p \in \mathbb{N}$.
- `eventuallyMonotone_neg_rpow_solutions`, `exists_eventuallyMonotone_neg_rpow_solution`:
  Proposition 1 (`prop:HurwitzZetaUniqueness`) and its $\zeta(s, x)$ witness.
-/

public section

open Complex Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section MarichalZenaidi

private lemma sum_Ico_sub_of_le {M : Type*} [AddCommGroup M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (f (k + 1) - f k)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; abel

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, f j) = ∑ r ∈ Finset.range n, f (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Finset.sum_range_succ]

private lemma sum_range_eq_add_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n : ℕ}
    (hn : 0 < n) :
    (∑ k ∈ Finset.range n, f k) = f 0 + ∑ k ∈ Finset.Ico 1 n, f k := by
  rw [← Nat.Ico_zero_eq_range, ← Finset.sum_eq_sum_Ico_succ_bot hn]

private lemma marichalZenaidiApprox_succ_n (p : ℕ) (g : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    marichalZenaidiApprox p g (n + 1) x - marichalZenaidiApprox p g n x =
      newtonPoly p g (n : ℝ) ((n : ℝ) + x) - g ((n : ℝ) + x) := by
  simp only [marichalZenaidiApprox_def]
  rw [Finset.sum_Ico_succ_top hn]
  have hsum :
      (∑ j ∈ Finset.Icc 1 p,
        Ring.choose x j * iterForwardDiff (j - 1) g ((n + 1 : ℕ) : ℝ)) -
        (∑ j ∈ Finset.Icc 1 p, Ring.choose x j * iterForwardDiff (j - 1) g (n : ℝ)) =
      ∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r + 1) g (n : ℝ) := by
    rw [← Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel, ← mul_sub]
    congr 1
    rw [iterForwardDiff_succ, forwardDiff_def, Nat.cast_add, Nat.cast_one]
  have hnp : newtonPoly p g (n : ℝ) ((n : ℝ) + x) =
      g (n : ℝ) + ∑ r ∈ Finset.range p, Ring.choose x (r + 1) * iterForwardDiff (r +
        1) g (n : ℝ) := by
    have hsub : (n : ℝ) + x - (n : ℝ) = x := by ring
    simp only [newtonPoly_def, hsub]
    rw [Finset.sum_range_succ' (fun j ↦ Ring.choose x j * iterForwardDiff j g (n : ℝ)) p,
      Ring.choose_zero_right, iterForwardDiff_zero, one_mul, add_comm]
  linarith

private lemma marichalZenaidiApprox_add_one_x (p : ℕ) (g : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    marichalZenaidiApprox p g n (x + 1) - marichalZenaidiApprox p g n x =
      g x + (marichalZenaidiApprox p g (n + 1) x - marichalZenaidiApprox p g n x) -
        Ring.choose x p * iterForwardDiff p g (n : ℝ) := by
  have htele : (∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g ((k : ℝ) + (x + 1)))) -
      (∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g ((k : ℝ) + x))) =
      g (1 + x) - g ((n : ℝ) + x) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : ℕ, (g (k : ℝ) - g ((k : ℝ) + (x + 1))) - (g (k : ℝ) - g ((k : ℝ) + x)) =
        -(g (((k + 1 : ℕ) : ℝ) + x) - g ((k : ℝ) + x)) := fun k ↦ by push_cast; ring_nf
    simp_rw [hterm, Finset.sum_neg_distrib, sum_Ico_sub_of_le (fun k : ℕ ↦ g ((k : ℝ) + x)) hn]
    simp only [Nat.cast_one]
    ring
  have hchoose :
      (∑ j ∈ Finset.Icc 1 p,
        Ring.choose (x + 1) j * iterForwardDiff (j - 1) g (n : ℝ)) -
        (∑ j ∈ Finset.Icc 1 p, Ring.choose x j * iterForwardDiff (j - 1) g (n : ℝ)) =
      newtonPoly p g (n : ℝ) ((n : ℝ) + x) - Ring.choose x p * iterForwardDiff p g (n : ℝ) := by
    rw [← Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
    have hterm : ∀ r : ℕ,
        Ring.choose (x + 1) (r + 1) * iterForwardDiff (r + 1 - 1) g (n : ℝ) -
          Ring.choose x (r + 1) * iterForwardDiff (r + 1 - 1) g (n : ℝ) =
        Ring.choose x r * iterForwardDiff r g (n : ℝ) := fun r ↦ by
      rw [Nat.add_sub_cancel, ← sub_mul, Ring.choose_succ_succ]; ring
    simp_rw [hterm]
    have hsub : (n : ℝ) + x - (n : ℝ) = x := by ring
    simp only [newtonPoly_def, hsub, Finset.sum_range_succ]
    ring
  rw [marichalZenaidiApprox_succ_n p g hn x]
  simp only [marichalZenaidiApprox_def]
  have hg1 : g (1 + x) = g (x + 1) := by ring_nf
  linarith

private lemma marichalZenaidiApprox_at_one (p : ℕ) (g : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    marichalZenaidiApprox p g n 1 = if p = 0 then -g (n : ℝ) else 0 := by
  have htele : (∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g ((k : ℝ) + 1))) = g 1 - g (n : ℝ) := by
    have hterm : ∀ k : ℕ, g (k : ℝ) - g ((k : ℝ) + 1) = -(g (((k + 1 : ℕ) : ℝ)) - g (k : ℝ)) :=
      fun k ↦ by push_cast; ring
    simp_rw [hterm, Finset.sum_neg_distrib, sum_Ico_sub_of_le (fun k : ℕ ↦ g (k : ℝ)) hn]
    simp only [Nat.cast_one]
    ring
  simp only [marichalZenaidiApprox_def, htele]
  cases p with
  | zero => simp only [↓reduceIte, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.sum_empty]; ring
  | succ p =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sum_Icc_one_eq_sum_range]
    rw [Finset.sum_range_succ']
    have hzero : (∑ r ∈ Finset.range p,
        Ring.choose 1 (r + 1 + 1) * iterForwardDiff (r + 1 + 1 - 1) g (n : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hrc : Ring.choose (1 : ℝ) (r + 1 + 1) = 0 := by
        rw [← Nat.cast_one, Ring.choose_natCast]
        simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 1 + 1)]
      rw [hrc, zero_mul]
    rw [hzero, zero_add, Ring.choose_one_right, Nat.sub_self, iterForwardDiff_zero]
    ring

private lemma tendsto_marichalZenaidiApprox_one (p : ℕ) (g : ℝ → ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n 1) atTop (𝓝 0) := by
  cases p with
  | zero =>
    refine Filter.Tendsto.congr' ?_ (by simpa using hlim.neg)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [marichalZenaidiApprox_at_one 0 g hn, iterForwardDiff_zero]
  | succ p =>
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [marichalZenaidiApprox_at_one (p + 1) g hn]

private lemma tendsto_marichalZenaidiApprox_add_one (p : ℕ) (g : ℝ → ℝ)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0))
    {x L : ℝ} (hL : Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n (x + 1)) atTop (𝓝 (L + g x)) := by
  have hL1 : Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g (n + 1) x) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hlim' :
      Tendsto (fun n : ℕ ↦ Ring.choose x p * iterForwardDiff p g (n : ℝ)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (Ring.choose x p)
  have hcomb := ((hL.add (tendsto_const_nhds (x := g x))).add (hL1.sub hL)).sub hlim'
  simp only [sub_self, add_zero, sub_zero] at hcomb
  refine Filter.Tendsto.congr' ?_ hcomb
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hd := marichalZenaidiApprox_add_one_x p g hn x
  linarith

private lemma tendsto_marichalZenaidiApprox_Ioo {p : ℕ} {M : ℝ} {g : ℝ → ℝ}
    (hg : IsPConvexOn p (Ioi M) g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 L) := by
  let N₀ : ℕ := Nat.floor M + 2
  have hN₀_gt : M + 1 < (N₀ : ℝ) := by
    have hlt : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
    simp only [N₀, Nat.cast_add, Nat.cast_ofNat]
    linarith
  cases p with
  | zero =>
    have hmon : MonotoneOn g (Ioi M) := (isPConvexOn_zero_iff (Ioi M) g).mp hg
    have hstep_le : ∀ n ≥ N₀, 0 ≤ g ((n : ℝ) + x) - g (n : ℝ) ∧
        g ((n : ℝ) + x) - g (n : ℝ) ≤ g (((n + 1 : ℕ) : ℝ)) - g (n : ℝ) := by
      intro n hn
      have hnM : M < (n : ℝ) := by
        have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
      have h1 : g (n : ℝ) ≤ g ((n : ℝ) + x) :=
        hmon hnM (by rw [Set.mem_Ioi]; linarith) (by linarith)
      have h2 : g ((n : ℝ) + x) ≤ g (((n + 1 : ℕ) : ℝ)) := by
        refine hmon (by rw [Set.mem_Ioi]; linarith) (by rw [Set.mem_Ioi]; push_cast; linarith) ?_
        push_cast; linarith
      exact ⟨sub_nonneg.mpr h1, sub_le_sub_right h2 _⟩
    have hant : Antitone (fun k : ℕ ↦ marichalZenaidiApprox 0 g (N₀ + k) x) := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      have hd := marichalZenaidiApprox_succ_n 0 g (by omega : 1 ≤ N₀ + k) x
      rw [newtonPoly_zero] at hd
      have hle := (hstep_le (N₀ + k) (Nat.le_add_right N₀ k)).1
      have hcast : N₀ + (k + 1) = N₀ + k + 1 := by omega
      rw [hcast]; linarith
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ marichalZenaidiApprox 0 g (N₀ + k) x) := by
      refine ⟨marichalZenaidiApprox 0 g N₀ x + g (N₀ : ℝ), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hsum : marichalZenaidiApprox 0 g N₀ x - marichalZenaidiApprox 0 g (N₀ + k) x =
          ∑ r ∈ Finset.Ico N₀ (N₀ + k), (g ((r : ℝ) + x) - g (r : ℝ)) := by
        have hcongr : (∑ r ∈ Finset.Ico N₀ (N₀ + k), (g ((r : ℝ) + x) - g (r : ℝ))) =
            ∑ r ∈ Finset.Ico N₀ (N₀ + k),
              -(marichalZenaidiApprox 0 g (r + 1) x - marichalZenaidiApprox 0 g r x) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 : 1 ≤ r := by have := (Finset.mem_Ico.mp hr).1; omega
          have hd := marichalZenaidiApprox_succ_n 0 g hr1 x
          rw [newtonPoly_zero] at hd
          linarith
        rw [hcongr, Finset.sum_neg_distrib,
          sum_Ico_sub_of_le (fun r : ℕ ↦ marichalZenaidiApprox 0 g r x) (Nat.le_add_right N₀ k)]
        ring
      have hub : (∑ r ∈ Finset.Ico N₀ (N₀ + k), (g ((r : ℝ) + x) - g (r : ℝ))) ≤
          -g (N₀ : ℝ) := by
        calc (∑ r ∈ Finset.Ico N₀ (N₀ + k), (g ((r : ℝ) + x) - g (r : ℝ)))
            ≤ ∑ r ∈ Finset.Ico N₀ (N₀ + k), (g (((r + 1 : ℕ) : ℝ)) - g (r : ℝ)) :=
              Finset.sum_le_sum fun r hr ↦ (hstep_le r (Finset.mem_Ico.mp hr).1).2
          _ = g ((N₀ + k : ℕ) : ℝ) - g (N₀ : ℝ) :=
              sum_Ico_sub_of_le (fun r : ℕ ↦ g (r : ℝ)) (Nat.le_add_right N₀ k)
          _ ≤ -g (N₀ : ℝ) := by
              have hnp : g ((N₀ + k : ℕ) : ℝ) ≤ 0 :=
                iterForwardDiff_nonpos_of_isPConvexOn hg hlim (by
                  have : (N₀ : ℝ) ≤ ((N₀ + k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N₀ k)
                  linarith)
              linarith
      linarith
    refine ⟨⨅ k : ℕ, marichalZenaidiApprox 0 g (N₀ + k) x, ?_⟩
    rw [← tendsto_add_atTop_iff_nat N₀]
    simpa [Nat.add_comm] using tendsto_atTop_ciInf hant hbdd
  | succ m =>
    let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ m * marichalZenaidiApprox (m + 1) g n x
    have hstep_a : ∀ n ≥ 1, a (n + 1) - a n =
        (-1 : ℝ) ^ (m + 1) *
          (g ((n : ℝ) + x) - newtonPoly (m + 1) g (n : ℝ) ((n : ℝ) + x)) := by
      intro n hn
      simp only [a, ← mul_sub, marichalZenaidiApprox_succ_n (m + 1) g hn x, pow_succ]
      ring
    have hmono_a : Monotone (fun k : ℕ ↦ a (N₀ + k)) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      have hd := hstep_a (N₀ + k) (by omega)
      have hnM : M + 1 < ((N₀ + k : ℕ) : ℝ) := by
        have : (N₀ : ℝ) ≤ ((N₀ + k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N₀ k)
        linarith
      have hlow := (newtonPoly_remainder_sandwich hg hnM hx0 hx1).1
      have hcast : N₀ + (k + 1) = N₀ + k + 1 := by omega
      rw [hcast]; linarith
    have hbdd_a : BddAbove (Set.range fun k : ℕ ↦ a (N₀ + k)) := by
      let C : ℝ := (-1 : ℝ) ^ m * Ring.choose x (m + 1)
      have hC_pos : 0 < C := sign_ringChoose_Ioo hx0 hx1 m
      refine ⟨a N₀ + C * (-iterForwardDiff (m + 1) g ((N₀ : ℝ) - 1)), ?_⟩
      rintro _ ⟨k, rfl⟩
      have htele : (∑ r ∈ Finset.Ico N₀ (N₀ + k), iterForwardDiff (m + 2) g ((r : ℝ) - 1)) =
          iterForwardDiff (m + 1) g (((N₀ + k : ℕ) : ℝ) - 1) -
            iterForwardDiff (m + 1) g ((N₀ : ℝ) - 1) := by
        have hterm : ∀ r : ℕ, iterForwardDiff (m + 2) g ((r : ℝ) - 1) =
            iterForwardDiff (m + 1) g (((r + 1 : ℕ) : ℝ) - 1) -
              iterForwardDiff (m + 1) g ((r : ℝ) - 1) := by
          intro r; rw [iterForwardDiff_succ, forwardDiff_def]; push_cast; ring_nf
        simp_rw [hterm]
        exact sum_Ico_sub_of_le (fun r : ℕ ↦ iterForwardDiff (m + 1) g ((r : ℝ) - 1))
          (Nat.le_add_right N₀ k)
      have hub : a (N₀ + k) - a N₀ ≤ C * (-iterForwardDiff (m + 1) g ((N₀ : ℝ) - 1)) := by
        calc a (N₀ + k) - a N₀
            = ∑ r ∈ Finset.Ico N₀ (N₀ + k), (a (r + 1) - a r) :=
              (sum_Ico_sub_of_le a (Nat.le_add_right N₀ k)).symm
          _ ≤ ∑ r ∈ Finset.Ico N₀ (N₀ + k),
                C * iterForwardDiff (m + 2) g ((r : ℝ) - 1) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hr0 := (Finset.mem_Ico.mp hr).1
              have hrM : M + 1 < (r : ℝ) := by
                have : (N₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr0; linarith
              rw [hstep_a r (by omega)]
              exact (newtonPoly_remainder_sandwich hg hrM hx0 hx1).2
          _ = C * (iterForwardDiff (m + 1) g (((N₀ + k : ℕ) : ℝ) - 1) -
                iterForwardDiff (m + 1) g ((N₀ : ℝ) - 1)) := by
              rw [← Finset.mul_sum, htele]
          _ ≤ C * (-iterForwardDiff (m + 1) g ((N₀ : ℝ) - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
              have hnp : iterForwardDiff (m + 1) g (((N₀ + k : ℕ) : ℝ) - 1) ≤ 0 := by
                have hcast : (((N₀ + k : ℕ) : ℝ) - 1) = ((N₀ + k - 1 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub (by omega), Nat.cast_one]
                rw [hcast]
                refine iterForwardDiff_nonpos_of_isPConvexOn hg hlim ?_
                have : ((N₀ - 1 : ℕ) : ℝ) ≤ ((N₀ + k - 1 : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (by omega)
                rw [Nat.cast_sub (by omega), Nat.cast_one] at this
                linarith
              linarith
      linarith
    have hlim_a : Tendsto a atTop (𝓝 (⨆ k : ℕ, a (N₀ + k))) := by
      rw [← tendsto_add_atTop_iff_nat N₀]
      simpa [Nat.add_comm] using tendsto_atTop_ciSup hmono_a hbdd_a
    refine ⟨(-1 : ℝ) ^ m * (⨆ k : ℕ, a (N₀ + k)), ?_⟩
    refine (hlim_a.const_mul ((-1 : ℝ) ^ m)).congr fun n ↦ ?_
    simp only [a, ← mul_assoc]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq, one_mul]

private lemma tendsto_marichalZenaidiApprox_Ioi {p : ℕ} {M : ℝ} {g : ℝ → ℝ}
    (hg : IsPConvexOn p (Ioi M) g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0)) :
    ∀ x > 0, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 L) := by
  have hind : ∀ (k : ℕ) (x : ℝ), 0 < x → Nat.floor x = k →
      ∃ L : ℝ, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 L) := by
    intro k
    induction k with
    | zero =>
      intro x hx hfl
      exact tendsto_marichalZenaidiApprox_Ioo hg hlim hx (Nat.floor_eq_zero.mp hfl)
    | succ k ih =>
      intro x hx hfl
      have h1 : 1 ≤ Nat.floor x := by omega
      have hx_ge : (1 : ℝ) ≤ x := by simpa using (Nat.le_floor_iff hx.le).mp h1
      rcases eq_or_lt_of_le hx_ge with rfl | hx_gt
      · exact ⟨0, tendsto_marichalZenaidiApprox_one p g hlim⟩
      · have hx' : 0 < x - 1 := sub_pos.mpr hx_gt
        have hfl' : Nat.floor (x - 1) = k := by
          have : Nat.floor (x - 1) + 1 = Nat.floor x := by
            rw [← Nat.floor_add_one hx'.le, sub_add_cancel]
          omega
        obtain ⟨L, hL⟩ := ih (x - 1) hx' hfl'
        refine ⟨L + g (x - 1), ?_⟩
        simpa [sub_add_cancel] using tendsto_marichalZenaidiApprox_add_one p g hlim hL
  exact fun x hx ↦ hind (Nat.floor x) x hx rfl

private lemma dividedDiff_marichalZenaidiApprox_nonpos {p : ℕ} {M : ℝ} {g : ℝ → ℝ}
    (hg : IsPConvexOn p (Ioi M) g) (n : ℕ)
    {x : Fin (p + 2) → ℝ} (hx : StrictMono x) (hxM : ∀ i, x i ∈ Ioi M) :
    dividedDiff x (marichalZenaidiApprox p g n) ≤ 0 := by
  let Q : ℝ → ℝ := fun u ↦ (∑ k ∈ Finset.Ico 1 n, g (k : ℝ)) +
    ∑ j ∈ Finset.Icc 1 p, Ring.choose u j * iterForwardDiff (j - 1) g (n : ℝ)
  have hQ_zero : dividedDiff x Q = 0 := by
    let c : ℕ → ℝ := fun j ↦ if j = 0 then 0 else iterForwardDiff (j - 1) g (n : ℝ)
    have hQ_eq : Q = fun t ↦ (∑ k ∈ Finset.Ico 1 n, g (k : ℝ)) +
        ∑ j ∈ Finset.range (p + 1), Ring.choose (t - 0) j * c j := by
      ext t
      simp only [Q, sub_zero, c]
      rw [Finset.sum_range_succ']
      simp only [ite_true, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, sum_Icc_one_eq_sum_range]
    rw [hQ_eq]
    exact dividedDiff_add_sum_ringChoose_eq_zero _ 0 c hx.injective
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdecomp0 : ∀ u : ℝ, marichalZenaidiApprox p g 0 u = Q u - g u := by
      intro u
      simp only [marichalZenaidiApprox_def, Q, Finset.Ico_eq_empty (by decide : ¬ (1 : ℕ) < 0),
        Finset.sum_empty]
      ring_nf
    have hd0 :
        dividedDiff x (marichalZenaidiApprox p g 0) = dividedDiff x Q - dividedDiff x g := by
      simp only [Lagrange.dividedDiff_apply, hdecomp0, sub_mul, Finset.sum_sub_distrib]
    rw [hd0, hQ_zero, zero_sub, neg_nonpos]
    exact dividedDiff_nonneg_of_isPConvexOn hg hx.injective hxM
  · have hdecomp : ∀ u : ℝ, marichalZenaidiApprox p g n u =
        Q u - ∑ k ∈ Finset.range n, g ((k : ℝ) + u) := by
      intro u
      simp only [marichalZenaidiApprox_def, Q,
        sum_range_eq_add_Ico (fun k ↦ g ((k : ℝ) + u)) hn, Nat.cast_zero, zero_add,
        Finset.sum_sub_distrib]
      have hcomm : (∑ k ∈ Finset.Ico 1 n, g ((k : ℝ) + u)) =
          ∑ k ∈ Finset.Ico 1 n, g (u + (k : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      rw [hcomm]
      ring
    have hd_eq : dividedDiff x (marichalZenaidiApprox p g n) =
        dividedDiff x Q - ∑ k ∈ Finset.range n, dividedDiff (fun i ↦ (k : ℝ) + x i) g := by
      simp only [Lagrange.dividedDiff_apply, hdecomp, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    rw [hd_eq, hQ_zero, zero_sub, neg_nonpos]
    refine Finset.sum_nonneg fun k _ ↦ dividedDiff_nonneg_of_isPConvexOn hg ?_ ?_
    · intro i j hij; exact hx.injective (add_left_cancel hij)
    · intro i
      have hi : M < x i := hxM i
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      rw [Set.mem_Ioi]; linarith

private lemma iterForwardDiff_succ_inner (p : ℕ) (f : ℝ → ℝ) :
    iterForwardDiff (p + 1) f = iterForwardDiff p (forwardDiff f) :=
  Function.iterate_succ_apply (fwdDiff (1 : ℝ)) p f

private lemma iterForwardDiff_neg (r : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    iterForwardDiff r (-f) y = -iterForwardDiff r f y := by
  induction r generalizing y with
  | zero => rfl
  | succ r ih =>
    simp only [iterForwardDiff_succ, forwardDiff_def, ih]
    ring

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma forwardDiff_iter_eq_of_eqOn_Ioi {f g : ℝ → ℝ}
    (hfg : ∀ x > 0, f x = g x) :
    ∀ (r : ℕ) {x : ℝ}, 0 < x → iterForwardDiff r f x = iterForwardDiff r g x
  | 0, _, hx => hfg _ hx
  | r + 1, x, hx => by
    rw [iterForwardDiff_succ, iterForwardDiff_succ, forwardDiff_def, forwardDiff_def,
      forwardDiff_iter_eq_of_eqOn_Ioi hfg r (by linarith : 0 < x + 1),
      forwardDiff_iter_eq_of_eqOn_Ioi hfg r hx]

private lemma marichalZenaidiApprox_uniq_id {p : ℕ} {f g : ℝ → ℝ}
    (hdiff : ∀ x > 0, forwardDiff f x = g x) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    f ((n : ℝ) + x) - newtonPoly p f (n : ℝ) ((n : ℝ) + x) =
      (f x - f 1) - marichalZenaidiApprox p g n x := by
  have hind : ∀ m : ℕ, 1 ≤ m → f ((m : ℝ) + x) - f (m : ℝ) =
      (f x - f 1) + g x - ∑ k ∈ Finset.Ico 1 m, (g (k : ℝ) - g ((k : ℝ) + x)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h1 := hdiff x hx
      rw [forwardDiff_def] at h1
      simp only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, sub_zero]
      rw [add_comm 1 x]
      linarith
    | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmx_pos : (0 : ℝ) < (m : ℝ) + x := by linarith
      have hd1 := hdiff ((m : ℝ) + x) hmx_pos
      have hd2 := hdiff (m : ℝ) hm_pos
      rw [forwardDiff_def] at hd1 hd2
      rw [Finset.sum_Ico_succ_top hm]
      push_cast
      rw [show (m : ℝ) + 1 + x = (m : ℝ) + x + 1 by ring]
      linarith
  have hnp : newtonPoly p f (n : ℝ) ((n : ℝ) + x) =
      f (n : ℝ) + ∑ j ∈ Finset.Icc 1 p, Ring.choose x j * iterForwardDiff (j - 1) g (n : ℝ) := by
    have hsub : (n : ℝ) + x - (n : ℝ) = x := by ring
    simp only [newtonPoly_def, hsub]
    rw [Finset.sum_range_succ' (fun j ↦ Ring.choose x j * iterForwardDiff j f (n : ℝ)) p,
      Ring.choose_zero_right, iterForwardDiff_zero, one_mul, add_comm, sum_Icc_one_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel]
    congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [iterForwardDiff_succ_inner]
    exact forwardDiff_iter_eq_of_eqOn_Ioi hdiff r hn_pos
  have hm_n := hind n hn
  simp only [marichalZenaidiApprox_def, hnp]
  linarith

private lemma eq_add_of_forwardDiff_eq {f₁ f₂ : ℝ → ℝ}
    (hdiff : ∀ x > 0, forwardDiff f₁ x = forwardDiff f₂ x)
    (hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, f₁ x = f₁ 1 + f₂ x) (hf₂_one : f₂ 1 = 0) :
    ∀ x > 0, f₁ x = f₁ 1 + f₂ x := by
  have hind : ∀ (k : ℕ) (x : ℝ), 0 < x → Nat.floor x = k → f₁ x = f₁ 1 + f₂ x := by
    intro k
    induction k with
    | zero =>
      intro x hx hfl
      exact hIoo x ⟨hx, Nat.floor_eq_zero.mp hfl⟩
    | succ k ih =>
      intro x hx hfl
      have h1 : 1 ≤ Nat.floor x := by omega
      have hx_ge : (1 : ℝ) ≤ x := by simpa using (Nat.le_floor_iff hx.le).mp h1
      rcases eq_or_lt_of_le hx_ge with rfl | hx_gt
      · simp [hf₂_one]
      · have hx' : 0 < x - 1 := sub_pos.mpr hx_gt
        have hfl' : Nat.floor (x - 1) = k := by
          have : Nat.floor (x - 1) + 1 = Nat.floor x := by
            rw [← Nat.floor_add_one hx'.le, sub_add_cancel]
          omega
        have hprev := ih (x - 1) hx' hfl'
        have hd := hdiff (x - 1) hx'
        simp only [forwardDiff_def, sub_add_cancel] at hd
        linarith
  exact fun x hx ↦ hind (Nat.floor x) x hx rfl

/-- Theorem 2 (`thm:maintheorem`, Marichal–Zenaïdi, convex-input half)
for all $p \in \mathbb{N}$. -/
theorem marichalZenaidi_of_eventuallyPConvex {p : ℕ} {g : ℝ → ℝ}
    (hg : EventuallyPConvex p g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0)) :
    (∃ f₀ : ℝ → ℝ, EventuallyPConcave p f₀ ∧ (∀ x > 0, forwardDiff f₀ x = g x) ∧
      ∀ x > 0, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 (f₀ x))) ∧
    (∀ f : ℝ → ℝ, EventuallyPConcave p f → (∀ x > 0, forwardDiff f x = g x) →
      ∃ c : ℝ, ∀ x > 0, Tendsto (fun n : ℕ ↦ c +
        marichalZenaidiApprox p g n x) atTop (𝓝 (f x))) := by
  rw [eventuallyPConvex_def] at hg
  obtain ⟨M, hM, hgM⟩ := hg
  let f₀ : ℝ → ℝ := fun x ↦ limUnder atTop (fun n : ℕ ↦ marichalZenaidiApprox p g n x)
  have hf₀_lim :
      ∀ x > 0, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 (f₀ x)) := by
    intro x hx
    obtain ⟨L, hL⟩ := tendsto_marichalZenaidiApprox_Ioi hgM hlim x hx
    simpa [f₀, hL.limUnder_eq] using hL
  have hf₀_diff : ∀ x > 0, forwardDiff f₀ x = g x := by
    intro x hx
    have hshift := tendsto_marichalZenaidiApprox_add_one p g hlim (hf₀_lim x hx)
    have heq := tendsto_nhds_unique (hf₀_lim (x + 1) (by linarith)) hshift
    rw [forwardDiff_def]; linarith
  have hf₀_conc : EventuallyPConcave p f₀ := by
    rw [eventuallyPConcave_def]
    refine ⟨M, hM, ?_⟩
    rw [isPConcaveOn_def]
    refine ⟨by omega, fun x hx hxM ↦ ?_⟩
    let x' : Fin (p + 2) → ℝ := fun i ↦ x (Fin.cast (by omega) i)
    have hx' : StrictMono x' := fun i j hij ↦ hx (by simpa using hij)
    have hx'M : ∀ i, x' i ∈ Ioi M := fun i ↦ hxM _
    have hlim_dd : Tendsto (fun n : ℕ ↦ dividedDiff x' (marichalZenaidiApprox p g n))
        atTop (𝓝 (dividedDiff x' f₀)) := by
      simp only [Lagrange.dividedDiff_apply]
      refine tendsto_finset_sum' _ fun i _ ↦ ?_
      refine Tendsto.mul_const _ (hf₀_lim (x' i) ?_)
      have : M < x' i := hx'M i
      linarith
    have hle : dividedDiff x' f₀ ≤ 0 :=
      le_of_tendsto' hlim_dd fun n ↦ dividedDiff_marichalZenaidiApprox_nonpos hgM n hx' hx'M
    simpa [x'] using hle
  refine ⟨⟨f₀, hf₀_conc, hf₀_diff, hf₀_lim⟩, ?_⟩
  intro f hf hdiff
  rw [eventuallyPConcave_def] at hf
  obtain ⟨M', hM', hfM'⟩ := hf
  have hconv_neg : IsPConvexOn p (Ioi M') (-f) := (isPConvexOn_neg_iff p (Ioi M') f).mpr hfM'
  have hf₀_one : f₀ 1 = 0 :=
    tendsto_nhds_unique (hf₀_lim 1 zero_lt_one) (tendsto_marichalZenaidiApprox_one p g hlim)
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, f x = f 1 + f₀ x := by
    rintro x ⟨hx0, hx1⟩
    let N₁ : ℕ := Nat.floor M' + 2
    have hN₁_gt : M' + 1 < (N₁ : ℝ) := by
      have hlt : M' < (Nat.floor M' : ℝ) + 1 := Nat.lt_floor_add_one M'
      simp only [N₁, Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hrem_zero : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + x) - newtonPoly p f (n : ℝ) ((n : ℝ) + x))
        atTop (𝓝 0) := by
      cases p with
      | zero =>
        have hant : AntitoneOn f (Ioi M') := (isPConcaveOn_zero_iff (Ioi M') f).mp hfM'
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
          have hnM' : M' < (n : ℝ) := by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have hd := hdiff (n : ℝ) (by linarith)
          rw [forwardDiff_def] at hd
          have hle := hant (by rw [Set.mem_Ioi]; linarith)
            (by rw [Set.mem_Ioi]; linarith) (by linarith : (n : ℝ) + x ≤ (n : ℝ) + 1)
          rw [iterForwardDiff_zero, newtonPoly_zero]
          linarith
        · filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
          have hnM' : M' < (n : ℝ) := by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
          have hle := hant hnM' (by rw [Set.mem_Ioi]; linarith) (by linarith : (n : ℝ) ≤
            (n : ℝ) + x)
          rw [newtonPoly_zero]
          linarith
      | succ m =>
        let C : ℝ := (-1 : ℝ) ^ m * Ring.choose x (m + 1)
        have hlim_sub : Tendsto (fun n : ℕ ↦ C * (-iterForwardDiff (m + 1) g ((n : ℝ) - 1)))
            atTop (𝓝 0) := by
          have ht2 :
              Tendsto (fun n : ℕ ↦ iterForwardDiff (m + 1) g ((n : ℝ) - 1)) atTop (𝓝 0) := by
            rw [← tendsto_add_atTop_iff_nat 1]
            refine hlim.congr fun n ↦ ?_
            push_cast; ring_nf
          simpa using ht2.neg.const_mul C
        have hsand_lim : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ (m + 1) *
            (-f ((n : ℝ) + x) - newtonPoly (m + 1) (-f) (n : ℝ) ((n : ℝ) + x)))
            atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sub ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
            have hnM' : M' + 1 < (n : ℝ) := by
              have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
            exact (newtonPoly_remainder_sandwich hconv_neg hnM' hx0 hx1).1
          · filter_upwards [Filter.eventually_ge_atTop N₁] with n hn
            have hnM' : M' + 1 < (n : ℝ) := by
              have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
            have hhigh := (newtonPoly_remainder_sandwich hconv_neg hnM' hx0 hx1).2
            have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            have hiter_neg : iterForwardDiff (m + 2) (-f) ((n : ℝ) - 1) =
                -iterForwardDiff (m + 1) g ((n : ℝ) - 1) := by
              rw [iterForwardDiff_neg, iterForwardDiff_succ_inner]
              congr 1
              exact forwardDiff_iter_eq_of_eqOn_Ioi hdiff (m + 1) hn1_pos
            rwa [hiter_neg] at hhigh
        have hmul := hsand_lim.const_mul (-((-1 : ℝ) ^ (m + 1)))
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ ?_
        rw [newtonPoly_neg]
        have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hmul_eq :
            (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) *
              (-f ((n : ℝ) + x) - -newtonPoly (m + 1) f (n : ℝ) ((n : ℝ) + x))) =
            ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
              (-f ((n : ℝ) + x) + newtonPoly (m + 1) f (n : ℝ) ((n : ℝ) + x)) := by ring
        rw [neg_mul, hmul_eq, hsq, one_mul]
        ring
    have hlim_lhs :
        Tendsto (fun n : ℕ ↦ f 1 + marichalZenaidiApprox p g n x) atTop (𝓝 (f x)) := by
      have hsub := tendsto_const_nhds (x := f x).sub hrem_zero
      rw [sub_zero] at hsub
      refine Filter.Tendsto.congr' ?_ hsub
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hid := marichalZenaidiApprox_uniq_id (p := p) hdiff hn hx0
      linarith
    exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.add (hf₀_lim x hx0))
  have heq_all := eq_add_of_forwardDiff_eq (fun x hx ↦ by rw [hdiff x hx, hf₀_diff x hx])
    hIoo hf₀_one
  refine ⟨f 1, fun x hx ↦ ?_⟩
  rw [heq_all x hx]
  exact tendsto_const_nhds.add (hf₀_lim x hx)

/-- Theorem 2 (`thm:maintheorem`, Marichal–Zenaïdi, concave-input half)
for all $p \in \mathbb{N}$. -/
theorem marichalZenaidi_of_eventuallyPConcave {p : ℕ} {g : ℝ → ℝ}
    (hg : EventuallyPConcave p g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0)) :
    (∃ f₀ : ℝ → ℝ, EventuallyPConvex p f₀ ∧ (∀ x > 0, forwardDiff f₀ x = g x) ∧
      ∀ x > 0, Tendsto (fun n : ℕ ↦ marichalZenaidiApprox p g n x) atTop (𝓝 (f₀ x))) ∧
    (∀ f : ℝ → ℝ, EventuallyPConvex p f → (∀ x > 0, forwardDiff f x = g x) →
      ∃ c : ℝ, ∀ x > 0, Tendsto (fun n : ℕ ↦ c +
        marichalZenaidiApprox p g n x) atTop (𝓝 (f x))) := by
  have hg' : EventuallyPConvex p (-g) := (eventuallyPConvex_neg_iff p g).mpr hg
  have happrox_neg : ∀ (n : ℕ) (x : ℝ),
      marichalZenaidiApprox p (-g) n x = -marichalZenaidiApprox p g n x := by
    intro n x
    simp only [marichalZenaidiApprox_def, Pi.neg_apply, iterForwardDiff_neg, sub_neg_eq_add,
      mul_neg, Finset.sum_neg_distrib]
    have hsum : (∑ k ∈ Finset.Ico 1 n, (-g (k : ℝ) + g ((k : ℝ) + x))) =
        -∑ k ∈ Finset.Ico 1 n, (g (k : ℝ) - g (x + (k : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm x (k : ℝ)]
      ring
    rw [hsum]
    ring_nf
  have hlim' : Tendsto (fun n : ℕ ↦ iterForwardDiff p (-g) (n : ℝ)) atTop (𝓝 0) := by
    simpa [iterForwardDiff_neg] using hlim.neg
  obtain ⟨⟨f₀', hf₀'_conc, hf₀'_diff, hf₀'_lim⟩, huniq'⟩ :=
    marichalZenaidi_of_eventuallyPConvex hg' hlim'
  refine ⟨⟨-f₀', (eventuallyPConvex_neg_iff p f₀').mpr hf₀'_conc,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · have hd := hf₀'_diff x hx
    simp only [forwardDiff_def, Pi.neg_apply] at hd ⊢
    linarith
  · simpa [happrox_neg] using (hf₀'_lim x hx).neg
  · intro f hf hdiff
    have hf' : EventuallyPConcave p (-f) :=
      (eventuallyPConvex_neg_iff p (-f)).mp (by simpa using hf)
    have hdiff' : ∀ x > 0, forwardDiff (-f) x = (-g) x := by
      intro x hx
      have hd := hdiff x hx
      simp only [forwardDiff_def, Pi.neg_apply] at hd ⊢
      linarith
    obtain ⟨c', hc'⟩ := huniq' (-f) hf' hdiff'
    refine ⟨-c', fun x hx ↦ ?_⟩
    simpa [happrox_neg, neg_add_rev, add_comm] using (hc' x hx).neg

/-- Additive-uniqueness corollary of `marichalZenaidi_of_eventuallyPConvex`: any two eventually
$p$-concave solutions to $\Delta f(x) = g(x)$ on $(0, \infty)$ differ by a constant. -/
theorem eq_add_of_marichalZenaidi_eventuallyPConvex {p : ℕ} {g : ℝ → ℝ}
    (hg : EventuallyPConvex p g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : EventuallyPConcave p f₁) (hf₂ : EventuallyPConcave p f₂)
    (hdiff₁ : ∀ x > 0, forwardDiff f₁ x = g x)
    (hdiff₂ : ∀ x > 0, forwardDiff f₂ x = g x) :
    ∃ c : ℝ, ∀ x > 0, f₁ x = c + f₂ x := by
  obtain ⟨⟨f₀, _, _, hf₀_lim⟩, huniq⟩ := marichalZenaidi_of_eventuallyPConvex hg hlim
  obtain ⟨c₁, hc₁⟩ := huniq f₁ hf₁ hdiff₁
  obtain ⟨c₂, hc₂⟩ := huniq f₂ hf₂ hdiff₂
  refine ⟨c₁ - c₂, fun x hx ↦ ?_⟩
  have heq₁ : f₁ x = c₁ + f₀ x :=
    tendsto_nhds_unique (hc₁ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
  have heq₂ : f₂ x = c₂ + f₀ x :=
    tendsto_nhds_unique (hc₂ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
  linarith

/-- Additive-uniqueness corollary of `marichalZenaidi_of_eventuallyPConcave`: any two eventually
$p$-convex solutions to $\Delta f(x) = g(x)$ on $(0, \infty)$ differ by a constant. -/
theorem eq_add_of_marichalZenaidi_eventuallyPConcave {p : ℕ} {g : ℝ → ℝ}
    (hg : EventuallyPConcave p g)
    (hlim : Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0))
    {f₁ f₂ : ℝ → ℝ} (hf₁ : EventuallyPConvex p f₁) (hf₂ : EventuallyPConvex p f₂)
    (hdiff₁ : ∀ x > 0, forwardDiff f₁ x = g x)
    (hdiff₂ : ∀ x > 0, forwardDiff f₂ x = g x) :
    ∃ c : ℝ, ∀ x > 0, f₁ x = c + f₂ x := by
  obtain ⟨⟨f₀, _, _, hf₀_lim⟩, huniq⟩ := marichalZenaidi_of_eventuallyPConcave hg hlim
  obtain ⟨c₁, hc₁⟩ := huniq f₁ hf₁ hdiff₁
  obtain ⟨c₂, hc₂⟩ := huniq f₂ hf₂ hdiff₂
  refine ⟨c₁ - c₂, fun x hx ↦ ?_⟩
  have heq₁ : f₁ x = c₁ + f₀ x :=
    tendsto_nhds_unique (hc₁ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
  have heq₂ : f₂ x = c₂ + f₀ x :=
    tendsto_nhds_unique (hc₂ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
  linarith

private lemma iterForwardDiff_eq_factorial_mul_dividedDiff (f : ℝ → ℝ) :
    ∀ (m : ℕ) (a : ℝ),
      iterForwardDiff m f a =
        (m.factorial : ℝ) * dividedDiff (fun k : Fin (m + 1) ↦ a + (k : ℝ)) f
  | 0, a => by simp [iterForwardDiff_zero]
  | m + 1, a => by
    have ih1 := iterForwardDiff_eq_factorial_mul_dividedDiff f m (a + 1)
    have ih0 := iterForwardDiff_eq_factorial_mul_dividedDiff f m a
    let x : Fin (m + 2) → ℝ := fun k ↦ a + (k : ℝ)
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      simp only [x, add_right_inj, Nat.cast_inj] at hij
      exact Fin.ext hij
    have hrec := Lagrange.sub_mul_dividedDiff_tail_init hx_inj f
    have htail : Fin.tail x = fun k : Fin (m + 1) ↦ (a + 1) + (k : ℝ) := by
      ext k; simp [x, Fin.tail]; ring
    have hinit : Fin.init x = fun k : Fin (m + 1) ↦ a + (k : ℝ) := by
      ext k; simp [x, Fin.init]
    have hsub : x (Fin.last (m + 1)) - x 0 = ((m + 1 : ℕ) : ℝ) := by
      simp [x]
    rw [htail, hinit, hsub] at hrec
    rw [iterForwardDiff_succ, forwardDiff_def, ih1, ih0, ← mul_sub, ← hrec,
      Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma iteratedDeriv_const_mul_rpow_Ioi (m : ℕ) (c s : ℝ) :
    ∀ t ∈ Ioi (0 : ℝ), iteratedDeriv m (fun x : ℝ ↦ c * x ^ s) t =
      c * (∏ i ∈ Finset.range m, (s - (i : ℝ))) * t ^ (s - (m : ℝ)) := by
  induction m with
  | zero =>
    intro t _
    simp
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun x : ℝ ↦ c * x ^ s) =ᶠ[𝓝 t]
        fun y : ℝ ↦ c * (∏ i ∈ Finset.range m, (s - (i : ℝ))) * y ^ (s - (m : ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) ih
    rw [hev.deriv_eq]
    have hd : HasDerivAt
        (fun y : ℝ ↦ c * (∏ i ∈ Finset.range m, (s - (i : ℝ))) * y ^ (s - (m : ℝ)))
        (c * (∏ i ∈ Finset.range m, (s - (i : ℝ))) *
          ((s - (m : ℝ)) * t ^ (s - (m : ℝ) - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).const_mul _
    rw [hd.deriv, Finset.prod_range_succ]
    push_cast
    ring_nf

private lemma prod_neg_two_sub (m : ℕ) :
    (∏ i ∈ Finset.range m, (-(2 : ℝ) - (i : ℝ))) =
      (-1 : ℝ) ^ m * ((m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ (m + 1), Nat.cast_mul]
    push_cast
    ring

private lemma contDiffOn_const_mul_rpow_Ioi (m : ℕ) (c s : ℝ) :
    ContDiffOn ℝ m (fun x : ℝ ↦ c * x ^ s) (Ioi (0 : ℝ)) :=
  contDiffOn_const.mul fun _ ht ↦
    (Real.contDiffAt_rpow_const_of_ne (Set.mem_Ioi.mp ht).ne').contDiffWithinAt

/-- Non-vacuity witness for `marichalZenaidi_of_eventuallyPConvex` for all $p \in \mathbb{N}$:
$g(x) = (-1)^{p + 1} x^{-2}$ is eventually $p$-convex, satisfies $\Delta^p g(n) \to 0$, and is
nonzero on $(0, \infty)$. -/
theorem exists_marichalZenaidi_eventuallyPConvex (p : ℕ) :
    ∃ g : ℝ → ℝ, EventuallyPConvex p g ∧
      Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0) ∧
      ∀ x > 0, g x ≠ 0 := by
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (p + 1) * x ^ (-(2 : ℝ))
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [eventuallyPConvex_def]
    refine ⟨0, le_rfl, ?_⟩
    rw [isPConvexOn_def]
    refine ⟨by omega, fun x hx hx0 ↦ ?_⟩
    let x' : Fin (p + 2) → ℝ := fun i ↦ x (Fin.cast (by omega) i)
    have hx' : StrictMono x' := fun i j hij ↦ hx (by simpa using hij)
    have hx'0 : ∀ i, x' i ∈ Ioi (0 : ℝ) := fun i ↦ hx0 _
    have hhg : dividedDiff x' g = Lagrange.hermiteGenocchi (p + 1) g x' :=
      Lagrange.dividedDiff_eq_hermiteGenocchi isOpen_Ioi (convex_Ioi (0 : ℝ))
        (contDiffOn_const_mul_rpow_Ioi (p + 1) ((-1 : ℝ) ^ (p + 1)) (-(2 : ℝ)))
        hx'0 hx'.injective
    have hsub : convexHull ℝ (Set.range x') ⊆ Ioi (0 : ℝ) :=
      convexHull_min (Set.range_subset_iff.mpr hx'0) (convex_Ioi (0 : ℝ))
    have hnonneg : ∀ u ∈ TauCeti.fullSimplex (p + 1),
        0 ≤ iteratedDeriv (p + 1) g (Lagrange.simplexBarycenter x' u) := by
      intro u hu
      have ht : Lagrange.simplexBarycenter x' u ∈ Ioi (0 : ℝ) :=
        hsub (Lagrange.simplexBarycenter_mem_convexHull x' hu)
      rw [iteratedDeriv_const_mul_rpow_Ioi (p + 1) ((-1 : ℝ) ^ (p + 1)) (-(2 : ℝ)) _ ht,
        prod_neg_two_sub (p + 1)]
      have hsq : (-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ (p + 1) * ((p + 2).factorial : ℝ)) =
          ((p + 2).factorial : ℝ) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hsq]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
    have heq_dd : dividedDiff x g = Lagrange.hermiteGenocchi (p + 1) g x' := by
      simpa [x'] using hhg
    rw [heq_dd, Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply]
    exact MeasureTheory.setIntegral_nonneg
      (TauCeti.isClosed_fullSimplex (p + 1)).measurableSet hnonneg
  · have hlim_pow : Tendsto
        (fun n : ℕ ↦ ((p + 1).factorial : ℝ) * (n : ℝ) ^ (-((p + 2 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < ((p + 2 : ℕ) : ℝ))).comp
        tendsto_natCast_atTop_atTop).const_mul (((p + 1).factorial : ℝ))
    refine squeeze_zero_norm' ?_ hlim_pow
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let x : Fin (p + 1) → ℝ := fun k ↦ (n : ℝ) + (k : ℝ)
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      simp only [x, add_right_inj, Nat.cast_inj] at hij
      exact Fin.ext hij
    have hx0 : ∀ i, x i ∈ Ioi (0 : ℝ) := fun i ↦ by
      rw [Set.mem_Ioi]; have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
    have hxIci : Set.range x ⊆ Ici (n : ℝ) := by
      rintro _ ⟨i, rfl⟩
      rw [Set.mem_Ici]; have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _; linarith
    have hsub : convexHull ℝ (Set.range x) ⊆ Ici (n : ℝ) :=
      convexHull_min hxIci (convex_Ici (n : ℝ))
    have hhg : dividedDiff x g = Lagrange.hermiteGenocchi p g x :=
      Lagrange.dividedDiff_eq_hermiteGenocchi isOpen_Ioi (convex_Ioi (0 : ℝ))
        (contDiffOn_const_mul_rpow_Ioi p ((-1 : ℝ) ^ (p + 1)) (-(2 : ℝ)))
        hx0 hx_inj
    have hbound : ∀ t ∈ convexHull ℝ (Set.range x),
        ‖iteratedDeriv p g t‖ ≤ ((p + 1).factorial : ℝ) * (n : ℝ) ^ (-((p + 2 : ℕ) : ℝ)) := by
      intro t ht
      have hnt : (n : ℝ) ≤ t := hsub ht
      have ht0 : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hn_pos hnt
      rw [iteratedDeriv_const_mul_rpow_Ioi p ((-1 : ℝ) ^ (p + 1)) (-(2 : ℝ)) t ht0,
        prod_neg_two_sub p]
      have hexp : -(2 : ℝ) - (p : ℝ) = -((p + 2 : ℕ) : ℝ) := by push_cast; ring
      have hsign : |(-1 : ℝ) ^ (p + 1) * ((-1 : ℝ) ^ p * ((p + 1).factorial : ℝ))| =
          ((p + 1).factorial : ℝ) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul,
          one_mul, Nat.abs_cast]
      rw [Real.norm_eq_abs, abs_mul, hsign, abs_of_nonneg (Real.rpow_nonneg ht0.le _), hexp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn_pos hnt (neg_nonpos.mpr (by positivity)))
        (Nat.cast_nonneg _)
    have hnorm := Lagrange.norm_hermiteGenocchi_le hbound
    rw [iterForwardDiff_eq_factorial_mul_dividedDiff g p (n : ℝ)]
    change ‖(p.factorial : ℝ) * dividedDiff x g‖ ≤ _
    rw [hhg, norm_mul, Real.norm_natCast]
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    calc (p.factorial : ℝ) * ‖Lagrange.hermiteGenocchi p g x‖
        ≤ (p.factorial : ℝ) *
            (((p + 1).factorial : ℝ) * (n : ℝ) ^ (-((p + 2 : ℕ) : ℝ)) / (p.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm hfac_pos.le
      _ = ((p + 1).factorial : ℝ) * (n : ℝ) ^ (-((p + 2 : ℕ) : ℝ)) := by
          field_simp
  · intro x hx
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.rpow_pos_of_pos hx _).ne'

/-- Non-vacuity witness for `marichalZenaidi_of_eventuallyPConcave` for all $p \in \mathbb{N}$:
$-g(x)$ for $g(x) = (-1)^{p + 1} x^{-2}$ is eventually $p$-concave, satisfies
$\Delta^p (-g)(n) \to 0$, and is nonzero on $(0, \infty)$. -/
theorem exists_marichalZenaidi_eventuallyPConcave (p : ℕ) :
    ∃ g : ℝ → ℝ, EventuallyPConcave p g ∧
      Tendsto (fun n : ℕ ↦ iterForwardDiff p g (n : ℝ)) atTop (𝓝 0) ∧
      ∀ x > 0, g x ≠ 0 := by
  obtain ⟨g, hg_conv, hg_lim, hg_ne⟩ := exists_marichalZenaidi_eventuallyPConvex p
  refine ⟨-g, (eventuallyPConvex_neg_iff p (-g)).mp (by simpa using hg_conv), ?_, ?_⟩
  · simpa [iterForwardDiff_neg] using hg_lim.neg
  · exact fun x hx ↦ neg_ne_zero.mpr (hg_ne x hx)

end MarichalZenaidi

section HurwitzZetaUniqueness

private lemma forwardDiff_hurwitzZetaR {s x : ℝ} (hx : 0 < x) :
    forwardDiff (hurwitzZetaR s) x = -(x ^ (-s)) := by
  simp only [forwardDiff_def, hurwitzZetaR_def]
  rw [hurwitzZetaReal_add_one (s : ℂ) hx, Complex.sub_re]
  have hcpow : (x : ℂ) ^ (-(s : ℂ)) = ((x ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le, Complex.ofReal_neg]
  rw [hcpow, Complex.ofReal_re]
  ring

private lemma hurwitzZetaR_antitone {s : ℝ} (hs : 1 < s) :
    AntitoneOn (hurwitzZetaR s) (Ioi 0) := by
  intro x hx y hy hxy
  rw [hurwitzZetaR_eq_tsum hs hx, hurwitzZetaR_eq_tsum hs hy]
  refine (hasSum_hurwitzZetaR hs hy).summable.tsum_le_tsum (fun n ↦ ?_)
    (hasSum_hurwitzZetaR hs hx).summable
  have hnx : 0 < (n : ℝ) + x := by have := Set.mem_Ioi.mp hx; positivity
  have hny : 0 < (n : ℝ) + y := by have := Set.mem_Ioi.mp hy; positivity
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hnx _)
    (Real.rpow_le_rpow hnx.le (by linarith) (by linarith : 0 ≤ s))

/-- Proposition 1 (`prop:HurwitzZetaUniqueness`): for all $s > 1$, every eventually monotone
solution $f : (0, \infty) \to \mathbb{R}$ to $\Delta f(x) = -x^{-s}$ has the form
$f(x) = c + \zeta(s, x)$ for some $c \in \mathbb{R}$. -/
theorem eventuallyMonotone_neg_rpow_solutions {s : ℝ} (hs : 1 < s) {f : ℝ → ℝ}
    (hmon : EventuallyMonotone f) (hdiff : ∀ x > 0, forwardDiff f x = -(x ^ (-s))) :
    ∃ c : ℝ, ∀ x > 0, f x = c + hurwitzZetaR s x := by
  let g : ℝ → ℝ := fun x ↦ -(x ^ (-s))
  have hg_conv : EventuallyPConvex 0 g := by
    rw [eventuallyPConvex_def]
    refine ⟨0, le_rfl, (isPConvexOn_zero_iff (Ioi 0) g).mpr ?_⟩
    intro x hx y hy hxy
    simp only [g, neg_le_neg_iff]
    exact Real.rpow_le_rpow_of_nonpos (Set.mem_Ioi.mp hx) (by linarith) (by linarith : -s ≤ 0)
  have hg_lim : Tendsto (fun n : ℕ ↦ iterForwardDiff 0 g (n : ℝ)) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < s)).comp
      tendsto_natCast_atTop_atTop).neg
    simpa [g, iterForwardDiff_zero] using ht
  obtain ⟨⟨f₀, _, _, hf₀_lim⟩, huniq⟩ := marichalZenaidi_of_eventuallyPConvex hg_conv hg_lim
  have hzeta_conc : EventuallyPConcave 0 (hurwitzZetaR s) := by
    rw [eventuallyPConcave_def]
    exact ⟨0, le_rfl,
      (isPConcaveOn_zero_iff (Ioi 0) (hurwitzZetaR s)).mpr (hurwitzZetaR_antitone hs)⟩
  obtain ⟨c₁, hc₁⟩ := huniq (hurwitzZetaR s) hzeta_conc fun _ hx ↦ forwardDiff_hurwitzZetaR hx
  rw [eventuallyMonotone_def] at hmon
  rcases hmon with hf_conv | hf_conc
  · exfalso
    rw [eventuallyPConvex_def] at hf_conv
    obtain ⟨M, _, hfM⟩ := hf_conv
    have hf_mon : MonotoneOn f (Ioi M) := (isPConvexOn_zero_iff (Ioi M) f).mp hfM
    let n : ℕ := Nat.floor M + 1
    have hnM : M < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one M
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hle := hf_mon hnM (by rw [Set.mem_Ioi]; linarith) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    have hd := hdiff (n : ℝ) hn_pos
    rw [forwardDiff_def] at hd
    have hrpow : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos hn_pos _
    linarith
  · obtain ⟨c₂, hc₂⟩ := huniq f hf_conc hdiff
    refine ⟨c₂ - c₁, fun x hx ↦ ?_⟩
    have heq1 : hurwitzZetaR s x = c₁ + f₀ x :=
      tendsto_nhds_unique (hc₁ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
    have heq2 : f x = c₂ + f₀ x :=
      tendsto_nhds_unique (hc₂ x hx) (tendsto_const_nhds.add (hf₀_lim x hx))
    linarith

/-- Non-vacuity witness for `eventuallyMonotone_neg_rpow_solutions`: $x \mapsto \zeta(s, x)$ is
$0$-concave (antitone) on $(0, \infty)$ and satisfies $\Delta \zeta(s, x) = -x^{-s}$. -/
theorem exists_eventuallyMonotone_neg_rpow_solution {s : ℝ} (hs : 1 < s) :
    ∃ f : ℝ → ℝ, IsPConcaveOn 0 (Ioi 0) f ∧ EventuallyMonotone f ∧
      ∀ x > 0, forwardDiff f x = -(x ^ (-s)) := by
  have hconc : IsPConcaveOn 0 (Ioi 0) (hurwitzZetaR s) :=
    (isPConcaveOn_zero_iff (Ioi 0) (hurwitzZetaR s)).mpr (hurwitzZetaR_antitone hs)
  have hev : EventuallyMonotone (hurwitzZetaR s) := by
    rw [eventuallyMonotone_def, eventuallyPConcave_def]
    exact Or.inr ⟨0, le_rfl, hconc⟩
  exact ⟨hurwitzZetaR s, hconc, hev, fun _ hx ↦ forwardDiff_hurwitzZetaR hx⟩

end HurwitzZetaUniqueness

end Papers.arxiv_2302_01865
