module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.NonArchimedeanMoments

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.PSeries
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Non-Archimedean Truncated Moment Approximations (§2.1, Part IV)

This module completes Subsection 2.1 ("Non-archimedean work") of Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`,
`main.tex`, lines 761--841), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.sum_dvd_mul_localExpSum_eq_zero`: vanishing of unbalanced cross-terms
  when $\mathrm{lcm}(n_1, d) \ne \mathrm{lcm}(n_2, d)$ (Lemma 2.7).
- `Papers.arxiv_2304_08674.exists_pos_abs_sum_pure_moment_sub_sixCubesSingularSeries_le`:
  truncated pure second-moment approximation to $\mathfrak{S}(d)$ (Proposition 2.8, eq. `(2.19)`).
- `Papers.arxiv_2304_08674.exists_pos_abs_sum_mixed_moment_sub_sixCubesSingularSeries_le`:
  truncated mixed first-moment approximation to $\mathfrak{S}(d)$ (Proposition 2.8, eq. `(2.20)`).

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 761--841):
  - `\label{LEM:unbalanced-T_b-moment-vanishing}`:
    `sum_dvd_mul_localExpSum_eq_zero`.
  - `\label{PROP:truncated-non-archimedean-local-probabilistic-calculation}`:
    `\label{EQN:pure-T_b-L^2-moment}`
    (`exists_pos_abs_sum_pure_moment_sub_sixCubesSingularSeries_le`) and
    `\label{EQN:mixed-T_b-L^1-moment}`
    (`exists_pos_abs_sum_mixed_moment_sub_sixCubesSingularSeries_le`).

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function PaperLib
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Exponential Sum Orthogonality and Unbalanced Moment Vanishing -/

private lemma modAddExp_nat_pow (m x : ℤ) (a : ℕ) :
    GaussSum.modAddExp m ((a : ℤ) * x) = GaussSum.modAddExp m x ^ a := by
  induction a with
  | zero => simp [GaussSum.modAddExp_zero_right]
  | succ a ih => push_cast; rw [add_mul, one_mul, GaussSum.modAddExp_add, ih, pow_succ]

private lemma modAddExp_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    GaussSum.modAddExp (q : ℤ) K = 1 ↔ (q : ℤ) ∣ K := by
  refine ⟨fun h1 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (GaussSum.modAddExp_def (q : ℤ) K ▸ h1)
    have hqC : ((q : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hkeq : (K : ℂ) = ((q : ℤ) : ℂ) * (k : ℂ) :=
      mul_left_cancel₀ h2pi (by have hdiv := (div_eq_iff hqC).mp hk; linear_combination hdiv)
    exact ⟨k, by exact_mod_cast hkeq⟩
  · subst hc
    exact (GaussSum.modAddExp_congr (by positivity) (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)).trans
      (GaussSum.modAddExp_zero_right _)

private lemma sum_range_modAddExp_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (hndvd : ¬ (n : ℤ) ∣ a) {M : ℕ} (hdvd : (n : ℤ) ∣ (M : ℤ) * a) :
    ∑ k ∈ Finset.range M, GaussSum.modAddExp (n : ℤ) ((k : ℤ) * a) = 0 := by
  set ζ : ℂ := GaussSum.modAddExp (n : ℤ) a
  have hζ_ne : ζ ≠ 1 := fun h ↦ hndvd ((modAddExp_eq_one_iff hn a).mp h)
  have hζ_pow : ζ ^ M = 1 := by
    rw [← modAddExp_nat_pow]
    exact (modAddExp_eq_one_iff hn _).mpr hdvd
  calc ∑ k ∈ Finset.range M, GaussSum.modAddExp (n : ℤ) ((k : ℤ) * a)
      = ∑ k ∈ Finset.range M, ζ ^ k :=
        Finset.sum_congr rfl fun k _ ↦ modAddExp_nat_pow (n : ℤ) a k
    _ = (ζ ^ M - 1) / (ζ - 1) := geom_sum_eq hζ_ne M
    _ = 0 := by rw [hζ_pow, sub_self, zero_div]

private lemma sum_range_localExpSum_add_mul_eq_zero {n r M : ℕ} (hn : 1 ≤ n)
    (hndvd : ¬ n ∣ r) (hdvd : n ∣ r * M) (c : ℕ) :
    ∑ k ∈ Finset.range M, localExpSum ((c + r * k : ℕ) : ℤ) n = 0 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [localExpSum_eq_sum_cubicExpSum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hcop : Nat.Coprime u n := (Finset.mem_filter.mp hu).2
  have hterm : ∀ k ∈ Finset.range M,
      GaussSum.modAddExp (n : ℤ) (-(u : ℤ) * ((c : ℤ) + (r : ℤ) * (k : ℤ))) *
          GaussSum.cubicExpSum (u : ℤ) n ^ 3 =
        (GaussSum.modAddExp (n : ℤ) (-(u : ℤ) * (c : ℤ)) *
            GaussSum.cubicExpSum (u : ℤ) n ^ 3) *
          GaussSum.modAddExp (n : ℤ) ((k : ℤ) * (-(u : ℤ) * (r : ℤ))) := fun k _ ↦ by
    have hsplit : -(u : ℤ) * ((c : ℤ) + (r : ℤ) * (k : ℤ)) =
        -(u : ℤ) * (c : ℤ) + (k : ℤ) * (-(u : ℤ) * (r : ℤ)) := by ring
    rw [hsplit, GaussSum.modAddExp_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hndvd_ur : ¬ (n : ℤ) ∣ (-(u : ℤ) * (r : ℤ)) := by
    intro h
    have h1 : (n : ℤ) ∣ ((u * r : ℕ) : ℤ) := by
      have hneg := dvd_neg.mpr h
      simpa [neg_mul, Nat.cast_mul] using hneg
    have h2 : n ∣ u * r := Int.natCast_dvd_natCast.mp h1
    exact hndvd (hcop.symm.dvd_of_dvd_mul_left h2)
  have hdvd_Mur : (n : ℤ) ∣ (M : ℤ) * (-(u : ℤ) * (r : ℤ)) := by
    have h1 : (n : ℤ) ∣ ((r * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h2 : (M : ℤ) * (-(u : ℤ) * (r : ℤ)) = -(u : ℤ) * ((r * M : ℕ) : ℤ) := by
      push_cast; ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  rw [sum_range_modAddExp_mul_eq_zero hn hndvd_ur hdvd_Mur, mul_zero]

private lemma sum_dvd_range_mul_eq {m q d : ℕ} (hdm : d ∣ m) (f : ℕ → ℝ) :
    ∑ b ∈ (Finset.range (m * q)).filter (d ∣ ·), f b =
      ∑ c ∈ (Finset.range m).filter (d ∣ ·), ∑ k ∈ Finset.range q, f (c + m * k) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 + m * p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨c, k⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, dvd_add hp.1.2 (dvd_mul_of_dvd_left hdm k)⟩
    calc c + m * k < m + m * k := Nat.add_lt_add_right hp.1.1 _
      _ = m * (k + 1) := by ring
      _ ≤ m * q := Nat.mul_le_mul_left m hp.2
  · rintro ⟨c₁, k₁⟩ hp₁ ⟨c₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    have hm_pos : 0 < m := Nat.zero_le c₁ |>.trans_lt hp₁.1.1
    have hc : c₁ = c₂ := by
      have h1 := congrArg (· % m) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₁.1.1,
        Nat.mod_eq_of_lt hp₂.1.1] using h1
    have hk : k₁ = k₂ := by
      have h2 := congrArg (· / m) heq
      simpa [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hp₁.1.1,
        Nat.div_eq_of_lt hp₂.1.1] using h2
    exact Prod.ext hc hk
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      simp [h0] at hb
    refine ⟨(b % m, b / m), ?_, Nat.mod_add_div b m⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt b hm_pos, ?_⟩, Nat.div_lt_of_lt_mul hb.1⟩
    exact (Nat.dvd_mod_iff hdm).mpr hb.2

private lemma sum_dvd_mul_localExpSum_eq_zero_of_lt {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hd : 1 ≤ d) (hlt : Nat.lcm n₁ d < Nat.lcm n₂ d) :
    ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
      localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ = 0 := by
  set r := Nat.lcm n₁ d
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hdn₁ : n₁ ∣ r := Nat.dvd_lcm_left n₁ d
  have hdd : d ∣ r := Nat.dvd_lcm_right n₁ d
  have hr_dvd : r ∣ n₁ * n₂ * d :=
    Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_right n₁ n₂) d) (dvd_mul_left d (n₁ * n₂))
  set M := n₁ * n₂ * d / r
  have hrM : r * M = n₁ * n₂ * d := Nat.mul_div_cancel' hr_dvd
  have hndvd : ¬ n₂ ∣ r := fun hn₂r ↦ by
    have hle : Nat.lcm n₂ d ≤ r := Nat.le_of_dvd hr_pos (Nat.lcm_dvd hn₂r hdd)
    omega
  have hn₂_dvd : n₂ ∣ r * M := by
    rw [hrM]
    exact dvd_mul_of_dvd_left (dvd_mul_left n₂ n₁) d
  rw [← hrM, sum_dvd_range_mul_eq hdd]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hcongr : ∀ k ∈ Finset.range M,
      localExpSum ((c + r * k : ℕ) : ℤ) n₁ * localExpSum ((c + r * k : ℕ) : ℤ) n₂ =
        localExpSum (c : ℤ) n₁ * localExpSum ((c + r * k : ℕ) : ℤ) n₂ := fun k _ ↦ by
    congr 1
    refine localExpSum_congr (Int.modEq_iff_dvd.mpr ?_)
    have h1 : (n₁ : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hdn₁
    have h2 : (c : ℤ) - ((c + r * k : ℕ) : ℤ) = (r : ℤ) * (-(k : ℤ)) := by push_cast; ring
    rw [h2]
    exact dvd_mul_of_dvd_left h1 _
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    sum_range_localExpSum_add_mul_eq_zero hn₂ hndvd hn₂_dvd c, mul_zero]

/-- Unbalanced cross-term vanishing for `localExpSum`: whenever $\mathrm{lcm}(n_1, d) \ne
\mathrm{lcm}(n_2, d)$ with $n_1, n_2, d \ge 1$, the average of $T_b(n_1) T_b(n_2)$ over
$b \in d\mathbb{Z} / n_1 n_2 d \mathbb{Z}$ vanishes. -/
theorem sum_dvd_mul_localExpSum_eq_zero {n₁ n₂ d : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hd : 1 ≤ d)
    (hne : Nat.lcm n₁ d ≠ Nat.lcm n₂ d) :
    ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
      localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact sum_dvd_mul_localExpSum_eq_zero_of_lt hn₁ hn₂ hd hlt
  · have hswap := sum_dvd_mul_localExpSum_eq_zero_of_lt hn₂ hn₁ hd hgt
    rw [mul_comm n₂ n₁] at hswap
    simpa only [mul_comm (localExpSum _ n₂) (localExpSum _ n₁)] using hswap

/-! ### 2. Period Reductions and Grouping by Least Common Multiple -/

private lemma pure_period_reduction {n₁ n₂ d m : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hd : 1 ≤ d)
    (hl₁ : Nat.lcm n₁ d = m) (hl₂ : Nat.lcm n₂ d = m) :
    ((n₁ * n₂ * d : ℕ) : ℝ)⁻¹ *
        ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
          localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3) =
      (m : ℝ)⁻¹ *
        ∑ b ∈ (Finset.range m).filter (d ∣ ·),
          localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3) := by
  have hm_pos : 1 ≤ m := by
    rw [← hl₁]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hdn₁ : n₁ ∣ m := hl₁ ▸ Nat.dvd_lcm_left n₁ d
  have hdn₂ : n₂ ∣ m := hl₂ ▸ Nat.dvd_lcm_left n₂ d
  have hdd : d ∣ m := hl₁ ▸ Nat.dvd_lcm_right n₁ d
  have hm_dvd : m ∣ n₁ * n₂ * d := by
    rw [← hl₁]
    exact Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_right n₁ n₂) d) (dvd_mul_left d (n₁ * n₂))
  set q := n₁ * n₂ * d / m
  have hmq : m * q = n₁ * n₂ * d := Nat.mul_div_cancel' hm_dvd
  have hq_pos : 1 ≤ q :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hd) hm_dvd) hm_pos
  rw [← hmq, sum_dvd_range_mul_eq hdd]
  have hconst : ∀ c ∈ (Finset.range m).filter (d ∣ ·),
      ∑ k ∈ Finset.range q,
        localExpSum ((c + m * k : ℕ) : ℤ) n₁ * localExpSum ((c + m * k : ℕ) : ℤ) n₂ /
          (((n₁ * n₂ : ℕ) : ℝ) ^ 3) =
        (q : ℝ) * (localExpSum (c : ℤ) n₁ * localExpSum (c : ℤ) n₂ /
          (((n₁ * n₂ : ℕ) : ℝ) ^ 3)) := fun c _ ↦ by
    have heq : ∀ k ∈ Finset.range q,
        localExpSum ((c + m * k : ℕ) : ℤ) n₁ * localExpSum ((c + m * k : ℕ) : ℤ) n₂ /
          (((n₁ * n₂ : ℕ) : ℝ) ^ 3) =
          localExpSum (c : ℤ) n₁ * localExpSum (c : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3) := by
      intro k _
      have h1 : localExpSum ((c + m * k : ℕ) : ℤ) n₁ = localExpSum (c : ℤ) n₁ :=
        localExpSum_congr (Int.modEq_iff_dvd.mpr <| by
          have : (c : ℤ) - ((c + m * k : ℕ) : ℤ) = (m : ℤ) * (-(k : ℤ)) := by push_cast; ring
          rw [this]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdn₁) _)
      have h2 : localExpSum ((c + m * k : ℕ) : ℤ) n₂ = localExpSum (c : ℤ) n₂ :=
        localExpSum_congr (Int.modEq_iff_dvd.mpr <| by
          have : (c : ℤ) - ((c + m * k : ℕ) : ℤ) = (m : ℤ) * (-(k : ℤ)) := by push_cast; ring
          rw [this]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdn₂) _)
      rw [h1, h2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

private lemma sumThreeCubes_add_mul_modEq (m : ℕ) (e₀ k : Fin 3 → ℕ) :
    sumThreeCubes (fun i ↦ ((e₀ i + m * k i : ℕ) : ℤ)) ≡
      sumThreeCubes (fun i ↦ (e₀ i : ℤ)) [ZMOD (m : ℤ)] := by
  have hcoord : ∀ i : Fin 3, ((e₀ i + m * k i : ℕ) : ℤ) ≡ (e₀ i : ℤ) [ZMOD (m : ℤ)] := fun i ↦ by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(k i : ℤ), ?_⟩
    push_cast; ring
  simp only [sumThreeCubes_def]
  exact (((hcoord 0).pow 3).add ((hcoord 1).pow 3)).add ((hcoord 2).pow 3)

private lemma sum_modThree_range_mul_eq {m q d : ℕ} (hdm : d ∣ m) (f : (Fin 3 → ℕ) → ℝ) :
    ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (m * q)).filter
        (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))), f e =
      ∑ e₀ ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
        ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range q),
          f (fun i ↦ e₀ i + m * k i) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ i ↦ p.1 i + m * p.2 i) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨e₀, k⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hp ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · calc e₀ i + m * k i < m + m * k i := Nat.add_lt_add_right (hp.1.1 i) _
        _ = m * (k i + 1) := by ring
        _ ≤ m * q := Nat.mul_le_mul_left m (hp.2 i)
    · have hmod := (sumThreeCubes_add_mul_modEq m e₀ k).of_dvd (Int.natCast_dvd_natCast.mpr hdm)
      exact (Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr hp.1.2)))
  · rintro ⟨e₁, k₁⟩ hp₁ ⟨e₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hp₁ hp₂
    have hm_pos : 0 < m := Nat.zero_le (e₁ 0) |>.trans_lt (hp₁.1.1 0)
    have he : e₁ = e₂ := funext fun i ↦ by
      have h := congrArg (fun g : Fin 3 → ℕ ↦ g i % m) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp₁.1.1 i),
        Nat.mod_eq_of_lt (hp₂.1.1 i)] using h
    have hk : k₁ = k₂ := funext fun i ↦ by
      have h := congrArg (fun g : Fin 3 → ℕ ↦ g i / m) heq
      simpa [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt (hp₁.1.1 i),
        Nat.div_eq_of_lt (hp₂.1.1 i)] using h
    exact Prod.ext he hk
  · intro e he
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
    have hm_pos : 0 < m := by
      by_contra hm0
      have h0 : m = 0 := by omega
      have := he.1 0
      simp [h0] at this
    refine ⟨(fun i ↦ e i % m, fun i ↦ e i / m), ?_, funext fun i ↦ Nat.mod_add_div (e i) m⟩
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨fun i ↦ Nat.mod_lt (e i) hm_pos, ?_⟩, fun i ↦ Nat.div_lt_of_lt_mul (he.1 i)⟩
    have he_eq : (fun i ↦ ((e i % m + m * (e i / m) : ℕ) : ℤ)) = fun i ↦ (e i : ℤ) :=
      funext fun i ↦ by rw [Nat.mod_add_div]
    have hmod := (sumThreeCubes_add_mul_modEq m (fun i ↦ e i % m) (fun i ↦ e i / m)).of_dvd
      (Int.natCast_dvd_natCast.mpr hdm)
    rw [he_eq] at hmod
    exact Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr he.2))

private lemma mixed_period_reduction {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hl : Nat.lcm n d = m) :
    (((n * d : ℕ) : ℝ) ^ 3)⁻¹ *
        ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
            (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
          localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3 =
      ((m : ℝ) ^ 3)⁻¹ *
        ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
            (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
          localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3 := by
  have hm_pos : 1 ≤ m := by
    rw [← hl]
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hdn : n ∣ m := hl ▸ Nat.dvd_lcm_left n d
  have hdd : d ∣ m := hl ▸ Nat.dvd_lcm_right n d
  have hm_dvd : m ∣ n * d := hl ▸ Nat.lcm_dvd (dvd_mul_right n d) (dvd_mul_left d n)
  set q := n * d / m
  have hmq : m * q = n * d := Nat.mul_div_cancel' hm_dvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hn hd) hm_dvd) hm_pos
  rw [← hmq, sum_modThree_range_mul_eq hdd]
  have hconst : ∀ e₀ ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
        (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
      ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range q),
        localExpSum (sumThreeCubes (fun i ↦ ((e₀ i + m * k i : ℕ) : ℤ))) n / (n : ℝ) ^ 3 =
        ((q : ℝ) ^ 3) * (localExpSum (sumThreeCubes (fun i ↦ (e₀ i : ℤ))) n / (n : ℝ) ^ 3) := by
    intro e₀ _
    have heq : ∀ k ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range q),
        localExpSum (sumThreeCubes (fun i ↦ ((e₀ i + m * k i : ℕ) : ℤ))) n / (n : ℝ) ^ 3 =
          localExpSum (sumThreeCubes (fun i ↦ (e₀ i : ℤ))) n / (n : ℝ) ^ 3 := fun k _ ↦ by
      congr 1
      exact localExpSum_congr ((sumThreeCubes_add_mul_modEq m e₀ k).of_dvd
        (Int.natCast_dvd_natCast.mpr hdn))
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Fintype.card_piFinset]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

private lemma filter_lcm_Icc_eq_divisors {d K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    (Finset.Icc 1 K).filter (Nat.lcm · d = m) = m.divisors.filter (Nat.lcm · d = m) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hl⟩
    exact ⟨⟨hl ▸ Nat.dvd_lcm_left n d, by omega⟩, hl⟩
  · rintro ⟨⟨hnm, _⟩, hl⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hnm hm1, (Nat.le_of_dvd hm1 hnm).trans hmK⟩, hl⟩

private lemma filter_lcm_Icc_subset_divisors {d K m : ℕ} (hm1 : 1 ≤ m) :
    (Finset.Icc 1 K).filter (Nat.lcm · d = m) ⊆ m.divisors.filter (Nat.lcm · d = m) := by
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hn ⊢
  exact ⟨⟨hn.2 ▸ Nat.dvd_lcm_left n d, by omega⟩, hn.2⟩

/-! ### 3. Dyadic Tail and Divisor-Weighted Remainder Bounds -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma sum_Ico_dyadic_le {f : ℕ → ℝ} {C α : ℝ} (hf : ∀ n, 0 ≤ f n) (hα : α < 0)
    (hdyad : ∀ {N : ℕ}, 1 ≤ N → ∑ n ∈ Finset.Ico N (2 * N), f n ≤ C * (N : ℝ) ^ α)
    {A B : ℕ} (hA : 1 ≤ A) :
    ∑ n ∈ Finset.Ico A B, f n ≤ (C / (1 - (2 : ℝ) ^ α)) * (A : ℝ) ^ α := by
  have hr : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα
  have hden : 0 < 1 - (2 : ℝ) ^ α := sub_pos.mpr hr
  have hC0 : 0 ≤ C := by
    have hs : (0 : ℝ) ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 2, f n := Finset.sum_nonneg fun _ _ ↦ hf _
    simpa using hs.trans (hdyad (N := 1) le_rfl)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, B ≤ 2 ^ J * A :=
    ⟨B, (Nat.le_mul_of_pos_right B hA).trans (Nat.mul_le_mul_right A Nat.lt_two_pow_self.le)⟩
  have hsub : Finset.Ico A B ⊆
      (Finset.range J).biUnion (fun j ↦ Finset.Ico (2 ^ j * A) (2 * (2 ^ j * A))) := by
    intro b hb
    obtain ⟨hbA, hbB⟩ := Finset.mem_Ico.mp hb
    have hb_lt : b < 2 ^ J * A := hbB.trans_le hJ
    have hpow : ∃ j < J, 2 ^ j * A ≤ b ∧ b < 2 ^ (j + 1) * A := by
      clear hbB hJ
      induction J with
      | zero => simp at hb_lt; omega
      | succ J ih =>
        by_cases hlt : b < 2 ^ J * A
        · obtain ⟨j, hj, h1, h2⟩ := ih hlt; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
        · exact ⟨J, Nat.lt_succ_self J, not_lt.mp hlt, hb_lt⟩
    obtain ⟨j, hjJ, hj1, hj2⟩ := hpow
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ,
      Finset.mem_Ico.mpr ⟨hj1, by simpa [pow_succ', mul_assoc] using hj2⟩⟩
  calc ∑ n ∈ Finset.Ico A B, f n
      ≤ ∑ n ∈ (Finset.range J).biUnion (fun j ↦ Finset.Ico (2 ^ j * A) (2 * (2 ^ j * A))),
          f n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ j * A) (2 * (2 ^ j * A)), f n :=
        sum_biUnion_le_of_nonneg _ _ _ hf
    _ ≤ ∑ j ∈ Finset.range J, C * ((2 ^ j * A : ℕ) : ℝ) ^ α :=
        Finset.sum_le_sum fun j _ ↦ hdyad (Nat.mul_pos Nat.one_le_two_pow hA)
    _ = (C * (A : ℝ) ^ α) * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ α) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_mul (by positivity)]
        ring_nf
    _ ≤ (C * (A : ℝ) ^ α) * (1 - (2 : ℝ) ^ α)⁻¹ := by
        gcongr
        rw [geom_sum_eq hr.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hden.le)
          (sub_le_self 1 (pow_nonneg (by positivity) J))
    _ = (C / (1 - (2 : ℝ) ^ α)) * (A : ℝ) ^ α := by rw [div_eq_mul_inv]; ring

private lemma exists_pos_abs_partial_sixCubesSingularSeries_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d K : ℕ}, 1 ≤ d → 1 ≤ K →
      |(∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d) -
          sixCubesSingularSeries d| ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  set η : ℝ := min ε (1 / 6)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hα_neg : -(2 : ℝ) / 3 + η < 0 := by linarith [min_le_right ε (1 / 6)]
  obtain ⟨C₀, hC₀, hdyad⟩ := exists_sum_Ico_sixCubesLocalSum_le hη
  have hden : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα_neg)
  refine ⟨C₀ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η)), div_pos hC₀ hden, fun {d K} hd hK ↦ ?_⟩
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ mul_nonneg (by positivity) (sixCubesLocalSum_nonneg m d)
  have hf_abs : ∀ m, f m = ((m : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum m d| := fun m ↦ by
    dsimp only [f]; rw [abs_of_nonneg (sixCubesLocalSum_nonneg m d)]
  have hsum_eq : ∑ m ∈ Finset.Icc 1 K, f m = ∑ m ∈ Finset.range (K + 1), f m := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K),
      show Finset.Ico 1 (K + 1) = Finset.Icc 1 K by ext x; simp]
    simp [f]
  have hsplit := (summable_sixCubesLocalSum hd).sum_add_tsum_nat_add (K + 1)
  have hdiff : (∑ m ∈ Finset.Icc 1 K, f m) - sixCubesSingularSeries d =
      -(∑' k : ℕ, f (k + (K + 1))) := by
    rw [hsum_eq, sixCubesSingularSeries_eq_tsum hd]
    change (∑ m ∈ Finset.range (K + 1), f m) - ∑' m : ℕ, f m = -(∑' k : ℕ, f (k + (K + 1)))
    linarith [hsplit]
  rw [hdiff, abs_neg, abs_of_nonneg (tsum_nonneg fun _ ↦ hf_nn _)]
  have htail_le : ∑' k : ℕ, f (k + (K + 1)) ≤
      (C₀ * (d : ℝ) ^ ((5 : ℝ) / 3) / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) *
        ((K + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
    have hsum_shift : Summable fun k : ℕ ↦ f (k + (K + 1)) :=
      (summable_sixCubesLocalSum hd).comp_injective (add_left_injective (K + 1))
    refine le_of_tendsto hsum_shift.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun M ↦ ?_)
    have hshift : ∑ k ∈ Finset.range M, f (k + (K + 1)) =
        ∑ n ∈ Finset.Ico (K + 1) (K + 1 + M), f n := by
      refine Finset.sum_bij (fun k _ ↦ k + (K + 1)) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn
        exact ⟨n - (K + 1), Finset.mem_range.mpr (by omega), by omega⟩
    rw [hshift]
    exact sum_Ico_dyadic_le hf_nn hα_neg
      (fun hN ↦ by simp_rw [hf_abs]; exact hdyad hN hd) (Nat.succ_pos K)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  calc ∑' k : ℕ, f (k + (K + 1))
      ≤ (C₀ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) * (d : ℝ) ^ ((5 : ℝ) / 3) *
          ((K + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
        simpa [div_mul_eq_mul_div, mul_assoc] using htail_le
    _ ≤ (C₀ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) * (d : ℝ) ^ ((5 : ℝ) / 3) *
          (K : ℝ) ^ (-(2 : ℝ) / 3 + η) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hK_pos (by exact_mod_cast Nat.le_succ K) hα_neg.le)
          (by positivity)
    _ ≤ (C₀ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η))) * (d : ℝ) ^ ((5 : ℝ) / 3) *
          (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
        gcongr
        · exact_mod_cast hK
        · linarith [min_le_left ε (1 / 6)]

private lemma exists_pos_sum_remainder_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d K : ℕ}, 1 ≤ d → 1 ≤ K →
      ∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
        (d : ℝ) * (m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  set η : ℝ := min (ε / 2) (1 / 12)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 12 := min_le_right _ _
  have hα_neg : -(2 : ℝ) / 3 + η / 2 < 0 := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := exists_sum_Ico_sixCubesLocalSum_one_le (ε := η / 4) (by linarith)
  obtain ⟨C_div, hC_div, hdiv⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (ε := η / 4) (by linarith)
  set C₂ : ℝ := C_div * (2 : ℝ) ^ (η / 4) * C₁
  have hC₂ : 0 < C₂ := by positivity
  have hden : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα_neg)
  set C₃ : ℝ := C₂ / (1 - (2 : ℝ) ^ (-(2 : ℝ) / 3 + η / 2))
  have hC₃ : 0 < C₃ := div_pos hC₂ hden
  have hdyad_div : ∀ {N : ℕ}, 1 ≤ N →
      ∑ b ∈ Finset.Ico N (2 * N),
        (b.divisors.card : ℝ) * (|sixCubesLocalSum b 1| / (b : ℝ) ^ 6) ≤
      C₂ * (N : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := fun {N} hN ↦ by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    calc ∑ b ∈ Finset.Ico N (2 * N),
            (b.divisors.card : ℝ) * (|sixCubesLocalSum b 1| / (b : ℝ) ^ 6)
        ≤ ∑ b ∈ Finset.Ico N (2 * N),
            (C_div * (2 : ℝ) ^ (η / 4) * (N : ℝ) ^ (η / 4)) *
              (((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1|) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hb_lt : b < 2 * N := (Finset.mem_Ico.mp hb).2
          have hcard : (b.divisors.card : ℝ) ≤ C_div * (2 : ℝ) ^ (η / 4) * (N : ℝ) ^ (η / 4) := by
            calc (b.divisors.card : ℝ)
                ≤ C_div * (b : ℝ) ^ (η / 4) := hdiv b
              _ ≤ C_div * ((2 * N : ℕ) : ℝ) ^ (η / 4) := by gcongr
              _ = C_div * (2 : ℝ) ^ (η / 4) * (N : ℝ) ^ (η / 4) := by
                  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) hN_pos.le]
                  ring
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C_div * (2 : ℝ) ^ (η / 4) * (N : ℝ) ^ (η / 4)) *
            ∑ b ∈ Finset.Ico N (2 * N), ((b : ℝ) ^ 6)⁻¹ * |sixCubesLocalSum b 1| := by
          rw [← Finset.mul_sum]
      _ ≤ (C_div * (2 : ℝ) ^ (η / 4) * (N : ℝ) ^ (η / 4)) *
            (C₁ * (N : ℝ) ^ (-(2 : ℝ) / 3 + η / 4)) := by gcongr; exact h1 hN
      _ = C₂ * ((N : ℝ) ^ (η / 4) * (N : ℝ) ^ (-(2 : ℝ) / 3 + η / 4)) := by dsimp only [C₂]; ring
      _ = C₂ * (N : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
          rw [← Real.rpow_add hN_pos,
            show η / 4 + (-(2 : ℝ) / 3 + η / 4) = -(2 : ℝ) / 3 + η / 2 by ring]
  have hsub_div : ∀ {A B : ℕ}, 1 ≤ A →
      ∑ b ∈ Finset.Ico A B,
        (b.divisors.card : ℝ) * (|sixCubesLocalSum b 1| / (b : ℝ) ^ 6) ≤
      C₃ * (A : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := fun hA ↦
    sum_Ico_dyadic_le (fun _ ↦ by positivity) hα_neg hdyad_div hA
  refine ⟨C_div ^ 2 * C₃, by positivity, fun {d K} hd hK ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  let S := (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·)
  let σS := S.sigma fun m ↦ m.divisors.filter (fun n ↦ (m / n) ∣ d)
  let σT := d.divisors.sigma fun r ↦ Finset.Ico (K / r + 1) (K * d + 1)
  have hstep1 : ∑ m ∈ S, (d : ℝ) * (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 ≤
      (d : ℝ) * (C_div * (d : ℝ) ^ (η / 4)) *
        ∑ r ∈ d.divisors, ∑ n ∈ Finset.Ico (K / r + 1) (K * d + 1),
          (n.divisors.card : ℝ) * (|sixCubesLocalSum n 1| / (n : ℝ) ^ 6) := by
    have hlhs : ∑ m ∈ S, (d : ℝ) * (m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 =
        (d : ℝ) * ∑ p ∈ σS,
          (p.1.divisors.card : ℝ) * (|sixCubesLocalSum p.2 1| / (p.2 : ℝ) ^ 6) := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, Finset.mul_sum]
    have hrhs : ∑ r ∈ d.divisors, ∑ n ∈ Finset.Ico (K / r + 1) (K * d + 1),
          (n.divisors.card : ℝ) * (|sixCubesLocalSum n 1| / (n : ℝ) ^ 6) =
        ∑ q ∈ σT, (q.2.divisors.card : ℝ) * (|sixCubesLocalSum q.2 1| / (q.2 : ℝ) ^ 6) := by
      rw [Finset.sum_sigma]
    rw [hlhs, hrhs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 / p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, σS, Finset.mem_sigma, Finset.mem_filter,
        Nat.mem_divisors] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have h1 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.fst heq
      have hm_eq : p₁.1 = p₂.1 := by
        rw [← Nat.div_mul_cancel hp₁.2.1.1, ← Nat.div_mul_cancel hp₂.2.1.1, h1, h2]
      exact Sigma.ext hm_eq (heq_of_eq h2)
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [σS, σT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisors, Finset.mem_Ico, S] at hp ⊢
      have hrm : p.1 / p.2 * p.2 = p.1 := Nat.div_mul_cancel hp.2.1.1
      have hr_pos : 0 < p.1 / p.2 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1.1)
          (Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega))
      refine ⟨⟨hp.2.2, by omega⟩, ?_, ?_⟩
      · have hlt : K / (p.1 / p.2) < p.2 :=
          (Nat.div_lt_iff_lt_mul hr_pos).mpr (by rw [mul_comm, hrm]; omega)
        omega
      · have hle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hp.2.1.1
        omega
    · intro p hp
      simp only [σS, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      have hrm : p.1 / p.2 * p.2 = p.1 := Nat.div_mul_cancel hp.2.1.1
      have hr_le_d : p.1 / p.2 ≤ d := Nat.le_of_dvd hd hp.2.2
      have hcard : (p.1.divisors.card : ℝ) ≤
          (C_div * (d : ℝ) ^ (η / 4)) * (p.2.divisors.card : ℝ) := by
        calc (p.1.divisors.card : ℝ)
            = ((p.1 / p.2 * p.2).divisors.card : ℝ) := by rw [hrm]
          _ ≤ ((p.1 / p.2).divisors.card : ℝ) * (p.2.divisors.card : ℝ) := by
              exact_mod_cast Nat.card_divisors_mul_le (p.1 / p.2) p.2
          _ ≤ (C_div * ((p.1 / p.2 : ℕ) : ℝ) ^ (η / 4)) * (p.2.divisors.card : ℝ) :=
              mul_le_mul_of_nonneg_right (hdiv (p.1 / p.2)) (Nat.cast_nonneg _)
          _ ≤ (C_div * (d : ℝ) ^ (η / 4)) * (p.2.divisors.card : ℝ) := by
              gcongr
      calc (p.1.divisors.card : ℝ) * (|sixCubesLocalSum p.2 1| / (p.2 : ℝ) ^ 6)
          ≤ ((C_div * (d : ℝ) ^ (η / 4)) * (p.2.divisors.card : ℝ)) *
              (|sixCubesLocalSum p.2 1| / (p.2 : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C_div * (d : ℝ) ^ (η / 4) *
              ((p.2.divisors.card : ℝ) * (|sixCubesLocalSum p.2 1| / (p.2 : ℝ) ^ 6)) := by ring
  have hstep2 : ∑ r ∈ d.divisors, ∑ n ∈ Finset.Ico (K / r + 1) (K * d + 1),
        (n.divisors.card : ℝ) * (|sixCubesLocalSum n 1| / (n : ℝ) ^ 6) ≤
      (C_div * (d : ℝ) ^ (η / 4)) * C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) *
        (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
    calc ∑ r ∈ d.divisors, ∑ n ∈ Finset.Ico (K / r + 1) (K * d + 1),
            (n.divisors.card : ℝ) * (|sixCubesLocalSum n 1| / (n : ℝ) ^ 6)
        ≤ ∑ _r ∈ d.divisors,
            C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr1 : 1 ≤ r := Nat.pos_of_mem_divisors hr
          have hr_le : r ≤ d := Nat.divisor_le hr
          have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
          have hKr : (K : ℝ) / (r : ℝ) ≤ ((K / r + 1 : ℕ) : ℝ) := by
            have hlt : K < r * (K / r + 1) := by
              have h := Nat.lt_div_mul_add (a := K) (b := r) hr1
              rw [mul_comm] at h; omega
            rw [div_le_iff₀ hr_pos]
            calc (K : ℝ) ≤ ((r * (K / r + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
              _ = ((K / r + 1 : ℕ) : ℝ) * (r : ℝ) := by push_cast; ring
          calc ∑ n ∈ Finset.Ico (K / r + 1) (K * d + 1),
                  (n.divisors.card : ℝ) * (|sixCubesLocalSum n 1| / (n : ℝ) ^ 6)
              ≤ C₃ * ((K / r + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) :=
                hsub_div (Nat.succ_pos _)
            _ ≤ C₃ * ((K : ℝ) / (r : ℝ)) ^ (-(2 : ℝ) / 3 + η / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (div_pos hK_pos hr_pos) hKr hα_neg.le) hC₃.le
            _ = C₃ * (r : ℝ) ^ ((2 : ℝ) / 3 - η / 2) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
                rw [Real.div_rpow hK_pos.le hr_pos.le, div_eq_mul_inv,
                  ← Real.rpow_neg hr_pos.le,
                  show -(-(2 : ℝ) / 3 + η / 2) = (2 : ℝ) / 3 - η / 2 by ring]
                ring
            _ ≤ C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
                gcongr
                linarith
      _ = (d.divisors.card : ℝ) *
            (C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_div * (d : ℝ) ^ (η / 4)) *
            (C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2)) :=
          mul_le_mul_of_nonneg_right (hdiv d) (by positivity)
      _ = (C_div * (d : ℝ) ^ (η / 4)) * C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) *
            (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by ring
  calc ∑ m ∈ S, (d : ℝ) * (m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6
      ≤ (d : ℝ) * (C_div * (d : ℝ) ^ (η / 4)) *
          ((C_div * (d : ℝ) ^ (η / 4)) * C₃ * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2) *
            (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = C_div ^ 2 * C₃ *
          ((d : ℝ) * ((d : ℝ) ^ (η / 4) * (d : ℝ) ^ (η / 4) * (d : ℝ) ^ ((2 : ℝ) / 3 - η / 2))) *
          (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by ring
    _ = C_div ^ 2 * C₃ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + η / 2) := by
        rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos,
          show η / 4 + η / 4 + ((2 : ℝ) / 3 - η / 2) = (2 : ℝ) / 3 by ring,
          ← Real.rpow_one_add' hd_pos.le (by norm_num : (1 : ℝ) + (2 : ℝ) / 3 ≠ 0),
          show (1 : ℝ) + (2 : ℝ) / 3 = (5 : ℝ) / 3 by norm_num]
    _ ≤ C_div ^ 2 * C₃ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
        gcongr
        · exact_mod_cast hK
        · linarith [min_le_left (ε / 2) (1 / 12)]

/-! ### 4. Truncated Non-Archimedean Moment Approximations -/

/-- Truncated pure second-moment approximation to the singular series $\mathfrak{S}(d)$:
for every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $d, K \ge 1$,
$\left|\sum_{1 \le n_1, n_2 \le K} (n_1 n_2 d)^{-1} \sum_{b \in d\mathbb{Z}/n_1 n_2 d\mathbb{Z}}
T_b(n_1) T_b(n_2) / (n_1 n_2)^3 - \mathfrak{S}(d)\right| \le C d^{5/3} K^{-2/3 + \varepsilon}$. -/
theorem exists_pos_abs_sum_pure_moment_sub_sixCubesSingularSeries_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d K : ℕ}, 1 ≤ d → 1 ≤ K →
      |(∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K,
          ((n₁ * n₂ * d : ℕ) : ℝ)⁻¹ *
            ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
              localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)) -
          sixCubesSingularSeries d| ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_pos_abs_partial_sixCubesSingularSeries_sub_le hε
  obtain ⟨C₂, hC₂, hrem⟩ := exists_pos_sum_remainder_le hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {d K} hd hK ↦ ?_⟩
  let P : ℕ → ℕ → ℝ := fun n₁ n₂ ↦
    ((n₁ * n₂ * d : ℕ) : ℝ)⁻¹ *
      ∑ b ∈ (Finset.range (n₁ * n₂ * d)).filter (d ∣ ·),
        localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)
  let Q : ℕ → ℕ → ℕ → ℝ := fun m n₁ n₂ ↦
    (m : ℝ)⁻¹ * ∑ b ∈ (Finset.range m).filter (d ∣ ·),
      localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)
  have hmaps : ∀ n₁ ∈ Finset.Icc 1 K,
      Nat.lcm n₁ d ∈ (Finset.Icc 1 (K * d)).filter (d ∣ ·) := fun n₁ hn₁ ↦ by
    obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.dvd_lcm_right n₁ d⟩
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    · exact (Nat.le_of_dvd (Nat.mul_pos hn1 hd)
        (Nat.lcm_dvd (dvd_mul_right n₁ d) (dvd_mul_left d n₁))).trans
        (Nat.mul_le_mul_right d hnK)
  have hgroup : ∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K, P n₁ n₂ =
      ∑ m ∈ (Finset.Icc 1 (K * d)).filter (d ∣ ·),
        ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
          ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n₁ ↦ Nat.lcm n₁ d) hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    obtain ⟨hn₁_icc, hl₁⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hn₁_1, _⟩ := Finset.mem_Icc.mp hn₁_icc
    have hkill : ∑ n₂ ∈ Finset.Icc 1 K, P n₁ n₂ =
        ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), P n₁ n₂ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun n₂ hn₂ hnot ↦ ?_).symm
      have hn₂_1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
      have hne : Nat.lcm n₁ d ≠ Nat.lcm n₂ d := by
        rw [hl₁]; intro heq; exact hnot (Finset.mem_filter.mpr ⟨hn₂, heq.symm⟩)
      dsimp only [P]
      rw [← Finset.sum_div, sum_dvd_mul_localExpSum_eq_zero hn₁_1 hn₂_1 hd hne,
        zero_div, mul_zero]
    rw [hkill]
    refine Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
    obtain ⟨hn₂_icc, hl₂⟩ := Finset.mem_filter.mp hn₂
    exact pure_period_reduction hn₁_1 (Finset.mem_Icc.mp hn₂_icc).1 hd hl₁ hl₂
  have hsplit_set : (Finset.Icc 1 (K * d)).filter (d ∣ ·) =
      (Finset.Icc 1 K).filter (d ∣ ·) ∪ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hK_le : K ≤ K * d := Nat.le_mul_of_pos_right K hd
    omega
  have hdisj : Disjoint ((Finset.Icc 1 K).filter (d ∣ ·))
      ((Finset.Icc (K + 1) (K * d)).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  have hmain : ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·),
        ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
          ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂ =
      ∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d := by
    have heval : ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·),
          ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
            ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂ =
        ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·), ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm_icc, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm_icc
      rw [filter_lcm_Icc_eq_divisors hm1 hmK, sum_lcm_eq_mul_localExpSum_sq hd hm1 hdm,
        div_eq_inv_mul]
    rw [heval]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    have hndvd : ¬ d ∣ m := fun hdm ↦ hnot (Finset.mem_filter.mpr ⟨hm, hdm⟩)
    rw [sixCubesLocalSum_eq_zero_of_not_dvd hndvd, mul_zero]
  have hrem_abs : |∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
        ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
          ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂| ≤
      ∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
        (d : ℝ) * (m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    obtain ⟨hm_icc, hdm⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm_icc).1; omega
    have hsub := filter_lcm_Icc_subset_divisors (d := d) (K := K) hm1
    calc |∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
            ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂|
        ≤ ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
            |∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
            ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), |Q m n₁ n₂| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n₁ ∈ m.divisors.filter (Nat.lcm · d = m),
            ∑ n₂ ∈ m.divisors.filter (Nat.lcm · d = m), |Q m n₁ n₂| :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
            (Finset.sum_le_sum fun _ _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
      _ ≤ (m.divisors.card : ℝ) *
            ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 :=
          sum_lcm_eq_abs_mul_localExpSum_sq_le hd hm1 hdm
      _ = 1 * ((m.divisors.card : ℝ) *
            ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6) := (one_mul _).symm
      _ ≤ (d : ℝ) * ((m.divisors.card : ℝ) *
            ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
            (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      _ = _ := by ring
  change |(∑ n₁ ∈ Finset.Icc 1 K, ∑ n₂ ∈ Finset.Icc 1 K, P n₁ n₂) - sixCubesSingularSeries d| ≤ _
  rw [hgroup, hsplit_set, Finset.sum_union hdisj, hmain, add_sub_right_comm]
  calc |((∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d) -
            sixCubesSingularSeries d) +
          ∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
            ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
              ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂|
      ≤ |(∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d) -
            sixCubesSingularSeries d| +
          |∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
            ∑ n₁ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m),
              ∑ n₂ ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n₁ n₂| := abs_add_le _ _
    _ ≤ C₁ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) +
          C₂ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) :=
        add_le_add (htail hd hK) (hrem_abs.trans (hrem hd hK))
    _ = (C₁ + C₂) * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by ring

/-- Truncated mixed first-moment approximation to the singular series $\mathfrak{S}(d)$:
for every $\varepsilon > 0$, there exists $C > 0$ such that for all integers $d, K \ge 1$,
$\left|\sum_{1 \le n \le K} (nd)^{-3} \sum_{\mathbf{e} \in (\mathbb{Z}/nd\mathbb{Z})^3 :
d \mid F_0(\mathbf{e})} T_{F_0(\mathbf{e})}(n) / n^3 - \mathfrak{S}(d)\right| \le
C d^{5/3} K^{-2/3 + \varepsilon}$. -/
theorem exists_pos_abs_sum_mixed_moment_sub_sixCubesSingularSeries_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d K : ℕ}, 1 ≤ d → 1 ≤ K →
      |(∑ n ∈ Finset.Icc 1 K, (((n * d : ℕ) : ℝ) ^ 3)⁻¹ *
          ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
              (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
            localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3) -
          sixCubesSingularSeries d| ≤
        C * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_pos_abs_partial_sixCubesSingularSeries_sub_le hε
  obtain ⟨C₂, hC₂, hrem⟩ := exists_pos_sum_remainder_le hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {d K} hd hK ↦ ?_⟩
  let P : ℕ → ℝ := fun n ↦
    (((n * d : ℕ) : ℝ) ^ 3)⁻¹ *
      ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n * d)).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
        localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3
  let Q : ℕ → ℕ → ℝ := fun m n ↦
    ((m : ℝ) ^ 3)⁻¹ *
      ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
        localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3
  have hmaps : ∀ n ∈ Finset.Icc 1 K,
      Nat.lcm n d ∈ (Finset.Icc 1 (K * d)).filter (d ∣ ·) := fun n hn ↦ by
    obtain ⟨hn1, hnK⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.dvd_lcm_right n d⟩
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    · exact (Nat.le_of_dvd (Nat.mul_pos hn1 hd)
        (Nat.lcm_dvd (dvd_mul_right n d) (dvd_mul_left d n))).trans
        (Nat.mul_le_mul_right d hnK)
  have hgroup : ∑ n ∈ Finset.Icc 1 K, P n =
      ∑ m ∈ (Finset.Icc 1 (K * d)).filter (d ∣ ·),
        ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ Nat.lcm n d) hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn_icc, hl⟩ := Finset.mem_filter.mp hn
    exact mixed_period_reduction (Finset.mem_Icc.mp hn_icc).1 hd hl
  have hsplit_set : (Finset.Icc 1 (K * d)).filter (d ∣ ·) =
      (Finset.Icc 1 K).filter (d ∣ ·) ∪ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hK_le : K ≤ K * d := Nat.le_mul_of_pos_right K hd
    omega
  have hdisj : Disjoint ((Finset.Icc 1 K).filter (d ∣ ·))
      ((Finset.Icc (K + 1) (K * d)).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
  have hmain : ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·),
        ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n =
      ∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d := by
    have heval : ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·),
          ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n =
        ∑ m ∈ (Finset.Icc 1 K).filter (d ∣ ·), ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm_icc, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm_icc
      rw [filter_lcm_Icc_eq_divisors hm1 hmK, sum_lcm_eq_sum_three_localExpSum hd hm1 hdm,
        div_eq_inv_mul]
    rw [heval]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    have hndvd : ¬ d ∣ m := fun hdm ↦ hnot (Finset.mem_filter.mpr ⟨hm, hdm⟩)
    rw [sixCubesLocalSum_eq_zero_of_not_dvd hndvd, mul_zero]
  have hrem_abs : |∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
        ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n| ≤
      ∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
        (d : ℝ) * (m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    obtain ⟨hm_icc, hdm⟩ := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm_icc).1; omega
    have hsub := filter_lcm_Icc_subset_divisors (d := d) (K := K) hm1
    calc |∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n|
        ≤ ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), |Q m n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ m.divisors.filter (Nat.lcm · d = m), |Q m n| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ ≤ (d : ℝ) * (m.divisors.card : ℝ) *
            ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 :=
          sum_lcm_eq_abs_sum_three_localExpSum_le hd hm1 hdm
  change |(∑ n ∈ Finset.Icc 1 K, P n) - sixCubesSingularSeries d| ≤ _
  rw [hgroup, hsplit_set, Finset.sum_union hdisj, hmain, add_sub_right_comm]
  calc |((∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d) -
            sixCubesSingularSeries d) +
          ∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
            ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n|
      ≤ |(∑ m ∈ Finset.Icc 1 K, ((m : ℝ) ^ 6)⁻¹ * sixCubesLocalSum m d) -
            sixCubesSingularSeries d| +
          |∑ m ∈ (Finset.Icc (K + 1) (K * d)).filter (d ∣ ·),
            ∑ n ∈ (Finset.Icc 1 K).filter (Nat.lcm · d = m), Q m n| := abs_add_le _ _
    _ ≤ C₁ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) +
          C₂ * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) :=
        add_le_add (htail hd hK) (hrem_abs.trans (hrem hd hK))
    _ = (C₁ + C₂) * (d : ℝ) ^ ((5 : ℝ) / 3) * (K : ℝ) ^ (-(2 : ℝ) / 3 + ε) := by ring

end Papers.arxiv_2304_08674
