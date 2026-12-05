module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Approximation by Egyptian
   Fractions and the Weak Greedy Algorithm", arXiv:2302.01747, https://arxiv.org/abs/2302.01747.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01747.Uniqueness
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Geometric Progressions, Arithmetic Progressions, and Fibonacci Numbers

This module formalizes Section 5 of Hùng Việt Chu, *Approximation by Egyptian
fractions and the weak greedy algorithm* (`arXiv:2302.01747`).

## Main declarations

- `representation_of_e17`: general bridge showing that any sequence $(b_n)$ satisfying `\eqref{e17}`
  relative to a non-decreasing sequence $(a_n)$ with $a_0 \ge 2$ and $a_n \to \infty$ produces
  $\theta = \sum_{n=0}^\infty 1 / b_n \in (0, 1)$, a weak greedy approximation, and
  $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ for all $n$.
- **Subsection 5.1 (Geometric progressions, $a_n = a r^n$ with $a, r \ge 2$)**:
  - `geom_isProducedByWgaa`: $(a_n)$ is obtainable from the WGAA.
  - `geom_dvd_wgaa`: explicit sequence $b_n = a r^{n+1} / (r - 1) - 1$ when
    $(r - 1) \mid a$, together with the concrete cases $(a, r) = (2, 3)$ and $(2, 4)$ and their
    numerical bounds `geom_two_three_theta_approx` and `geom_two_four_theta_approx`.
  - `geom_not_dvd_wgaa`: explicit sequence
    $b_n = \lfloor a r^{n+1} / (r - 1) \rfloor$ when $(r - 1) \nmid a$.
- **Subsection 5.2 (Arithmetic progressions, $a_n = a + n d$ with $a \ge 2, d \ge 1$)**:
  - `arith_not_producedByWgaa`: $(a_n)$ cannot be obtained from the WGAA.
  - `arith_dvd_approx`: explicit sequence
    $b_n = (a + nd)(a + (n + 1)d) / d - 1$ when $d \mid a^2$, including the closed-form sum
    $\sum_{n=1}^\infty 1 / (n^2 + 3n + 1) = \pi \tan(\sqrt{5}\pi / 2) / \sqrt{5}$ for
    $(a, d) = (2, 1)$.
  - `arith_not_dvd_approx`: explicit sequence
    $b_n = \lfloor (a + nd)(a + (n + 1)d) / d \rfloor$ when $d \nmid a^2$, including the closed-form
    sum $\sum_{n=1}^\infty 1 / (2n^2 + 4n + 1) = (-2 - \sqrt{2}\pi \cot(\pi / \sqrt{2})) / 4$ for
    $(a, d) = (3, 2)$.
- **Subsection 5.3 (Fibonacci sequence)**:
  - `fib_cassini_int` and `fib_floor_formula`: Cassini's identity and the exact floor formula for
    $\lfloor F_{m+1} F_{m+2} / F_m \rfloor$ ($m \ge 2$).
  - `fib_tail_representation`: faithful formalization for $a_n^{\text{paper}} = F_{n+1}$ ($n \ge 1$)
    showing `\eqref{e17}` and $a_n^{\text{paper}} = G(\theta - \sum_{i=1}^{n-1} 1 / b_i)$ hold for
    all $n \ge 2$, and `fib_shifted_wgaa` for the shifted sequence $a'_n = F_{n+3}$ ($n \ge 0$).
  - `fib_errata_n1_counterexample` and `fib_errata_n2_counterexample`: counterexamples documenting
    the boundary behaviors at $n = 1$ ($F_2 = 1 \ne G(\theta)$) and $n = 2$
    ($\lfloor F_3 F_4 / F_2 \rfloor = 6 \ne 5 = F_5$).

## Source correspondence

- Section 5 (`arXiv:2302.01747`, lines 480–550): Subsections 5.1, 5.2, and 5.3.

## Formalization Notes

1. **Subsection 5.3 (`arXiv:2302.01747`, lines 540–543)**: With $a_n = F_{n+1}$ for $n \ge 1$, the
   first term is $a_1 = F_2 = 1$, whereas $G(\theta) \ge 2$ for every $\theta \in (0, 1]$ (and the
   standing hypothesis is $a_1 \ge 2$, with `\eqref{e17}` undefined at $a_1 = 1$). The properties
   `\eqref{e17}` and $a_n = G(\theta - \sum_{i=1}^{n-1} 1 / b_i)$ hold for all $n \ge 2$ (and from
   the first term onward if shifted to $a'_n = F_{n+2}$ for $n \ge 1$).
2. **Subsection 5.3 (`arXiv:2302.01747`, lines 545–548)**: At $n = 2$ (even, $n > 1$),
   $F_2 = 1$, so $\lfloor F_3 F_4 / F_2 \rfloor = 6 = F_5 + 1 \ne F_5$, and $b_2 = 6$ violates
   `\eqref{e17}` at $n = 2$, whereas the paper's parity branch $b_2 = F_5 = 5$ satisfies
   `\eqref{e17}` and $\lfloor F_{n+1} F_{n+2} / F_n \rfloor = F_{n+3}$ holds for all even
   $n \ge 4$.
-/

@[expose] public section

namespace Papers.arxiv_2302_01747

open Filter Finset Set Topology

/-- Helper bridge: if $(a_n)_{n=0}^\infty$ is non-decreasing with $a_0 \ge 2$ and $a_n \to \infty$,
and $(b_n)_{n=0}^\infty$ ($b_n \ge 1$) satisfies `\eqref{e17}`, namely
$1 / a_n - 1 / a_{n+1} < 1 / b_n < 1 / (a_n - 1) - 1 / (a_{n+1} - 1)$ for all $n$, then
$\theta := \sum_{n=0}^\infty 1 / b_n \in (0, 1)$, $(b_n)$ is a weak greedy approximation of
$\theta$, and $a_n = G(\theta - \sum_{i < n} 1 / b_i)$ for all $n$. -/
theorem representation_of_e17 {a b : ℕ → ℕ} (ha_mono : Monotone a) (ha0 : 2 ≤ a 0)
    (ha_top : Tendsto a atTop atTop) (hb1 : ∀ n, 1 ≤ b n)
    (he17 : ∀ n, (1 : ℝ) / a n - (1 : ℝ) / a (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n < (1 : ℝ) / ((a n : ℝ) - 1) - (1 : ℝ) / ((a (n + 1) : ℝ) - 1)) :
    let θ : ℝ := ∑' n, (1 : ℝ) / b n
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsWeakGreedyApprox θ b ∧
      ∀ n, a n = greedyDenom (θ - partialInvSum b n) := by
  intro θ
  have ha_ge2 : ∀ n, 2 ≤ a n := fun n ↦ le_trans ha0 (ha_mono (Nat.zero_le n))
  have hb_summ : Summable (fun n ↦ (1 : ℝ) / b n) := by
    have hbdd : BddAbove (Set.range (fun K ↦ ∑ n ∈ Finset.range K, (1 : ℝ) / b n)) := by
      refine ⟨(1 : ℝ) / ((a 0 : ℝ) - 1), ?_⟩
      rintro _ ⟨K, rfl⟩
      have htel : ∑ n ∈ Finset.range K, (1 : ℝ) / b n ≤
          (1 : ℝ) / ((a 0 : ℝ) - 1) - (1 : ℝ) / ((a K : ℝ) - 1) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ]; linarith [(he17 K).2]
      have hposK : 0 ≤ (1 : ℝ) / ((a K : ℝ) - 1) := by
        have : (2 : ℝ) ≤ a K := by exact_mod_cast ha_ge2 K
        have : (0 : ℝ) < (a K : ℝ) - 1 := by linarith
        positivity
      linarith
    have hlim := tendsto_atTop_ciSup (fun m₁ m₂ h12 ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12) (fun _ _ _ ↦ by positivity))
      hbdd
    exact ⟨_, (hasSum_iff_tendsto_nat_of_nonneg (f := fun n ↦ (1 : ℝ) / b n)
      (fun _ ↦ by positivity) _).mpr hlim⟩
  have htail : ∀ j : ℕ,
      (1 : ℝ) / a j < ∑' i, (1 : ℝ) / b (j + i) ∧
      ∑' i, (1 : ℝ) / b (j + i) < (1 : ℝ) / ((a j : ℝ) - 1) := by
    intro j
    have hshift : Summable (fun i ↦ (1 : ℝ) / b (j + i)) := by
      simpa [add_comm] using (summable_nat_add_iff j).mpr hb_summ
    have hlim_t : Tendsto (fun K ↦ ∑ i ∈ Finset.range K, (1 : ℝ) / b (j + i))
        atTop (nhds (∑' i, (1 : ℝ) / b (j + i))) :=
      (hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / b (j + i))
        (fun _ ↦ by positivity) _).mp hshift.hasSum
    have htop_j : Tendsto (fun K ↦ (a (j + K) : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop.comp ha_top) B
        exact ⟨M, fun K hK ↦ hM (j + K) (by omega)⟩
    have hlow : ∀ K,
        (1 : ℝ) / a j - (1 : ℝ) / a (j + K) ≤ ∑ i ∈ Finset.range K, (1 : ℝ) / b (j + i) := by
      intro K; induction K with | zero => simp | succ K ih =>
        rw [Finset.sum_range_succ, show j + (K + 1) = (j + K) + 1 by omega]
        linarith [(he17 (j + K)).1]
    have hhigh : ∀ K, ∑ i ∈ Finset.range K, (1 : ℝ) / b (j + i) ≤
        (1 : ℝ) / ((a j : ℝ) - 1) - (1 : ℝ) / ((a (j + K) : ℝ) - 1) := by
      intro K; induction K with | zero => simp | succ K ih =>
        rw [Finset.sum_range_succ, show j + (K + 1) = (j + K) + 1 by omega]
        linarith [(he17 (j + K)).2]
    have hle1 : (1 : ℝ) / a j ≤ ∑' i, (1 : ℝ) / b (j + i) := by
      simpa using le_of_tendsto_of_tendsto
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop_j)) hlim_t
        (Eventually.of_forall hlow)
    have hle2 : ∑' i, (1 : ℝ) / b (j + i) ≤ (1 : ℝ) / ((a j : ℝ) - 1) := by
      simpa using le_of_tendsto_of_tendsto hlim_t
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (htop_j.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))))
        (Eventually.of_forall hhigh)
    have hshift1 : Summable (fun i ↦ (1 : ℝ) / b ((j + 1) + i)) := by
      simpa [add_comm] using (summable_nat_add_iff (j + 1)).mpr hb_summ
    have htsum_succ : ∑' i, (1 : ℝ) / b (j + i) =
        (1 : ℝ) / b j + ∑' i, (1 : ℝ) / b ((j + 1) + i) := by
      have h0 := hshift.tsum_eq_zero_add
      have hcongr : (fun i ↦ (1 : ℝ) / b (j + (i + 1))) = fun i ↦ (1 : ℝ) / b ((j + 1) + i) := by
        ext i; ring_nf
      rw [h0, hcongr, add_zero]
    have hlow1 : ∀ K, (1 : ℝ) / a (j + 1) - (1 : ℝ) / a ((j + 1) + K) ≤
        ∑ i ∈ Finset.range K, (1 : ℝ) / b ((j + 1) + i) := by
      intro K; induction K with | zero => simp | succ K ih =>
        rw [Finset.sum_range_succ, show (j + 1) + (K + 1) = ((j + 1) + K) + 1 by omega]
        linarith [(he17 ((j + 1) + K)).1]
    have hhigh1 : ∀ K, ∑ i ∈ Finset.range K, (1 : ℝ) / b ((j + 1) + i) ≤
        (1 : ℝ) / ((a (j + 1) : ℝ) - 1) - (1 : ℝ) / ((a ((j + 1) + K) : ℝ) - 1) := by
      intro K; induction K with | zero => simp | succ K ih =>
        rw [Finset.sum_range_succ, show (j + 1) + (K + 1) = ((j + 1) + K) + 1 by omega]
        linarith [(he17 ((j + 1) + K)).2]
    have hlim_t1 : Tendsto (fun K ↦ ∑ i ∈ Finset.range K, (1 : ℝ) / b ((j + 1) + i))
        atTop (nhds (∑' i, (1 : ℝ) / b ((j + 1) + i))) :=
      (hasSum_iff_tendsto_nat_of_nonneg (f := fun i ↦ (1 : ℝ) / b ((j + 1) + i))
        (fun _ ↦ by positivity) _).mp hshift1.hasSum
    have htop_j1 : Tendsto (fun K ↦ (a ((j + 1) + K) : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_natCast_atTop_atTop.comp ha_top) B
        exact ⟨M, fun K hK ↦ hM ((j + 1) + K) (by omega)⟩
    have hle1_next : (1 : ℝ) / a (j + 1) ≤ ∑' i, (1 : ℝ) / b ((j + 1) + i) := by
      simpa using le_of_tendsto_of_tendsto
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop_j1)) hlim_t1
        (Eventually.of_forall hlow1)
    have hle2_next : ∑' i, (1 : ℝ) / b ((j + 1) + i) ≤ (1 : ℝ) / ((a (j + 1) : ℝ) - 1) := by
      simpa using le_of_tendsto_of_tendsto hlim_t1
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (htop_j1.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))))
        (Eventually.of_forall hhigh1)
    exact ⟨by linarith [(he17 j).1], by linarith [(he17 j).2]⟩
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0' := htail 0
    simp only [zero_add] at h0'
    have hpos0 : (0 : ℝ) < 1 / (a 0 : ℝ) := by
      have : (0 : ℝ) < a 0 := by exact_mod_cast (show 0 < a 0 by omega)
      positivity
    have ha0_le1 : (1 : ℝ) / ((a 0 : ℝ) - 1) ≤ 1 := by
      have : (2 : ℝ) ≤ a 0 := by exact_mod_cast ha0
      rw [div_le_one (by linarith)]; linarith
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hwga : IsWeakGreedyApprox θ b :=
    (isWeakGreedyApprox_iff_hasSum hb1).mpr hb_summ.hasSum
  refine ⟨hθ_mem, hwga, fun n ↦ ?_⟩
  have hrem_eq : θ - partialInvSum b n = ∑' i, (1 : ℝ) / b (n + i) := by
    have hshift := ((summable_nat_add_iff n).mpr hb_summ).hasSum
    have huniq := hb_summ.hasSum.unique ((hasSum_nat_add_iff n).mp hshift)
    have hcongr : (fun i ↦ (1 : ℝ) / b (i + n)) = fun i ↦ (1 : ℝ) / b (n + i) := by
      ext i; ring_nf
    rw [hcongr] at huniq
    rw [partialInvSum_def]
    dsimp [θ]; linarith
  have hrem_pos : 0 < θ - partialInvSum b n := by
    have : (0 : ℝ) < 1 / (a n : ℝ) := by
      have : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := ha_ge2 n; omega)
      positivity
    linarith [(htail n).1]
  have hrem_le1 : θ - partialInvSum b n ≤ 1 := by
    have : (1 : ℝ) / ((a n : ℝ) - 1) ≤ 1 := by
      have : (2 : ℝ) ≤ a n := by exact_mod_cast ha_ge2 n
      rw [div_le_one (by linarith)]; linarith
    linarith [(htail n).2]
  rw [eq_comm, greedyDenom_eq_iff hrem_pos hrem_le1 (a n)]
  have hcast_sub : ((a n - 1 : ℕ) : ℝ) = (a n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ a n by have := ha_ge2 n; omega)
  rw [hcast_sub]
  exact ⟨ha_ge2 n, by linarith [(htail n).1], by linarith [(htail n).2]⟩

/-! ### Subsection 5.1: Geometric progressions -/

/-- Geometric progression $a_n = a r^n$ ($a, r \ge 2$). -/
def geomSeq (a r n : ℕ) : ℕ :=
  a * r ^ n

private lemma geomSeq_mono_tendsto {a r : ℕ} (ha : 2 ≤ a) (hr : 2 ≤ r) :
    Monotone (geomSeq a r) ∧ 2 ≤ geomSeq a r 0 ∧ Tendsto (geomSeq a r) atTop atTop := by
  refine ⟨fun m n hmn ↦ Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) hmn),
    by simp [geomSeq]; omega, ?_⟩
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < r)) B
  exact ⟨N, fun n hn ↦ by have := hN n hn; dsimp [geomSeq]; nlinarith⟩

/-- Subsection 5.1: every geometric progression $a_n = a r^n$ ($a, r \ge 2$) is obtainable from
the WGAA applied to some $\theta \in (0, 1)$. -/
theorem geom_isProducedByWgaa {a r : ℕ} (ha : 2 ≤ a) (hr : 2 ≤ r) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b : ℕ → ℕ, IsProducedByWgaa θ (geomSeq a r) b := by
  obtain ⟨hmono, ha0, htop⟩ := geomSeq_mono_tendsto ha hr
  rw [← exists_wgaa_iff_not_tendsto_ratio_one hmono ha0 htop]
  intro hlim
  have hconst : (fun n ↦ (geomSeq a r (n + 1) : ℝ) / geomSeq a r n) = fun _ ↦ (r : ℝ) := by
    ext n
    simp only [geomSeq, pow_succ, Nat.cast_mul]
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hrn_ne : ((r : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast (show r ≠ 0 by omega))
    field_simp
  rw [hconst] at hlim
  have hr_eq1 : (r : ℝ) = 1 := tendsto_nhds_unique (tendsto_const_nhds (x := (r : ℝ))) hlim
  have : r = 1 := by exact_mod_cast hr_eq1
  omega

/-- Subsection 5.1, Case 1: if $(r - 1) \mid a$, then $b_n = a r^{n+1} / (r - 1) - 1$ satisfies
`\eqref{e17}` and produces a WGAA representation of $a_n = a r^n$. -/
theorem geom_dvd_wgaa {a r : ℕ} (ha : 2 ≤ a) (hr : 2 ≤ r) (hdvd : (r - 1) ∣ a) :
    let b : ℕ → ℕ := fun n ↦ a * r ^ (n + 1) / (r - 1) - 1
    let θ : ℝ := ∑' n, (1 : ℝ) / b n
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsProducedByWgaa θ (geomSeq a r) b := by
  intro b θ
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this; simp at hk; omega
  have hb_eq : ∀ n, b n = k * r ^ (n + 1) - 1 := fun n ↦ by
    dsimp [b]
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < r - 1)]
  have hb1 : ∀ n, 1 ≤ b n := fun n ↦ by
    rw [hb_eq]
    have : r ≤ r ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) r
    have : 2 ≤ k * r ^ (n + 1) := by nlinarith
    omega
  have he17 : ∀ n,
      (1 : ℝ) / geomSeq a r n - (1 : ℝ) / geomSeq a r (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n <
        (1 : ℝ) / ((geomSeq a r n : ℝ) - 1) - (1 : ℝ) / ((geomSeq a r (n + 1) : ℝ) - 1) := by
    intro n
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)
    have ha_cast : (a : ℝ) = (r - 1 : ℕ) * k := by exact_mod_cast hk
    have ha_real : (a : ℝ) = ((r : ℝ) - 1) * k := by rwa [hr_cast] at ha_cast
    have hb_cast : (b n : ℝ) = (k : ℝ) * (r : ℝ) ^ (n + 1) - 1 := by
      rw [hb_eq]
      have hge1 : 1 ≤ k * r ^ (n + 1) := by
        have : 1 ≤ r ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [Nat.cast_sub (R := ℝ) hge1, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hrn_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ n := one_le_pow₀ (by linarith)
    have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := by positivity
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb1 n
    have han_ge2 : (2 : ℝ) ≤ geomSeq a r n := by
      exact_mod_cast (show 2 ≤ a * r ^ n by have := Nat.one_le_pow n r (by omega); nlinarith)
    have hasucc_ge2 : (2 : ℝ) ≤ geomSeq a r (n + 1) := by
      exact_mod_cast (show 2 ≤ a * r ^ (n + 1) by
        have := Nat.one_le_pow (n + 1) r (by omega); nlinarith)
    simp only [geomSeq, Nat.cast_mul, Nat.cast_pow, pow_succ] at *
    rw [ha_real, hb_cast]
    refine ⟨?_, ?_⟩
    · have h1' : (1 : ℝ) / (((r : ℝ) - 1) * k * (r : ℝ) ^ n) -
          (1 : ℝ) / (((r : ℝ) - 1) * k * ((r : ℝ) ^ n * r)) =
          (1 : ℝ) / ((k : ℝ) * ((r : ℝ) ^ n * r)) := by
        have hne1 : (r : ℝ) - 1 ≠ 0 := by linarith
        have hne2 : (k : ℝ) ≠ 0 := by linarith
        have hne3 : (r : ℝ) ≠ 0 := by linarith
        field_simp
      rw [h1']
      refine (one_div_lt_one_div ?_ ?_).mpr (by linarith)
      · nlinarith
      · nlinarith
    · have hd1 : 0 < ((r : ℝ) - 1) * k * (r : ℝ) ^ n - 1 := by nlinarith
      have hd2 : 0 < ((r : ℝ) - 1) * k * ((r : ℝ) ^ n * r) - 1 := by nlinarith
      have hd3 : 0 < (k : ℝ) * ((r : ℝ) ^ n * r) - 1 := by nlinarith
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_lt_div_iff₀ hd3 (mul_pos hd1 hd2)]
      nlinarith
  obtain ⟨hmono, ha0, htop⟩ := geomSeq_mono_tendsto ha hr
  obtain ⟨hθ, hwga, ha_eq⟩ := representation_of_e17 hmono ha0 htop hb1 he17
  refine ⟨hθ, ?_⟩
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)
  have ha_cast : (a : ℝ) = (r - 1 : ℕ) * k := by exact_mod_cast hk
  have ha_real : (a : ℝ) = ((r : ℝ) - 1) * k := by rwa [hr_cast] at ha_cast
  refine ⟨(r : ℝ) / ((r : ℝ) - 1), ?_, Set.univ, Set.infinite_univ, ha_eq,
    fun n ↦ (ha_eq n) ▸ hwga.2.2 n, fun n _ ↦ ?_⟩
  · rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  · have hb_cast : (b n : ℝ) = (k : ℝ) * (r : ℝ) ^ (n + 1) - 1 := by
      rw [hb_eq]
      have hge1 : 1 ≤ k * r ^ (n + 1) := by
        have : 1 ≤ r ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [Nat.cast_sub (R := ℝ) hge1, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    simp only [geomSeq, Nat.cast_mul, Nat.cast_pow]
    rw [hb_cast, pow_succ, ha_real, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := by positivity
    nlinarith

/-- Subsection 5.1, Case 2: if $(r - 1) \nmid a$, then $b_n = \lfloor a r^{n+1} / (r - 1) \rfloor$
satisfies `\eqref{e17}` and produces a WGAA representation of $a_n = a r^n$. -/
theorem geom_not_dvd_wgaa {a r : ℕ} (ha : 2 ≤ a) (hr : 2 ≤ r) (hndvd : ¬ ((r - 1) ∣ a)) :
    let b : ℕ → ℕ := fun n ↦ (a * r ^ (n + 1)) / (r - 1)
    let θ : ℝ := ∑' n, (1 : ℝ) / b n
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsProducedByWgaa θ (geomSeq a r) b := by
  intro b θ
  have hr1_pos : 0 < r - 1 := by omega
  have hndvd_pow : ∀ n, ¬ ((r - 1) ∣ a * r ^ (n + 1)) := by
    intro n hdvd
    have hcop : Nat.Coprime (r - 1) (r ^ (n + 1)) := by
      refine Nat.Coprime.pow_right (n + 1) ?_
      have : r = (r - 1) + 1 := by omega
      rw [this]
      simp
    exact hndvd (hcop.dvd_of_dvd_mul_right hdvd)
  have hb_rem : ∀ n, b n * (r - 1) < a * r ^ (n + 1) ∧
      a * r ^ (n + 1) < (b n + 1) * (r - 1) := by
    intro n
    refine ⟨lt_of_le_of_ne (Nat.div_mul_le_self _ _) fun heq ↦ hndvd_pow n ?_, ?_⟩
    · exact ⟨b n, by linarith [Nat.mul_comm (b n) (r - 1)]⟩
    · dsimp [b]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hr1_pos
  have hb1 : ∀ n, 1 ≤ b n := fun n ↦ by
    have hlt := (hb_rem n).2
    by_contra h0
    have hb0 : b n = 0 := by omega
    rw [hb0, zero_add, one_mul] at hlt
    have hpow : r ≤ r ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) r
    have hprod : 2 * r ≤ a * r ^ (n + 1) := Nat.mul_le_mul ha hpow
    omega
  have he17 : ∀ n,
      (1 : ℝ) / geomSeq a r n - (1 : ℝ) / geomSeq a r (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n <
        (1 : ℝ) / ((geomSeq a r n : ℝ) - 1) - (1 : ℝ) / ((geomSeq a r (n + 1) : ℝ) - 1) := by
    intro n
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)
    have hrem1 : (b n : ℝ) * ((r : ℝ) - 1) < (a : ℝ) * (r : ℝ) ^ (n + 1) := by
      have : ((b n * (r - 1) : ℕ) : ℝ) < ((a * r ^ (n + 1) : ℕ) : ℝ) :=
        by exact_mod_cast (hb_rem n).1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hr_cast] at this
      exact this
    have hrem2 : (a : ℝ) * (r : ℝ) ^ (n + 1) < ((b n : ℝ) + 1) * ((r : ℝ) - 1) := by
      have : ((a * r ^ (n + 1) : ℕ) : ℝ) < (((b n + 1) * (r - 1) : ℕ) : ℝ) :=
        by exact_mod_cast (hb_rem n).2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hr_cast] at this
      exact this
    have ha_ge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hrn_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ n := one_le_pow₀ (by linarith)
    have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := by positivity
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb1 n
    simp only [geomSeq, Nat.cast_mul, Nat.cast_pow, pow_succ] at *
    refine ⟨?_, ?_⟩
    · have h1' : (1 : ℝ) / ((a : ℝ) * (r : ℝ) ^ n) -
          (1 : ℝ) / ((a : ℝ) * ((r : ℝ) ^ n * r)) =
          ((r : ℝ) - 1) / ((a : ℝ) * ((r : ℝ) ^ n * r)) := by
        have : (a : ℝ) ≠ 0 := by linarith
        have : (r : ℝ) ≠ 0 := by linarith
        field_simp
      rw [h1', div_lt_div_iff₀ (by positivity) hbn_pos]
      nlinarith
    · have hd1 : 0 < (a : ℝ) * (r : ℝ) ^ n - 1 := by nlinarith
      have hd2 : 0 < (a : ℝ) * ((r : ℝ) ^ n * r) - 1 := by nlinarith
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_lt_div_iff₀ hbn_pos (mul_pos hd1 hd2)]
      nlinarith
  obtain ⟨hmono, ha0, htop⟩ := geomSeq_mono_tendsto ha hr
  obtain ⟨hθ, hwga, ha_eq⟩ := representation_of_e17 hmono ha0 htop hb1 he17
  refine ⟨hθ, ?_⟩
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)
  refine ⟨(r : ℝ) / ((r : ℝ) - 1), ?_, Set.univ, Set.infinite_univ, ha_eq,
    fun n ↦ (ha_eq n) ▸ hwga.2.2 n, fun n _ ↦ ?_⟩
  · rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  · have hrem1 : (b n : ℝ) * ((r : ℝ) - 1) < (a : ℝ) * (r : ℝ) ^ (n + 1) := by
      have : ((b n * (r - 1) : ℕ) : ℝ) < ((a * r ^ (n + 1) : ℕ) : ℝ) :=
        by exact_mod_cast (hb_rem n).1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hr_cast] at this
      exact this
    simp only [geomSeq, Nat.cast_mul, Nat.cast_pow]
    rw [pow_succ] at hrem1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith

/-- Subsection 5.1 concrete examples: $(a, r) = (2, 3)$ gives $b_n = 3^{n+1} - 1$, and
$(a, r) = (2, 4)$ gives $b_n = \lfloor 2^{2n+3} / 3 \rfloor = 2(4^{n+1} - 1) / 3$. -/
theorem geom_concrete_examples (n : ℕ) :
    (2 * 3 ^ (n + 1) / (3 - 1) - 1 = 3 ^ (n + 1) - 1) ∧
    ((2 * 4 ^ (n + 1)) / (4 - 1) = 2 * (4 ^ (n + 1) - 1) / 3) := by
  refine ⟨by omega, ?_⟩
  have hmod : 3 ∣ (4 ^ (n + 1) - 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      have hge1 : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
      refine ⟨4 * k + 1, ?_⟩
      calc
        4 ^ (n + 2) - 1 = 4 * (4 ^ (n + 1) - 1) + 3 := by
          rw [pow_succ']
          omega
        _ = 3 * (4 * k + 1) := by rw [hk]; ring
  obtain ⟨k, hk⟩ := hmod
  have hge1 : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 * 4 ^ (n + 1) = (2 * k) * 3 + 2 := by omega
  have h2 : 2 * (4 ^ (n + 1) - 1) = (2 * k) * 3 := by omega
  change (2 * 4 ^ (n + 1)) / 3 = 2 * (4 ^ (n + 1) - 1) / 3
  omega

/-- Subsection 5.1 numerical evaluation (`main.tex:496`): for $a = 2, r = 3$,
$\theta = \sum_{n=0}^\infty \frac{1}{3^{n+1} -
  1} \in (0.68214, 0.68216)$ ($\theta \approx 0.68215$). -/
theorem geom_two_three_theta_approx :
    (0.68214 : ℝ) < ∑' n : ℕ, (1 : ℝ) / ((3 ^ (n + 1) : ℕ) - 1 : ℝ) ∧
      ∑' n : ℕ, (1 : ℝ) / ((3 ^ (n + 1) : ℕ) - 1 : ℝ) < (0.68216 : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((3 ^ (n + 1) : ℕ) - 1 : ℝ)
  change (0.68214 : ℝ) < ∑' n, f n ∧ ∑' n, f n < (0.68216 : ℝ)
  have hf_bound : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
    intro n
    have hpow_ge : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hden_ge : (2 : ℝ) * (3 : ℝ) ^ n ≤ ((3 ^ (n + 1) : ℕ) - 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      linarith
    have hden_pos : (0 : ℝ) < ((3 ^ (n + 1) : ℕ) - 1 : ℝ) := by
      have : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      linarith
    refine ⟨by positivity, ?_⟩
    calc
      f n = (1 : ℝ) / ((3 ^ (n + 1) : ℕ) - 1 : ℝ) := rfl
      _ ≤ (1 : ℝ) / ((2 : ℝ) * (3 : ℝ) ^ n) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
          rw [one_div_pow]
          ring
  have hg : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf : Summable f :=
    hg.of_nonneg_of_le (fun n ↦ (hf_bound n).1) (fun n ↦ (hf_bound n).2)
  have hsplit := hf.sum_add_tsum_nat_add 12
  have htail_nonneg : 0 ≤ ∑' k : ℕ, f (k + 12) :=
    tsum_nonneg fun k ↦ (hf_bound (k + 12)).1
  have htail_summ : Summable (fun k : ℕ ↦ f (k + 12)) :=
    (summable_nat_add_iff 12).mpr hf
  have hgeom_tail : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 / 3 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∑' k : ℕ, f (k + 12) ≤
      ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 - (1 / 3 : ℝ))⁻¹ := by
    calc
      ∑' k : ℕ, f (k + 12) ≤
          ∑' k : ℕ, ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 / 3 : ℝ) ^ k := by
        refine htail_summ.tsum_le_tsum (fun k ↦ ?_) hgeom_tail
        calc
          f (k + 12) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (k + 12) := (hf_bound (k + 12)).2
          _ = ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 / 3 : ℝ) ^ k := by
              rw [pow_add]
              ring
      _ = ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 - (1 / 3 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hsum_low : (0.68214 : ℝ) < ∑ n ∈ Finset.range 12, f n := by
    norm_num [Finset.sum_range_succ, f]
  have hsum_high : (∑ n ∈ Finset.range 12, f n) +
      ((1 / 2 : ℝ) * (1 / 3 : ℝ) ^ 12) * (1 - (1 / 3 : ℝ))⁻¹ < (0.68216 : ℝ) := by
    norm_num [Finset.sum_range_succ, f]
  rw [← hsplit]
  exact ⟨by linarith, by linarith⟩

/-- Subsection 5.1 numerical evaluation (`main.tex:506`): for $a = 2, r = 4$,
$\theta = \sum_{n=0}^\infty \frac{1}{2(4^{n+1} -
  1) / 3} \in (0.63164, 0.63166)$ ($\theta \approx 0.63165$). -/
theorem geom_two_four_theta_approx :
    (0.63164 : ℝ) < ∑' n : ℕ, (1 : ℝ) / ((2 * (4 ^ (n + 1) - 1) / 3 : ℕ) : ℝ) ∧
      ∑' n : ℕ, (1 : ℝ) / ((2 * (4 ^ (n + 1) - 1) / 3 : ℕ) : ℝ) < (0.63166 : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((2 * (4 ^ (n + 1) - 1) / 3 : ℕ) : ℝ)
  change (0.63164 : ℝ) < ∑' n, f n ∧ ∑' n, f n < (0.63166 : ℝ)
  have hf_bound : ∀ n : ℕ, 0 ≤ f n ∧ f n ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hpow_nat : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    have hnat_ge : 2 * 4 ^ n ≤ 2 * (4 ^ (n + 1) - 1) / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), pow_succ']
      omega
    have hden_ge : (2 : ℝ) * (4 : ℝ) ^ n ≤ ((2 * (4 ^ (n + 1) - 1) / 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat_ge
    refine ⟨by positivity, ?_⟩
    calc
      f n = (1 : ℝ) / ((2 * (4 ^ (n + 1) - 1) / 3 : ℕ) : ℝ) := rfl
      _ ≤ (1 : ℝ) / ((2 : ℝ) * (4 : ℝ) ^ n) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
          rw [one_div_pow]
          ring
  have hg : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hf : Summable f :=
    hg.of_nonneg_of_le (fun n ↦ (hf_bound n).1) (fun n ↦ (hf_bound n).2)
  have hsplit := hf.sum_add_tsum_nat_add 10
  have htail_nonneg : 0 ≤ ∑' k : ℕ, f (k + 10) :=
    tsum_nonneg fun k ↦ (hf_bound (k + 10)).1
  have htail_summ : Summable (fun k : ℕ ↦ f (k + 10)) :=
    (summable_nat_add_iff 10).mpr hf
  have hgeom_tail : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∑' k : ℕ, f (k + 10) ≤
      ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 - (1 / 4 : ℝ))⁻¹ := by
    calc
      ∑' k : ℕ, f (k + 10) ≤
          ∑' k : ℕ, ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 / 4 : ℝ) ^ k := by
        refine htail_summ.tsum_le_tsum (fun k ↦ ?_) hgeom_tail
        calc
          f (k + 10) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 10) := (hf_bound (k + 10)).2
          _ = ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 / 4 : ℝ) ^ k := by
              rw [pow_add]
              ring
      _ = ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 - (1 / 4 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hsum_low : (0.63164 : ℝ) < ∑ n ∈ Finset.range 10, f n := by
    norm_num [Finset.sum_range_succ, f]
  have hsum_high : (∑ n ∈ Finset.range 10, f n) +
      ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 10) * (1 - (1 / 4 : ℝ))⁻¹ < (0.63166 : ℝ) := by
    norm_num [Finset.sum_range_succ, f]
  rw [← hsplit]
  exact ⟨by linarith, by linarith⟩

/-! ### Subsection 5.2: Arithmetic progressions -/

/-- Arithmetic progression $a_n = a + n d$ ($a \ge 2, d \ge 1$). -/
def arithSeq (a d n : ℕ) : ℕ :=
  a + n * d

/-- Subsection 5.2: an arithmetic progression $a_n = a + n d$ ($a \ge 2, d \ge 1$) cannot be
obtained from the WGAA. -/
theorem arith_not_producedByWgaa {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ b : ℕ → ℕ, ¬ IsProducedByWgaa θ (arithSeq a d) b := by
  have hmono : Monotone (arithSeq a d) := fun m n hmn ↦ by
    simp only [arithSeq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d hmn) a
  have htop : Tendsto (arithSeq a d) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ ?_⟩
    simp only [arithSeq]
    nlinarith
  have hlim : Tendsto (fun n ↦ (arithSeq a d (n + 1) : ℝ) / arithSeq a d n) atTop (nhds 1) := by
    have heq : (fun n ↦ (arithSeq a d (n + 1) : ℝ) / arithSeq a d n) =
        fun n : ℕ ↦ 1 + (d : ℝ) / ((a : ℝ) + (n : ℝ) * d) := by
      ext n
      simp only [arithSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hden : (0 : ℝ) < (a : ℝ) + (n : ℝ) * d := by positivity
      field_simp
      ring
    rw [heq]
    have hden_top : Tendsto (fun n : ℕ ↦ (a : ℝ) + (n : ℝ) * d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < d)) B
        exact ⟨N, fun n hn ↦ by linarith [hN n hn, (Nat.cast_nonneg (α := ℝ) a)]⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop hden_top)
  intro θ hθ b hprod
  exact ((exists_wgaa_iff_not_tendsto_ratio_one hmono (by simp [arithSeq]; omega) htop).mpr
    ⟨θ, hθ, b, hprod⟩) hlim

/-- Subsection 5.2, Case 1: if $d \mid a^2$, then
$b_n = (a + n d)(a + (n + 1) d) / d - 1$ satisfies `\eqref{e17}` and yields a weak greedy
approximation of $\theta = \sum_{n=0}^\infty 1 / b_n$ with greedy denominators $a_n = a + nd$. -/
theorem arith_dvd_approx {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) (hdvd : d ∣ a ^ 2) :
    let b : ℕ → ℕ := fun n ↦ (arithSeq a d n * arithSeq a d (n + 1)) / d - 1
    let θ : ℝ := ∑' n, (1 : ℝ) / b n
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsWeakGreedyApprox θ b ∧
      ∀ n, arithSeq a d n = greedyDenom (θ - partialInvSum b n) := by
  intro b θ
  obtain ⟨q, hq⟩ := hdvd
  have hprod_eq : ∀ n, arithSeq a d n * arithSeq a d (n + 1) =
      d * (q + (2 * n + 1) * a + n * (n + 1) * d) := fun n ↦ by
    simp only [arithSeq]
    calc
      (a + n * d) * (a + (n + 1) * d) = a ^ 2 + d * ((2 * n + 1) * a + n * (n + 1) * d) := by
        ring
      _ = d * (q + (2 * n + 1) * a + n * (n + 1) * d) := by rw [hq]; ring
  have hb_eq : ∀ n, b n = q + (2 * n + 1) * a + n * (n + 1) * d - 1 := fun n ↦ by
    dsimp [b]
    rw [hprod_eq, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
  have hb1 : ∀ n, 1 ≤ b n := fun n ↦ by
    rw [hb_eq]
    have : 2 ≤ (2 * n + 1) * a := by nlinarith
    omega
  have he17 : ∀ n,
      (1 : ℝ) / arithSeq a d n - (1 : ℝ) / arithSeq a d (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n <
        (1 : ℝ) / ((arithSeq a d n : ℝ) - 1) - (1 : ℝ) / ((arithSeq a d (n + 1) : ℝ) - 1) := by
    intro n
    have hb_cast : (b n : ℝ) = ((arithSeq a d n : ℝ) * arithSeq a d (n + 1)) / d - 1 := by
      have hcast1 : ((b n + 1 : ℕ) : ℝ) * d =
          ((arithSeq a d n * arithSeq a d (n + 1) : ℕ) : ℝ) := by
        have hnat : (b n + 1) * d = arithSeq a d n * arithSeq a d (n + 1) := by
          have hb_succ : b n + 1 = q + (2 * n + 1) * a + n * (n + 1) * d := by
            rw [hb_eq]
            have : 2 ≤ (2 * n + 1) * a := by nlinarith
            omega
          rw [hb_succ, hprod_eq, Nat.mul_comm]
        exact_mod_cast hnat
      push_cast at hcast1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      rw [eq_sub_iff_add_eq, ← mul_left_inj' hd_ne, div_mul_cancel₀ _ hd_ne]
      exact hcast1
    have ha_ge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb1 n
    simp only [arithSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hb_cast ⊢
    rw [hb_cast]
    have hx_ge2 : (2 : ℝ) ≤ (a : ℝ) + (n : ℝ) * d := by nlinarith
    have hy_ge3 : (3 : ℝ) ≤ (a : ℝ) + ((n : ℝ) + 1) * d := by nlinarith
    have hd_pos : (0 : ℝ) < d := by linarith
    have hd3 : 0 < ((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d) / d - 1 := by
      rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hd_pos]; nlinarith
    refine ⟨?_, ?_⟩
    · have h1' : (1 : ℝ) / ((a : ℝ) + (n : ℝ) * d) -
          (1 : ℝ) / ((a : ℝ) + ((n : ℝ) + 1) * d) =
          (d : ℝ) / (((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d)) := by
        field_simp
        ring
      rw [h1', div_lt_div_iff₀ (by positivity) hd3]
      have hmul_d : (d : ℝ) *
          (((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d) / d - 1) =
          ((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d) - d := by
        rw [mul_sub, mul_div_cancel₀ _ hd_pos.ne', mul_one]
      nlinarith
    · have hd1 : 0 < (a : ℝ) + (n : ℝ) * d - 1 := by linarith
      have hd2 : 0 < (a : ℝ) + ((n : ℝ) + 1) * d - 1 := by linarith
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_lt_div_iff₀ hd3 (mul_pos hd1 hd2)]
      refine lt_of_mul_lt_mul_right ?_ hd_pos.le
      have hmul_d : (((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d) / d - 1) * d =
          ((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d) - d := by
        rw [sub_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul]
      nlinarith
  have hmono : Monotone (arithSeq a d) := fun m n hmn ↦ by
    simp only [arithSeq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hmn) a
  have htop : Tendsto (arithSeq a d) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ ?_⟩
    simp only [arithSeq]; nlinarith
  exact representation_of_e17 hmono (by simp [arithSeq]; omega) htop hb1 he17

/-- Subsection 5.2, Case 2: if $d \nmid a^2$, then
$b_n = \lfloor (a + n d)(a + (n + 1) d) / d \rfloor$ satisfies `\eqref{e17}` and yields a weak
greedy approximation of $\theta = \sum_{n=0}^\infty 1 / b_n$ with greedy denominators
$a_n = a + nd$. -/
theorem arith_not_dvd_approx {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) (hndvd : ¬ (d ∣ a ^ 2)) :
    let b : ℕ → ℕ := fun n ↦ (arithSeq a d n * arithSeq a d (n + 1)) / d
    let θ : ℝ := ∑' n, (1 : ℝ) / b n
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsWeakGreedyApprox θ b ∧
      ∀ n, arithSeq a d n = greedyDenom (θ - partialInvSum b n) := by
  intro b θ
  have hndvd_prod : ∀ n, ¬ (d ∣ arithSeq a d n * arithSeq a d (n + 1)) := by
    intro n hdvd
    have hid : arithSeq a d n * arithSeq a d (n + 1) =
        a ^ 2 + d * ((2 * n + 1) * a + n * (n + 1) * d) := by
      simp only [arithSeq]; ring
    rw [hid] at hdvd
    exact hndvd ((Nat.dvd_add_left (dvd_mul_right d _)).mp hdvd)
  have hb_rem : ∀ n, b n * d < arithSeq a d n * arithSeq a d (n + 1) ∧
      arithSeq a d n * arithSeq a d (n + 1) < (b n + 1) * d := by
    intro n
    refine ⟨lt_of_le_of_ne (Nat.div_mul_le_self _ _) fun heq ↦ hndvd_prod n ?_, ?_⟩
    · exact ⟨b n, by linarith [Nat.mul_comm (b n) d]⟩
    · dsimp [b]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add (by omega : 0 < d)
  have hb1 : ∀ n, 1 ≤ b n := fun n ↦ by
    have hlt := (hb_rem n).2
    by_contra h0
    have hb0 : b n = 0 := by omega
    rw [hb0, zero_add, one_mul] at hlt
    simp only [arithSeq] at hlt
    have h1 : 2 ≤ a + n * d := by omega
    have h2 : d ≤ a + (n + 1) * d := by nlinarith
    have h3 : 2 * d ≤ (a + n * d) * (a + (n + 1) * d) := Nat.mul_le_mul h1 h2
    omega
  have he17 : ∀ n,
      (1 : ℝ) / arithSeq a d n - (1 : ℝ) / arithSeq a d (n + 1) < (1 : ℝ) / b n ∧
      (1 : ℝ) / b n <
        (1 : ℝ) / ((arithSeq a d n : ℝ) - 1) - (1 : ℝ) / ((arithSeq a d (n + 1) : ℝ) - 1) := by
    intro n
    have hrem1 : (b n : ℝ) * d < (arithSeq a d n : ℝ) * arithSeq a d (n + 1) := by
      exact_mod_cast (hb_rem n).1
    have hrem2 : (arithSeq a d n : ℝ) * arithSeq a d (n + 1) < ((b n : ℝ) + 1) * d := by
      exact_mod_cast (hb_rem n).2
    have ha_ge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hbn_pos : (0 : ℝ) < b n := by exact_mod_cast hb1 n
    simp only [arithSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hrem1 hrem2 ⊢
    have hx_ge2 : (2 : ℝ) ≤ (a : ℝ) + (n : ℝ) * d := by nlinarith
    have hy_ge3 : (3 : ℝ) ≤ (a : ℝ) + ((n : ℝ) + 1) * d := by nlinarith
    have hd_pos : (0 : ℝ) < d := by linarith
    refine ⟨?_, ?_⟩
    · have h1' : (1 : ℝ) / ((a : ℝ) + (n : ℝ) * d) -
          (1 : ℝ) / ((a : ℝ) + ((n : ℝ) + 1) * d) =
          (d : ℝ) / (((a : ℝ) + (n : ℝ) * d) * ((a : ℝ) + ((n : ℝ) + 1) * d)) := by
        field_simp; ring
      rw [h1', div_lt_div_iff₀ (by positivity) hbn_pos]
      nlinarith
    · have hd1 : 0 < (a : ℝ) + (n : ℝ) * d - 1 := by linarith
      have hd2 : 0 < (a : ℝ) + ((n : ℝ) + 1) * d - 1 := by linarith
      rw [div_sub_div _ _ hd1.ne' hd2.ne', div_lt_div_iff₀ hbn_pos (mul_pos hd1 hd2)]
      nlinarith
  have hmono : Monotone (arithSeq a d) := fun m n hmn ↦ by
    simp only [arithSeq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right d hmn) a
  have htop : Tendsto (arithSeq a d) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ ?_⟩
    simp only [arithSeq]; nlinarith
  exact representation_of_e17 hmono (by simp [arithSeq]; omega) htop hb1 he17

private lemma real_cot_series_rep {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    (Real.pi * Real.cot (Real.pi * x) - 1 / x =
      -(2 * x) * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - x ^ 2)) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - x ^ 2)) := by
  have hx_c : (x : ℂ) ∈ Complex.integerComplement := by
    simpa [Complex.integerComplement] using fun m hm ↦ hx m (Complex.ofReal_injective hm.symm)
  have hx_ne : x ≠ 0 := by simpa using hx 0
  have hcot := cot_series_rep' (x := (x : ℂ)) hx_c
  have hsumm_c := summable_cotTerm (x := (x : ℂ)) hx_c
  have hterm_eq : ∀ n : ℕ,
      (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1))).re =
        -(2 * x) / (((n : ℝ) + 1) ^ 2 - x ^ 2) := by
    intro n
    have h1 : (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1))) =
        (((1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.ofReal_re]
    have hne1 : x - ((n : ℝ) + 1) ≠ 0 := by
      intro h; exact hx (n + 1 : ℕ) (by push_cast; linarith)
    have hne2 : x + ((n : ℝ) + 1) ≠ 0 := by
      intro h; exact hx (-(n + 1 : ℕ)) (by push_cast; linarith)
    have hden1 : x ^ 2 - ((n : ℝ) + 1) ^ 2 ≠ 0 := by
      have : x ^ 2 - ((n : ℝ) + 1) ^ 2 = (x - ((n : ℝ) + 1)) * (x + ((n : ℝ) + 1)) := by ring
      rw [this]; exact mul_ne_zero hne1 hne2
    have hden2 : ((n : ℝ) + 1) ^ 2 - x ^ 2 ≠ 0 := by
      intro h; apply hden1; linarith
    have hsum_real : 1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)) =
        (2 * x) / (x ^ 2 - ((n : ℝ) + 1) ^ 2) := by
      rw [div_add_div _ _ hne1 hne2]
      congr 1 <;> ring
    rw [hsum_real, div_eq_div_iff hden1 hden2]
    ring
  have hre_tsum : (∑' n : ℕ, (1 / ((x : ℂ) - ((n : ℂ) + 1)) +
      1 / ((x : ℂ) + ((n : ℂ) + 1)))).re =
      ∑' n : ℕ, -(2 * x) / (((n : ℝ) + 1) ^ 2 - x ^ 2) := by
    rw [Complex.re_tsum hsumm_c]
    exact tsum_congr hterm_eq
  have hlhs_re : (↑Real.pi * Complex.cot (↑Real.pi * (x : ℂ)) - 1 / (x : ℂ)).re =
      Real.pi * Real.cot (Real.pi * x) - 1 / x := by
    have : (↑Real.pi * Complex.cot (↑Real.pi * (x : ℂ)) - 1 / (x : ℂ)) =
        (((Real.pi * Real.cot (Real.pi * x) - 1 / x) : ℝ) : ℂ) := by
      push_cast; simp
    rw [this, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · have h := congr_arg Complex.re hcot
    rw [hlhs_re, hre_tsum] at h
    rw [← tsum_mul_left]
    refine h.trans (tsum_congr fun n ↦ ?_)
    ring
  · have hre_summ : Summable (fun n : ℕ ↦ -(2 * x) / (((n : ℝ) + 1) ^ 2 - x ^ 2)) := by
      simpa [hterm_eq] using Complex.reCLM.summable hsumm_c
    have hne : -(2 * x) ≠ 0 := by
      intro h; apply hx_ne; linarith
    refine (hre_summ.mul_left (-(2 * x))⁻¹).congr fun n ↦ ?_
    calc
      (-(2 * x))⁻¹ * (-(2 * x) / (((n : ℝ) + 1) ^ 2 - x ^ 2)) =
          ((-(2 * x))⁻¹ * -(2 * x)) * (1 / (((n : ℝ) + 1) ^ 2 - x ^ 2)) := by ring
      _ = (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - x ^ 2) := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Subsection 5.2 closed-form trigonometric evaluation for $(a, d) = (2, 1)$:
$b_n = n^2 + 3n + 1$ ($n \ge 1$, i.e. `(n + 1) ^ 2 + 3 * (n + 1) + 1` for `n : ℕ`) and
$$\sum_{n=0}^\infty \frac{1}{(n + 1)^2 + 3(n + 1) + 1} =
\frac{\pi \tan(\sqrt{5}\pi / 2)}{\sqrt{5}}.$$ -/
theorem arith_two_one_closed_form :
    (∀ n : ℕ, (arithSeq 2 1 n * arithSeq 2 1 (n + 1)) / 1 - 1 =
      (n + 1) ^ 2 + 3 * (n + 1) + 1) ∧
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1))
      (Real.pi * Real.tan (Real.sqrt 5 * Real.pi / 2) / Real.sqrt 5) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · simp only [arithSeq, Nat.div_one]
    have hge : 1 ≤ (2 + n * 1) * (2 + (n + 1) * 1) := by nlinarith
    zify [hge]
    ring
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_not_int : ∀ m : ℤ, Real.sqrt 5 ≠ m := by
    intro m hm
    have hsq : (5 : ℝ) = ((m : ℝ)) ^ 2 := by
      have := congr_arg (· ^ 2) hm
      linarith [hsqrt5_sq]
    have hsq_int : (5 : ℤ) = m ^ 2 := by exact_mod_cast hsq
    have hcases : m ≤ -3 ∨ (-2 ≤ m ∧ m ≤ 2) ∨ 3 ≤ m := by omega
    rcases hcases with h1 | ⟨h2, h3⟩ | h4 <;> nlinarith
  have hhalf_not_int : ∀ m : ℤ, Real.sqrt 5 / 2 ≠ m := by
    intro m hm
    apply hsqrt5_not_int (2 * m)
    push_cast
    linarith
  obtain ⟨hcot1, hsumm1⟩ := real_cot_series_rep hhalf_not_int
  obtain ⟨hcot2, hsumm2⟩ := real_cot_series_rep hsqrt5_not_int
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((k : ℝ) + 1) ^ 2 - 5)
  have hsumm_f : Summable f := by
    simpa [f, hsqrt5_sq] using hsumm2
  have hf_even : ∀ j : ℕ, f (2 * j + 1) = (1 : ℝ) / (4 * ((j : ℝ) + 1) ^ 2 - 5) := by
    intro j
    dsimp [f]
    push_cast
    congr 1
    ring
  have hf_odd : ∀ m : ℕ, f (2 * m) = (1 : ℝ) / ((2 * (m : ℝ) + 1) ^ 2 - 5) := by
    intro m
    dsimp [f]
    push_cast
    congr 1
  have hsumm_odd : Summable (fun m : ℕ ↦ f (2 * m)) :=
    hsumm_f.comp_injective (fun a b h ↦ by omega)
  have hsumm_even : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
    hsumm_f.comp_injective (fun a b h ↦ by omega)
  have hsplit_eo : ∑' k : ℕ, f k =
      (∑' m : ℕ, f (2 * m)) + (∑' j : ℕ, f (2 * j + 1)) :=
    (tsum_even_add_odd hsumm_odd hsumm_even).symm
  have hsplit0 := hsumm_odd.tsum_eq_zero_add
  have hsplit1 := ((summable_nat_add_iff 1).mpr hsumm_odd).tsum_eq_zero_add
  have hf0 : f (2 * 0) = -1 / 4 := by
    rw [hf_odd]; norm_num
  have hf2 : f (2 * (0 + 1)) = 1 / 4 := by
    rw [hf_odd]; norm_num
  have hshift_target : (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1)) =
      fun n : ℕ ↦ (4 : ℝ) * f (2 * ((n + 1) + 1)) := by
    ext n
    rw [hf_odd]
    push_cast
    have hd1 : ((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hd2 : (2 * ((n : ℝ) + 1 + 1) + 1) ^ 2 - 5 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [mul_one_div, div_eq_div_iff hd1 hd2]
    ring
  have hsumm_target :
      Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1)) := by
    rw [hshift_target]
    exact ((summable_nat_add_iff 1).mpr ((summable_nat_add_iff 1).mpr hsumm_odd)).mul_left 4
  refine hsumm_target.hasSum_iff.mpr ?_
  rw [hshift_target, tsum_mul_left]
  have htsum_odd : ∑' m : ℕ, f (2 * m) =
      ∑' n : ℕ, f (2 * ((n + 1) + 1)) := by
    rw [hsplit0, hsplit1, hf0, hf2]
    ring
  have h1_rewrite : (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - (Real.sqrt 5 / 2) ^ 2)) =
      fun n : ℕ ↦ (4 : ℝ) * f (2 * n + 1) := by
    ext n
    rw [hf_even]
    have hsq4 : (Real.sqrt 5 / 2) ^ 2 = 5 / 4 := by
      rw [div_pow, hsqrt5_sq]; norm_num
    have hd1 : ((n : ℝ) + 1) ^ 2 - (Real.sqrt 5 / 2) ^ 2 ≠ 0 := by
      have hfac : ((n : ℝ) + 1) ^ 2 - (Real.sqrt 5 / 2) ^ 2 =
          (((n : ℝ) + 1) - Real.sqrt 5 / 2) * (((n : ℝ) + 1) + Real.sqrt 5 / 2) := by ring
      rw [hfac]
      refine mul_ne_zero (fun h ↦ hhalf_not_int (n + 1 : ℕ) (by push_cast; linarith))
        (fun h ↦ hhalf_not_int (-(n + 1 : ℕ)) (by push_cast; linarith))
    have hd2 : 4 * ((n : ℝ) + 1) ^ 2 - 5 ≠ 0 := by
      intro h; apply hd1; rw [hsq4]; linarith
    rw [mul_one_div, div_eq_div_iff hd1 hd2, hsq4]
    ring
  rw [h1_rewrite, tsum_mul_left] at hcot1
  have h2_rewrite : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - Real.sqrt 5 ^ 2) =
      ∑' k : ℕ, f k := by
    refine tsum_congr fun n ↦ ?_
    dsimp [f]; rw [hsqrt5_sq]
  rw [h2_rewrite] at hcot2
  have harg1 : Real.pi * (Real.sqrt 5 / 2) = Real.sqrt 5 * Real.pi / 2 := by ring
  have harg2 : Real.pi * Real.sqrt 5 = Real.sqrt 5 * Real.pi := by ring
  rw [harg1] at hcot1
  rw [harg2] at hcot2
  have hinv_cancel : -(1 / (Real.sqrt 5 / 2)) + 2 * (1 / Real.sqrt 5) = 0 := by
    field_simp
    ring
  have hdiff_cot : Real.pi * (Real.cot (Real.sqrt 5 * Real.pi / 2) -
      2 * Real.cot (Real.sqrt 5 * Real.pi)) =
      (4 * Real.sqrt 5) * (∑' n : ℕ, f (2 * ((n + 1) + 1))) := by
    calc
      Real.pi * (Real.cot (Real.sqrt 5 * Real.pi / 2) - 2 * Real.cot (Real.sqrt 5 * Real.pi))
          = (Real.pi * Real.cot (Real.sqrt 5 * Real.pi / 2) - 1 / (Real.sqrt 5 / 2)) -
              2 * (Real.pi * Real.cot (Real.sqrt 5 * Real.pi) - 1 / Real.sqrt 5) +
              (-(1 / (Real.sqrt 5 / 2)) + 2 * (1 / Real.sqrt 5)) := by ring
      _ = -(2 * (Real.sqrt 5 / 2)) * (4 * ∑' j : ℕ, f (2 * j + 1)) -
            2 * (-(2 * Real.sqrt 5) * ∑' k : ℕ, f k) + 0 := by
          rw [hcot1, hcot2, hinv_cancel]
      _ = (4 * Real.sqrt 5) * ((∑' k : ℕ, f k) - ∑' j : ℕ, f (2 * j + 1)) := by ring
      _ = (4 * Real.sqrt 5) * (∑' n : ℕ, f (2 * ((n + 1) + 1))) := by
          rw [hsplit_eo, htsum_odd]; ring
  have hcot_tan : Real.cot (Real.sqrt 5 * Real.pi / 2) - 2 * Real.cot (Real.sqrt 5 * Real.pi) =
      Real.tan (Real.sqrt 5 * Real.pi / 2) := by
    set u := Real.sqrt 5 * Real.pi / 2
    have h2u : Real.sqrt 5 * Real.pi = 2 * u := by dsimp [u]; ring
    have hsin_ne : Real.sin u ≠ 0 := by
      intro hsin
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      apply hsqrt5_not_int (2 * m)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : (m : ℝ) * Real.pi = Real.sqrt 5 * Real.pi / 2 := hm
      push_cast
      nlinarith [mul_right_cancel₀ hpi (show (2 * (m : ℝ)) * Real.pi = Real.sqrt 5 * Real.pi by
        linarith)]
    have hcos_ne : Real.cos u ≠ 0 := by
      intro hcos
      obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos
      apply hsqrt5_not_int (2 * m + 1)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : (2 * (m : ℝ) + 1) * Real.pi / 2 = Real.sqrt 5 * Real.pi / 2 := hm.symm
      push_cast
      exact mul_right_cancel₀ hpi (show Real.sqrt 5 * Real.pi =
        (2 * (m : ℝ) + 1) * Real.pi by linarith)
    rw [h2u, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
      Real.sin_two_mul, Real.cos_two_mul]
    field_simp
    linarith [Real.sin_sq_add_cos_sq u]
  rw [hcot_tan] at hdiff_cot
  rw [eq_div_iff hsqrt5_pos.ne']
  linarith

/-- Subsection 5.2 closed-form trigonometric evaluation for $(a, d) = (3, 2)$:
$$\sum_{n=0}^\infty \frac{1}{2(n + 1)^2 + 4(n + 1) + 1} =
\frac{-2 - \sqrt{2}\pi \cot(\pi / \sqrt{2})}{4}.$$ -/
theorem arith_three_two_closed_form :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 1))
      ((-2 - Real.sqrt 2 * Real.pi * Real.cot (Real.pi / Real.sqrt 2)) / 4) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let x : ℝ := 1 / Real.sqrt 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_sq : x ^ 2 = 1 / 2 := by
    dsimp [x]; rw [div_pow, one_pow, hsqrt2_sq]
  have hx_not_int : ∀ m : ℤ, x ≠ m := by
    intro m hm
    have hsq : x ^ 2 = ((m : ℝ)) ^ 2 := congr_arg (· ^ 2) hm
    rw [hx_sq] at hsq
    have hm_int : (2 : ℤ) * m ^ 2 = 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) ^ 2 = 1)
    omega
  obtain ⟨hcot_raw, hsumm_raw⟩ := real_cot_series_rep hx_not_int
  have hcot_real : Real.pi * Real.cot (Real.pi * x) - 1 / x =
      -(2 * x) * ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - 1 / 2) := by
    simpa [hx_sq] using hcot_raw
  have hsumm_half : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - 1 / 2)) := by
    simpa [hx_sq] using hsumm_raw
  have hsplit_0 := hsumm_half.tsum_eq_zero_add
  have hterm0 : (1 : ℝ) / ((((0 : ℕ) : ℝ) + 1) ^ 2 - 1 / 2) = 2 := by norm_num
  have hshift_eq : (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 1)) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 / 2)) := by
    ext n
    push_cast
    have hd1 : 2 * ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hd2 : ((n : ℝ) + 1 + 1) ^ 2 - 1 / 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    rw [div_mul_div_comm, one_mul, div_eq_div_iff hd1 (mul_ne_zero two_ne_zero hd2)]
    ring
  have hsumm_target :
      Summable (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1) ^ 2 + 4 * ((n : ℝ) + 1) + 1)) := by
    rw [hshift_eq]
    exact ((summable_nat_add_iff 1).mpr hsumm_half).mul_left (1 / 2 : ℝ)
  refine hsumm_target.hasSum_iff.mpr ?_
  rw [hshift_eq, tsum_mul_left]
  have htsum_half : ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) ^ 2 - 1 / 2) =
      (1 / x - Real.pi * Real.cot (Real.pi * x)) / (2 * x) := by
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp at hcot_real ⊢
    linarith
  rw [hsplit_0, hterm0] at htsum_half
  have hcot_arg : Real.pi * x = Real.pi / Real.sqrt 2 := by dsimp [x]; ring
  have h1x : 1 / x = Real.sqrt 2 := by dsimp [x]; field_simp
  have h2x : 2 * x = Real.sqrt 2 := by
    dsimp [x]; rw [mul_one_div, div_eq_iff hsqrt2_pos.ne']; linarith [hsqrt2_sq]
  rw [hcot_arg, h1x, h2x] at htsum_half
  have htail_val : ∑' b : ℕ, (1 : ℝ) / ((((b + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 / 2) =
      (Real.sqrt 2 - Real.pi * Real.cot (Real.pi / Real.sqrt 2)) / Real.sqrt 2 - 2 := by
    linarith
  rw [htail_val]
  have hmul2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hquot : (Real.sqrt 2 - Real.pi * Real.cot (Real.pi / Real.sqrt 2)) / Real.sqrt 2 =
      (2 - Real.sqrt 2 * Real.pi * Real.cot (Real.pi / Real.sqrt 2)) / 2 := by
    rw [div_eq_div_iff hsqrt2_pos.ne' (by norm_num)]
    calc (Real.sqrt 2 - Real.pi * Real.cot (Real.pi / Real.sqrt 2)) * 2
        = 2 * Real.sqrt 2 - (Real.sqrt 2 * Real.sqrt 2) * Real.pi *
            Real.cot (Real.pi / Real.sqrt 2) := by rw [hmul2]; ring
      _ = (2 - Real.sqrt 2 * Real.pi * Real.cot (Real.pi / Real.sqrt 2)) * Real.sqrt 2 := by ring
  rw [hquot]
  ring

/-! ### Subsection 5.3: Fibonacci sequence -/

/-- Cassini's identity in $\mathbb{Z}$: $F_{m+1}^2 - F_m F_{m+2} = (-1)^m$ for all $m \ge 0$. -/
theorem fib_cassini_int (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib m : ℤ) * (Nat.fib (m + 2) : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fib_add_two (n := m + 1), Nat.fib_add_two (n := m)]
    push_cast
    calc
      ((Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ)) ^ 2 -
          (Nat.fib (m + 1) : ℤ) *
            ((Nat.fib (m + 1) : ℤ) + ((Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ))) =
        -((Nat.fib (m + 1) : ℤ) ^ 2 -
            (Nat.fib m : ℤ) * ((Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ))) := by
          ring
      _ = -((-1 : ℤ) ^ m) := by
          rw [← Nat.cast_add, ← Nat.fib_add_two (n := m), ih]
      _ = (-1 : ℤ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Subsection 5.3 floor formula (`arXiv:2302.01747`, lines 545–548): for all $m \ge 2$,
$\lfloor F_{m+1} F_{m+2} / F_m \rfloor = F_{m+3} - 1$ if $m$ is odd, $F_5 + 1 = 6$ if $m = 2$, and
$F_{m+3}$ if $m \ge 4$ is even. -/
theorem fib_floor_formula {m : ℕ} (hm : 2 ≤ m) :
    ⌊((Nat.fib (m + 1) : ℝ) * Nat.fib (m + 2)) / Nat.fib m⌋₊ =
      if Odd m then Nat.fib (m + 3) - 1
      else if m = 2 then Nat.fib 5 + 1
      else Nat.fib (m + 3) := by
  have hfm_pos : (0 : ℝ) < Nat.fib m := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hcass : ((Nat.fib (m + 1) : ℝ) * Nat.fib (m + 2)) / Nat.fib m =
      (Nat.fib (m + 3) : ℝ) + (-1 : ℝ) ^ m / Nat.fib m := by
    have hcass_real : (Nat.fib (m + 1) : ℝ) ^ 2 - (Nat.fib m : ℝ) * (Nat.fib (m + 2) : ℝ) =
        (-1 : ℝ) ^ m := by exact_mod_cast fib_cassini_int m
    have hfib2 : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have hfib3 : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
      have : m + 3 = (m + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]; push_cast; ring
    have hprod_rec : (Nat.fib (m + 1) : ℝ) * (Nat.fib (m + 2) : ℝ) =
        (Nat.fib m : ℝ) * (Nat.fib (m + 3) : ℝ) + (-1 : ℝ) ^ m := by
      rw [hfib2] at hcass_real hfib3
      rw [hfib3, hfib2]
      linarith
    rw [hprod_rec, add_div, mul_div_cancel_left₀ _ hfm_pos.ne']
  rw [hcass]
  split_ifs with hodd hm2
  · have hneg1 : (-1 : ℝ) ^ m = -1 := hodd.neg_one_pow
    have hfm_ge2 : (2 : ℝ) ≤ Nat.fib m := by
      have : 3 ≤ m := by
        obtain ⟨k, rfl⟩ := hodd
        omega
      have : 2 ≤ Nat.fib m := le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono this)
      exact_mod_cast this
    have hfm3_ge1 : 1 ≤ Nat.fib (m + 3) := Nat.fib_pos.mpr (by omega)
    have hdiv_ge : -1 ≤ -1 / (Nat.fib m : ℝ) := by
      rw [neg_div, neg_le_neg_iff, div_le_one hfm_pos]
      linarith
    rw [hneg1, Nat.floor_eq_iff (by
      have : (5 : ℝ) ≤ Nat.fib (m + 3) := by
        have : 5 ≤ Nat.fib (m + 3) :=
          le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
        exact_mod_cast this
      linarith)]
    rw [Nat.cast_sub (R := ℝ) hfm3_ge1, Nat.cast_one]
    refine ⟨by linarith, ?_⟩
    have : -1 / (Nat.fib m : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hfm_pos
    linarith
  · subst hm2
    simp only [Nat.reduceAdd, Nat.fib_two, Nat.cast_one, div_one]
    norm_num
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    have hpos1 : (-1 : ℝ) ^ m = 1 := heven.neg_one_pow
    have hm_ge4 : 4 ≤ m := by
      obtain ⟨k, rfl⟩ := heven
      omega
    have hfm_ge3 : (3 : ℝ) ≤ Nat.fib m := by
      have : 3 ≤ Nat.fib m := le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono hm_ge4)
      exact_mod_cast this
    rw [hpos1, Nat.floor_eq_iff (by positivity)]
    have hinv_pos : (0 : ℝ) < 1 / (Nat.fib m : ℝ) := by positivity
    have hinv_lt1 : 1 / (Nat.fib m : ℝ) < 1 := by rw [div_lt_one hfm_pos]; linarith
    exact ⟨by linarith, by linarith⟩

/-- The denominator sequence $(b_n)_{n=0}^\infty$ from Subsection 5.3: $b_0 = 3$, and for $n \ge 1$
(corresponding to $m = n + 1 \ge 2$ in 1-based indexing), $b_n = F_{n+4}$ if $n + 1$ is even and
$b_n = F_{n+4} - 1$ if $n + 1$ is odd (so $b = (3, 5, 7, 13, 20, \dots)$). -/
def fibApproxSeq : ℕ → ℕ
  | 0 => 3
  | n + 1 => if Even (n + 2) then Nat.fib (n + 5) else Nat.fib (n + 5) - 1

private lemma fibApproxSeq_e17 (n : ℕ) :
    (1 : ℝ) / Nat.fib (n + 3) - (1 : ℝ) / Nat.fib (n + 4) <
      (1 : ℝ) / fibApproxSeq (n + 1) ∧
    (1 : ℝ) / fibApproxSeq (n + 1) <
      (1 : ℝ) / ((Nat.fib (n + 3) : ℝ) - 1) - (1 : ℝ) / ((Nat.fib (n + 4) : ℝ) - 1) := by
  have hb'1 : 1 ≤ fibApproxSeq (n + 1) := by
    dsimp [fibApproxSeq]
    split_ifs
    · exact Nat.fib_pos.mpr (by omega)
    · have : 5 ≤ Nat.fib (n + 5) :=
        le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
      omega
  have hcass : (Nat.fib (n + 3) : ℝ) ^ 2 - (Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 4) : ℝ) =
      (-1 : ℝ) ^ (n + 2) := by exact_mod_cast fib_cassini_int (n + 2)
  have hf2 : (0 : ℝ) < Nat.fib (n + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hf3 : (0 : ℝ) < Nat.fib (n + 3) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hf4 : (0 : ℝ) < Nat.fib (n + 4) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hbn_pos : (0 : ℝ) < fibApproxSeq (n + 1) := by exact_mod_cast hb'1
  have hrec4 : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
    have : n + 4 = (n + 2) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; ring
  have hrec5 : (Nat.fib (n + 5) : ℝ) = (Nat.fib (n + 3) : ℝ) + (Nat.fib (n + 4) : ℝ) := by
    have : n + 5 = (n + 3) + 2 := by omega
    rw [this, Nat.fib_add_two]; push_cast; ring
  have hlow_eq : (1 : ℝ) / Nat.fib (n + 3) - (1 : ℝ) / Nat.fib (n + 4) =
      (Nat.fib (n + 2) : ℝ) / ((Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ)) := by
    rw [div_sub_div _ _ hf3.ne' hf4.ne']
    congr 1; linarith
  have hhigh_eq : (1 : ℝ) / ((Nat.fib (n + 3) : ℝ) - 1) -
      (1 : ℝ) / ((Nat.fib (n + 4) : ℝ) - 1) =
      (Nat.fib (n + 2) : ℝ) / (((Nat.fib (n + 3) : ℝ) - 1) * ((Nat.fib (n + 4) : ℝ) - 1)) := by
    have hd1 : (Nat.fib (n + 3) : ℝ) - 1 ≠ 0 := by
      have : 2 ≤ Nat.fib (n + 3) :=
        le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
      have : (2 : ℝ) ≤ Nat.fib (n + 3) := by exact_mod_cast this
      linarith
    have hd2 : (Nat.fib (n + 4) : ℝ) - 1 ≠ 0 := by
      have : 3 ≤ Nat.fib (n + 4) :=
        le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
      have : (3 : ℝ) ≤ Nat.fib (n + 4) := by exact_mod_cast this
      linarith
    rw [div_sub_div _ _ hd1 hd2]
    congr 1; linarith
  have hd1_pos : 0 < (Nat.fib (n + 3) : ℝ) - 1 := by
    have : 2 ≤ Nat.fib (n + 3) := le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
    have : (2 : ℝ) ≤ Nat.fib (n + 3) := by exact_mod_cast this
    linarith
  have hd2_pos : 0 < (Nat.fib (n + 4) : ℝ) - 1 := by
    have : 3 ≤ Nat.fib (n + 4) := le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
    have : (3 : ℝ) ≤ Nat.fib (n + 4) := by exact_mod_cast this
    linarith
  rw [hlow_eq, hhigh_eq, div_lt_div_iff₀ (mul_pos hf3 hf4) hbn_pos,
    div_lt_div_iff₀ hbn_pos (mul_pos hd1_pos hd2_pos), one_mul, one_mul]
  have hprod_id : (Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ) =
      (Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 5) : ℝ) + (-1 : ℝ) ^ (n + 2) := by
    have hmul5 : (Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 5) : ℝ) =
        (Nat.fib (n + 2) : ℝ) * ((Nat.fib (n + 3) : ℝ) + (Nat.fib (n + 4) : ℝ)) := by
      rw [hrec5]
    have hmul4 : (Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ) =
        (Nat.fib (n + 3) : ℝ) * ((Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ)) := by
      rw [hrec4]
    linarith
  have hmul_sum : (Nat.fib (n + 2) : ℝ) * ((Nat.fib (n + 3) : ℝ) + (Nat.fib (n + 4) : ℝ)) =
      (Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 5) : ℝ) := by
    rw [hrec5]
  have hf5_ge5 : (5 : ℝ) ≤ Nat.fib (n + 5) := by
    exact_mod_cast le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
  dsimp [fibApproxSeq]
  split_ifs with heven
  · have hsign : (-1 : ℝ) ^ (n + 2) = 1 := heven.neg_one_pow
    have hf2_ge1 : (1 : ℝ) ≤ Nat.fib (n + 2) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hf3_ge2 : (2 : ℝ) ≤ Nat.fib (n + 3) := by
      exact_mod_cast le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono (by omega))
    have hf4_ge3 : (3 : ℝ) ≤ Nat.fib (n + 4) := by
      exact_mod_cast le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono (by omega))
    exact ⟨by nlinarith, by nlinarith⟩
  · have hodd : Odd (n + 2) := Nat.not_even_iff_odd.mp heven
    have hsign : (-1 : ℝ) ^ (n + 2) = -1 := hodd.neg_one_pow
    have hf5_ge1 : 1 ≤ Nat.fib (n + 5) := Nat.fib_pos.mpr (by omega)
    rw [Nat.cast_sub (R := ℝ) hf5_ge1, Nat.cast_one]
    have hf2_ge2 : (2 : ℝ) ≤ Nat.fib (n + 2) := by
      have : 3 ≤ n + 2 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact_mod_cast le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono this)
    have hf3_ge3 : (3 : ℝ) ≤ Nat.fib (n + 3) := by
      have : 4 ≤ n + 3 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact_mod_cast le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono this)
    have hf4_ge5 : (5 : ℝ) ≤ Nat.fib (n + 4) := by
      have : 5 ≤ n + 4 := by
        obtain ⟨k, hk⟩ := hodd
        omega
      exact_mod_cast le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono this)
    exact ⟨by nlinarith, by nlinarith⟩

/-- Subsection 5.3 shifted WGAA sequence $a'_n = F_{n+3}$ ($n \ge 0$, starting at $F_3 = 2$) and
$b'_n = \mathrm{fibApproxSeq}(n + 1) = (5, 7, 13, 20, \dots)$: satisfies `\eqref{e17}` for all
$n \ge 0$, produces $\theta' = \sum_{n=0}^\infty 1 / b'_n \in (0, 1)$, and gives a WGAA
representation of $(F_{n+3})_{n=0}^\infty$. -/
theorem fib_shifted_wgaa :
    let a' : ℕ → ℕ := fun n ↦ Nat.fib (n + 3)
    let b' : ℕ → ℕ := fun n ↦ fibApproxSeq (n + 1)
    let θ' : ℝ := ∑' n, (1 : ℝ) / b' n
    θ' ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsProducedByWgaa θ' a' b' ∧
      ∀ n, a' n = greedyDenom (θ' - partialInvSum b' n) := by
  intro a' b' θ'
  have hb'1 : ∀ n, 1 ≤ b' n := by
    intro n
    dsimp [b', fibApproxSeq]
    split_ifs
    · exact Nat.fib_pos.mpr (by omega)
    · have : 5 ≤ Nat.fib (n + 5) :=
        le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
      omega
  have he17 : ∀ n,
      (1 : ℝ) / a' n - (1 : ℝ) / a' (n + 1) < (1 : ℝ) / b' n ∧
      (1 : ℝ) / b' n < (1 : ℝ) / ((a' n : ℝ) - 1) - (1 : ℝ) / ((a' (n + 1) : ℝ) - 1) := by
    intro n
    dsimp [a', b']
    rw [show n + 1 + 3 = n + 4 by omega]
    exact fibApproxSeq_e17 n
  have hmono : Monotone a' := fun m k hmk ↦ Nat.fib_mono (by omega)
  have htop : Tendsto a' atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by
      dsimp [a']
      have hid : n + 1 ≤ Nat.fib (n + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two_strictMono.id_le (n + 1)
      omega⟩
  obtain ⟨hθ', hwga', ha'_eq⟩ := representation_of_e17 hmono (by decide : 2 ≤ a' 0) htop hb'1 he17
  refine ⟨hθ', ?_, ha'_eq⟩
  -- Since (b' n) satisfies \eqref{e17} with F_{n+3}, b' n / a' n ≤ 3 for all n, so it is a
  -- (3, ℕ)-WGAA.
  refine ⟨3, by norm_num, Set.univ, Set.infinite_univ, ha'_eq,
    fun n ↦ (ha'_eq n) ▸ hwga'.2.2 n, fun n _ ↦ ?_⟩
  dsimp [a', b', fibApproxSeq]
  have hrec5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
    have : n + 5 = (n + 3) + 2 := by omega
    rw [this, Nat.fib_add_two]
  have hrec4 : Nat.fib (n + 4) ≤ 2 * Nat.fib (n + 3) := by
    have h4 : n + 4 = (n + 2) + 2 := by omega
    have h3 : n + 3 = (n + 2) + 1 := by omega
    rw [h4, Nat.fib_add_two, h3]
    have : Nat.fib (n + 2) ≤ Nat.fib ((n + 2) + 1) := Nat.fib_mono (by omega)
    omega
  split_ifs
  · have : Nat.fib (n + 5) ≤ 3 * Nat.fib (n + 3) := by omega
    exact_mod_cast this
  · have : Nat.fib (n + 5) - 1 ≤ 3 * Nat.fib (n + 3) := by omega
    exact_mod_cast this

/-- Subsection 5.3 faithful theorem for the paper's indexing $a_n^{\text{paper}} = F_{n+1}$
($n \ge 1$, i.e. `Nat.fib (n + 2)` in 0-indexed `n`) and `fibApproxSeq`:
`\eqref{e17}` holds for all $n \ge 1$ ($m \ge 2$ in 1-based indexing),
$\theta = \sum_{n=0}^\infty 1 / \mathrm{fibApproxSeq}(n) \in (5/6, 1) \subset (0, 1)$,
`fibApproxSeq` is a weak greedy approximation of $\theta$, and
$F_{n+2} = G(\theta - \sum_{i < n} 1 / \mathrm{fibApproxSeq}(i))$ holds for all $n \ge 1$. -/
theorem fib_tail_representation :
    let θ : ℝ := ∑' n, (1 : ℝ) / fibApproxSeq n
    θ ∈ Set.Ioo (5 / 6 : ℝ) 1 ∧
      IsWeakGreedyApprox θ fibApproxSeq ∧
      (∀ n ≥ 1,
        (1 : ℝ) / Nat.fib (n + 2) - (1 : ℝ) / Nat.fib (n + 3) < (1 : ℝ) / fibApproxSeq n ∧
        (1 : ℝ) / fibApproxSeq n <
          (1 : ℝ) / ((Nat.fib (n + 2) : ℝ) - 1) - (1 : ℝ) / ((Nat.fib (n + 3) : ℝ) - 1)) ∧
      ∀ n ≥ 1, Nat.fib (n + 2) = greedyDenom (θ - partialInvSum fibApproxSeq n) := by
  intro θ
  obtain ⟨hθ', hwga', ha'_eq⟩ := fib_shifted_wgaa
  have hb1 : ∀ n, 1 ≤ fibApproxSeq n := by
    intro n; cases n with
    | zero => decide
    | succ n =>
      dsimp [fibApproxSeq]; split_ifs
      · exact Nat.fib_pos.mpr (by omega)
      · have : 5 ≤ Nat.fib (n + 5) :=
          le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
        omega
  obtain ⟨t, ht, Λ, hΛ, hwga'_wgaa⟩ := hwga'
  have hwga'_weak : IsWeakGreedyApprox (∑' n, (1 : ℝ) / fibApproxSeq (n + 1))
      (fun n ↦ fibApproxSeq (n + 1)) :=
    hwga'_wgaa.isWeakGreedyApprox hθ'.1 hθ'.2.le ht hΛ
  have hsum' : HasSum (fun n ↦ (1 : ℝ) / fibApproxSeq (n + 1))
      (∑' n, (1 : ℝ) / fibApproxSeq (n + 1)) :=
    (isWeakGreedyApprox_iff_hasSum fun n ↦ hb1 (n + 1)).mp hwga'_weak
  have hsumm : Summable (fun n ↦ (1 : ℝ) / fibApproxSeq n) :=
    (summable_nat_add_iff 1).mp hsum'.summable
  have hsplit : θ = (1 : ℝ) / 3 + ∑' n, (1 : ℝ) / fibApproxSeq (n + 1) := by
    dsimp [θ]; rw [hsumm.tsum_eq_zero_add]; simp [fibApproxSeq]
  have hθ'_bounds : (1 : ℝ) / 2 < ∑' n, (1 : ℝ) / fibApproxSeq (n + 1) ∧
      ∑' n, (1 : ℝ) / fibApproxSeq (n + 1) < 2 / 3 := by
    have h0' := ha'_eq 0
    simp only [zero_add, partialInvSum_zero, sub_zero] at h0'
    have hfib3 : Nat.fib 3 = 2 := by decide
    rw [hfib3] at h0'
    have h2' := (greedyDenom_eq_iff hθ'.1 hθ'.2.le 2).mp h0'.symm
    norm_num at h2'
    have h2_step := ha'_eq 2
    simp only [Nat.reduceAdd, partialInvSum_succ, partialInvSum_zero, zero_add] at h2_step
    have hrem2_pos : 0 < (∑' n, (1 : ℝ) / fibApproxSeq (n + 1)) -
        ((1 : ℝ) / fibApproxSeq 1 + (1 : ℝ) / fibApproxSeq 2) := by
      have := partialInvSum_lt_of_hasSum (fun n ↦ hb1 (n + 1)) hsum' 2
      simp only [partialInvSum_succ, partialInvSum_zero, zero_add] at this
      linarith
    have hrem2_le_one : (∑' n, (1 : ℝ) / fibApproxSeq (n + 1)) -
        ((1 : ℝ) / fibApproxSeq 1 + (1 : ℝ) / fibApproxSeq 2) ≤ 1 := by
      have hθ'_le : ∑' n, (1 : ℝ) / fibApproxSeq (n + 1) ≤ 1 := hθ'.2.le
      have hpos1 : (0 : ℝ) ≤ (1 : ℝ) / fibApproxSeq 1 := by positivity
      have hpos2 : (0 : ℝ) ≤ (1 : ℝ) / fibApproxSeq 2 := by positivity
      linarith
    have hrem2_le : (∑' n, (1 : ℝ) / fibApproxSeq (n + 1)) -
        ((1 : ℝ) / fibApproxSeq 1 + (1 : ℝ) / fibApproxSeq 2) ≤ (1 : ℝ) / 4 := by
      have hge := le_inv_greedyDenom_sub_one hrem2_pos hrem2_le_one
      rw [← h2_step] at hge
      have hfib5 : Nat.fib 5 = 5 := by decide
      rw [hfib5] at hge
      norm_num at hge
      simp only [one_div] at *
      linarith
    have hfib5_r : (Nat.fib 5 : ℝ) = 5 := by exact_mod_cast (by decide : Nat.fib 5 = 5)
    have hfib6_r : (Nat.fib 6 : ℝ) = 8 := by exact_mod_cast (by decide : Nat.fib 6 = 8)
    have hnot_even3 : ¬ Even 3 := by decide
    have hb_1 : (fibApproxSeq 1 : ℝ) = 5 := by simp [fibApproxSeq, hfib5_r]
    have hb_2 : (fibApproxSeq 2 : ℝ) = 7 := by
      simp only [fibApproxSeq, Nat.reduceAdd, hnot_even3, ↓reduceIte]
      rw [Nat.cast_sub (R := ℝ) (by decide : 1 ≤ Nat.fib 6), hfib6_r, Nat.cast_one]
      norm_num
    refine ⟨by simp only [one_div] at h2' ⊢; linarith [h2'.1], ?_⟩
    rw [hb_1, hb_2] at hrem2_le
    linarith
  have hθ_mem : θ ∈ Set.Ioo (5 / 6 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hwga : IsWeakGreedyApprox θ fibApproxSeq :=
    (isWeakGreedyApprox_iff_hasSum hb1).mpr hsumm.hasSum
  refine ⟨hθ_mem, hwga, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk2 : 1 + k + 2 = k + 3 := by omega
    have hk3 : 1 + k + 3 = k + 4 := by omega
    have hk1 : 1 + k = k + 1 := by omega
    rw [hk2, hk3, hk1]
    exact fibApproxSeq_e17 k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    have heq_rem : θ - partialInvSum fibApproxSeq (1 + k) =
        (∑' i, (1 : ℝ) / fibApproxSeq (i + 1)) -
          partialInvSum (fun i ↦ fibApproxSeq (i + 1)) k := by
      have hpart : partialInvSum fibApproxSeq (1 + k) =
          (1 : ℝ) / 3 + partialInvSum (fun i ↦ fibApproxSeq (i + 1)) k := by
        induction k with
        | zero => simp [fibApproxSeq]
        | succ k ih =>
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, partialInvSum_succ, ih,
            partialInvSum_succ, show 1 + k = k + 1 by omega]
          ring
      rw [hsplit, hpart]; ring
    have hk_idx : 1 + k + 2 = k + 3 := by omega
    rw [hk_idx, heq_rem]
    exact ha'_eq k

/-- Erratum 1 counterexample (`arXiv:2302.01747`, Subsection 5.3, lines 540–543):
with $a_1 = F_2 = 1$, $a_1 = G(\theta)$ fails for every $\theta \in (0, 1]$, and `\eqref{e17}`
at $n = 1$ with $b_1 = 3$ is false ($1 / F_2 - 1 / F_3 = 1 / 2 \not< 1 / 3$). -/
theorem fib_errata_n1_counterexample :
    Nat.fib 2 = 1 ∧
      (∀ θ ∈ Set.Ioc (0 : ℝ) 1, greedyDenom θ ≠ Nat.fib 2) ∧
      ¬ ((1 : ℝ) / Nat.fib 2 - (1 : ℝ) / Nat.fib 3 < (1 : ℝ) / 3) := by
  refine ⟨rfl, fun θ hθ hEq ↦ ?_, ?_⟩
  · have h2 := two_le_greedyDenom hθ.1 hθ.2
    rw [hEq] at h2
    norm_num at h2
  · have hf2 : (Nat.fib 2 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.fib 2 = 1)
    have hf3 : (Nat.fib 3 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.fib 3 = 2)
    rw [hf2, hf3]
    norm_num

/-- Erratum 2 counterexample (`arXiv:2302.01747`, Subsection 5.3, lines 545–548):
at $n = 2$ (even, $n > 1$), $\lfloor F_3 F_4 / F_2 \rfloor = 6 \ne 5 = F_5$, and choosing
$b_2 = 6$ violates `\eqref{e17}` at $n = 2$ ($1 / F_3 - 1 / F_4 = 1 / 6 \not< 1 / 6$). -/
theorem fib_errata_n2_counterexample :
    ⌊((Nat.fib 3 : ℝ) * Nat.fib 4) / Nat.fib 2⌋₊ = 6 ∧
      Nat.fib 5 = 5 ∧
      ¬ ((1 : ℝ) / Nat.fib 3 - (1 : ℝ) / Nat.fib 4 < (1 : ℝ) / 6) := by
  have hf2 : (Nat.fib 2 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.fib 2 = 1)
  have hf3 : (Nat.fib 3 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.fib 3 = 2)
  have hf4 : (Nat.fib 4 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.fib 4 = 3)
  refine ⟨?_, by decide, ?_⟩
  · rw [hf2, hf3, hf4]
    have hval : ((2 : ℝ) * 3) / 1 = (6 : ℕ) := by norm_num
    rw [hval, Nat.floor_natCast]
  · rw [hf3, hf4]
    norm_num

end Papers.arxiv_2302_01747
