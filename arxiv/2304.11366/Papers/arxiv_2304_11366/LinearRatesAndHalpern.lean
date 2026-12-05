module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horațiu Cheval, "Rates of asymptotic
   regularity of the Tikhonov-Mann iteration for families of mappings", arXiv:2304.11366,
   https://arxiv.org/abs/2304.11366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.FamilyAsymptoticRegularity
public import PaperLib.Analysis.QuantitativeRates.SabachShtern
public import Papers.arxiv_2304_11366.Defs

/-!
# Linear Rates of Asymptotic Regularity and Relation to the Modified Halpern Iteration

This module formalizes Subsections 3.3–3.4 (Lemma 3.9, Theorem 3.10, and Propositions 3.11–3.12)
of Horațiu Cheval, *Rates of asymptotic regularity of the Tikhonov-Mann iteration for families of
mappings* (`arXiv:2304.11366`).

## Main declarations

- `Papers.arxiv_2304_11366.sabach_shtern_lemma`: Sabach–Shtern recurrence lemma.
- `Papers.arxiv_2304_11366.linearBetaSeq`, `Papers.arxiv_2304_11366.linearGammaSeq`,
  `Papers.arxiv_2304_11366.linear_dist_succ_le`,
  `Papers.arxiv_2304_11366.linear_dist_apply_self_le`,
  `Papers.arxiv_2304_11366.linear_dist_apply_const_le`,
  `Papers.arxiv_2304_11366.linear_isRateOfAsymptoticRegularity`,
  `Papers.arxiv_2304_11366.linear_isRateOfFamilyAsymptoticRegularity`,
  `Papers.arxiv_2304_11366.linear_isRateOfMapAsymptoticRegularity`: linear rates of asymptotic,
  $(T_n)$-asymptotic, and $T_m$-asymptotic regularity (`main.tex:829–843`).
- `Papers.arxiv_2304_11366.modifiedHalpernSeq`,
  `Papers.arxiv_2304_11366.modifiedHalpernAuxSeq`,
  `Papers.arxiv_2304_11366.modifiedHalpernSeq_eq_anchorSeq`: algebraic coincidence between the
  Tikhonov–Mann iteration and the modified Halpern iteration for families of mappings
  (`main.tex:949–955`).
- `Papers.arxiv_2304_11366.halpernTranslationRate`,
  `Papers.arxiv_2304_11366.halpern_isRateOfAsymptoticRegularity_of_tikhonovMann`,
  `Papers.arxiv_2304_11366.tikhonovMann_isRateOfAsymptoticRegularity_of_halpern`,
  `Papers.arxiv_2304_11366.halpern_isRateOfFamilyAsymptoticRegularity_of_tikhonovMann`,
  `Papers.arxiv_2304_11366.tikhonovMann_isRateOfFamilyAsymptoticRegularity_of_halpern`:
  explicit equivalence of ($(T_n)$-)asymptotic regularity rates between the two iterations
  (`main.tex:972–986`).

## Source correspondence

- `main.tex`:
  - `\label{lem:Sabach-Shtern}`, `\label{eq:Sabach-Shtern}`: `sabach_shtern_lemma`.
  - Theorem at lines 829–843: `linearBetaSeq`, `linearGammaSeq`, `linear_dist_succ_le`,
    `linear_dist_apply_self_le`, `linear_dist_apply_const_le`,
    `linear_isRateOfAsymptoticRegularity`, `linear_isRateOfFamilyAsymptoticRegularity`,
    `linear_isRateOfMapAsymptoticRegularity`.
  - Proposition at lines 949–955: `modifiedHalpernSeq`, `modifiedHalpernAuxSeq`,
    `modifiedHalpernSeq_eq_anchorSeq`.
  - Proposition at lines 972–986: `halpernTranslationRate`,
    `halpern_isRateOfAsymptoticRegularity_of_tikhonovMann`,
    `tikhonovMann_isRateOfAsymptoticRegularity_of_halpern`,
    `halpern_isRateOfFamilyAsymptoticRegularity_of_tikhonovMann`,
    `tikhonovMann_isRateOfFamilyAsymptoticRegularity_of_halpern`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators

namespace Papers.arxiv_2304_11366

/-! ### 1. Sabach–Shtern Lemma and Linear Rates (Lemma 3.9 & Theorem 3.10) -/

/-- **Lemma 3.9 (Sabach–Shtern)**: if $L > 0$,
$a_n = \frac{2}{n + 2}$, $s_0 \le L$, and
$s_{n+1} \le (1 - a_{n+1}) s_n + (a_n - a_{n+1}) L$ for all $n \in \mathbb{N}$, then
$s_n \le \frac{2L}{n + 2}$ for all $n \in \mathbb{N}$. -/
theorem sabach_shtern_lemma {L : ℝ} (hL : 0 < L) {s : ℕ → ℝ} (hs0 : s 0 ≤ L)
    (hrec : ∀ n, s (n + 1) ≤
      (1 - 2 / ((n + 1 : ℕ) + 2 : ℝ)) * s n +
        (2 / ((n : ℝ) + 2) - 2 / ((n + 1 : ℕ) + 2 : ℝ)) * L) (n : ℕ) :
    s n ≤ 2 * L / ((n : ℝ) + 2) := by
  simpa only [one_mul, Nat.cast_ofNat] using
    _root_.sabachShtern_le (c := fun _ ↦ L) (γ := 1) (J := 2) (N := 2)
      hL le_rfl le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) hs0
      (fun m ↦ by simpa only [one_mul, Nat.cast_ofNat] using hrec m) n

/-- Linear-rate step-size sequence $\beta_n = 1 - \frac{2}{n + 2}$. -/
noncomputable def linearBetaSeq (n : ℕ) : ℝ :=
  1 - 2 / ((n : ℝ) + 2)

/-- Definitional unfolding of `linearBetaSeq`. -/
theorem linearBetaSeq_def (n : ℕ) :
    linearBetaSeq n = 1 - 2 / ((n : ℝ) + 2) := rfl

/-- Linear-rate scaling sequence $\gamma_n = \frac{n + 3}{n + 2}$. -/
noncomputable def linearGammaSeq (n : ℕ) : ℝ :=
  ((n : ℝ) + 3) / ((n : ℝ) + 2)

/-- Definitional unfolding of `linearGammaSeq`. -/
theorem linearGammaSeq_def (n : ℕ) :
    linearGammaSeq n = ((n : ℝ) + 3) / ((n : ℝ) + 2) := rfl

private lemma linearBetaSeq_mem (n : ℕ) : linearBetaSeq n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [linearBetaSeq, sub_nonneg]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  · simp only [linearBetaSeq, sub_le_self_iff]
    positivity

private lemma linearBetaSeq_sub (n : ℕ) :
    linearBetaSeq (n + 1) - linearBetaSeq n =
      2 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  simp only [linearBetaSeq]
  push_cast
  have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma linearBetaSeq_sub_eq_a_diff (n : ℕ) :
    linearBetaSeq (n + 1) - linearBetaSeq n =
      2 / ((n : ℝ) + 2) - 2 / ((n + 1 : ℕ) + 2 : ℝ) := by
  simp only [linearBetaSeq]
  ring

private lemma linearGammaSeq_abs_div (m n : ℕ) :
    |linearGammaSeq m - linearGammaSeq n| / linearGammaSeq n =
      |(n : ℝ) - (m : ℝ)| / (((m : ℝ) + 2) * ((n : ℝ) + 3)) := by
  simp only [linearGammaSeq]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hdiff : ((m : ℝ) + 3) / ((m : ℝ) + 2) - ((n : ℝ) + 3) / ((n : ℝ) + 2) =
      ((n : ℝ) - (m : ℝ)) / (((m : ℝ) + 2) * ((n : ℝ) + 2)) := by
    field_simp [hm2, hn2]
    ring
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < ((m : ℝ) + 2) * ((n : ℝ) + 2))]
  field_simp [hm2, hn2, hn3]

section LinearRates

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

/-- **Theorem 3.10, first inequality** (`main.tex:834`): for $\beta_n = 1 - \frac{2}{n + 2}$,
$\lambda_n = \lambda \in (0, 1)$, and $\gamma_n = \frac{n + 3}{n + 2}$,
$d(x_n, x_{n+1}) \le \frac{6M}{n + 2}$ for all $n \in \mathbb{N}$. -/
theorem linear_dist_succ_le {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) (n : ℕ) :
    dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)
      (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (n + 1)) ≤
      6 * (tmBound x₀ u p : ℝ) / ((n : ℝ) + 2) := by
  set M : ℕ := tmBound x₀ u p
  have hlam_mem : ∀ _ : ℕ, lam ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hlam
  by_cases hM : M = 0
  · have hbd :=
      dist_tikhonovMannSeq_succ_le_two_mul_tmBound W u x₀ p hT hp hlam_mem linearBetaSeq_mem n
    change dist _ _ ≤ 2 * (M : ℝ) at hbd
    rw [hM] at hbd ⊢
    simp only [Nat.cast_zero, mul_zero, zero_div] at hbd ⊢
    exact hbd
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hL_pos : 0 < 3 * (M : ℝ) := by positivity
    have hrec (m : ℕ) :
        dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 1))
          (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 2)) ≤
          (1 - 2 / ((m + 1 : ℕ) + 2 : ℝ)) *
            dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ m)
              (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 1)) +
            (2 / ((m : ℝ) + 2) - 2 / ((m + 1 : ℕ) + 2 : ℝ)) * (3 * (M : ℝ)) := by
      have hstep := dist_tikhonovMannSeq_succ_succ_le W u x₀ p hT hp hlam_mem linearBetaSeq_mem m
      rw [sub_self, abs_zero, zero_add,
        dist_comm (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 2))
          (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 1)),
        dist_comm (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 1))
          (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ m)] at hstep
      have hb_diff := linearBetaSeq_sub m
      have hb_nonneg : 0 ≤ linearBetaSeq (m + 1) - linearBetaSeq m := by
        rw [hb_diff]; positivity
      rw [abs_of_nonneg hb_nonneg] at hstep
      set uₘ := tikhonovMannAnchorSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ m
      have hjp := hJP2 uₘ (m + 1) m
      have hTu := dist_tikhonovMannAnchorSeq_apply_le W u x₀ p hT hp hlam_mem linearBetaSeq_mem m
      rw [dist_comm] at hTu
      rw [linearGammaSeq_abs_div (m + 1) m] at hjp
      have hnat_abs : |(m : ℝ) - ((m + 1 : ℕ) : ℝ)| = 1 := by
        push_cast
        rw [show (m : ℝ) - ((m : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      rw [hnat_abs] at hjp
      have hdiv_nonneg : 0 ≤ 1 / ((((m + 1 : ℕ) : ℝ) + 2) * ((m : ℝ) + 3)) := by positivity
      have hdT : dist (T (m + 1) uₘ) (T m uₘ) ≤
          (linearBetaSeq (m + 1) - linearBetaSeq m) * (M : ℝ) := by
        calc dist (T (m + 1) uₘ) (T m uₘ)
            ≤ 1 / ((((m + 1 : ℕ) : ℝ) + 2) * ((m : ℝ) + 3)) * dist (T m uₘ) uₘ := hjp
          _ ≤ 1 / ((((m + 1 : ℕ) : ℝ) + 2) * ((m : ℝ) + 3)) * (2 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hTu hdiv_nonneg
          _ ≤ (2 / (((m : ℝ) + 2) * ((m : ℝ) + 3))) * (M : ℝ) := by
              push_cast
              have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
              have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) M]
          _ = (linearBetaSeq (m + 1) - linearBetaSeq m) * (M : ℝ) := by rw [hb_diff]
      have hcoeff : linearBetaSeq (m + 1) = 1 - 2 / ((m + 1 : ℕ) + 2 : ℝ) := rfl
      rw [← hcoeff, ← linearBetaSeq_sub_eq_a_diff]
      linarith
    have hs0 :
        dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ 0)
          (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ 1) ≤ 3 * (M : ℝ) := by
      have h0 :=
        dist_tikhonovMannSeq_succ_le_two_mul_tmBound W u x₀ p hT hp hlam_mem linearBetaSeq_mem 0
      linarith [Nat.cast_nonneg (α := ℝ) M]
    have hss := sabach_shtern_lemma
      (s := fun m ↦ dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ m)
        (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ (m + 1)))
      (L := 3 * (M : ℝ)) hL_pos hs0 hrec n
    linarith [show 2 * (3 * (M : ℝ)) / ((n : ℝ) + 2) = 6 * (M : ℝ) / ((n : ℝ) + 2) by ring]

/-- **Theorem 3.10, second inequality** (`main.tex:835`):
$d(x_n, T_n x_n) \le \frac{10M}{\lambda(n + 2)}$ for all $n \in \mathbb{N}$. -/
theorem linear_dist_apply_self_le {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) (n : ℕ) :
    dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)
      (T n (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)) ≤
      10 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2)) := by
  set M : ℕ := tmBound x₀ u p
  have hlam_pos : 0 < lam := hlam.1
  have hlam_mem : ∀ _ : ℕ, lam ∈ Icc (0 : ℝ) 1 := fun _ ↦ Ioo_subset_Icc_self hlam
  have hmul := mul_dist_tikhonovMannSeq_apply_self_le W u x₀ p hT hp hlam_mem linearBetaSeq_mem n
  have hstep := linear_dist_succ_le W (u := u) (x₀ := x₀) hT hp hlam hJP2 n
  have hbeta_sub : 1 - linearBetaSeq n = 2 / ((n : ℝ) + 2) := by
    simp only [linearBetaSeq]; ring
  rw [hbeta_sub] at hmul
  have hsum :
      6 * (M : ℝ) / ((n : ℝ) + 2) + 2 * (M : ℝ) * (2 / ((n : ℝ) + 2)) =
        10 * (M : ℝ) / ((n : ℝ) + 2) := by ring
  rw [le_div_iff₀ (by positivity : 0 < lam * ((n : ℝ) + 2))]
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul2 : lam * dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)
      (T n (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)) ≤
      10 * (M : ℝ) / ((n : ℝ) + 2) := by linarith
  rw [le_div_iff₀ hn2] at hmul2
  linarith

/-- **Theorem 3.10, third inequality** (`main.tex:836`):
$d(x_n, T_m x_n) \le \frac{20M}{\lambda(n + 2)}$ for all $n, m \in \mathbb{N}$. -/
theorem linear_dist_apply_const_le {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) (n m : ℕ) :
    dist (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)
      (T m (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n)) ≤
      20 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2)) := by
  set xₙ := tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀ n
  have htri := dist_triangle xₙ (T n xₙ) (T m xₙ)
  rw [dist_comm (T n xₙ) (T m xₙ)] at htri
  have hjp := hJP2 xₙ m n
  rw [linearGammaSeq_abs_div m n, dist_comm (T n xₙ) xₙ] at hjp
  have hratio : |(n : ℝ) - (m : ℝ)| / (((m : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : |(n : ℝ) - (m : ℝ)| ≤ (n : ℝ) + (m : ℝ) := by
      rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
      · rw [abs_of_nonneg (sub_nonneg.2 hmn)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · rw [abs_of_nonpos (sub_nonpos.2 hnm)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hjp2 : dist (T m xₙ) (T n xₙ) ≤ dist xₙ (T n xₙ) := by
    calc dist (T m xₙ) (T n xₙ)
        ≤ |(n : ℝ) - (m : ℝ)| / (((m : ℝ) + 2) * ((n : ℝ) + 3)) * dist xₙ (T n xₙ) := hjp
      _ ≤ 1 * dist xₙ (T n xₙ) := mul_le_mul_of_nonneg_right hratio dist_nonneg
      _ = dist xₙ (T n xₙ) := one_mul _
  have hself := linear_dist_apply_self_le W (u := u) (x₀ := x₀) hT hp hlam hJP2 n
  have h20 : 2 * (10 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2))) =
      20 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2)) := by ring
  linarith

/-- **Theorem 3.10, linear rate of asymptotic regularity** (`main.tex:838`):
$k \mapsto 6M(k + 1) - 2$ is a rate of asymptotic regularity for $(x_n)$. -/
theorem linear_isRateOfAsymptoticRegularity {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) :
    IsRateOfAsymptoticRegularity
      (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀)
      (fun k ↦ 6 * tmBound x₀ u p * (k + 1) - 2) := by
  rw [isRateOfAsymptoticRegularity_def]
  exact QuantitativeRates.isRateOfConvergence_zero_of_le_div_add_two (C := 6 * tmBound x₀ u p)
    (fun _ ↦ dist_nonneg) fun n ↦ by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using linear_dist_succ_le W hT hp hlam hJP2 n

/-- **Theorem 3.10, linear rate of $(T_n)$-asymptotic regularity** (`main.tex:839`):
$k \mapsto 10M\lceil 1 / \lambda \rceil (k + 1) - 2$ is a rate of $(T_n)$-asymptotic regularity
for $(x_n)$. -/
theorem linear_isRateOfFamilyAsymptoticRegularity {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T
      (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀)
      (fun k ↦ 10 * tmBound x₀ u p * ⌈1 / lam⌉₊ * (k + 1) - 2) := by
  rw [QuantitativeRates.isRateOfFamilyAsymptoticRegularity_iff]
  refine QuantitativeRates.isRateOfConvergence_zero_of_le_div_add_two
    (C := 10 * tmBound x₀ u p * ⌈1 / lam⌉₊) (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have h1 := linear_dist_apply_self_le W (u := u) (x₀ := x₀) hT hp hlam hJP2 n
  have hceil : 1 / lam ≤ (⌈1 / lam⌉₊ : ℝ) := Nat.le_ceil _
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hnum : 0 ≤ 10 * (tmBound x₀ u p : ℝ) := by positivity
  have h2 : 10 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2)) =
      (10 * (tmBound x₀ u p : ℝ) * (1 / lam)) / ((n : ℝ) + 2) := by
    field_simp [hlam.1.ne', hn2.ne']
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hn2.le)
  push_cast
  exact mul_le_mul_of_nonneg_left hceil hnum

/-- **Theorem 3.10, linear rate of $T_m$-asymptotic regularity** (`main.tex:840`):
for every $m \in \mathbb{N}$, $k \mapsto 20M\lceil 1 / \lambda \rceil (k + 1) - 2$ is a rate of
$T_m$-asymptotic regularity for $(x_n)$. -/
theorem linear_isRateOfMapAsymptoticRegularity {T : ℕ → X → X} {lam : ℝ} {u x₀ p : X}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hJP2 : CondJP2 T linearGammaSeq) (m : ℕ) :
    QuantitativeRates.IsRateOfMapAsymptoticRegularity (T m)
      (tikhonovMannSeq W T (fun _ ↦ lam) linearBetaSeq u x₀)
      (fun k ↦ 20 * tmBound x₀ u p * ⌈1 / lam⌉₊ * (k + 1) - 2) := by
  rw [QuantitativeRates.isRateOfMapAsymptoticRegularity_iff]
  refine QuantitativeRates.isRateOfConvergence_zero_of_le_div_add_two
    (C := 20 * tmBound x₀ u p * ⌈1 / lam⌉₊) (fun _ ↦ dist_nonneg) fun n ↦ ?_
  have h1 := linear_dist_apply_const_le W (u := u) (x₀ := x₀) hT hp hlam hJP2 n m
  have hceil : 1 / lam ≤ (⌈1 / lam⌉₊ : ℝ) := Nat.le_ceil _
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hnum : 0 ≤ 20 * (tmBound x₀ u p : ℝ) := by positivity
  have h2 : 20 * (tmBound x₀ u p : ℝ) / (lam * ((n : ℝ) + 2)) =
      (20 * (tmBound x₀ u p : ℝ) * (1 / lam)) / ((n : ℝ) + 2) := by
    field_simp [hlam.1.ne', hn2.ne']
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hn2.le)
  push_cast
  exact mul_le_mul_of_nonneg_left hceil hnum

end LinearRates

/-! ### 2. Relation to the Modified Halpern Iteration (Subsection 3.4) -/

section ModifiedHalpern

variable {X : Type*} [MetricSpace X] (W : Metric.WHyperbolicSpace X)

/-- The modified Halpern iterate sequence $(y_n)_{n \ge 0}$ for a family of mappings $(T_n)$:
$v_n = (1 - \lambda_n) y_n \oplus \lambda_n T_n(y_n)$ and
$y_{n+1} = (1 - \beta_{n+1}) u \oplus \beta_{n+1} v_n$. -/
def modifiedHalpernSeq (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u y₀ : X) : ℕ → X
  | 0 => y₀
  | n + 1 =>
    let yₙ := modifiedHalpernSeq T lam beta u y₀ n
    let vₙ := W yₙ (T n yₙ) (lam n)
    W u vₙ (beta (n + 1))

/-- The auxiliary intermediate sequence
$v_n = (1 - \lambda_n) y_n \oplus \lambda_n T_n(y_n)$ of the modified Halpern iteration. -/
def modifiedHalpernAuxSeq (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u y₀ : X) (n : ℕ) : X :=
  W (modifiedHalpernSeq W T lam beta u y₀ n)
    (T n (modifiedHalpernSeq W T lam beta u y₀ n)) (lam n)

/-- Initial value of `modifiedHalpernSeq`. -/
@[simp, grind =]
theorem modifiedHalpernSeq_zero (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u y₀ : X) :
    modifiedHalpernSeq W T lam beta u y₀ 0 = y₀ := rfl

/-- One-step recurrence for `modifiedHalpernSeq`. -/
@[simp, grind =]
theorem modifiedHalpernSeq_succ (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u y₀ : X) (n : ℕ) :
    modifiedHalpernSeq W T lam beta u y₀ (n + 1) =
      W u (modifiedHalpernAuxSeq W T lam beta u y₀ n) (beta (n + 1)) := rfl

/-- Evaluation formula for `modifiedHalpernAuxSeq`. -/
@[simp, grind =]
theorem modifiedHalpernAuxSeq_apply (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u y₀ : X) (n : ℕ) :
    modifiedHalpernAuxSeq W T lam beta u y₀ n =
      W (modifiedHalpernSeq W T lam beta u y₀ n)
        (T n (modifiedHalpernSeq W T lam beta u y₀ n)) (lam n) := rfl

/-- **Proposition 3.11** (`main.tex:949–955`): if $y_0 = (1 - \beta_0) u \oplus \beta_0 x_0$,
then for all $n \in \mathbb{N}$, $u_n = y_n$ and $x_{n+1} = v_n$. -/
theorem modifiedHalpernSeq_eq_anchorSeq (T : ℕ → X → X) (lam beta : ℕ → ℝ) (u x₀ y₀ : X)
    (hy₀ : y₀ = W u x₀ (beta 0)) (n : ℕ) :
    tikhonovMannAnchorSeq W T lam beta u x₀ n = modifiedHalpernSeq W T lam beta u y₀ n ∧
      tikhonovMannSeq W T lam beta u x₀ (n + 1) = modifiedHalpernAuxSeq W T lam beta u y₀ n := by
  induction n with
  | zero =>
    have hu0 : tikhonovMannAnchorSeq W T lam beta u x₀ 0 =
        modifiedHalpernSeq W T lam beta u y₀ 0 := by
      simp only [tikhonovMannAnchorSeq_apply, tikhonovMannSeq_zero, modifiedHalpernSeq_zero, hy₀]
    refine ⟨hu0, ?_⟩
    simp only [tikhonovMannSeq_succ, hu0, modifiedHalpernAuxSeq_apply]
  | succ n ih =>
    have hu_succ : tikhonovMannAnchorSeq W T lam beta u x₀ (n + 1) =
        modifiedHalpernSeq W T lam beta u y₀ (n + 1) := by
      simp only [tikhonovMannAnchorSeq_apply, ih.2, modifiedHalpernSeq_succ]
    refine ⟨hu_succ, ?_⟩
    simp only [tikhonovMannSeq_succ, hu_succ, modifiedHalpernAuxSeq_apply]

/-- Rate translation $\Sigma'(k) = \max\{\alpha(3k + 2), \Sigma(3k + 2)\}$ with
$\alpha(m) = \eta(2M(m + 1) - 1)$ defined in Proposition 3.12 (`main.tex:977–984`). -/
def halpernTranslationRate (M : ℕ) (eta rateSigma : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (eta (2 * M * (3 * k + 2 + 1) - 1)) (rateSigma (3 * k + 2))

/-- Definitional unfolding of `halpernTranslationRate`. -/
theorem halpernTranslationRate_def (M : ℕ) (eta rateSigma : ℕ → ℕ) (k : ℕ) :
    halpernTranslationRate M eta rateSigma k =
      max (eta (2 * M * (3 * k + 2 + 1) - 1)) (rateSigma (3 * k + 2)) := rfl

/-- Under $(\mathrm{C}4_q)$ with rate $\eta$, $d(x_n, u_n) \to 0$ with rate
$\alpha(k) = \eta(2M(k + 1) - 1)$ (`main.tex:977, 990–993`). -/
theorem isRateOfConvergence_dist_tikhonovMann_anchor {T : ℕ → X → X} {lam beta : ℕ → ℝ}
    {u x₀ p : X} {eta : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) :
    IsRateOfConvergence
      (fun n ↦ dist (tikhonovMannSeq W T lam beta u x₀ n)
        (tikhonovMannAnchorSeq W T lam beta u x₀ n)) 0
      (fun k ↦ eta (2 * tmBound x₀ u p * (k + 1) - 1)) := by
  set M : ℕ := tmBound x₀ u p
  rw [QuantitativeRates.isRateOfConvergence_nonneg_zero_iff fun _ ↦ dist_nonneg]
  intro k n hn
  have hux : dist (tikhonovMannSeq W T lam beta u x₀ n)
      (tikhonovMannAnchorSeq W T lam beta u x₀ n) ≤ (1 - beta n) * (2 * (M : ℝ)) := by
    rw [tikhonovMannAnchorSeq_apply, prop_W_derived_dist_right W u _ (hbeta n)]
    have hbd := dist_tikhonovMannSeq_anchor_le W u x₀ p hT hp hlam hbeta n
    rw [dist_comm] at hbd
    exact mul_le_mul_of_nonneg_left hbd (sub_nonneg.2 (hbeta n).2)
  by_cases hM : M = 0
  · rw [hM] at hux
    simp only [Nat.cast_zero, mul_zero] at hux
    exact hux.trans (by positivity)
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have h2_ge : 1 ≤ 2 * M * (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hM_pos) (Nat.succ_pos k)
    have h2_cast : ((2 * M * (k + 1) - 1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) * ((k : ℝ) + 1) := by
      have hnat : 2 * M * (k + 1) - 1 + 1 = 2 * M * (k + 1) := Nat.sub_add_cancel h2_ge
      exact_mod_cast hnat
    have hbeta_bd := one_sub_le_of_condC4q hC4 (fun m ↦ (hbeta m).2) hn
    rw [h2_cast] at hbeta_bd
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.2 hM_pos
    have hk_real : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc dist (tikhonovMannSeq W T lam beta u x₀ n)
          (tikhonovMannAnchorSeq W T lam beta u x₀ n)
        ≤ (1 - beta n) * (2 * (M : ℝ)) := hux
      _ ≤ (1 / (2 * (M : ℝ) * ((k : ℝ) + 1))) * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hbeta_bd (by positivity)
      _ = 1 / ((k : ℝ) + 1) := by
          field_simp [hM_real.ne', hk_real.ne']

private lemma three_thirds_le_one (k : ℕ) :
    1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) ≤
      1 / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have heq : 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) + 1 / (3 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by
    field_simp [hk]
    ring
  exact heq.le

private lemma dist_tikhonovMann_anchor_le_third {T : ℕ → X → X} {lam beta : ℕ → ℝ} {u x₀ p : X}
    {eta rateSigma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) {k n : ℕ}
    (hn : halpernTranslationRate (tmBound x₀ u p) eta rateSigma k ≤ n) :
    dist (tikhonovMannSeq W T lam beta u x₀ n) (tikhonovMannAnchorSeq W T lam beta u x₀ n) ≤
      1 / (3 * ((k : ℝ) + 1)) := by
  have halpha := isRateOfConvergence_dist_tikhonovMann_anchor W (u := u) (x₀ := x₀)
    hT hp hlam hbeta hC4
  have hα_n : eta (2 * tmBound x₀ u p * (3 * k + 2 + 1) - 1) ≤ n := (le_max_left _ _).trans hn
  have h3k : ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) := by push_cast; ring
  have hux :=
    (QuantitativeRates.isRateOfConvergence_nonneg_zero_iff (fun _ ↦ dist_nonneg) _).1 halpha
      (3 * k + 2) n hα_n
  rwa [h3k] at hux

private lemma rate_eval_le_third {a : ℕ → ℝ} {eta rateSigma : ℕ → ℕ} {M k n : ℕ}
    (ha : ∀ m, 0 ≤ a m) (hSigma : IsRateOfConvergence a 0 rateSigma)
    (hn : halpernTranslationRate M eta rateSigma k ≤ n) :
    a n ≤ 1 / (3 * ((k : ℝ) + 1)) := by
  have hSig_n : rateSigma (3 * k + 2) ≤ n := (le_max_right _ _).trans hn
  have h3k : ((3 * k + 2 : ℕ) : ℝ) + 1 = 3 * ((k : ℝ) + 1) := by push_cast; ring
  have hbd :=
    (QuantitativeRates.isRateOfConvergence_nonneg_zero_iff ha rateSigma).1 hSigma
      (3 * k + 2) n hSig_n
  rwa [h3k] at hbd

/-- **Proposition 3.12 (asymptotic regularity, Tikhonov–Mann $\Rightarrow$ modified Halpern)**
(`main.tex:972–986`): if $\Sigma$ is a rate of asymptotic regularity for $(x_n)$, then
`halpernTranslationRate` is a rate of asymptotic regularity for $(y_n)$. -/
theorem halpern_isRateOfAsymptoticRegularity_of_tikhonovMann {T : ℕ → X → X}
    {lam beta : ℕ → ℝ} {u x₀ y₀ p : X} {eta rateSigma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) (hy₀ : y₀ = W u x₀ (beta 0))
    (hSigma : IsRateOfAsymptoticRegularity (tikhonovMannSeq W T lam beta u x₀) rateSigma) :
    IsRateOfAsymptoticRegularity (modifiedHalpernSeq W T lam beta u y₀)
      (halpernTranslationRate (tmBound x₀ u p) eta rateSigma) := by
  rw [isRateOfAsymptoticRegularity_iff]
  intro k n hn
  have hux_n := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 hn
  have hux_n1 := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 (hn.trans (Nat.le_succ n))
  have hxx := rate_eval_le_third (fun _ ↦ dist_nonneg) hSigma hn
  rw [← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ n).1,
    ← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ (n + 1)).1]
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set xₙ₁ := tikhonovMannSeq W T lam beta u x₀ (n + 1)
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  set uₙ₁ := tikhonovMannAnchorSeq W T lam beta u x₀ (n + 1)
  have htri1 := dist_triangle uₙ xₙ uₙ₁
  have htri2 := dist_triangle xₙ xₙ₁ uₙ₁
  rw [dist_comm uₙ xₙ] at htri1
  linarith [three_thirds_le_one k]

/-- **Proposition 3.12 (asymptotic regularity, modified Halpern $\Rightarrow$ Tikhonov–Mann)**
(`main.tex:972–986`): if $\Sigma$ is a rate of asymptotic regularity for $(y_n)$, then
`halpernTranslationRate` is a rate of asymptotic regularity for $(x_n)$. -/
theorem tikhonovMann_isRateOfAsymptoticRegularity_of_halpern {T : ℕ → X → X}
    {lam beta : ℕ → ℝ} {u x₀ y₀ p : X} {eta rateSigma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) (hy₀ : y₀ = W u x₀ (beta 0))
    (hSigma : IsRateOfAsymptoticRegularity
      (modifiedHalpernSeq W T lam beta u y₀) rateSigma) :
    IsRateOfAsymptoticRegularity (tikhonovMannSeq W T lam beta u x₀)
      (halpernTranslationRate (tmBound x₀ u p) eta rateSigma) := by
  rw [isRateOfAsymptoticRegularity_iff]
  intro k n hn
  have hux_n := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 hn
  have hux_n1 := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 (hn.trans (Nat.le_succ n))
  have hyy := rate_eval_le_third (fun _ ↦ dist_nonneg) hSigma hn
  rw [← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ n).1,
    ← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ (n + 1)).1] at hyy
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set xₙ₁ := tikhonovMannSeq W T lam beta u x₀ (n + 1)
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  set uₙ₁ := tikhonovMannAnchorSeq W T lam beta u x₀ (n + 1)
  have htri1 := dist_triangle xₙ uₙ xₙ₁
  have htri2 := dist_triangle uₙ uₙ₁ xₙ₁
  rw [dist_comm uₙ₁ xₙ₁] at htri2
  linarith [three_thirds_le_one k]

/-- **Proposition 3.12 ($(T_n)$-asymptotic regularity,
Tikhonov–Mann $\Rightarrow$ modified Halpern)** (`main.tex:972–986`): if $\Sigma$ is a rate of
$(T_n)$-asymptotic regularity for $(x_n)$, then `halpernTranslationRate` is a rate of
$(T_n)$-asymptotic regularity for $(y_n)$. -/
theorem halpern_isRateOfFamilyAsymptoticRegularity_of_tikhonovMann {T : ℕ → X → X}
    {lam beta : ℕ → ℝ} {u x₀ y₀ p : X} {eta rateSigma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) (hy₀ : y₀ = W u x₀ (beta 0))
    (hSigma : QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T
      (tikhonovMannSeq W T lam beta u x₀) rateSigma) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T (modifiedHalpernSeq W T lam beta u y₀)
      (halpernTranslationRate (tmBound x₀ u p) eta rateSigma) := by
  rw [QuantitativeRates.isRateOfFamilyAsymptoticRegularity_iff_le]
  intro k n hn
  have hux_n := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 hn
  have hxTx := rate_eval_le_third (fun _ ↦ dist_nonneg) hSigma hn
  rw [← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ n).1]
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  have htri1 := dist_triangle uₙ xₙ (T n uₙ)
  have htri2 := dist_triangle xₙ (T n xₙ) (T n uₙ)
  have hTlip : dist (T n xₙ) (T n uₙ) ≤ dist xₙ uₙ := by
    simpa using (hT n).dist_le_mul xₙ uₙ
  rw [dist_comm uₙ xₙ] at htri1
  linarith [three_thirds_le_one k]

/-- **Proposition 3.12 ($(T_n)$-asymptotic regularity,
modified Halpern $\Rightarrow$ Tikhonov–Mann)** (`main.tex:972–986`): if $\Sigma$ is a rate of
$(T_n)$-asymptotic regularity for $(y_n)$, then `halpernTranslationRate` is a rate of
$(T_n)$-asymptotic regularity for $(x_n)$. -/
theorem tikhonovMann_isRateOfFamilyAsymptoticRegularity_of_halpern {T : ℕ → X → X}
    {lam beta : ℕ → ℝ} {u x₀ y₀ p : X} {eta rateSigma : ℕ → ℕ}
    (hT : ∀ n, LipschitzWith 1 (T n)) (hp : ∀ n, T n p = p)
    (hlam : ∀ n, lam n ∈ Icc (0 : ℝ) 1) (hbeta : ∀ n, beta n ∈ Icc (0 : ℝ) 1)
    (hC4 : CondC4q beta eta) (hy₀ : y₀ = W u x₀ (beta 0))
    (hSigma : QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T
      (modifiedHalpernSeq W T lam beta u y₀) rateSigma) :
    QuantitativeRates.IsRateOfFamilyAsymptoticRegularity T (tikhonovMannSeq W T lam beta u x₀)
      (halpernTranslationRate (tmBound x₀ u p) eta rateSigma) := by
  rw [QuantitativeRates.isRateOfFamilyAsymptoticRegularity_iff_le]
  intro k n hn
  have hux_n := dist_tikhonovMann_anchor_le_third W hT hp hlam hbeta hC4 hn
  have hyTy := rate_eval_le_third (fun _ ↦ dist_nonneg) hSigma hn
  rw [← (modifiedHalpernSeq_eq_anchorSeq W T lam beta u x₀ y₀ hy₀ n).1] at hyTy
  set xₙ := tikhonovMannSeq W T lam beta u x₀ n
  set uₙ := tikhonovMannAnchorSeq W T lam beta u x₀ n
  have htri1 := dist_triangle xₙ uₙ (T n xₙ)
  have htri2 := dist_triangle uₙ (T n uₙ) (T n xₙ)
  have hTlip : dist (T n uₙ) (T n xₙ) ≤ dist uₙ xₙ := by
    simpa using (hT n).dist_le_mul uₙ xₙ
  rw [dist_comm uₙ xₙ] at hTlip
  linarith [three_thirds_le_one k]

end ModifiedHalpern

end Papers.arxiv_2304_11366
