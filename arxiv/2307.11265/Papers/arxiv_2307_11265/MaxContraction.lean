module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed point results for four weakly commuting maps in $G$-metric spaces",
   arXiv:2307.11265v1, https://arxiv.org/abs/2307.11265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11265.Examples

import Mathlib.Tactic

/-!
# Common Fixed Point Theorems for Max-Type Contractions

This module formalizes Theorem 1 (`main.tex:374-390`), Corollaries 1–5 (`main.tex:581-659`),
and Example 6 (`main.tex:661-685`) from Section 2 of Talat Nazir and Sergei Silvestrov,
*"Unique common fixed point results for four weakly commuting maps in $G$-metric spaces"*
(`arXiv:2307.11265v1`), together with a non-symmetric intended-domain instantiation on
`(Bool, GMetric.asymMustafaSims)`.

## Main declarations

- `Papers.arxiv_2307_11265.theorem_2_1`: unique common fixed point for four mappings
  $A, B, S, T : X \to X$ satisfying the max-type $G$-contractions (equations (1)–(2),
  `main.tex:379-380`) with $h \in [0, 1)$ in an arbitrary (possibly non-symmetric) complete
  $G$-metric space.
- `Papers.arxiv_2307_11265.corollary_1_7_repaired`,
  `Papers.arxiv_2307_11265.corollary_2_3`,
  `Papers.arxiv_2307_11265.corollary_2_3b`,
  `Papers.arxiv_2307_11265.corollary_2_4`,
  `Papers.arxiv_2307_11265.corollary_2_5`: the five specializations of Theorem 1.
- `Papers.arxiv_2307_11265.ex26_unique_common_fixed_point`: Example 6 on $[0, 1]$ with
  repaired contraction factor $h = 3/4 \in [0, 1)$.
- `Papers.arxiv_2307_11265.asym_max_unique_common_fixed_point`: non-symmetric complete
  $G$-metric instantiation of Theorem 1 on `(Bool, GMetric.asymMustafaSims)`.

## Formalization Notes

- In Corollary 1 (`main.tex:592`), the paper prints $SX \subseteq AX \cup BX$ instead of
  $SX \subseteq AX \cap BX$; `corollary_1_7_repaired` states the sound intersection hypothesis
  (and `ErrataCounterexamples.lean` refutes the union statement).
- In Example 6 (`main.tex:673-681`), the paper writes $G(Sx, Ty, Ty) = \frac{1}{36}|x - y|$
  (actual value $\frac{1}{36}|4x - 3y|$), $G(Ax, By, By) = \frac{1}{6}|x - y|$ (actual value
  $\frac{1}{6}|2x - y|$), and $h = 1/3$ (which fails at $x = 0, y = 1$); `ex26_contraction_one`
  and `ex26_contraction_two` prove the contractions on $[0, 1]$ with $h = 3/4 \in [0, 1)$.
-/

public section

namespace Papers.arxiv_2307_11265

open Filter Set PaperLib PaperLib.GMetric
open scoped Topology

/-! ### Induced-Metric Inequalities and Joint Continuity of $G$ -/

section MetricBoundsAndContinuity

variable {X : Type*}

/-- Induced-metric bound in Theorem 1 (`main.tex:402-415`): for general (possibly non-symmetric)
$G$, summing equations (1) and (2) (`main.tex:379-380`) yields only a bound with factor $8h/3$ on
$d_G$, which need not be $< 1$ for $h \in [3/8, 1)$. -/
theorem theorem_2_1_general_metric_bound {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {A B S T : X → X} {h : ℝ} (hh0 : 0 ≤ h)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      h * max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      h * max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y))))
    (x y : X) :
    mustafaSimsDist G (S x) (T y) ≤
      (8 * h / 3) * max (mustafaSimsDist G (A x) (B y))
        (max (mustafaSimsDist G (S x) (A x)) (mustafaSimsDist G (T y) (B y))) := by
  have hd_st : mustafaSimsDist G (S x) (T y) = G (S x) (T y) (T y) + G (S x) (S x) (T y) := by
    rw [mustafaSimsDist_apply, hG.symm_zxy (T y) (S x) (S x), hG.symm_xzy (S x) (T y) (S x)]
  have pair_sum : ∀ u v : X, G u v v + G u u v ≤ (4 / 3 : ℝ) * mustafaSimsDist G u v := by
    intro u v
    have h1 : G u v v ≤ (2 / 3 : ℝ) * mustafaSimsDist G u v := by
      linarith [hG.three_halves_le_mustafaSimsDist u v]
    have h2 : G v u u ≤ (2 / 3 : ℝ) * mustafaSimsDist G v u := by
      linarith [hG.three_halves_le_mustafaSimsDist v u]
    have hcomm : mustafaSimsDist G v u = mustafaSimsDist G u v := by
      simp only [mustafaSimsDist_apply, add_comm]
    rw [hG.symm_zxy v u u, hG.symm_xzy u v u, hcomm] at h2
    linarith
  set M := max (mustafaSimsDist G (A x) (B y))
    (max (mustafaSimsDist G (S x) (A x)) (mustafaSimsDist G (T y) (B y)))
  have hm1 : G (A x) (B y) (B y) + G (A x) (A x) (B y) ≤ (4 / 3 : ℝ) * M :=
    le_trans (pair_sum (A x) (B y))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hm2 : G (S x) (A x) (A x) + G (S x) (S x) (A x) ≤ (4 / 3 : ℝ) * M :=
    le_trans (pair_sum (S x) (A x))
      (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (by norm_num))
  have hm3 : G (T y) (B y) (B y) + G (T y) (T y) (B y) ≤ (4 / 3 : ℝ) * M :=
    le_trans (pair_sum (T y) (B y))
      (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (by norm_num))
  have hnn1 : 0 ≤ G (A x) (B y) (B y) := hG.nonneg _ _ _
  have hnn2 : 0 ≤ G (S x) (A x) (A x) := hG.nonneg _ _ _
  have hnn3 : 0 ≤ G (T y) (B y) (B y) := hG.nonneg _ _ _
  have hnn4 : 0 ≤ G (A x) (A x) (B y) := hG.nonneg _ _ _
  have hnn5 : 0 ≤ G (S x) (S x) (A x) := hG.nonneg _ _ _
  have hnn6 : 0 ≤ G (T y) (T y) (B y) := hG.nonneg _ _ _
  have hmax1 :
      max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))) ≤
        (4 / 3 : ℝ) * M :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hmax2 :
      max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y))) ≤
        (4 / 3 : ℝ) * M :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hsum_max :
      max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))) +
      max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y))) ≤
        (8 / 3 : ℝ) * M := by linarith
  have h1 := hcontr₁ x y
  have h2 := hcontr₂ x y
  rw [hd_st]
  have hmul :
      h * max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))) +
      h * max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y))) ≤
        (8 * h / 3) * M := by
    calc
      _ = h * (max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))) +
            max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y)))) := by
          ring
      _ ≤ h * ((8 / 3 : ℝ) * M) := mul_le_mul_of_nonneg_left hsum_max hh0
      _ = (8 * h / 3) * M := by ring
  linarith

/-- If $u_n \to p$ and $v_n \to q$ in `MustafaSimsConvergesTo G`, then
$G(u_n, v_n, v_n) \to G(p, q, q)$ and $G(u_n, u_n, v_n) \to G(p, p, q)$. -/
theorem tendsto_gMetric_pair {G : X → X → X → ℝ} (hG : IsMustafaSimsGMetric G)
    {u v : ℕ → X} {p q : X}
    (hu : MustafaSimsConvergesTo G u p) (hv : MustafaSimsConvergesTo G v q) :
    Tendsto (fun n ↦ G (u n) (v n) (v n)) atTop (𝓝 (G p q q)) ∧
    Tendsto (fun n ↦ G (u n) (u n) (v n)) atTop (𝓝 (G p p q)) := by
  have hu1 := hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hu
  have hu2 : Tendsto (fun n ↦ G p (u n) (u n)) atTop (𝓝 0) := by
    have htmp := hG.mustafaSimsConvergesTo_iff_tendsto_self.mp hu
    simpa only [hG.symm_zxy] using htmp
  have hv1 := hG.mustafaSimsConvergesTo_iff_tendsto_point.mp hv
  have hv2 : Tendsto (fun n ↦ G q (v n) (v n)) atTop (𝓝 0) := by
    have htmp := hG.mustafaSimsConvergesTo_iff_tendsto_self.mp hv
    simpa only [hG.symm_zxy] using htmp
  have herr : Tendsto (fun n ↦ max (G p (u n) (u n)) (G (u n) p p) +
      2 * max (G q (v n) (v n)) (G (v n) q q)) atTop (𝓝 0) := by
    simpa using (hu2.max hu1).add ((hv2.max hv1).const_mul 2)
  have hconv1 : Tendsto (fun n ↦ G (u n) (v n) (v n)) atTop (𝓝 (G p q q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) herr
    rw [Real.norm_eq_abs]
    have h1 := hG.abs_sub_le_max (u n) (v n) (v n) q
    have h2 : |G (u n) (v n) q - G (u n) q q| ≤ max (G q (v n) (v n)) (G (v n) q q) := by
      rw [hG.symm_xzy (u n) (v n) q]
      exact hG.abs_sub_le_max (u n) q (v n) q
    have h3 : |G (u n) q q - G p q q| ≤ max (G p (u n) (u n)) (G (u n) p p) := by
      have h3' := hG.abs_sub_le_max q q (u n) p
      simpa only [← hG.symm_zxy] using h3'
    have htri1 : |G (u n) (v n) (v n) - G (u n) q q| ≤
        |G (u n) (v n) (v n) - G (u n) (v n) q| + |G (u n) (v n) q - G (u n) q q| := by
      have := abs_add_le (G (u n) (v n) (v n) - G (u n) (v n) q) (G (u n) (v n) q - G (u n) q q)
      simpa using this
    have htri2 : |G (u n) (v n) (v n) - G p q q| ≤
        |G (u n) (v n) (v n) - G (u n) q q| + |G (u n) q q - G p q q| := by
      have := abs_add_le (G (u n) (v n) (v n) - G (u n) q q) (G (u n) q q - G p q q)
      simpa using this
    linarith
  refine ⟨hconv1, ?_⟩
  have herr' : Tendsto (fun n ↦ max (G q (v n) (v n)) (G (v n) q q) +
      2 * max (G p (u n) (u n)) (G (u n) p p)) atTop (𝓝 0) := by
    simpa using (hv2.max hv1).add ((hu2.max hu1).const_mul 2)
  have hconv2 : Tendsto (fun n ↦ G (v n) (u n) (u n)) atTop (𝓝 (G q p p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) herr'
    rw [Real.norm_eq_abs]
    have h1 := hG.abs_sub_le_max (v n) (u n) (u n) p
    have h2 : |G (v n) (u n) p - G (v n) p p| ≤ max (G p (u n) (u n)) (G (u n) p p) := by
      rw [hG.symm_xzy (v n) (u n) p]
      exact hG.abs_sub_le_max (v n) p (u n) p
    have h3 : |G (v n) p p - G q p p| ≤ max (G q (v n) (v n)) (G (v n) q q) := by
      have h3' := hG.abs_sub_le_max p p (v n) q
      simpa only [← hG.symm_zxy] using h3'
    have htri1 : |G (v n) (u n) (u n) - G (v n) p p| ≤
        |G (v n) (u n) (u n) - G (v n) (u n) p| + |G (v n) (u n) p - G (v n) p p| := by
      have := abs_add_le (G (v n) (u n) (u n) - G (v n) (u n) p) (G (v n) (u n) p - G (v n) p p)
      simpa using this
    have htri2 : |G (v n) (u n) (u n) - G q p p| ≤
        |G (v n) (u n) (u n) - G (v n) p p| + |G (v n) p p - G q p p| := by
      have := abs_add_le (G (v n) (u n) (u n) - G (v n) p p) (G (v n) p p - G q p p)
      simpa using this
    linarith
  simpa only [hG.symm_zxy] using hconv2

end MetricBoundsAndContinuity

/-! ### Theorem 1 and Corollaries 1–5 -/

section TheoremTwoOneAndCorollaries

variable {X : Type*}

private lemma max_le_mul_of_coupled {u v A h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hA0 : 0 ≤ A) (hu : u ≤ h * max A v) (hv : v ≤ h * max A u) :
    max u v ≤ h * A := by
  set M := max u v
  have huM : u ≤ h * max A M :=
    le_trans hu (mul_le_mul_of_nonneg_left (max_le_max_left A (le_max_right u v)) hh0)
  have hvM : v ≤ h * max A M :=
    le_trans hv (mul_le_mul_of_nonneg_left (max_le_max_left A (le_max_left u v)) hh0)
  have hMM : M ≤ h * max A M := max_le huM hvM
  by_cases hMA : M ≤ A
  · rwa [max_eq_left hMA] at hMM
  · push Not at hMA
    rw [max_eq_right hMA.le] at hMM
    have hpos : 0 < M := lt_of_le_of_lt hA0 hMA
    nlinarith

private lemma le_mul_of_self_max {u A h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hA0 : 0 ≤ A) (hu : u ≤ h * max A u) :
    u ≤ h * A :=
  le_trans (le_max_left u u) (max_le_mul_of_coupled hh0 hh1 hA0 hu hu)

/-- **Theorem 1** (`main.tex:374-390`): let $(X, G)$ be a complete $G$-metric space and
$A, B, S, T : X \to X$ satisfy equations (1) and (2) (`main.tex:379-380`) with $h \in [0, 1)$,
$TX \subseteq AX$ and $SX \subseteq BX$, $A$ and $B$ sequentially continuous, and $\{A, S\}$
and $\{B, T\}$ weakly commuting. Then $A, B, S, T$ have a unique common fixed point. -/
theorem theorem_2_1 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A B S T : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      h * max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (T y) (B y) (B y))))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      h * max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (B y))))
    (hTA : Set.range T ⊆ Set.range A)
    (hSB : Set.range S ⊆ Set.range B)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hBcont : IsMustafaSimsSeqContinuous G B)
    (hAS : WeaklyCommuting G A S)
    (hBT : WeaklyCommuting G B T) :
    ∃! z : X, A z = z ∧ B z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let xseq := jungckSeq hTA hSB x₀
  let y := jungckImageSeq hTA hSB x₀
  let a : ℕ → ℝ := fun n ↦ max (G (y n) (y (n + 1)) (y (n + 1))) (G (y (n + 1)) (y n) (y n))
  have ha0 : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    le_trans (hG.nonneg _ _ _) (le_max_left _ _)
  have ha_step : ∀ n : ℕ, a (n + 1) ≤ h * a n := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk2 : k + k = 2 * k := by ring
      rw [hk2]
      have hy2k_T : y (2 * k) = T (xseq (2 * k)) := (jungckImageSeq_even hTA hSB x₀ k).1
      have hy2k_A : y (2 * k) = A (xseq (2 * k + 1)) := (jungckImageSeq_even hTA hSB x₀ k).2
      have hy2k1_S : y (2 * k + 1) = S (xseq (2 * k + 1)) :=
        (jungckImageSeq_odd hTA hSB x₀ k).1
      have hy2k1_B : y (2 * k + 1) = B (xseq (2 * k + 2)) :=
        (jungckImageSeq_odd hTA hSB x₀ k).2
      have hy2k2_T : y (2 * k + 2) = T (xseq (2 * k + 2)) :=
        (jungckImageSeq_even hTA hSB x₀ (k + 1)).1
      have h1 := hcontr₁ (xseq (2 * k + 1)) (xseq (2 * k + 2))
      rw [← hy2k1_S, ← hy2k2_T, ← hy2k_A, ← hy2k1_B] at h1
      have h2 := hcontr₂ (xseq (2 * k + 1)) (xseq (2 * k + 2))
      rw [← hy2k1_S, ← hy2k2_T, ← hy2k_A, ← hy2k1_B] at h2
      rw [hG.symm_zxy (y (2 * k + 1)) (y (2 * k + 1)) (y (2 * k + 2)),
        hG.symm_zxy (y (2 * k)) (y (2 * k)) (y (2 * k + 1)),
        hG.symm_zxy (y (2 * k + 1)) (y (2 * k + 1)) (y (2 * k)),
        hG.symm_zxy (y (2 * k + 2)) (y (2 * k + 2)) (y (2 * k + 1))] at h2
      have hu_bound : G (y (2 * k + 1)) (y (2 * k + 2)) (y (2 * k + 2)) ≤
          h * max (a (2 * k)) (G (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 1))) := by
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hh0)
        apply max_le
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · apply max_le
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_max_right _ _
      have hv_bound : G (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 1)) ≤
          h * max (a (2 * k)) (G (y (2 * k + 1)) (y (2 * k + 2)) (y (2 * k + 2))) := by
        refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ hh0)
        apply max_le
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · apply max_le
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_max_right _ _
      exact max_le_mul_of_coupled hh0 hh1 (ha0 (2 * k)) hu_bound hv_bound
    · have hy2k1_S : y (2 * k + 1) = S (xseq (2 * k + 1)) :=
        (jungckImageSeq_odd hTA hSB x₀ k).1
      have hy2k1_B : y (2 * k + 1) = B (xseq (2 * k + 2)) :=
        (jungckImageSeq_odd hTA hSB x₀ k).2
      have hy2k2_T : y (2 * k + 2) = T (xseq (2 * k + 2)) :=
        (jungckImageSeq_even hTA hSB x₀ (k + 1)).1
      have hy2k2_A : y (2 * k + 2) = A (xseq (2 * k + 3)) :=
        (jungckImageSeq_even hTA hSB x₀ (k + 1)).2
      have hy2k3_S : y (2 * k + 3) = S (xseq (2 * k + 3)) :=
        (jungckImageSeq_odd hTA hSB x₀ (k + 1)).1
      have h1 := hcontr₁ (xseq (2 * k + 3)) (xseq (2 * k + 2))
      rw [← hy2k3_S, ← hy2k2_T, ← hy2k2_A, ← hy2k1_B] at h1
      have h2 := hcontr₂ (xseq (2 * k + 3)) (xseq (2 * k + 2))
      rw [← hy2k3_S, ← hy2k2_T, ← hy2k2_A, ← hy2k1_B] at h2
      rw [hG.symm_zxy (y (2 * k + 3)) (y (2 * k + 3)) (y (2 * k + 2)),
        hG.symm_zxy (y (2 * k + 2)) (y (2 * k + 2)) (y (2 * k + 1))] at h2
      have hv_bound : G (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 2)) ≤
          h * max (a (2 * k + 1)) (G (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 2))) := by
        refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hh0)
        apply max_le
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · apply max_le
          · exact le_max_right _ _
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
      have hu_bound : G (y (2 * k + 2)) (y (2 * k + 3)) (y (2 * k + 3)) ≤
          h * max (a (2 * k + 1)) (G (y (2 * k + 2)) (y (2 * k + 3)) (y (2 * k + 3))) := by
        refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ hh0)
        apply max_le
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · apply max_le
          · exact le_max_right _ _
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
      have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hidx]
      exact max_le
        (le_mul_of_self_max hh0 hh1 (ha0 (2 * k + 1)) hu_bound)
        (le_mul_of_self_max hh0 hh1 (ha0 (2 * k + 1)) hv_bound)
  have ha_pow : ∀ n : ℕ, a n ≤ h ^ n * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a (n + 1) ≤ h * a n := ha_step n
        _ ≤ h * (h ^ n * a 0) := mul_le_mul_of_nonneg_left ih hh0
        _ = h ^ (n + 1) * a 0 := by rw [pow_succ']; ring
  have hcauchy : IsMustafaSimsCauchySeq G y :=
    isMustafaSimsCauchySeq_of_pair_geom hG hh0 hh1 (ha0 0) fun n ↦
      le_trans (le_max_left _ _) (ha_pow n)
  rcases hcomp y hcauchy with ⟨z, hconv⟩
  have hconv_const : ∀ p : X, MustafaSimsConvergesTo G (fun _ : ℕ ↦ p) p := by
    intro p ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [hG.self]⟩
  have subseq_conv : ∀ {u : ℕ → X} {p : X} (φ : ℕ → ℕ),
      StrictMono φ → MustafaSimsConvergesTo G u p → MustafaSimsConvergesTo G (fun n ↦ u (φ n)) p :=
    fun φ hφ hu ↦ IsMustafaSimsGMetric.MustafaSimsConvergesTo.subseq hG hφ hu
  have hsub_even : MustafaSimsConvergesTo G (fun k ↦ y (2 * k)) z :=
    subseq_conv (fun k ↦ 2 * k) (fun m n hmn ↦ by dsimp only; omega) hconv
  have hsub_odd : MustafaSimsConvergesTo G (fun k ↦ y (2 * k + 1)) z :=
    subseq_conv (fun k ↦ 2 * k + 1) (fun m n hmn ↦ by dsimp only; omega) hconv
  have hAx_conv : MustafaSimsConvergesTo G (fun k ↦ A (xseq (2 * k + 1))) z := by
    convert hsub_even using 2 with k
    exact (jungckImageSeq_even hTA hSB x₀ k).2.symm
  have hTx_conv : MustafaSimsConvergesTo G (fun k ↦ T (xseq (2 * k))) z := by
    convert hsub_even using 2 with k
    exact (jungckImageSeq_even hTA hSB x₀ k).1.symm
  have hBx_conv : MustafaSimsConvergesTo G (fun k ↦ B (xseq (2 * k + 2))) z := by
    convert hsub_odd using 2 with k
    exact (jungckImageSeq_odd hTA hSB x₀ k).2.symm
  have hSx_conv : MustafaSimsConvergesTo G (fun k ↦ S (xseq (2 * k + 1))) z := by
    convert hsub_odd using 2 with k
    exact (jungckImageSeq_odd hTA hSB x₀ k).1.symm
  have hAAx_conv : MustafaSimsConvergesTo G (fun k ↦ A (A (xseq (2 * k + 1)))) (A z) :=
    hAcont _ _ hAx_conv
  have hASx_conv : MustafaSimsConvergesTo G (fun k ↦ A (S (xseq (2 * k + 1)))) (A z) :=
    hAcont _ _ hSx_conv
  have hSAx_conv : MustafaSimsConvergesTo G (fun k ↦ S (A (xseq (2 * k + 1)))) (A z) := by
    rw [hG.mustafaSimsConvergesTo_iff_tendsto_self]
    have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hp : Tendsto (fun k : ℕ ↦ h ^ (2 * k) * a 0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh1).comp h2k).mul_const (a 0)
    have hwc_tend : Tendsto
        (fun k ↦ G (A (S (xseq (2 * k + 1)))) (S (A (xseq (2 * k + 1))))
          (S (A (xseq (2 * k + 1))))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ hG.nonneg _ _ _) (fun k ↦ ?_) hp
      refine (hAS (xseq (2 * k + 1))).trans ?_
      rw [← (jungckImageSeq_even hTA hSB x₀ k).2, ← (jungckImageSeq_odd hTA hSB x₀ k).1]
      exact le_trans (le_max_left _ _) (ha_pow (2 * k))
    have hAS_self : Tendsto (fun k ↦ G (A z) (A (S (xseq (2 * k + 1))))
        (A (S (xseq (2 * k + 1))))) atTop (𝓝 0) := by
      have htmp := hG.mustafaSimsConvergesTo_iff_tendsto_self.mp hASx_conv
      simpa only [hG.symm_zxy] using htmp
    have hself_eq : (fun k ↦ G (S (A (xseq (2 * k + 1)))) (S (A (xseq (2 * k + 1)))) (A z)) =
        (fun k ↦ G (A z) (S (A (xseq (2 * k + 1)))) (S (A (xseq (2 * k + 1))))) := by
      ext k; exact hG.symm_zxy _ _ _
    rw [hself_eq]
    refine squeeze_zero (fun _ ↦ hG.nonneg _ _ _) (fun k ↦ ?_)
      (by simpa using hAS_self.add hwc_tend)
    exact hG.rect_ineq (A z) (S (A (xseq (2 * k + 1)))) (S (A (xseq (2 * k + 1))))
      (A (S (xseq (2 * k + 1))))
  have hAz : A z = z := by
    by_contra hne_Az
    have hSAx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hSAx_conv
    have hTx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hTx_conv
    have hAAx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hAAx_conv
    have hlim1 := (tendsto_gMetric_pair hG hSAx_shift hTx_shift).1
    have hlim2 := (tendsto_gMetric_pair hG hAAx_shift hBx_conv).1
    have hlim3 := (tendsto_gMetric_pair hG hSAx_shift hAAx_shift).1
    have hlim4 := (tendsto_gMetric_pair hG hTx_shift hBx_conv).1
    have hrhs : Tendsto (fun m ↦ h * max
        (G (A (A (xseq (2 * (m + 1) + 1)))) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2))))
        (max (G (S (A (xseq (2 * (m + 1) + 1)))) (A (A (xseq (2 * (m + 1) + 1))))
            (A (A (xseq (2 * (m + 1) + 1)))))
          (G (T (xseq (2 * (m + 1)))) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2))))))
        atTop (𝓝 (h * max (G (A z) z z) (max (G (A z) (A z) (A z)) (G z z z)))) :=
      (hlim2.max (hlim3.max hlim4)).const_mul h
    have hle : G (A z) z z ≤ h * max (G (A z) z z) (max (G (A z) (A z) (A z)) (G z z z)) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦ by
        have hstep := hcontr₁ (A (xseq (2 * (m + 1) + 1))) (xseq (2 * (m + 1)))
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa only [hidx] using hstep
    rw [hG.self (A z), hG.self z] at hle
    have hmax : max (G (A z) z z) (max (0 : ℝ) 0) = G (A z) z z := by
      simp [hG.nonneg (A z) z z]
    rw [hmax] at hle
    have hpos : 0 < G (A z) z z := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne (Ne.symm hne_Az)
    nlinarith
  have hSz : S z = z := by
    by_contra hne_Sz
    have hTx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hTx_conv
    have hlim1 := (tendsto_gMetric_pair hG (hconv_const (S z)) hTx_shift).1
    have hlim2 := (tendsto_gMetric_pair hG (hconv_const (A z)) hBx_conv).1
    have hlim4 := (tendsto_gMetric_pair hG hTx_shift hBx_conv).1
    have hconst_sz : Tendsto (fun _ : ℕ ↦ G (S z) (A z) (A z)) atTop (𝓝 (G (S z) (A z) (A z))) :=
      tendsto_const_nhds
    have hrhs : Tendsto (fun m ↦ h * max
        (G (A z) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2))))
        (max (G (S z) (A z) (A z))
          (G (T (xseq (2 * (m + 1)))) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2))))))
        atTop (𝓝 (h * max (G (A z) z z) (max (G (S z) (A z) (A z)) (G z z z)))) :=
      (hlim2.max (hconst_sz.max hlim4)).const_mul h
    have hle : G (S z) z z ≤ h * max (G (A z) z z) (max (G (S z) (A z) (A z)) (G z z z)) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦ by
        have hstep := hcontr₁ z (xseq (2 * (m + 1)))
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa only [hidx] using hstep
    rw [hAz, hG.self z] at hle
    have hmax : max (0 : ℝ) (max (G (S z) z z) 0) = G (S z) z z := by
      simp [hG.nonneg (S z) z z]
    rw [hmax] at hle
    have hpos : 0 < G (S z) z z := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne (Ne.symm hne_Sz)
    nlinarith
  have hBBx_conv : MustafaSimsConvergesTo G (fun k ↦ B (B (xseq (2 * k + 2)))) (B z) :=
    hBcont _ _ hBx_conv
  have hBTx_conv : MustafaSimsConvergesTo G (fun k ↦ B (T (xseq (2 * k)))) (B z) :=
    hBcont _ _ hTx_conv
  have hTBx_conv : MustafaSimsConvergesTo G (fun k ↦ T (B (xseq (2 * k + 2)))) (B z) := by
    rw [hG.mustafaSimsConvergesTo_iff_tendsto_self]
    have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hp : Tendsto (fun k : ℕ ↦ h ^ (2 * k + 1) * a 0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hh0 hh1).comp h2k1).mul_const (a 0)
    have hwc_tend : Tendsto
        (fun k ↦ G (B (T (xseq (2 * k + 2)))) (T (B (xseq (2 * k + 2))))
          (T (B (xseq (2 * k + 2))))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ hG.nonneg _ _ _) (fun k ↦ ?_) hp
      refine (hBT (xseq (2 * k + 2))).trans ?_
      have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [← (jungckImageSeq_odd hTA hSB x₀ k).2, hidx,
        ← (jungckImageSeq_even hTA hSB x₀ (k + 1)).1]
      exact le_trans (le_max_left _ _) (ha_pow (2 * k + 1))
    have hBT_self : Tendsto (fun k ↦ G (B z) (B (T (xseq (2 * k + 2))))
        (B (T (xseq (2 * k + 2))))) atTop (𝓝 0) := by
      have htmp := hG.mustafaSimsConvergesTo_iff_tendsto_self.mp
        (subseq_conv (fun k ↦ k + 1) (fun m n hmn ↦ by dsimp only; omega) hBTx_conv)
      have hidx : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by omega
      simpa only [hidx, hG.symm_zxy] using htmp
    have hself_eq : (fun k ↦ G (T (B (xseq (2 * k + 2)))) (T (B (xseq (2 * k + 2)))) (B z)) =
        (fun k ↦ G (B z) (T (B (xseq (2 * k + 2)))) (T (B (xseq (2 * k + 2))))) := by
      ext k; exact hG.symm_zxy _ _ _
    rw [hself_eq]
    refine squeeze_zero (fun _ ↦ hG.nonneg _ _ _) (fun k ↦ ?_)
      (by simpa using hBT_self.add hwc_tend)
    exact hG.rect_ineq (B z) (T (B (xseq (2 * k + 2)))) (T (B (xseq (2 * k + 2))))
      (B (T (xseq (2 * k + 2))))
  have hBz : B z = z := by
    by_contra hne_Bz
    have hSx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hSx_conv
    have hAx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hAx_conv
    have hlim1 := (tendsto_gMetric_pair hG hSx_shift hTBx_conv).1
    have hlim2 := (tendsto_gMetric_pair hG hAx_shift hBBx_conv).1
    have hlim3 := (tendsto_gMetric_pair hG hSx_shift hAx_shift).1
    have hlim4 := (tendsto_gMetric_pair hG hTBx_conv hBBx_conv).1
    have hrhs : Tendsto (fun m ↦ h * max
        (G (A (xseq (2 * (m + 1) + 1))) (B (B (xseq (2 * m + 2)))) (B (B (xseq (2 * m + 2)))))
        (max (G (S (xseq (2 * (m + 1) + 1))) (A (xseq (2 * (m + 1) + 1)))
            (A (xseq (2 * (m + 1) + 1))))
          (G (T (B (xseq (2 * m + 2)))) (B (B (xseq (2 * m + 2))))
            (B (B (xseq (2 * m + 2)))))))
        atTop (𝓝 (h * max (G z (B z) (B z)) (max (G z z z) (G (B z) (B z) (B z))))) :=
      (hlim2.max (hlim3.max hlim4)).const_mul h
    have hle : G z (B z) (B z) ≤ h * max (G z (B z) (B z)) (max (G z z z) (G (B z) (B z) (B z))) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦
        hcontr₁ (xseq (2 * (m + 1) + 1)) (B (xseq (2 * m + 2)))
    rw [hG.self z, hG.self (B z)] at hle
    have hmax : max (G z (B z) (B z)) (max (0 : ℝ) 0) = G z (B z) (B z) := by
      simp [hG.nonneg z (B z) (B z)]
    rw [hmax] at hle
    have hpos : 0 < G z (B z) (B z) := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne hne_Bz
    nlinarith
  have hTz : T z = z := by
    by_contra hne_Tz
    have hlim1 := (tendsto_gMetric_pair hG hSx_conv (hconv_const (T z))).2
    have hlim2 := (tendsto_gMetric_pair hG hAx_conv (hconv_const (B z))).2
    have hlim3 := (tendsto_gMetric_pair hG hSx_conv hAx_conv).2
    have hrhs1 : Tendsto (fun m ↦ h * max
        (G (A (xseq (2 * m + 1))) (A (xseq (2 * m + 1))) (B z))
        (max (G (S (xseq (2 * m + 1))) (S (xseq (2 * m + 1))) (A (xseq (2 * m + 1))))
          (G (T z) (T z) (B z))))
        atTop (𝓝 (h * max (G z z (B z)) (max (G z z z) (G (T z) (T z) (B z))))) :=
      (hlim2.max (hlim3.max tendsto_const_nhds)).const_mul h
    have hle1 : G z z (T z) ≤ h * max (G z z (B z)) (max (G z z z) (G (T z) (T z) (B z))) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs1 fun m ↦ hcontr₂ (xseq (2 * m + 1)) z
    rw [hBz, hG.self z] at hle1
    have hmax1 : max (0 : ℝ) (max (0 : ℝ) (G (T z) (T z) z)) = G (T z) (T z) z := by
      simp [hG.nonneg (T z) (T z) z]
    rw [hmax1, hG.symm_zxy (T z) (T z) z] at hle1
    have hlim1' := (tendsto_gMetric_pair hG hSx_conv (hconv_const (T z))).1
    have hlim2' := (tendsto_gMetric_pair hG hAx_conv (hconv_const (B z))).1
    have hlim3' := (tendsto_gMetric_pair hG hSx_conv hAx_conv).1
    have hrhs2 : Tendsto (fun m ↦ h * max
        (G (A (xseq (2 * m + 1))) (B z) (B z))
        (max (G (S (xseq (2 * m + 1))) (A (xseq (2 * m + 1))) (A (xseq (2 * m + 1))))
          (G (T z) (B z) (B z))))
        atTop (𝓝 (h * max (G z (B z) (B z)) (max (G z z z) (G (T z) (B z) (B z))))) :=
      (hlim2'.max (hlim3'.max tendsto_const_nhds)).const_mul h
    have hle2 : G z (T z) (T z) ≤ h * max (G z (B z) (B z)) (max (G z z z) (G (T z) (B z) (B z))) :=
      le_of_tendsto_of_tendsto' hlim1' hrhs2 fun m ↦ hcontr₁ (xseq (2 * m + 1)) z
    rw [hBz, hG.self z] at hle2
    have hmax2 : max (0 : ℝ) (max (0 : ℝ) (G (T z) z z)) = G (T z) z z := by
      simp [hG.nonneg (T z) z z]
    rw [hmax2, hG.symm_zxy (T z) z z, hG.symm_xzy z (T z) z] at hle2
    have hpos : 0 < G z z (T z) := hG.pos_of_ne (Ne.symm hne_Tz)
    have hpos2 : 0 < G z (T z) (T z) := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne hne_Tz
    nlinarith
  refine ⟨z, ⟨hAz, hBz, hSz, hTz⟩, ?_⟩
  rintro w ⟨hAw, hBw, hSw, hTw⟩
  by_contra hwz
  have huniq := hcontr₁ z w
  rw [hSz, hTw, hAz, hBw, hG.self z, hG.self w] at huniq
  have hmax : max (G z w w) (max (0 : ℝ) 0) = G z w w := by
    simp [hG.nonneg z w w]
  rw [hmax] at huniq
  have hpos : 0 < G z w w := by
    rw [hG.symm_zxy, hG.symm_xzy]
    exact hG.pos_of_ne hwz
  nlinarith

/-- **Corollary 1 (repaired)** (`main.tex:581-597`): setting $T = S$ in Theorem 1
under the repaired range condition $SX \subseteq AX \cap BX$ (the source text prints
$SX \subseteq AX \cup BX$, which is refuted in `ErrataCounterexamples.lean`). -/
theorem corollary_1_7_repaired [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A B S : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (S y) (S y) ≤
      h * max (G (A x) (B y) (B y)) (max (G (S x) (A x) (A x)) (G (S y) (B y) (B y))))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (S y) ≤
      h * max (G (A x) (A x) (B y)) (max (G (S x) (S x) (A x)) (G (S y) (S y) (B y))))
    (hSAB : Set.range S ⊆ Set.range A ∩ Set.range B)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hBcont : IsMustafaSimsSeqContinuous G B)
    (hAS : WeaklyCommuting G A S)
    (hBS : WeaklyCommuting G B S) :
    ∃! z : X, A z = z ∧ B z = z ∧ S z = z := by
  obtain ⟨z, ⟨hAz, hBz, hSz, _⟩, huniq⟩ :=
    theorem_2_1 hG hcomp hh0 hh1 hcontr₁ hcontr₂
      (hSAB.trans Set.inter_subset_left) (hSAB.trans Set.inter_subset_right)
      hAcont hBcont hAS hBS
  exact ⟨z, ⟨hAz, hBz, hSz⟩, fun w ⟨hAw, hBw, hSw⟩ ↦ huniq w ⟨hAw, hBw, hSw, hSw⟩⟩

/-- **Corollary 2** (`main.tex:598-615`): setting $B = A$ in Theorem 1 yields a unique
common fixed point for $A, S, T : X \to X$. -/
theorem corollary_2_3 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A S T : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      h * max (G (A x) (A y) (A y)) (max (G (S x) (A x) (A x)) (G (T y) (A y) (A y))))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      h * max (G (A x) (A x) (A y)) (max (G (S x) (S x) (A x)) (G (T y) (T y) (A y))))
    (hTSA : Set.range T ∪ Set.range S ⊆ Set.range A)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hAS : WeaklyCommuting G A S)
    (hAT : WeaklyCommuting G A T) :
    ∃! z : X, A z = z ∧ S z = z ∧ T z = z := by
  obtain ⟨z, ⟨hAz, _, hSz, hTz⟩, huniq⟩ :=
    theorem_2_1 hG hcomp hh0 hh1 hcontr₁ hcontr₂
      (Set.subset_union_left.trans hTSA) (Set.subset_union_right.trans hTSA)
      hAcont hAcont hAS hAT
  exact ⟨z, ⟨hAz, hSz, hTz⟩, fun w ⟨hAw, hSw, hTw⟩ ↦ huniq w ⟨hAw, hAw, hSw, hTw⟩⟩

/-- **Corollary 3** (`main.tex:619-636`): setting $B = A$ and $T = S$ in Theorem 1
yields a unique common fixed point for $A, S : X \to X$. -/
theorem corollary_2_3b [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A S : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (S y) (S y) ≤
      h * max (G (A x) (A y) (A y)) (max (G (S x) (A x) (A x)) (G (S y) (A y) (A y))))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (S y) ≤
      h * max (G (A x) (A x) (A y)) (max (G (S x) (S x) (A x)) (G (S y) (S y) (A y))))
    (hSA : Set.range S ⊆ Set.range A)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hAS : WeaklyCommuting G A S) :
    ∃! z : X, A z = z ∧ S z = z := by
  obtain ⟨z, ⟨hAz, hSz, _⟩, huniq⟩ :=
    corollary_2_3 hG hcomp hh0 hh1 hcontr₁ hcontr₂
      (Set.union_subset hSA hSA) hAcont hAS hAS
  exact ⟨z, ⟨hAz, hSz⟩, fun w ⟨hAw, hSw⟩ ↦ huniq w ⟨hAw, hSw, hSw⟩⟩

/-- **Corollary 4** (`main.tex:638-648`): setting $A = \mathrm{id}$ and $B = \mathrm{id}$
in Theorem 1 yields a unique common fixed point for $S, T : X \to X$. -/
theorem corollary_2_4 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {S T : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      h * max (G x y y) (max (G (S x) x x) (G (T y) y y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      h * max (G x x y) (max (G (S x) (S x) x) (G (T y) (T y) y))) :
    ∃! z : X, S z = z ∧ T z = z := by
  obtain ⟨z, ⟨_, _, hSz, hTz⟩, huniq⟩ :=
    theorem_2_1 hG hcomp hh0 hh1 hcontr₁ hcontr₂
      (by simp) (by simp)
      (fun _ _ hx ↦ hx) (fun _ _ hx ↦ hx)
      (fun x ↦ by simpa [hG.self] using hG.nonneg x (S x) (S x))
      (fun x ↦ by simpa [hG.self] using hG.nonneg x (T x) (T x))
  exact ⟨z, ⟨hSz, hTz⟩, fun w ⟨hSw, hTw⟩ ↦ huniq w ⟨rfl, rfl, hSw, hTw⟩⟩

/-- **Corollary 5** (`main.tex:649-659`): setting $A = \mathrm{id}$, $B = \mathrm{id}$,
and $T = S$ in Theorem 1 yields a unique fixed point for $S : X \to X$. -/
theorem corollary_2_5 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {S : X → X} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hcontr₁ : ∀ x y : X, G (S x) (S y) (S y) ≤
      h * max (G x y y) (max (G (S x) x x) (G (S y) y y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (S y) ≤
      h * max (G x x y) (max (G (S x) (S x) x) (G (S y) (S y) y))) :
    ∃! z : X, S z = z := by
  obtain ⟨z, ⟨hSz, _⟩, huniq⟩ :=
    corollary_2_4 hG hcomp hh0 hh1 hcontr₁ hcontr₂
  exact ⟨z, hSz, fun w hSw ↦ huniq w ⟨hSw, hSw⟩⟩

end TheoremTwoOneAndCorollaries

/-! ### Example 6 (`main.tex:661-685`) and Asymmetric Intended-Domain Witness -/

section ExamplesAndWitnesses

/-- Carrier $X = [0, 1] \subset \mathbb{R}$ for Example 6 (`main.tex:661-685`). -/
abbrev IccZeroOne : Type := Set.Icc (0 : ℝ) 1

/-- $G$-metric $G(x, y, z) = \max\{|x - y|, |x - z|, |y - z|\}$ on $X = [0, 1]$. -/
@[expose] def ex26G (x y z : IccZeroOne) : ℝ :=
  metricMaxGMetric x y z

/-- Evaluation of `ex26G`. -/
@[simp, grind =]
lemma ex26G_apply (x y z : IccZeroOne) : ex26G x y z = metricMaxGMetric x y z := rfl

/-- `ex26G` is a Mustafa–Sims $G$-metric on $[0, 1]$. -/
theorem isMustafaSimsGMetric_ex26G : IsMustafaSimsGMetric ex26G :=
  isMustafaSimsGMetric_metricMaxGMetric

/-- `ex26G` is $G$-complete on $[0, 1]$. -/
theorem isMustafaSimsComplete_ex26G : IsMustafaSimsComplete ex26G := by
  intro u hu
  have hu' : CauchySeq (fun n ↦ (u n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN N m n le_rfl hm hn
    simp only [ex26G, metricMaxGMetric_apply, Subtype.dist_eq] at hd
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  rcases cauchySeq_tendsto_of_isComplete isCompact_Icc.isComplete (fun n ↦ (u n).2) hu' with
    ⟨p, hpIcc, hp⟩
  refine ⟨⟨p, hpIcc⟩, ?_⟩
  rw [mustafaSimsConvergesTo_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at hp
  rcases hp (ε / 2) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  have htri : dist (u m : ℝ) (u n : ℝ) ≤ dist (u m : ℝ) p + dist (u n : ℝ) p := by
    simpa [dist_comm p (u n : ℝ)] using dist_triangle (u m : ℝ) p (u n : ℝ)
  simp only [ex26G, metricMaxGMetric_apply, Subtype.dist_eq]
  rw [dist_comm p (u m : ℝ)]
  apply max_lt
  · linarith
  · apply max_lt <;> linarith

/-- Mapping $Ax = x/3$ on $[0, 1]$. -/
@[expose] noncomputable def ex26A (x : IccZeroOne) : IccZeroOne :=
  ⟨(x : ℝ) / 3, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Coercion value of `ex26A`. -/
@[simp, grind =]
lemma ex26A_apply (x : IccZeroOne) : (ex26A x : ℝ) = (x : ℝ) / 3 := rfl

/-- Mapping $Bx = x/6$ on $[0, 1]$. -/
@[expose] noncomputable def ex26B (x : IccZeroOne) : IccZeroOne :=
  ⟨(x : ℝ) / 6, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Coercion value of `ex26B`. -/
@[simp, grind =]
lemma ex26B_apply (x : IccZeroOne) : (ex26B x : ℝ) = (x : ℝ) / 6 := rfl

/-- Mapping $Sx = x/9$ on $[0, 1]$. -/
@[expose] noncomputable def ex26S (x : IccZeroOne) : IccZeroOne :=
  ⟨(x : ℝ) / 9, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Coercion value of `ex26S`. -/
@[simp, grind =]
lemma ex26S_apply (x : IccZeroOne) : (ex26S x : ℝ) = (x : ℝ) / 9 := rfl

/-- Mapping $Tx = x/12$ on $[0, 1]$. -/
@[expose] noncomputable def ex26T (x : IccZeroOne) : IccZeroOne :=
  ⟨(x : ℝ) / 12, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Coercion value of `ex26T`. -/
@[simp, grind =]
lemma ex26T_apply (x : IccZeroOne) : (ex26T x : ℝ) = (x : ℝ) / 12 := rfl

/-- Range inclusion $T([0, 1]) \subseteq A([0, 1])$. -/
theorem ex26_range_T_subset_A : Set.range ex26T ⊆ Set.range ex26A := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨(x : ℝ) / 4, by linarith [x.2.1], by linarith [x.2.2]⟩, ?_⟩
  ext
  simp [ex26A, ex26T]
  ring

/-- Range inclusion $S([0, 1]) \subseteq B([0, 1])$. -/
theorem ex26_range_S_subset_B : Set.range ex26S ⊆ Set.range ex26B := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨2 * (x : ℝ) / 3, by linarith [x.2.1], by linarith [x.2.2]⟩, ?_⟩
  ext
  simp [ex26B, ex26S]
  ring

/-- $\{A, S\}$ weakly commute on $[0, 1]$. -/
theorem ex26_weaklyCommuting_AS : WeaklyCommuting ex26G ex26A ex26S := by
  refine Function.Commute.gMetricWeaklyCommuting isMustafaSimsGMetric_ex26G fun x ↦ ?_
  ext
  simp [ex26A, ex26S]
  ring

/-- $\{B, T\}$ weakly commute on $[0, 1]$. -/
theorem ex26_weaklyCommuting_BT : WeaklyCommuting ex26G ex26B ex26T := by
  refine Function.Commute.gMetricWeaklyCommuting isMustafaSimsGMetric_ex26G fun x ↦ ?_
  ext
  simp [ex26B, ex26T]
  ring

private lemma ex26G_pair (u v : IccZeroOne) :
    ex26G u v v = |(u : ℝ) - (v : ℝ)| := by
  simp only [ex26G, metricMaxGMetric_apply, Subtype.dist_eq, Real.dist_eq, dist_self]
  rw [abs_sub_comm (v : ℝ) (u : ℝ)]
  simp

private lemma ex26G_self_pair (u v : IccZeroOne) :
    ex26G u u v = |(u : ℝ) - (v : ℝ)| := by
  rw [isMustafaSimsGMetric_ex26G.symm_zxy, ex26G_pair, abs_sub_comm]

/-- Sequential continuity of $A$ on $[0, 1]$. -/
theorem ex26_seqContinuous_A : IsMustafaSimsSeqContinuous ex26G ex26A := by
  intro u p hu
  rw [isMustafaSimsGMetric_ex26G.mustafaSimsConvergesTo_iff_tendsto_point] at hu ⊢
  simp only [ex26G_pair, ex26A] at hu ⊢
  have heq : (fun n ↦ |(u n : ℝ) / 3 - (p : ℝ) / 3|) =
      (fun n ↦ (1 / 3 : ℝ) * |(u n : ℝ) - (p : ℝ)|) := by
    ext n
    have : (u n : ℝ) / 3 - (p : ℝ) / 3 = (1 / 3 : ℝ) * ((u n : ℝ) - (p : ℝ)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  rw [heq]
  simpa using hu.const_mul (1 / 3 : ℝ)

/-- Sequential continuity of $B$ on $[0, 1]$. -/
theorem ex26_seqContinuous_B : IsMustafaSimsSeqContinuous ex26G ex26B := by
  intro u p hu
  rw [isMustafaSimsGMetric_ex26G.mustafaSimsConvergesTo_iff_tendsto_point] at hu ⊢
  simp only [ex26G_pair, ex26B] at hu ⊢
  have heq : (fun n ↦ |(u n : ℝ) / 6 - (p : ℝ) / 6|) =
      (fun n ↦ (1 / 6 : ℝ) * |(u n : ℝ) - (p : ℝ)|) := by
    ext n
    have : (u n : ℝ) / 6 - (p : ℝ) / 6 = (1 / 6 : ℝ) * ((u n : ℝ) - (p : ℝ)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  rw [heq]
  simpa using hu.const_mul (1 / 6 : ℝ)

private lemma ex26_abs_bound (x y : ℝ) :
    |x / 9 - y / 12| ≤
      (3 / 4 : ℝ) * max (|x / 3 - y / 6|) (max (|x / 9 - x / 3|) (|y / 12 - y / 6|)) := by
  have h1 : |x / 9 - y / 12| ≤
      (1 / 2 : ℝ) * |x / 3 - y / 6| + (1 / 4 : ℝ) * |x / 9 - x / 3| := by
    calc
      |x / 9 - y / 12|
        = |(1 / 2 : ℝ) * (x / 3 - y / 6) + (1 / 4 : ℝ) * (x / 9 - x / 3)| := by
          congr 1; ring
      _ ≤ |(1 / 2 : ℝ) * (x / 3 - y / 6)| + |(1 / 4 : ℝ) * (x / 9 - x / 3)| :=
          abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x / 3 - y / 6| + (1 / 4 : ℝ) * |x / 9 - x / 3| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  set M := max (|x / 3 - y / 6|) (max (|x / 9 - x / 3|) (|y / 12 - y / 6|))
  have hm1 : |x / 3 - y / 6| ≤ M := le_max_left _ _
  have hm2 : |x / 9 - x / 3| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  linarith

/-- First contraction (equation (1), `main.tex:379`) holds on $[0, 1]$ with $h = 3/4 \in [0, 1)$. -/
theorem ex26_contraction_one (x y : IccZeroOne) :
    ex26G (ex26S x) (ex26T y) (ex26T y) ≤
      (3 / 4 : ℝ) * max (ex26G (ex26A x) (ex26B y) (ex26B y))
        (max (ex26G (ex26S x) (ex26A x) (ex26A x)) (ex26G (ex26T y) (ex26B y) (ex26B y))) := by
  simp only [ex26G_pair, ex26A, ex26B, ex26S, ex26T]
  exact ex26_abs_bound (x : ℝ) (y : ℝ)

/-- Second contraction (equation (2), `main.tex:380`) holds on $[0, 1]$ with
$h = 3/4 \in [0, 1)$. -/
theorem ex26_contraction_two (x y : IccZeroOne) :
    ex26G (ex26S x) (ex26S x) (ex26T y) ≤
      (3 / 4 : ℝ) * max (ex26G (ex26A x) (ex26A x) (ex26B y))
        (max (ex26G (ex26S x) (ex26S x) (ex26A x)) (ex26G (ex26T y) (ex26T y) (ex26B y))) := by
  simp only [ex26G_self_pair, ex26A, ex26B, ex26S, ex26T]
  exact ex26_abs_bound (x : ℝ) (y : ℝ)

/-- **Example 6** (`main.tex:661-685`): $0 \in [0, 1]$ is the unique common fixed point
of $A, B, S, T$ on $([0, 1], \mathrm{ex26G})$. -/
theorem ex26_unique_common_fixed_point :
    ∃! z : IccZeroOne, ex26A z = z ∧ ex26B z = z ∧ ex26S z = z ∧ ex26T z = z :=
  theorem_2_1 isMustafaSimsGMetric_ex26G isMustafaSimsComplete_ex26G
    (by norm_num) (by norm_num)
    ex26_contraction_one ex26_contraction_two
    ex26_range_T_subset_A ex26_range_S_subset_B
    ex26_seqContinuous_A ex26_seqContinuous_B
    ex26_weaklyCommuting_AS ex26_weaklyCommuting_BT

/-- `GMetric.asymMustafaSims` is $G$-complete on `Bool`. -/
theorem isMustafaSimsComplete_asymMustafaSims :
    IsMustafaSimsComplete GMetric.asymMustafaSims := by
  have hG := isMustafaSimsGMetric_asymMustafaSims
  intro u hu
  rcases hu 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨u N, fun ε hε ↦ ⟨N, fun m n hm hn ↦ ?_⟩⟩
  have h1 := hN N m n le_rfl hm hn
  have hNm : u N = u m := by
    cases hN' : u N <;> cases hm' : u m <;> cases hn' : u n <;>
      simp_all [GMetric.asymMustafaSims_def]
  have hNn : u N = u n := by
    cases hN' : u N <;> cases hm' : u m <;> cases hn' : u n <;>
      simp_all [GMetric.asymMustafaSims_def]
  rw [← hNm, ← hNn, hG.self]
  exact hε

/-- Intended-domain witness of `theorem_2_1` on the genuinely non-symmetric complete $G$-metric
space `(Bool, GMetric.asymMustafaSims)`. -/
theorem asym_max_unique_common_fixed_point :
    ∃! z : Bool,
      id z = z ∧ id z = z ∧ (fun _ : Bool ↦ false) z = z ∧ (fun _ : Bool ↦ false) z = z :=
  theorem_2_1 isMustafaSimsGMetric_asymMustafaSims isMustafaSimsComplete_asymMustafaSims
    le_rfl zero_lt_one
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp)
    (by simp) (by simp)
    (fun _ _ hx ↦ hx) (fun _ _ hx ↦ hx)
    (fun x ↦ by
      simpa [isMustafaSimsGMetric_asymMustafaSims.self] using
        isMustafaSimsGMetric_asymMustafaSims.nonneg x false false)
    (fun x ↦ by
      simpa [isMustafaSimsGMetric_asymMustafaSims.self] using
        isMustafaSimsGMetric_asymMustafaSims.nonneg x false false)

end ExamplesAndWitnesses

end Papers.arxiv_2307_11265
