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

public import Papers.arxiv_2307_11265.MaxContraction

import Mathlib.Tactic

/-!
# Common Fixed Point Theorems for Kannan-Type Sum Contractions

This module formalizes Theorem 2 (`main.tex:687-705`) and Corollaries 6, 7, and 8
(`main.tex:865-917`) from Section 2 of Talat Nazir and Sergei Silvestrov, *"Unique common fixed
point results for four weakly commuting maps in $G$-metric spaces"* (`arXiv:2307.11265v1`),
together with a non-symmetric intended-domain instantiation on `(Bool, GMetric.asymMustafaSims)`.

## Main declarations

- `Papers.arxiv_2307_11265.theorem_2_7`: unique common fixed point for four mappings
  $A, B, S, T : X \to X$ satisfying the Kannan-type sum $G$-contractions (equations (8)–(9),
  `main.tex:692-694`) with $\kappa \in [0, 1/2)$ in an arbitrary (possibly non-symmetric) complete
  $G$-metric space.
- `Papers.arxiv_2307_11265.corollary_2_8_repaired`,
  `Papers.arxiv_2307_11265.corollary_2_9`,
  `Papers.arxiv_2307_11265.corollary_2_10`: the three specializations of Theorem 2.
- `Papers.arxiv_2307_11265.asym_sum_unique_common_fixed_point`: non-symmetric complete
  $G$-metric instantiation of Theorem 2 on `(Bool, GMetric.asymMustafaSims)`.

## Formalization Notes

- In Corollary 6 (`main.tex:876`), the paper prints $SX \subseteq AX \cup BX$ instead of
  $SX \subseteq AX \cap BX$; `corollary_2_8_repaired` states the sound intersection hypothesis
  (and `ErrataCounterexamples.lean` refutes the union statement).
-/

public section

namespace Papers.arxiv_2307_11265

open Filter Set PaperLib PaperLib.GMetric
open scoped Topology

/-! ### Induced-Metric Inequalities for Theorem 2 -/

section SumMetricBounds

variable {X : Type*}

/-- Symmetric case of Theorem 2 (`main.tex:706-717`): when $G$ is symmetric, summing
equations (8) and (9) (`main.tex:692-694`) yields Sessa's metric Kannan-type contraction with
factor $\kappa$. -/
theorem theorem_2_7_symmetric_metric_contraction {G : X → X → X → ℝ}
    (_ : IsMustafaSimsGMetric G) (hsym : IsSymmetricGMetric G)
    {A B S T : X → X} {κ : ℝ}
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      κ * (G (S x) (A x) (A x) + G (T y) (B y) (B y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      κ * (G (S x) (S x) (A x) + G (T y) (T y) (B y)))
    (x y : X) :
    mustafaSimsDist G (S x) (T y) ≤
      κ * (mustafaSimsDist G (S x) (A x) + mustafaSimsDist G (T y) (B y)) := by
  have hd : ∀ u v : X, mustafaSimsDist G u v = 2 * G u v v :=
    fun u v ↦ mustafaSimsDist_eq_two_mul_of_symm hsym u v
  have h1 := hcontr₁ x y
  have h2 := hcontr₂ x y
  rw [IsMustafaSimsGMetric.symm_zxy ‹IsMustafaSimsGMetric G› (S x) (S x) (T y),
    ← hsym (S x) (T y),
    IsMustafaSimsGMetric.symm_zxy ‹IsMustafaSimsGMetric G› (S x) (S x) (A x),
    ← hsym (S x) (A x),
    IsMustafaSimsGMetric.symm_zxy ‹IsMustafaSimsGMetric G› (T y) (T y) (B y),
    ← hsym (T y) (B y)] at h2
  rw [hd (S x) (T y), hd (S x) (A x), hd (T y) (B y)]
  linarith

/-- Non-symmetric metric bound in Theorem 2 (`main.tex:719-729`): for general $G$, summing
equations (8) and (9) (`main.tex:692-694`) yields only factor $4\kappa/3$, which need not be
$< 1/2$. -/
theorem theorem_2_7_general_metric_bound {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) {A B S T : X → X} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      κ * (G (S x) (A x) (A x) + G (T y) (B y) (B y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      κ * (G (S x) (S x) (A x) + G (T y) (T y) (B y)))
    (x y : X) :
    mustafaSimsDist G (S x) (T y) ≤
      (4 * κ / 3) * (mustafaSimsDist G (S x) (A x) + mustafaSimsDist G (T y) (B y)) := by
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
  have h1 := hcontr₁ x y
  have h2 := hcontr₂ x y
  have hsa := pair_sum (S x) (A x)
  have htb := pair_sum (T y) (B y)
  rw [hd_st]
  calc
    G (S x) (T y) (T y) + G (S x) (S x) (T y)
      ≤ κ * ((G (S x) (A x) (A x) + G (S x) (S x) (A x)) +
          (G (T y) (B y) (B y) + G (T y) (T y) (B y))) := by linarith
    _ ≤ κ * ((4 / 3 : ℝ) * mustafaSimsDist G (S x) (A x) +
          (4 / 3 : ℝ) * mustafaSimsDist G (T y) (B y)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsa htb) hκ0
    _ = (4 * κ / 3) * (mustafaSimsDist G (S x) (A x) + mustafaSimsDist G (T y) (B y)) := by
        ring

end SumMetricBounds

/-! ### Theorem 2 and Corollaries 6, 7, and 8 -/

section TheoremTwoSevenAndCorollaries

variable {X : Type*}

private lemma max_le_div_of_coupled {u v A κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hu : u ≤ κ * (A + v)) (hv : v ≤ κ * (A + u)) :
    max u v ≤ (κ / (1 - κ)) * A := by
  have h1κ : 0 < 1 - κ := by linarith
  set M := max u v
  have huM : u ≤ κ * (A + M) :=
    le_trans hu (mul_le_mul_of_nonneg_left (by linarith [le_max_right u v]) hκ0)
  have hvM : v ≤ κ * (A + M) :=
    le_trans hv (mul_le_mul_of_nonneg_left (by linarith [le_max_left u v]) hκ0)
  have hMM : M ≤ κ * (A + M) := max_le huM hvM
  rw [div_mul_eq_mul_div, le_div_iff₀ h1κ]
  nlinarith

private lemma le_div_of_self_add {u A κ : ℝ} (hκ1 : κ < 1 / 2) (hu : u ≤ κ * (u + A)) :
    u ≤ (κ / (1 - κ)) * A := by
  have h1κ : 0 < 1 - κ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1κ]
  nlinarith

/-- **Theorem 2** (`main.tex:687-705`): let $(X, G)$ be a complete $G$-metric space and
$A, B, S, T : X \to X$ satisfy equations (8) and (9) (`main.tex:692-694`) with
$\kappa \in [0, 1/2)$, $TX \subseteq AX$ and $SX \subseteq BX$, $A$ and $B$ sequentially
continuous, and $\{A, S\}$ and $\{B, T\}$ weakly commuting. Then $A, B, S, T$ have a unique
common fixed point. -/
theorem theorem_2_7 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A B S T : X → X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hcontr₁ : ∀ x y : X, G (S x) (T y) (T y) ≤
      κ * (G (S x) (A x) (A x) + G (T y) (B y) (B y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (T y) ≤
      κ * (G (S x) (S x) (A x) + G (T y) (T y) (B y)))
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
  let lam : ℝ := κ / (1 - κ)
  have h1κ : 0 < 1 - κ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hκ0 h1κ.le
  have hlam1 : lam < 1 := by
    rw [div_lt_one h1κ]
    linarith
  let a : ℕ → ℝ := fun n ↦ max (G (y n) (y (n + 1)) (y (n + 1))) (G (y (n + 1)) (y n) (y n))
  have ha0 : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    le_trans (hG.nonneg _ _ _) (le_max_left _ _)
  have ha_step : ∀ n : ℕ, a (n + 1) ≤ lam * a n := by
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
        hG.symm_zxy (y (2 * k + 1)) (y (2 * k + 1)) (y (2 * k)),
        hG.symm_zxy (y (2 * k + 2)) (y (2 * k + 2)) (y (2 * k + 1))] at h2
      have h_r : G (y (2 * k + 1)) (y (2 * k)) (y (2 * k)) ≤ a (2 * k) := le_max_right _ _
      have h_l : G (y (2 * k)) (y (2 * k + 1)) (y (2 * k + 1)) ≤ a (2 * k) := le_max_left _ _
      have hu_bound : G (y (2 * k + 1)) (y (2 * k + 2)) (y (2 * k + 2)) ≤
          κ * (a (2 * k) + G (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 1))) :=
        le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hκ0)
      have hv_bound : G (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 1)) ≤
          κ * (a (2 * k) + G (y (2 * k + 1)) (y (2 * k + 2)) (y (2 * k + 2))) :=
        le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hκ0)
      exact max_le_div_of_coupled hκ0 hκ1 hu_bound hv_bound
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
      have h_r : G (y (2 * k + 2)) (y (2 * k + 1)) (y (2 * k + 1)) ≤ a (2 * k + 1) :=
        le_max_right _ _
      have h_l : G (y (2 * k + 1)) (y (2 * k + 2)) (y (2 * k + 2)) ≤ a (2 * k + 1) :=
        le_max_left _ _
      have hv_bound : G (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 2)) ≤
          κ * (G (y (2 * k + 3)) (y (2 * k + 2)) (y (2 * k + 2)) + a (2 * k + 1)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hκ0)
      have hu_bound : G (y (2 * k + 2)) (y (2 * k + 3)) (y (2 * k + 3)) ≤
          κ * (G (y (2 * k + 2)) (y (2 * k + 3)) (y (2 * k + 3)) + a (2 * k + 1)) :=
        le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hκ0)
      have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hidx]
      exact max_le (le_div_of_self_add hκ1 hu_bound) (le_div_of_self_add hκ1 hv_bound)
  have ha_pow : ∀ n : ℕ, a n ≤ lam ^ n * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a (n + 1) ≤ lam * a n := ha_step n
        _ ≤ lam * (lam ^ n * a 0) := mul_le_mul_of_nonneg_left ih hlam0
        _ = lam ^ (n + 1) * a 0 := by rw [pow_succ']; ring
  have hcauchy : IsMustafaSimsCauchySeq G y :=
    isMustafaSimsCauchySeq_of_pair_geom hG hlam0 hlam1 (ha0 0) fun n ↦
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
    have hp : Tendsto (fun k : ℕ ↦ lam ^ (2 * k) * a 0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).comp h2k).mul_const (a 0)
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
    have hlim3 := (tendsto_gMetric_pair hG hSAx_shift hAAx_shift).1
    have hlim4 := (tendsto_gMetric_pair hG hTx_shift hBx_conv).1
    have hrhs : Tendsto (fun m ↦ κ *
        (G (S (A (xseq (2 * (m + 1) + 1)))) (A (A (xseq (2 * (m + 1) + 1))))
            (A (A (xseq (2 * (m + 1) + 1)))) +
          G (T (xseq (2 * (m + 1)))) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2)))))
        atTop (𝓝 (κ * (G (A z) (A z) (A z) + G z z z))) :=
      (hlim3.add hlim4).const_mul κ
    have hle : G (A z) z z ≤ κ * (G (A z) (A z) (A z) + G z z z) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦ by
        have hstep := hcontr₁ (A (xseq (2 * (m + 1) + 1))) (xseq (2 * (m + 1)))
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa only [hidx] using hstep
    rw [hG.self (A z), hG.self z, add_zero, mul_zero] at hle
    have hpos : 0 < G (A z) z z := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne (Ne.symm hne_Az)
    linarith
  have hSz : S z = z := by
    by_contra hne_Sz
    have hTx_shift := subseq_conv (fun m ↦ m + 1) (fun m n hmn ↦ by dsimp only; omega) hTx_conv
    have hlim1 := (tendsto_gMetric_pair hG (hconv_const (S z)) hTx_shift).1
    have hlim4 := (tendsto_gMetric_pair hG hTx_shift hBx_conv).1
    have hconst_sz : Tendsto (fun _ : ℕ ↦ G (S z) (A z) (A z)) atTop (𝓝 (G (S z) (A z) (A z))) :=
      tendsto_const_nhds
    have hrhs : Tendsto (fun m ↦ κ *
        (G (S z) (A z) (A z) +
          G (T (xseq (2 * (m + 1)))) (B (xseq (2 * m + 2))) (B (xseq (2 * m + 2)))))
        atTop (𝓝 (κ * (G (S z) (A z) (A z) + G z z z))) :=
      (hconst_sz.add hlim4).const_mul κ
    have hle : G (S z) z z ≤ κ * (G (S z) (A z) (A z) + G z z z) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦ by
        have hstep := hcontr₁ z (xseq (2 * (m + 1)))
        have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
        simpa only [hidx] using hstep
    rw [hAz, hG.self z, add_zero] at hle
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
    have hp : Tendsto (fun k : ℕ ↦ lam ^ (2 * k + 1) * a 0) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).comp h2k1).mul_const (a 0)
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
    have hlim3 := (tendsto_gMetric_pair hG hSx_shift hAx_shift).1
    have hlim4 := (tendsto_gMetric_pair hG hTBx_conv hBBx_conv).1
    have hrhs : Tendsto (fun m ↦ κ *
        (G (S (xseq (2 * (m + 1) + 1))) (A (xseq (2 * (m + 1) + 1)))
            (A (xseq (2 * (m + 1) + 1))) +
          G (T (B (xseq (2 * m + 2)))) (B (B (xseq (2 * m + 2))))
            (B (B (xseq (2 * m + 2))))))
        atTop (𝓝 (κ * (G z z z + G (B z) (B z) (B z)))) :=
      (hlim3.add hlim4).const_mul κ
    have hle : G z (B z) (B z) ≤ κ * (G z z z + G (B z) (B z) (B z)) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦
        hcontr₁ (xseq (2 * (m + 1) + 1)) (B (xseq (2 * m + 2)))
    rw [hG.self z, hG.self (B z), add_zero, mul_zero] at hle
    have hpos : 0 < G z (B z) (B z) := by
      rw [hG.symm_zxy, hG.symm_xzy]
      exact hG.pos_of_ne hne_Bz
    linarith
  have hTz : T z = z := by
    by_contra hne_Tz
    have hlim1 := (tendsto_gMetric_pair hG hSx_conv (hconv_const (T z))).2
    have hlim3 := (tendsto_gMetric_pair hG hSx_conv hAx_conv).2
    have hrhs : Tendsto (fun m ↦ κ *
        (G (S (xseq (2 * m + 1))) (S (xseq (2 * m + 1))) (A (xseq (2 * m + 1))) +
          G (T z) (T z) (B z)))
        atTop (𝓝 (κ * (G z z z + G (T z) (T z) (B z)))) :=
      (hlim3.add tendsto_const_nhds).const_mul κ
    have hle : G z z (T z) ≤ κ * (G z z z + G (T z) (T z) (B z)) :=
      le_of_tendsto_of_tendsto' hlim1 hrhs fun m ↦ hcontr₂ (xseq (2 * m + 1)) z
    rw [hBz, hG.self z, zero_add, hG.symm_zxy (T z) (T z) z] at hle
    have h2g : G z (T z) (T z) ≤ 2 * G z z (T z) := by
      have hp := hG.pair_le_two_symm (T z) z
      rwa [hG.symm_zxy (T z) (T z) z, hG.symm_xzy z (T z) z] at hp
    have hpos : 0 < G z z (T z) := hG.pos_of_ne (Ne.symm hne_Tz)
    nlinarith
  refine ⟨z, ⟨hAz, hBz, hSz, hTz⟩, ?_⟩
  rintro w ⟨hAw, hBw, hSw, hTw⟩
  by_contra hwz
  have huniq := hcontr₁ z w
  rw [hSz, hTw, hAz, hBw, hG.self z, hG.self w, add_zero, mul_zero] at huniq
  have hpos : 0 < G z w w := by
    rw [hG.symm_zxy, hG.symm_xzy]
    exact hG.pos_of_ne hwz
  linarith

/-- **Corollary 6 (repaired)** (`main.tex:865-881`): setting $T = S$ in Theorem 2
under the repaired range condition $SX \subseteq AX \cap BX$ (the source text prints
$SX \subseteq AX \cup BX$, which is refuted in `ErrataCounterexamples.lean`). -/
theorem corollary_2_8_repaired [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A B S : X → X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hcontr₁ : ∀ x y : X, G (S x) (S y) (S y) ≤
      κ * (G (S x) (A x) (A x) + G (S y) (B y) (B y)))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (S y) ≤
      κ * (G (S x) (S x) (A x) + G (S y) (S y) (B y)))
    (hSAB : Set.range S ⊆ Set.range A ∩ Set.range B)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hBcont : IsMustafaSimsSeqContinuous G B)
    (hAS : WeaklyCommuting G A S)
    (hBS : WeaklyCommuting G B S) :
    ∃! z : X, A z = z ∧ B z = z ∧ S z = z := by
  obtain ⟨z, ⟨hAz, hBz, hSz, _⟩, huniq⟩ :=
    theorem_2_7 hG hcomp hκ0 hκ1 hcontr₁ hcontr₂
      (hSAB.trans Set.inter_subset_left) (hSAB.trans Set.inter_subset_right)
      hAcont hBcont hAS hBS
  exact ⟨z, ⟨hAz, hBz, hSz⟩, fun w ⟨hAw, hBw, hSw⟩ ↦ huniq w ⟨hAw, hBw, hSw, hSw⟩⟩

/-- **Corollary 7** (`main.tex:884-905`): setting $B = A$ and $S = T$ in Theorem 2
yields a unique common fixed point for $A, T : X \to X$. -/
theorem corollary_2_9 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {A T : X → X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hcontr₁ : ∀ x y : X, G (T x) (T y) (T y) ≤
      κ * (G (T x) (A x) (A x) + G (T y) (A y) (A y)))
    (hcontr₂ : ∀ x y : X, G (T x) (T x) (T y) ≤
      κ * (G (T x) (T x) (A x) + G (T y) (T y) (A y)))
    (hTA : Set.range T ⊆ Set.range A)
    (hAcont : IsMustafaSimsSeqContinuous G A)
    (hAT : WeaklyCommuting G A T) :
    ∃! z : X, A z = z ∧ T z = z := by
  obtain ⟨z, ⟨hAz, _, hTz, _⟩, huniq⟩ :=
    theorem_2_7 hG hcomp hκ0 hκ1 hcontr₁ hcontr₂ hTA hTA hAcont hAcont hAT hAT
  exact ⟨z, ⟨hAz, hTz⟩, fun w ⟨hAw, hTw⟩ ↦ huniq w ⟨hAw, hAw, hTw, hTw⟩⟩

/-- **Corollary 8** (`main.tex:907-917`): setting $A = \mathrm{id}$,
$B = \mathrm{id}$, and $T = S$ in Theorem 2 yields a unique fixed point for $S : X \to X$. -/
theorem corollary_2_10 [Nonempty X] {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (hcomp : IsMustafaSimsComplete G)
    {S : X → X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1 / 2)
    (hcontr₁ : ∀ x y : X, G (S x) (S y) (S y) ≤
      κ * (G (S x) x x + G (S y) y y))
    (hcontr₂ : ∀ x y : X, G (S x) (S x) (S y) ≤
      κ * (G (S x) (S x) x + G (S y) (S y) y)) :
    ∃! z : X, S z = z := by
  obtain ⟨z, ⟨_, hSz⟩, huniq⟩ :=
    corollary_2_9 hG hcomp hκ0 hκ1 hcontr₁ hcontr₂
      (by simp) (fun _ _ hx ↦ hx) (fun x ↦ by
        simpa [hG.self] using hG.nonneg x (S x) (S x))
  exact ⟨z, hSz, fun w hSw ↦ huniq w ⟨rfl, hSw⟩⟩

/-- Intended-domain witness of `theorem_2_7` (Theorem 2) on the genuinely non-symmetric complete
$G$-metric space `(Bool, GMetric.asymMustafaSims)`. -/
theorem asym_sum_unique_common_fixed_point :
    ∃! z : Bool,
      id z = z ∧ id z = z ∧ (fun _ : Bool ↦ false) z = z ∧ (fun _ : Bool ↦ false) z = z :=
  theorem_2_7 isMustafaSimsGMetric_asymMustafaSims isMustafaSimsComplete_asymMustafaSims
    (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (fun _ _ ↦ by
      rw [isMustafaSimsGMetric_asymMustafaSims.self]
      exact mul_nonneg (by norm_num) (add_nonneg
        (isMustafaSimsGMetric_asymMustafaSims.nonneg _ _ _)
        (isMustafaSimsGMetric_asymMustafaSims.nonneg _ _ _)))
    (fun _ _ ↦ by
      rw [isMustafaSimsGMetric_asymMustafaSims.self]
      exact mul_nonneg (by norm_num) (add_nonneg
        (isMustafaSimsGMetric_asymMustafaSims.nonneg _ _ _)
        (isMustafaSimsGMetric_asymMustafaSims.nonneg _ _ _)))
    (by simp) (by simp)
    (fun _ _ hx ↦ hx) (fun _ _ hx ↦ hx)
    (fun x ↦ by
      simpa [isMustafaSimsGMetric_asymMustafaSims.self] using
        isMustafaSimsGMetric_asymMustafaSims.nonneg x false false)
    (fun x ↦ by
      simpa [isMustafaSimsGMetric_asymMustafaSims.self] using
        isMustafaSimsGMetric_asymMustafaSims.nonneg x false false)

end TheoremTwoSevenAndCorollaries

end Papers.arxiv_2307_11265
