module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2312_11446.GoodChoiceReduction
public import Papers.arxiv_2312_11446.LowerRecurrence

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Asymptotic Lower Bounds for `H_2(m, α)` and `forb(m, r, M)`

This module formalizes the asymptotic analysis of Section 5.2 (Lemma 5.3 `tildeasymptotic`) and
Theorem 1.8 (`thm:generallowerbds`) from Wallace Peaslee, Attila Sali, and Jun Yan, *An
intermediate case of exponential multivalued forbidden matrix configuration* (`arXiv:2312.11446v1`),
under standard Lean axioms.

## Main declarations

- `lambdaConst`, `summable_lambdaConst`, `hasSum_lambdaConst`, `tendsto_dyadicSum`,
  `dyadicSum_le_lambdaConst`, `dyadicSum_lt_lambdaConst`, `one_div_two_mul_lt_lambdaConst`,
  `mul_lambdaConst_gt_quarter`: the asymptotic series `λ(α) = ∑_{j=1}^∞ 2^{j-1} / α^{2^j}`,
  convergence of `g(k, α)`, and the Riemann-sum comparison bound `(r - 1) / (2 (r - 2)^2) *
  λ((r - 1) / (r - 2)) > 1 / 4` (`r ≥ 3`).
- `tildeG`, `tildeG_eq_min'_image`, `tildeG_succ_ge_min`, `tildeG_mono_ge_one`, `tendsto_tildeG`,
  `liminf_barNormWeight`, `eventually_barNormWeight_gt`, `eventually_normTwoRecWeight_gt`:
  dyadic-block minima `g̃(k, α)` and Lemma 5.3 (`tildeasymptotic`).
- `eventually_maxTwoRecWeight_gt`, `eventually_forb_targetM_ge`: Theorem 1.8
  (`thm:generallowerbds`).
- `tildeG_succ_ge_min_neg_counterexample`: negative-`α` counterexample (`k = 1, α = -1`) showing
  why `0 < α` is required in the recursive inequality of Lemma 5.3.

## Source correspondence

- Theorem 1.8 & Riemann-sum bound (`thm:generallowerbds`, `mainr_3.tex`):
  `eventually_maxTwoRecWeight_gt`, `eventually_forb_targetM_ge`,
  `one_div_two_mul_lt_lambdaConst`, `mul_lambdaConst_gt_quarter`.
- Lemma 5.3 (`tildeasymptotic`, `mainr_3.tex`): `tildeG_succ_ge_min`, `tendsto_tildeG`,
  `liminf_barNormWeight`.

## Formalization Notes

- Lemma 5.3 (`tildeasymptotic`, `arXiv:2312.11446v1`, p. 20) states its recursive lower bound on
  `g̃(k + 1, α)` for arbitrary `α ≠ 0`, whereas dropping `2 ^ (k + 1) (m - 2 ^ k) / (m α ^ m)` from
  Equation (7) requires `0 < α` (`tildeG_succ_ge_min_neg_counterexample` at `k = 1, α = -1`). The
  second sentence of Lemma 5.3 and Theorem 1.8 assume `α > 1`.
-/

public section

open Filter Set Finset
open scoped Topology

namespace Papers.arxiv_2312_11446

/-! ### Asymptotic constant `λ(α)`, Lemma 5.3 (`tildeasymptotic`), and Theorem 1.8 -/

section Asymptotics

/-- The asymptotic constant `λ(α) = ∑_{j=0}^∞ 2^j / α^{2^{j+1}} = ∑_{j=1}^∞ 2^{j-1} / α^{2^j}`. -/
noncomputable def lambdaConst (α : ℝ) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ j / α ^ (2 ^ (j + 1))

theorem lambdaConst_def (α : ℝ) :
    lambdaConst α = ∑' j : ℕ, (2 : ℝ) ^ j / α ^ (2 ^ (j + 1)) := by rfl

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma one_add_mul_sub_le_pow {α : ℝ} (hα : 1 ≤ α) (n : ℕ) :
    1 + (n : ℝ) * (α - 1) ≤ α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 + (n : ℝ) * (α - 1)) * α ≤ α ^ n * α :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * (α - 1) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (α - 1))
    nlinarith

theorem summable_lambdaConst {α : ℝ} (hα : 1 < α) :
    Summable fun j : ℕ ↦ (2 : ℝ) ^ j / α ^ (2 ^ (j + 1)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 / (α - 1))
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  have h3 : 3 ≤ (N : ℝ) * (α - 1) := (div_le_iff₀ hsub).mp hN
  have hαN : 4 ≤ α ^ N := by
    have h := one_add_mul_sub_le_pow hα.le N; linarith
  let M := N ^ 2 + N
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ (show (2 : ℝ) ^ (k + M) / α ^ (2 ^ (k + M + 1)) ≤ (1 / 2 : ℝ) ^ (k + M) from ?_))
    ((summable_nat_add_iff M).mpr summable_geometric_two)
  set j := k + M
  have hjM : N ^ 2 + N ≤ j := Nat.le_add_left M k
  have hjN : N ≤ j + 1 := by nlinarith
  have hpow2 : N * j ≤ 2 ^ (j + 1) := by
    have hsplit : j + 1 = N + (j + 1 - N) := by omega
    rw [hsplit, pow_add]
    have h1 := add_one_le_two_pow N
    have h2 := add_one_le_two_pow (j + 1 - N)
    have hprod : (N + 1) * (j + 1 - N + 1) ≤ 2 ^ N * 2 ^ (j + 1 - N) := Nat.mul_le_mul h1 h2
    have hlin : N * j ≤ (N + 1) * (j + 1 - N + 1) := by
      have heq : j + 1 - N + 1 = j + 2 - N := by omega
      rw [heq]
      zify [show N ≤ j + 2 by omega]
      zify at hjM
      nlinarith
    exact hlin.trans hprod
  have h4j : (4 : ℝ) ^ j ≤ α ^ (2 ^ (j + 1)) := by
    calc (4 : ℝ) ^ j ≤ (α ^ N) ^ j := pow_le_pow_left₀ (by positivity) hαN j
      _ = α ^ (N * j) := (pow_mul α N j).symm
      _ ≤ α ^ (2 ^ (j + 1)) := pow_le_pow_right₀ hα.le hpow2
  calc (2 : ℝ) ^ j / α ^ (2 ^ (j + 1))
      ≤ (2 : ℝ) ^ j / (4 : ℝ) ^ j :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4j
    _ = (1 / 2 : ℝ) ^ j := by rw [← div_pow]; norm_num

theorem hasSum_lambdaConst {α : ℝ} (hα : 1 < α) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j / α ^ (2 ^ (j + 1))) (lambdaConst α) :=
  (summable_lambdaConst hα).hasSum

theorem tendsto_dyadicSum {α : ℝ} (hα : 1 < α) :
    Filter.Tendsto (fun k ↦ dyadicSum k α) Filter.atTop (𝓝 (lambdaConst α)) := by
  have hpos : 0 < α := by linarith
  simp_rw [dyadicSum_def]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) (lambdaConst α)).mp
    (hasSum_lambdaConst hα)

theorem dyadicSum_le_succ (k : ℕ) {α : ℝ} (hα : 0 < α) :
    dyadicSum k α ≤ dyadicSum (k + 1) α := by
  rw [dyadicSum_succ]
  have hterm : 0 ≤ (2 : ℝ) ^ k / α ^ (2 ^ (k + 1)) := by positivity
  linarith

theorem dyadicSum_le_lambdaConst (k : ℕ) {α : ℝ} (hα : 1 < α) :
    dyadicSum k α ≤ lambdaConst α := by
  have hpos : 0 < α := by linarith
  rw [dyadicSum_def, lambdaConst_def]
  exact (summable_lambdaConst hα).sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity

theorem dyadicSum_lt_lambdaConst (k : ℕ) {α : ℝ} (hα : 1 < α) :
    dyadicSum k α < lambdaConst α := by
  have hpos : 0 < α := by linarith
  calc dyadicSum k α < dyadicSum (k + 1) α := by
        rw [dyadicSum_succ]
        have hterm : 0 < (2 : ℝ) ^ k / α ^ (2 ^ (k + 1)) := by positivity
        linarith
    _ ≤ lambdaConst α := dyadicSum_le_lambdaConst (k + 1) hα

/-- Riemann-sum comparison lower bound `1 / (2 α (α - 1)) < λ(α)` for every `1 < α`. -/
theorem one_div_two_mul_lt_lambdaConst {α : ℝ} (hα : 1 < α) :
    1 / (2 * α * (α - 1)) < lambdaConst α := by
  have hpos : 0 < α := by linarith
  have hsub : 0 < α - 1 := sub_pos.mpr hα
  have hgeom : ∀ M : ℕ,
      (α - 1) * (∑ n ∈ Finset.Ico 2 (M + 2), (1 / α ^ n)) = 1 / α - 1 / α ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show M + 1 + 2 = (M + 2) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 2), mul_add, ih, pow_succ α (M + 1)]
      have hα_ne : α ≠ 0 := hpos.ne'
      field_simp [hα_ne]
      ring
  have hpart : ∀ K : ℕ,
      (∑ n ∈ Finset.Ico 2 (2 ^ (K + 2)), (1 / α ^ n)) + (1 / α ^ 2 - 1 / α ^ 3) ≤
        2 * dyadicSum (K + 1) α := by
    intro K
    induction K with
    | zero =>
      have hIco : Finset.Ico 2 (2 ^ (0 + 2)) = {2, 3} := by decide
      rw [hIco, Finset.sum_pair (by decide), dyadicSum_succ, dyadicSum_zero]
      norm_num
      ring_nf
      exact le_rfl
    | succ K ih =>
      have h1 : 2 ≤ 2 ^ (K + 2) := by
        have := Nat.one_le_pow K 2 (by decide)
        have : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
        omega
      have h2 : 2 ^ (K + 2) ≤ 2 ^ (K + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show K + 1 + 2 = K + 3 from rfl, ← Finset.sum_Ico_consecutive _ h1 h2,
        show K + 1 + 1 = (K + 1) + 1 from rfl, dyadicSum_succ (K + 1) α, mul_add]
      have hblock :
          ∑ n ∈ Finset.Ico (2 ^ (K + 2)) (2 ^ (K + 3)), (1 / α ^ n) ≤
            2 * ((2 : ℝ) ^ (K + 1) / α ^ (2 ^ (K + 2))) := by
        calc ∑ n ∈ Finset.Ico (2 ^ (K + 2)) (2 ^ (K + 3)), (1 / α ^ n)
            ≤ ∑ _n ∈ Finset.Ico (2 ^ (K + 2)) (2 ^ (K + 3)), (1 / α ^ (2 ^ (K + 2))) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [Finset.mem_Ico] at hn
              exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_right₀ hα.le hn.1)
          _ = ((2 ^ (K + 3) - 2 ^ (K + 2) : ℕ) : ℝ) * (1 / α ^ (2 ^ (K + 2))) := by
              simp [Nat.card_Ico]
          _ = 2 * ((2 : ℝ) ^ (K + 1) / α ^ (2 ^ (K + 2))) := by
              have hsub_pow : 2 ^ (K + 3) - 2 ^ (K + 2) = 2 ^ (K + 2) := by
                have : 2 ^ (K + 3) = 2 * 2 ^ (K + 2) := by ring
                omega
              rw [hsub_pow]
              push_cast
              ring
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (α ^ 3 / (α - 1) ^ 3)
  have hK_mul : α ^ 3 / (α - 1) ^ 2 < (K : ℝ) * (α - 1) := by
    have hdiv : α ^ 3 / (α - 1) ^ 3 = (α ^ 3 / (α - 1) ^ 2) / (α - 1) := by
      rw [pow_succ (α - 1) 2, ← div_div]
    rw [hdiv, div_lt_iff₀ hsub] at hK
    exact hK
  set L := 2 ^ (K + 2) - 1
  have hKL : K ≤ L := by
    have hpow := add_one_le_two_pow K
    have hle : 2 ^ K ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpowL : α ^ 3 / (α - 1) ^ 2 < α ^ L := by
    calc α ^ 3 / (α - 1) ^ 2 < (K : ℝ) * (α - 1) := hK_mul
      _ < 1 + (K : ℝ) * (α - 1) := by linarith
      _ ≤ α ^ K := one_add_mul_sub_le_pow hα.le K
      _ ≤ α ^ L := pow_le_pow_right₀ hα.le hKL
  have htail_lt : 1 / ((α - 1) * α ^ L) < 1 / α ^ 2 - 1 / α ^ 3 := by
    have hdiff : 1 / α ^ 2 - 1 / α ^ 3 = (α - 1) / α ^ 3 := by
      have hα_ne : α ≠ 0 := hpos.ne'
      field_simp [hα_ne]
    rw [hdiff, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hpowL
    linarith
  have hsum_eq :
      ∑ n ∈ Finset.Ico 2 (2 ^ (K + 2)), (1 / α ^ n) =
        1 / (α * (α - 1)) - 1 / ((α - 1) * α ^ L) := by
    have h4 : 4 ≤ 2 ^ (K + 2) := by
      have := Nat.one_le_pow K 2 (by decide)
      have : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
      omega
    have hM := hgeom (2 ^ (K + 2) - 2)
    rw [show 2 ^ (K + 2) - 2 + 2 = 2 ^ (K + 2) by omega,
      show 2 ^ (K + 2) - 2 + 1 = L by omega] at hM
    have hsub_ne : α - 1 ≠ 0 := hsub.ne'
    have hα_ne : α ≠ 0 := hpos.ne'
    apply mul_left_cancel₀ hsub_ne
    rw [hM]
    field_simp [hsub_ne, hα_ne]
  have hlt_two : 1 / (α * (α - 1)) < 2 * lambdaConst α := by
    have hp := hpart K
    have hd := dyadicSum_le_lambdaConst (K + 1) hα
    rw [hsum_eq] at hp
    linarith
  have hhalf : 1 / (2 * α * (α - 1)) = (1 / 2) * (1 / (α * (α - 1))) := by
    rw [show 2 * α * (α - 1) = 2 * (α * (α - 1)) by ring, ← one_div_mul_one_div]
  linarith

/-- **Riemann-sum lower bound (`mainr_3.tex`, p. 3)**: for every `3 ≤ r`,
`((r - 1) / (2 (r - 2)^2)) * λ((r - 1) / (r - 2)) > 1 / 4`. -/
theorem mul_lambdaConst_gt_quarter {r : ℕ} (hr : 3 ≤ r) :
    (1 / 4 : ℝ) <
      (((r : ℝ) - 1) / (2 * ((r : ℝ) - 2) ^ 2)) *
        lambdaConst (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
  have hr_real : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2_pos : 0 < (r : ℝ) - 2 := by linarith
  have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
  let α_r : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
  let c_r : ℝ := ((r : ℝ) - 1) / (2 * ((r : ℝ) - 2) ^ 2)
  have hα_gt : 1 < α_r := by
    dsimp [α_r]; rw [one_lt_div hr2_pos]; linarith
  have hc_pos : 0 < c_r := by dsimp [c_r]; positivity
  have hmul := mul_lt_mul_of_pos_left (one_div_two_mul_lt_lambdaConst hα_gt) hc_pos
  have hα_sub : α_r - 1 = 1 / ((r : ℝ) - 2) := by
    dsimp [α_r]
    have hr2_ne : (r : ℝ) - 2 ≠ 0 := hr2_pos.ne'
    field_simp [hr2_ne]
    ring
  have hlhs : c_r * (1 / (2 * α_r * (α_r - 1))) = 1 / 4 := by
    rw [hα_sub]
    dsimp [c_r, α_r]
    have hr2_ne : (r : ℝ) - 2 ≠ 0 := hr2_pos.ne'
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := hr1_pos.ne'
    field_simp [hr2_ne, hr1_ne]
    ring
  rw [hlhs] at hmul
  exact hmul

/-- The dyadic-block minimum `g̃(k, α) = min { h̄_2(m, α) : 2^k ≤ m < 2^{k+1} }`. -/
noncomputable def tildeG (k : ℕ) (α : ℝ) : ℝ :=
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).inf'
    (Finset.nonempty_Ico.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
    fun m ↦ barNormWeight m α

theorem tildeG_def (k : ℕ) (α : ℝ) :
    tildeG k α =
      (Finset.Ico (2 ^ k) (2 ^ (k + 1))).inf'
        (Finset.nonempty_Ico.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
        fun m ↦ barNormWeight m α := by rfl

theorem tildeG_eq_min'_image (k : ℕ) (α : ℝ) :
    tildeG k α =
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).image (fun m ↦ barNormWeight m α)).min'
        ((Finset.nonempty_Ico.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))).image
          _) := by
  rw [tildeG_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.inf'_le _ hm
  · rw [Finset.le_inf'_iff]
    intro m hm
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

theorem tildeG_le_barNormWeight {k m : ℕ} (hm : m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) (α : ℝ) :
    tildeG k α ≤ barNormWeight m α :=
  Finset.inf'_le (fun n ↦ barNormWeight n α) hm

theorem tildeG_le_dyadicSum (k : ℕ) {α : ℝ} (hα : α ≠ 0) :
    tildeG k α ≤ dyadicSum k α := by
  rw [← barNormWeight_pow_two k hα]
  refine tildeG_le_barNormWeight (Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩) α
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)

/-- **Lemma 5.3 (`tildeasymptotic`, recursive inequality)**: for every `1 ≤ k` and `0 < α`,
`g̃(k + 1, α) ≥ min(g(k, α)/3 + 2 g̃(k, α)/3, g(k + 1, α)/2 + g̃(k, α)/2)`. -/
theorem tildeG_succ_ge_min {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    min (dyadicSum k α / 3 + 2 * tildeG k α / 3)
      (dyadicSum (k + 1) α / 2 + tildeG k α / 2) ≤ tildeG (k + 1) α := by
  rw [tildeG_def (k + 1) α, Finset.le_inf'_iff]
  intro m hm
  rw [Finset.mem_Ico] at hm
  have h2k_ge : 2 ≤ 2 ^ k := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht_le_gk : tildeG k α ≤ dyadicSum k α := tildeG_le_dyadicSum k hα.ne'
  by_cases hcase : m < 2 ^ k + 2 ^ (k + 1)
  · have hexp : dyadicExp m = k := by
      symm
      refine dyadicExp_unique hm3 ?_ hcase
      have hsub : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    set c := m - 2 ^ k
    have hc_mem : c ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hc_ge : tildeG k α ≤ barNormWeight c α := tildeG_le_barNormWeight hc_mem α
    have hrec := barNormWeight_recurrence hm3 hα.ne'
    rw [hexp, barNormWeight_pow_two k hα.ne'] at hrec
    have hrem_nonneg :
        0 ≤ (2 : ℝ) ^ (k + 1) * (c : ℝ) / ((m : ℝ) * α ^ m) := by positivity
    have hstep1 :
        ((2 : ℝ) ^ k * dyadicSum k α + (c : ℝ) * tildeG k α) / m ≤ barNormWeight m α := by
      rw [hrec]
      have hmul : (c : ℝ) * tildeG k α / m ≤ (c : ℝ) * barNormWeight c α / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge (Nat.cast_nonneg c)) hm_pos.le
      have hsum_eq :
          ((2 : ℝ) ^ k * dyadicSum k α + (c : ℝ) * tildeG k α) / m =
            (2 : ℝ) ^ k * dyadicSum k α / m + (c : ℝ) * tildeG k α / m := add_div _ _ _
      linarith
    have hstep2 :
        dyadicSum k α / 3 + 2 * tildeG k α / 3 ≤
          ((2 : ℝ) ^ k * dyadicSum k α + (c : ℝ) * tildeG k α) / m := by
      rw [show dyadicSum k α / 3 + 2 * tildeG k α / 3 =
        (dyadicSum k α + 2 * tildeG k α) / 3 by ring]
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have hc_real : (c : ℝ) = (m : ℝ) - (2 : ℝ) ^ k := by
        have hle : 2 ^ k ≤ m := by omega
        rw [Nat.cast_sub hle]; push_cast; rfl
      have hm_ub : (m : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
        have hnat : m ≤ 3 * 2 ^ k := by omega
        exact_mod_cast hnat
      rw [hc_real]
      nlinarith
    exact (min_le_left _ _).trans (hstep2.trans hstep1)
  · push Not at hcase
    have hexp : dyadicExp m = k + 1 := by
      symm
      refine dyadicExp_unique hm3 ?_ ?_
      · simp only [Nat.add_sub_cancel]; omega
      · have hp3 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
        omega
    set c := m - 2 ^ (k + 1)
    have hc_mem : c ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hc_ge : tildeG k α ≤ barNormWeight c α := tildeG_le_barNormWeight hc_mem α
    have hrec := barNormWeight_recurrence hm3 hα.ne'
    rw [hexp, barNormWeight_pow_two (k + 1) hα.ne'] at hrec
    have hrem_nonneg :
        0 ≤ (2 : ℝ) ^ (k + 2) * (c : ℝ) / ((m : ℝ) * α ^ m) := by positivity
    have hstep1 :
        ((2 : ℝ) ^ (k + 1) * dyadicSum (k + 1) α + (c : ℝ) * tildeG k α) / m ≤
          barNormWeight m α := by
      rw [hrec]
      have hmul : (c : ℝ) * tildeG k α / m ≤ (c : ℝ) * barNormWeight c α / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge (Nat.cast_nonneg c)) hm_pos.le
      have hsum_eq :
          ((2 : ℝ) ^ (k + 1) * dyadicSum (k + 1) α + (c : ℝ) * tildeG k α) / m =
            (2 : ℝ) ^ (k + 1) * dyadicSum (k + 1) α / m + (c : ℝ) * tildeG k α / m :=
        add_div _ _ _
      linarith
    have hstep2 :
        dyadicSum (k + 1) α / 2 + tildeG k α / 2 ≤
          ((2 : ℝ) ^ (k + 1) * dyadicSum (k + 1) α + (c : ℝ) * tildeG k α) / m := by
      rw [show dyadicSum (k + 1) α / 2 + tildeG k α / 2 =
        (dyadicSum (k + 1) α + tildeG k α) / 2 by ring]
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have hc_real : (c : ℝ) = (m : ℝ) - (2 : ℝ) ^ (k + 1) := by
        rw [Nat.cast_sub hm.1]; push_cast; rfl
      have hm_ub : (m : ℝ) ≤ 2 * (2 : ℝ) ^ (k + 1) := by
        have hnat : m ≤ 2 * 2 ^ (k + 1) := by omega
        exact_mod_cast hnat
      have ht_le_gk1 : tildeG k α ≤ dyadicSum (k + 1) α :=
        ht_le_gk.trans (dyadicSum_le_succ k hα)
      rw [hc_real]
      nlinarith
    exact (min_le_right _ _).trans (hstep2.trans hstep1)

theorem tildeG_mono_ge_one {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    tildeG k α ≤ tildeG (k + 1) α := by
  have hmin := tildeG_succ_ge_min hk hα
  have hgk : tildeG k α ≤ dyadicSum k α := tildeG_le_dyadicSum k hα.ne'
  have hgk1 : tildeG k α ≤ dyadicSum (k + 1) α := hgk.trans (dyadicSum_le_succ k hα)
  have hle : tildeG k α ≤
      min (dyadicSum k α / 3 + 2 * tildeG k α / 3)
        (dyadicSum (k + 1) α / 2 + tildeG k α / 2) :=
    le_min (by linarith) (by linarith)
  exact hle.trans hmin

theorem tildeG_le_tildeG_of_le {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) {α : ℝ} (hα : 0 < α) :
    tildeG k₁ α ≤ tildeG k₂ α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    exact ih.trans (tildeG_mono_ge_one (by omega) hα)

/-- **Lemma 5.3 (`tildeasymptotic`, limit of `g̃`)**: for every `1 < α`,
`lim_{k → ∞} g̃(k, α) = λ(α)`. -/
theorem tendsto_tildeG {α : ℝ} (hα : 1 < α) :
    Filter.Tendsto (fun k ↦ tildeG k α) Filter.atTop (𝓝 (lambdaConst α)) := by
  have hpos : 0 < α := by linarith
  let u : ℕ → ℝ := fun n ↦ tildeG (n + 1) α
  have hu_mono : Monotone u :=
    monotone_nat_of_le_succ fun n ↦ tildeG_mono_ge_one (by omega) hpos
  have hu_bdd : BddAbove (Set.range u) := ⟨lambdaConst α, by
    rintro _ ⟨n, rfl⟩
    exact (tildeG_le_dyadicSum (n + 1) hpos.ne').trans (dyadicSum_le_lambdaConst (n + 1) hα)⟩
  set L : ℝ := ⨆ n, u n
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 L) := tendsto_atTop_ciSup hu_mono hu_bdd
  have ht_tendsto : Filter.Tendsto (fun k ↦ tildeG k α) Filter.atTop (𝓝 L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hu_tendsto
  have hL_le : L ≤ lambdaConst α :=
    ciSup_le fun n ↦
      (tildeG_le_dyadicSum (n + 1) hpos.ne').trans (dyadicSum_le_lambdaConst (n + 1) hα)
  have hg_tendsto := tendsto_dyadicSum hα
  have hg1_tendsto :
      Filter.Tendsto (fun k ↦ dyadicSum (k + 1) α) Filter.atTop (𝓝 (lambdaConst α)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hg_tendsto
  have hleft_tendsto :
      Filter.Tendsto (fun k ↦ dyadicSum k α / 3 + 2 * tildeG k α / 3) Filter.atTop
        (𝓝 (lambdaConst α / 3 + 2 * L / 3)) :=
    (hg_tendsto.div_const 3).add ((ht_tendsto.const_mul 2).div_const 3)
  have hright_tendsto :
      Filter.Tendsto (fun k ↦ dyadicSum (k + 1) α / 2 + tildeG k α / 2) Filter.atTop
        (𝓝 (lambdaConst α / 2 + L / 2)) :=
    (hg1_tendsto.div_const 2).add (ht_tendsto.div_const 2)
  have hmin_tendsto := hleft_tendsto.min hright_tendsto
  have hev : ∀ᶠ k in Filter.atTop,
      min (dyadicSum k α / 3 + 2 * tildeG k α / 3)
        (dyadicSum (k + 1) α / 2 + tildeG k α / 2) ≤ tildeG (k + 1) α := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact tildeG_succ_ge_min hk hpos
  have hmin_le : min (lambdaConst α / 3 + 2 * L / 3) (lambdaConst α / 2 + L / 2) ≤ L :=
    le_of_tendsto_of_tendsto hmin_tendsto hu_tendsto hev
  have hL_ge : lambdaConst α ≤ L := by
    rcases min_cases (lambdaConst α / 3 + 2 * L / 3) (lambdaConst α / 2 + L / 2) with h | h <;>
      linarith [h.1]
  have hEq : L = lambdaConst α := le_antisymm hL_le hL_ge
  exact hEq ▸ ht_tendsto

private lemma tildeG_le_barNormWeight_of_pow_le {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ^ K ≤ m)
    {α : ℝ} (hα : 0 < α) :
    tildeG K α ≤ barNormWeight m α := by
  have hm_ne : m ≠ 0 := by
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    omega
  set k := Nat.log 2 m
  have hKk : K ≤ k := Nat.le_log_of_pow_le (by decide) hm
  have hm_mem : m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) :=
    Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hm_ne, Nat.lt_pow_succ_log_self (by decide) m⟩
  exact (tildeG_le_tildeG_of_le hK hKk hα).trans (tildeG_le_barNormWeight hm_mem α)

/-- **Lemma 5.3 (`tildeasymptotic`, liminf of `h̄_2`)**: for every `1 < α`,
`liminf_{m → ∞} h̄_2(m, α) = λ(α)`. -/
theorem liminf_barNormWeight {α : ℝ} (hα : 1 < α) :
    Filter.liminf (fun m ↦ barNormWeight m α) Filter.atTop = lambdaConst α := by
  have hpos : 0 < α := by linarith
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun m ↦ barNormWeight m α) :=
    Filter.isBoundedUnder_of ⟨0, fun m ↦ barNormWeight_nonneg m hpos.le⟩
  have hupper_bound :
      ∀ b : ℝ, (∀ᶠ m in Filter.atTop, b ≤ barNormWeight m α) → b ≤ lambdaConst α := by
    intro b hb
    rw [Filter.eventually_atTop] at hb
    obtain ⟨M, hM⟩ := hb
    have hpow : M ≤ 2 ^ M := (Nat.le_succ M).trans (add_one_le_two_pow M)
    calc b ≤ barNormWeight (2 ^ M) α := hM (2 ^ M) hpow
      _ = dyadicSum M α := barNormWeight_pow_two M hpos.ne'
      _ ≤ lambdaConst α := dyadicSum_le_lambdaConst M hα
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun m ↦ barNormWeight m α) :=
    ⟨lambdaConst α, fun b hb ↦ by
      rw [Filter.eventually_map] at hb
      exact hupper_bound b hb⟩
  refine le_antisymm (Filter.liminf_le_of_le hbdd_below hupper_bound) ?_
  have hev_K : ∀ᶠ K in Filter.atTop,
      tildeG K α ≤ Filter.liminf (fun m ↦ barNormWeight m α) Filter.atTop := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    refine Filter.le_liminf_of_le hcobdd ?_
    filter_upwards [Filter.eventually_ge_atTop (2 ^ K)] with m hm
    exact tildeG_le_barNormWeight_of_pow_le hK hm hpos
  exact le_of_tendsto (tendsto_tildeG hα) hev_K

theorem eventually_barNormWeight_gt {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop, lambdaConst α - ε < barNormWeight m α := by
  have hpos : 0 < α := by linarith
  have ht := (tendsto_order.mp (tendsto_tildeG hα)).1 (lambdaConst α - ε) (by linarith)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.and (Filter.eventually_ge_atTop 1))
  obtain ⟨hK_gt, hK1⟩ := hK (max K 1) (le_max_left K 1)
  filter_upwards [Filter.eventually_ge_atTop (2 ^ max K 1)] with m hm
  exact hK_gt.trans_le (tildeG_le_barNormWeight_of_pow_le hK1 hm hpos)

theorem eventually_normTwoRecWeight_gt {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop, lambdaConst α - ε < normTwoRecWeight m α := by
  have hpos : 0 < α := by linarith
  filter_upwards [eventually_barNormWeight_gt hα hε] with m hm
  exact hm.trans_le (barNormWeight_le_normTwoRecWeight m hpos)

/-- **Theorem 1.8 (`thm:generallowerbds`, Part 1)**: for every `α > 1` and `ε > 0`, for all
sufficiently large `m`, `H_2(m, α) > (1/2) (λ(α) - ε) m α^m`. -/
theorem eventually_maxTwoRecWeight_gt {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (lambdaConst α - ε) * (m : ℝ) * α ^ m < maxTwoRecWeight m α := by
  have hpos : 0 < α := by linarith
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_normTwoRecWeight_gt hα hε] with m hm1 hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hden_pos : 0 < (m : ℝ) * α ^ m := mul_pos hm_pos (pow_pos hpos m)
  rw [normTwoRecWeight_def, lt_div_iff₀ hden_pos] at hm
  linarith

/-- **Theorem 1.8 (`thm:generallowerbds`, Part 2)**: for every `r ≥ 3` and `ε > 0`, for all
sufficiently large `m`,
`forb(m, r, M) ≥`
`(1 + (r - 1) / (2 (r - 2)^2) * λ((r - 1)/(r - 2)) - ε) m (r - 1)^{m - 1} + (r - 1)^m`. -/
theorem eventually_forb_targetM_ge {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 + ((r : ℝ) - 1) / (2 * ((r : ℝ) - 2) ^ 2) *
          lambdaConst (((r : ℝ) - 1) / ((r : ℝ) - 2)) - ε) *
        (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) + ((r : ℝ) - 1) ^ m ≤
        (forb m r (targetMR r (by omega)) : ℝ) := by
  have hr_real : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let α_r : ℝ := ((r : ℝ) - 1) / ((r : ℝ) - 2)
  let c_r : ℝ := ((r : ℝ) - 1) / (2 * ((r : ℝ) - 2) ^ 2)
  have hr2_pos : 0 < (r : ℝ) - 2 := by linarith
  have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hα_gt : 1 < α_r := by
    dsimp [α_r]; rw [one_lt_div hr2_pos]; linarith
  have hc_pos : 0 < c_r := by dsimp [c_r]; positivity
  filter_upwards [Filter.eventually_ge_atTop 2,
    eventually_maxTwoRecWeight_gt hα_gt (div_pos hε hc_pos)] with m hm2 hmH
  have hforb := forb_targetM_ge_maxTwoRecWeight (m := m) hr
  have hr2_pow_pos : 0 < ((r : ℝ) - 2) ^ (m - 2) := pow_pos hr2_pos (m - 2)
  have hmul :
      (1 / 2 : ℝ) * (lambdaConst α_r - ε / c_r) * (m : ℝ) * α_r ^ m * ((r : ℝ) - 2) ^ (m - 2) <
        maxTwoRecWeight m α_r * ((r : ℝ) - 2) ^ (m - 2) :=
    mul_lt_mul_of_pos_right hmH hr2_pow_pos
  have hpow_id : α_r ^ m * ((r : ℝ) - 2) ^ (m - 2) =
      ((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (m - 1) / ((r : ℝ) - 2) ^ 2 := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    dsimp [α_r]
    simp only [Nat.add_sub_cancel]
    have hr2_ne : (r : ℝ) - 2 ≠ 0 := hr2_pos.ne'
    rw [div_pow, pow_add ((r : ℝ) - 2) d 2]
    field_simp [hr2_ne]
    ring
  have hterm_eq :
      (1 / 2 : ℝ) * (lambdaConst α_r - ε / c_r) * (m : ℝ) * α_r ^ m * ((r : ℝ) - 2) ^ (m - 2) =
        (c_r * lambdaConst α_r - ε) * (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) := by
    calc (1 / 2 : ℝ) * (lambdaConst α_r - ε / c_r) * (m : ℝ) * α_r ^ m * ((r : ℝ) - 2) ^ (m - 2)
        = (1 / 2 : ℝ) * (lambdaConst α_r - ε / c_r) * (m : ℝ) *
            (((r : ℝ) - 1) * ((r : ℝ) - 1) ^ (m - 1) / ((r : ℝ) - 2) ^ 2) := by
          rw [mul_assoc _ (α_r ^ m), hpow_id]
      _ = (c_r * lambdaConst α_r - ε) * (m : ℝ) * ((r : ℝ) - 1) ^ (m - 1) := by
          have hc_ne : c_r ≠ 0 := hc_pos.ne'
          have hr2_ne : (r : ℝ) - 2 ≠ 0 := hr2_pos.ne'
          dsimp [c_r] at hc_ne ⊢
          field_simp [hc_ne, hr2_ne]
  rw [hterm_eq] at hmul
  dsimp [α_r, c_r] at hmul hforb
  linarith

/-- Counterexample showing that the recursive lower bound of Lemma 5.3 (`tildeasymptotic`) fails
when `α < 0` (`k = 1`, `α = -1 ≠ 0`). -/
theorem tildeG_succ_ge_min_neg_counterexample :
    ¬ (min (dyadicSum 1 (-1) / 3 + 2 * tildeG 1 (-1) / 3)
        (dyadicSum (1 + 1) (-1) / 2 + tildeG 1 (-1) / 2) ≤ tildeG (1 + 1) (-1)) := by
  have hg1 : dyadicSum 1 (-1) = 1 := by simp [dyadicSum_succ]
  have hg2 : dyadicSum 2 (-1) = 3 := by
    rw [dyadicSum_succ 1 (-1), hg1]; norm_num
  have hb3 : barNormWeight 3 (-1) = -2 / 3 := by
    have hk3 : dyadicExp 3 = 1 := by rw [dyadicExp_def]; decide
    rw [barNormWeight_recurrence (by decide) (by norm_num), hk3, Nat.pow_one,
      show 3 - 2 = 1 by decide, barNormWeight_two (by norm_num), barNormWeight_one]
    norm_num
  have ht1 : tildeG 1 (-1) = -2 / 3 := by
    have hset : Finset.Ico (2 ^ 1) (2 ^ 2) = {2, 3} := by decide
    rw [tildeG_def]
    simp_rw [hset]
    rw [Finset.inf'_insert (H := by simp), Finset.inf'_singleton,
      barNormWeight_two (by norm_num), hb3]
    norm_num
  have hb5 : barNormWeight 5 (-1) = -12 / 5 := by
    have hk5 : dyadicExp 5 = 1 := by rw [dyadicExp_def]; decide
    rw [barNormWeight_recurrence (by decide) (by norm_num), hk5, Nat.pow_one,
      show 5 - 2 = 3 by decide, barNormWeight_two (by norm_num), hb3]
    norm_num
  have ht2 : tildeG 2 (-1) ≤ -12 / 5 := by
    have h5 : (5 : ℕ) ∈ Finset.Ico (2 ^ 2) (2 ^ 3) := by decide
    exact hb5 ▸ tildeG_le_barNormWeight h5 (-1)
  simp only [Nat.reduceAdd, hg1, hg2, ht1]
  intro hle
  have h := hle.trans ht2
  norm_num at h

end Asymptotics

end Papers.arxiv_2312_11446
