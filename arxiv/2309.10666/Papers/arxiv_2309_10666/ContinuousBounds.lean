module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.PartitionAlgorithm

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Cdf

/-!
# Continuous-Distribution Breakpoint Upper Bounds ($B_{1/4}$ and $B_{1/8}$)

Formalization of the atomless continuous case in Section 4.1 (`main.tex:687`) and Section 4.3,
Theorem 4.3 (`main.tex:733`) of Takazawa (2023), `arXiv:2309.10666` for the linear-width bounds
$B_{1/4}$ and $B_{1/8}$:
* Breakpoint count upper bounds `continuous_breakpoints_le_boundQuarter` and
  `continuous_breakpoints_le_boundEighth` for atomless probability laws (`[NullSingletonClass μ]`).
* Constructive termination and existence of Algorithm 1 partitions
  (`exists_algorithmOutput_linearWidth_of_noAtoms`,
  `exists_algorithmOutput_boundQuarter_of_noAtoms`,
  `exists_algorithmOutput_boundEighth_of_noAtoms`).

## Main declarations

* `continuous_measureReal_Ioc_of_noAtoms`: continuity of $y \mapsto P(X \in (x, y])$ for atomless
  laws.
* `continuous_breakpoints_le_boundQuarter`: Theorem 4.3 (`main.tex:736`) for $B_{1/4}$.
* `continuous_breakpoints_le_boundEighth`: Theorem 4.3 (`main.tex:737`) for $B_{1/8}$.
* `exists_algorithmOutput_linearWidth_of_noAtoms`: constructive termination of Algorithm 1 for
  linear-width bounds $P(X \in (x, y]) \cdot c (y - x)$ (`c > 0`).
* `exists_algorithmOutput_boundQuarter_of_noAtoms`,
  `exists_algorithmOutput_boundEighth_of_noAtoms`: existence of greedy partitions for
  $B_{1/4}$ and $B_{1/8}$ under `[NullSingletonClass μ]`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 4.1 (`main.tex:687`): `exists_algorithmOutput_linearWidth_of_noAtoms`,
  `exists_algorithmOutput_boundQuarter_of_noAtoms`,
  `exists_algorithmOutput_boundEighth_of_noAtoms`.
* Section 4.3, Theorem (`main.tex:733`): `continuous_breakpoints_le_boundQuarter`,
  `continuous_breakpoints_le_boundEighth`.

## Formalization Notes

None for the statements in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

section ContinuousUpperBounds

/-- For an atomless probability measure `μ`, the map $y \mapsto P(X \in (x, y])$ is continuous. -/
theorem continuous_measureReal_Ioc_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    Continuous (fun y : ℝ ↦ μ.real (Set.Ioc x y)) := by
  have hcdf_cont : Continuous (ProbabilityTheory.cdf μ) :=
    Measure.continuous_cdf_of_noAtoms μ
  have hfun : (fun y : ℝ ↦ μ.real (Set.Ioc x y)) =
      fun y : ℝ ↦ max (ProbabilityTheory.cdf μ y - ProbabilityTheory.cdf μ x) 0 := by
    ext y
    rcases le_or_gt y x with hyx | hxy
    · rw [Set.Ioc_eq_empty (not_lt.mpr hyx), measureReal_empty,
        max_eq_right (sub_nonpos.mpr ((ProbabilityTheory.cdf μ).mono hyx))]
    · have hsub : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ y :=
        (ProbabilityTheory.cdf μ).mono hxy.le
      have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
      have hunion : Set.Iic x ∪ Set.Ioc x y = Set.Iic y := Set.Iic_union_Ioc_eq_Iic hxy.le
      have hsum : μ.real (Set.Iic x) + μ.real (Set.Ioc x y) = μ.real (Set.Iic y) := by
        rw [← measureReal_union hdisj measurableSet_Ioc, hunion]
      rw [max_eq_left (sub_nonneg.mpr hsub), ProbabilityTheory.cdf_eq_real,
        ProbabilityTheory.cdf_eq_real]
      linarith
  rw [hfun]
  exact (hcdf_cont.sub continuous_const).max continuous_const

/-- Theorem 4.3 (`main.tex:733`), case $B = B_{1/4}$: for an atomless continuous law `μ`,
Algorithm $B_{1/4}$ outputs $n$ intervals satisfying
$n \le \frac{1 + P}{4} \sqrt{\frac{b - a}{\varepsilon}} + 1 \le
\frac{1}{2} \sqrt{\frac{b - a}{\varepsilon}} + 1$, where $P = P(X \in (a, b])$. -/
theorem continuous_breakpoints_le_boundQuarter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε a b : ℝ} (hε : 0 < ε) {n : ℕ} (P : IntervalPartition a b n)
    (halg : IsAlgorithmOutput (boundQuarter μ) Set.univ ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / 4 * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / 4 * Real.sqrt ((b - a) / ε) + 1 ≤
        (1 / 2 : ℝ) * Real.sqrt ((b - a) / ε) + 1 := by
  intro prob
  have hab : 0 < b - a := sub_pos.mpr P.left_lt_right
  obtain ⟨hle_alg, hmax_alg⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  have heq_eps : ∀ k : Fin n, k.1 + 1 < n →
      boundQuarter μ (P.leftEnd k) (P.rightEnd k) = ε := by
    intro k hk_lt
    obtain ⟨hgt_b, hmem_oo, hmax⟩ := hmax_alg k hk_lt
    refine le_antisymm (hle_alg k) ?_
    by_contra hlt_eps
    push Not at hlt_eps
    have hcont : Continuous (fun y : ℝ ↦ boundQuarter μ (P.leftEnd k) y) := by
      have hfn : (fun y : ℝ ↦ boundQuarter μ (P.leftEnd k) y) =
          fun y ↦ μ.real (Set.Ioc (P.leftEnd k) y) * ((y - P.leftEnd k) / 4) := by
        ext y; exact boundQuarter_def μ (P.leftEnd k) y
      rw [hfn]
      exact (continuous_measureReal_Ioc_of_noAtoms (μ := μ) (P.leftEnd k)).mul
        ((continuous_id.sub continuous_const).div_const 4)
    have hbk_lt_b : P.rightEnd k < b := hmem_oo.1.2
    have hivt := intermediate_value_Icc hbk_lt_b.le hcont.continuousOn
    obtain ⟨y, hy_mem, hy_eq⟩ := hivt ⟨hlt_eps.le, hgt_b.le⟩
    have hy_gt_bk : P.rightEnd k < y := by
      rcases eq_or_lt_of_le hy_mem.1 with rfl | hlt_y
      · linarith
      · exact hlt_y
    have hy_in : y ∈ Set.Ioc (P.leftEnd k) b ∩ Set.univ :=
      ⟨⟨(P.leftEnd_lt_rightEnd k).trans hy_gt_bk, hy_mem.2⟩, trivial⟩
    have hy_le := hmax y hy_in hy_eq.le
    linarith
  set p : Fin n → ℝ := fun k ↦ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k))
  set r : Fin n → ℝ := fun k ↦ (P.rightEnd k - P.leftEnd k) / (b - a)
  have hsum_pr : ∑ k : Fin n with k.1 + 1 < n, (p k + r k) ≤ 1 + prob := by
    rw [Finset.sum_add_distrib]
    have hp_le : ∑ k : Fin n with k.1 + 1 < n, p k ≤ prob :=
      sum_inner_prob_le P _
    have hr_le : ∑ k : Fin n with k.1 + 1 < n, r k ≤ 1 := by
      dsimp [r]
      rw [← Finset.sum_div, div_le_one hab]
      exact sum_subset_inner_length_le P _
    linarith
  have hprod : ∀ k : Fin n, k.1 + 1 < n → 4 * 1 * ε / (b - a) ≤ p k * r k := by
    intro k hk_lt
    have heq := heq_eps k hk_lt
    rw [boundQuarter_def] at heq
    dsimp [p, r]
    have hcalc : μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) *
        ((P.rightEnd k - P.leftEnd k) / (b - a)) =
        4 * 1 * (μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) *
          ((P.rightEnd k - P.leftEnd k) / 4)) / (b - a) := by
      field_simp [ne_of_gt hab]
    rw [hcalc, heq]
  have hbound := breakpoints_le_of_step_product P hε zero_lt_one p r
    (fun _ _ ↦ measureReal_nonneg)
    (fun k _ ↦ div_nonneg (sub_nonneg.mpr (P.leftEnd_lt_rightEnd k).le) hab.le)
    hsum_pr hprod
  rw [Real.sqrt_one, mul_one] at hbound
  have hprob_le_one : prob ≤ 1 := by
    dsimp [prob]
    calc
      μ.real (Set.Ioc a b) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
      _ = 1 := probReal_univ
  refine ⟨hbound, ?_⟩
  have hsqrt_nn : 0 ≤ Real.sqrt ((b - a) / ε) := Real.sqrt_nonneg _
  have hcoeff : (1 + prob) / 4 ≤ 1 / 2 := by linarith
  nlinarith

/-- Theorem 4.3 (`main.tex:733`), case $B = B_{1/8}$: for an atomless continuous law `μ`,
Algorithm $B_{1/8}$ outputs $n$ intervals satisfying
$n \le \frac{1 + P}{4\sqrt{2}} \sqrt{\frac{b - a}{\varepsilon}} + 1 \le
\frac{1}{2\sqrt{2}} \sqrt{\frac{b - a}{\varepsilon}} + 1$. -/
theorem continuous_breakpoints_le_boundEighth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε a b : ℝ} (hε : 0 < ε) {n : ℕ} (P : IntervalPartition a b n)
    (halg : IsAlgorithmOutput (boundEighth μ) Set.univ ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / (4 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / (4 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 ≤
        1 / (2 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 := by
  intro prob
  have hab : 0 < b - a := sub_pos.mpr P.left_lt_right
  obtain ⟨hle_alg, hmax_alg⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  have heq_eps : ∀ k : Fin n, k.1 + 1 < n →
      boundEighth μ (P.leftEnd k) (P.rightEnd k) = ε := by
    intro k hk_lt
    obtain ⟨hgt_b, hmem_oo, hmax⟩ := hmax_alg k hk_lt
    refine le_antisymm (hle_alg k) ?_
    by_contra hlt_eps
    push Not at hlt_eps
    have hcont : Continuous (fun y : ℝ ↦ boundEighth μ (P.leftEnd k) y) := by
      have hfn : (fun y : ℝ ↦ boundEighth μ (P.leftEnd k) y) =
          fun y ↦ μ.real (Set.Ioc (P.leftEnd k) y) * ((y - P.leftEnd k) / 8) := by
        ext y; exact boundEighth_def μ (P.leftEnd k) y
      rw [hfn]
      exact (continuous_measureReal_Ioc_of_noAtoms (μ := μ) (P.leftEnd k)).mul
        ((continuous_id.sub continuous_const).div_const 8)
    have hbk_lt_b : P.rightEnd k < b := hmem_oo.1.2
    have hivt := intermediate_value_Icc hbk_lt_b.le hcont.continuousOn
    obtain ⟨y, hy_mem, hy_eq⟩ := hivt ⟨hlt_eps.le, hgt_b.le⟩
    have hy_gt_bk : P.rightEnd k < y := by
      rcases eq_or_lt_of_le hy_mem.1 with rfl | hlt_y
      · linarith
      · exact hlt_y
    have hy_in : y ∈ Set.Ioc (P.leftEnd k) b ∩ Set.univ :=
      ⟨⟨(P.leftEnd_lt_rightEnd k).trans hy_gt_bk, hy_mem.2⟩, trivial⟩
    have hy_le := hmax y hy_in hy_eq.le
    linarith
  set p : Fin n → ℝ := fun k ↦ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k))
  set r : Fin n → ℝ := fun k ↦ (P.rightEnd k - P.leftEnd k) / (b - a)
  have hsum_pr : ∑ k : Fin n with k.1 + 1 < n, (p k + r k) ≤ 1 + prob := by
    rw [Finset.sum_add_distrib]
    have hp_le : ∑ k : Fin n with k.1 + 1 < n, p k ≤ prob :=
      sum_inner_prob_le P _
    have hr_le : ∑ k : Fin n with k.1 + 1 < n, r k ≤ 1 := by
      dsimp [r]
      rw [← Finset.sum_div, div_le_one hab]
      exact sum_subset_inner_length_le P _
    linarith
  have hprod : ∀ k : Fin n, k.1 + 1 < n → 4 * 2 * ε / (b - a) ≤ p k * r k := by
    intro k hk_lt
    have heq := heq_eps k hk_lt
    rw [boundEighth_def] at heq
    dsimp [p, r]
    have hcalc : μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) *
        ((P.rightEnd k - P.leftEnd k) / (b - a)) =
        4 * 2 * (μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) *
          ((P.rightEnd k - P.leftEnd k) / 8)) / (b - a) := by
      field_simp [ne_of_gt hab]
      ring
    rw [hcalc, heq]
  have hbound := breakpoints_le_of_step_product P hε zero_lt_two p r
    (fun _ _ ↦ measureReal_nonneg)
    (fun k _ ↦ div_nonneg (sub_nonneg.mpr (P.leftEnd_lt_rightEnd k).le) hab.le)
    hsum_pr hprod
  have hprob_le_one : prob ≤ 1 := by
    dsimp [prob]
    calc
      μ.real (Set.Ioc a b) ≤ μ.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
      _ = 1 := probReal_univ
  refine ⟨hbound, ?_⟩
  have hden_pos : 0 < 4 * Real.sqrt 2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)
  have hcoeff : (1 + prob) / (4 * Real.sqrt 2) ≤ 1 / (2 * Real.sqrt 2) := by
    have h1 : (1 + prob) / (4 * Real.sqrt 2) ≤ 2 / (4 * Real.sqrt 2) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2 : (2 : ℝ) / (4 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
    linarith
  have hmul : (1 + prob) / (4 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) ≤
      1 / (2 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) :=
    mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
  linarith

/-- Constructive termination and existence of Algorithm $B_{c}$ (`c > 0`, covering $B_{1/4}$ at
$c = 1/4$ and $B_{1/8}$ at $c = 1/8$) on any atomless probability measure `μ`: for every `a < b`
and `ε > 0`, Algorithm 1 terminates in $n \ge 1$ steps and produces a partition `P` satisfying
`IsAlgorithmOutput`. -/
theorem exists_algorithmOutput_linearWidth_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c ε a b : ℝ} (hc : 0 < c) (hε : 0 < ε) (hab : a < b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      IsAlgorithmOutput (fun x y ↦ μ.real (Set.Ioc x y) * (c * (y - x))) Set.univ ε P := by
  let B : ℝ → ℝ → ℝ := fun x y ↦ μ.real (Set.Ioc x y) * (c * (y - x))
  set δ := ε / c
  have hδ_pos : 0 < δ := div_pos hε hc
  suffices hgen : ∀ (K : ℕ) (u : ℝ), u < b → b - u ≤ (K : ℝ) * δ →
      ∃ (n : ℕ) (P : IntervalPartition u b n), IsAlgorithmOutput B Set.univ ε P by
    exact hgen ⌈(b - a) / δ⌉₊ a hab
      ((div_le_iff₀ hδ_pos).mp (Nat.le_ceil _))
  intro K
  induction K with
  | zero =>
    intro u hub hle
    exfalso
    simp at hle
    linarith
  | succ m ih =>
    intro u hub hle
    by_cases hterm : B u b ≤ ε
    · let P1 : IntervalPartition u b 1 :=
        { one_le := le_rfl
          breakpoints := ![u, b]
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            fin_cases i; simpa using hub
          left_eq := rfl
          right_eq := rfl }
      refine ⟨1, P1, (isAlgorithmOutput_iff B Set.univ ε P1).mpr ⟨?_, ?_⟩⟩
      · intro k
        fin_cases k
        rw [P1.leftEnd_def, P1.rightEnd_def]
        exact hterm
      · intro k hk
        omega
    · push Not at hterm
      let A : Set ℝ := {y ∈ Set.Ioc u b | B u y ≤ ε}
      have hcont : Continuous (fun y : ℝ ↦ B u y) :=
        (continuous_measureReal_Ioc_of_noAtoms (μ := μ) u).mul
          (continuous_const.mul (continuous_id.sub continuous_const))
      have hBuu : B u u = 0 := by simp [B]
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc hub.le hcont.continuousOn ⟨by linarith, hterm.le⟩
      have hy₀_gt_u : u < y₀ := by
        rcases eq_or_lt_of_le hy₀_mem.1 with rfl | hlt_y
        · linarith
        · exact hlt_y
      have hA_ne : A.Nonempty := ⟨y₀, ⟨hy₀_gt_u, hy₀_mem.2⟩, hy₀_eq.le⟩
      have hA_bdd : BddAbove A := ⟨b, fun y hy ↦ hy.1.2⟩
      let y1 := sSup A
      have hy1_ge_y₀ : y₀ ≤ y1 := le_csSup hA_bdd ⟨⟨hy₀_gt_u, hy₀_mem.2⟩, hy₀_eq.le⟩
      have hy1_gt_u : u < y1 := hy₀_gt_u.trans_le hy1_ge_y₀
      have hy1_le_b : y1 ≤ b := csSup_le hA_ne (fun y hy ↦ hy.1.2)
      have hclosed : IsClosed {y : ℝ | B u y ≤ ε} := isClosed_le hcont continuous_const
      have hy1_le_eps : B u y1 ≤ ε := by
        have hmem_clos : y1 ∈ closure A := csSup_mem_closure hA_ne hA_bdd
        have hsub : A ⊆ {y : ℝ | B u y ≤ ε} := fun y hy ↦ hy.2
        exact (hclosed.closure_subset_iff.mpr hsub) hmem_clos
      have hy1_lt_b : y1 < b := by
        rcases eq_or_lt_of_le hy1_le_b with hy1_b | hlt_b
        · exfalso; rw [hy1_b] at hy1_le_eps; linarith
        · exact hlt_b
      have hy1_eq_eps : B u y1 = ε := by
        refine le_antisymm hy1_le_eps ?_
        by_contra hlt_e
        push Not at hlt_e
        obtain ⟨z, hz_mem, hz_eq⟩ :=
          intermediate_value_Icc hy1_lt_b.le hcont.continuousOn ⟨hlt_e.le, hterm.le⟩
        have hz_gt : y1 < z := by
          rcases eq_or_lt_of_le hz_mem.1 with hy1_z | hlt_z
          · exfalso; rw [← hy1_z] at hz_eq; linarith
          · exact hlt_z
        have hz_le : z ≤ y1 :=
          le_csSup hA_bdd ⟨⟨hy1_gt_u.trans hz_gt, hz_mem.2⟩, hz_eq.le⟩
        linarith
      have hadv : δ ≤ y1 - u := by
        rw [div_le_iff₀' hc]
        have hprob1 : μ.real (Set.Ioc u y1) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
        calc
          ε = μ.real (Set.Ioc u y1) * (c * (y1 - u)) := hy1_eq_eps.symm
          _ ≤ 1 * (c * (y1 - u)) :=
            mul_le_mul_of_nonneg_right hprob1 (mul_nonneg hc.le (sub_nonneg.mpr hy1_gt_u.le))
          _ = c * (y1 - u) := one_mul _
      have hrem : b - y1 ≤ (m : ℝ) * δ := by
        rw [Nat.cast_succ] at hle
        linarith
      obtain ⟨n', P', halg'⟩ := ih y1 hy1_lt_b hrem
      obtain ⟨hle', hmax'⟩ := (isAlgorithmOutput_iff B Set.univ ε P').mp halg'
      let P : IntervalPartition u b (n' + 1) :=
        { one_le := Nat.le_add_left 1 n'
          breakpoints := Fin.cons u P'.breakpoints
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [P'.left_eq, hy1_gt_u]
            · simpa using P'.strictMono Fin.castSucc_lt_succ
          left_eq := rfl
          right_eq := by
            change Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints (Fin.last n').succ = b
            rw [Fin.cons_succ]
            exact P'.right_eq }
      refine ⟨n' + 1, P, (isAlgorithmOutput_iff B Set.univ ε P).mpr ⟨?_, ?_⟩⟩
      · intro k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · rw [P.leftEnd_def, P.rightEnd_def]
          change B (Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints 0)
            (Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints 1) ≤ ε
          rw [Fin.cons_zero, Fin.cons_one, P'.left_eq]
          exact hy1_le_eps
        · have hleftj : P.leftEnd j.succ = P'.leftEnd j := by
            rw [P.leftEnd_def, P'.leftEnd_def]; rfl
          have hrightj : P.rightEnd j.succ = P'.rightEnd j := by
            rw [P.rightEnd_def, P'.rightEnd_def]; rfl
          rw [hleftj, hrightj]
          exact hle' j
      · intro k hk_lt
        refine Fin.cases (fun _ ↦ ?_) (fun j hj_lt ↦ ?_) k hk_lt
        · have hleft0 : P.leftEnd 0 = u := by
            rw [P.leftEnd_def]; rfl
          have hright0 : P.rightEnd 0 = y1 := by
            rw [P.rightEnd_def]
            change Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints 1 = y1
            rw [Fin.cons_one]
            exact P'.left_eq
          rw [hleft0, hright0]
          refine ⟨hterm, ⟨⟨hy1_gt_u, hy1_lt_b⟩, trivial⟩, ?_⟩
          intro y hy hy_le
          exact le_csSup hA_bdd ⟨hy.1, hy_le⟩
        · have hj' : j.1 + 1 < n' := by simp at hj_lt; omega
          have hleftj : P.leftEnd j.succ = P'.leftEnd j := by
            rw [P.leftEnd_def, P'.leftEnd_def]; rfl
          have hrightj : P.rightEnd j.succ = P'.rightEnd j := by
            rw [P.rightEnd_def, P'.rightEnd_def]; rfl
          rw [hleftj, hrightj]
          exact hmax' j hj'

/-- Existence of an output partition for Algorithm $B_{1/4}$ on any atomless probability law. -/
theorem exists_algorithmOutput_boundQuarter_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε a b : ℝ} (hε : 0 < ε) (hab : a < b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      IsAlgorithmOutput (boundQuarter μ) Set.univ ε P := by
  obtain ⟨n, P, hP⟩ := exists_algorithmOutput_linearWidth_of_noAtoms μ
    (c := 1 / 4) (by norm_num) hε hab
  refine ⟨n, P, ?_⟩
  have hfn : boundQuarter μ = fun x y ↦ μ.real (Set.Ioc x y) * ((1 / 4 : ℝ) * (y - x)) := by
    ext x y; rw [boundQuarter_def]; ring
  rwa [hfn]

/-- Existence of an output partition for Algorithm $B_{1/8}$ on any atomless probability law. -/
theorem exists_algorithmOutput_boundEighth_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε a b : ℝ} (hε : 0 < ε) (hab : a < b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      IsAlgorithmOutput (boundEighth μ) Set.univ ε P := by
  obtain ⟨n, P, hP⟩ := exists_algorithmOutput_linearWidth_of_noAtoms μ
    (c := 1 / 8) (by norm_num) hε hab
  refine ⟨n, P, ?_⟩
  have hfn : boundEighth μ = fun x y ↦ μ.real (Set.Ioc x y) * ((1 / 8 : ℝ) * (y - x)) := by
    ext x y; rw [boundEighth_def]; ring
  rwa [hfn]

end ContinuousUpperBounds

end Papers.arxiv_2309_10666
