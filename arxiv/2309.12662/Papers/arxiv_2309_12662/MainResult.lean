module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.ExtremeCylinders
public import Papers.arxiv_2309_12662.Jarnik

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Result: Full Hausdorff Dimension of $E(\eta)$

This module formalizes the digit-collapsing map $f$ on $E_M(\eta, k_0)$, its local
$\frac{1}{1+\varepsilon}$-Hölder continuity on small intervals, the countable symmetric difference
and equal Hausdorff dimension between $f(E_M(\eta, k_0))$ and $E_M$, the lower bound on
$\dim_H(E_M(\eta, k_0))$, and the main theorem $\dim_H(E(\eta)) = 1$ for all $\eta \ge 0$
(, `arXiv:2309.12662v1`).

## Main declarations

- `Papers.arxiv_2309_12662.collapseMap`: the square-index deletion map $f(x)$ on $\theta$-digits.
- `Papers.arxiv_2309_12662.collapseMap_eq_infThetaEval`,
  `Papers.arxiv_2309_12662.collapseMap_mem_exceptionalBounded`: evaluation and irrational-target
  membership of `collapseMap`.
- `Papers.arxiv_2309_12662.holder_collapseMap_on_small_ball`,
  `Papers.arxiv_2309_12662.dimH_image_collapseMap_le`,
  `Papers.arxiv_2309_12662.dimH_image_collapseMap_exceptionalMaxGrowthBounded_le`: local
  $\frac{1}{1+\varepsilon}$-Hölder continuity and Hausdorff dimension contraction of `collapseMap`
  (`(5.9)`).
- `Papers.arxiv_2309_12662.symmDiff_image_collapseMap_countable`,
  `Papers.arxiv_2309_12662.dimH_image_collapseMap_eq`: countable symmetric difference and equal
  Hausdorff dimension between $f(E_M(\eta, k_0))$ and $E_M$.
- `Papers.arxiv_2309_12662.betaSeq_ge_of_nonempty_exceptionalMaxGrowthBoundedFrom`,
  `Papers.arxiv_2309_12662.dimH_exceptionalBounded_le_exceptionalMaxGrowthBoundedFrom`,
  `Papers.arxiv_2309_12662.dimH_exceptionalMaxGrowthBoundedFrom_ge`,
  `Papers.arxiv_2309_12662.dimH_exceptionalMaxGrowthBounded_ge`: sharp nonemptiness threshold
  $\beta_k(\eta) \ge m$ and explicit Hausdorff dimension lower bounds on $E_M(\eta, k_0)$ and
  $E_M(\eta)$.
- `Papers.arxiv_2309_12662.dimH_exceptionalMaxGrowth_eq_one`: main theorem $\dim_H(E(\eta)) = 1$
  for all $\eta \ge 0$.
- `Papers.arxiv_2309_12662.counterexample_collapseMap_not_mem_exceptionalBounded`: explicit
  witness of $x \in E_6(\eta)$ ($m = 2$, $\beta_k(\eta) \ge 6$) with $f(x) = 1/2 \notin E_6$.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - Equation `(5.9)`: `holder_collapseMap_on_small_ball`, `dimH_image_collapseMap_le`,
    `dimH_image_collapseMap_exceptionalMaxGrowthBounded_le`, `symmDiff_image_collapseMap_countable`,
    `dimH_image_collapseMap_eq`, `dimH_exceptionalBounded_le_exceptionalMaxGrowthBoundedFrom`,
    `dimH_exceptionalMaxGrowthBoundedFrom_ge`, `dimH_exceptionalMaxGrowthBounded_ge`
  - : `dimH_exceptionalMaxGrowth_eq_one`

## Formalization Notes

See `README.md#formalization-notes` for details on the threshold $k_0(\eta, M)$ in
$E_M(\eta, k_0)$ and rational image points in $f(E_M(\eta)) \setminus E_M$ when $m \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter MeasureTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Square-Index Collapsing Map $f$ -/

/-- The square-index collapsing map $f(x) = [\alpha_{\mathrm{nthNonSquare}(0)}\theta,
\alpha_{\mathrm{nthNonSquare}(1)}\theta, \dots]$ obtained by deleting square-index partial
quotients $a_{k^2}(x)$ ($k \ge 2$). -/
noncomputable def collapseMap (m : ℕ) (x : ℝ) : ℝ :=
  infThetaEval m fun j ↦ (digit m (nthNonSquare j + 1) x).toNat

/-- Defining equation for `collapseMap`. -/
theorem collapseMap_def (m : ℕ) (x : ℝ) :
    collapseMap m x = infThetaEval m fun j ↦ (digit m (nthNonSquare j + 1) x).toNat :=
  rfl

/-- Evaluation of `collapseMap m` on an infinite $\theta$-expansion `infThetaEval m α`. -/
theorem collapseMap_eq_infThetaEval {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) :
    collapseMap m (infThetaEval m α) = infThetaEval m fun j ↦ α (nthNonSquare j) := by
  rw [collapseMap_def]
  congr 1
  ext j
  rw [digit_infThetaEval hm hα (nthNonSquare j)]
  simp

private lemma digit_ne_top_of_mem_exceptionalMaxGrowthBoundedFrom {m M : ℕ} {η : ℝ} {k₀ : ℕ}
    {x : ℝ} (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) :
    ∀ i, 1 ≤ i → digit m i x ≠ ⊤ := by
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨_, hsq, hnonsq⟩
  intro i hi
  by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
  · rcases hex with ⟨k, hk2, rfl⟩
    rw [hsq k hk2]
    exact ENat.natCast_ne_top _
  · push Not at hex
    exact lt_top_iff_ne_top.mp ((hnonsq i hi hex).2.trans_lt (ENat.natCast_lt_top M))

private lemma nonSquare_digit_bounds_of_mem {m M : ℕ} {η : ℝ} {k₀ : ℕ} {x : ℝ}
    (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) (j : ℕ) :
    m ≤ (digit m (nthNonSquare j + 1) x).toNat ∧
      (digit m (nthNonSquare j + 1) x).toNat ≤ M := by
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨_, _, hnonsq⟩
  have hnot_sq : ∀ k, 2 ≤ k → nthNonSquare j + 1 ≠ k ^ 2 := by
    intro k hk2 heq
    exact not_isSquareIdx_nthNonSquare j ⟨k, hk2, heq.symm⟩
  have hbd := hnonsq (nthNonSquare j + 1) (by omega) hnot_sq
  have hfin : digit m (nthNonSquare j + 1) x ≠ ⊤ :=
    lt_top_iff_ne_top.mp (hbd.2.trans_lt (ENat.natCast_lt_top M))
  rw [← ENat.natCast_toNat hfin, Nat.cast_le, Nat.cast_le] at hbd
  exact hbd

/-- Any irrational value `collapseMap m x` for `x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀`
belongs to `exceptionalBounded m M`. -/
theorem collapseMap_mem_exceptionalBounded {m M : ℕ} (hm : 1 ≤ m) {η : ℝ} {k₀ : ℕ} {x : ℝ}
    (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) (hΩ : collapseMap m x ∈ omegaSet m) :
    collapseMap m x ∈ exceptionalBounded m M := by
  have hα_m : ∀ j, m ≤ (digit m (nthNonSquare j + 1) x).toNat := fun j ↦
    (nonSquare_digit_bounds_of_mem hx j).1
  have hα_M : ∀ j, (digit m (nthNonSquare j + 1) x).toNat ≤ M := fun j ↦
    (nonSquare_digit_bounds_of_mem hx j).2
  refine mem_exceptionalBounded_iff.mpr ⟨hΩ, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [collapseMap_def, digit_infThetaEval hm hα_m j]
  exact ⟨Nat.cast_le.mpr (hα_m j), Nat.cast_le.mpr (hα_M j)⟩

private lemma collapseMap_mem_cylinderClosed {m M k₀ n : ℕ} (hm : 1 ≤ m)
    {η : ℝ} {x : ℝ} (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀)
    {l : List ℕ} (hl : l ∈ admissiblePrefixFrom m M η k₀ n) (hxl : x ∈ cylinder m l) :
    collapseMap m x ∈ cylinderClosed m (deleteSquareIndices l) := by
  have hfin := digit_ne_top_of_mem_exceptionalMaxGrowthBoundedFrom hx
  have hxIco := mem_omegaSet_iff.mp (mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx).1
  obtain ⟨hα_m, _⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin
  set α : ℕ → ℕ := fun i ↦ (digit m (i + 1) x).toNat
  have hlen : l.length = n := (mem_admissiblePrefixFrom_iff.mp hl).1
  have hl_eq : l = (List.range n).map α := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi_len : i < l.length := by simpa [hlen] using hi1
    have hd := (mem_cylinder_iff.mp hxl).2 i hi_len
    rw [← ENat.natCast_toNat (hfin (i + 1) (by omega)), Nat.cast_inj] at hd
    simp [α, hd]
  rw [hl_eq, deleteSquareIndices_eq_map_nthNonSquare, collapseMap_def]
  exact infThetaEval_mem_cylinderClosed hm (fun j ↦ hα_m (nthNonSquare j))
    (n - squareIndexCount n)

private lemma cylinder_append_subset {m : ℕ} (l v : List ℕ) :
    cylinder m (l ++ v) ⊆ cylinder m l := by
  intro x hx
  rcases mem_cylinder_iff.mp hx with ⟨hxΩ, hdig⟩
  refine mem_cylinder_iff.mpr ⟨hxΩ, fun i hi ↦ ?_⟩
  have hi' : i < (l ++ v).length := by simp [Nat.lt_add_right v.length hi]
  have hget : (l ++ v)[i] = l[i] := List.getElem_append_left hi
  rw [← hget]
  exact hdig i hi'

private lemma cylinder_isBounded {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    Bornology.IsBounded (cylinder m l) := by
  have hsub : cylinder m l ⊆ cylinderClosed m l := by
    intro x hx
    rcases (mem_cylinderHalfOpen_iff hm hl).mp (cylinder_subset_cylinderHalfOpen hm hl hx).1 with
      ⟨y, hy, rfl⟩
    exact (mem_cylinderClosed_iff hm hl).mpr ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩
  have hne_top : Metric.ediam (cylinder m l) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Metric.ediam_mono hsub).trans_eq (ediam_cylinderClosed hm hl))
  exact Metric.isBounded_iff_ediam_ne_top.mpr hne_top

private lemma khintchineConst_le_one {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    khintchineConst m M ≤ 1 := by
  rw [khintchineConst_def]
  have hθ := theta_pos hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hmM : (m : ℝ) ≤ M := Nat.cast_le.mpr hM
  have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
  have hmθ_ge1 : 1 ≤ (m : ℝ) * theta m := by
    by_contra hlt
    push Not at hlt
    have h1 : ((m : ℝ) * theta m) ^ 2 < 1 := by
      have hnn : 0 ≤ (m : ℝ) * theta m := mul_nonneg hm_pos.le hθ.le
      nlinarith
    have h2 : ((m : ℝ) * theta m) ^ 2 = (m : ℝ) := by
      calc
        ((m : ℝ) * theta m) ^ 2 = (m : ℝ) * ((m : ℝ) * theta m ^ 2) := by ring
        _ = (m : ℝ) := by rw [hsq, mul_one]
    linarith
  have hden_pos :
      0 < theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
        ((M : ℝ) + theta m + 1) := by
    positivity
  rw [div_le_one hden_pos]
  have h1 : (m : ℝ) * ((m : ℝ) + 1) ≤
      (M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ) := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1) hθ.le]
  have h2 : (2 : ℝ) ≤ (M : ℝ) + theta m + 1 := by linarith
  have h3 : (m : ℝ) ≤ (m : ℝ) * (2 * ((m : ℝ) * theta m)) := by nlinarith
  calc
    (m : ℝ) ≤ (m : ℝ) * (2 * ((m : ℝ) * theta m)) := h3
    _ ≤ theta m * ((m : ℝ) * ((m : ℝ) + 1)) * 2 := by nlinarith [hm_pos, hθ]
    _ ≤ theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
          ((M : ℝ) + theta m + 1) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hθ.le) h2 (by positivity) (by positivity)

/-! ### Local $\frac{1}{1+\varepsilon}$-Hölder Continuity of `collapseMap` (`(5.9)`) -/

/-- **Local Hölder continuity of `collapseMap`**: for any $1 \le m \le M$, $\eta > 0$,
$k_0 \ge 2$, and $\varepsilon > 0$, there exists $r_0 > 0$ such that for all
$x, y \in E_M(\eta, k_0)$ with $|x - y| < r_0$,
$$|f(x) - f(y)| \le \frac{1 + \theta^2}{\mathcal{K}(\theta, M)} |x - y|^{\frac{1}{1+\varepsilon}}.$$
-/
theorem holder_collapseMap_on_small_ball {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {η : ℝ} (hη : 0 < η) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀,
        ∀ y ∈ exceptionalMaxGrowthBoundedFrom m M η k₀,
          |x - y| < r₀ →
            |collapseMap m x - collapseMap m y| ≤
              ((1 + theta m ^ 2) / khintchineConst m M) * |x - y| ^ (1 / (1 + ε)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := diam_cylinder_admissible_ge_pow (M := M) hm hη hk₀ hε0
  let U : ℕ := max M ((Finset.Icc 2 N₀).sup fun k ↦ if k₀ ≤ k then betaSeq η k else m)
  let S : Finset (List ℕ) :=
    (Fintype.piFinset fun _ : Fin N₀ ↦ Finset.Icc m U).image List.ofFn
  have hmU : m ≤ U := hM.trans (le_max_left _ _)
  have hS_ne : S.Nonempty := by
    refine ⟨List.ofFn (fun _ : Fin N₀ ↦ m), Finset.mem_image.mpr ⟨fun _ ↦ m, ?_, rfl⟩⟩
    exact Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hmU⟩
  have hS_mem : ∀ w ∈ S, ∀ a ∈ w, m ≤ a ∧ a ≤ U := by
    intro w hw a ha
    rcases Finset.mem_image.mp hw with ⟨f, hf, rfl⟩
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
  let d_min : ℝ := (S.image fun w ↦ Metric.diam (cylinder m w)).min' (hS_ne.image _)
  have hd_min_pos : 0 < d_min := by
    obtain ⟨w₀, hw₀, heq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S.image fun w ↦ Metric.diam (cylinder m w)) (hS_ne.image _))
    dsimp only [d_min]
    rw [← heq]
    exact diam_cylinder_pos hm fun a ha ↦ (hS_mem w₀ hw₀ a ha).1
  have hS_min : ∀ w ∈ S, d_min ≤ Metric.diam (cylinder m w) := fun w hw ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  have hθ := theta_pos hm
  have hθ1 := theta_le_one hm
  have hK_pos : 0 < khintchineConst m M := khintchineConst_pos hm M
  let C₁ : ℝ := (1 + theta m ^ 2) / khintchineConst m M
  have hC₁_pos : 0 < C₁ := by positivity
  let r₀ : ℝ := (khintchineConst m M / (1 + theta m ^ 2)) * d_min
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨r₀, hr₀_pos, fun x hx y hy hxy_dist ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy_ne
  · simp only [sub_self, abs_zero]
    positivity
  · wlog hxy : x < y generalizing x y
    · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) hxy_ne.symm
      rw [abs_sub_comm (collapseMap m x), abs_sub_comm x y]
      exact this y hy x hx (by rwa [abs_sub_comm]) hxy_ne.symm hyx
    obtain ⟨n, l, u, v, hl, huv, hxu, hyv⟩ :=
      exists_common_prefix_of_mem_exceptionalMaxGrowthBoundedFrom hm hx hy hxy
    rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, hm_l, hdig⟩
    have hxl : x ∈ cylinder m l := cylinder_append_subset l [u] hxu
    have hyl : y ∈ cylinder m l := cylinder_append_subset l [v] hyv
    have hgap := gap_le_mul_diam_of_admissible hm hM hx hy hxy hl huv hxu hyv
    have hyx_abs : y - x = |x - y| := by
      rw [abs_sub_comm]
      exact (abs_of_pos (sub_pos.mpr hxy)).symm
    have hdiam_lt : Metric.diam (cylinder m l) < d_min := by
      have h1 : khintchineConst m M * Metric.diam (cylinder m l) <
          khintchineConst m M * (d_min / (1 + theta m ^ 2)) := by
        calc
          khintchineConst m M * Metric.diam (cylinder m l) ≤ y - x := hgap
          _ = |x - y| := hyx_abs
          _ < r₀ := hxy_dist
          _ = khintchineConst m M * (d_min / (1 + theta m ^ 2)) := by
              dsimp only [r₀]
              ring
      have h2 : Metric.diam (cylinder m l) < d_min / (1 + theta m ^ 2) :=
        lt_of_mul_lt_mul_left h1 hK_pos.le
      have h3 : d_min / (1 + theta m ^ 2) < d_min := by
        rw [div_lt_iff₀ (by positivity)]
        have hsq_pos : 0 < theta m ^ 2 := sq_pos_of_pos hθ
        nlinarith
      exact h2.trans h3
    have hn_ge : N₀ ≤ n := by
      by_contra hn_lt
      push Not at hn_lt
      let l' : List ℕ := l ++ List.replicate (N₀ - n) m
      have hl'_len : l'.length = N₀ := by
        simp [l', hlen]
        omega
      have hl_U : ∀ (i : ℕ) (hi : i < l.length), l[i] ≤ U := by
        intro i hi
        by_cases hex : ∃ k, 2 ≤ k ∧ k ^ 2 = i + 1
        · rcases hex with ⟨k, hk2, hk⟩
          have hk_le : k ≤ N₀ := by
            calc
              k ≤ k * k := Nat.le_mul_self k
              _ = k ^ 2 := (sq k).symm
              _ = i + 1 := hk
              _ ≤ l.length := hi
              _ = n := hlen
              _ ≤ N₀ := hn_lt.le
          rw [(hdig i hi).1 k hk2 hk]
          exact (Finset.le_sup (f := fun r ↦ if k₀ ≤ r then betaSeq η r else m)
            (Finset.mem_Icc.mpr ⟨hk2, hk_le⟩)).trans (le_max_right _ _)
        · push Not at hex
          have hns : ∀ k, 2 ≤ k → i + 1 ≠ k ^ 2 := fun k hk2 heq ↦ hex k hk2 heq.symm
          exact ((hdig i hi).2 hns).trans (le_max_left _ _)
      have hl'_mem : ∀ a ∈ l', m ≤ a ∧ a ≤ U := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          exact ⟨hm_l _ (List.getElem_mem hi), hl_U i hi⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
          exact ⟨le_rfl, hmU⟩
      have hl'_S : l' ∈ S := by
        refine Finset.mem_image.mpr ⟨fun i : Fin N₀ ↦ l'[i.1]'(by omega), ?_, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
          exact hl'_mem _ (List.getElem_mem (by omega))
        · refine List.ext_getElem (by simp [hl'_len]) fun i hi1 hi2 ↦ ?_
          simp
      have hd_le : d_min ≤ Metric.diam (cylinder m l') := hS_min l' hl'_S
      have hdiam_mono : Metric.diam (cylinder m l') ≤ Metric.diam (cylinder m l) :=
        Metric.diam_mono (cylinder_append_subset l (List.replicate (N₀ - n) m))
          (cylinder_isBounded hm hm_l)
      linarith
    have hdel_mem : ∀ a ∈ deleteSquareIndices l, m ≤ a :=
      fun a ha ↦ (deleteSquareIndices_mem_Icc hl a ha).1
    have hfx_closed := collapseMap_mem_cylinderClosed hm hx hl hxl
    have hfy_closed := collapseMap_mem_cylinderClosed hm hy hl hyl
    have hclosed_ne_top : Metric.ediam (cylinderClosed m (deleteSquareIndices l)) ≠ ⊤ := by
      rw [ediam_cylinderClosed hm hdel_mem]
      exact ENNReal.ofReal_ne_top
    have hdiam_closed_eq :
        Metric.diam (cylinderClosed m (deleteSquareIndices l)) =
          Metric.diam (cylinder m (deleteSquareIndices l)) := by
      let w := deleteSquareIndices l
      have hq := convDen_pos hm hdel_mem
      have hqp := convDenPrev_nonneg hm hdel_mem
      have hnn : 0 ≤ theta m / (convDen m w * (convDen m w + theta m * convDenPrev m w)) := by
        positivity
      rw [Metric.diam, ediam_cylinderClosed hm hdel_mem, ENNReal.toReal_ofReal hnn,
        diam_cylinder hm hdel_mem]
    set B : ℝ := Metric.diam (cylinder m (deleteSquareIndices l))
    set A : ℝ := Metric.diam (cylinder m l)
    have hB_nn : 0 ≤ B := Metric.diam_nonneg
    have hA_nn : 0 ≤ A := Metric.diam_nonneg
    have hfx_fy : |collapseMap m x - collapseMap m y| ≤ B := by
      rw [← Real.dist_eq, ← hdiam_closed_eq]
      exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hclosed_ne_top)
        hfx_closed hfy_closed
    have hlema53 := hN₀ n hn_ge l hl
    change (1 / ((1 + theta m ^ 2) * theta m ^ (1 + ε))) * B ^ (1 + ε) ≤ A at hlema53
    have hB_pow : B ^ (1 + ε) ≤ theta m ^ (1 + ε) * ((1 + theta m ^ 2) * A) := by
      have hden_pos : 0 < (1 + theta m ^ 2) * theta m ^ (1 + ε) := by positivity
      rw [one_div, inv_mul_le_iff₀ hden_pos] at hlema53
      linarith
    set p : ℝ := 1 / (1 + ε)
    have hp_pos : 0 < p := by positivity
    have hp_le1 : p ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h1ε_ne0 : (1 + ε) ≠ 0 := by positivity
    have hB_le : B ≤ theta m * ((1 + theta m ^ 2) * A) ^ p := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hB_nn (1 + ε)) hB_pow hp_pos.le
      dsimp only [p] at hr
      rw [one_div, Real.rpow_rpow_inv hB_nn h1ε_ne0,
        Real.mul_rpow (Real.rpow_nonneg hθ.le (1 + ε)) (by positivity),
        Real.rpow_rpow_inv hθ.le h1ε_ne0] at hr
      simpa [p, one_div] using hr
    have hA_le : A ≤ |x - y| / khintchineConst m M := by
      rw [le_div_iff₀' hK_pos, ← hyx_abs]
      exact hgap
    have hC₁A_le : ((1 + theta m ^ 2) * A) ^ p ≤ C₁ ^ p * |x - y| ^ p := by
      have hmul : (1 + theta m ^ 2) * A ≤ C₁ * |x - y| := by
        calc
          (1 + theta m ^ 2) * A ≤ (1 + theta m ^ 2) * (|x - y| / khintchineConst m M) :=
            mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ = C₁ * |x - y| := by
              dsimp only [C₁]
              ring
      have hr := Real.rpow_le_rpow (by positivity) hmul hp_pos.le
      rwa [Real.mul_rpow hC₁_pos.le (abs_nonneg _)] at hr
    have hC₁_ge1 : 1 ≤ C₁ := by
      have hK_le1 := khintchineConst_le_one hm hM
      have hsq_nn : 0 ≤ theta m ^ 2 := sq_nonneg (theta m)
      have hle_num : khintchineConst m M ≤ 1 + theta m ^ 2 := by linarith
      exact (one_le_div hK_pos).mpr hle_num
    have hC₁p_le : C₁ ^ p ≤ C₁ := Real.rpow_le_self_of_one_le hC₁_ge1 hp_le1
    calc
      |collapseMap m x - collapseMap m y| ≤ B := hfx_fy
      _ ≤ theta m * ((1 + theta m ^ 2) * A) ^ p := hB_le
      _ ≤ 1 * (C₁ ^ p * |x - y| ^ p) :=
          mul_le_mul hθ1 hC₁A_le (Real.rpow_nonneg (by positivity) p) zero_le_one
      _ = C₁ ^ p * |x - y| ^ p := one_mul _
      _ ≤ C₁ * |x - y| ^ p :=
          mul_le_mul_of_nonneg_right hC₁p_le (Real.rpow_nonneg (abs_nonneg _) p)

/-! ### Dimension Lower Bound for $E_M(\eta, k_0)$ and Main Theorem -/

private lemma countable_inter_preimage_rat {S : Set ℝ} {g : ℝ → ℝ} (hg : Set.InjOn g S) :
    (S ∩ g ⁻¹' Set.range ((↑) : ℚ → ℝ)).Countable :=
  Set.MapsTo.countable_of_injOn (f := g) (fun _ hx ↦ hx.2) (hg.mono Set.inter_subset_left)
    (Set.countable_range ((↑) : ℚ → ℝ))

private lemma image_collapseMap_sdiff_countable {m M k₀ : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    (collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀ \
      exceptionalBounded m M).Countable := by
  refine (Set.countable_range ((↑) : ℚ → ℝ)).mono ?_
  rintro y ⟨⟨x, hx, rfl⟩, hy_not⟩
  by_contra hirr_neg
  have hirr : Irrational (collapseMap m x) := fun h ↦ hirr_neg h
  have hα_m : ∀ j, m ≤ (digit m (nthNonSquare j + 1) x).toNat := fun j ↦
    (nonSquare_digit_bounds_of_mem hx j).1
  have hIoo : collapseMap m x ∈ Set.Ioo 0 (theta m) := by
    rw [collapseMap_def]
    exact infThetaEval_mem_Ioo hm hα_m
  have hΩ : collapseMap m x ∈ omegaSet m :=
    mem_omegaSet_iff.mpr ⟨hIoo.1.le, hIoo.2, hirr⟩
  exact hy_not (collapseMap_mem_exceptionalBounded hm hx hΩ)

private lemma sdiff_image_collapseMap_countable {m M k₀ : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k) :
    (exceptionalBounded m M \
      collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀).Countable := by
  let E_M := exceptionalBounded m M
  let E_M_eta := exceptionalMaxGrowthBoundedFrom m M η k₀
  let β : ℕ → ℕ := fun k ↦ if k₀ ≤ k then betaSeq η k else m
  have hβ_m : ∀ k, 2 ≤ k → m ≤ β k := by
    intro k _
    dsimp only [β]
    split_ifs with hk
    · exact hbeta k hk
    · exact le_rfl
  let g : ℝ → ℝ := fun y ↦
    infThetaEval m (insertSquareSeq β fun j ↦ (digit m (j + 1) y).toNat)
  have hg_prop : ∀ y ∈ E_M,
      (∀ i, m ≤ insertSquareSeq β (fun j ↦ (digit m (j + 1) y).toNat) i) ∧
        g y ∈ Set.Ioo 0 (theta m) ∧
        collapseMap m (g y) = y := by
    intro y hy
    rcases mem_exceptionalBounded_iff.mp hy with ⟨hyΩ, hbd⟩
    have hyIco := mem_omegaSet_iff.mp hyΩ
    have hfin : ∀ i, 1 ≤ i → digit m i y ≠ ⊤ := fun i hi ↦
      lt_top_iff_ne_top.mp ((hbd i hi).2.trans_lt (ENat.natCast_lt_top M))
    obtain ⟨hγ_m, hy_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hyIco.1 hyIco.2.1 hfin
    have hσ_m : ∀ i, m ≤ insertSquareSeq β (fun j ↦ (digit m (j + 1) y).toNat) i :=
      le_insertSquareSeq hβ_m hγ_m
    refine ⟨hσ_m, infThetaEval_mem_Ioo hm hσ_m, ?_⟩
    rw [collapseMap_eq_infThetaEval hm hσ_m]
    simp only [insertSquareSeq_nthNonSquare]
    exact hy_eq.symm
  have hg_inj : Set.InjOn g E_M := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [← (hg_prop y₁ hy₁).2.2, ← (hg_prop y₂ hy₂).2.2, heq]
  let T : Set ℝ := E_M ∩ g ⁻¹' Set.range ((↑) : ℚ → ℝ)
  refine (countable_inter_preimage_rat hg_inj).mono ?_
  rintro y ⟨hy_EM, hy_not_img⟩
  refine ⟨hy_EM, ?_⟩
  by_contra hirr_neg
  have hirr : Irrational (g y) := fun h ↦ hirr_neg h
  obtain ⟨hσ_m, hg_Ioo, hcol⟩ := hg_prop y hy_EM
  have hg_Ω : g y ∈ omegaSet m := mem_omegaSet_iff.mpr ⟨hg_Ioo.1.le, hg_Ioo.2, hirr⟩
  have hbd := (mem_exceptionalBounded_iff.mp hy_EM).2
  have hfin : ∀ i, 1 ≤ i → digit m i y ≠ ⊤ := fun i hi ↦
    lt_top_iff_ne_top.mp ((hbd i hi).2.trans_lt (ENat.natCast_lt_top M))
  have hg_mem : g y ∈ E_M_eta := by
    refine mem_exceptionalMaxGrowthBoundedFrom_iff.mpr ⟨hg_Ω, ?_, ?_⟩
    · intro k hk2
      have hk4 : 4 ≤ k * k := by nlinarith [hk2]
      have hk_sq : k ^ 2 = k * k := sq k
      have hk_eq : k ^ 2 = (k ^ 2 - 1) + 1 := by omega
      dsimp only [g]
      rw [hk_eq, digit_infThetaEval hm hσ_m (k ^ 2 - 1), insertSquareSeq_square_sub_one _ _ hk2]
    · intro i hi hnonsq
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have hr_nonsq : ¬ isSquareIdx r := fun ⟨k, hk2, hk⟩ ↦ hnonsq k hk2 hk.symm
      let j : ℕ := Nat.count (fun s ↦ ¬ isSquareIdx s) r
      have hj_eq : nthNonSquare j = r := nthNonSquare_count hr_nonsq
      dsimp only [g]
      rw [digit_infThetaEval hm hσ_m r, ← hj_eq, insertSquareSeq_nthNonSquare]
      have hbd_j := hbd (j + 1) (by omega)
      rwa [← ENat.natCast_toNat (hfin (j + 1) (by omega))] at hbd_j
  exact hy_not_img ⟨g y, hg_mem, hcol⟩

/-- **Countable symmetric difference between $f(E_M(\eta, k_0))$ and $E_M$**: for any $m \ge 1$,
$M, k_0 \in \mathbb{N}$, and $\eta \in \mathbb{R}$ with $\beta_k(\eta) \ge m$ for all $k \ge k_0$,
the image `collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀` and `exceptionalBounded m M`
differ by at most a countable set of rational boundary points. -/
theorem symmDiff_image_collapseMap_countable {m M k₀ : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k) :
    (symmDiff (collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀)
      (exceptionalBounded m M)).Countable := by
  rw [symmDiff_def]
  exact (image_collapseMap_sdiff_countable hm η).union (sdiff_image_collapseMap_countable hm hbeta)

/-- **Hausdorff dimension equality $\dim_H(f(E_M(\eta, k_0))) = \dim_H(E_M)$**: for any $m \ge 1$,
$M, k_0 \in \mathbb{N}$, and $\eta \in \mathbb{R}$ with $\beta_k(\eta) \ge m$ for all $k \ge k_0$,
$$\dim_H(f(E_M(\eta, k_0))) = \dim_H(E_M).$$ -/
theorem dimH_image_collapseMap_eq {m M k₀ : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k) :
    dimH (collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀) =
      dimH (exceptionalBounded m M) := by
  let A := collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀
  let B := exceptionalBounded m M
  have hAB : (A \ B).Countable := image_collapseMap_sdiff_countable hm η
  have hBA : (B \ A).Countable := sdiff_image_collapseMap_countable hm hbeta
  refine le_antisymm ?_ ?_
  · rw [← dimH_sdiff_countable A (A \ B) hAB]
    exact dimH_mono fun y hy ↦ by_contra fun h ↦ hy.2 ⟨hy.1, h⟩
  · rw [← dimH_sdiff_countable B (B \ A) hBA]
    exact dimH_mono fun y hy ↦ by_contra fun h ↦ hy.2 ⟨hy.1, h⟩

/-- **Hausdorff dimension contraction under `collapseMap`**: for any $1 \le m \le M$, $\eta > 0$,
and $k_0 \ge 2$,
$$\dim_H(f(E_M(\eta, k_0))) \le \dim_H(E_M(\eta, k_0)).$$ -/
theorem dimH_image_collapseMap_le {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {η : ℝ} (hη : 0 < η) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) :
    dimH (collapseMap m '' exceptionalMaxGrowthBoundedFrom m M η k₀) ≤
      dimH (exceptionalMaxGrowthBoundedFrom m M η k₀) := by
  let E_M_eta := exceptionalMaxGrowthBoundedFrom m M η k₀
  have himg_eps : ∀ ε : ℝ, 0 < ε →
      dimH (collapseMap m '' E_M_eta) ≤ ENNReal.ofReal (1 + ε) * dimH E_M_eta := by
    intro ε hε0
    obtain ⟨r₀, hr₀_pos, hhold⟩ := holder_collapseMap_on_small_ball hm hM hη hk₀ hε0
    let B : ℤ → Set ℝ := fun z ↦ Set.Ico ((z : ℝ) * (r₀ / 2)) (((z : ℝ) + 1) * (r₀ / 2))
    have hcov : collapseMap m '' E_M_eta = ⋃ z : ℤ, collapseMap m '' (E_M_eta ∩ B z) := by
      ext w
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        let z : ℤ := Int.floor (x / (r₀ / 2))
        have hr2_pos : 0 < r₀ / 2 := half_pos hr₀_pos
        have hz_le : (z : ℝ) * (r₀ / 2) ≤ x :=
          (le_div_iff₀ hr2_pos).mp (Int.floor_le (x / (r₀ / 2)))
        have hx_lt : x < ((z : ℝ) + 1) * (r₀ / 2) :=
          (div_lt_iff₀ hr2_pos).mp (Int.lt_floor_add_one (x / (r₀ / 2)))
        exact ⟨z, x, ⟨hx, hz_le, hx_lt⟩, rfl⟩
      · rintro ⟨_, x, ⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [hcov, dimH_iUnion]
    refine iSup_le fun z ↦ ?_
    have hC_nn : 0 ≤ (1 + theta m ^ 2) / khintchineConst m M := by
      have := khintchineConst_pos hm M
      positivity
    have hμ_pos : (0 : ℝ) < 1 / (1 + ε) := by positivity
    have hhold_z : ∀ x ∈ E_M_eta ∩ B z, ∀ y ∈ E_M_eta ∩ B z,
        |collapseMap m x - collapseMap m y| ≤
          ((1 + theta m ^ 2) / khintchineConst m M) * |x - y| ^ (1 / (1 + ε)) := by
      intro x hx y hy
      have hxy_lt : |x - y| < r₀ := by
        have hx1 := hx.2.1
        have hx2 := hx.2.2
        have hy1 := hy.2.1
        have hy2 := hy.2.2
        have hring : ((z : ℝ) + 1) * (r₀ / 2) - (z : ℝ) * (r₀ / 2) = r₀ / 2 := by ring
        rw [abs_lt]
        constructor <;> linarith
      exact hhold x hx.1 y hy.1 hxy_lt
    have hdim_z := holder_dimH_image_le hμ_pos hC_nn hhold_z
    have hinv_eq : (1 : ℝ) / (1 / (1 + ε)) = 1 + ε := one_div_one_div (1 + ε)
    rw [hinv_eq] at hdim_z
    exact hdim_z.trans (mul_le_mul_of_nonneg_left (dimH_mono Set.inter_subset_left) zero_le)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let ε : ℝ := min (1 / 2) ((δ : ℝ) / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_le : ε ≤ (δ : ℝ) := (min_le_right _ _).trans (half_le_self hδ_pos.le)
  have hdim_le1 : dimH E_M_eta ≤ 1 :=
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  calc
    dimH (collapseMap m '' E_M_eta) ≤ ENNReal.ofReal (1 + ε) * dimH E_M_eta :=
      himg_eps ε hε0
    _ = (1 + ENNReal.ofReal ε) * dimH E_M_eta := by
        rw [ENNReal.ofReal_add zero_le_one hε0.le, ENNReal.ofReal_one]
    _ = dimH E_M_eta + ENNReal.ofReal ε * dimH E_M_eta := by
        rw [add_mul, one_mul]
    _ ≤ dimH E_M_eta + ENNReal.ofReal ε * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdim_le1 zero_le)
    _ = dimH E_M_eta + ENNReal.ofReal ε := by rw [mul_one]
    _ ≤ dimH E_M_eta + (δ : ℝ≥0∞) := by
        refine add_le_add le_rfl ?_
        exact (ENNReal.ofReal_le_ofReal hε_le).trans_eq ENNReal.ofReal_coe_nnreal

/-- **Hausdorff dimension contraction under `collapseMap` on $E_M(\eta)$**: for any
$1 \le m \le M$ and $\eta > 0$,
$$\dim_H(f(E_M(\eta))) \le \dim_H(E_M(\eta)).$$ -/
theorem dimH_image_collapseMap_exceptionalMaxGrowthBounded_le {m M : ℕ} (hm : 1 ≤ m)
    (hM : m ≤ M) {η : ℝ} (hη : 0 < η) :
    dimH (collapseMap m '' exceptionalMaxGrowthBounded m M η) ≤
      dimH (exceptionalMaxGrowthBounded m M η) :=
  dimH_image_collapseMap_le hm hM hη le_rfl

/-- Necessary digit-admissibility condition: if $m \ge 1$ and $E_M(\eta, k_0)$ is nonempty, then
$\beta_k(\eta) \ge m$ for every $k \ge \max(2, k_0)$. -/
theorem betaSeq_ge_of_nonempty_exceptionalMaxGrowthBoundedFrom {m M k₀ : ℕ} (hm : 1 ≤ m)
    {η : ℝ} (hne : (exceptionalMaxGrowthBoundedFrom m M η k₀).Nonempty) :
    ∀ k, 2 ≤ k → k₀ ≤ k → m ≤ betaSeq η k := by
  rcases hne with ⟨x, hx⟩
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq, _⟩
  intro k hk2 hk₀
  have hd := hsq k hk2
  simp only [hk₀, ↓reduceIte] at hd
  have hxIco := mem_omegaSet_iff.mp hxΩ
  have hk_eq : k ^ 2 = (k ^ 2 - 1) + 1 := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  have hIco := gaussMap_iterate_mem_Ico hm hxIco.1 hxIco.2.1 (k ^ 2 - 1)
  have hne0 : (gaussMap m)^[k ^ 2 - 1] x ≠ 0 := by
    intro hz
    rw [hk_eq, digit_add_one, hz, digitOne_zero] at hd
    exact ENat.top_ne_natCast _ hd
  have hle := le_digitOne_of_mem_Ioc hm (lt_of_le_of_ne hIco.1 hne0.symm) hIco.2.le
  rwa [← digit_add_one, ← hk_eq, hd, Nat.cast_le] at hle

/-- **Dimension comparison $\dim_H(E_M) \le \dim_H(E_M(\eta, k_0))$**: for any $1 \le m \le M$,
$\eta > 0$, and $k_0 \ge 2$ such that $\beta_k(\eta) \ge m$ for all $k \ge k_0$,
$$\dim_H(E_M) \le \dim_H(E_M(\eta, k_0)).$$ -/
theorem dimH_exceptionalBounded_le_exceptionalMaxGrowthBoundedFrom {m M : ℕ} (hm : 1 ≤ m)
    (hM : m ≤ M) {η : ℝ} (hη : 0 < η) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k) :
    dimH (exceptionalBounded m M) ≤ dimH (exceptionalMaxGrowthBoundedFrom m M η k₀) :=
  (dimH_image_collapseMap_eq hm hbeta).symm.trans_le (dimH_image_collapseMap_le hm hM hη hk₀)

/-- **Hausdorff dimension lower bound on $E_M(\eta, k_0)$**: for any $m \ge 1$, $M > 2m + 1$,
$\eta > 0$, and $k_0 \ge 2$ such that $\beta_k(\eta) \ge m$ for all $k \ge k_0$,
$$\dim_H(E_M(\eta, k_0)) \ge 1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)}.$$ -/
theorem dimH_exceptionalMaxGrowthBoundedFrom_ge {m M : ℕ} (hm : 1 ≤ m) (hM : 2 * m + 1 < M)
    {η : ℝ} (hη : 0 < η) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k) :
    ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) ≤
      dimH (exceptionalMaxGrowthBoundedFrom m M η k₀) :=
  (dimH_exceptionalBounded_ge hm hM).trans
    (dimH_exceptionalBounded_le_exceptionalMaxGrowthBoundedFrom hm (by omega) hη hk₀ hbeta)

/-- **Hausdorff dimension lower bound chain on $E_M(\eta)$**: for any $m \ge 1$, $M > 2m + 1$,
and $\eta > 0$ such that $\beta_k(\eta) \ge m$ for all $k \ge 2$,
$$1 - \frac{2(m + 1)}{(M + 1)\log(m + 1)} \le \dim_H(E_M) \le \dim_H(E_M(\eta)).$$ -/
theorem dimH_exceptionalMaxGrowthBounded_ge {m M : ℕ} (hm : 1 ≤ m) (hM : 2 * m + 1 < M)
    {η : ℝ} (hη : 0 < η) (hbeta : ∀ k, 2 ≤ k → m ≤ betaSeq η k) :
    ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) ≤
      dimH (exceptionalBounded m M) ∧
    dimH (exceptionalBounded m M) ≤ dimH (exceptionalMaxGrowthBounded m M η) :=
  ⟨dimH_exceptionalBounded_ge hm hM,
    dimH_exceptionalBounded_le_exceptionalMaxGrowthBoundedFrom hm (by omega) hη le_rfl hbeta⟩

/-- **Main theorem: Full Hausdorff dimension of $E(\eta)$**:
for any $m \ge 1$ and $\eta \ge 0$, the extreme-value exceptional set
$$E(\eta) = \left\{ x \in \Omega : \lim_{n \to \infty} \frac{L_n(x)\log\log n}{n} = \eta \right\}$$
satisfies $\dim_H(E(\eta)) = 1$. -/
theorem dimH_exceptionalMaxGrowth_eq_one {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 ≤ η) :
    dimH (exceptionalMaxGrowth m η) = 1 := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · exact dimH_exceptionalMaxGrowth_zero hm
  · refine le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ) ?_
    have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1_gt
    have hev_m : ∀ᶠ k : ℕ in atTop, m ≤ betaSeq η k :=
      (tendsto_betaSeq_atTop hη_pos).eventually (eventually_ge_atTop m)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_m
    let k₀ : ℕ := max 2 K₀
    have hk₀ : 2 ≤ k₀ := le_max_left 2 K₀
    have hbeta : ∀ k, k₀ ≤ k → m ≤ betaSeq η k :=
      fun k hk ↦ hK₀ k ((le_max_right 2 K₀).trans hk)
    let lb : ℕ → ℝ≥0∞ := fun M ↦
      ENNReal.ofReal (1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1))
    have hle : ∀ᶠ M : ℕ in atTop, lb M ≤ dimH (exceptionalMaxGrowth m η) := by
      filter_upwards [eventually_gt_atTop (2 * m + 1)] with M hM
      have hdim_from := dimH_exceptionalMaxGrowthBoundedFrom_ge hm hM hη_pos hk₀ hbeta
      have hsub : exceptionalMaxGrowthBoundedFrom m M η k₀ ⊆ exceptionalMaxGrowth m η :=
        exceptionalMaxGrowthBoundedFrom_subset_exceptionalMaxGrowth hη_pos
      exact hdim_from.trans (dimH_mono hsub)
    have htend : Tendsto lb atTop (𝓝 (1 : ℝ≥0∞)) := by
      have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrem : Tendsto
          (fun M : ℕ ↦ (2 * ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1)) * ((M : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hinv
      have hreal : Tendsto
          (fun M : ℕ ↦ 1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1))
          atTop (𝓝 1) := by
        have heq :
            (fun M : ℕ ↦ 1 - 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) / Real.log ((m : ℝ) + 1)) =
            fun M : ℕ ↦
              1 - (2 * ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1)) * ((M : ℝ) + 1)⁻¹ := by
          ext M
          ring
        rw [heq]
        simpa using tendsto_const_nhds.sub hrem
      simpa [lb, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hreal
    exact le_of_tendsto htend hle

/-! ### Rational Image Witness for `collapseMap` when $m \ge 2$ -/

private lemma betaSeq_ge_six_of_ge {η : ℝ} (hη : 6 ≤ η) {k : ℕ} (hk : 2 ≤ k) :
    6 ≤ betaSeq η k := by
  have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4_gt1 : 1 < Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hlog_k2_gt1 : 1 < Real.log ((k : ℝ) ^ 2) :=
    hlog4_gt1.trans_le (Real.log_le_log (by norm_num) hk2_ge4)
  have hll_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) := Real.log_pos hlog_k2_gt1
  have hlog_lt_k2 : Real.log ((k : ℝ) ^ 2) < (k : ℝ) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
  have hll_lt_k2 : Real.log (Real.log ((k : ℝ) ^ 2)) < (k : ℝ) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.log ((k : ℝ) ^ 2))]
  have h6 : (6 : ℝ) ≤ η * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) := by
    rw [le_div_iff₀ hll_pos]
    nlinarith
  rw [betaSeq_def]
  exact Nat.le_floor h6

private lemma not_countable_Ici_six : ¬ (Set.Ici (6 : ℝ)).Countable := by
  intro hcount
  let U : Set ℝ := (fun t : ℝ ↦ t - 6) '' Set.Ici (6 : ℝ)
  have hU_count : U.Countable := hcount.image _
  have huniv_sub : (Set.univ : Set ℝ) ⊆ U ∪ Neg.neg '' U := by
    intro x _
    rcases le_or_gt 0 x with hx | hx
    · exact Or.inl ⟨x + 6, Set.mem_Ici.mpr (by linarith), by ring⟩
    · exact Or.inr ⟨-x, ⟨-x + 6, Set.mem_Ici.mpr (by linarith), by ring⟩, neg_neg x⟩
  have huniv_count : (Set.univ : Set ℝ).Countable :=
    (hU_count.union (hU_count.image _)).mono huniv_sub
  have hdim0 : dimH (Set.univ : Set ℝ) = 0 := huniv_count.dimH_zero
  rw [Real.dimH_univ] at hdim0
  exact one_ne_zero hdim0

/-- Counterexample showing that when $m = 2$ ($\theta = 1/\sqrt{2}$) and $M = 6 > 2m + 1$, the
inclusion $f(E_M(\eta)) \subseteq E_M$ fails even when $\beta_k(\eta) \ge M$ for all $k \ge 2$:
there exist $\eta > 0$ (with $\beta_k(\eta) \ge 6$ for all $k \ge 2$) and $x \in E_6(\eta)$ such
that $f(x) = 1/2 \in \mathbb{Q}$ and hence $f(x) \notin E_6$. -/
theorem counterexample_collapseMap_not_mem_exceptionalBounded :
    ∃ η : ℝ, 0 < η ∧ (∀ k, 2 ≤ k → 6 ≤ betaSeq η k) ∧
      ∃ x ∈ exceptionalMaxGrowthBounded 2 6 η,
        collapseMap 2 x = 1 / 2 ∧ collapseMap 2 x ∉ exceptionalBounded 2 6 := by
  obtain ⟨hzIco, hzNotΩ, hz_bd⟩ := counterexample_rational_infinite_theta_expansion
  set z : ℝ := 1 / 2
  have hm2 : 1 ≤ 2 := by norm_num
  have hfin_z : ∀ n, 1 ≤ n → digit 2 n z ≠ ⊤ := fun n hn ↦
    lt_top_iff_ne_top.mp ((hz_bd n hn).2.trans_lt (ENat.natCast_lt_top 4))
  obtain ⟨hγ_2, hz_eq⟩ := eq_infThetaEval_of_digit_ne_top hm2 hzIco.1 hzIco.2 hfin_z
  set γ : ℕ → ℕ := fun j ↦ (digit 2 (j + 1) z).toNat
  let Φ : ℝ → ℝ := fun η ↦ infThetaEval 2 (insertSquareSeq (betaSeq η) γ)
  have hσ_2 : ∀ {η : ℝ}, 6 ≤ η → ∀ i, 2 ≤ insertSquareSeq (betaSeq η) γ i := fun hη ↦
    le_insertSquareSeq (fun k hk ↦ (by norm_num : 2 ≤ 6).trans (betaSeq_ge_six_of_ge hη hk)) hγ_2
  have hΦ_inj : Set.InjOn Φ (Set.Ici (6 : ℝ)) := by
    intro η₁ hη₁ η₂ hη₂ hΦ_eq
    by_contra hne
    have hseq_eq : insertSquareSeq (betaSeq η₁) γ = insertSquareSeq (betaSeq η₂) γ :=
      infThetaEval_injective hm2 (hσ_2 hη₁) (hσ_2 hη₂) hΦ_eq
    have hbeta_eq : ∀ k, 2 ≤ k → betaSeq η₁ k = betaSeq η₂ k := by
      intro k hk
      have h1 := congr_fun hseq_eq (k ^ 2 - 1)
      rwa [insertSquareSeq_square_sub_one _ _ hk, insertSquareSeq_square_sub_one _ _ hk] at h1
    have hstrict : ∀ {a b : ℝ}, 0 < a → a < b → ∃ k, 2 ≤ k ∧ betaSeq a k < betaSeq b k := by
      intro a b ha hab
      have hev := (tendsto_betaSeq_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop 2)
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      let k := max 2 K
      have hk2 : 2 ≤ k := le_max_left 2 K
      have hbk : 2 ≤ betaSeq (b - a) k := hK k (le_max_right 2 K)
      have hk2_ge4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith
      have hlog4_gt1 : 1 < Real.log (4 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      have hll_pos : 0 < Real.log (Real.log ((k : ℝ) ^ 2)) :=
        Real.log_pos (hlog4_gt1.trans_le (Real.log_le_log (by norm_num) hk2_ge4))
      set L : ℝ := (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2))
      have hL_pos : 0 < L := by positivity
      have hfl_diff : (2 : ℝ) ≤ b * L - a * L := by
        rw [← sub_mul]
        rw [betaSeq_def, show (b - a) * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) =
          (b - a) * L by ring] at hbk
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hbk
      have ha_le : (betaSeq a k : ℝ) ≤ a * L := by
        rw [betaSeq_def, show a * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) =
          a * L by ring]
        exact Nat.floor_le (by positivity)
      have hb_ge : ((betaSeq a k + 1 : ℕ) : ℝ) ≤ b * L := by
        push_cast
        linarith
      have hle_b : betaSeq a k + 1 ≤ betaSeq b k := by
        rw [betaSeq_def b k, show b * (k : ℝ) ^ 2 / Real.log (Real.log ((k : ℝ) ^ 2)) =
          b * L by ring]
        exact Nat.le_floor hb_ge
      exact ⟨k, hk2, by omega⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk2, hlt_k⟩ := hstrict (lt_of_lt_of_le (by norm_num) hη₁) hlt
      exact hlt_k.ne (hbeta_eq k hk2)
    · obtain ⟨k, hk2, hlt_k⟩ := hstrict (lt_of_lt_of_le (by norm_num) hη₂) hgt
      exact hlt_k.ne (hbeta_eq k hk2).symm
  have hrat_count := countable_inter_preimage_rat hΦ_inj
  have hex_η : ∃ η ∈ Set.Ici (6 : ℝ), Φ η ∉ Set.range ((↑) : ℚ → ℝ) := by
    by_contra hall
    push Not at hall
    have hsub_rat : Set.Ici (6 : ℝ) ⊆ Set.Ici (6 : ℝ) ∩ Φ ⁻¹' Set.range ((↑) : ℚ → ℝ) :=
      fun η hη ↦ ⟨hη, hall η hη⟩
    exact not_countable_Ici_six (hrat_count.mono hsub_rat)
  obtain ⟨η, hη6, hΦ_irr_set⟩ := hex_η
  have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) hη6
  have hirr : Irrational (Φ η) := fun h ↦ hΦ_irr_set h
  have hIoo : Φ η ∈ Set.Ioo 0 (theta 2) := infThetaEval_mem_Ioo hm2 (hσ_2 hη6)
  have hxΩ : Φ η ∈ omegaSet 2 := mem_omegaSet_iff.mpr ⟨hIoo.1.le, hIoo.2, hirr⟩
  have hx_mem : Φ η ∈ exceptionalMaxGrowthBounded 2 6 η := by
    refine mem_exceptionalMaxGrowthBoundedFrom_iff.mpr ⟨hxΩ, ?_, ?_⟩
    · intro k hk2
      have hk4 : 4 ≤ k * k := by nlinarith [hk2]
      have hk_sq : k ^ 2 = k * k := sq k
      have hk_eq : k ^ 2 = (k ^ 2 - 1) + 1 := by omega
      simp only [Φ, hk2, ↓reduceIte]
      rw [hk_eq, digit_infThetaEval hm2 (hσ_2 hη6) (k ^ 2 - 1),
        insertSquareSeq_square_sub_one _ _ hk2]
    · intro i hi hnonsq
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have hr_nonsq : ¬ isSquareIdx r := fun ⟨k, hk2, hk⟩ ↦ hnonsq k hk2 hk.symm
      let j : ℕ := Nat.count (fun s ↦ ¬ isSquareIdx s) r
      have hj_eq : nthNonSquare j = r := nthNonSquare_count hr_nonsq
      dsimp only [Φ]
      rw [digit_infThetaEval hm2 (hσ_2 hη6) r, ← hj_eq, insertSquareSeq_nthNonSquare]
      have hbd_j := hz_bd (j + 1) (by omega)
      rw [← ENat.natCast_toNat (hfin_z (j + 1) (by omega))] at hbd_j
      exact ⟨hbd_j.1, hbd_j.2.trans (by norm_num)⟩
  have hcol : collapseMap 2 (Φ η) = 1 / 2 := by
    rw [collapseMap_eq_infThetaEval hm2 (hσ_2 hη6)]
    simp only [insertSquareSeq_nthNonSquare]
    exact hz_eq.symm
  have hnot_EM : collapseMap 2 (Φ η) ∉ exceptionalBounded 2 6 := by
    rw [hcol]
    intro hmem
    exact hzNotΩ (mem_exceptionalBounded_iff.mp hmem).1
  exact ⟨η, hη_pos, fun k hk ↦ betaSeq_ge_six_of_ge hη6 hk, Φ η, hx_mem, hcol, hnot_EM⟩

end Papers.arxiv_2309_12662
