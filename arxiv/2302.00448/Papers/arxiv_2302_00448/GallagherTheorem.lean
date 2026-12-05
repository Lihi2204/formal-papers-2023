module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Nash, "A formalisation of
   Gallagher's ergodic theorem", arXiv:2302.00448 (v1), https://arxiv.org/abs/2302.00448v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2302_00448.BasicConcepts
public import Papers.arxiv_2302_00448.CircleErgodicity
public import Papers.arxiv_2302_00448.DensityAndCassels

import Mathlib.Data.Nat.PrimeFin

/-!
# Points of Approximate Order and Gallagher's Ergodic Theorem

Formalizes Sections 6 and 7.1 (and the real-line and circle statements from Section 1) of
Oliver Nash, *"A formalisation of Gallagher's ergodic theorem"* (`arXiv:2302.00448v1`,
`paper.tex`), including the Figure 2 arc decomposition and volume
formulas for points of approximate order, the four algebraic-metric
interaction lemmas, and the prime-adic tripartite proof of Gallagher's
dichotomy on the circle and the real line.

## Main declarations

- `Papers.arxiv_2302_00448.approxAddOrderOf_def`,
  `Papers.arxiv_2302_00448.mem_approxAddOrderOf_iff`,
  `Papers.arxiv_2302_00448.addWellApproximable_def`: definitional characterizations of
  $\mathbb{AO}(A, n, \delta)$ and $\mathbb{WA}(A, \delta)$.
- `Papers.arxiv_2302_00448.card_filter_coprime_eq_totient`,
  `Papers.arxiv_2302_00448.addCircle_approxAddOrderOf_eq_biUnion`,
  `Papers.arxiv_2302_00448.unitAddCircle_approxAddOrderOf_eq_biUnion`,
  `Papers.arxiv_2302_00448.pairwise_disjoint_ball_addOrderOf_eq`,
  `Papers.arxiv_2302_00448.addCircle_volume_approxAddOrderOf_le`,
  `Papers.arxiv_2302_00448.unitAddCircle_volume_approxAddOrderOf_le`,
  `Papers.arxiv_2302_00448.addCircle_volume_approxAddOrderOf_eq`,
  `Papers.arxiv_2302_00448.unitAddCircle_approxAddOrderOf_five_benchmark`: union decomposition of
  $\mathbb{AO}(\Circ, n, \delta)$ into $\varphi(n)$ open balls centered at $[mT/n]$ with
  $\gcd(m, n) = 1$, pairwise disjointness and exact arc-sum volume for $\delta \le T/(2n)$,
  general volume upper bound, and the Figure 2 benchmark $n = 5$, $\delta = 1/100$.
- `Papers.arxiv_2302_00448.nsmul_image_approxAddOrderOf_subset_of_coprime`,
  `Papers.arxiv_2302_00448.nsmul_image_approxAddOrderOf_subset`,
  `Papers.arxiv_2302_00448.vadd_approxAddOrderOf_subset_of_coprime`,
  `Papers.arxiv_2302_00448.vadd_approxAddOrderOf_eq_of_sq_dvd`,
  `Papers.arxiv_2302_00448.vadd_approxAddOrderOf_eq_of_radical_mul_dvd`: the four interaction
  properties of $\mathbb{AO}(A, n, \delta)$ (, parts (i)–(iv)) and the
  radical refinement noted on lines 765–767.
- `Papers.arxiv_2302_00448.gallagherPieceA`,
  `Papers.arxiv_2302_00448.gallagherPieceA_def`,
  `Papers.arxiv_2302_00448.gallagherPieceB`,
  `Papers.arxiv_2302_00448.gallagherPieceB_def`,
  `Papers.arxiv_2302_00448.gallagherPieceC`,
  `Papers.arxiv_2302_00448.gallagherPieceC_def`,
  `Papers.arxiv_2302_00448.addWellApproximable_eq_union_gallagherPieces`,
  `Papers.arxiv_2302_00448.gallagherPieceA_ae_empty_or_univ`,
  `Papers.arxiv_2302_00448.gallagherPieceB_ae_empty_or_univ`,
  `Papers.arxiv_2302_00448.gallagherPieceC_vadd_eq`: the tripartite decomposition
  $W = A_p \cup B_p \cup C_p$ and invariance claims.
- `Papers.arxiv_2302_00448.addCircle_addWellApproximable_ae_empty_or_univ`,
  `Papers.arxiv_2302_00448.unitAddCircle_addWellApproximable_ae_empty_or_univ`,
  `Papers.arxiv_2302_00448.gallagher_reals_decaying`,
  `Papers.arxiv_2302_00448.gallagher_reals_ae_empty_or_univ_decaying`: Gallagher's ergodic
  theorem on `AddCircle T`, on `UnitAddCircle`, and on `ℝ` for
  sequences $\delta_n \to 0$.
- `Papers.arxiv_2302_00448.wellApproximableSet_max_zero`,
  `Papers.arxiv_2302_00448.addWellApproximable_max_zero`: invariance under replacing
  $\delta_n$ with $\max(\delta_n, 0)$ (Section 7.1, lines 864–865).

## Source correspondence

- Section 6.1 (, , ,
  , lines 707–788): `approxAddOrderOf_def`, `mem_approxAddOrderOf_iff`,
  `card_filter_coprime_eq_totient`, `addCircle_approxAddOrderOf_eq_biUnion`,
  `unitAddCircle_approxAddOrderOf_eq_biUnion`, `pairwise_disjoint_ball_addOrderOf_eq`,
  `addCircle_volume_approxAddOrderOf_le`, `unitAddCircle_volume_approxAddOrderOf_le`,
  `addCircle_volume_approxAddOrderOf_eq`, `unitAddCircle_approxAddOrderOf_five_benchmark`,
  `nsmul_image_approxAddOrderOf_subset_of_coprime`, `nsmul_image_approxAddOrderOf_subset`,
  `vadd_approxAddOrderOf_subset_of_coprime`, `vadd_approxAddOrderOf_eq_of_sq_dvd`,
  `vadd_approxAddOrderOf_eq_of_radical_mul_dvd`, `addWellApproximable_def`.
- Section 6.2 & Section 1 (, ,
  , , , ,
  , , lines 126–163, 789–859):
  `gallagherPieceA`, `gallagherPieceA_def`, `gallagherPieceB`, `gallagherPieceB_def`,
  `gallagherPieceC`, `gallagherPieceC_def`, `addWellApproximable_eq_union_gallagherPieces`,
  `gallagherPieceA_ae_empty_or_univ`, `gallagherPieceB_ae_empty_or_univ`, `gallagherPieceC_vadd_eq`,
  `addCircle_addWellApproximable_ae_empty_or_univ`,
  `unitAddCircle_addWellApproximable_ae_empty_or_univ`, `gallagher_reals_decaying`,
  `gallagher_reals_ae_empty_or_univ_decaying`.
- Section 7.1 (lines 861–869): `wellApproximableSet_max_zero`, `addWellApproximable_max_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-- Definitional unfolding of `approxAddOrderOf A n δ` as the open $\delta$-thickening of the set
of elements of exact additive order `n`. -/
theorem approxAddOrderOf_def (A : Type*) [SeminormedAddGroup A] (n : ℕ) (δ : ℝ) :
    approxAddOrderOf A n δ = Metric.thickening δ {y : A | addOrderOf y = n} :=
  rfl

/-- Pointwise membership in `approxAddOrderOf A n δ`. -/
@[local simp, local grind =]
theorem mem_approxAddOrderOf_iff {A : Type*} [SeminormedAddGroup A] {n : ℕ} {δ : ℝ} {x : A} :
    x ∈ approxAddOrderOf A n δ ↔ ∃ y : A, addOrderOf y = n ∧ x ∈ Metric.ball y δ :=
  mem_approx_add_orderOf_iff

/-- Euler's totient $\varphi(n)$ counts the residues $0 \le m < n$ coprime to $n$. -/
theorem card_filter_coprime_eq_totient (n : ℕ) :
    ((Finset.range n).filter (fun m ↦ m.Coprime n)).card = Nat.totient n := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext m
  simp only [Finset.mem_filter, Nat.coprime_comm]

/-- For $n > 0$ and $T > 0$, $\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta)$ is the union of the
$\varphi(n)$ open balls of radius $\delta$ centered at $[mT/n]$ with $0 \le m < n$ and
$\gcd(m, n) = 1$. -/
theorem addCircle_approxAddOrderOf_eq_biUnion {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) :
    approxAddOrderOf (AddCircle T) n δ =
      ⋃ m ∈ (Finset.range n).filter (fun m ↦ m.Coprime n),
        Metric.ball (((m : ℝ) / n * T : ℝ) : AddCircle T) δ := by
  ext x
  simp only [mem_approxAddOrderOf_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range,
    exists_prop]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨m, hm, hgcd, rfl⟩ := (AddCircle.addOrderOf_eq_pos_iff hn).mp hy
    exact ⟨m, ⟨hm, hgcd⟩, hxy⟩
  · rintro ⟨m, ⟨_, hcop⟩, hxy⟩
    exact ⟨(((m : ℝ) / n * T : ℝ) : AddCircle T),
      AddCircle.addOrderOf_div_of_gcd_eq_one hn hcop, hxy⟩

/-- Unit-circle specialization of `addCircle_approxAddOrderOf_eq_biUnion`:
$\mathbb{AO}(\mathbb{S}, n, \delta)$ as a union of $\varphi(n)$ open balls centered at $[m/n]$. -/
theorem unitAddCircle_approxAddOrderOf_eq_biUnion {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    approxAddOrderOf UnitAddCircle n δ =
      ⋃ m ∈ (Finset.range n).filter (fun m ↦ m.Coprime n),
        Metric.ball (((m : ℝ) / n : ℝ) : UnitAddCircle) δ := by
  simpa only [mul_one] using addCircle_approxAddOrderOf_eq_biUnion (T := 1) hn δ

/-- Disjointness threshold for approximate-order balls on `AddCircle T`: distinct points of exact
additive order $n > 0$ lie at distance at least $T / n$, so their open balls of radius
$\delta \le T / (2n)$ are pairwise disjoint. -/
theorem pairwise_disjoint_ball_addOrderOf_eq {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ≤ T / (2 * n)) :
    Set.Pairwise {y : AddCircle T | addOrderOf y = n}
      (fun y₁ y₂ ↦ Disjoint (Metric.ball y₁ δ) (Metric.ball y₂ δ)) := by
  intro y₁ hy₁ y₂ hy₂ hne
  have hy₁' : n • y₁ = 0 := by rw [← hy₁]; exact addOrderOf_nsmul_eq_zero y₁
  have hy₂' : n • y₂ = 0 := by rw [← hy₂]; exact addOrderOf_nsmul_eq_zero y₂
  have hsub : n • (y₁ - y₂) = 0 := by rw [nsmul_sub, hy₁', hy₂', sub_zero]
  have hfin : IsOfFinAddOrder (y₁ - y₂) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hsub⟩
  have hord_le : (addOrderOf (y₁ - y₂) : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn (addOrderOf_dvd_of_nsmul_eq_zero hsub)
  have hT_le : T ≤ (n : ℝ) * dist y₁ y₂ := by
    have hle := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfin (sub_ne_zero.mpr hne)
    rw [nsmul_eq_mul, ← dist_eq_norm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hord_le dist_nonneg)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_mul : δ * (2 * (n : ℝ)) ≤ T :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hδ
  have hmul : (n : ℝ) * (δ + δ) ≤ (n : ℝ) * dist y₁ y₂ := by
    calc
      (n : ℝ) * (δ + δ) = δ * (2 * (n : ℝ)) := by ring
      _ ≤ T := hδ_mul
      _ ≤ (n : ℝ) * dist y₁ y₂ := hT_le
  exact Metric.ball_disjoint_ball (le_of_mul_le_mul_left hmul hnR)

private lemma addCircle_volume_ball {T : ℝ} [Fact (0 < T)] (y : AddCircle T) (δ : ℝ) :
    volume (Metric.ball y δ) = ENNReal.ofReal (min T (2 * δ)) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, addCircle_volume_closedBall]

private lemma addCircle_div_injOn_range (T : ℝ) [Fact (0 < T)] {n : ℕ} (hn : 0 < n) :
    Set.InjOn (fun m : ℕ ↦ (((m : ℝ) / n * T : ℝ) : AddCircle T)) (Finset.range n) := by
  intro m₁ hm₁ m₂ hm₂ heq
  have hT : 0 < T := Fact.out
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem (m : ℕ) (hm : m ∈ Finset.range n) :
      (m : ℝ) / n * T ∈ Set.Ico (0 : ℝ) (0 + T) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add]
    exact (mul_lt_iff_lt_one_left hT).mpr ((div_lt_one hnR).mpr
      (Nat.cast_lt.mpr (Finset.mem_range.mp hm)))
  have hreal : (m₁ : ℝ) / n * T = (m₂ : ℝ) / n * T :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem m₁ hm₁) (hmem m₂ hm₂)).mp heq
  have hcast : (m₁ : ℝ) = (m₂ : ℝ) :=
    (div_left_inj₀ hnR.ne').mp (mul_right_cancel₀ hT.ne' hreal)
  exact Nat.cast_injective hcast

/-- Upper bound on the Haar measure of $\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta)$ for
$n > 0$ and $\delta \ge 0$: $\mu(\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta)) \le
2\varphi(n)\delta$. -/
theorem addCircle_volume_approxAddOrderOf_le {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (approxAddOrderOf (AddCircle T) n δ) ≤ ENNReal.ofReal (Nat.totient n * (2 * δ)) := by
  let s : Finset ℕ := (Finset.range n).filter (fun m ↦ m.Coprime n)
  rw [addCircle_approxAddOrderOf_eq_biUnion hn δ]
  calc
    volume (⋃ m ∈ s, Metric.ball (((m : ℝ) / n * T : ℝ) : AddCircle T) δ)
        ≤ ∑ m ∈ s, volume (Metric.ball (((m : ℝ) / n * T : ℝ) : AddCircle T) δ) :=
          measure_biUnion_finset_le s _
    _ ≤ ∑ _m ∈ s, ENNReal.ofReal (2 * δ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [addCircle_volume_ball]
          exact ENNReal.ofReal_le_ofReal (min_le_right T (2 * δ))
    _ = ENNReal.ofReal (Nat.totient n * (2 * δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_coprime_eq_totient,
            ENNReal.ofReal_mul' (by positivity : 0 ≤ 2 * δ), ENNReal.ofReal_natCast]

/-- Unit-circle specialization of `addCircle_volume_approxAddOrderOf_le`:
$\mu(\mathbb{AO}(\mathbb{S}, n, \delta)) \le 2\varphi(n)\delta$. -/
theorem unitAddCircle_volume_approxAddOrderOf_le {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (approxAddOrderOf UnitAddCircle n δ) ≤ ENNReal.ofReal (Nat.totient n * (2 * δ)) :=
  addCircle_volume_approxAddOrderOf_le (T := 1) hn hδ

/-- Exact Haar measure of $\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta)$ in the disjoint arc
regime $0 \le \delta \le T / (2n)$:
$\mu(\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta)) = 2\varphi(n)\delta$. -/
theorem addCircle_volume_approxAddOrderOf_eq {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ T / (2 * n)) :
    volume (approxAddOrderOf (AddCircle T) n δ) = ENNReal.ofReal (Nat.totient n * (2 * δ)) := by
  let s : Finset ℕ := (Finset.range n).filter (fun m ↦ m.Coprime n)
  let c : ℕ → AddCircle T := fun m ↦ (((m : ℝ) / n * T : ℝ) : AddCircle T)
  have hdisj : (s : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.ball (c m) δ) := by
    intro m₁ hm₁ m₂ hm₂ hm
    have hm₁' := Finset.mem_filter.mp hm₁
    have hm₂' := Finset.mem_filter.mp hm₂
    have hc_ne : c m₁ ≠ c m₂ := fun heq ↦
      hm (addCircle_div_injOn_range T hn hm₁'.1 hm₂'.1 heq)
    exact pairwise_disjoint_ball_addOrderOf_eq hn hδ₁
      (AddCircle.addOrderOf_div_of_gcd_eq_one hn hm₁'.2)
      (AddCircle.addOrderOf_div_of_gcd_eq_one hn hm₂'.2) hc_ne
  have h2δ_le : 2 * δ ≤ T := by
    have hδ_mul : δ * (2 * (n : ℝ)) ≤ T :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hδ₁
    have h1 : (n : ℝ) * (2 * δ) ≤ T := by
      calc
        (n : ℝ) * (2 * δ) = δ * (2 * (n : ℝ)) := by ring
        _ ≤ T := hδ_mul
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (le_mul_of_one_le_left (by positivity) hn1).trans h1
  rw [addCircle_approxAddOrderOf_eq_biUnion hn δ]
  change volume (⋃ m ∈ s, Metric.ball (c m) δ) = ENNReal.ofReal (Nat.totient n * (2 * δ))
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
  calc
    ∑ m ∈ s, volume (Metric.ball (c m) δ)
        = ∑ _m ∈ s, ENNReal.ofReal (2 * δ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [addCircle_volume_ball, min_eq_right h2δ_le]
    _ = ENNReal.ofReal (Nat.totient n * (2 * δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_filter_coprime_eq_totient,
            ENNReal.ofReal_mul' (by positivity : 0 ≤ 2 * δ), ENNReal.ofReal_natCast]

/-- Explicit arc-union decomposition, pairwise disjointness, and total Haar measure
$\varphi(5) \cdot (2 / 100) = 2 / 25$ for $n = 5$ and $\delta = 1/100$ on $\mathbb{S}$. -/
theorem unitAddCircle_approxAddOrderOf_five_benchmark :
    approxAddOrderOf UnitAddCircle 5 (1 / 100) =
        Metric.ball ((1 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
          Metric.ball ((2 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
          Metric.ball ((3 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
          Metric.ball ((4 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∧
      [ Metric.ball ((1 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((2 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((3 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((4 / 5 : ℝ) : UnitAddCircle) (1 / 100) ].Pairwise Disjoint ∧
      volume (approxAddOrderOf UnitAddCircle 5 (1 / 100)) = ENNReal.ofReal (2 / 25) := by
  have hunion : approxAddOrderOf UnitAddCircle 5 (1 / 100) =
      Metric.ball ((1 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
        Metric.ball ((2 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
        Metric.ball ((3 / 5 : ℝ) : UnitAddCircle) (1 / 100) ∪
        Metric.ball ((4 / 5 : ℝ) : UnitAddCircle) (1 / 100) := by
    rw [unitAddCircle_approxAddOrderOf_eq_biUnion (by decide : 0 < 5)]
    have hfilt : (Finset.range 5).filter (fun m ↦ m.Coprime 5) = {1, 2, 3, 4} := by decide
    rw [hfilt]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop,
      Set.mem_union]
    constructor
    · rintro ⟨m, rfl | rfl | rfl | rfl, hm⟩ <;> norm_num at hm <;> tauto
    · rintro (((hx | hx) | hx) | hx)
      · exact ⟨1, Or.inl rfl, by norm_num; exact hx⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by norm_num; exact hx⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), by norm_num; exact hx⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), by norm_num; exact hx⟩
  have hdisj (i j : ℕ)
      (h : i < 5 ∧ j < 5 ∧ i.Coprime 5 ∧ j.Coprime 5 ∧ i ≠ j := by decide) :
      Disjoint (Metric.ball (((i : ℝ) / 5 : ℝ) : UnitAddCircle) (1 / 100))
        (Metric.ball (((j : ℝ) / 5 : ℝ) : UnitAddCircle) (1 / 100)) := by
    have hc_ne : (((i : ℝ) / 5 : ℝ) : UnitAddCircle) ≠ (((j : ℝ) / 5 : ℝ) : UnitAddCircle) := by
      intro heq
      refine h.2.2.2.2 (addCircle_div_injOn_range 1 (by decide : 0 < 5)
        (Finset.mem_range.mpr h.1) (Finset.mem_range.mpr h.2.1) ?_)
      simpa only [Nat.cast_ofNat, mul_one] using heq
    have ho (k : ℕ) (hk : k.Coprime 5) :
        addOrderOf (((k : ℝ) / 5 : ℝ) : UnitAddCircle) = 5 := by
      simpa only [Nat.cast_ofNat, mul_one] using
        AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := k) (n := 5) (by decide) hk
    exact pairwise_disjoint_ball_addOrderOf_eq (T := 1) (n := 5) (by decide) (by norm_num)
      (ho i h.2.2.1) (ho j h.2.2.2.1) hc_ne
  have hpair :
      [ Metric.ball ((1 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((2 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((3 / 5 : ℝ) : UnitAddCircle) (1 / 100),
        Metric.ball ((4 / 5 : ℝ) : UnitAddCircle) (1 / 100) ].Pairwise Disjoint := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨by simpa using hdisj 1 2, by simpa using hdisj 1 3, by simpa using hdisj 1 4⟩,
      ⟨by simpa using hdisj 2 3, by simpa using hdisj 2 4⟩, by simpa using hdisj 3 4⟩
  have hvol : volume (approxAddOrderOf UnitAddCircle 5 (1 / 100)) = ENNReal.ofReal (2 / 25) := by
    rw [addCircle_volume_approxAddOrderOf_eq (T := 1) (n := 5) (by decide) (by norm_num)
      (by norm_num)]
    have htot : Nat.totient 5 = 4 := by decide
    rw [htot]
    norm_num
  exact ⟨hunion, hpair, hvol⟩

/-- Definitional unfolding of `addWellApproximable A δ` as the bounded `limsup` over `0 < n`
of `approxAddOrderOf A n (δ n)`. -/
theorem addWellApproximable_def (A : Type*) [SeminormedAddGroup A] (δ : ℕ → ℝ) :
    addWellApproximable A δ =
      Filter.blimsup (fun n ↦ approxAddOrderOf A n (δ n)) Filter.atTop (fun n ↦ 0 < n) :=
  rfl

/-- If $m > 0$ and $\gcd(m, n) = 1$, then
$m \cdot \mathbb{AO}(A, n, \delta) \subseteq \mathbb{AO}(A, n, m\delta)$. -/
theorem nsmul_image_approxAddOrderOf_subset_of_coprime {A : Type*} [SeminormedAddCommGroup A]
    {m n : ℕ} (δ : ℝ) (hm : 0 < m) (hmn : n.Coprime m) :
    (fun y : A ↦ m • y) '' approxAddOrderOf A n δ ⊆ approxAddOrderOf A n (m * δ) := by
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_approxAddOrderOf_iff.mp hx
  refine mem_approxAddOrderOf_iff.mpr ⟨m • y, ?_, ?_⟩
  · rw [← hy] at hmn ⊢
    exact hmn.addOrderOf_nsmul
  · convert nsmul_mem_ball hm hxy using 1
    simp only [nsmul_eq_mul]

/-- For $m > 0$, $m \cdot \mathbb{AO}(A, nm, \delta) \subseteq \mathbb{AO}(A, n, m\delta)$. -/
theorem nsmul_image_approxAddOrderOf_subset {A : Type*} [SeminormedAddCommGroup A]
    {m : ℕ} (δ : ℝ) (n : ℕ) (hm : 0 < m) :
    (fun y : A ↦ m • y) '' approxAddOrderOf A (n * m) δ ⊆ approxAddOrderOf A n (m * δ) := by
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_approxAddOrderOf_iff.mp hx
  refine mem_approxAddOrderOf_iff.mpr ⟨m • y, ?_, ?_⟩
  · rw [addOrderOf_nsmul' y hm.ne', hy, Nat.gcd_mul_left_left, n.mul_div_cancel hm]
  · convert nsmul_mem_ball hm hxy using 1
    simp only [nsmul_eq_mul]

/-- If $o(a)$ and $n$ are coprime, then
$a + \mathbb{AO}(A, n, \delta) \subseteq \mathbb{AO}(A, o(a)n, \delta)$. -/
theorem vadd_approxAddOrderOf_subset_of_coprime {A : Type*} [SeminormedAddCommGroup A]
    {a : A} {n : ℕ} (δ : ℝ) (han : (addOrderOf a).Coprime n) :
    a +ᵥ approxAddOrderOf A n δ ⊆ approxAddOrderOf A (addOrderOf a * n) δ := by
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_approxAddOrderOf_iff.mp hx
  refine mem_approxAddOrderOf_iff.mpr ⟨a + y, ?_, ?_⟩
  · rw [← hy] at han ⊢
    exact (AddCommute.all a y).addOrderOf_add_eq_mul_addOrderOf_of_coprime han
  · simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub] using hxy

/-- Radical invariance of approximate-order sets: if $n > 0$ and
$\mathrm{rad}(o(a)) \cdot o(a) \mid n$, then
$a + \mathbb{AO}(A, n, \delta) = \mathbb{AO}(A, n, \delta)$. -/
theorem vadd_approxAddOrderOf_eq_of_radical_mul_dvd {A : Type*} [SeminormedAddCommGroup A]
    {a : A} {n : ℕ} (δ : ℝ) (hn : 0 < n)
    (han : (∏ p ∈ (addOrderOf a).primeFactors, p) * addOrderOf a ∣ n) :
    a +ᵥ approxAddOrderOf A n δ = approxAddOrderOf A n δ := by
  have ha_ne : addOrderOf a ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_dvd_iff] at han
    omega
  have hshift : ∀ {y : A}, addOrderOf y = n → addOrderOf (a + y) = n := by
    intro y hy
    rw [← hy] at han hn ⊢
    refine (AddCommute.all a y).addOrderOf_add_eq_right_of_forall_prime_mul_dvd
      (addOrderOf_pos_iff.mp hn) fun p hp hpa ↦ ?_
    have hmem : p ∈ (addOrderOf a).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_ne⟩
    exact dvd_trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem _ hmem) (addOrderOf a)) han
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_approxAddOrderOf_iff,
    Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨a + y, hshift hy, ?_⟩
    convert hxy using 2
    abel
  · rintro ⟨y, hy, hxy⟩
    refine ⟨-a + y, ?_, ?_⟩
    · have hneg : addOrderOf (-a) = addOrderOf a := addOrderOf_neg a
      have han' : (∏ p ∈ (addOrderOf (-a)).primeFactors, p) * addOrderOf (-a) ∣ n := by
        simpa [hneg] using han
      have ha_ne' : addOrderOf (-a) ≠ 0 := by simpa [hneg] using ha_ne
      rw [← hy] at han' hn ⊢
      refine (AddCommute.all (-a) y).addOrderOf_add_eq_right_of_forall_prime_mul_dvd
        (addOrderOf_pos_iff.mp hn) fun p hp hpa ↦ ?_
      have hmem : p ∈ (addOrderOf (-a)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_ne'⟩
      exact dvd_trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem _ hmem) (addOrderOf (-a))) han'
    · convert hxy using 2
      abel

/-- Square-divisibility invariance of approximate-order sets: if $n > 0$ and
$o(a)^2 \mid n$, then $a + \mathbb{AO}(A, n, \delta) = \mathbb{AO}(A, n, \delta)$. -/
theorem vadd_approxAddOrderOf_eq_of_sq_dvd {A : Type*} [SeminormedAddCommGroup A]
    {a : A} {n : ℕ} (δ : ℝ) (hn : 0 < n) (han : addOrderOf a ^ 2 ∣ n) :
    a +ᵥ approxAddOrderOf A n δ = approxAddOrderOf A n δ := by
  refine vadd_approxAddOrderOf_eq_of_radical_mul_dvd δ hn (dvd_trans ?_ han)
  rw [sq]
  exact mul_dvd_mul_right (Nat.prod_primeFactors_dvd (addOrderOf a)) (addOrderOf a)

/-- The non-divisible slice
$A_p = \limsup_{n > 0,\, p \nmid n} \mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta_n)$
on `AddCircle T`. -/
noncomputable def gallagherPieceA (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) : Set (AddCircle T) :=
  Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
    (fun n ↦ 0 < n ∧ ¬ p ∣ n)

/-- The exact-divisibility slice $B_p = \limsup_{n > 0,\, p \parallel n}
\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta_n)$ on `AddCircle T`. -/
noncomputable def gallagherPieceB (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) : Set (AddCircle T) :=
  Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
    (fun n ↦ 0 < n ∧ p ∣ n ∧ ¬ p * p ∣ n)

/-- The square-divisible slice $C_p = \limsup_{n > 0,\, p^2 \mid n}
\mathbb{AO}(\mathbb{R}/T\mathbb{Z}, n, \delta_n)$ on `AddCircle T`. -/
noncomputable def gallagherPieceC (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) : Set (AddCircle T) :=
  Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
    (fun n ↦ 0 < n ∧ p ^ 2 ∣ n)

/-- Definitional unfolding of `gallagherPieceA T δ p`. -/
theorem gallagherPieceA_def (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) :
    gallagherPieceA T δ p =
      Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
        (fun n ↦ 0 < n ∧ ¬ p ∣ n) := by
  rw [gallagherPieceA]

/-- Definitional unfolding of `gallagherPieceB T δ p`. -/
theorem gallagherPieceB_def (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) :
    gallagherPieceB T δ p =
      Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
        (fun n ↦ 0 < n ∧ p ∣ n ∧ ¬ p * p ∣ n) := by
  rw [gallagherPieceB]

/-- Definitional unfolding of `gallagherPieceC T δ p`. -/
theorem gallagherPieceC_def (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) :
    gallagherPieceC T δ p =
      Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (δ n)) Filter.atTop
        (fun n ↦ 0 < n ∧ p ^ 2 ∣ n) := by
  rw [gallagherPieceC]

/-- Partition identity on `AddCircle T`:
$\mathbb{WA}(\mathbb{R}/T\mathbb{Z}, \delta) = A_p \cup B_p \cup C_p$. -/
theorem addWellApproximable_eq_union_gallagherPieces (T : ℝ) (δ : ℕ → ℝ) (p : ℕ) :
    addWellApproximable (AddCircle T) δ =
      gallagherPieceA T δ p ∪ gallagherPieceB T δ p ∪ gallagherPieceC T δ p := by
  simp only [addWellApproximable_def, gallagherPieceA_def, gallagherPieceB_def,
    gallagherPieceC_def, ← blimsup_or_eq_union, ← and_or_left, sq]
  congr 1
  ext n
  tauto

/-- For prime $p$, $T > 0$, and $\delta_n \to 0$, $p \cdot A_p \le_{\mathrm{a.e.}} A_p$, hence
$A_p =_{\mathrm{a.e.}} \emptyset$ or $A_p =_{\mathrm{a.e.}} \mathbb{R}/T\mathbb{Z}$. -/
theorem gallagherPieceA_ae_empty_or_univ {T : ℝ} [Fact (0 < T)] {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) {p : ℕ} (hp : p.Prime) :
    gallagherPieceA T δ p =ᵐ[volume] (∅ : Set (AddCircle T)) ∨
      gallagherPieceA T δ p =ᵐ[volume] Set.univ := by
  let f : AddCircle T → AddCircle T := fun y ↦ p • y
  have hmeas : MeasurableSet (gallagherPieceA T δ p) :=
    MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have himg : f '' gallagherPieceA T δ p ⊆
      Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (p * δ n)) atTop
        (fun n ↦ 0 < n ∧ ¬ p ∣ n) := by
    refine (sSupHom.setImage f).apply_blimsup_le.trans (mono_blimsup fun n hn ↦ ?_)
    have hcop : n.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hn.2)
    exact nsmul_image_approxAddOrderOf_subset_of_coprime (δ n) hp.pos hcop
  refine ergodic_ae_empty_or_univ_of_image_ae_le (addCircle_ergodic_nsmul hp.two_le) hmeas ?_
  refine himg.eventuallySubset.congr EventuallyEqSet.rfl ?_
  exact cassels_blimsup_thickening_mul_ae_eq volume (fun n ↦ 0 < n ∧ ¬ p ∣ n)
    (fun n ↦ {y : AddCircle T | addOrderOf y = n}) (Nat.cast_pos.mpr hp.pos) δ hδ

/-- For prime $p$, $T > 0$, $u_p = [T / p]$, and $\delta_n \to 0$,
$(p \cdot B_p + u_p) \le_{\mathrm{a.e.}} B_p$, hence $B_p =_{\mathrm{a.e.}} \emptyset$ or
$B_p =_{\mathrm{a.e.}} \mathbb{R}/T\mathbb{Z}$. -/
theorem gallagherPieceB_ae_empty_or_univ {T : ℝ} [Fact (0 < T)] {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) {p : ℕ} (hp : p.Prime) :
    gallagherPieceB T δ p =ᵐ[volume] (∅ : Set (AddCircle T)) ∨
      gallagherPieceB T δ p =ᵐ[volume] Set.univ := by
  let u : AddCircle T := ↑((1 : ℝ) / (p : ℝ) * T)
  have hu_ord : addOrderOf u = p := by
    simpa [u] using AddCircle.addOrderOf_div_of_gcd_eq_one
      (p := T) (m := 1) hp.pos (Nat.gcd_one_left p)
  let f : AddCircle T → AddCircle T := fun y ↦ p • y + u
  have hmeas : MeasurableSet (gallagherPieceB T δ p) :=
    MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet
  have himg : f '' gallagherPieceB T δ p ⊆
      Filter.blimsup (fun n ↦ approxAddOrderOf (AddCircle T) n (p * δ n)) atTop
        (fun n ↦ 0 < n ∧ p ∣ n ∧ ¬ p * p ∣ n) := by
    refine (sSupHom.setImage f).apply_blimsup_le.trans (mono_blimsup ?_)
    rintro n ⟨_, hdiv, hndiv⟩
    have hcop : (addOrderOf u).Coprime (n / p) := by
      obtain ⟨q, rfl⟩ := hdiv
      rw [hu_ord, hp.coprime_iff_not_dvd, Nat.mul_div_cancel_left _ hp.pos]
      exact fun contra ↦ hndiv (mul_dvd_mul_left p contra)
    have hdiv_eq : n / p * p = n := Nat.div_mul_cancel hdiv
    have hf : f = (fun y : AddCircle T ↦ u + y) ∘ (fun y : AddCircle T ↦ p • y) := by
      ext y
      simp [f, add_comm]
    simp_rw [Function.comp_apply, sSupHom.setImage_toFun]
    rw [hf, Set.image_comp]
    have hstep1 : (fun y : AddCircle T ↦ p • y) '' approxAddOrderOf (AddCircle T) n (δ n) ⊆
        approxAddOrderOf (AddCircle T) (n / p) (p * δ n) := by
      simpa only [hdiv_eq] using
        nsmul_image_approxAddOrderOf_subset (A := AddCircle T) (δ n) (n / p) hp.pos
    have hstep2 : (fun y : AddCircle T ↦ u + y) ''
        approxAddOrderOf (AddCircle T) (n / p) (p * δ n) ⊆
        approxAddOrderOf (AddCircle T) n (p * δ n) := by
      rintro - ⟨y, hy, rfl⟩
      have hv := vadd_approxAddOrderOf_subset_of_coprime (A := AddCircle T) (p * δ n) hcop
      rw [hu_ord, mul_comm p, hdiv_eq] at hv
      exact hv (Set.vadd_mem_vadd_set hy)
    exact (Set.image_mono hstep1).trans hstep2
  refine ergodic_ae_empty_or_univ_of_image_ae_le
    (addCircle_ergodic_nsmul_add u hp.two_le) hmeas ?_
  refine himg.eventuallySubset.congr EventuallyEqSet.rfl ?_
  exact cassels_blimsup_thickening_mul_ae_eq volume (fun n ↦ 0 < n ∧ p ∣ n ∧ ¬ p * p ∣ n)
    (fun n ↦ {y : AddCircle T | addOrderOf y = n}) (Nat.cast_pos.mpr hp.pos) δ hδ

/-- For prime $p$, $T > 0$, and $u_p = [T / p]$, $u_p + C_p = C_p$. -/
theorem gallagherPieceC_vadd_eq {T : ℝ} [Fact (0 < T)] (δ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    ((↑((1 : ℝ) / (p : ℝ) * T) : AddCircle T) +ᵥ gallagherPieceC T δ p) =
      gallagherPieceC T δ p := by
  let u : AddCircle T := ↑((1 : ℝ) / (p : ℝ) * T)
  have hu_ord : addOrderOf u = p := by
    simpa [u] using AddCircle.addOrderOf_div_of_gcd_eq_one
      (p := T) (m := 1) hp.pos (Nat.gcd_one_left p)
  let e : Set (AddCircle T) ≃o Set (AddCircle T) :=
    (AddAction.toPerm u : Equiv.Perm (AddCircle T)).toOrderIsoSet
  change e (gallagherPieceC T δ p) = gallagherPieceC T δ p
  rw [gallagherPieceC_def, OrderIso.apply_blimsup e]
  refine blimsup_congr (Eventually.of_forall fun n hn ↦ ?_)
  have hdvd : addOrderOf u ^ 2 ∣ n := by
    rw [hu_ord]
    exact hn.2
  exact vadd_approxAddOrderOf_eq_of_sq_dvd (δ n) hn.1 hdvd

/-- **Gallagher's ergodic theorem** on `AddCircle T` (`T > 0`): if $\delta_n \to 0$ as
$n \to \infty$, then $\mathbb{WA}(\mathbb{R}/T\mathbb{Z}, \delta)$ is almost equal to either
$\emptyset$ or $\mathbb{R}/T\mathbb{Z}$. -/
theorem addCircle_addWellApproximable_ae_empty_or_univ {T : ℝ} [Fact (0 < T)]
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    addWellApproximable (AddCircle T) δ =ᵐ[volume] (∅ : Set (AddCircle T)) ∨
      addWellApproximable (AddCircle T) δ =ᵐ[volume] Set.univ := by
  let : SemilatticeSup Nat.Primes := Nat.Subtype.semilatticeSup _
  set μ : Measure (AddCircle T) := volume
  set W := addWellApproximable (AddCircle T) δ
  have hW_meas : MeasurableSet W := measurableSet_addWellApproximable δ
  by_cases! +distrib hAB :
      ∀ p : Nat.Primes,
        gallagherPieceA T δ p =ᵐ[μ] ∅ ∧ gallagherPieceB T δ p =ᵐ[μ] ∅
  · let u : Nat.Primes → AddCircle T := fun p ↦ ↑((1 : ℝ) / ((p : ℕ) : ℝ) * T)
    have hu₀ : ∀ p : Nat.Primes, addOrderOf (u p) = (p : ℕ) := fun ⟨p, hp⟩ ↦ by
      simpa [u] using AddCircle.addOrderOf_div_of_gcd_eq_one
        (p := T) (m := 1) hp.pos (Nat.gcd_one_left p)
    have hu_lim : Tendsto (addOrderOf ∘ u) atTop atTop := by
      have hfn : addOrderOf ∘ u = ((↑) : Nat.Primes → ℕ) := funext hu₀
      rw [hfn]
      have hmono : Monotone ((↑) : Nat.Primes → ℕ) := fun _ _ hpq ↦ hpq
      refine hmono.tendsto_atTop_atTop fun n ↦ ?_
      obtain ⟨p, hnp, hp⟩ := n.exists_infinite_primes
      exact ⟨⟨p, hp⟩, hnp⟩
    have hWC : ∀ p : Nat.Primes, W =ᵐ[μ] gallagherPieceC T δ p := fun p ↦ by
      rw [show W = gallagherPieceA T δ p ∪ gallagherPieceB T δ p ∪ gallagherPieceC T δ p from
        addWellApproximable_eq_union_gallagherPieces T δ p]
      exact union_ae_eq_right_of_ae_eq_empty
        ((union_ae_eq_right_of_ae_eq_empty (hAB p).1).trans (hAB p).2)
    have hinv : ∀ p : Nat.Primes, (u p +ᵥ W : Set (AddCircle T)) =ᵐ[μ] W := fun p ↦ by
      have hqmp : QuasiMeasurePreserving (-u p +ᵥ ·) μ μ :=
        (measurePreserving_vadd _ μ).quasiMeasurePreserving
      exact (hqmp.vadd_ae_eq_of_ae_eq (u p) (hWC p)).trans
        (by rw [gallagherPieceC_vadd_eq δ p.property]; exact (hWC p).symm)
    exact addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self
      hW_meas.nullMeasurableSet hinv hu_lim
  · right
    obtain ⟨p, hp⟩ := hAB
    change addWellApproximable (AddCircle T) δ =ᵐ[μ] Set.univ
    rw [addWellApproximable_eq_union_gallagherPieces T δ p]
    cases hp with
    | inl hA =>
      rcases gallagherPieceA_ae_empty_or_univ (T := T) hδ p.property with h0 | huniv
      · exact False.elim (hA h0)
      · simp only [μ, huniv, union_ae_eq_univ_of_ae_eq_univ_left]
    | inr hB =>
      rcases gallagherPieceB_ae_empty_or_univ (T := T) hδ p.property with h0 | huniv
      · exact False.elim (hB h0)
      · simp only [μ, huniv, union_ae_eq_univ_of_ae_eq_univ_left,
          union_ae_eq_univ_of_ae_eq_univ_right]

/-- Pointwise almost-everywhere form of Gallagher's ergodic theorem on $\mathbb{S}$: for
$\delta_n \to 0$, almost every point $x \in \mathbb{S}$ fails to be $\delta$-well-approximable,
or almost every point $x \in \mathbb{S}$ is $\delta$-well-approximable. -/
theorem unitAddCircle_addWellApproximable_ae_empty_or_univ
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    (∀ᵐ x : UnitAddCircle, x ∉ addWellApproximable UnitAddCircle δ) ∨
      ∀ᵐ x : UnitAddCircle, x ∈ addWellApproximable UnitAddCircle δ := by
  rw [← Filter.eventuallyEqSet_empty]
  exact (addCircle_addWellApproximable_ae_empty_or_univ (T := 1) δ hδ).imp_right
    fun h ↦ Filter.eventuallyEqSet_univ.mp h

/-- **Gallagher's ergodic theorem on $\mathbb{R}$** for decaying radii: for any sequence
$\delta_n \to 0$, the well-approximable set $W(\delta) = \{x \in \mathbb{R} \mid \exists q \in
\mathbb{Q},\ |x - q| < \delta_{\mathrm{denom}(q)}\ \text{i.o.}\}$ satisfies
$W(\delta) =_{\mathrm{a.e.}} \emptyset$ or $W(\delta) =_{\mathrm{a.e.}} \mathbb{R}$. -/
theorem gallagher_reals_decaying (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    wellApproximableSet δ =ᵐ[volume] (∅ : Set ℝ) ∨
      wellApproximableSet δ =ᵐ[volume] (Set.univ : Set ℝ) := by
  rcases addCircle_addWellApproximable_ae_empty_or_univ (T := 1) δ hδ with h0 | huniv
  · exact Or.inl ((addWellApproximable_ae_empty_iff_real δ).mp h0)
  · exact Or.inr ((addWellApproximable_ae_univ_iff_real δ).mp huniv)

/-- Pointwise almost-everywhere form of Gallagher's theorem on $\mathbb{R}$ for $\delta_n \to 0$. -/
theorem gallagher_reals_ae_empty_or_univ_decaying (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    (∀ᵐ x : ℝ, x ∉ wellApproximableSet δ) ∨
      ∀ᵐ x : ℝ, x ∈ wellApproximableSet δ := by
  rw [← Filter.eventuallyEqSet_empty]
  exact (gallagher_reals_decaying δ hδ).imp_right fun h ↦ Filter.eventuallyEqSet_univ.mp h

/-- Replacing $\delta_n$ with $\max(\delta_n, 0)$ leaves `wellApproximableSet` unchanged. -/
theorem wellApproximableSet_max_zero (δ : ℕ → ℝ) :
    wellApproximableSet (fun n ↦ max (δ n) 0) = wellApproximableSet δ := by
  ext x
  simp only [mem_wellApproximableSet_iff_frequently, lt_sup_iff]
  refine frequently_congr (Eventually.of_forall fun n ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨q, hden, hlt | hneg⟩
    · exact ⟨q, hden, hlt⟩
    · exact False.elim ((abs_nonneg _).not_gt hneg)
  · rintro ⟨q, hden, hlt⟩
    exact ⟨q, hden, Or.inl hlt⟩

/-- Replacing $\delta_n$ with $\max(\delta_n, 0)$ leaves `addWellApproximable A δ` unchanged
in any seminormed additive group `A`. -/
theorem addWellApproximable_max_zero (A : Type*) [SeminormedAddGroup A] (δ : ℕ → ℝ) :
    addWellApproximable A (fun n ↦ max (δ n) 0) = addWellApproximable A δ := by
  simp only [addWellApproximable_def, approxAddOrderOf_def]
  refine blimsup_congr (Eventually.of_forall fun n _ ↦ ?_)
  ext x
  simp only [Metric.mem_thickening_iff, lt_sup_iff]
  constructor
  · rintro ⟨y, hy, hlt | hneg⟩
    · exact ⟨y, hy, hlt⟩
    · exact False.elim (dist_nonneg.not_gt hneg)
  · rintro ⟨y, hy, hlt⟩
    exact ⟨y, hy, Or.inl hlt⟩

end Papers.arxiv_2302_00448
