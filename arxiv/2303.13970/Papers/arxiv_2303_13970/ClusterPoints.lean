module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Nesar Hossain, "Rough ideal
   convergence of double sequences in intuitionistic fuzzy normed spaces", arXiv:2303.13970
   (v1), https://arxiv.org/abs/2303.13970v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13970.Defs

/-!
# Rough Ideal Cluster Points and Rough Ideal Limit Sets in IFNS

This module formalizes Theorems 3.7 through 3.13 of Mondal and Hossain (`arXiv:2303.13970v1`) on
ordinary and rough $\mathcal{I}_2$-cluster sets and rough $\mathcal{I}_2$-limit sets in an
intuitionistic fuzzy normed space $(X, \mu, \nu, \star, \circ)$:

1. **Theorem 3.7** (`theorem37_idealClusterSet_eq_singleton`): if a double sequence
   $\mathcal{I}_2$-converges to $L$ for a proper ideal $\mathcal{I}_2$, then its
   $\mathcal{I}_2$-cluster set is $\{L\}$.
2. **Theorem 3.8** (`theorem38_isClosed_roughIdealClusterSet`): for every $r \ge 0$, the rough
   $\mathcal{I}_2$-cluster set $\Gamma_{(x_{mn})}^r(\mathcal{I}_2^{(\mu,\nu)})$ is closed in the
   intuitionistic fuzzy norm topology.
3. **Theorem 3.9** (`theorem39_counterexample_oscillating`, `theorem39_converse_repair`,
   `theorem39_forward_singleton_repair`): explicit counterexample showing that a rough
   $\mathcal{I}_2$-cluster point need not lie inside the open $r$-ball around an arbitrary
   $\mathcal{I}_2$-cluster point, together with the converse inclusion established by the paper's
   proof and the relaxed $(r + \varepsilon)$-ball bound when the sequence $\mathcal{I}_2$-converges.
4. **Theorem 3.10** (`theorem310_counterexample`, `theorem310_iInter_subset_roughIdealClusterSet`,
   `theorem310_eq_of_idealTendsto`): explicit counterexample showing that for every $r > 0$ and
   $\lambda \in (0, 1)$ the rough $\mathcal{I}_2$-cluster set need not equal the union of closed
   $\lambda$-balls, together with the intersection-over-$\lambda$ lower bound and exact
   characterization under $\mathcal{I}_2$-convergence.
5. **Theorem 3.11** (`theorem311_part1_repair`, `theorem311_part1_of_pos`,
   `theorem311_part2_counterexample`, `theorem311_part2_first_inclusion`,
   `theorem311_part2_second_eq`): exact radius-$r$ inclusion of Theorem 3.11(1) for $r > 0$ (and
   radius $r + \varepsilon$ for $r \ge 0$), counterexample for fixed $\lambda \in (0, 1)$ in
   Theorem 3.11(2), sharp intersection inclusion over $\varepsilon > 0$ and $\lambda \in (0, 1)$,
   and the unconditional second set equality of Theorem 3.11(2).
6. **Theorem 3.12** (`theorem312_counterexample`, `theorem312_repair`): counterexample for fixed
   $\lambda \in (0, 1)$ and sharp characterization of the rough $\mathcal{I}_2$-limit set of an
   $\mathcal{I}_2$-convergent double sequence as the intersection over all $\varepsilon > 0$ and
   $\lambda \in (0, 1)$ of closed balls of radius $r + \varepsilon$.
7. **Theorem 3.13** (`theorem313_roughIdealClusterSet_eq_roughIdealLimitSet`): for any proper
   ideal $\mathcal{I}_2$, any $r \ge 0$, and any $\mathcal{I}_2$-convergent double sequence, the
   rough $\mathcal{I}_2$-cluster set coincides with the rough $\mathcal{I}_2$-limit set.

## Main declarations

- `Papers.arxiv_2303_13970.theorem37_idealClusterSet_eq_singleton`
- `Papers.arxiv_2303_13970.theorem38_isClosed_roughIdealClusterSet`
- `Papers.arxiv_2303_13970.theorem39_counterexample_oscillating`
- `Papers.arxiv_2303_13970.theorem39_converse_repair`
- `Papers.arxiv_2303_13970.theorem39_forward_singleton_repair`
- `Papers.arxiv_2303_13970.theorem310_counterexample`
- `Papers.arxiv_2303_13970.theorem310_iInter_subset_roughIdealClusterSet`
- `Papers.arxiv_2303_13970.theorem310_eq_of_idealTendsto`
- `Papers.arxiv_2303_13970.theorem311_part1_repair`
- `Papers.arxiv_2303_13970.theorem311_part1_of_pos`
- `Papers.arxiv_2303_13970.theorem311_part2_counterexample`
- `Papers.arxiv_2303_13970.theorem311_part2_first_inclusion`
- `Papers.arxiv_2303_13970.theorem311_part2_second_eq`
- `Papers.arxiv_2303_13970.theorem312_counterexample`
- `Papers.arxiv_2303_13970.theorem312_repair`
- `Papers.arxiv_2303_13970.theorem313_roughIdealClusterSet_eq_roughIdealLimitSet`

## Source correspondence

From `main.tex` (`arXiv:2303.13970v1`):

- Section 3, Theorem 3.7: `theorem37_idealClusterSet_eq_singleton`.
- Section 3, Theorem 3.8 (unlabelled theorem following ):
  `theorem38_isClosed_roughIdealClusterSet`.
- Section 3, Theorem 3.9: `theorem39_counterexample_oscillating`,
  `theorem39_converse_repair`, `theorem39_forward_singleton_repair`.
- Section 3, Theorem 3.10: `theorem310_counterexample`,
  `theorem310_iInter_subset_roughIdealClusterSet`, `theorem310_eq_of_idealTendsto`.
- Section 3, Theorem 3.11: `theorem311_part1_repair`,
  `theorem311_part1_of_pos`, `theorem311_part2_counterexample`,
  `theorem311_part2_first_inclusion`, `theorem311_part2_second_eq`.
- Section 3, Theorem 3.12: `theorem312_counterexample`, `theorem312_repair`.
- Section 3, Theorem 3.13 (unlabelled theorem following ):
  `theorem313_roughIdealClusterSet_eq_roughIdealLimitSet`.

## Formalization Notes

See `README.md#formalization-notes` for counterexamples and sharp repairs to Theorems 3.9,
3.10, 3.11(2), and 3.12 as stated in `arXiv:2303.13970v1`.
-/

public section

namespace Papers.arxiv_2303_13970

open PaperLib PaperLib.ProbabilisticNorm Order.Ideal Filter Topology

/-! ### Private Helpers for Standard Real IFNS Counterexamples -/

section CounterexampleHelpers

private lemma zero_mem_idealClusterSet_cofinal_real (x : ℕ → ℕ → ℝ)
    (hx : ∀ M N : ℕ, ∃ m n : ℕ, M ≤ m ∧ N ≤ n ∧ x m n = 0) :
    (0 : ℝ) ∈ idealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
      (normProbNorm ℝ) (normFuzzyNonmem ℝ) x := by
  rw [mem_idealClusterSet_iff, ifnsIdealClusterPoint_iff]
  intro ε hε lam hlam hmem
  rw [Order.Ideal.mem_cofinal_iff] at hmem
  rcases hmem with ⟨⟨M, N⟩, hMN⟩
  rcases hx M N with ⟨m, n, hm, hn, hzero⟩
  refine hMN (m, n) ⟨hm, hn⟩ ?_
  simp only [Set.mem_ofPred_eq, hzero, sub_zero, normProbNorm_of_pos _ hε,
    normFuzzyNonmem_of_pos _ hε, norm_zero, add_zero, div_self hε.ne', zero_div]
  exact ⟨by linarith [hlam.1], hlam.1⟩

private lemma zero_mem_roughIdealLimitSet_cofinal_zero {r : ℝ} (hr : 0 ≤ r) :
    (0 : ℝ) ∈ roughIdealLimitSet (Order.Ideal.cofinal (ℕ × ℕ))
      (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_cofinal_iff, ifnsRoughTendsto_iff]
  intro ε hε lam hlam
  have hre : 0 < r + ε := by linarith
  refine ⟨0, fun m n _ _ ↦ ?_⟩
  simp only [sub_zero, normProbNorm_of_pos _ hre, normFuzzyNonmem_of_pos _ hre,
    norm_zero, add_zero, div_self hre.ne', zero_div]
  exact ⟨by linarith [hlam.1], hlam.1⟩

private lemma notMem_roughIdealLimitSet_cofinal_zero {y : ℝ} (hy : y ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    y ∉ roughIdealLimitSet (Order.Ideal.cofinal (ℕ × ℕ))
      (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_cofinal_iff, ifnsRoughTendsto_iff]
  intro hlim
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr1 : 0 < r + 1 := by linarith
  set denom : ℝ := 2 * (r + 1) + ‖y‖
  have hdenom : 0 < denom := by simp only [denom]; linarith
  set lam : ℝ := ‖y‖ / denom
  have hlam_pos : 0 < lam := div_pos hypos hdenom
  have hlam_lt : lam < 1 := (div_lt_one hdenom).mpr (by simp only [denom]; linarith)
  rcases hlim 1 zero_lt_one lam ⟨hlam_pos, hlam_lt⟩ with ⟨N, hN⟩
  have hlt := ((one_sub_lt_normProbNorm_iff hr1 hlam_lt).mp
    (hN N N le_rfl le_rfl).1)
  have h1lam : 1 - lam = 2 * (r + 1) / denom := by
    simp only [lam, denom]
    field_simp
    ring
  have hrad : lam * (r + 1) / (1 - lam) = ‖y‖ / 2 := by
    rw [h1lam]
    simp only [lam]
    field_simp
  rw [zero_sub, norm_neg, hrad] at hlt
  linarith

private lemma notMem_roughIdealClusterSet_cofinal_zero {y : ℝ} (hy : y ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    y ∉ roughIdealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
      (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  rw [mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff]
  intro hclust
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr1 : 0 < r + 1 := by linarith
  set denom : ℝ := 2 * (r + 1) + ‖y‖
  have hdenom : 0 < denom := by simp only [denom]; linarith
  set lam : ℝ := ‖y‖ / denom
  have hlam_pos : 0 < lam := div_pos hypos hdenom
  have hlam_lt : lam < 1 := (div_lt_one hdenom).mpr (by simp only [denom]; linarith)
  have hmem := hclust 1 zero_lt_one lam ⟨hlam_pos, hlam_lt⟩
  have hemp :
      {p : ℕ × ℕ | 1 - lam < normProbNorm ℝ ((0 : ℝ) - y) (r + 1) ∧
        normFuzzyNonmem ℝ ((0 : ℝ) - y) (r + 1) < lam} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and_or]
    left
    intro hlt
    have hnorm := (one_sub_lt_normProbNorm_iff hr1 hlam_lt).mp hlt
    have h1lam : 1 - lam = 2 * (r + 1) / denom := by
      simp only [lam, denom]
      field_simp
      ring
    have hrad : lam * (r + 1) / (1 - lam) = ‖y‖ / 2 := by
      rw [h1lam]
      simp only [lam]
      field_simp
    rw [zero_sub, norm_neg, hrad] at hnorm
    linarith
  rw [hemp] at hmem
  exact hmem (Order.Ideal.cofinal (ℕ × ℕ)).bot_mem

private lemma ratio_mul_mem_ifnsClosedBall_zero {r lam : ℝ} (hr : 0 < r)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (lam / (1 - lam)) * r ∈
      ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) 0 lam r := by
  have hy_pos : 0 < (lam / (1 - lam)) * r := mul_pos (div_pos hlam.1 (sub_pos.mpr hlam.2)) hr
  rw [mem_ifnsClosedBall_iff, sub_zero, one_sub_le_normProbNorm_iff hr hlam.2,
    normFuzzyNonmem_le_iff hr hlam.2, Real.norm_of_nonneg hy_pos.le]
  have hy_eq : (lam / (1 - lam)) * r = lam * r / (1 - lam) := by ring
  exact ⟨hy_eq.le, hy_eq.le⟩

private lemma idealClusterSet_cofinal_zero_eq :
    idealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
      (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) = {0} := by
  ext y
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy0 ↦ ?_⟩
  · by_contra hne
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hne
    set denom : ℝ := 2 + ‖y‖
    have hdenom : 0 < denom := by simp only [denom]; linarith
    set lam : ℝ := ‖y‖ / denom
    have hlam_pos : 0 < lam := div_pos hypos hdenom
    have hlam_lt : lam < 1 := (div_lt_one hdenom).mpr (by simp only [denom]; linarith)
    have hnotMem := (ifnsIdealClusterPoint_iff _ _ _ _ _).mp
      ((mem_idealClusterSet_iff _ _ _ _ _).mp hy) 1 zero_lt_one lam ⟨hlam_pos, hlam_lt⟩
    have hemp :
        {p : ℕ × ℕ | 1 - lam < normProbNorm ℝ ((0 : ℝ) - y) 1 ∧
          normFuzzyNonmem ℝ ((0 : ℝ) - y) 1 < lam} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and_or]
      left
      intro hlt
      have hnorm := (one_sub_lt_normProbNorm_iff zero_lt_one hlam_lt).mp hlt
      have h1lam : 1 - lam = 2 / denom := by
        simp only [lam, denom]
        field_simp
        ring
      have hrad : lam * 1 / (1 - lam) = ‖y‖ / 2 := by
        rw [h1lam]
        simp only [lam]
        field_simp
      rw [zero_sub, norm_neg, hrad] at hnorm
      linarith
    rw [hemp] at hnotMem
    exact hnotMem (Order.Ideal.cofinal (ℕ × ℕ)).bot_mem
  · rw [hy0]
    exact zero_mem_idealClusterSet_cofinal_real _ fun M N ↦ ⟨M, N, le_rfl, le_rfl, rfl⟩

end CounterexampleHelpers

/-! ### Theorem 3.7: Uniqueness of Cluster Point under Ideal Convergence -/

section MainTheorems

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- **Theorem 3.7** (`thm3.7` in `arXiv:2303.13970v1`): if a double sequence `x` in an
intuitionistic fuzzy normed space `(X, μ, ν, T, S)` is `I₂`-convergent to `L` with respect to a
proper ideal `I₂`, then its `I₂`-cluster set is the singleton `{L}`. -/
theorem theorem37_idealClusterSet_eq_singleton (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} (hI₂ : I₂.IsProper) {x : ℕ → ℕ → X} {L : X}
    (hx : IfnsIdealTendsto I₂ μ ν x L) :
    idealClusterSet I₂ μ ν x = {L} := by
  ext J
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hJ ↦ ?_, fun hJL ↦ ?_⟩
  · by_contra hne
    have hLJ : L - J ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rcases h.exists_mu_lt_one_of_ne_zero hLJ with ⟨t, ht, hmu_lt⟩
    have hmu_pos : 0 < μ (L - J) t := h.mu_pos (L - J) ht
    set lam : ℝ := 1 - μ (L - J) t
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
    have ht2 : 0 < t / 2 := half_pos ht
    let K₁ : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - L) (t / 2) ∧ ν (x p.1 p.2 - L) (t / 2) < s}
    let K₂ : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - J) (t / 2) ∧ ν (x p.1 p.2 - J) (t / 2) < s}
    have hK₁c : K₁ᶜ ∈ I₂ := by
      have hset :
          K₁ᶜ = {p : ℕ × ℕ | μ (x p.1 p.2 - L) (t / 2) ≤ 1 - s ∨
            s ≤ ν (x p.1 p.2 - L) (t / 2)} := by
        ext p
        simp only [K₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt]
      rw [hset]
      exact (ifnsIdealTendsto_iff I₂ μ ν x L).mp hx (t / 2) ht2 s hs
    have hK₂_notMem : K₂ ∉ I₂ :=
      (ifnsIdealClusterPoint_iff I₂ μ ν x J).mp
        ((mem_idealClusterSet_iff I₂ μ ν x J).mp hJ) (t / 2) ht2 s hs
    have hsub : K₂ ⊆ K₁ᶜ := by
      intro p hpK₂ hpK₁
      have h1 : 1 - s < μ (L - x p.1 p.2) (t / 2) := by
        rw [h.mu_sub_comm L (x p.1 p.2) ht2]
        exact hpK₁.1
      have h2 : 1 - s < μ (x p.1 p.2 - J) (t / 2) := hpK₂.1
      have htri_mu := (htri (L - x p.1 p.2) (x p.1 p.2 - J) ht2 ht2).1 h1 h2
      have hsum_x : L - x p.1 p.2 + (x p.1 p.2 - J) = L - J := sub_add_sub_cancel L _ J
      have hsum_t : t / 2 + t / 2 = t := add_halves t
      rw [hsum_x, hsum_t] at htri_mu
      have hlam_eq : 1 - lam = μ (L - J) t := by simp [lam]
      linarith
    exact hK₂_notMem (I₂.lower hsub hK₁c)
  · rw [hJL, ← roughIdealClusterSet_zero_eq I₂ μ ν x]
    apply roughIdealLimitSet_subset_roughIdealClusterSet hI₂ μ ν x 0
    rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_zero_iff]
    exact hx

/-! ### Theorem 3.8: Closedness of Rough Ideal Cluster Sets -/

/-- **Theorem 3.8** (`arXiv:2303.13970v1`): for every `r ≥ 0` (in particular `r > 0`), the rough
`I₂`-cluster set `roughIdealClusterSet I₂ μ ν x r` is closed in `ifnsTopology μ ν`. -/
theorem theorem38_isClosed_roughIdealClusterSet (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    @IsClosed X (ifnsTopology μ ν) (roughIdealClusterSet I₂ μ ν x r) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  rw [← isOpen_compl_iff, isOpen_ifnsTopology_iff h]
  intro y₀ hy₀
  rw [Set.mem_compl_iff, mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff] at hy₀
  push Not at hy₀
  rcases hy₀ with ⟨ε, hε, lam₀, hlam₀, hA⟩
  rcases h.triangle_lt hlam₀ with ⟨s, hs, htri⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ⟨ε / 2, hε2, s, hs, fun z hz ↦ ?_⟩
  rw [Set.mem_compl_iff, mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff]
  push Not
  refine ⟨ε / 2, hε2, s, hs, ?_⟩
  have hz_mem := (mem_ifnsBall_iff μ ν y₀ z s (ε / 2)).mp hz
  have hsub :
      {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - z) (r + ε / 2) ∧
        ν (x p.1 p.2 - z) (r + ε / 2) < s} ⊆
      {p : ℕ × ℕ | 1 - lam₀ < μ (x p.1 p.2 - y₀) (r + ε) ∧
        ν (x p.1 p.2 - y₀) (r + ε) < lam₀} := by
    intro p hp
    have hrε2 : 0 < r + ε / 2 := by linarith
    have htri_p := htri (x p.1 p.2 - z) (z - y₀) hrε2 hε2
    have hsum_x : x p.1 p.2 - z + (z - y₀) = x p.1 p.2 - y₀ := sub_add_sub_cancel _ z y₀
    have hsum_t : r + ε / 2 + ε / 2 = r + ε := by linarith
    rw [hsum_x, hsum_t] at htri_p
    exact ⟨htri_p.1 hp.1 hz_mem.1, htri_p.2 hp.2 hz_mem.2⟩
  exact I₂.lower hsub hA

/-! ### Theorem 3.9: Counterexamples and Sharp Repairs for Rough Cluster Points -/

/-- Counterexample to Theorem 3.9 (`thm3.9` in `arXiv:2303.13970v1`) for an oscillating double
sequence `x m n = (-1) ^ (m + n)` in `ℝ` with standard IFNS `(normProbNorm ℝ, normFuzzyNonmem ℝ)`
and cofinality ideal `I₂ = Order.Ideal.cofinal (ℕ × ℕ)`: `-1` is an `I₂`-cluster point and `1` is
a rough `I₂`-cluster point of roughness `r = 1`, yet at `lam = 1 / 2` we have
`normProbNorm ℝ (1 - (-1)) 1 = 1 / 3 < 1 - 1 / 2` and
`normFuzzyNonmem ℝ (1 - (-1)) 1 = 2 / 3 > 1 / 2`. -/
theorem theorem39_counterexample_oscillating :
    let I₂ : Order.Ideal (Set (ℕ × ℕ)) := Order.Ideal.cofinal (ℕ × ℕ)
    let x : ℕ → ℕ → ℝ := fun m n ↦ (-1 : ℝ) ^ (m + n)
    (-1 : ℝ) ∈ idealClusterSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x ∧
      (1 : ℝ) ∈ roughIdealClusterSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ (1 - (1 / 2 : ℝ) < normProbNorm ℝ ((1 : ℝ) - (-1 : ℝ)) 1 ∧
        normFuzzyNonmem ℝ ((1 : ℝ) - (-1 : ℝ)) 1 < (1 / 2 : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [mem_idealClusterSet_iff, ifnsIdealClusterPoint_iff]
    intro ε hε lam hlam hmem
    rw [Order.Ideal.mem_cofinal_iff] at hmem
    rcases hmem with ⟨⟨M, N⟩, hMN⟩
    by_cases hpar : Odd (M + N)
    · refine hMN (M, N) ⟨le_rfl, le_rfl⟩ ?_
      simp only [Set.mem_ofPred_eq, hpar.neg_one_pow, sub_self, normProbNorm_of_pos _ hε,
        normFuzzyNonmem_of_pos _ hε, norm_zero, add_zero, div_self hε.ne', zero_div]
      exact ⟨by linarith [hlam.1], hlam.1⟩
    · have hpar' : Odd (M + 1 + N) := by
        rw [Nat.not_odd_iff_even] at hpar
        simpa [Nat.add_right_comm] using hpar.add_one
      refine hMN (M + 1, N) ⟨Nat.le_succ M, le_rfl⟩ ?_
      simp only [Set.mem_ofPred_eq, hpar'.neg_one_pow, sub_self, normProbNorm_of_pos _ hε,
        normFuzzyNonmem_of_pos _ hε, norm_zero, add_zero, div_self hε.ne', zero_div]
      exact ⟨by linarith [hlam.1], hlam.1⟩
  · rw [mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff]
    intro ε hε lam hlam hmem
    rw [Order.Ideal.mem_cofinal_iff] at hmem
    rcases hmem with ⟨⟨M, N⟩, hMN⟩
    have hre : 0 < (1 : ℝ) + ε := by linarith
    by_cases hpar : Even (M + N)
    · refine hMN (M, N) ⟨le_rfl, le_rfl⟩ ?_
      simp only [Set.mem_ofPred_eq, hpar.neg_one_pow, sub_self, normProbNorm_of_pos _ hre,
        normFuzzyNonmem_of_pos _ hre, norm_zero, add_zero, div_self hre.ne', zero_div]
      exact ⟨by linarith [hlam.1], hlam.1⟩
    · have hpar' : Even (M + 1 + N) := by
        rw [Nat.not_even_iff_odd] at hpar
        simpa [Nat.add_right_comm] using hpar.add_one
      refine hMN (M + 1, N) ⟨Nat.le_succ M, le_rfl⟩ ?_
      simp only [Set.mem_ofPred_eq, hpar'.neg_one_pow, sub_self, normProbNorm_of_pos _ hre,
        normFuzzyNonmem_of_pos _ hre, norm_zero, add_zero, div_self hre.ne', zero_div]
      exact ⟨by linarith [hlam.1], hlam.1⟩
  · intro hbad
    have h1 := hbad.1
    rw [normProbNorm_of_pos _ zero_lt_one] at h1
    norm_num at h1

/-- Sharp converse repair of Theorem 3.9 (`thm3.9` in `arXiv:2303.13970v1`, matching the direction
actually proved in the paper's proof): if `r > 0`, `x₁ ∈ idealClusterSet I₂ μ ν x`, and
`x₂ ∈ ifnsClosedBall μ ν x₁ lam r` for every `lam ∈ (0, 1)`, then
`x₂ ∈ roughIdealClusterSet I₂ μ ν x r`. -/
theorem theorem39_converse_repair (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 < r) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ idealClusterSet I₂ μ ν x)
    (hx₂ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, x₂ ∈ ifnsClosedBall μ ν x₁ lam r) :
    x₂ ∈ roughIdealClusterSet I₂ μ ν x r := by
  rw [mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff]
  intro ε hε lam hlam hmem
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by linarith [hs.2]⟩
  have hball := (mem_ifnsClosedBall_iff μ ν x₁ x₂ (s / 2) r).mp (hx₂ (s / 2) hs2)
  have hmu_x₁x₂ : 1 - s < μ (x₁ - x₂) r := by
    rw [h.mu_sub_comm x₁ x₂ hr]
    linarith [hball.1, hs.1]
  have hnu_x₁x₂ : ν (x₁ - x₂) r < s := by
    rw [h.nu_sub_comm x₁ x₂ hr]
    linarith [hball.2, hs.1]
  have hnotMem := (ifnsIdealClusterPoint_iff I₂ μ ν x x₁).mp
    ((mem_idealClusterSet_iff I₂ μ ν x x₁).mp hx₁) ε hε s hs
  have hsub :
      {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - x₁) ε ∧ ν (x p.1 p.2 - x₁) ε < s} ⊆
      {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - x₂) (r + ε) ∧
        ν (x p.1 p.2 - x₂) (r + ε) < lam} := by
    intro p hp
    have htri_p := htri (x p.1 p.2 - x₁) (x₁ - x₂) hε hr
    have hsum_x : x p.1 p.2 - x₁ + (x₁ - x₂) = x p.1 p.2 - x₂ := sub_add_sub_cancel _ x₁ x₂
    have hsum_t : ε + r = r + ε := add_comm ε r
    rw [hsum_x, hsum_t] at htri_p
    exact ⟨htri_p.1 hp.1 hmu_x₁x₂, htri_p.2 hp.2 hnu_x₁x₂⟩
  exact hnotMem (I₂.lower hsub hmem)

/-- Sharp forward repair of Theorem 3.9 (`thm3.9` in `arXiv:2303.13970v1`) when `x` is
`I₂`-convergent to `x₁` (so `idealClusterSet I₂ μ ν x = {x₁}` by Theorem 3.7): for every `r ≥ 0`
and every `x₂ ∈ roughIdealClusterSet I₂ μ ν x r`, `x₂` belongs to `ifnsBall μ ν x₁ lam (r + ε)`
for every `ε > 0` and every `lam ∈ (0, 1)`. -/
theorem theorem39_forward_singleton_repair (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {x₁ x₂ : X}
    (hx : IfnsIdealTendsto I₂ μ ν x x₁)
    (hx₂ : x₂ ∈ roughIdealClusterSet I₂ μ ν x r) :
    ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, x₂ ∈ ifnsBall μ ν x₁ lam (r + ε) := by
  intro ε hε lam hlam
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hrε2 : 0 < r + ε / 2 := by linarith
  let A : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | μ (x p.1 p.2 - x₁) (ε / 2) ≤ 1 - s ∨ s ≤ ν (x p.1 p.2 - x₁) (ε / 2)}
  let B : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - x₂) (r + ε / 2) ∧
      ν (x p.1 p.2 - x₂) (r + ε / 2) < s}
  have hA : A ∈ I₂ := (ifnsIdealTendsto_iff I₂ μ ν x x₁).mp hx (ε / 2) hε2 s hs
  have hB : B ∉ I₂ :=
    (ifnsRoughIdealClusterPoint_iff I₂ μ ν x r x₂).mp
      ((mem_roughIdealClusterSet_iff I₂ μ ν x r x₂).mp hx₂) (ε / 2) hε2 s hs
  have hnot_sub : ¬ (B ⊆ A) := fun hsub ↦ hB (I₂.lower hsub hA)
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨p, hpB, hpA⟩
  have hp_lim : 1 - s < μ (x p.1 p.2 - x₁) (ε / 2) ∧ ν (x p.1 p.2 - x₁) (ε / 2) < s := by
    have hnot : ¬ (μ (x p.1 p.2 - x₁) (ε / 2) ≤ 1 - s ∨ s ≤ ν (x p.1 p.2 - x₁) (ε / 2)) := hpA
    push Not at hnot
    exact hnot
  have hmu_x₂x : 1 - s < μ (x₂ - x p.1 p.2) (r + ε / 2) := by
    rw [h.mu_sub_comm x₂ (x p.1 p.2) hrε2]
    exact hpB.1
  have hnu_x₂x : ν (x₂ - x p.1 p.2) (r + ε / 2) < s := by
    rw [h.nu_sub_comm x₂ (x p.1 p.2) hrε2]
    exact hpB.2
  have htri_p := htri (x₂ - x p.1 p.2) (x p.1 p.2 - x₁) hrε2 hε2
  have hsum_x : x₂ - x p.1 p.2 + (x p.1 p.2 - x₁) = x₂ - x₁ := sub_add_sub_cancel x₂ _ x₁
  have hsum_t : r + ε / 2 + ε / 2 = r + ε := by linarith
  rw [hsum_x, hsum_t] at htri_p
  rw [mem_ifnsBall_iff]
  exact ⟨htri_p.1 hmu_x₂x hp_lim.1, htri_p.2 hnu_x₂x hp_lim.2⟩

/-! ### Theorem 3.10: Union Representation of Rough Cluster Sets -/

/-- Counterexample to Theorem 3.10 (`thm3.10` in `arXiv:2303.13970v1`) for every `r > 0` and
`lam ∈ (0, 1)`: for the constant zero sequence `x m n = 0` in `ℝ` with standard IFNS
`(normProbNorm ℝ, normFuzzyNonmem ℝ)` and cofinality ideal `I₂ = Order.Ideal.cofinal (ℕ × ℕ)`, the
point `y = (lam / (1 - lam)) * r > 0` does not lie in the rough `I₂`-cluster set of roughness `r`,
whereas `y` lies in `ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) 0 lam r`. -/
theorem theorem310_counterexample :
    let I₂ : Order.Ideal (Set (ℕ × ℕ)) := Order.Ideal.cofinal (ℕ × ℕ)
    let x : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    ∀ r : ℝ, 0 < r → ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      roughIdealClusterSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r ≠
        ⋃ x₀ ∈ idealClusterSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x,
          ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) x₀ lam r := by
  dsimp only
  intro r hr lam hlam heq
  have hy_pos : 0 < (lam / (1 - lam)) * r := mul_pos (div_pos hlam.1 (sub_pos.mpr hlam.2)) hr
  have hy_not_lhs :
      (lam / (1 - lam)) * r ∉ roughIdealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
        (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r :=
    notMem_roughIdealClusterSet_cofinal_zero hy_pos.ne' hr.le
  have hy_rhs :
      (lam / (1 - lam)) * r ∈ ⋃ x₀ ∈ idealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
        (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
        ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) x₀ lam r :=
    Set.mem_iUnion₂.mpr ⟨0, zero_mem_idealClusterSet_cofinal_real _ fun M N ↦
        ⟨M, N, le_rfl, le_rfl, rfl⟩,
      ratio_mul_mem_ifnsClosedBall_zero hr hlam⟩
  rw [heq] at hy_not_lhs
  exact hy_not_lhs hy_rhs

/-- Sharp lower-bound repair of Theorem 3.10 (`thm3.10` in `arXiv:2303.13970v1`): for every
`r > 0`, the union over all `x₀ ∈ idealClusterSet I₂ μ ν x` of the intersections over all
`lam ∈ (0, 1)` of `ifnsClosedBall μ ν x₀ lam r` is contained in
`roughIdealClusterSet I₂ μ ν x r`. -/
theorem theorem310_iInter_subset_roughIdealClusterSet (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 < r) :
    (⋃ x₀ ∈ idealClusterSet I₂ μ ν x,
      ⋂ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsClosedBall μ ν x₀ lam r) ⊆
      roughIdealClusterSet I₂ μ ν x r := by
  intro y hy
  rw [Set.mem_iUnion₂] at hy
  rcases hy with ⟨x₀, hx₀, hy_inter⟩
  rw [Set.mem_iInter₂] at hy_inter
  exact theorem39_converse_repair h hr hx₀ hy_inter

/-- Sharp exact characterization of Theorem 3.10 (`thm3.10` in `arXiv:2303.13970v1`) when `x` is
`I₂`-convergent to `L` for a proper ideal `I₂`: for every `r ≥ 0`,
`roughIdealClusterSet I₂ μ ν x r` equals the intersection over all `ε > 0` and `lam ∈ (0, 1)` of
`ifnsClosedBall μ ν L lam (r + ε)`. -/
theorem theorem310_eq_of_idealTendsto (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} (hI₂ : I₂.IsProper) {x : ℕ → ℕ → X} {L : X}
    (hx : IfnsIdealTendsto I₂ μ ν x L) {r : ℝ} (hr : 0 ≤ r) :
    roughIdealClusterSet I₂ μ ν x r =
      ⋂ ε > 0, ⋂ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsClosedBall μ ν L lam (r + ε) := by
  ext y
  simp only [Set.mem_iInter]
  refine ⟨fun hy ε hε lam hlam ↦ ?_, fun hy ↦ ?_⟩
  · exact ifnsBall_subset_ifnsClosedBall μ ν L lam (r + ε)
      (theorem39_forward_singleton_repair h hr hx hy ε hε lam hlam)
  · rw [mem_roughIdealClusterSet_iff, ifnsRoughIdealClusterPoint_iff]
    intro ε hε lam hlam hmem
    rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    have hrε2 : 0 < r + ε / 2 := by linarith
    have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by linarith [hs.2]⟩
    have hball := (mem_ifnsClosedBall_iff μ ν L y (s / 2) (r + ε / 2)).mp
      (hy (ε / 2) hε2 (s / 2) hs2)
    have hmu_Ly : 1 - s < μ (L - y) (r + ε / 2) := by
      rw [h.mu_sub_comm L y hrε2]
      linarith [hball.1, hs.1]
    have hnu_Ly : ν (L - y) (r + ε / 2) < s := by
      rw [h.nu_sub_comm L y hrε2]
      linarith [hball.2, hs.1]
    let A : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | μ (x p.1 p.2 - L) (ε / 2) ≤ 1 - s ∨ s ≤ ν (x p.1 p.2 - L) (ε / 2)}
    have hA : A ∈ I₂ := (ifnsIdealTendsto_iff I₂ μ ν x L).mp hx (ε / 2) hε2 s hs
    have hsub :
        Aᶜ ⊆ {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - y) (r + ε) ∧
          ν (x p.1 p.2 - y) (r + ε) < lam} := by
      intro p hpA
      have hp : 1 - s < μ (x p.1 p.2 - L) (ε / 2) ∧ ν (x p.1 p.2 - L) (ε / 2) < s := by
        have hnot : ¬ (μ (x p.1 p.2 - L) (ε / 2) ≤ 1 - s ∨ s ≤ ν (x p.1 p.2 - L) (ε / 2)) := hpA
        push Not at hnot
        exact hnot
      have htri_p := htri (x p.1 p.2 - L) (L - y) hε2 hrε2
      have hsum_x : x p.1 p.2 - L + (L - y) = x p.1 p.2 - y := sub_add_sub_cancel _ L y
      have hsum_t : ε / 2 + (r + ε / 2) = r + ε := by linarith
      rw [hsum_x, hsum_t] at htri_p
      exact ⟨htri_p.1 hp.1 hmu_Ly, htri_p.2 hp.2 hnu_Ly⟩
    have hAc_mem : Aᶜ ∈ I₂ := I₂.lower hsub hmem
    have huniv : A ∪ Aᶜ = (⊤ : Set (ℕ × ℕ)) := Set.union_compl_self A
    exact hI₂.top_notMem (huniv ▸ I₂.sup_mem hA hAc_mem)

/-! ### Theorem 3.11: Inclusions and Intersections for Rough Limit Sets -/

/-- Sharp repair of Theorem 3.11(1) (`thm3.11` in `arXiv:2303.13970v1`) valid for every `r ≥ 0`:
if `x₀ ∈ idealClusterSet I₂ μ ν x`, then for every `ε > 0` and every `lam ∈ (0, 1)`,
`roughIdealLimitSet I₂ μ ν x r ⊆ ifnsClosedBall μ ν x₀ lam (r + ε)`. -/
theorem theorem311_part1_repair (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {x₀ : X}
    (hx₀ : x₀ ∈ idealClusterSet I₂ μ ν x) :
    ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      roughIdealLimitSet I₂ μ ν x r ⊆ ifnsClosedBall μ ν x₀ lam (r + ε) := by
  intro ε hε lam hlam γ hγ
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hrε2 : 0 < r + ε / 2 := by linarith
  let M₁ : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | 1 - s < μ (x p.1 p.2 - x₀) (ε / 2) ∧ ν (x p.1 p.2 - x₀) (ε / 2) < s}
  let M₂ : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | μ (x p.1 p.2 - γ) (r + ε / 2) ≤ 1 - s ∨
      s ≤ ν (x p.1 p.2 - γ) (r + ε / 2)}
  have hM₁ : M₁ ∉ I₂ :=
    (ifnsIdealClusterPoint_iff I₂ μ ν x x₀).mp
      ((mem_idealClusterSet_iff I₂ μ ν x x₀).mp hx₀) (ε / 2) hε2 s hs
  have hM₂ : M₂ ∈ I₂ :=
    (roughIfnsTendsto_iff I₂ μ ν x r γ).mp
      ((mem_roughIdealLimitSet_iff I₂ μ ν x r γ).mp hγ) (ε / 2) hε2 s hs
  have hnot_sub : ¬ (M₁ ⊆ M₂) := fun hsub ↦ hM₁ (I₂.lower hsub hM₂)
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨p, hp₁, hp₂⟩
  have hp_lim : 1 - s < μ (x p.1 p.2 - γ) (r + ε / 2) ∧ ν (x p.1 p.2 - γ) (r + ε / 2) < s := by
    have hnot : ¬ (μ (x p.1 p.2 - γ) (r + ε / 2) ≤ 1 - s ∨
      s ≤ ν (x p.1 p.2 - γ) (r + ε / 2)) := hp₂
    push Not at hnot
    exact hnot
  have hmu_γx : 1 - s < μ (γ - x p.1 p.2) (r + ε / 2) := by
    rw [h.mu_sub_comm γ (x p.1 p.2) hrε2]
    exact hp_lim.1
  have hnu_γx : ν (γ - x p.1 p.2) (r + ε / 2) < s := by
    rw [h.nu_sub_comm γ (x p.1 p.2) hrε2]
    exact hp_lim.2
  have htri_p := htri (γ - x p.1 p.2) (x p.1 p.2 - x₀) hrε2 hε2
  have hsum_x : γ - x p.1 p.2 + (x p.1 p.2 - x₀) = γ - x₀ := sub_add_sub_cancel γ _ x₀
  have hsum_t : r + ε / 2 + ε / 2 = r + ε := by linarith
  rw [hsum_x, hsum_t] at htri_p
  rw [mem_ifnsClosedBall_iff]
  exact ⟨(htri_p.1 hmu_γx hp₁.1).le, (htri_p.2 hnu_γx hp₁.2).le⟩

/-- Sharp positive-roughness version of Theorem 3.11(1) (`thm3.11` in `arXiv:2303.13970v1`):
when `r > 0`, continuity of `μ(γ - x₀, ·)` and `ν(γ - x₀, ·)` on `(0, ∞)` lets one pass to the
limit `ε → 0⁺` in `theorem311_part1_repair`, yielding
`roughIdealLimitSet I₂ μ ν x r ⊆ ifnsClosedBall μ ν x₀ lam r`. -/
theorem theorem311_part1_of_pos (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 < r) {x₀ : X}
    (hx₀ : x₀ ∈ idealClusterSet I₂ μ ν x) :
    ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      roughIdealLimitSet I₂ μ ν x r ⊆ ifnsClosedBall μ ν x₀ lam r := by
  intro lam hlam γ hγ
  have hrep := fun ε (hε : 0 < ε) ↦
    (mem_ifnsClosedBall_iff μ ν x₀ γ lam (r + ε)).mp
      (theorem311_part1_repair h hr.le hx₀ ε hε lam hlam hγ)
  have hcont_mu : ContinuousAt (fun ε : ℝ ↦ μ (γ - x₀) (r + ε)) 0 := by
    have h1 : ContinuousAt (μ (γ - x₀)) (r + 0) :=
      (h.mu_continuousOn (γ - x₀)).continuousAt (Ioi_mem_nhds (by simpa using hr))
    exact h1.comp (continuous_const.add continuous_id).continuousAt
  have hcont_nu : ContinuousAt (fun ε : ℝ ↦ ν (γ - x₀) (r + ε)) 0 := by
    have h1 : ContinuousAt (ν (γ - x₀)) (r + 0) :=
      (h.nu_continuousOn (γ - x₀)).continuousAt (Ioi_mem_nhds (by simpa using hr))
    exact h1.comp (continuous_const.add continuous_id).continuousAt
  have htend_mu : Tendsto (fun ε : ℝ ↦ μ (γ - x₀) (r + ε)) (𝓝[>] 0) (𝓝 (μ (γ - x₀) r)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont_mu.tendsto
  have htend_nu : Tendsto (fun ε : ℝ ↦ ν (γ - x₀) (r + ε)) (𝓝[>] 0) (𝓝 (ν (γ - x₀) r)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont_nu.tendsto
  have hev_mu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 - lam ≤ μ (γ - x₀) (r + ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ (hrep ε hε).1
  have hev_nu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ν (γ - x₀) (r + ε) ≤ lam :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ (hrep ε hε).2
  rw [mem_ifnsClosedBall_iff]
  exact ⟨ge_of_tendsto htend_mu hev_mu, le_of_tendsto htend_nu hev_nu⟩

/-- Counterexample to Theorem 3.11(2) (`thm3.11` in `arXiv:2303.13970v1`) for every `r > 0` and
`lam ∈ (0, 1)`: for the constant zero sequence `x m n = 0` in `ℝ` with
`(normProbNorm ℝ, normFuzzyNonmem ℝ)` and `I₂ = Order.Ideal.cofinal (ℕ × ℕ)`, the point
`y = (lam / (1 - lam)) * r > 0` does not lie in
`roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r`, whereas `y` lies in the
intersection over `x₀ ∈ idealClusterSet ... x` of `ifnsClosedBall ... x₀ lam r`. -/
theorem theorem311_part2_counterexample :
    let I₂ : Order.Ideal (Set (ℕ × ℕ)) := Order.Ideal.cofinal (ℕ × ℕ)
    let x : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    ∀ r : ℝ, 0 < r → ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r ≠
        ⋂ x₀ ∈ idealClusterSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x,
          ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) x₀ lam r := by
  dsimp only
  intro r hr lam hlam heq
  have hy_pos : 0 < (lam / (1 - lam)) * r := mul_pos (div_pos hlam.1 (sub_pos.mpr hlam.2)) hr
  have hy_not_lhs :
      (lam / (1 - lam)) * r ∉ roughIdealLimitSet (Order.Ideal.cofinal (ℕ × ℕ))
        (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r :=
    notMem_roughIdealLimitSet_cofinal_zero hy_pos.ne' hr.le
  have hy_rhs :
      (lam / (1 - lam)) * r ∈ ⋂ x₀ ∈ idealClusterSet (Order.Ideal.cofinal (ℕ × ℕ))
        (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
        ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) x₀ lam r := by
    rw [idealClusterSet_cofinal_zero_eq, Set.mem_iInter₂]
    intro x₀ hx₀
    rw [Set.mem_singleton_iff] at hx₀
    subst hx₀
    exact ratio_mul_mem_ifnsClosedBall_zero hr hlam
  rw [heq] at hy_not_lhs
  exact hy_not_lhs hy_rhs

/-- Sharp repair of the first inclusion in Theorem 3.11(2) (`thm3.11` in `arXiv:2303.13970v1`):
for every `r ≥ 0`, `roughIdealLimitSet I₂ μ ν x r` is contained in the intersection over all
`x₀ ∈ idealClusterSet I₂ μ ν x`, `ε > 0`, and `lam ∈ (0, 1)` of
`ifnsClosedBall μ ν x₀ lam (r + ε)`. -/
theorem theorem311_part2_first_inclusion (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    roughIdealLimitSet I₂ μ ν x r ⊆
      ⋂ x₀ ∈ idealClusterSet I₂ μ ν x,
        ⋂ ε > 0, ⋂ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsClosedBall μ ν x₀ lam (r + ε) := by
  intro γ hγ
  simp only [Set.mem_iInter]
  intro x₀ hx₀ ε hε lam hlam
  exact theorem311_part1_repair h hr hx₀ ε hε lam hlam hγ

/-- The second set equality of Theorem 3.11(2) (`thm3.11` in `arXiv:2303.13970v1`), which holds
unconditionally for every `r > 0` and `lam ∈ ℝ` by symmetry of `ifnsClosedBall`. -/
theorem theorem311_part2_second_eq (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    (⋂ x₀ ∈ idealClusterSet I₂ μ ν x, ifnsClosedBall μ ν x₀ lam r) =
      {η : X | idealClusterSet I₂ μ ν x ⊆ ifnsClosedBall μ ν η lam r} := by
  ext η
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.subset_def]
  exact forall₂_congr fun x₀ _ ↦ mem_ifnsClosedBall_comm h x₀ η lam hr

/-! ### Theorem 3.12: Rough Limit Set of an Ideal-Convergent Double Sequence -/

/-- Counterexample to Theorem 3.12 (`thm3.12` in `arXiv:2303.13970v1`) for every `r > 0` and
`lam ∈ (0, 1)`: for the constant zero sequence `x m n = 0` in `ℝ` with
`(normProbNorm ℝ, normFuzzyNonmem ℝ)` and `I₂ = Order.Ideal.cofinal (ℕ × ℕ)`, `x` is
`I₂`-convergent to `0`, yet `y = (lam / (1 - lam)) * r > 0` does not lie in
`roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r`, whereas `y` lies in
`ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) 0 lam r`. -/
theorem theorem312_counterexample :
    let I₂ : Order.Ideal (Set (ℕ × ℕ)) := Order.Ideal.cofinal (ℕ × ℕ)
    let x : ℕ → ℕ → ℝ := fun _ _ ↦ 0
    IfnsIdealTendsto I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x 0 ∧
      ∀ r : ℝ, 0 < r → ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r ≠
          ifnsClosedBall (normProbNorm ℝ) (normFuzzyNonmem ℝ) 0 lam r := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← roughIfnsTendsto_zero_iff]
    exact (mem_roughIdealLimitSet_iff _ _ _ _ (0 : ℝ) (0 : ℝ)).mp
      (zero_mem_roughIdealLimitSet_cofinal_zero le_rfl)
  · intro r hr lam hlam heq
    have hy_pos : 0 < (lam / (1 - lam)) * r := mul_pos (div_pos hlam.1 (sub_pos.mpr hlam.2)) hr
    have hy_not_lhs :
        (lam / (1 - lam)) * r ∉ roughIdealLimitSet (Order.Ideal.cofinal (ℕ × ℕ))
          (normProbNorm ℝ) (normFuzzyNonmem ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r :=
      notMem_roughIdealLimitSet_cofinal_zero hy_pos.ne' hr.le
    rw [heq] at hy_not_lhs
    exact hy_not_lhs (ratio_mul_mem_ifnsClosedBall_zero hr hlam)

/-- Sharp repair of Theorem 3.12 (`thm3.12` in `arXiv:2303.13970v1`): if `I₂` is proper, `x` is
`I₂`-convergent to `y_star`, and `r ≥ 0` (in particular `r > 0`), then
`roughIdealLimitSet I₂ μ ν x r` equals the intersection over all `ε > 0` and `lam ∈ (0, 1)` of
`ifnsClosedBall μ ν y_star lam (r + ε)`. -/
theorem theorem312_repair (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} (hI₂ : I₂.IsProper) {x : ℕ → ℕ → X} {y_star : X}
    (hx : IfnsIdealTendsto I₂ μ ν x y_star) {r : ℝ} (hr : 0 ≤ r) :
    roughIdealLimitSet I₂ μ ν x r =
      ⋂ ε > 0, ⋂ lam ∈ Set.Ioo (0 : ℝ) 1, ifnsClosedBall μ ν y_star lam (r + ε) := by
  ext ξ
  simp only [Set.mem_iInter]
  refine ⟨fun hξ ε hε lam hlam ↦ ?_, fun hξ ↦ ?_⟩
  · have hy_clust : y_star ∈ idealClusterSet I₂ μ ν x := by
      rw [theorem37_idealClusterSet_eq_singleton h hI₂ hx]
      exact Set.mem_singleton y_star
    exact theorem311_part1_repair h hr hy_clust ε hε lam hlam hξ
  · rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff]
    intro ε hε lam hlam
    rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    have hrε2 : 0 < r + ε / 2 := by linarith
    have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hs.1, by linarith [hs.2]⟩
    have hball := (mem_ifnsClosedBall_iff μ ν y_star ξ (s / 2) (r + ε / 2)).mp
      (hξ (ε / 2) hε2 (s / 2) hs2)
    have hmu_yξ : 1 - s < μ (y_star - ξ) (r + ε / 2) := by
      rw [h.mu_sub_comm y_star ξ hrε2]
      linarith [hball.1, hs.1]
    have hnu_yξ : ν (y_star - ξ) (r + ε / 2) < s := by
      rw [h.nu_sub_comm y_star ξ hrε2]
      linarith [hball.2, hs.1]
    let P : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | μ (x p.1 p.2 - y_star) (ε / 2) ≤ 1 - s ∨
        s ≤ ν (x p.1 p.2 - y_star) (ε / 2)}
    have hP : P ∈ I₂ := (ifnsIdealTendsto_iff I₂ μ ν x y_star).mp hx (ε / 2) hε2 s hs
    have hsub :
        {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨
          lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} ⊆ P := by
      intro p hp_bad
      by_contra hpP
      have hp : 1 - s < μ (x p.1 p.2 - y_star) (ε / 2) ∧
          ν (x p.1 p.2 - y_star) (ε / 2) < s := by
        have hnot : ¬ (μ (x p.1 p.2 - y_star) (ε / 2) ≤ 1 - s ∨
          s ≤ ν (x p.1 p.2 - y_star) (ε / 2)) := hpP
        push Not at hnot
        exact hnot
      have htri_p := htri (x p.1 p.2 - y_star) (y_star - ξ) hε2 hrε2
      have hsum_x : x p.1 p.2 - y_star + (y_star - ξ) = x p.1 p.2 - ξ :=
        sub_add_sub_cancel _ y_star ξ
      have hsum_t : ε / 2 + (r + ε / 2) = r + ε := by linarith
      rw [hsum_x, hsum_t] at htri_p
      rcases hp_bad with hbad_mu | hbad_nu
      · linarith [htri_p.1 hp.1 hmu_yξ]
      · linarith [htri_p.2 hp.2 hnu_yξ]
    exact I₂.lower hsub hP

/-! ### Theorem 3.13: Equality of Rough Cluster Set and Rough Limit Set under Convergence -/

/-- **Theorem 3.13** (`arXiv:2303.13970v1`): if `I₂` is a proper ideal, `x` is `I₂`-convergent
to `L`, and `r ≥ 0` (in particular `r > 0`), then the rough `I₂`-cluster set coincides with the
rough `I₂`-limit set: `roughIdealClusterSet I₂ μ ν x r = roughIdealLimitSet I₂ μ ν x r`. -/
theorem theorem313_roughIdealClusterSet_eq_roughIdealLimitSet
    (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} (hI₂ : I₂.IsProper) {x : ℕ → ℕ → X} {L : X}
    (hx : IfnsIdealTendsto I₂ μ ν x L) {r : ℝ} (hr : 0 ≤ r) :
    roughIdealClusterSet I₂ μ ν x r = roughIdealLimitSet I₂ μ ν x r :=
  (theorem310_eq_of_idealTendsto h hI₂ hx hr).trans (theorem312_repair h hI₂ hx hr).symm

end MainTheorems

end Papers.arxiv_2303_13970
