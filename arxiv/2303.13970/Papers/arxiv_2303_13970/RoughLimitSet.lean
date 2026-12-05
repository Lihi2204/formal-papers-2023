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
# Rough $\mathcal{I}_2$-Limit Sets, Boundedness, and Algebraic-Topological Properties

This module formalizes the core results of Section 3 of Mondal and Hossain (`arXiv:2303.13970v1`)
on rough $\mathcal{I}_2$-limit sets in intuitionistic fuzzy normed spaces (IFNS), proven under
standard Lean axioms:

1. **Standard normed IFNS characterization**: `roughIfnsTendsto_normProbNorm_iff` and
   `ifnsRoughTendsto_normProbNorm_iff`, showing that for $r \ge 0$ in the standard induced IFNS
   $(\mu(x, t) = \frac{t}{t + \|x\|}, \nu(x, t) = \frac{\|x\|}{t + \|x\|})$, universal
   quantification over $\lambda \in (0, 1)$ collapses rough $\mathcal{I}_2$-convergence to
   ordinary norm $\mathcal{I}_2$-convergence.
2. **Example 3.1 and Remark 3.2**: `example31Seq`, proofs that its rough $\mathcal{I}_2^\delta$-
   and Pringsheim limit sets in the standard induced IFNS are empty for every $r \ge 0$, together
   with the classical normed-space rough statistical limit set $\emptyset$ ($r < 1$) and
   $[1 - r, r - 1]$ ($r \ge 1$), `remark32_admissible_counterexample` refuting the literal
   inclusion for merely admissible ideals, `remark32_not_roughPringsheim_of_roughIdeal`, and the
   strong-admissibility repair `remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible`.
3. **Theorem 3.1 ($\mathcal{I}_2$-boundedness vs. rough $\mathcal{I}_2$-convergence)**:
   `theorem31_counterexample` refuting the paper's equivalence via a bounded oscillating sequence
   with empty rough limit sets for all $r \ge 0$, paired with the valid converse
   `theorem31_mpr` and uniform-bound forward direction `theorem31_mp_of_uniform`.
4. **Theorem 3.2 (algebraic operations on rough $\mathcal{I}_2$-limits)**:
   `theorem32_part1_counterexample` and `theorem32_part2_counterexample` refuting preservation of
   the same roughness radius $r > 0$ (for all $r > 0$) in a genuine Saadati–Park IFNS on
   $\ell^2(\mathbb{N})$, together with the sharp radius repairs `theorem32_part1_repair`
   ($r_1 + r_2$), `theorem32_part1_same_radius` ($r + r$), and `theorem32_part2_repair` ($|k| r$).
5. **Theorems 3.3–3.6 (closedness, convexity, approximation, and diameter bound)**:
   `theorem33_isClosed_roughIdealLimitSet`, `theorem34_convex_roughIdealLimitSet`,
   `theorem35_roughIdealTendsto_of_idealTendsto_near`, and
   `theorem36_roughIdealLimitSet_diameter_bound`.

## Main declarations

- `Papers.arxiv_2303_13970.roughIfnsTendsto_normProbNorm_iff`,
  `Papers.arxiv_2303_13970.ifnsRoughTendsto_normProbNorm_iff`.
- `Papers.arxiv_2303_13970.example31Seq`,
  `Papers.arxiv_2303_13970.example31_roughIdealLimitSet_eq_empty`,
  `Papers.arxiv_2303_13970.example31_roughPringsheimLimitSet_eq_empty`,
  `Papers.arxiv_2303_13970.example31_normedRoughStatLimitSet_eq_empty`,
  `Papers.arxiv_2303_13970.example31_normedRoughStatLimitSet_eq_Icc`.
- `Papers.arxiv_2303_13970.remark32_admissible_counterexample`,
  `Papers.arxiv_2303_13970.remark32_not_roughPringsheim_of_roughIdeal`,
  `Papers.arxiv_2303_13970.remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible`,
  `Papers.arxiv_2303_13970.remark32_isRoughPringsheimConvergent_imp`.
- `Papers.arxiv_2303_13970.theorem31_counterexample`,
  `Papers.arxiv_2303_13970.theorem31_mpr`,
  `Papers.arxiv_2303_13970.theorem31_mp_of_uniform`.
- `Papers.arxiv_2303_13970.theorem32_part1_counterexample`,
  `Papers.arxiv_2303_13970.theorem32_part2_counterexample`,
  `Papers.arxiv_2303_13970.theorem32_part1_repair`,
  `Papers.arxiv_2303_13970.theorem32_part1_same_radius`,
  `Papers.arxiv_2303_13970.theorem32_part2_repair`.
- `Papers.arxiv_2303_13970.theorem33_isClosed_roughIdealLimitSet`,
  `Papers.arxiv_2303_13970.theorem34_convex_roughIdealLimitSet`,
  `Papers.arxiv_2303_13970.theorem35_roughIdealTendsto_of_idealTendsto_near`,
  `Papers.arxiv_2303_13970.theorem36_roughIdealLimitSet_diameter_bound`.

## Source correspondence

From `main.tex` (`arXiv:2303.13970v1`):

- Section 3, Example 3.1 (, lines 258–266): `example31Seq`,
  `example31_roughIdealLimitSet_eq_empty`, `example31_roughPringsheimLimitSet_eq_empty`,
  `example31_normedRoughStatLimitSet_eq_empty`, `example31_normedRoughStatLimitSet_eq_Icc`.
- Section 3, Remark 3.2 (lines 269–271): `remark32_admissible_counterexample`,
  `remark32_not_roughPringsheim_of_roughIdeal`,
  `remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible`,
  `remark32_isRoughPringsheimConvergent_imp`.
- Section 3, Theorem 3.1 (lines 278–280): `theorem31_counterexample`, `theorem31_mpr`,
  `theorem31_mp_of_uniform`.
- Section 3, Theorem 3.2(1)–(2) (lines 289–295): `theorem32_part1_counterexample`,
  `theorem32_part2_counterexample`, `theorem32_part1_repair`,
  `theorem32_part1_same_radius`, `theorem32_part2_repair`.
- Section 3, Theorem 3.3 (, lines 306–308):
  `theorem33_isClosed_roughIdealLimitSet`.
- Section 3, Theorem 3.4 (lines 314–316): `theorem34_convex_roughIdealLimitSet`.
- Section 3, Theorem 3.5 (lines 323–325): `theorem35_roughIdealTendsto_of_idealTendsto_near`.
- Section 3, Theorem 3.6 (lines 331–333): `theorem36_roughIdealLimitSet_diameter_bound`.

## Formalization Notes

1. **Example 3.1 (`main.tex` lines 258–266)**: In the standard induced IFNS
   $\mu(x, t) = \frac{t}{t + \|x\|}$, $\nu(x, t) = \frac{\|x\|}{t + \|x\|}$, universal
   quantification over $\lambda \in (0, 1)$ in Definition 3.1 forces
   $\mathcal{I}_2^{(\mu, \nu)}\text{-}LIM_{x_{mn}}^r = \emptyset$ for all $r \ge 0$, rather than
   $[1 - r, r - 1]$ for $r \ge 1$ (which is the rough statistical limit set in the normed space
   $(\mathbb{R}, |\cdot|)$).
2. **Remark 3.2(b) (`main.tex` lines 269–271)**: The implication
   $LIM_{x_{mn}}^{r_{(\mu,\nu)}} \neq \emptyset \implies$
   $\mathcal{I}_2^{(\mu,\nu)}\text{-}LIM_{x_{mn}}^r \neq \emptyset$ requires $\mathcal{I}_2$ to be
   *strongly admissible* ($\mathcal{I}_2^0 \subseteq \mathcal{I}_2$), and fails for a merely
   admissible ideal such as the cofinite ideal on $\mathbb{N} \times \mathbb{N}$.
3. **Theorem 3.1 (`main.tex` lines 278–280)**: An $\mathcal{I}_2$-bounded double sequence need
   not have nonempty rough $\mathcal{I}_2$-limit set for any $r > 0$, because the bound
   $M = M(\lambda)$ in Definition 3.2 depends on $\lambda$ whereas $r$ in Definition 3.1 is
   independent of $\lambda$.
4. **Theorem 3.2(1)–(2) (`main.tex` lines 289–295)**: Summing two $r$-rough
   $\mathcal{I}_2$-convergent sequences yields roughness $2r$ (or $r_1 + r_2$), and scaling by
   $k \neq 0$ yields roughness $|k| r$, rather than preserving $r$.
-/

public section

namespace Papers.arxiv_2303_13970

open PaperLib PaperLib.ProbabilisticNorm PaperLib.DoubleSequence Order.Ideal Filter Topology

/-! ### Standard Normed IFNS Rough-Limit Characterization -/

section StandardNormedIfns

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Pointwise equivalence between failure of the `(normProbNorm X, normFuzzyNonmem X)` ball
condition at `(t, lam)` and the lower norm bound `lam * t / (1 - lam) ≤ ‖y‖`. -/
private lemma normProbNorm_bad_iff {y : X} {t lam : ℝ} (ht : 0 < t)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (normProbNorm X y t ≤ 1 - lam ∨ lam ≤ normFuzzyNonmem X y t) ↔
      lam * t / (1 - lam) ≤ ‖y‖ := by
  have h1 : normProbNorm X y t ≤ 1 - lam ↔ lam * t / (1 - lam) ≤ ‖y‖ := by
    rw [← not_lt, one_sub_lt_normProbNorm_iff ht hlam.2, not_lt]
  have h2 : lam ≤ normFuzzyNonmem X y t ↔ lam * t / (1 - lam) ≤ ‖y‖ := by
    rw [← not_lt, normFuzzyNonmem_lt_iff ht hlam.2, not_lt]
  rw [h1, h2, or_self]

/-- For `0 ≤ r`, rough `I₂`-convergence in the standard induced IFNS
`(normProbNorm X, normFuzzyNonmem X)` is equivalent to ordinary norm `I₂`-convergence, because
`lam ∈ (0, 1)` is universally quantified. -/
theorem roughIfnsTendsto_normProbNorm_iff (I₂ : Order.Ideal (Set (ℕ × ℕ)))
    (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) (ξ : X) :
    RoughIfnsTendsto I₂ (normProbNorm X) (normFuzzyNonmem X) x r ξ ↔
      ∀ δ > 0, {p : ℕ × ℕ | δ ≤ ‖x p.1 p.2 - ξ‖} ∈ I₂ := by
  rw [roughIfnsTendsto_iff]
  refine ⟨fun hx δ hδ ↦ ?_, fun hx ε hε lam hlam ↦ ?_⟩
  · have hr1 : 0 < r + 1 := by linarith
    have hden : 0 < δ + (r + 1) := by linarith
    set lam : ℝ := δ / (δ + (r + 1))
    have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hδ hden, ?_⟩
      rw [div_lt_one hden]
      linarith
    have hval : lam * (r + 1) / (1 - lam) = δ := by
      have h1 : 1 - lam = (r + 1) / (δ + (r + 1)) := by
        dsimp only [lam]
        rw [one_sub_div hden.ne']
        ring
      dsimp only [lam]
      rw [h1]
      field_simp [hden.ne', hr1.ne']
    have hmem := hx 1 zero_lt_one lam hlam
    have hset :
        {p : ℕ × ℕ | normProbNorm X (x p.1 p.2 - ξ) (r + 1) ≤ 1 - lam ∨
          lam ≤ normFuzzyNonmem X (x p.1 p.2 - ξ) (r + 1)} =
          {p : ℕ × ℕ | δ ≤ ‖x p.1 p.2 - ξ‖} := by
      ext p
      simp only [Set.mem_ofPred_eq, normProbNorm_bad_iff hr1 hlam, hval]
    rwa [hset] at hmem
  · have hre : 0 < r + ε := by linarith
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    have hδ : 0 < lam * (r + ε) / (1 - lam) := div_pos (mul_pos hlam.1 hre) h1lam
    have hset :
        {p : ℕ × ℕ | normProbNorm X (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨
          lam ≤ normFuzzyNonmem X (x p.1 p.2 - ξ) (r + ε)} =
          {p : ℕ × ℕ | lam * (r + ε) / (1 - lam) ≤ ‖x p.1 p.2 - ξ‖} := by
      ext p
      simp only [Set.mem_ofPred_eq, normProbNorm_bad_iff hre hlam]
    rw [hset]
    exact hx (lam * (r + ε) / (1 - lam)) hδ

/-- Specialization of `roughIfnsTendsto_normProbNorm_iff` to rough Pringsheim convergence in the
standard induced IFNS `(normProbNorm X, normFuzzyNonmem X)`. -/
theorem ifnsRoughTendsto_normProbNorm_iff (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) (ξ : X) :
    IfnsRoughTendsto (normProbNorm X) (normFuzzyNonmem X) x r ξ ↔
      ∀ δ > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → ‖x m n - ξ‖ < δ := by
  rw [← roughIfnsTendsto_cofinal_iff, roughIfnsTendsto_normProbNorm_iff _ x hr ξ]
  refine forall₂_congr fun δ _ ↦ ?_
  rw [Order.Ideal.mem_cofinal_iff]
  simp only [Set.mem_ofPred_eq, not_le, Prod.forall, Prod.le_def]
  exact ⟨fun ⟨p₀, hp₀⟩ ↦ ⟨max p₀.1 p₀.2, fun m n hm hn ↦
      hp₀ m n ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩⟩,
    fun ⟨N, hN⟩ ↦ ⟨(N, N), fun m n hmn ↦ hN m n hmn.1 hmn.2⟩⟩

end StandardNormedIfns

/-! ### Example 3.1 and Remark 3.2 -/

section Example31AndRemark32

/-- Counterexample to Remark 3.2(b) (`main.tex` line 270): for the merely admissible ideal
`I₂ = Filter.cofinite.toIdeal` on `ℕ × ℕ`, the sequence `x m n = n` for `m = 0` and `0` otherwise
has nonempty rough Pringsheim limit set for every `r ≥ 0` (`0 ∈ roughPringsheimLimitSet`), yet
its rough `I₂`-limit set in `(normProbNorm ℝ, normFuzzyNonmem ℝ)` is empty for every `r ≥ 0`. -/
theorem remark32_admissible_counterexample :
    let I₂ : Order.Ideal (Set (ℕ × ℕ)) := Filter.cofinite.toIdeal
    let x : ℕ → ℕ → ℝ := fun m n ↦ if m = 0 then (n : ℝ) else 0
    I₂.IsProper ∧
      (∀ p : ℕ × ℕ, {p} ∈ I₂) ∧
      (∀ r : ℝ, 0 ≤ r →
        (roughPringsheimLimitSet (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r).Nonempty) ∧
      (∀ r : ℝ, 0 ≤ r →
        roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r = ∅) := by
  dsimp only
  set I₂ : Order.Ideal (Set (ℕ × ℕ)) := Filter.cofinite.toIdeal
  set x : ℕ → ℕ → ℝ := fun m n ↦ if m = 0 then (n : ℝ) else 0
  refine ⟨isProper_cofinite_toIdeal_prod,
    fun p ↦ finite_mem_cofinite_toIdeal_prod (Set.finite_singleton p), ?_, ?_⟩
  · intro r hr
    refine ⟨0, ?_⟩
    rw [mem_roughPringsheimLimitSet_iff, ifnsRoughTendsto_normProbNorm_iff x hr 0]
    intro δ hδ
    refine ⟨1, fun m n hm _ ↦ ?_⟩
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    simp [x, hm0, hδ]
  · intro r hr
    ext ξ
    simp only [mem_roughIdealLimitSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hξ
    have hmem := (roughIfnsTendsto_normProbNorm_iff I₂ x hr ξ).mp hξ 1 zero_lt_one
    have hfin : {p : ℕ × ℕ | 1 ≤ ‖x p.1 p.2 - ξ‖}.Finite := by
      simpa only [I₂, Filter.mem_toIdeal_iff, Filter.mem_cofinite, compl_compl] using hmem
    have hinf : {p : ℕ × ℕ | 1 ≤ ‖x p.1 p.2 - ξ‖}.Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ ↦ (0, k + Nat.ceil (|ξ| + 2))) ?_ ?_
      · intro a b hab
        have h2 := congrArg Prod.snd hab
        dsimp only at h2
        omega
      · intro k
        simp only [Set.mem_ofPred_eq, x, ↓reduceIte, Real.norm_eq_abs]
        have hceil : |ξ| + 2 ≤ ((k + Nat.ceil (|ξ| + 2) : ℕ) : ℝ) := by
          have hk : Nat.ceil (|ξ| + 2) ≤ k + Nat.ceil (|ξ| + 2) := Nat.le_add_left _ _
          exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
        have hsub : |((k + Nat.ceil (|ξ| + 2) : ℕ) : ℝ)| - |ξ| ≤
            |((k + Nat.ceil (|ξ| + 2) : ℕ) : ℝ) - ξ| := abs_sub_abs_le_abs_sub _ _
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hsub
        linarith
    exact hinf hfin

/-- Remark 3.2(b): whenever `I₂` is strongly admissible, the rough Pringsheim limit set is
contained in the rough `I₂`-limit set. -/
theorem remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible
    {X : Type*} [Sub X] {I₂ : Order.Ideal (Set (ℕ × ℕ))}
    (hI₂ : IsStronglyAdmissible I₂) (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    roughPringsheimLimitSet μ ν x r ⊆ roughIdealLimitSet I₂ μ ν x r := by
  rw [roughPringsheimLimitSet_eq_roughIdealLimitSet_cofinal]
  intro ξ hξ
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hξ ⊢
  intro ε hε lam hlam
  exact hI₂.cofinal_le (hξ ε hε lam hlam)

/-- Consequence of Remark 3.2(b): nonemptiness of `roughPringsheimLimitSet` implies nonemptiness
of `roughIdealLimitSet` for any strongly admissible ideal `I₂`. -/
theorem remark32_isRoughPringsheimConvergent_imp
    {X : Type*} [Sub X] {I₂ : Order.Ideal (Set (ℕ × ℕ))}
    (hI₂ : IsStronglyAdmissible I₂) (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ)
    (hx : (roughPringsheimLimitSet μ ν x r).Nonempty) :
    (roughIdealLimitSet I₂ μ ν x r).Nonempty :=
  hx.mono (remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible hI₂ μ ν x r)

/-- The double sequence from Example 3.1 (`main.tex` lines 259–261): `m * n` when `m` or `n` is a
perfect square, and `(-1)^(m + n)` otherwise. -/
noncomputable def example31Seq (m n : ℕ) : ℝ := by
  classical
  exact if (∃ a : ℕ, m = a ^ 2) ∨ (∃ b : ℕ, n = b ^ 2) then (m : ℝ) * (n : ℝ)
  else (-1 : ℝ) ^ (m + n)

/-- Evaluation of `example31Seq` away from square indices. -/
private lemma example31Seq_of_not_sq {m n : ℕ}
    (h : ¬ ((∃ a : ℕ, m = a ^ 2) ∨ (∃ b : ℕ, n = b ^ 2))) :
    example31Seq m n = (-1 : ℝ) ^ (m + n) := by
  classical
  unfold example31Seq
  exact ite_eq_right_iff.mpr (fun hsq ↦ False.elim (h hsq))

/-- Helper: if `{p | d ≤ ‖example31Seq p.1 p.2 - ξ‖}` has double natural density zero, then
`ξ` must lie within distance `< d` of both `1` and `-1`. -/
private lemma example31_lt_of_mem_statisticalIdeal {ξ d : ℝ}
    (hd : {p : ℕ × ℕ | d ≤ ‖example31Seq p.1 p.2 - ξ‖} ∈ statisticalIdeal) :
    |1 - ξ| < d ∧ |-1 - ξ| < d := by
  have hB : HasDoubleDensity {p : ℕ × ℕ | d ≤ ‖example31Seq p.1 p.2 - ξ‖} 0 :=
    mem_statisticalIdeal_iff.mp hd
  have hSB : HasDoubleDensity
      ({p : ℕ × ℕ | (∃ a : ℕ, p.1 = a ^ 2) ∨ (∃ b : ℕ, p.2 = b ^ 2)} ∪
        {p : ℕ × ℕ | d ≤ ‖example31Seq p.1 p.2 - ξ‖}) 0 :=
    hasDoubleDensity_square_or_square_zero.union_zero hB
  have hE_pos : 0 < upperDoubleDensity {p : ℕ × ℕ | Even (p.1 + p.2)} := by
    rw [hasDoubleDensity_even_add_even.upperDoubleDensity_eq]
    norm_num
  have hO_pos : 0 < upperDoubleDensity {p : ℕ × ℕ | Odd (p.1 + p.2)} := by
    rw [hasDoubleDensity_odd_add_odd.upperDoubleDensity_eq]
    norm_num
  rcases exists_mem_not_mem_of_pos_upperDoubleDensity_of_zero hE_pos hSB with
    ⟨p₁, hp₁E, hp₁_not⟩
  rcases exists_mem_not_mem_of_pos_upperDoubleDensity_of_zero hO_pos hSB with
    ⟨p₂, hp₂O, hp₂_not⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hp₁_not hp₂_not
  have hnot₁ : ¬ ((∃ a : ℕ, p₁.1 = a ^ 2) ∨ (∃ b : ℕ, p₁.2 = b ^ 2)) :=
    not_or.mpr hp₁_not.1
  have hnot₂ : ¬ ((∃ a : ℕ, p₂.1 = a ^ 2) ∨ (∃ b : ℕ, p₂.2 = b ^ 2)) :=
    not_or.mpr hp₂_not.1
  have hx₁ : example31Seq p₁.1 p₁.2 = 1 := by
    rw [example31Seq_of_not_sq hnot₁]
    exact hp₁E.neg_one_pow
  have hx₂ : example31Seq p₂.1 p₂.2 = -1 := by
    rw [example31Seq_of_not_sq hnot₂]
    exact hp₂O.neg_one_pow
  have hd₁ : |1 - ξ| < d := by
    have h := hp₁_not.2
    rw [hx₁, Real.norm_eq_abs] at h
    exact h
  have hd₂ : |-1 - ξ| < d := by
    have h := hp₂_not.2
    rw [hx₂, Real.norm_eq_abs] at h
    exact h
  exact ⟨hd₁, hd₂⟩

/-- Helper: in `ℝ`, no point `ξ` can lie within distance `< 1 / 2` of both `1` and `-1`, so any
ideal-convergent limit of `example31Seq` in norm is impossible. -/
private lemma not_forall_delta_mem_statisticalIdeal_example31 (ξ : ℝ) :
    ¬ ∀ δ > 0, {p : ℕ × ℕ | δ ≤ ‖example31Seq p.1 p.2 - ξ‖} ∈ statisticalIdeal := by
  intro hall
  rcases example31_lt_of_mem_statisticalIdeal (hall (1 / 2) (by norm_num)) with ⟨hd₁, hd₂⟩
  have htri : (2 : ℝ) ≤ |1 - ξ| + |-1 - ξ| := by
    calc
      (2 : ℝ) = |(1 - ξ) - (-1 - ξ)| := by norm_num
      _ ≤ |1 - ξ| + |-1 - ξ| := abs_sub _ _
  linarith

/-- Example 3.1 (standard IFNS behavior): in the standard induced IFNS
`(normProbNorm ℝ, normFuzzyNonmem ℝ)`, the rough `statisticalIdeal`-limit set of `example31Seq` is
empty for every `r ≥ 0`. -/
theorem example31_roughIdealLimitSet_eq_empty {r : ℝ} (hr : 0 ≤ r) :
    roughIdealLimitSet statisticalIdeal (normProbNorm ℝ) (normFuzzyNonmem ℝ) example31Seq r =
      ∅ := by
  ext ξ
  simp only [mem_roughIdealLimitSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hξ
  exact not_forall_delta_mem_statisticalIdeal_example31 ξ
    ((roughIfnsTendsto_normProbNorm_iff statisticalIdeal example31Seq hr ξ).mp hξ)

/-- Example 3.1 (rough Pringsheim limit set): `roughPringsheimLimitSet` of `example31Seq` is
empty for every `r ≥ 0`. -/
theorem example31_roughPringsheimLimitSet_eq_empty {r : ℝ} (hr : 0 ≤ r) :
    roughPringsheimLimitSet (normProbNorm ℝ) (normFuzzyNonmem ℝ) example31Seq r = ∅ := by
  ext ξ
  simp only [mem_roughPringsheimLimitSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hξ
  have hmem : ξ ∈ roughPringsheimLimitSet (normProbNorm ℝ) (normFuzzyNonmem ℝ) example31Seq r :=
    (mem_roughPringsheimLimitSet_iff _ _ _ _ _).mpr hξ
  have hsub := remark32_roughPringsheimLimitSet_subset_of_isStronglyAdmissible
    isStronglyAdmissible_statisticalIdeal (normProbNorm ℝ) (normFuzzyNonmem ℝ) example31Seq r hmem
  rw [example31_roughIdealLimitSet_eq_empty hr] at hsub
  exact Set.notMem_empty ξ hsub

/-- Normed-space rough statistical limit set of `example31Seq` for `r < 1` is empty, matching the
normed-space calculation recorded in Example 3.1. -/
theorem example31_normedRoughStatLimitSet_eq_empty {r : ℝ} (hr : r < 1) :
    {ξ : ℝ | ∀ ε > 0, {p : ℕ × ℕ | r + ε ≤ ‖example31Seq p.1 p.2 - ξ‖} ∈ statisticalIdeal} =
      ∅ := by
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hall
  set ε : ℝ := (1 - r) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  rcases example31_lt_of_mem_statisticalIdeal (hall ε hε) with ⟨hd₁, hd₂⟩
  have htri : (2 : ℝ) ≤ |1 - ξ| + |-1 - ξ| := by
    calc
      (2 : ℝ) = |(1 - ξ) - (-1 - ξ)| := by norm_num
      _ ≤ |1 - ξ| + |-1 - ξ| := abs_sub _ _
  have hsum : (r + ε) + (r + ε) = r + 1 := by
    dsimp only [ε]
    ring
  linarith

/-- Normed-space rough statistical limit set of `example31Seq` equals `[1 - r, r - 1]` for every
`r : ℝ` (which is empty when `r < 1` and `[1 - r, r - 1]` when `1 ≤ r`). -/
theorem example31_normedRoughStatLimitSet_eq_Icc (r : ℝ) :
    {ξ : ℝ | ∀ ε > 0, {p : ℕ × ℕ | r + ε ≤ ‖example31Seq p.1 p.2 - ξ‖} ∈ statisticalIdeal} =
      Set.Icc (1 - r) (r - 1) := by
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ ε hε ↦ ?_⟩
  · have hstep : ∀ ε > 0, 1 - (r + ε) < ξ ∧ ξ < (r + ε) - 1 := by
      intro ε hε
      rcases example31_lt_of_mem_statisticalIdeal (hall ε hε) with ⟨hd₁, hd₂⟩
      rw [abs_lt] at hd₁ hd₂
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hs := hstep ((1 - r - ξ) / 2) (half_pos (sub_pos.mpr hlt))
      linarith
    · by_contra hlt
      push Not at hlt
      have hs := hstep ((ξ - (r - 1)) / 2) (half_pos (sub_pos.mpr hlt))
      linarith
  · have hS_mem :
        {p : ℕ × ℕ | (∃ a : ℕ, p.1 = a ^ 2) ∨ (∃ b : ℕ, p.2 = b ^ 2)} ∈ statisticalIdeal :=
      mem_statisticalIdeal_iff.mpr hasDoubleDensity_square_or_square_zero
    refine statisticalIdeal.lower ?_ hS_mem
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    by_contra hnot
    have hval : example31Seq p.1 p.2 = (-1 : ℝ) ^ (p.1 + p.2) :=
      example31Seq_of_not_sq hnot
    rw [hval, Real.norm_eq_abs] at hp
    rcases Nat.even_or_odd (p.1 + p.2) with hev | hodd
    · rw [hev.neg_one_pow, abs_sub_comm] at hp
      have habs : |ξ - 1| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [hodd.neg_one_pow] at hp
      have habs : |-1 - ξ| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

/-- Remark 3.2(a): nonemptiness of `roughIdealLimitSet` does not imply nonemptiness of
`roughPringsheimLimitSet`. -/
theorem remark32_not_roughPringsheim_of_roughIdeal :
    ∃ (x : ℕ → ℕ → ℝ) (r : ℝ),
      (roughIdealLimitSet statisticalIdeal (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r).Nonempty ∧
      ¬ (roughPringsheimLimitSet (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r).Nonempty := by
  classical
  let x : ℕ → ℕ → ℝ := fun m n ↦
    if (∃ a : ℕ, m = a ^ 2) ∨ (∃ b : ℕ, n = b ^ 2) then (m : ℝ) * (n : ℝ) else 0
  refine ⟨x, 1, ⟨0, ?_⟩, ?_⟩
  · rw [mem_roughIdealLimitSet_iff,
      roughIfnsTendsto_normProbNorm_iff statisticalIdeal x zero_le_one 0]
    intro δ hδ
    have hS :
        {p : ℕ × ℕ | (∃ a : ℕ, p.1 = a ^ 2) ∨ (∃ b : ℕ, p.2 = b ^ 2)} ∈ statisticalIdeal :=
      mem_statisticalIdeal_iff.mpr hasDoubleDensity_square_or_square_zero
    refine statisticalIdeal.lower (fun p hp ↦ ?_) hS
    simp only [Set.mem_ofPred_eq] at hp ⊢
    by_contra hnot
    have hx0 : x p.1 p.2 = 0 := ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))
    rw [hx0, sub_zero, norm_zero] at hp
    linarith
  · rintro ⟨ξ, hξ⟩
    rw [mem_roughPringsheimLimitSet_iff,
      ifnsRoughTendsto_normProbNorm_iff x zero_le_one ξ] at hξ
    rcases hξ 1 zero_lt_one with ⟨N, hN⟩
    set k : ℕ := max (max N 2) (Nat.ceil (|ξ| + 2))
    have hkN : N ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_right N 2) (le_max_left _ _)
    have hk_bound : |ξ| + 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max N 2) (Nat.ceil (|ξ| + 2)))
    have hsq_ge : N ≤ k ^ 2 := hkN.trans (Nat.le_self_pow (by decide) k)
    have hlt := hN (k ^ 2) (k ^ 2) hsq_ge hsq_ge
    have hxsq : x (k ^ 2) (k ^ 2) = (k : ℝ) ^ 4 := by
      have hcond : (∃ a : ℕ, k ^ 2 = a ^ 2) ∨ (∃ b : ℕ, k ^ 2 = b ^ 2) := Or.inl ⟨k, rfl⟩
      dsimp only [x]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
      push_cast
      ring
    rw [hxsq, Real.norm_eq_abs] at hlt
    have hk4_ge : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    have hsub : |(k : ℝ) ^ 4| - |ξ| ≤ |(k : ℝ) ^ 4 - ξ| := abs_sub_abs_le_abs_sub _ _
    rw [abs_of_nonneg (by positivity)] at hsub
    linarith

end Example31AndRemark32

/-! ### Theorem 3.1: `I₂`-Boundedness and Rough `I₂`-Convergence -/

section Theorem31

/-- Counterexample to Theorem 3.1 (`main.tex` lines 278–280): the double sequence
`x m n = (-1)^(m + n) * 10` is `I₂`-bounded for `I₂ = Order.Ideal.cofinal (ℕ × ℕ)` in the standard
induced IFNS on `ℝ`, yet its rough `I₂`-limit set is empty for every `r ≥ 0`. -/
theorem theorem31_counterexample :
    let x : ℕ → ℕ → ℝ := fun m n ↦ (-1 : ℝ) ^ (m + n) * 10
    let I₂ := Order.Ideal.cofinal (ℕ × ℕ)
    IsIdealBounded I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x ∧
      (∀ r : ℝ, 0 ≤ r → roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r = ∅) ∧
      ¬ ∀ r > 0, (roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r).Nonempty := by
  dsimp only
  set x : ℕ → ℕ → ℝ := fun m n ↦ (-1 : ℝ) ^ (m + n) * 10
  set I₂ := Order.Ideal.cofinal (ℕ × ℕ)
  have hbnd : IsIdealBounded I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x := by
    rw [isIdealBounded_iff]
    intro lam hlam
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
    refine ⟨20 * (1 - lam) / lam, div_pos (mul_pos (by norm_num) h1lam) hlam.1, ?_⟩
    have hemp :
        {p : ℕ × ℕ | normProbNorm ℝ (x p.1 p.2) (20 * (1 - lam) / lam) ≤ 1 - lam ∨
          lam ≤ normFuzzyNonmem ℝ (x p.1 p.2) (20 * (1 - lam) / lam)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hM : 0 < 20 * (1 - lam) / lam := div_pos (mul_pos (by norm_num) h1lam) hlam.1
      rw [normProbNorm_bad_iff hM hlam, not_le]
      have hval : lam * (20 * (1 - lam) / lam) / (1 - lam) = 20 := by
        field_simp [hlam.1.ne', h1lam.ne']
      rw [hval]
      have hnorm : ‖x p.1 p.2‖ = 10 := by
        dsimp only [x]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    rw [hemp]
    exact I₂.bot_mem
  have hempty :
      ∀ r : ℝ, 0 ≤ r → roughIdealLimitSet I₂ (normProbNorm ℝ) (normFuzzyNonmem ℝ) x r = ∅ := by
    intro r hr
    ext ξ
    simp only [mem_roughIdealLimitSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hξ
    have hall := (roughIfnsTendsto_normProbNorm_iff I₂ x hr ξ).mp hξ 1 zero_lt_one
    rw [Order.Ideal.mem_cofinal_iff] at hall
    rcases hall with ⟨p₀, hp₀⟩
    have hle₁ : p₀ ≤ (p₀.1 + p₀.1, p₀.2 + p₀.2) :=
      ⟨Nat.le_add_right p₀.1 p₀.1, Nat.le_add_right p₀.2 p₀.2⟩
    have hle₂ : p₀ ≤ (p₀.1 + p₀.1 + 1, p₀.2 + p₀.2) :=
      ⟨Nat.le_add_right p₀.1 (p₀.1 + 1), Nat.le_add_right p₀.2 p₀.2⟩
    have h1 := hp₀ (p₀.1 + p₀.1, p₀.2 + p₀.2) hle₁
    have h2 := hp₀ (p₀.1 + p₀.1 + 1, p₀.2 + p₀.2) hle₂
    simp only [Set.mem_ofPred_eq, not_le] at h1 h2
    have hev : Even ((p₀.1 + p₀.1) + (p₀.2 + p₀.2)) := ⟨p₀.1 + p₀.2, by omega⟩
    have hodd : Odd ((p₀.1 + p₀.1 + 1) + (p₀.2 + p₀.2)) := ⟨p₀.1 + p₀.2, by omega⟩
    have hx1 : x (p₀.1 + p₀.1) (p₀.2 + p₀.2) = 10 := by
      dsimp only [x]
      rw [hev.neg_one_pow, one_mul]
    have hx2 : x (p₀.1 + p₀.1 + 1) (p₀.2 + p₀.2) = -10 := by
      dsimp only [x]
      rw [hodd.neg_one_pow, neg_one_mul]
    rw [hx1, Real.norm_eq_abs] at h1
    rw [hx2, Real.norm_eq_abs] at h2
    have htri : (20 : ℝ) ≤ |10 - ξ| + |-10 - ξ| := by
      calc
        (20 : ℝ) = |(10 - ξ) - (-10 - ξ)| := by norm_num
        _ ≤ |10 - ξ| + |-10 - ξ| := abs_sub _ _
    linarith
  refine ⟨hbnd, hempty, fun hall ↦ ?_⟩
  rcases hall 1 zero_lt_one with ⟨ξ, hξ⟩
  rw [hempty 1 zero_le_one] at hξ
  exact Set.notMem_empty ξ hξ

/-- Valid converse of Theorem 3.1: if `roughIdealLimitSet I₂ μ ν x r` is nonempty for some `r > 0`,
then `x` is `I₂`-bounded. -/
theorem theorem31_mpr {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm} (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X}
    (hex : ∃ r > 0, (roughIdealLimitSet I₂ μ ν x r).Nonempty) :
    IsIdealBounded I₂ μ ν x := by
  rcases hex with ⟨r, hr, β, hβ⟩
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hβ
  rw [isIdealBounded_iff]
  intro lam hlam
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have h1s : 1 - s < (1 : ℝ) := by linarith [hs.1]
  have hev_mu : ∀ᶠ t in Filter.atTop, 1 - s < μ β t :=
    h.mu_tendsto_atTop β (IsOpen.mem_nhds isOpen_Ioi h1s)
  have hev_nu : ∀ᶠ t in Filter.atTop, ν β t < s :=
    h.nu_tendsto_atTop β (IsOpen.mem_nhds isOpen_Iio hs.1)
  rcases Filter.eventually_atTop.mp (hev_mu.and hev_nu) with ⟨R₀, hR₀⟩
  set t₀ : ℝ := max 1 R₀
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hβ_bound : 1 - s < μ β t₀ ∧ ν β t₀ < s := hR₀ t₀ (le_max_right _ _)
  have hr1 : 0 < r + 1 := by linarith
  have hK :
      {p : ℕ × ℕ | μ (x p.1 p.2 - β) (r + 1) ≤ 1 - s ∨
        s ≤ ν (x p.1 p.2 - β) (r + 1)} ∈ I₂ :=
    hβ 1 zero_lt_one s hs
  refine ⟨(r + 1) + t₀, add_pos hr1 ht₀_pos, I₂.lower (fun p hp ↦ ?_) hK⟩
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra hnot
  push Not at hnot
  have hpair := htri (x p.1 p.2 - β) β hr1 ht₀_pos
  have hvec : (x p.1 p.2 - β) + β = x p.1 p.2 := sub_add_cancel _ _
  rw [hvec] at hpair
  rcases hp with hmu_le | hnu_ge
  · exact not_lt.mpr hmu_le (hpair.1 hnot.1 hβ_bound.1)
  · exact not_lt.mpr hnu_ge (hpair.2 hnot.2 hβ_bound.2)

/-- Valid forward direction of Theorem 3.1 under uniform fuzzy boundedness: if a single `M > 0`
bounds `x` in `(μ, ν)` for all `lam ∈ (0, 1)`, then `0` belongs to `roughIdealLimitSet I₂ μ ν x M`.
-/
theorem theorem31_mp_of_uniform {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm} (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X}
    (hunif : ∃ M > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      {p : ℕ × ℕ | μ (x p.1 p.2) M ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2) M} ∈ I₂) :
    ∃ r > 0, (roughIdealLimitSet I₂ μ ν x r).Nonempty := by
  rcases hunif with ⟨M, hM, hbound⟩
  refine ⟨M, hM, 0, ?_⟩
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff]
  intro ε hε lam hlam
  refine I₂.lower (fun p hp ↦ ?_) (hbound lam hlam)
  simp only [Set.mem_ofPred_eq, sub_zero] at hp ⊢
  have hle : M ≤ M + ε := by linarith
  rcases hp with hmu | hnu
  · exact Or.inl ((h.mu_monotone_pos (x p.1 p.2) hM hle).trans hmu)
  · exact Or.inr (hnu.trans (h.nu_antitone_pos (x p.1 p.2) hM hle))

end Theorem31

/-! ### Theorem 3.2: Algebraic Operations on Rough `I₂`-Limits -/

section Theorem32

open scoped ENNReal

private noncomputable def lpTwoSupNorm (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  sSup (Set.range fun k : ℕ ↦ |x k|)

private lemma lpTwoSupNorm_bddAbove (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    BddAbove (Set.range fun k : ℕ ↦ |x k|) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k

private lemma abs_apply_le_lpTwoSupNorm (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    |x k| ≤ lpTwoSupNorm x :=
  le_csSup (lpTwoSupNorm_bddAbove x) ⟨k, rfl⟩

private lemma lpTwoSupNorm_nonneg (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ lpTwoSupNorm x :=
  (abs_nonneg (x 0)).trans (abs_apply_le_lpTwoSupNorm x 0)

private lemma lpTwoSupNorm_le_norm (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoSupNorm x ≤ ‖x‖ := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k

private lemma lpTwoSupNorm_add_le (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoSupNorm (x + y) ≤ lpTwoSupNorm x + lpTwoSupNorm y := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  calc
    |(x + y) k| = |x k + y k| := by simp
    _ ≤ |x k| + |y k| := abs_add_le _ _
    _ ≤ lpTwoSupNorm x + lpTwoSupNorm y :=
        add_le_add (abs_apply_le_lpTwoSupNorm x k) (abs_apply_le_lpTwoSupNorm y k)

private lemma lpTwoSupNorm_smul (α : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoSupNorm (α • x) = |α| * lpTwoSupNorm x := by
  by_cases hα : α = 0
  · subst hα
    simp only [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (lpTwoSupNorm_nonneg 0)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    simp
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      calc
        |(α • x) k| = |α| * |x k| := by simp [abs_mul]
        _ ≤ |α| * lpTwoSupNorm x := mul_le_mul_of_nonneg_left (abs_apply_le_lpTwoSupNorm x k)
            hα_pos.le
    · rw [← le_div_iff₀' hα_pos]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      rw [le_div_iff₀' hα_pos]
      calc
        |α| * |x k| = |(α • x) k| := by simp [abs_mul]
        _ ≤ lpTwoSupNorm (α • x) := abs_apply_le_lpTwoSupNorm (α • x) k

private lemma lpTwoSupNorm_eq_zero_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoSupNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simpa using lpTwoSupNorm_smul 0 0⟩
  ext k
  have hle : |x k| ≤ 0 := h ▸ abs_apply_le_lpTwoSupNorm x k
  exact abs_nonpos_iff.mp hle

private noncomputable def mixedLpTwoDist (x : lp (fun _ : ℕ ↦ ℝ) 2) (t : ℝ) : ℝ :=
  lpTwoSupNorm x + max 0 (‖x‖ - t)

private lemma mixedLpTwoDist_nonneg (x : lp (fun _ : ℕ ↦ ℝ) 2) (t : ℝ) :
    0 ≤ mixedLpTwoDist x t :=
  add_nonneg (lpTwoSupNorm_nonneg x) (le_max_left 0 _)

private lemma mixedLpTwoDist_eq_zero_of_zero (t : ℝ) (ht : 0 < t) :
    mixedLpTwoDist 0 t = 0 := by
  simp only [mixedLpTwoDist, (lpTwoSupNorm_eq_zero_iff 0).mpr rfl, norm_zero, zero_sub, zero_add]
  exact max_eq_left (by linarith)

private lemma eq_zero_of_mixedLpTwoDist_eq_zero {x : lp (fun _ : ℕ ↦ ℝ) 2} {t : ℝ}
    (h : mixedLpTwoDist x t = 0) : x = 0 := by
  have h1 : 0 ≤ lpTwoSupNorm x := lpTwoSupNorm_nonneg x
  have h2 : 0 ≤ max 0 (‖x‖ - t) := le_max_left 0 _
  have hsup : lpTwoSupNorm x = 0 := by
    dsimp only [mixedLpTwoDist] at h
    linarith
  exact (lpTwoSupNorm_eq_zero_iff x).mp hsup

private lemma mixedLpTwoDist_smul {α : ℝ} (hα : α ≠ 0) (x : lp (fun _ : ℕ ↦ ℝ) 2) {t : ℝ} :
    mixedLpTwoDist (α • x) t = |α| * mixedLpTwoDist x (t / |α|) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  dsimp only [mixedLpTwoDist]
  rw [lpTwoSupNorm_smul, norm_smul, Real.norm_eq_abs, mul_add]
  congr 1
  have hmax : max 0 (|α| * ‖x‖ - t) = max (|α| * 0) (|α| * (‖x‖ - t / |α|)) := by
    congr 1
    · ring
    · field_simp [hα_pos.ne']
  rw [hmax, ← mul_max_of_nonneg _ _ hα_pos.le]

private lemma mixedLpTwoDist_triangle (x y : lp (fun _ : ℕ ↦ ℝ) 2) (t s : ℝ) :
    mixedLpTwoDist (x + y) (t + s) ≤ mixedLpTwoDist x t + mixedLpTwoDist y s := by
  dsimp only [mixedLpTwoDist]
  have h1 := lpTwoSupNorm_add_le x y
  have h2 : max 0 (‖x + y‖ - (t + s)) ≤ max 0 (‖x‖ - t) + max 0 (‖y‖ - s) := by
    refine max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _)) ?_
    have hnorm := norm_add_le x y
    have hxt : ‖x‖ - t ≤ max 0 (‖x‖ - t) := le_max_right 0 _
    have hys : ‖y‖ - s ≤ max 0 (‖y‖ - s) := le_max_right 0 _
    linarith
  linarith

private noncomputable def mixedLpTwoMu (x : lp (fun _ : ℕ ↦ ℝ) 2) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t / (t + mixedLpTwoDist x t)

private noncomputable def mixedLpTwoNu (x : lp (fun _ : ℕ ↦ ℝ) 2) (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else mixedLpTwoDist x t / (t + mixedLpTwoDist x t)

private lemma isIntuitionisticFuzzyNorm_mixedLpTwo :
    IsIntuitionisticFuzzyNorm mixedLpTwoMu mixedLpTwoNu TNorm.godel SNorm.godel where
  continuous_tNorm := TNorm.isContinuous_godel
  continuous_sNorm := SNorm.isContinuous_godel
  mu_add_nu_le_one x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoMu, mixedLpTwoNu, hnot, ↓reduceIte]
    rw [← add_div, div_self hden.ne']
  mu_pos x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoMu, hnot, ↓reduceIte]
    exact div_pos ht hden
  mu_le_one x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoMu, hnot, ↓reduceIte]
    rw [div_le_one hden]
    linarith [mixedLpTwoDist_nonneg x t]
  mu_eq_one_iff x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoMu, hnot, ↓reduceIte, div_eq_one_iff_eq hden.ne']
    refine ⟨fun h ↦ eq_zero_of_mixedLpTwoDist_eq_zero (by linarith), fun h ↦ ?_⟩
    subst h
    rw [mixedLpTwoDist_eq_zero_of_zero t ht, add_zero]
  mu_smul α hα x {t} ht := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hdiv : 0 < t / |α| := div_pos ht hα_pos
    simp only [mixedLpTwoMu, not_le.mpr ht, not_le.mpr hdiv, ↓reduceIte,
      mixedLpTwoDist_smul hα x]
    field_simp [hα_pos.ne']
  mu_triangle x y {s t} hs ht := by
    have hts : 0 < t + s := add_pos ht hs
    have hdt : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    have hds : 0 < s + mixedLpTwoDist y s := by linarith [mixedLpTwoDist_nonneg y s]
    have hdts : 0 < (t + s) + mixedLpTwoDist (x + y) (t + s) := by
      linarith [mixedLpTwoDist_nonneg (x + y) (t + s)]
    simp only [TNorm.coe_godel, mixedLpTwoMu, not_le.mpr ht, not_le.mpr hs, not_le.mpr hts,
      ↓reduceIte]
    set m : ℝ := min (t / (t + mixedLpTwoDist x t)) (s / (s + mixedLpTwoDist y s))
    have hm_nn : 0 ≤ m := le_min (div_nonneg ht.le hdt.le) (div_nonneg hs.le hds.le)
    have hmt : m * (t + mixedLpTwoDist x t) ≤ t := (le_div_iff₀ hdt).mp (min_le_left _ _)
    have hms : m * (s + mixedLpTwoDist y s) ≤ s := (le_div_iff₀ hds).mp (min_le_right _ _)
    have htri := mul_le_mul_of_nonneg_left (mixedLpTwoDist_triangle x y t s) hm_nn
    rw [le_div_iff₀ hdts]
    linarith
  mu_continuousOn x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t / (t + mixedLpTwoDist x t)) (Set.Ioi 0) := by
      refine ContinuousOn.div continuousOn_id (continuousOn_id.add ?_) fun t ht ↦ ?_
      · exact (continuous_const.add
          (continuous_const.max (continuous_const.sub continuous_id))).continuousOn
      · have hpos : 0 < t := ht
        linarith [mixedLpTwoDist_nonneg x t]
    refine hcont.congr fun t ht ↦ ?_
    have hpos : 0 < t := ht
    simp [mixedLpTwoMu, not_le.mpr hpos]
  mu_tendsto_atTop x := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 - lpTwoSupNorm x / (t + lpTwoSupNorm x))
        Filter.atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      exact Filter.tendsto_atTop_add_const_right Filter.atTop _ Filter.tendsto_id
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 ‖x‖)] with t ht
    have ht_pos : 0 < t := (le_max_left 0 ‖x‖).trans_lt ht
    have ht_norm : ‖x‖ ≤ t := ((le_max_right 0 ‖x‖).trans_lt ht).le
    have hmax : max 0 (‖x‖ - t) = 0 := max_eq_left (sub_nonpos.mpr ht_norm)
    have hden : t + lpTwoSupNorm x ≠ 0 := by linarith [lpTwoSupNorm_nonneg x]
    simp only [mixedLpTwoMu, not_le.mpr ht_pos, ↓reduceIte, mixedLpTwoDist, hmax, add_zero]
    field_simp [hden]
    ring
  mu_tendsto_nhdsWithin_zero x hx := by
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun t : ℝ ↦ t / (t + ‖x‖ / 2)) ?_ ?_ ?_
    · have hden0 : (0 : ℝ) + ‖x‖ / 2 ≠ 0 := by linarith
      have h0 : (0 : ℝ) / ((0 : ℝ) + ‖x‖ / 2) = 0 := zero_div _
      conv_rhs => rw [← h0]
      exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) hden0).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
      simp only [mixedLpTwoMu, not_le.mpr ht_pos, ↓reduceIte]
      exact div_nonneg ht_pos.le hden.le
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Iio (half_pos hnorm_pos)))] with
        t ⟨ht_pos, ht_lt⟩
      have hpos : 0 < t := ht_pos
      have hlt : t < ‖x‖ / 2 := ht_lt
      have hd_ge : ‖x‖ / 2 ≤ mixedLpTwoDist x t := by
        have hsup := lpTwoSupNorm_nonneg x
        have hmax : ‖x‖ - t ≤ max 0 (‖x‖ - t) := le_max_right 0 _
        dsimp only [mixedLpTwoDist]
        linarith
      simp only [mixedLpTwoMu, not_le.mpr hpos, ↓reduceIte]
      exact div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)
  nu_nonneg x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hnn : 0 ≤ mixedLpTwoDist x t := mixedLpTwoDist_nonneg x t
    simp only [mixedLpTwoNu, hnot, ↓reduceIte]
    exact div_nonneg hnn (by linarith)
  nu_lt_one x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoNu, hnot, ↓reduceIte]
    rw [div_lt_one hden]
    linarith
  nu_eq_zero_iff x {t} ht := by
    have hnot : ¬ t ≤ 0 := not_le.mpr ht
    have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    simp only [mixedLpTwoNu, hnot, ↓reduceIte, div_eq_zero_iff]
    refine ⟨fun h ↦ eq_zero_of_mixedLpTwoDist_eq_zero (h.resolve_right hden.ne'), fun h ↦ ?_⟩
    subst h
    exact Or.inl (mixedLpTwoDist_eq_zero_of_zero t ht)
  nu_smul α hα x {t} ht := by
    have hα_pos : 0 < |α| := abs_pos.mpr hα
    have hdiv : 0 < t / |α| := div_pos ht hα_pos
    simp only [mixedLpTwoNu, not_le.mpr ht, not_le.mpr hdiv, ↓reduceIte,
      mixedLpTwoDist_smul hα x]
    field_simp [hα_pos.ne']
  nu_triangle x y {s t} hs ht := by
    have hts : 0 < s + t := add_pos hs ht
    have hdt : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
    have hds : 0 < s + mixedLpTwoDist y s := by linarith [mixedLpTwoDist_nonneg y s]
    have hdts : 0 < (t + s) + mixedLpTwoDist (x + y) (t + s) := by
      linarith [mixedLpTwoDist_nonneg (x + y) (t + s)]
    simp only [SNorm.coe_godel, mixedLpTwoNu, not_le.mpr ht, not_le.mpr hs, not_le.mpr hts,
      ↓reduceIte]
    set m : ℝ := max (mixedLpTwoDist x t / (t + mixedLpTwoDist x t))
      (mixedLpTwoDist y s / (s + mixedLpTwoDist y s))
    have hmt : mixedLpTwoDist x t ≤ m * (t + mixedLpTwoDist x t) :=
      (div_le_iff₀ hdt).mp (le_max_left _ _)
    have hms : mixedLpTwoDist y s ≤ m * (s + mixedLpTwoDist y s) :=
      (div_le_iff₀ hds).mp (le_max_right _ _)
    have hm_le_one : m ≤ 1 := max_le ((div_le_one hdt).mpr (by linarith))
      ((div_le_one hds).mpr (by linarith))
    have htri := mixedLpTwoDist_triangle x y t s
    rw [add_comm s t, div_le_iff₀ hdts]
    nlinarith
  nu_continuousOn x := by
    have hcont : ContinuousOn (fun t : ℝ ↦ mixedLpTwoDist x t / (t + mixedLpTwoDist x t))
        (Set.Ioi 0) := by
      have hd : Continuous (fun t : ℝ ↦ mixedLpTwoDist x t) :=
        continuous_const.add (continuous_const.max (continuous_const.sub continuous_id))
      refine ContinuousOn.div hd.continuousOn (continuousOn_id.add hd.continuousOn) fun t ht ↦ ?_
      have hpos : 0 < t := ht
      linarith [mixedLpTwoDist_nonneg x t]
    refine hcont.congr fun t ht ↦ ?_
    have hpos : 0 < t := ht
    simp [mixedLpTwoNu, not_le.mpr hpos]
  nu_tendsto_atTop x := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ lpTwoSupNorm x / (t + lpTwoSupNorm x))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop _ Filter.tendsto_id)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 ‖x‖)] with t ht
    have ht_pos : 0 < t := (le_max_left 0 ‖x‖).trans_lt ht
    have ht_norm : ‖x‖ ≤ t := ((le_max_right 0 ‖x‖).trans_lt ht).le
    have hmax : max 0 (‖x‖ - t) = 0 := max_eq_left (sub_nonpos.mpr ht_norm)
    simp only [mixedLpTwoNu, not_le.mpr ht_pos, ↓reduceIte, mixedLpTwoDist, hmax, add_zero]
  nu_tendsto_nhdsWithin_zero x hx := by
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ ↦ (‖x‖ / 2) / (t + ‖x‖ / 2)) ?_ tendsto_const_nhds ?_ ?_
    · have hden0 : (0 : ℝ) + ‖x‖ / 2 ≠ 0 := by linarith
      have h1 : (‖x‖ / 2) / ((0 : ℝ) + ‖x‖ / 2) = 1 := by
        rw [zero_add, div_self (half_pos hnorm_pos).ne']
      conv_rhs => rw [← h1]
      exact (continuousAt_const.div (continuousAt_id.add continuousAt_const)
        hden0).continuousWithinAt
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (IsOpen.mem_nhds isOpen_Iio (half_pos hnorm_pos)))] with
        t ⟨ht_pos, ht_lt⟩
      have hpos : 0 < t := ht_pos
      have hlt : t < ‖x‖ / 2 := ht_lt
      have hd_ge : ‖x‖ / 2 ≤ mixedLpTwoDist x t := by
        have hsup := lpTwoSupNorm_nonneg x
        have hmax : ‖x‖ - t ≤ max 0 (‖x‖ - t) := le_max_right 0 _
        dsimp only [mixedLpTwoDist]
        linarith
      have hden1 : 0 < t + ‖x‖ / 2 := by linarith
      have hden2 : 0 < t + mixedLpTwoDist x t := by linarith
      simp only [mixedLpTwoNu, not_le.mpr hpos, ↓reduceIte]
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hden : 0 < t + mixedLpTwoDist x t := by linarith [mixedLpTwoDist_nonneg x t]
      simp only [mixedLpTwoNu, not_le.mpr ht_pos, ↓reduceIte]
      rw [div_le_one hden]
      linarith

private noncomputable def theorem32Seq (m _n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ((1 : ℝ) / ((m : ℝ) + 1)) •
    ∑ i ∈ Finset.range ((m + 1) ^ 2), lp.single (2 : ℝ≥0∞) i (1 : ℝ)

private lemma norm_theorem32Seq (m n : ℕ) : ‖theorem32Seq m n‖ = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum_sq :
      ‖∑ i ∈ Finset.range ((m + 1) ^ 2), lp.single (2 : ℝ≥0∞) i (1 : ℝ)‖ ^ (2 : ℕ) =
        ((m : ℝ) + 1) ^ 2 := by
    have hss := lp.norm_sum_single (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (fun _ : ℕ ↦ (1 : ℝ)) (Finset.range ((m + 1) ^ 2))
    rw [h2] at hss
    simpa only [Real.rpow_two, norm_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hss
  have hsum_norm :
      ‖∑ i ∈ Finset.range ((m + 1) ^ 2), lp.single (2 : ℝ≥0∞) i (1 : ℝ)‖ = (m : ℝ) + 1 := by
    have hnn := norm_nonneg (∑ i ∈ Finset.range ((m + 1) ^ 2), lp.single (2 : ℝ≥0∞) i (1 : ℝ))
    nlinarith [sq_nonneg
      (‖∑ i ∈ Finset.range ((m + 1) ^ 2), lp.single (2 : ℝ≥0∞) i (1 : ℝ)‖ - ((m : ℝ) + 1))]
  dsimp only [theorem32Seq]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hsum_norm, one_div_mul_cancel hm.ne']

private lemma lpTwoSupNorm_theorem32Seq_le (m n : ℕ) :
    lpTwoSupNorm (theorem32Seq m n) ≤ 1 / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  dsimp only [theorem32Seq]
  rw [lpTwoSupNorm_smul, abs_of_pos (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> norm_num

private lemma theorem32Seq_roughIdealTendsto {r : ℝ} (hr : 0 < r) :
    RoughIfnsTendsto (Order.Ideal.cofinal (ℕ × ℕ)) mixedLpTwoMu mixedLpTwoNu
      (fun m n ↦ r • theorem32Seq m n) r 0 := by
  rw [roughIfnsTendsto_cofinal_iff, ifnsRoughTendsto_iff]
  intro ε hε lam hlam
  have hre : 0 < r + ε := by linarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : 0 < ((r + ε) / r) * min (lam / (1 - lam)) ((1 - lam) / lam) :=
    mul_pos (div_pos hre hr) (lt_min (div_pos hlam.1 h1lam) (div_pos h1lam hlam.1))
  rcases Filter.eventually_atTop.mp (hlim (IsOpen.mem_nhds isOpen_Iio hbound)) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have hsup0 : lpTwoSupNorm (theorem32Seq m n) <
      ((r + ε) / r) * min (lam / (1 - lam)) ((1 - lam) / lam) :=
    (lpTwoSupNorm_theorem32Seq_le m n).trans_lt (hN m hm)
  have hsup : lpTwoSupNorm (r • theorem32Seq m n) <
      (r + ε) * min (lam / (1 - lam)) ((1 - lam) / lam) := by
    rw [lpTwoSupNorm_smul, abs_of_pos hr]
    have hmul := mul_lt_mul_of_pos_left hsup0 hr
    have hr_eq : r * (((r + ε) / r) * min (lam / (1 - lam)) ((1 - lam) / lam)) =
        (r + ε) * min (lam / (1 - lam)) ((1 - lam) / lam) := by
      field_simp [hr.ne']
    exact hr_eq ▸ hmul
  have hmax : max 0 (‖r • theorem32Seq m n‖ - (r + ε)) = 0 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_theorem32Seq, mul_one]
    exact max_eq_left (by linarith)
  have hd : mixedLpTwoDist (r • theorem32Seq m n) (r + ε) =
      lpTwoSupNorm (r • theorem32Seq m n) := by
    simp only [mixedLpTwoDist, hmax, add_zero]
  have hd_nn : 0 ≤ mixedLpTwoDist (r • theorem32Seq m n) (r + ε) :=
    mixedLpTwoDist_nonneg _ _
  have hden : 0 < (r + ε) + mixedLpTwoDist (r • theorem32Seq m n) (r + ε) := by linarith
  have hsup1 : lpTwoSupNorm (r • theorem32Seq m n) * (1 - lam) < (r + ε) * lam := by
    have h1 : lpTwoSupNorm (r • theorem32Seq m n) < (r + ε) * (lam / (1 - lam)) :=
      hsup.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hre.le)
    exact (lt_div_iff₀ h1lam).mp (by linarith [mul_div_assoc (r + ε) lam (1 - lam)])
  have hsup2 : lpTwoSupNorm (r • theorem32Seq m n) * lam < (r + ε) * (1 - lam) := by
    have h2 : lpTwoSupNorm (r • theorem32Seq m n) < (r + ε) * ((1 - lam) / lam) :=
      hsup.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hre.le)
    exact (lt_div_iff₀ hlam.1).mp (by linarith [mul_div_assoc (r + ε) (1 - lam) lam])
  simp only [sub_zero, mixedLpTwoMu, mixedLpTwoNu, not_le.mpr hre, ↓reduceIte, hd]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

private lemma two_smul_theorem32Seq_not_roughIdealTendsto {r : ℝ} (hr : 0 < r) :
    ¬ RoughIfnsTendsto (Order.Ideal.cofinal (ℕ × ℕ)) mixedLpTwoMu mixedLpTwoNu
      (fun m n ↦ (2 : ℝ) • (r • theorem32Seq m n)) r 0 := by
  intro hsmul
  rw [roughIfnsTendsto_iff] at hsmul
  have hmem := hsmul (r / 2) (half_pos hr) (1 / 8) ⟨by norm_num, by norm_num⟩
  have huniv :
      {p : ℕ × ℕ | mixedLpTwoMu ((2 : ℝ) • (r • theorem32Seq p.1 p.2) - 0) (r + r / 2) ≤
          1 - 1 / 8 ∨
        1 / 8 ≤ mixedLpTwoNu ((2 : ℝ) • (r • theorem32Seq p.1 p.2) - 0) (r + r / 2)} =
        (Set.univ : Set (ℕ × ℕ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_zero]
    left
    have hpos : 0 < r + r / 2 := by linarith
    have hnorm : ‖(2 : ℝ) • (r • theorem32Seq p.1 p.2)‖ = 2 * r := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        Real.norm_of_nonneg hr.le, norm_theorem32Seq]
      ring
    have hd_ge : r / 2 ≤ mixedLpTwoDist ((2 : ℝ) • (r • theorem32Seq p.1 p.2)) (r + r / 2) := by
      have hsup := lpTwoSupNorm_nonneg ((2 : ℝ) • (r • theorem32Seq p.1 p.2))
      have hmax : r / 2 ≤ max 0 (‖(2 : ℝ) • (r • theorem32Seq p.1 p.2)‖ - (r + r / 2)) := by
        rw [hnorm]
        exact le_max_of_le_right (by linarith)
      dsimp only [mixedLpTwoDist]
      linarith
    have hden : 0 < (r + r / 2) +
        mixedLpTwoDist ((2 : ℝ) • (r • theorem32Seq p.1 p.2)) (r + r / 2) := by
      linarith
    simp only [mixedLpTwoMu, not_le.mpr hpos, ↓reduceIte]
    rw [div_le_iff₀ hden]
    linarith
  rw [huniv] at hmem
  exact (isStronglyAdmissible_cofinal.isProper).top_notMem hmem

/-- Counterexample to Theorem 3.2(1) (`main.tex` line 292): in a genuine Saadati–Park
intuitionistic fuzzy normed space on `lp (fun _ : ℕ ↦ ℝ) 2` with the strongly admissible
cofinality ideal `Order.Ideal.cofinal (ℕ × ℕ)`, for every `r > 0` adding two `r`-rough
sequences with `r`-rough limit `0` produces a sequence whose `r`-rough limit set does not contain
`0 + 0`. -/
theorem theorem32_part1_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (μ ν : X → ℝ → ℝ)
      (T : TNorm) (S : SNorm) (I₂ : Order.Ideal (Set (ℕ × ℕ))),
      IsIntuitionisticFuzzyNorm μ ν T S ∧
      IsStronglyAdmissible I₂ ∧
      ∀ r : ℝ, 0 < r → ∃ x y : ℕ → ℕ → X,
        RoughIfnsTendsto I₂ μ ν x r 0 ∧
        RoughIfnsTendsto I₂ μ ν y r 0 ∧
        ¬ RoughIfnsTendsto I₂ μ ν (fun m n ↦ x m n + y m n) r (0 + 0) := by
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance,
    mixedLpTwoMu, mixedLpTwoNu, TNorm.godel, SNorm.godel,
    Order.Ideal.cofinal (ℕ × ℕ),
    isIntuitionisticFuzzyNorm_mixedLpTwo, isStronglyAdmissible_cofinal, fun r hr ↦ ?_⟩
  refine ⟨fun m n ↦ r • theorem32Seq m n, fun m n ↦ r • theorem32Seq m n,
    theorem32Seq_roughIdealTendsto hr, theorem32Seq_roughIdealTendsto hr, ?_⟩
  have hsum_eq : (fun m n ↦ r • theorem32Seq m n + r • theorem32Seq m n) =
      (fun m n ↦ (2 : ℝ) • (r • theorem32Seq m n)) := by
    ext m n
    rw [← two_smul ℝ (r • theorem32Seq m n)]
  rw [hsum_eq, add_zero]
  exact two_smul_theorem32Seq_not_roughIdealTendsto hr

/-- Counterexample to Theorem 3.2(2) (`main.tex` line 293): in a genuine Saadati–Park
intuitionistic fuzzy normed space on `lp (fun _ : ℕ ↦ ℝ) 2` with the strongly admissible
cofinality ideal `Order.Ideal.cofinal (ℕ × ℕ)`, for every `r > 0` scaling an `r`-rough sequence
with `r`-rough limit `0` by `k = 2 ≠ 0` yields a sequence whose `r`-rough limit set does not
contain `2 • 0`. -/
theorem theorem32_part2_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (μ ν : X → ℝ → ℝ)
      (T : TNorm) (S : SNorm) (I₂ : Order.Ideal (Set (ℕ × ℕ))),
      IsIntuitionisticFuzzyNorm μ ν T S ∧
      IsStronglyAdmissible I₂ ∧
      ∀ r : ℝ, 0 < r → ∃ x : ℕ → ℕ → X,
        RoughIfnsTendsto I₂ μ ν x r 0 ∧
        (2 : ℝ) ≠ 0 ∧
        ¬ RoughIfnsTendsto I₂ μ ν (fun m n ↦ (2 : ℝ) • x m n) r ((2 : ℝ) • 0) := by
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance,
    mixedLpTwoMu, mixedLpTwoNu, TNorm.godel, SNorm.godel,
    Order.Ideal.cofinal (ℕ × ℕ),
    isIntuitionisticFuzzyNorm_mixedLpTwo, isStronglyAdmissible_cofinal, fun r hr ↦ ?_⟩
  refine ⟨fun m n ↦ r • theorem32Seq m n, theorem32Seq_roughIdealTendsto hr, by norm_num, ?_⟩
  rw [smul_zero]
  exact two_smul_theorem32Seq_not_roughIdealTendsto hr

/-- Sharp repair of Theorem 3.2(1): if `x` and `y` are rough `I₂`-convergent to `ξ` and `η` of
roughnesses `r₁ ≥ 0` and `r₂ ≥ 0`, then `x + y` is rough `I₂`-convergent to `ξ + η` of roughness
`r₁ + r₂`. -/
theorem theorem32_part1_repair {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm} (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x y : ℕ → ℕ → X} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) {ξ η : X}
    (hx : RoughIfnsTendsto I₂ μ ν x r₁ ξ) (hy : RoughIfnsTendsto I₂ μ ν y r₂ η) :
    RoughIfnsTendsto I₂ μ ν (fun m n ↦ x m n + y m n) (r₁ + r₂) (ξ + η) := by
  rw [roughIfnsTendsto_iff] at hx hy ⊢
  intro ε hε lam hlam
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  have ht₁ : 0 < r₁ + ε / 2 := by linarith
  have ht₂ : 0 < r₂ + ε / 2 := by linarith
  have hA := hx (ε / 2) hε₂ s hs
  have hB := hy (ε / 2) hε₂ s hs
  refine I₂.lower (fun p hp ↦ ?_) (I₂.sup_mem hA hB)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
  by_contra hnot
  push Not at hnot
  have hpair := htri (x p.1 p.2 - ξ) (y p.1 p.2 - η) ht₁ ht₂
  have hvec : (x p.1 p.2 - ξ) + (y p.1 p.2 - η) = (x p.1 p.2 + y p.1 p.2) - (ξ + η) := by abel
  have hrad : (r₁ + ε / 2) + (r₂ + ε / 2) = (r₁ + r₂) + ε := by ring
  rw [hvec, hrad] at hpair
  rcases hp with hmu | hnu
  · exact not_lt.mpr hmu (hpair.1 hnot.1.1 hnot.2.1)
  · exact not_lt.mpr hnu (hpair.2 hnot.1.2 hnot.2.2)

/-- Equal-radius specialization of `theorem32_part1_repair` with roughness `r + r`. -/
theorem theorem32_part1_same_radius {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm} (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x y : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r) {ξ η : X}
    (hx : RoughIfnsTendsto I₂ μ ν x r ξ) (hy : RoughIfnsTendsto I₂ μ ν y r η) :
    RoughIfnsTendsto I₂ μ ν (fun m n ↦ x m n + y m n) (r + r) (ξ + η) :=
  theorem32_part1_repair h hr hr hx hy

/-- Sharp repair of Theorem 3.2(2): if `x` is rough `I₂`-convergent to `ξ` of roughness `r ≥ 0`
and `k ≠ 0`, then `k • x` is rough `I₂`-convergent to `k • ξ` of roughness `|k| * r`. -/
theorem theorem32_part2_repair {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm} (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 ≤ r)
    {k : ℝ} (hk : k ≠ 0) {ξ : X}
    (hx : RoughIfnsTendsto I₂ μ ν x r ξ) :
    RoughIfnsTendsto I₂ μ ν (fun m n ↦ k • x m n) (|k| * r) (k • ξ) := by
  rw [roughIfnsTendsto_iff] at hx ⊢
  intro ε hε lam hlam
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hε' : 0 < ε / |k| := div_pos hε hk_abs
  have hrad_pos : 0 < |k| * r + ε := by positivity
  have hdiv : (|k| * r + ε) / |k| = r + ε / |k| := by
    field_simp [hk_abs.ne']
  have hset :
      {p : ℕ × ℕ | μ (k • x p.1 p.2 - k • ξ) (|k| * r + ε) ≤ 1 - lam ∨
        lam ≤ ν (k • x p.1 p.2 - k • ξ) (|k| * r + ε)} =
        {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε / |k|) ≤ 1 - lam ∨
          lam ≤ ν (x p.1 p.2 - ξ) (r + ε / |k|)} := by
    ext p
    simp only [Set.mem_ofPred_eq, ← smul_sub, h.mu_smul k hk _ hrad_pos,
      h.nu_smul k hk _ hrad_pos, hdiv]
  rw [hset]
  exact hx (ε / |k|) hε' lam hlam

end Theorem32

/-! ### Theorems 3.3–3.6: Closedness, Convexity, Approximation, and Diameter Bound -/

section TopologicalAndGeometricProperties

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- Theorem 3.3 (, `main.tex` lines 306–308): for any `0 ≤ r`, the rough
`I₂`-limit set `roughIdealLimitSet I₂ μ ν x r` is closed in `ifnsTopology μ ν`. -/
theorem theorem33_isClosed_roughIdealLimitSet (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    @IsClosed X (ifnsTopology μ ν) (roughIdealLimitSet I₂ μ ν x r) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  rw [← isOpen_compl_iff, isOpen_ifnsTopology_iff h]
  intro y₀ hy₀
  rw [Set.mem_compl_iff, mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hy₀
  push Not at hy₀
  rcases hy₀ with ⟨ε, hε, lam, hlam, hnot_mem⟩
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hrε₂ : 0 < r + ε / 2 := by linarith
  refine ⟨ε / 2, hε₂, s, hs, fun z hz hzL ↦ hnot_mem ?_⟩
  rw [mem_ifnsBall_iff] at hz
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hzL
  have hP :
      {p : ℕ × ℕ | μ (x p.1 p.2 - z) (r + ε / 2) ≤ 1 - s ∨
        s ≤ ν (x p.1 p.2 - z) (r + ε / 2)} ∈ I₂ :=
    hzL (ε / 2) hε₂ s hs
  refine I₂.lower (fun p hp ↦ ?_) hP
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra hnot
  push Not at hnot
  have hpair := htri (x p.1 p.2 - z) (z - y₀) hrε₂ hε₂
  have hvec : (x p.1 p.2 - z) + (z - y₀) = x p.1 p.2 - y₀ := by abel
  have hrad : (r + ε / 2) + ε / 2 = r + ε := by ring
  rw [hvec, hrad] at hpair
  rcases hp with hmu | hnu
  · exact not_lt.mpr hmu (hpair.1 hnot.1 hz.1)
  · exact not_lt.mpr hnu (hpair.2 hnot.2 hz.2)

/-- Theorem 3.4 (`main.tex` lines 314–316): for any `0 ≤ r`, the rough `I₂`-limit set
`roughIdealLimitSet I₂ μ ν x r` is convex over `ℝ`. -/
theorem theorem34_convex_roughIdealLimitSet (h : IsIntuitionisticFuzzyNorm μ ν T S)
    (I₂ : Order.Ideal (Set (ℕ × ℕ))) (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ (roughIdealLimitSet I₂ μ ν x r) := by
  rw [convex_iff_forall_pos]
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hx₁ hx₂ ⊢
  intro ε hε lam hlam
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hre : 0 < r + ε := by linarith
  have ht₁ : 0 < a * (r + ε) := mul_pos ha hre
  have ht₂ : 0 < b * (r + ε) := mul_pos hb hre
  have hH := hx₁ ε hε s hs
  have hT := hx₂ ε hε s hs
  refine I₂.lower (fun p hp ↦ ?_) (I₂.sup_mem hH hT)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
  by_contra hnot
  push Not at hnot
  have hdiv₁ : (a * (r + ε)) / |a| = r + ε := by
    rw [abs_of_pos ha]
    field_simp [ha.ne']
  have hdiv₂ : (b * (r + ε)) / |b| = r + ε := by
    rw [abs_of_pos hb]
    field_simp [hb.ne']
  have hmu₁ : 1 - s < μ (a • (x p.1 p.2 - x₁)) (a * (r + ε)) := by
    rw [h.mu_smul a ha.ne' _ ht₁, hdiv₁]
    exact hnot.1.1
  have hnu₁ : ν (a • (x p.1 p.2 - x₁)) (a * (r + ε)) < s := by
    rw [h.nu_smul a ha.ne' _ ht₁, hdiv₁]
    exact hnot.1.2
  have hmu₂ : 1 - s < μ (b • (x p.1 p.2 - x₂)) (b * (r + ε)) := by
    rw [h.mu_smul b hb.ne' _ ht₂, hdiv₂]
    exact hnot.2.1
  have hnu₂ : ν (b • (x p.1 p.2 - x₂)) (b * (r + ε)) < s := by
    rw [h.nu_smul b hb.ne' _ ht₂, hdiv₂]
    exact hnot.2.2
  have hpair := htri (a • (x p.1 p.2 - x₁)) (b • (x p.1 p.2 - x₂)) ht₁ ht₂
  have hvec :
      a • (x p.1 p.2 - x₁) + b • (x p.1 p.2 - x₂) = x p.1 p.2 - (a • x₁ + b • x₂) := by
    calc
      a • (x p.1 p.2 - x₁) + b • (x p.1 p.2 - x₂) =
          (a + b) • x p.1 p.2 - (a • x₁ + b • x₂) := by
        rw [smul_sub, smul_sub, add_smul]
        abel
      _ = x p.1 p.2 - (a • x₁ + b • x₂) := by rw [hab, one_smul]
  have hrad : a * (r + ε) + b * (r + ε) = r + ε := by
    calc
      a * (r + ε) + b * (r + ε) = (a + b) * (r + ε) := by ring
      _ = r + ε := by rw [hab, one_mul]
  rw [hvec, hrad] at hpair
  rcases hp with hmu | hnu
  · exact not_lt.mpr hmu (hpair.1 hmu₁ hmu₂)
  · exact not_lt.mpr hnu (hpair.2 hnu₁ hnu₂)

/-- Theorem 3.5 (`main.tex` lines 323–325): if `x` is within fuzzy radius `r > 0` of an
`I₂`-convergent sequence `y` with `I₂`-limit `β`, then `x` is rough `I₂`-convergent to `β` of
roughness `r`. -/
theorem theorem35_roughIdealTendsto_of_idealTendsto_near (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 < r) {β : X}
    (hex : ∃ y : ℕ → ℕ → X, IfnsIdealTendsto I₂ μ ν y β ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ m n : ℕ,
        1 - lam < μ (x m n - y m n) r ∧ ν (x m n - y m n) r < lam) :
    RoughIfnsTendsto I₂ μ ν x r β := by
  rcases hex with ⟨y, hy, hnear⟩
  rw [ifnsIdealTendsto_iff] at hy
  rw [roughIfnsTendsto_iff]
  intro ε hε lam hlam
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  have hP := hy ε hε s hs
  refine I₂.lower (fun p hp ↦ ?_) hP
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra hnot
  push Not at hnot
  have hpair := htri (x p.1 p.2 - y p.1 p.2) (y p.1 p.2 - β) hr hε
  have hvec : (x p.1 p.2 - y p.1 p.2) + (y p.1 p.2 - β) = x p.1 p.2 - β := sub_add_sub_cancel _ _ _
  rw [hvec] at hpair
  have hn := hnear s hs p.1 p.2
  rcases hp with hmu | hnu
  · exact not_lt.mpr hmu (hpair.1 hn.1 hnot.1)
  · exact not_lt.mpr hnu (hpair.2 hn.2 hnot.2)

/-- Theorem 3.6 (`main.tex` lines 331–333): for `I₂` proper, `r > 0`, `m > 2`, and
`lam ∈ (0, 1)`, no two points `β₁, β₂` in `roughIdealLimitSet I₂ μ ν x r` can satisfy
`μ (β₁ - β₂) (m * r) ≤ 1 - lam` and `lam ≤ ν (β₁ - β₂) (m * r)`. -/
theorem theorem36_roughIdealLimitSet_diameter_bound (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} (hI₂ : I₂.IsProper) (x : ℕ → ℕ → X)
    {r m : ℝ} (hr : 0 < r) (hm : 2 < m) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ β₁ ∈ roughIdealLimitSet I₂ μ ν x r, ∃ β₂ ∈ roughIdealLimitSet I₂ μ ν x r,
      μ (β₁ - β₂) (m * r) ≤ 1 - lam ∧ lam ≤ ν (β₁ - β₂) (m * r) := by
  rintro ⟨β₁, hβ₁, β₂, hβ₂, hmu_le, _⟩
  rw [mem_roughIdealLimitSet_iff, roughIfnsTendsto_iff] at hβ₁ hβ₂
  rcases h.triangle_lt hlam with ⟨s, hs, htri⟩
  set ε : ℝ := m * r - 2 * r
  have hε : 0 < ε := by
    dsimp only [ε]
    nlinarith
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hrε₂ : 0 < r + ε / 2 := by linarith
  have hA := hβ₁ (ε / 2) hε₂ s hs
  have hB := hβ₂ (ε / 2) hε₂ s hs
  have hAB :
      {p : ℕ × ℕ | μ (x p.1 p.2 - β₁) (r + ε / 2) ≤ 1 - s ∨
          s ≤ ν (x p.1 p.2 - β₁) (r + ε / 2)} ∪
        {p : ℕ × ℕ | μ (x p.1 p.2 - β₂) (r + ε / 2) ≤ 1 - s ∨
          s ≤ ν (x p.1 p.2 - β₂) (r + ε / 2)} ≠
        (Set.univ : Set (ℕ × ℕ)) := by
    intro huniv
    have htop : (⊤ : Set (ℕ × ℕ)) ∈ I₂ := by
      rw [Set.top_eq_univ, ← huniv]
      exact I₂.sup_mem hA hB
    exact hI₂.top_notMem htop
  rcases (Set.ne_univ_iff_exists_notMem _).mp hAB with ⟨p, hp⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hp
  have hmu₁ : 1 - s < μ (β₁ - x p.1 p.2) (r + ε / 2) := by
    rw [h.mu_sub_comm β₁ (x p.1 p.2) hrε₂]
    exact hp.1.1
  have hpair := htri (β₁ - x p.1 p.2) (x p.1 p.2 - β₂) hrε₂ hrε₂
  have hvec : (β₁ - x p.1 p.2) + (x p.1 p.2 - β₂) = β₁ - β₂ := sub_add_sub_cancel _ _ _
  have hrad : (r + ε / 2) + (r + ε / 2) = m * r := by
    dsimp only [ε]
    ring
  rw [hvec, hrad] at hpair
  exact not_lt.mpr hmu_le (hpair.1 hmu₁ hp.2.1)

end TopologicalAndGeometricProperties

end Papers.arxiv_2303_13970
