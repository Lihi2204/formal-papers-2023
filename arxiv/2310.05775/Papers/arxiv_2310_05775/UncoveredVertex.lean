module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Zixuan Xu, "Essential Covers of the Hypercube require many Hyperplanes",
arXiv:2310.05775, https://arxiv.org/abs/2310.05775 (DOI: 10.1017/s0963548324000257). Original
paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_05775/README.md. -/

public import Papers.arxiv_2310_05775.MatrixDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finding an Uncovered Vertex from a Structured Matrix Decomposition

Formalization of Proposition `\label{prop:find-vertex}` (`outline.tex`) and Section 4
(`\label{sec:find-vertex}`, `find-vertex.tex`) of Lisa Sauermann and Zixuan Xu,
*Essential Covers of the Hypercube require many Hyperplanes* (`arXiv:2310.05775`):
given a structured decomposition $K_1 \sqcup K_2 \sqcup K_3 = [k]$, $N_1 \sqcup N_2 = [n]$ of the
coefficient matrix of an essential cover with $k \le n$ and $n \ge 2$, one deterministically fixes
the $N_2$-coordinates to avoid every hyperplane in $K_1$ and chooses biased random $\{\pm 1\}$
signs on $N_1$ via Bang's $\ell_\infty$ plank corollary so that each hyperplane in $K_2 \cup K_3$
is hit with probability at most $1 / (2n)$, yielding an uncovered vertex by a union bound.

## Main declarations

- `SignCube.K₁_ne_univ_of_isEssentialCover`: $K_1 \neq [k]$ for any structured decomposition of an
  essential cover.
- `SignCube.exists_sign_avoiding_K₁`: deterministic choice of $\tilde{w} \in \{\pm 1\}^{N_2}$
  avoiding all hyperplanes in $K_1$.
- `SignCube.bang_plank_prob_vector`: application of Bang's $\ell_\infty$ plank corollary to $V'$
  producing $y \in [-1/3, 1/3]^{N_1}$ and coordinate probabilities $p \in [1/3, 2/3]^{N_1}$.
- `SignCube.measureReal_avoid_K₂_le`: Hoeffding probability bound $\le 1 / (2n)$ for hitting a
  rescaled hyperplane in $K_2$.
- `SignCube.measureReal_avoid_K₃_le`: many-magnitudes anti-concentration probability bound
  $\le 1 / (2n)$ for hitting a hyperplane in $K_3$.
- `SignCube.exists_not_covered_of_structuredDecomposition`: general uncovered-vertex existence
  theorem from a structured decomposition together with an $N_2$-assignment avoiding $K_1$ and
  $k \le n$.
- `SignCube.exists_not_covered_of_structuredDecomposition_witness`: concrete non-vacuity witness on
  $k = 2$, $n = 1000$ instantiating `SignCube.exists_not_covered_of_structuredDecomposition`.
- `SignCube.exists_uncovered_vertex_of_decomposition`: main Section 4 theorem.

## Source correspondence

Corresponds to Proposition `\label{prop:find-vertex}` (`outline.tex`)
and Section `\label{sec:find-vertex}` (`find-vertex.tex`):

- `SignCube.K₁_ne_univ_of_isEssentialCover`: `find-vertex.tex:9` ($K_1 \neq [k]$).
- `SignCube.exists_sign_avoiding_K₁`: `\label{lem:fix-N1}` (`find-vertex.tex:13-21`).
- `SignCube.bang_plank_prob_vector`: Bang plank separation and biased product distribution
  `\label{eq:def-w}` (`find-vertex.tex:24-28`).
- `SignCube.measureReal_avoid_K₂_le`: `\label{claim:avoid-K2}` (`find-vertex.tex:32-53`).
- `SignCube.measureReal_avoid_K₃_le`: many-magnitudes probability bound (`find-vertex.tex:56-57`).
- `SignCube.exists_uncovered_vertex_of_decomposition`: `\label{prop:find-vertex}`
  (`outline.tex:62-64`, proved in `find-vertex.tex:6-63`).

## Formalization Notes

None.
-/

@[expose] public section

namespace SignCube

/-! ### Deterministic Coordinate Fixing on `N₂` -/

section DeterministicFix

/-- In a structured decomposition of an essential cover, the zero-block row subset `K₁` cannot be
all of `Finset.univ`. -/
theorem K₁_ne_univ_of_isEssentialCover {k n : ℕ} {v : Fin k → Fin n → ℝ} {μ : Fin k → ℝ}
    (hcov : IsEssentialCover v μ) {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂) :
    K₁ ≠ Finset.univ := by
  obtain ⟨j₀, hj₀⟩ := hdec.N₁_nonempty
  obtain ⟨i₀, hi₀⟩ := hcov.exists_entry_ne_zero j₀
  intro hK₁
  have hi₀_mem : i₀ ∈ K₁ := by
    rw [hK₁]
    exact Finset.mem_univ i₀
  exact hi₀ (hdec.K₁_N₁_zero i₀ hi₀_mem j₀ hj₀)

/-- Given an essential cover `(v, μ)` with a structured decomposition `(K₁, K₂, K₃, N₁, N₂)`,
there exists a partial sign assignment `wtilde : N₂ → Bool` such that every extension
`w : Fin n → Bool` agreeing with `wtilde` on `N₂` avoids every hyperplane `i ∈ K₁`. -/
theorem exists_sign_avoiding_K₁ {k n : ℕ} {v : Fin k → Fin n → ℝ} {μ : Fin k → ℝ}
    (hcov : IsEssentialCover v μ) {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂) :
    ∃ wtilde : N₂ → Bool,
      ∀ w : Fin n → Bool, (∀ j : N₂, w j.1 = wtilde j) → ∀ i ∈ K₁, v i ⬝ᵥ vertex w ≠ μ i := by
  have hK₁_ne : K₁ ≠ Finset.univ := K₁_ne_univ_of_isEssentialCover hcov hdec
  have hex_not : ∃ i₀ : Fin k, i₀ ∉ K₁ := by
    by_contra hall
    push Not at hall
    exact hK₁_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex_not
  obtain ⟨x, _, hx_uniq⟩ := hcov.exists_unique_vertex i₀
  refine ⟨fun j ↦ x j.1, fun w hw i hi ↦ ?_⟩
  have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
  have hdot : v i ⬝ᵥ vertex w = v i ⬝ᵥ vertex x := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_un : j ∈ N₁ ∪ N₂ := by
      rw [hdec.union_N_eq_univ]
      exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj_un with hj₁ | hj₂
    · rw [hdec.K₁_N₁_zero i hi j hj₁, zero_mul, zero_mul]
    · rw [vertex_apply, vertex_apply, hw ⟨j, hj₂⟩]
  rw [hdot]
  exact hx_uniq i hne

end DeterministicFix

/-! ### Probabilistic Avoidance on `N₁` for `K₂` and `K₃` -/

section ProbabilisticAvoidance

open MeasureTheory ProbabilityTheory

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private lemma two_div_cube_le_one_div_two_mul {n : ℕ} (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 3 ≤ 1 / (2 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma one_div_sq_le_one_div_two_mul {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma two_thirds_pow_five_le_exp_neg_two :
    (2 / 3 : ℝ) ^ (5 : ℝ) ≤ Real.exp (-2) := by
  have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < (2.72 : ℝ) ^ 2 := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h2]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
  have hexp2_lt : Real.exp 2 < (3 / 2 : ℝ) ^ 5 := lt_trans hexp2 (by norm_num)
  have hinv : ((3 / 2 : ℝ) ^ 5)⁻¹ ≤ (Real.exp 2)⁻¹ :=
    inv_anti₀ (Real.exp_pos 2) hexp2_lt.le
  rw [← Real.exp_neg] at hinv
  have h23 : (2 / 3 : ℝ) ^ (5 : ℝ) = ((3 / 2 : ℝ) ^ 5)⁻¹ := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact h23.trans_le hinv

/-- Given `2 ≤ n` and a matrix `V' : Matrix K₂ N₁ ℝ` with unit `ℓ₂`-norm rows and column
`ℓ₁`-norms bounded by `(60 * Real.log n) ^ (-(1 / 2 : ℝ))`, Bang's $\ell_\infty$ plank corollary
produces `y : N₁ → ℝ` with `|y j| ≤ 1 / 3` and `Real.sqrt (6 * Real.log n) ≤ |V' i ⬝ᵥ y - μ' i|`,
together with biased probabilities `p : N₁ → unitInterval` given by `(p j : ℝ) = (1 + y j) / 2`
lying in `[1 / 3, 2 / 3]`. -/
theorem bang_plank_prob_vector {k n : ℕ} (hn : 2 ≤ n)
    {K₂ : Finset (Fin k)} {N₁ : Finset (Fin n)} (V' : Matrix K₂ N₁ ℝ)
    (hrow : ∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1)
    (hcol : ∀ j : N₁, ∑ i : K₂, |V' i j| ≤ (60 * Real.log n) ^ (-(1 / 2 : ℝ)))
    (μ' : K₂ → ℝ) :
    ∃ (y : N₁ → ℝ) (p : N₁ → unitInterval),
      (∀ j : N₁, |y j| ≤ 1 / 3) ∧
      (∀ i : K₂, Real.sqrt (6 * Real.log n) ≤ |V' i ⬝ᵥ y - μ' i|) ∧
      (∀ j : N₁, (p j : ℝ) = (1 + y j) / 2) ∧
      (∀ j : N₁, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le hn
  let θ : ℝ := Real.sqrt (6 * Real.log n)
  have hθ_nonneg : 0 ≤ θ := Real.sqrt_nonneg _
  have hprod_le : θ * (60 * Real.log n) ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 := by
    have hrpow : (60 * Real.log n) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (60 * Real.log n))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hdiv_eq : θ * (Real.sqrt (60 * Real.log n))⁻¹ = Real.sqrt (1 / 10) := by
      rw [← div_eq_mul_inv]
      dsimp only [θ]
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
      field_simp [hlog_ne]
      norm_num
    rw [hrpow, hdiv_eq, Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hcol_bang : ∀ j : N₁, θ * ∑ i : K₂, |V' i j| ≤ 1 / 3 := fun j ↦
    (mul_le_mul_of_nonneg_left (hcol j) hθ_nonneg).trans hprod_le
  obtain ⟨y, hy_abs, hy_sep⟩ :=
    Matrix.exists_linf_le_and_abs_dotProduct_sub_ge V' hθ_nonneg hrow hcol_bang μ'
  let p : N₁ → unitInterval := fun j ↦
    ⟨(1 + y j) / 2, by
      have hyj := abs_le.mp (hy_abs j)
      exact ⟨by linarith, by linarith⟩⟩
  refine ⟨y, p, hy_abs, hy_sep, fun _ ↦ rfl, fun j ↦ ?_⟩
  have hyj := abs_le.mp (hy_abs j)
  dsimp only [p]
  exact ⟨by linarith, by linarith⟩

/-- For any `i : K₂`, under the biased product measure `biasedSignCubeMeasure N₁ p` with
expectations `(p j : ℝ) = (1 + y j) / 2` separated from `μ' i` by `Real.sqrt (6 * Real.log n)`,
Hoeffding's inequality bounds the probability that `V' i ⬝ᵥ vertex w₁ = μ' i` by `1 / (2 * n)`. -/
theorem measureReal_avoid_K₂_le {k n : ℕ} (hn : 2 ≤ n)
    {K₂ : Finset (Fin k)} {N₁ : Finset (Fin n)} (V' : Matrix K₂ N₁ ℝ)
    (hrow : ∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1) (μ' : K₂ → ℝ) (y : N₁ → ℝ)
    (p : N₁ → unitInterval) (hp : ∀ j : N₁, (p j : ℝ) = (1 + y j) / 2)
    (hsep : ∀ i : K₂, Real.sqrt (6 * Real.log n) ≤ |V' i ⬝ᵥ y - μ' i|) (i : K₂) :
    (biasedSignCubeMeasure N₁ p).real {w₁ : N₁ → Bool | V' i ⬝ᵥ vertex w₁ = μ' i} ≤
      1 / (2 * (n : ℝ)) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le hn
  let P : Measure (N₁ → Bool) := biasedSignCubeMeasure N₁ p
  let θ : ℝ := Real.sqrt (6 * Real.log n)
  let Z : N₁ → (N₁ → Bool) → ℝ := fun j w₁ ↦ V' i j * vertex w₁ j
  let a : N₁ → ℝ := fun j ↦ -|V' i j|
  let b : N₁ → ℝ := fun j ↦ |V' i j|
  have hindep0 : iIndepFun (fun (j : N₁) (w₁ : N₁ → Bool) ↦ vertex w₁ j) P := by
    simpa only [vertex_eq_bangSignVec] using iIndepFun_bangSignVec_biasedSignCubeMeasure N₁ p
  have hindep : iIndepFun Z P :=
    hindep0.comp (fun j (t : ℝ) ↦ V' i j * t) (fun _ ↦ measurable_const_mul _)
  have hmeas : ∀ j : N₁, AEMeasurable (Z j) P := fun j ↦ by
    have hZ_eq : Z j =
        (fun b : Bool ↦ V' i j * (if b then (1 : ℝ) else -1)) ∘ (fun w₁ : N₁ → Bool ↦ w₁ j) := by
      ext w₁
      simp [Z, vertex_apply]
    rw [hZ_eq]
    exact (Measurable.of_discrete.comp (measurable_pi_apply j)).aemeasurable
  have hbdd : ∀ j : N₁, ∀ᵐ w₁ ∂P, Z j w₁ ∈ Set.Icc (a j) (b j) := fun j ↦ by
    refine Filter.Eventually.of_forall fun w₁ ↦ ?_
    have habs : |Z j w₁| = |V' i j| := by
      simp only [Z, abs_mul, abs_vertex, mul_one]
    exact abs_le.mp habs.le
  have hint_sum : ∫ w₁', (∑ j : N₁, Z j w₁') ∂P = V' i ⬝ᵥ y := by
    have hint : ∀ j : N₁, Integrable (Z j) P := fun _ ↦ Integrable.of_finite
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_int : ∫ w₁, Z j w₁ ∂P = V' i j * ∫ w₁, vertex w₁ j ∂P :=
      integral_const_mul (V' i j) (fun w₁ ↦ vertex w₁ j)
    have hvertex_int : ∫ w₁, vertex w₁ j ∂P = y j := by
      simp only [vertex_eq_bangSignVec]
      rw [integral_bangSignVec_biasedSignCubeMeasure p j, hp j]
      ring
    rw [hj_int, hvertex_int]
  have hsub : {w₁ : N₁ → Bool | V' i ⬝ᵥ vertex w₁ = μ' i} ⊆
      {w₁ : N₁ → Bool | θ ≤ |∑ j : N₁, Z j w₁ - ∫ w₁', (∑ j : N₁, Z j w₁') ∂P|} := by
    intro w₁ hw₁
    simp only [Set.mem_ofPred_eq] at hw₁ ⊢
    have hsumZ : ∑ j : N₁, Z j w₁ = V' i ⬝ᵥ vertex w₁ := rfl
    rw [hsumZ, hw₁, hint_sum, abs_sub_comm]
    exact hsep i
  have hhoef := hindep.measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc (t := θ)
    hmeas hbdd (Real.sqrt_nonneg _)
  have hdenom : ∑ j : N₁, (b j - a j) ^ 2 = 4 := by
    have hterm : ∀ j : N₁, (b j - a j) ^ 2 = 4 * V' i j ^ 2 := fun j ↦ by
      dsimp only [a, b]
      rw [sub_neg_eq_add, ← two_mul, mul_pow, sq_abs]
      norm_num
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hrow i, mul_one]
  have hθ_sq : θ ^ 2 = 6 * Real.log n := Real.sq_sqrt (by positivity)
  have hexp_eq : 2 * Real.exp (-2 * θ ^ 2 / ∑ j : N₁, (b j - a j) ^ 2) = 2 / (n : ℝ) ^ 3 := by
    rw [hdenom, hθ_sq]
    have harg : -2 * (6 * Real.log n) / 4 = -((3 : ℕ) * Real.log n) := by
      push_cast
      ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), div_eq_mul_inv]
  exact (measureReal_mono hsub).trans
    (hhoef.trans (hexp_eq.trans_le (two_div_cube_le_one_div_two_mul hn)))

/-- For any row `i ∈ K₃` of a structured decomposition with `2 ≤ n` and any bias vector
`p : N₁ → unitInterval` in `[1 / 3, 2 / 3]`, many-magnitudes anti-concentration bounds the
probability that `(fun j : N₁ ↦ v i j.1) ⬝ᵥ vertex w₁ = α` by `1 / (2 * n)` for every `α : ℝ`. -/
theorem measureReal_avoid_K₃_le {k n : ℕ} (hn : 2 ≤ n) {v : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂) {i : Fin k} (hi : i ∈ K₃)
    (p : N₁ → unitInterval) (hp : ∀ j : N₁, (p j : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ))
    (α : ℝ) :
    (biasedSignCubeMeasure N₁ p).real
        {w₁ : N₁ → Bool | (fun j : N₁ ↦ v i j.1) ⬝ᵥ vertex w₁ = α} ≤
      1 / (2 * (n : ℝ)) := by
  classical
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le hn
  let S : ℕ := Nat.ceil (10 * Real.log n)
  let u : N₁ → ℝ := fun j ↦ v i j.1
  have hmag : S ≤ (Real.magnitudeSet (v i) N₁).card := hdec.K₃_magnitudes i hi
  obtain ⟨t, htN₁, ht_card, ht_nz, ht_inj⟩ :=
    (Real.card_magnitudeSet_ge_iff (v i) N₁ S).mp hmag
  let t' : Finset N₁ := Finset.univ.filter (fun j : N₁ ↦ j.1 ∈ t)
  have ht'_img : t'.image Subtype.val = t := by
    ext x
    simp only [t', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨⟨x, htN₁ hx⟩, hx, rfl⟩⟩
  have ht'_card : t'.card = S := by
    rw [← ht_card, ← ht'_img, Finset.card_image_of_injective t' Subtype.coe_injective]
  have ht'_nz : ∀ j ∈ t', u j ≠ 0 := fun j hj ↦
    ht_nz j.1 (Finset.mem_filter.mp hj).2
  have ht'_inj : Set.InjOn (fun j ↦ Real.magnitude (u j)) t' := fun j₁ hj₁ j₂ hj₂ heq ↦
    Subtype.ext (ht_inj (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 heq)
  have hmag_u : S ≤ (Real.magnitudeSet u Finset.univ).card :=
    (Real.card_magnitudeSet_ge_iff u Finset.univ S).mpr
      ⟨t', Finset.subset_univ _, ht'_card, ht'_nz, ht'_inj⟩
  have hset :
      {w₁ : N₁ → Bool | u ⬝ᵥ vertex w₁ = α} =
        {w₁ : N₁ → Bool | u ⬝ᵥ Matrix.bangSignVec w₁ = α} := by
    simp_rw [vertex_eq_bangSignVec]
  have hanti :
      (biasedSignCubeMeasure N₁ p).real {w₁ : N₁ → Bool | u ⬝ᵥ vertex w₁ = α} ≤
        (2 / 3 : ℝ) ^ ((S + 1) / 2) := by
    rw [hset]
    exact measureReal_dotProduct_bangSignVec_eq_le_of_mem_Icc u hmag_u p hp α
  have hexp_ge : 5 * Real.log n ≤ (((S + 1) / 2 : ℕ) : ℝ) := by
    have hceil : 10 * Real.log n ≤ (S : ℝ) := Nat.le_ceil _
    have hnat : S ≤ 2 * ((S + 1) / 2) := by omega
    have hreal : (S : ℝ) ≤ 2 * (((S + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow1 : (2 / 3 : ℝ) ^ ((S + 1) / 2) ≤ (2 / 3 : ℝ) ^ (5 * Real.log n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
  have hpow2 : (2 / 3 : ℝ) ^ (5 * Real.log n) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_mul (by norm_num)]
    calc
      ((2 / 3 : ℝ) ^ (5 : ℝ)) ^ Real.log n
        ≤ (Real.exp (-2)) ^ Real.log n :=
            Real.rpow_le_rpow (by positivity) two_thirds_pow_five_le_exp_neg_two hlog_pos.le
      _ = Real.exp (-2 * Real.log n) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      _ = 1 / (n : ℝ) ^ 2 := by
            rw [show -2 * Real.log n = -(((2 : ℕ) : ℝ) * Real.log n) by push_cast; ring,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  exact hanti.trans (hpow1.trans (hpow2.trans (one_div_sq_le_one_div_two_mul hn)))

end ProbabilisticAvoidance

/-! ### Uncovered Vertex Existence from a Structured Decomposition -/

section MainTheorems

open MeasureTheory ProbabilityTheory

/-- General uncovered-vertex theorem from a structured decomposition: if `2 ≤ n`, `k ≤ n`,
`(v, μ)` admits a structured decomposition `(K₁, K₂, K₃, N₁, N₂)`, and `wtilde : N₂ → Bool`
forces every extension `w` on `Fin n` to avoid all hyperplanes in `K₁`, then there exists
`w : Fin n → Bool` avoiding all `k` hyperplanes `⟨v i, x⟩ = μ i`. -/
theorem exists_not_covered_of_structuredDecomposition {k n : ℕ} (hn : 2 ≤ n)
    (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ)
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂)
    (wtilde : N₂ → Bool)
    (hw₁ : ∀ w : Fin n → Bool, (∀ j : N₂, w j.1 = wtilde j) →
      ∀ i ∈ K₁, v i ⬝ᵥ vertex w ≠ μ i)
    (hk : k ≤ n) :
    ∃ w : Fin n → Bool, ∀ i : Fin k, v i ⬝ᵥ vertex w ≠ μ i := by
  classical
  obtain ⟨c, V', hc_ne, hV'_eq, hV'_row, hV'_col⟩ := hdec.exists_rescaled_K₂
  let μ' : K₂ → ℝ := fun i ↦ c i.1 * (μ i.1 - ∑ j : N₂, v i.1 j.1 * vertex wtilde j)
  obtain ⟨y, p, _, hy_sep, hp_eq, hp_Icc⟩ :=
    bang_plank_prob_vector hn V' hV'_row hV'_col μ'
  let P : Measure (N₁ → Bool) := biasedSignCubeMeasure N₁ p
  let extend : (N₁ → Bool) → (Fin n → Bool) := fun w₁ j ↦
    if hj₁ : j ∈ N₁ then w₁ ⟨j, hj₁⟩
    else if hj₂ : j ∈ N₂ then wtilde ⟨j, hj₂⟩
    else false
  have hextend_N₁ : ∀ (w₁ : N₁ → Bool) (j : N₁), extend w₁ j.1 = w₁ j := fun w₁ j ↦ by
    dsimp only [extend]
    exact dite_eq_left j.2
  have hextend_N₂ : ∀ (w₁ : N₁ → Bool) (j : N₂), extend w₁ j.1 = wtilde j := fun w₁ j ↦ by
    have hj_not₁ : j.1 ∉ N₁ := Finset.disjoint_right.mp hdec.disjoint_N₁_N₂ j.2
    dsimp only [extend]
    rw [dite_eq_right hj_not₁, dite_eq_left j.2]
  have hdot_split : ∀ (i : Fin k) (w₁ : N₁ → Bool),
      v i ⬝ᵥ vertex (extend w₁) =
        (∑ j : N₁, v i j.1 * vertex w₁ j) + (∑ j : N₂, v i j.1 * vertex wtilde j) := by
    intro i w₁
    have hsum_univ : ∑ j : Fin n, v i j * vertex (extend w₁) j =
        (∑ j ∈ N₁, v i j * vertex (extend w₁) j) +
          (∑ j ∈ N₂, v i j * vertex (extend w₁) j) := by
      rw [← Finset.sum_union hdec.disjoint_N₁_N₂, hdec.union_N_eq_univ]
    have hsum₁ : ∑ j ∈ N₁, v i j * vertex (extend w₁) j =
        ∑ j : N₁, v i j.1 * vertex w₁ j := by
      rw [← Finset.sum_coe_sort N₁ (fun j ↦ v i j * vertex (extend w₁) j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vertex_apply, vertex_apply, hextend_N₁ w₁ j]
    have hsum₂ : ∑ j ∈ N₂, v i j * vertex (extend w₁) j =
        ∑ j : N₂, v i j.1 * vertex wtilde j := by
      rw [← Finset.sum_coe_sort N₂ (fun j ↦ v i j * vertex (extend w₁) j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vertex_apply, vertex_apply, hextend_N₂ w₁ j]
    change ∑ j : Fin n, v i j * vertex (extend w₁) j = _
    rw [hsum_univ, hsum₁, hsum₂]
  let E : Fin k → Set (N₁ → Bool) := fun i ↦
    {w₁ : N₁ → Bool | v i ⬝ᵥ vertex (extend w₁) = μ i}
  have hbound_K₂₃ : ∀ i ∈ K₂ ∪ K₃, P.real (E i) ≤ 1 / (2 * (n : ℝ)) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi₂ | hi₃
    · let i₂ : K₂ := ⟨i, hi₂⟩
      have hset_eq : E i = {w₁ : N₁ → Bool | V' i₂ ⬝ᵥ vertex w₁ = μ' i₂} := by
        ext w₁
        simp only [E, Set.mem_ofPred_eq, hdot_split i w₁]
        rw [← mul_right_inj' (hc_ne i hi₂)]
        have hmul_eq : c i * (∑ j : N₁, v i j.1 * vertex w₁ j) = V' i₂ ⬝ᵥ vertex w₁ := by
          rw [Finset.mul_sum]
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← hV'_eq i₂ j]
        rw [mul_add, hmul_eq]
        dsimp only [μ', i₂]
        constructor <;> intro h <;> linarith
      rw [hset_eq]
      exact measureReal_avoid_K₂_le hn V' hV'_row μ' y p hp_eq hy_sep i₂
    · let α : ℝ := μ i - ∑ j : N₂, v i j.1 * vertex wtilde j
      have hset_eq : E i = {w₁ : N₁ → Bool | (fun j : N₁ ↦ v i j.1) ⬝ᵥ vertex w₁ = α} := by
        ext w₁
        simp only [E, Set.mem_ofPred_eq, hdot_split i w₁]
        change (∑ j : N₁, v i j.1 * vertex w₁ j) + (∑ j : N₂, v i j.1 * vertex wtilde j) = μ i ↔
          (∑ j : N₁, v i j.1 * vertex w₁ j) = α
        dsimp only [α]
        constructor <;> intro h <;> linarith
      rw [hset_eq]
      exact measureReal_avoid_K₃_le hn hdec hi₃ p hp_Icc α
  let U : Set (N₁ → Bool) := ⋃ i : ↥(K₂ ∪ K₃), E i.1
  have hunion_lt : P.real U < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcard_le : ((K₂ ∪ K₃).card : ℝ) ≤ (n : ℝ) := by
      have hk_le : (K₂ ∪ K₃).card ≤ k :=
        (Finset.card_le_univ (K₂ ∪ K₃)).trans_eq (Fintype.card_fin k)
      exact_mod_cast hk_le.trans hk
    calc
      P.real U ≤ ∑ i : ↥(K₂ ∪ K₃), P.real (E i.1) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ↥(K₂ ∪ K₃), (1 / (2 * (n : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hbound_K₂₃ i.1 i.2
      _ = ((K₂ ∪ K₃).card : ℝ) * (1 / (2 * (n : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := by gcongr
      _ = 1 / 2 := by
          field_simp [hn_pos.ne']
      _ < 1 := by norm_num
  have hex_good : ∃ w₁ : N₁ → Bool, w₁ ∉ U := by
    by_contra hall
    push Not at hall
    have huniv : U = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv] at hunion_lt
    simp only [P, Measure.real, measure_univ, ENNReal.toReal_one] at hunion_lt
    exact lt_irrefl (1 : ℝ) hunion_lt
  obtain ⟨w₁, hw₁_notMem⟩ := hex_good
  refine ⟨extend w₁, fun i ↦ ?_⟩
  have hi_un : i ∈ K₁ ∪ K₂ ∪ K₃ := by
    rw [hdec.union_K_eq_univ]
    exact Finset.mem_univ i
  rcases Finset.mem_union.mp hi_un with hi₁₂ | hi₃
  · rcases Finset.mem_union.mp hi₁₂ with hi₁ | hi₂
    · exact hw₁ (extend w₁) (hextend_N₂ w₁) i hi₁
    · have hi₂₃ : i ∈ K₂ ∪ K₃ := Finset.mem_union_left K₃ hi₂
      intro heq
      exact hw₁_notMem (Set.mem_iUnion.mpr ⟨⟨i, hi₂₃⟩, heq⟩)
  · have hi₂₃ : i ∈ K₂ ∪ K₃ := Finset.mem_union_right K₂ hi₃
    intro heq
    exact hw₁_notMem (Set.mem_iUnion.mpr ⟨⟨i, hi₂₃⟩, heq⟩)

/-- Uncovered-vertex proposition: given an essential cover `(v, μ)` of $\{\pm 1\}^n$ (`2 ≤ n`,
`k ≤ n`) whose coefficient matrix `v` admits a structured decomposition
`HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂`, there exists a vertex `w : Fin n → Bool` avoiding
all `k` hyperplanes `⟨v i, x⟩ = μ i`. -/
theorem exists_uncovered_vertex_of_decomposition {k n : ℕ} (hn : 2 ≤ n)
    (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ) (hcov : IsEssentialCover v μ)
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂) (hk : k ≤ n) :
    ∃ w : Fin n → Bool, ∀ i : Fin k, v i ⬝ᵥ vertex w ≠ μ i := by
  obtain ⟨wtilde, hw₁⟩ := exists_sign_avoiding_K₁ hcov hdec
  exact exists_not_covered_of_structuredDecomposition hn v μ hdec wtilde hw₁ hk

end MainTheorems

/-! ### Non-Vacuity Witness -/

section Witnesses

private lemma sixty_mul_log_thousand_le : 60 * Real.log 1000 ≤ 999 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp7 : (1000 : ℝ) < Real.exp 7 := by
    have hnum : (1000 : ℝ) < (2.7 : ℝ) ^ 7 := by norm_num
    have hpow : (2.7 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have h7 : (Real.exp 1) ^ 7 = Real.exp 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    exact hnum.trans (hpow.trans_eq h7)
  have hlog : Real.log 1000 < 7 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp7
  linarith

/-- Concrete non-vacuity witness instantiating
`SignCube.exists_not_covered_of_structuredDecomposition` on `k = 2`, `n = 1000`, with
`K₁ = {0}`, `K₂ = {1}`, `K₃ = ∅`, `N₁ = Finset.univ.erase 0`, `N₂ = {0}`,
`v 0 = single 0 1`, `v 1 = indicator N₁ (1 / √999)`, `μ = ![1, 0]`, and `wtilde ⟨0, _⟩ = false`. -/
theorem exists_not_covered_of_structuredDecomposition_witness :
    ∃ (v : Fin 2 → Fin 1000 → ℝ) (μ : Fin 2 → ℝ)
      (K₁ K₂ K₃ : Finset (Fin 2)) (N₁ N₂ : Finset (Fin 1000)) (wtilde : N₂ → Bool),
      K₁.Nonempty ∧ K₂.Nonempty ∧ N₂.Nonempty ∧
      HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂ ∧
      (∀ w : Fin 1000 → Bool, (∀ j : N₂, w j.1 = wtilde j) →
        ∀ i ∈ K₁, v i ⬝ᵥ vertex w ≠ μ i) ∧
      ∃ w : Fin 1000 → Bool, ∀ i : Fin 2, v i ⬝ᵥ vertex w ≠ μ i := by
  let K₁ : Finset (Fin 2) := {0}
  let K₂ : Finset (Fin 2) := {1}
  let K₃ : Finset (Fin 2) := ∅
  let N₁ : Finset (Fin 1000) := Finset.univ.erase 0
  let N₂ : Finset (Fin 1000) := {0}
  let v : Fin 2 → Fin 1000 → ℝ := fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j ∈ N₁ then 1 / Real.sqrt 999 else 0)
  let μ : Fin 2 → ℝ := ![1, 0]
  let wtilde : N₂ → Bool := fun _ ↦ false
  have hN₁_ne : N₁.Nonempty :=
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by norm_num), Finset.mem_univ _⟩⟩
  have hN₁_card : N₁.card = 999 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 1000)),
      Finset.card_univ, Fintype.card_fin]
  have hdec : HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂ := by
    rw [hasStructuredDecomposition_iff]
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, hN₁_ne, ?_, ?_, ?_⟩
    · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase 0 _)
    · ext j
      simp only [N₁, N₂, Finset.mem_union, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_singleton, and_true]
      exact iff_true_intro (ne_or_eq j 0)
    · intro i hi j hj
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      simp [v, hi0, hj0]
    · let c : Fin 2 → ℝ := fun _ ↦ 1
      let V' : Matrix K₂ N₁ ℝ := Matrix.of fun i j ↦ c i.1 * v i.1 j.1
      refine ⟨c, V', fun _ _ ↦ one_ne_zero, fun _ _ ↦ rfl, ?_, ?_⟩
      · intro i
        have hi1 : i.1 = 1 := Finset.mem_singleton.mp i.2
        have hterm : ∀ j : N₁, V' i j ^ 2 = (999 : ℝ)⁻¹ := fun j ↦ by
          simp only [V', Matrix.of_apply, c, v, hi1, one_mul, j.2, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, one_div, inv_pow]
          rw [Real.sq_sqrt (by norm_num)]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, hN₁_card, nsmul_eq_mul]
        norm_num
      · intro j
        let i₁ : K₂ := ⟨1, Finset.mem_singleton_self 1⟩
        have hsum1 : ∑ i : K₂, |V' i j| = |V' i₁ j| :=
          Fintype.sum_eq_single i₁ fun i hi ↦
            absurd (Subtype.ext (Finset.mem_singleton.mp i.2)) hi
        have hval : |V' i₁ j| = (Real.sqrt 999)⁻¹ := by
          simp only [V', Matrix.of_apply, c, v, i₁, one_mul, j.2, ↓reduceIte,
            show (1 : Fin 2) ≠ 0 by decide, one_div]
          exact abs_of_pos (by positivity)
        have hrpow : (60 * Real.log ((1000 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) =
            (Real.sqrt (60 * Real.log 1000))⁻¹ := by
          rw [Nat.cast_ofNat, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
        rw [hsum1, hval, hrpow]
        have hlog_pos : 0 < Real.log 1000 := log_pos_of_two_le (by decide)
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt sixty_mul_log_thousand_le)
    · intro i hi
      simp [K₃] at hi
  have hw₁ : ∀ w : Fin 1000 → Bool, (∀ j : N₂, w j.1 = wtilde j) →
      ∀ i ∈ K₁, v i ⬝ᵥ vertex w ≠ μ i := by
    intro w hw i hi
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    have hw0 : w 0 = false := hw ⟨0, Finset.mem_singleton_self 0⟩
    have hdot : v 0 ⬝ᵥ vertex w = v 0 0 * vertex w 0 := by
      change ∑ j : Fin 1000, v 0 j * vertex w j = v 0 0 * vertex w 0
      refine Fintype.sum_eq_single 0 fun j hj ↦ ?_
      simp [v, hj]
    rw [hdot, vertex_apply, hw0]
    simp [v, μ]
    norm_num
  refine ⟨v, μ, K₁, K₂, K₃, N₁, N₂, wtilde, ⟨0, Finset.mem_singleton_self 0⟩,
    ⟨1, Finset.mem_singleton_self 1⟩, ⟨0, Finset.mem_singleton_self 0⟩, hdec, hw₁, ?_⟩
  exact exists_not_covered_of_structuredDecomposition (by norm_num) v μ hdec wtilde hw₁
    (by norm_num)

end Witnesses

end SignCube
