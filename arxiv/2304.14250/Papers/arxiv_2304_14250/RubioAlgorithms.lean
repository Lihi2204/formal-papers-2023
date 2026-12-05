module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_14250.MaximalBounds
public import Papers.arxiv_2304_14250.WeightStructure

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discrete Rubio de Francia Iterated Algorithms and Reverse Factorization

This file develops the primal and dual discrete Rubio de Francia iterated algorithms and the
associated reverse factorization lemmas on `ℕ+` under standard Lean axioms:

1. **Rescaled dual maximal operator**: definition of `rescaledDualMaximal`
   ($Gg = (\mathcal{M}(|g|^{1/\gamma} w) / w)^\gamma$), exact $\ell_{p'/\gamma}(w)$-to-$\ell_{p'}$
   scaling identities, quantitative norm bounds, and boundedness for $0 < \gamma \le 1$ and
   $w \in \mathcal{A}_p$ ($1 < p < \infty$).
2. **Primal discrete Rubio de Francia algorithm**: definition of `rubioAlgo` ($\mathcal{N}h$),
   pointwise convergence, domination $h \le \mathcal{N}h$, norm bound
   $\|\mathcal{N}h\|_{\ell_p(w)} \le 2 \|h\|_{\ell_p(w)}$, maximal eigenbound
   $\mathcal{M}(\mathcal{N}h) \le 2 \|\mathcal{M}\|_{\ell_p(w)} \mathcal{N}h$, and membership
   $\mathcal{N}h \in \mathcal{A}_1$ with $[\mathcal{N}h]_{\mathcal{A}_1} \le 2 \|\mathcal{M}\|$.
3. **Dual maximal operator and exact operator-norm identity**: definition of `dualPrefixMaximal`
   ($\mathcal{M}'h = \mathcal{M}(wh)/w$) and its operator norms (`dualPrefixMaximalOpENorm`,
   `dualPrefixMaximalOpNorm`), the exact identity
   $\|\mathcal{M}'\|_{\ell_{p'}(w)} = \|\mathcal{M}\|_{\ell_{p'}(w^{1-p'})}$, and boundedness on
   $\ell_{p'}(w)$ when $w \in \mathcal{A}_p$.
4. **Dual discrete Rubio de Francia algorithm**: definition of `dualRubioAlgo` ($\mathcal{N}'h$),
   pointwise convergence, domination $h \le \mathcal{N}'h$, norm bound
   $\|\mathcal{N}'h\|_{\ell_{p'}(w)} \le 2 \|h\|_{\ell_{p'}(w)}$, dual maximal eigenbound, and
   membership $(\mathcal{N}'h) w \in \mathcal{A}_1$ with
   $[(\mathcal{N}'h) w]_{\mathcal{A}_1} \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)}$.
5. **Reverse factorization**: $\mathcal{A}_{p_0}$ membership and sharp norm estimates for
   $w (\mathcal{N}h)^{-(p_0 - p)}$ ($1 < p < p_0$) and
   $w (\mathcal{N}'h)^{(p - p_0)/(p - 1)}$ ($1 \le p_0 < p$).

## Main declarations

- `Papers.«arxiv-2304.14250».rescaledDualMaximal`,
  `Papers.«arxiv-2304.14250».weightedLpENorm_rescaledDualMaximal_le`,
  `Papers.«arxiv-2304.14250».exists_rescaledDualMaximal_bound`
- `Papers.«arxiv-2304.14250».rubioAlgo`, `Papers.«arxiv-2304.14250».le_rubioAlgo`,
  `Papers.«arxiv-2304.14250».MemWeightedLp.rubioAlgo`,
  `Papers.«arxiv-2304.14250».weightedLpNorm_rubioAlgo_le`,
  `Papers.«arxiv-2304.14250».prefixMaximal_rubioAlgo_le`,
  `Papers.«arxiv-2304.14250».isPrefixA1_rubioAlgo`,
  `Papers.«arxiv-2304.14250».prefixA1Norm_rubioAlgo_le`
- `Papers.«arxiv-2304.14250».dualPrefixMaximal`,
  `Papers.«arxiv-2304.14250».dualPrefixMaximalOpENorm`,
  `Papers.«arxiv-2304.14250».dualPrefixMaximalOpNorm`,
  `Papers.«arxiv-2304.14250».dualPrefixMaximalOpENorm_eq`,
  `Papers.«arxiv-2304.14250».dualPrefixMaximalOpNorm_eq`,
  `Papers.«arxiv-2304.14250».exists_dualPrefixMaximal_bound`
- `Papers.«arxiv-2304.14250».dualRubioAlgo`, `Papers.«arxiv-2304.14250».le_dualRubioAlgo`,
  `Papers.«arxiv-2304.14250».MemWeightedLp.dualRubioAlgo`,
  `Papers.«arxiv-2304.14250».weightedLpNorm_dualRubioAlgo_le`,
  `Papers.«arxiv-2304.14250».dualPrefixMaximal_dualRubioAlgo_le`,
  `Papers.«arxiv-2304.14250».isPrefixA1_dualRubioAlgo_mul`,
  `Papers.«arxiv-2304.14250».prefixA1Norm_dualRubioAlgo_mul_le`
- `Papers.«arxiv-2304.14250».isPrefixAp_mul_rubioAlgo_rpow_neg`,
  `Papers.«arxiv-2304.14250».prefixApNorm_mul_rubioAlgo_rpow_neg_le`,
  `Papers.«arxiv-2304.14250».isPrefixAp_mul_dualRubioAlgo_rpow`,
  `Papers.«arxiv-2304.14250».prefixApNorm_mul_dualRubioAlgo_rpow_le`,
  `Papers.«arxiv-2304.14250».isPrefixAp_mul_dualRubioAlgo_rpow_of_one_le`,
  `Papers.«arxiv-2304.14250».prefixApNorm_mul_dualRubioAlgo_rpow_le_of_one_le`

## Source correspondence

- Section 2 (`main.tex`, lines 646–1028): Theorem 2.1 (`\label{s}`),
  Lemma 2.2 (`\label{L}`), Lemma 2.3 (`\label{s1}`), Lemma 2.4 (`\label{L1}`),
  Lemma 2.5 (`\label{L*}`), and Lemma 2.6 (`\label{L1*}`).
- Section 3 (`main.tex`, lines 1370–1376, eq. `(3.19)` / `\label{c25}`): exact operator-norm
  identity $\|\mathcal{M}'\|_{\ell_{p'}(w)} = \|\mathcal{M}\|_{\ell_{p'}(w^{1-p'})}$.

## Statement notes

- In Lemma 2.2 `(iii)` (`main.tex`, lines 663–679) and Lemma 2.4 `(c)` (`main.tex`, lines 717–742),
  strict positivity of $\mathcal{N}h$ and $(\mathcal{N}'h) w$ (required for $\mathcal{A}_1$
  membership) holds whenever $h$ is not identically zero ($\exists m, 0 < h(m)$), while the
  pointwise eigenbounds $\mathcal{M}(\mathcal{N}h) \le 2 \|\mathcal{M}\|_{\ell_p(w)} \mathcal{N}h$
  and $\mathcal{M}'(\mathcal{N}'h) \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)} \mathcal{N}'h$ hold for
  all nonnegative $h$ in the respective weighted $\ell_p$ space.
- In Lemma 2.5 (`main.tex`, lines 816–824) and Lemma 2.6 (`main.tex`, lines 901–911), membership
  $h \in \ell_p(w)$ (respectively $h \in \ell_{p'}(w)$) from Lemma 2.2 (respectively Lemma 2.4) is
  made explicit so that $\mathcal{N}h$ (respectively $\mathcal{N}'h$) converges and satisfies the
  $\mathcal{A}_1$ property.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Rescaled dual maximal operator -/

/-- Rescaled dual prefix Hardy–Littlewood maximal operator
$Gg(k) = (\mathcal{M}(|g|^{1/\gamma} w)(k) / w(k))^\gamma$ on `ℕ+`. -/
noncomputable def rescaledDualMaximal (γ : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) : ℝ :=
  (prefixMaximal (fun j ↦ |g j| ^ (1 / γ) * w j) k / w k) ^ γ

/-- Definitional unfolding of `rescaledDualMaximal`. -/
theorem rescaledDualMaximal_def (γ : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) :
    rescaledDualMaximal γ w g k =
      (prefixMaximal (fun j ↦ |g j| ^ (1 / γ) * w j) k / w k) ^ γ := rfl

/-- Coordinate evaluation of `rescaledDualMaximal`. -/
@[simp, grind =]
theorem rescaledDualMaximal_apply (γ : ℝ) (w g : ℕ+ → ℝ) (k : ℕ+) :
    rescaledDualMaximal γ w g k =
      (prefixMaximal (fun j ↦ |g j| ^ (1 / γ) * w j) k / w k) ^ γ := rfl

/-- Pointwise nonnegativity of `rescaledDualMaximal` for a positive weight `w`. -/
theorem rescaledDualMaximal_nonneg {γ : ℝ} {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (g : ℕ+ → ℝ) (k : ℕ+) : 0 ≤ rescaledDualMaximal γ w g k :=
  Real.rpow_nonneg (div_nonneg (prefixMaximal_nonneg _ k) (hw.nonneg k)) γ

/-- Expression of `rescaledDualMaximal` without absolute values when `g` is nonnegative. -/
theorem rescaledDualMaximal_of_nonneg {γ : ℝ} {w g : ℕ+ → ℝ} (hg : ∀ j, 0 ≤ g j) (k : ℕ+) :
    rescaledDualMaximal γ w g k =
      (prefixMaximal (fun j ↦ (g j) ^ (1 / γ) * w j) k / w k) ^ γ := by
  rw [rescaledDualMaximal_def]
  congr 3
  ext j
  rw [abs_of_nonneg (hg j)]

private theorem conjExp_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) :=
  (one_lt_div (sub_pos.mpr hp)).mpr (by linarith)

private theorem weightedLpENorm_rescaledDualMaximal_eq {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedLpENorm ((p / (p - 1)) / γ) w (rescaledDualMaximal γ w g) =
      (weightedLpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))
        (prefixMaximal (fun j ↦ |g j| ^ (1 / γ) * w j))) ^ γ := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  let u : ℕ+ → ℝ := fun j ↦ |g j| ^ (1 / γ) * w j
  have hp' : 0 < p' := zero_lt_one.trans (conjExp_gt_one hp)
  have hsum : weightedPowerSum (p' / γ) w (rescaledDualMaximal γ w g) =
      weightedPowerSum p' σ (prefixMaximal u) := by
    refine weightedPowerSum_congr fun k ↦ ?_
    have hnn_div : 0 ≤ prefixMaximal u k / w k :=
      div_nonneg (prefixMaximal_nonneg u k) (hw.nonneg k)
    have hw_pow : (w k) ^ (1 - p') * (w k) ^ p' = w k := by
      rw [← Real.rpow_add (hw.pos k), sub_add_cancel, Real.rpow_one]
    have hwk_pow_ne : (w k) ^ p' ≠ 0 := (Real.rpow_pos_of_pos (hw.pos k) p').ne'
    rw [rescaledDualMaximal_apply, abs_of_nonneg (Real.rpow_nonneg hnn_div γ),
      ← Real.rpow_mul hnn_div, show γ * (p' / γ) = p' by field_simp [hγ.ne'],
      Real.div_rpow (prefixMaximal_nonneg u k) (hw.nonneg k),
      abs_of_nonneg (prefixMaximal_nonneg u k)]
    dsimp [σ]
    calc
      w k * (prefixMaximal u k ^ p' / w k ^ p') =
          ((w k ^ (1 - p') * w k ^ p') / w k ^ p') * prefixMaximal u k ^ p' := by
        rw [hw_pow]; ring
      _ = w k ^ (1 - p') * prefixMaximal u k ^ p' := by
        rw [mul_div_cancel_right₀ _ hwk_pow_ne]
  have hexp : 1 / (p' / γ) = (1 / p') * γ := by field_simp [hp'.ne', hγ.ne']
  change weightedLpENorm (p' / γ) w (rescaledDualMaximal γ w g) =
    (weightedLpENorm p' σ (prefixMaximal u)) ^ γ
  rw [weightedLpENorm_def, weightedLpENorm_def, hsum, hexp, ENNReal.rpow_mul]

private theorem weightedLpENorm_rpow_inv_mul_eq {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    (weightedLpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))
        (fun j ↦ |g j| ^ (1 / γ) * w j)) ^ γ =
      weightedLpENorm ((p / (p - 1)) / γ) w g := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  let u : ℕ+ → ℝ := fun j ↦ |g j| ^ (1 / γ) * w j
  have hp' : 0 < p' := zero_lt_one.trans (conjExp_gt_one hp)
  have hsum : weightedPowerSum p' σ u = weightedPowerSum (p' / γ) w g := by
    refine weightedPowerSum_congr fun j ↦ ?_
    have hu_nn : 0 ≤ u j :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg (g j)) _) (hw.nonneg j)
    have hw_pow : (w j) ^ (1 - p') * (w j) ^ p' = w j := by
      rw [← Real.rpow_add (hw.pos j), sub_add_cancel, Real.rpow_one]
    dsimp [σ, u]
    rw [abs_of_nonneg hu_nn,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg (g j)) _) (hw.nonneg j),
      ← Real.rpow_mul (abs_nonneg (g j)), one_div_mul_eq_div]
    calc
      w j ^ (1 - p') * (|g j| ^ (p' / γ) * w j ^ p') =
          (w j ^ (1 - p') * w j ^ p') * |g j| ^ (p' / γ) := by ring
      _ = w j * |g j| ^ (p' / γ) := by rw [hw_pow]
  have hexp : 1 / (p' / γ) = (1 / p') * γ := by field_simp [hp'.ne', hγ.ne']
  change (weightedLpENorm p' σ u) ^ γ = weightedLpENorm (p' / γ) w g
  rw [weightedLpENorm_def, weightedLpENorm_def, hsum, hexp, ENNReal.rpow_mul]

/-- Quantitative extended-norm bound for `rescaledDualMaximal` in terms of `prefixMaximalOpENorm`
on the conjugate weight $w^{1 - p'}$. -/
theorem weightedLpENorm_rescaledDualMaximal_le {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (g : ℕ+ → ℝ) :
    weightedLpENorm ((p / (p - 1)) / γ) w (rescaledDualMaximal γ w g) ≤
      (prefixMaximalOpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ γ *
        weightedLpENorm ((p / (p - 1)) / γ) w g := by
  have hp' : 0 < p / (p - 1) := zero_lt_one.trans (conjExp_gt_one hp)
  have hσ : IsPositiveWeight (fun k ↦ (w k) ^ (1 - p / (p - 1))) := hw.rpow _
  rw [weightedLpENorm_rescaledDualMaximal_eq hγ hp hw g,
    ← weightedLpENorm_rpow_inv_mul_eq hγ hp hw g, ← ENNReal.mul_rpow_of_nonneg _ _ hγ.le]
  exact ENNReal.rpow_le_rpow
    (weightedLpENorm_prefixMaximal_le hp' hσ (fun j ↦ |g j| ^ (1 / γ) * w j)) hγ.le

/-- Closure of `MemWeightedLp ((p / (p - 1)) / γ) w` under `rescaledDualMaximal` when
`IsPrefixAp p w`. -/
theorem MemWeightedLp.rescaledDualMaximal {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    {w g : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg : MemWeightedLp ((p / (p - 1)) / γ) w g) :
    MemWeightedLp ((p / (p - 1)) / γ) w (Papers.arxiv_2304_14250.rescaledDualMaximal γ w g) := by
  have hσ_ap : IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) :=
    (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hfin : prefixMaximalOpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) < ⊤ :=
    hσ_ap.prefixMaximalOpENorm_lt_top (conjExp_gt_one hp)
  rw [memWeightedLp_def] at hg ⊢
  exact lt_of_le_of_lt (weightedLpENorm_rescaledDualMaximal_le hγ hp hw.isPositiveWeight g)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hγ.le hfin.ne) hg)

/-- Quantitative real-norm bound for `rescaledDualMaximal` on `MemWeightedLp` when
`IsPrefixAp p w`. -/
theorem weightedLpNorm_rescaledDualMaximal_le {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    {w g : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hg : MemWeightedLp ((p / (p - 1)) / γ) w g) :
    weightedLpNorm ((p / (p - 1)) / γ) w (rescaledDualMaximal γ w g) ≤
      (prefixMaximalOpNorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ γ *
        weightedLpNorm ((p / (p - 1)) / γ) w g := by
  have hσ_ap : IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) :=
    (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hfin : prefixMaximalOpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) < ⊤ :=
    hσ_ap.prefixMaximalOpENorm_lt_top (conjExp_gt_one hp)
  have hrhs_lt :
      (prefixMaximalOpENorm (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))) ^ γ *
        weightedLpENorm ((p / (p - 1)) / γ) w g < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hγ.le hfin.ne) (memWeightedLp_iff.mp hg)
  have htr := ENNReal.toReal_mono hrhs_lt.ne
    (weightedLpENorm_rescaledDualMaximal_le hγ hp hw.isPositiveWeight g)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← prefixMaximalOpNorm_def,
    ← weightedLpNorm_def, ← weightedLpNorm_def] at htr

/-- Boundedness of `rescaledDualMaximal` on $\ell_{(p/(p-1))/\gamma}(w)$ for $0 < \gamma \le 1$,
$1 < p$, and $w \in \mathcal{A}_p$. -/
theorem exists_rescaledDualMaximal_bound {γ p : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hp : 1 < p)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ+ → ℝ, (∀ k, 0 ≤ g k) →
      weightedLpENorm ((p / (p - 1)) / γ) w (rescaledDualMaximal γ w g) ≤
        ENNReal.ofReal C * weightedLpENorm ((p / (p - 1)) / γ) w g := by
  let p' : ℝ := p / (p - 1)
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
  have hp' : 1 < p' := conjExp_gt_one hp
  have hσ_ap : IsPrefixAp p' σ := (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hfin : prefixMaximalOpENorm p' σ < ⊤ := hσ_ap.prefixMaximalOpENorm_lt_top hp'
  have h1_le : 1 ≤ prefixMaximalOpNorm p' σ :=
    one_le_prefixMaximalOpNorm (zero_lt_one.trans hp') hσ_ap.isPositiveWeight hfin
  refine ⟨prefixMaximalOpNorm p' σ, lt_of_lt_of_le zero_lt_one h1_le, fun g _ ↦ ?_⟩
  have hrpow_le : (prefixMaximalOpENorm p' σ) ^ γ ≤ ENNReal.ofReal (prefixMaximalOpNorm p' σ) := by
    rw [← ofReal_prefixMaximalOpNorm hfin,
      ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans h1_le) hγ₀.le]
    exact ENNReal.ofReal_le_ofReal (by
      simpa using Real.rpow_le_rpow_of_exponent_le h1_le hγ₁)
  exact (weightedLpENorm_rescaledDualMaximal_le hγ₀ hp hw.isPositiveWeight g).trans
    (mul_le_mul_of_nonneg_right hrpow_le zero_le)

/-! ### Section 2: Discrete Rubio de Francia iterated algorithm -/

/-- Discrete Rubio de Francia iterated operator
$\mathcal{N}h(n) = \sum_{s=0}^\infty \mathcal{M}^s h(n) / (2^s \|\mathcal{M}\|_{\ell_p(w)}^s)$. -/
noncomputable def rubioAlgo (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  ∑' s : ℕ, (prefixMaximal^[s] h n) / ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)

/-- Definitional unfolding of `rubioAlgo`. -/
theorem rubioAlgo_def (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) :
    rubioAlgo p w h n =
      ∑' s : ℕ, (prefixMaximal^[s] h n) / ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s) := rfl

/-- Coordinate evaluation of `rubioAlgo`. -/
@[simp, grind =]
theorem rubioAlgo_apply (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) :
    rubioAlgo p w h n =
      ∑' s : ℕ, (prefixMaximal^[s] h n) / ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s) := rfl

/-- Pointwise nonnegativity of `rubioAlgo` for nonnegative sequences `h`. -/
theorem rubioAlgo_nonneg (p : ℝ) (w : ℕ+ → ℝ) {h : ℕ+ → ℝ} (hh : ∀ k, 0 ≤ h k) (n : ℕ+) :
    0 ≤ rubioAlgo p w h n := by
  rw [rubioAlgo_def]
  exact tsum_nonneg fun s ↦ div_nonneg (prefixMaximal_iterate_nonneg hh s n)
    (mul_nonneg (pow_nonneg two_pos.le s) (pow_nonneg (prefixMaximalOpNorm_nonneg p w) s))

private noncomputable def rubioTerm (p : ℝ) (w h : ℕ+ → ℝ) (s : ℕ) (n : ℕ+) : ℝ :=
  (prefixMaximal^[s] h n) / ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)

private theorem rubioTerm_nonneg (p : ℝ) (w : ℕ+ → ℝ) {h : ℕ+ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (s : ℕ) (n : ℕ+) : 0 ≤ rubioTerm p w h s n :=
  div_nonneg (prefixMaximal_iterate_nonneg hh s n)
    (mul_nonneg (pow_nonneg two_pos.le s) (pow_nonneg (prefixMaximalOpNorm_nonneg p w) s))

private theorem rubioTerm_eq_smul (p : ℝ) (w h : ℕ+ → ℝ) (s : ℕ) :
    rubioTerm p w h s =
      (((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)⁻¹) • (prefixMaximal^[s] h) := by
  ext n
  simp [rubioTerm, div_eq_inv_mul]

private theorem memWeightedLp_rubioTerm {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp p w h) (s : ℕ) :
    MemWeightedLp p w (rubioTerm p w h s) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [rubioTerm_eq_smul]
  exact (hh_lp.prefixMaximal_iterate hp0 hw.isPositiveWeight
    (hw.prefixMaximalOpENorm_lt_top hp) s).smul hp0 _

private theorem weightedLpNorm_rubioTerm_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp p w h) (s : ℕ) :
    weightedLpNorm p w (rubioTerm p w h s) ≤ (1 / 2 : ℝ) ^ s * weightedLpNorm p w h := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin : prefixMaximalOpENorm p w < ⊤ := hw.prefixMaximalOpENorm_lt_top hp
  have hop_pos : 0 < prefixMaximalOpNorm p w :=
    prefixMaximalOpNorm_pos hp0 hw.isPositiveWeight hfin
  have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos two_pos s
  have hden_pos : 0 < (2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s :=
    mul_pos h2s_pos (pow_pos hop_pos s)
  rw [rubioTerm_eq_smul, weightedLpNorm_smul hp0, abs_of_pos (inv_pos.mpr hden_pos)]
  have hiter := weightedLpNorm_prefixMaximal_iterate_le hp0 hw.isPositiveWeight hfin hh_lp s
  calc
    ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)⁻¹ * weightedLpNorm p w (prefixMaximal^[s] h) ≤
        ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)⁻¹ *
          ((prefixMaximalOpNorm p w) ^ s * weightedLpNorm p w h) :=
      mul_le_mul_of_nonneg_left hiter (inv_nonneg.mpr hden_pos.le)
    _ = (1 / 2 : ℝ) ^ s * weightedLpNorm p w h := by
      rw [mul_inv, one_div, inv_pow]
      field_simp [(pow_pos hop_pos s).ne']

private theorem summable_weightedLpNorm_rubioTerm {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp p w h) :
    Summable (fun s : ℕ ↦ weightedLpNorm p w (rubioTerm p w h s)) :=
  Summable.of_nonneg_of_le (fun s ↦ weightedLpNorm_nonneg p w _)
    (weightedLpNorm_rubioTerm_le hp hw hh_lp)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

private theorem tsum_half_pow : (∑' s : ℕ, (1 / 2 : ℝ) ^ s) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Pointwise summability of the Rubio de Francia series for $1 < p$, $w \in \mathcal{A}_p$, and
nonnegative $h \in \ell_p(w)$. -/
theorem summable_rubioAlgo_term {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) (n : ℕ+) :
    Summable (fun s : ℕ ↦
      (prefixMaximal^[s] h n) / ((2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s)) :=
  summable_of_summable_weightedLpNorm hp.le hw.isPositiveWeight (rubioTerm_nonneg p w hh_nn)
    (memWeightedLp_rubioTerm hp hw hh_lp) (summable_weightedLpNorm_rubioTerm hp hw hh_lp) n

/-- Pointwise domination $h(n) \le \mathcal{N}h(n)$ for the Rubio de Francia algorithm. -/
theorem le_rubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) (n : ℕ+) :
    h n ≤ rubioAlgo p w h n := by
  have hsum := summable_rubioAlgo_term hp hw hh_nn hh_lp n
  have h0 := hsum.le_tsum 0 fun s _ ↦ rubioTerm_nonneg p w hh_nn s n
  simpa [rubioAlgo_def] using h0

/-- Strict positivity of `rubioAlgo p w h` at every coordinate when `h` is nonnegative and not
identically zero. -/
theorem isPositiveWeight_rubioAlgo_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp p w h) :
    IsPositiveWeight (rubioAlgo p w h) := by
  rw [isPositiveWeight_def]
  intro n
  obtain ⟨m, hm⟩ := hh_pos
  have hmax_pos : 0 < prefixMaximal h n :=
    prefixMaximal_pos_of_exists_ne_zero ⟨m, hm.ne'⟩ (hw.prefixMaximalENorm_lt_top hh_lp n)
  have hop_pos : 0 < prefixMaximalOpNorm p w :=
    prefixMaximalOpNorm_pos (zero_lt_one.trans hp) hw.isPositiveWeight
      (hw.prefixMaximalOpENorm_lt_top hp)
  have hterm1_pos : 0 < (prefixMaximal^[1] h n) /
      ((2 : ℝ) ^ (1 : ℕ) * (prefixMaximalOpNorm p w) ^ (1 : ℕ)) := by
    simp only [Function.iterate_one, pow_one]
    exact div_pos hmax_pos (mul_pos two_pos hop_pos)
  have hle1 := (summable_rubioAlgo_term hp hw hh_nn hh_lp n).le_tsum 1
    fun s _ ↦ rubioTerm_nonneg p w hh_nn s n
  exact hterm1_pos.trans_le hle1

/-- Strict positivity of `rubioAlgo p w h` when `IsPositiveWeight h`. -/
theorem isPositiveWeight_rubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp p w h) :
    IsPositiveWeight (rubioAlgo p w h) :=
  isPositiveWeight_rubioAlgo_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Closure of `MemWeightedLp p w` under `rubioAlgo p w` for nonnegative sequences. -/
theorem MemWeightedLp.rubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) :
    MemWeightedLp p w (Papers.arxiv_2304_14250.rubioAlgo p w h) :=
  memWeightedLp_tsum hp.le hw.isPositiveWeight (rubioTerm_nonneg p w hh_nn)
    (memWeightedLp_rubioTerm hp hw hh_lp) (summable_weightedLpNorm_rubioTerm hp hw hh_lp)

/-- Norm bound $\|\mathcal{N}h\|_{\ell_p(w)} \le 2 \|h\|_{\ell_p(w)}$ in `ℝ` for `rubioAlgo`. -/
theorem weightedLpNorm_rubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) :
    weightedLpNorm p w (rubioAlgo p w h) ≤ 2 * weightedLpNorm p w h := by
  have htsum := weightedLpNorm_tsum_le hp.le hw.isPositiveWeight (rubioTerm_nonneg p w hh_nn)
    (memWeightedLp_rubioTerm hp hw hh_lp) (summable_weightedLpNorm_rubioTerm hp hw hh_lp)
  have hgeom : Summable (fun s : ℕ ↦ (1 / 2 : ℝ) ^ s * weightedLpNorm p w h) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hcmp := (summable_weightedLpNorm_rubioTerm hp hw hh_lp).tsum_le_tsum
    (weightedLpNorm_rubioTerm_le hp hw hh_lp) hgeom
  rw [tsum_mul_right, tsum_half_pow] at hcmp
  exact htsum.trans hcmp

/-- Extended-norm bound $\|\mathcal{N}h\|_{\ell_p(w)} \le 2 \|h\|_{\ell_p(w)}$ in `ℝ≥0∞` for
`rubioAlgo`. -/
theorem weightedLpENorm_rubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) :
    weightedLpENorm p w (rubioAlgo p w h) ≤ 2 * weightedLpENorm p w h := by
  have hmem : MemWeightedLp p w (rubioAlgo p w h) := hh_lp.rubioAlgo hp hw hh_nn
  rw [← ofReal_weightedLpNorm hmem, ← ofReal_weightedLpNorm hh_lp,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal (weightedLpNorm_rubioAlgo_le hp hw hh_nn hh_lp)

/-- Pointwise maximal eigenbound
$\mathcal{M}(\mathcal{N}h)(n) \le 2 \|\mathcal{M}\|_{\ell_p(w)} \mathcal{N}h(n)$. -/
theorem prefixMaximal_rubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp p w h) (n : ℕ+) :
    prefixMaximal (rubioAlgo p w h) n ≤ 2 * prefixMaximalOpNorm p w * rubioAlgo p w h n := by
  have hop_pos : 0 < prefixMaximalOpNorm p w :=
    prefixMaximalOpNorm_pos (zero_lt_one.trans hp) hw.isPositiveWeight
      (hw.prefixMaximalOpENorm_lt_top hp)
  have hmax_term : ∀ s : ℕ, prefixMaximal (rubioTerm p w h s) n =
      2 * prefixMaximalOpNorm p w * rubioTerm p w h (s + 1) n := fun s ↦ by
    have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos two_pos s
    have hops_pos : 0 < (prefixMaximalOpNorm p w) ^ s := pow_pos hop_pos s
    have hden_pos : 0 < (2 : ℝ) ^ s * (prefixMaximalOpNorm p w) ^ s := mul_pos h2s_pos hops_pos
    rw [rubioTerm_eq_smul, prefixMaximal_smul, abs_of_pos (inv_pos.mpr hden_pos),
      ← Function.iterate_succ_apply' prefixMaximal s h]
    dsimp [rubioTerm]
    rw [pow_succ, pow_succ]
    field_simp [(two_pos : (0 : ℝ) < 2).ne', hop_pos.ne', h2s_pos.ne', hops_pos.ne']
  have hpt : ∀ j : ℕ+, Summable (fun s ↦ rubioTerm p w h s j) :=
    summable_rubioAlgo_term hp hw hh_nn hh_lp
  have hsum_shift : Summable (fun s : ℕ ↦ rubioTerm p w h (s + 1) n) :=
    (summable_nat_add_iff 1).mpr (hpt n)
  have hsum_max : Summable (fun s : ℕ ↦ prefixMaximal (rubioTerm p w h s) n) := by
    simp_rw [hmax_term]
    exact hsum_shift.mul_left _
  have hfin : prefixMaximalENorm (rubioAlgo p w h) n < ⊤ :=
    hw.prefixMaximalENorm_lt_top (hh_lp.rubioAlgo hp hw hh_nn) n
  have hsub := prefixMaximal_tsum_le (rubioTerm_nonneg p w hh_nn) hpt hfin hsum_max
  change prefixMaximal (rubioAlgo p w h) n ≤ _ at hsub
  refine hsub.trans ?_
  simp_rw [hmax_term]
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le hop_pos.le)
  have hsplit := (hpt n).sum_add_tsum_nat_add 1
  have h0_nn : 0 ≤ ∑ i ∈ Finset.range 1, rubioTerm p w h i n :=
    Finset.sum_nonneg fun i _ ↦ rubioTerm_nonneg p w hh_nn i n
  change ∑' s : ℕ, rubioTerm p w h (s + 1) n ≤ ∑' s : ℕ, rubioTerm p w h s n
  linarith

private theorem isPrefixA1_and_norm_rubioAlgo_of_exists_pos {p : ℝ} (hp : 1 < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp p w h) :
    IsPrefixA1 (rubioAlgo p w h) ∧
      prefixA1Norm (rubioAlgo p w h) ≤ 2 * prefixMaximalOpNorm p w := by
  have hpos : IsPositiveWeight (rubioAlgo p w h) :=
    isPositiveWeight_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp
  have hC_nn : 0 ≤ 2 * prefixMaximalOpNorm p w :=
    mul_nonneg two_pos.le (prefixMaximalOpNorm_nonneg p w)
  refine prefixA1Norm_le_of_forall_le hpos hC_nn fun k ↦ ?_
  have hfin : prefixMaximalENorm (rubioAlgo p w h) k < ⊤ :=
    hw.prefixMaximalENorm_lt_top (hh_lp.rubioAlgo hp hw hh_nn) k
  rw [← ofReal_prefixMaximal hfin, ← ENNReal.ofReal_mul hC_nn]
  exact ENNReal.ofReal_le_ofReal (prefixMaximal_rubioAlgo_le hp hw hh_nn hh_lp k)

/-- Membership $\mathcal{N}h \in \mathcal{A}_1$ for nonnegative, not identically zero
$h \in \ell_p(w)$. -/
theorem isPrefixA1_rubioAlgo_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp p w h) :
    IsPrefixA1 (rubioAlgo p w h) :=
  (isPrefixA1_and_norm_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp).1

/-- Bound $[\mathcal{N}h]_{\mathcal{A}_1} \le 2 \|\mathcal{M}\|_{\ell_p(w)}$ for nonnegative, not
identically zero $h \in \ell_p(w)$. -/
theorem prefixA1Norm_rubioAlgo_le_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp p w h) :
    prefixA1Norm (rubioAlgo p w h) ≤ 2 * prefixMaximalOpNorm p w :=
  (isPrefixA1_and_norm_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp).2

/-- Membership $\mathcal{N}h \in \mathcal{A}_1$ when `IsPositiveWeight h` and $h \in \ell_p(w)$. -/
theorem isPrefixA1_rubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp p w h) :
    IsPrefixA1 (rubioAlgo p w h) :=
  isPrefixA1_rubioAlgo_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Bound $[\mathcal{N}h]_{\mathcal{A}_1} \le 2 \|\mathcal{M}\|_{\ell_p(w)}$ when
`IsPositiveWeight h` and $h \in \ell_p(w)$. -/
theorem prefixA1Norm_rubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp p w h) :
    prefixA1Norm (rubioAlgo p w h) ≤ 2 * prefixMaximalOpNorm p w :=
  prefixA1Norm_rubioAlgo_le_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-! ### Section 3: Dual maximal operator and exact operator-norm identity -/

/-- Dual prefix Hardy–Littlewood maximal operator
$\mathcal{M}'h(n) = \mathcal{M}(wh)(n) / w(n)$ on `ℕ+`. -/
noncomputable def dualPrefixMaximal (w h : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  prefixMaximal (fun k ↦ w k * h k) n / w n

/-- Definitional unfolding of `dualPrefixMaximal`. -/
theorem dualPrefixMaximal_def (w h : ℕ+ → ℝ) (n : ℕ+) :
    dualPrefixMaximal w h n = prefixMaximal (fun k ↦ w k * h k) n / w n := rfl

/-- Coordinate evaluation of `dualPrefixMaximal`. -/
@[simp, grind =]
theorem dualPrefixMaximal_apply (w h : ℕ+ → ℝ) (n : ℕ+) :
    dualPrefixMaximal w h n = prefixMaximal (fun k ↦ w k * h k) n / w n := rfl

/-- Pointwise nonnegativity of `dualPrefixMaximal` for a positive weight `w`. -/
theorem dualPrefixMaximal_nonneg {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (h : ℕ+ → ℝ) (n : ℕ+) :
    0 ≤ dualPrefixMaximal w h n :=
  div_nonneg (prefixMaximal_nonneg _ n) (hw.nonneg n)

/-- Scalar homogeneity of `dualPrefixMaximal`. -/
theorem dualPrefixMaximal_smul (c : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) :
    dualPrefixMaximal w (c • h) n = |c| * dualPrefixMaximal w h n := by
  have hmul : (fun k ↦ w k * (c • h) k) = c • (fun k ↦ w k * h k) := by
    ext k
    simp [mul_left_comm]
  rw [dualPrefixMaximal_def, hmul, prefixMaximal_smul, mul_div_assoc, ← dualPrefixMaximal_def]

/-- Nonnegativity of all iterates `(dualPrefixMaximal w)^[s] h` for positive `w` and
nonnegative `h`. -/
theorem dualPrefixMaximal_iterate_nonneg {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    {h : ℕ+ → ℝ} (hh : ∀ k : ℕ+, 0 ≤ h k) :
    ∀ (s : ℕ) (n : ℕ+), 0 ≤ (dualPrefixMaximal w)^[s] h n
  | 0, n => hh n
  | s + 1, n => by
    rw [Function.iterate_succ_apply']
    exact dualPrefixMaximal_nonneg hw _ n

/-- Countable subadditivity of `dualPrefixMaximal` in `ℝ` for pointwise-summable nonnegative
series. -/
theorem dualPrefixMaximal_tsum_le {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) {u : ℕ → ℕ+ → ℝ}
    (hu : ∀ s j, 0 ≤ u s j) (hpt : ∀ j : ℕ+, Summable (fun s ↦ u s j)) {n : ℕ+}
    (hfin : prefixMaximalENorm (fun j ↦ w j * ∑' s : ℕ, u s j) n < ⊤)
    (hsum : Summable (fun s ↦ dualPrefixMaximal w (u s) n)) :
    dualPrefixMaximal w (fun j ↦ ∑' s : ℕ, u s j) n ≤ ∑' s : ℕ, dualPrefixMaximal w (u s) n := by
  have hmul_eq : (fun j ↦ w j * ∑' s : ℕ, u s j) = fun j ↦ ∑' s : ℕ, w j * u s j := by
    ext j
    exact tsum_mul_left.symm
  have hw_u_nn : ∀ s j, 0 ≤ w j * u s j := fun s j ↦ mul_nonneg (hw.nonneg j) (hu s j)
  have hw_pt : ∀ j : ℕ+, Summable (fun s ↦ w j * u s j) := fun j ↦ (hpt j).mul_left (w j)
  have hmax_eq : ∀ s : ℕ, prefixMaximal (fun j ↦ w j * u s j) n =
      w n * dualPrefixMaximal w (u s) n := fun s ↦ by
    rw [dualPrefixMaximal_def, mul_div_cancel₀ _ (hw.ne_zero n)]
  have hsum_max : Summable (fun s ↦ prefixMaximal (fun j ↦ w j * u s j) n) := by
    simp_rw [hmax_eq]
    exact hsum.mul_left (w n)
  rw [hmul_eq] at hfin
  have hsub := prefixMaximal_tsum_le hw_u_nn hw_pt hfin hsum_max
  rw [dualPrefixMaximal_def, hmul_eq]
  refine (div_le_iff₀ (hw.pos n)).mpr ?_
  refine hsub.trans_eq ?_
  simp_rw [hmax_eq]
  rw [tsum_mul_left, mul_comm]

/-- Extended operator norm of `dualPrefixMaximal` on $\ell_q(w)$ in `ℝ≥0∞`. -/
noncomputable def dualPrefixMaximalOpENorm (q : ℝ) (w : ℕ+ → ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℕ+ → ℝ) (_ : MemWeightedLp q w h) (_ : weightedLpENorm q w h ≠ 0),
    weightedLpENorm q w (dualPrefixMaximal w h) / weightedLpENorm q w h

/-- Real-valued operator norm of `dualPrefixMaximal` on $\ell_q(w)$. -/
noncomputable def dualPrefixMaximalOpNorm (q : ℝ) (w : ℕ+ → ℝ) : ℝ :=
  (dualPrefixMaximalOpENorm q w).toReal

/-- Definitional unfolding of `dualPrefixMaximalOpENorm`. -/
theorem dualPrefixMaximalOpENorm_def (q : ℝ) (w : ℕ+ → ℝ) :
    dualPrefixMaximalOpENorm q w =
      ⨆ (h : ℕ+ → ℝ) (_ : MemWeightedLp q w h) (_ : weightedLpENorm q w h ≠ 0),
        weightedLpENorm q w (dualPrefixMaximal w h) / weightedLpENorm q w h := rfl

/-- Definitional unfolding of `dualPrefixMaximalOpNorm`. -/
theorem dualPrefixMaximalOpNorm_def (q : ℝ) (w : ℕ+ → ℝ) :
    dualPrefixMaximalOpNorm q w = (dualPrefixMaximalOpENorm q w).toReal := rfl

/-- Nonnegativity of `dualPrefixMaximalOpNorm`. -/
theorem dualPrefixMaximalOpNorm_nonneg (q : ℝ) (w : ℕ+ → ℝ) : 0 ≤ dualPrefixMaximalOpNorm q w :=
  ENNReal.toReal_nonneg

/-- Exact norm identity $\|h\|_{\ell_q(w)} = \|wh\|_{\ell_q(w^{1-q})}$ for any positive weight
`w` and sequence `h`. -/
theorem weightedLpENorm_dual_mul_eq {q : ℝ} {w : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (h : ℕ+ → ℝ) :
    weightedLpENorm q w h =
      weightedLpENorm q (fun k ↦ (w k) ^ (1 - q)) (fun k ↦ w k * h k) := by
  refine weightedLpENorm_congr fun k ↦ ?_
  have hw_pow : (w k) ^ (1 - q) * (w k) ^ q = w k := by
    rw [← Real.rpow_add (hw.pos k), sub_add_cancel, Real.rpow_one]
  rw [abs_mul, abs_of_pos (hw.pos k), Real.mul_rpow (hw.nonneg k) (abs_nonneg (h k)),
    ← mul_assoc, hw_pow]

/-- Exact norm identity
$\|\mathcal{M}'h\|_{\ell_q(w)} = \|\mathcal{M}(wh)\|_{\ell_q(w^{1-q})}$ for any positive weight
`w` and sequence `h`. -/
theorem weightedLpENorm_dualPrefixMaximal_eq {q : ℝ} {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (h : ℕ+ → ℝ) :
    weightedLpENorm q w (dualPrefixMaximal w h) =
      weightedLpENorm q (fun k ↦ (w k) ^ (1 - q)) (prefixMaximal (fun k ↦ w k * h k)) := by
  rw [weightedLpENorm_dual_mul_eq hw (dualPrefixMaximal w h)]
  congr 1
  ext k
  rw [dualPrefixMaximal_apply, mul_div_cancel₀ _ (hw.ne_zero k)]

/-- Exact extended operator-norm identity
$\|\mathcal{M}'\|_{\ell_q(w)} = \|\mathcal{M}\|_{\ell_q(w^{1-q})}$ in `ℝ≥0∞`. -/
theorem dualPrefixMaximalOpENorm_eq {q : ℝ} {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    dualPrefixMaximalOpENorm q w = prefixMaximalOpENorm q (fun k ↦ (w k) ^ (1 - q)) := by
  let σ : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - q)
  let e : (ℕ+ → ℝ) ≃ (ℕ+ → ℝ) :=
    { toFun := fun h k ↦ w k * h k
      invFun := fun u k ↦ u k / w k
      left_inv := fun h ↦ funext fun k ↦ mul_div_cancel_left₀ (h k) (hw.ne_zero k)
      right_inv := fun u ↦ funext fun k ↦ mul_div_cancel₀ (u k) (hw.ne_zero k) }
  change dualPrefixMaximalOpENorm q w = prefixMaximalOpENorm q σ
  rw [dualPrefixMaximalOpENorm_def, prefixMaximalOpENorm_def]
  refine e.iSup_congr fun h ↦ ?_
  have hnorm : weightedLpENorm q w h = weightedLpENorm q σ (e h) :=
    weightedLpENorm_dual_mul_eq hw h
  have hmem : MemWeightedLp q w h ↔ MemWeightedLp q σ (e h) := by
    rw [memWeightedLp_def, memWeightedLp_def, hnorm]
  have hmax : weightedLpENorm q w (dualPrefixMaximal w h) =
      weightedLpENorm q σ (prefixMaximal (e h)) :=
    weightedLpENorm_dualPrefixMaximal_eq hw h
  simp only [hmem, hnorm, hmax]

/-- Exact real operator-norm identity
$\|\mathcal{M}'\|_{\ell_q(w)} = \|\mathcal{M}\|_{\ell_q(w^{1-q})}$ in `ℝ`. -/
theorem dualPrefixMaximalOpNorm_eq {q : ℝ} {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    dualPrefixMaximalOpNorm q w = prefixMaximalOpNorm q (fun k ↦ (w k) ^ (1 - q)) := by
  rw [dualPrefixMaximalOpNorm_def, prefixMaximalOpNorm_def, dualPrefixMaximalOpENorm_eq hw]

/-- Finiteness of `dualPrefixMaximalOpENorm (p / (p - 1)) w` when `IsPrefixAp p w` ($1 < p$). -/
theorem IsPrefixAp.dualPrefixMaximalOpENorm_lt_top {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) : dualPrefixMaximalOpENorm (p / (p - 1)) w < ⊤ := by
  rw [dualPrefixMaximalOpENorm_eq hw.isPositiveWeight]
  exact ((isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw).prefixMaximalOpENorm_lt_top
    (conjExp_gt_one hp)

/-- Lower bound `1 ≤ dualPrefixMaximalOpENorm (p / (p - 1)) w` for $1 < p$ and positive `w`. -/
theorem one_le_dualPrefixMaximalOpENorm {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) : 1 ≤ dualPrefixMaximalOpENorm (p / (p - 1)) w := by
  rw [dualPrefixMaximalOpENorm_eq hw]
  exact one_le_prefixMaximalOpENorm (zero_lt_one.trans (conjExp_gt_one hp)) (hw.rpow _)

/-- Lower bound `1 ≤ dualPrefixMaximalOpNorm (p / (p - 1)) w` when `IsPrefixAp p w` ($1 < p$). -/
theorem one_le_dualPrefixMaximalOpNorm {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) : 1 ≤ dualPrefixMaximalOpNorm (p / (p - 1)) w := by
  rw [dualPrefixMaximalOpNorm_eq hw.isPositiveWeight]
  have hσ_ap : IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) :=
    (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  exact one_le_prefixMaximalOpNorm (zero_lt_one.trans (conjExp_gt_one hp))
    hσ_ap.isPositiveWeight (hσ_ap.prefixMaximalOpENorm_lt_top (conjExp_gt_one hp))

/-- Strict positivity of `dualPrefixMaximalOpNorm (p / (p - 1)) w` when `IsPrefixAp p w`. -/
theorem dualPrefixMaximalOpNorm_pos {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) :
    0 < dualPrefixMaximalOpNorm (p / (p - 1)) w :=
  lt_of_lt_of_le zero_lt_one (one_le_dualPrefixMaximalOpNorm hp hw)

/-- Extended $\ell_{p'}(w)$ norm inequality for `dualPrefixMaximal` on arbitrary sequences. -/
theorem weightedLpENorm_dualPrefixMaximal_le {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPositiveWeight w) (h : ℕ+ → ℝ) :
    weightedLpENorm (p / (p - 1)) w (dualPrefixMaximal w h) ≤
      dualPrefixMaximalOpENorm (p / (p - 1)) w * weightedLpENorm (p / (p - 1)) w h := by
  rw [weightedLpENorm_dualPrefixMaximal_eq hw h, dualPrefixMaximalOpENorm_eq hw,
    weightedLpENorm_dual_mul_eq hw h]
  exact weightedLpENorm_prefixMaximal_le (zero_lt_one.trans (conjExp_gt_one hp))
    (hw.rpow _) (fun k ↦ w k * h k)

/-- Closure of `MemWeightedLp (p / (p - 1)) w` under `dualPrefixMaximal w` when
`IsPrefixAp p w`. -/
theorem MemWeightedLp.dualPrefixMaximal {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : MemWeightedLp (p / (p - 1)) w h) :
    MemWeightedLp (p / (p - 1)) w (Papers.arxiv_2304_14250.dualPrefixMaximal w h) := by
  rw [memWeightedLp_def] at hh ⊢
  exact lt_of_le_of_lt (weightedLpENorm_dualPrefixMaximal_le hp hw.isPositiveWeight h)
    (ENNReal.mul_lt_top (hw.dualPrefixMaximalOpENorm_lt_top hp) hh)

/-- Real-valued $\ell_{p'}(w)$ norm bound for `dualPrefixMaximal` on `MemWeightedLp`. -/
theorem weightedLpNorm_dualPrefixMaximal_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : MemWeightedLp (p / (p - 1)) w h) :
    weightedLpNorm (p / (p - 1)) w (dualPrefixMaximal w h) ≤
      dualPrefixMaximalOpNorm (p / (p - 1)) w * weightedLpNorm (p / (p - 1)) w h := by
  have hfin : dualPrefixMaximalOpENorm (p / (p - 1)) w < ⊤ :=
    hw.dualPrefixMaximalOpENorm_lt_top hp
  have htr := ENNReal.toReal_mono (ENNReal.mul_lt_top hfin (memWeightedLp_iff.mp hh)).ne
    (weightedLpENorm_dualPrefixMaximal_le hp hw.isPositiveWeight h)
  rwa [ENNReal.toReal_mul, ← dualPrefixMaximalOpNorm_def, ← weightedLpNorm_def,
    ← weightedLpNorm_def] at htr

/-- Closure of `MemWeightedLp (p / (p - 1)) w` under all iterates `(dualPrefixMaximal w)^[s]`. -/
theorem MemWeightedLp.dualPrefixMaximal_iterate {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : MemWeightedLp (p / (p - 1)) w h) :
    ∀ s : ℕ, MemWeightedLp (p / (p - 1)) w ((Papers.arxiv_2304_14250.dualPrefixMaximal w)^[s] h)
  | 0 => hh
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hh.dualPrefixMaximal_iterate hp hw s).dualPrefixMaximal hp hw

/-- Iterated $\ell_{p'}(w)$ norm bound for `(dualPrefixMaximal w)^[s]` on `MemWeightedLp`. -/
theorem weightedLpNorm_dualPrefixMaximal_iterate_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : MemWeightedLp (p / (p - 1)) w h) :
    ∀ s : ℕ, weightedLpNorm (p / (p - 1)) w ((dualPrefixMaximal w)^[s] h) ≤
      (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s * weightedLpNorm (p / (p - 1)) w h
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep := weightedLpNorm_dualPrefixMaximal_le hp hw
      (hh.dualPrefixMaximal_iterate hp hw s)
    have hmul := mul_le_mul_of_nonneg_left
      (weightedLpNorm_dualPrefixMaximal_iterate_le hp hw hh s)
      (dualPrefixMaximalOpNorm_nonneg (p / (p - 1)) w)
    exact hstep.trans (hmul.trans_eq (by ring))

/-- Boundedness of `dualPrefixMaximal w` on $\ell_{p/(p-1)}(w)$ for $1 < p$ and
$w \in \mathcal{A}_p$. -/
theorem exists_dualPrefixMaximal_bound {p : ℝ} (hp : 1 < p) {w : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ+ → ℝ, (∀ k, 0 ≤ h k) →
      weightedLpENorm (p / (p - 1)) w (dualPrefixMaximal w h) ≤
        ENNReal.ofReal C * weightedLpENorm (p / (p - 1)) w h := by
  refine ⟨dualPrefixMaximalOpNorm (p / (p - 1)) w, dualPrefixMaximalOpNorm_pos hp hw,
    fun h _ ↦ ?_⟩
  rw [dualPrefixMaximalOpNorm_def,
    ENNReal.ofReal_toReal (hw.dualPrefixMaximalOpENorm_lt_top hp).ne]
  exact weightedLpENorm_dualPrefixMaximal_le hp hw.isPositiveWeight h

/-! ### Section 4: Discrete dual Rubio de Francia iterated algorithm -/

/-- Discrete dual Rubio de Francia iterated operator
$\mathcal{N}'h(n) = \sum_{s=0}^\infty (\mathcal{M}')^s h(n) /
(2^s \|\mathcal{M}'\|_{\ell_{p'}(w)}^s)$. -/
noncomputable def dualRubioAlgo (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  ∑' s : ℕ, ((dualPrefixMaximal w)^[s] h n) /
    ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)

/-- Definitional unfolding of `dualRubioAlgo`. -/
theorem dualRubioAlgo_def (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) :
    dualRubioAlgo p w h n =
      ∑' s : ℕ, ((dualPrefixMaximal w)^[s] h n) /
        ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s) := rfl

/-- Coordinate evaluation of `dualRubioAlgo`. -/
@[simp, grind =]
theorem dualRubioAlgo_apply (p : ℝ) (w h : ℕ+ → ℝ) (n : ℕ+) :
    dualRubioAlgo p w h n =
      ∑' s : ℕ, ((dualPrefixMaximal w)^[s] h n) /
        ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s) := rfl

/-- Pointwise nonnegativity of `dualRubioAlgo` for positive `w` and nonnegative `h`. -/
theorem dualRubioAlgo_nonneg (p : ℝ) {w h : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hh : ∀ k, 0 ≤ h k) (n : ℕ+) : 0 ≤ dualRubioAlgo p w h n := by
  rw [dualRubioAlgo_def]
  exact tsum_nonneg fun s ↦ div_nonneg (dualPrefixMaximal_iterate_nonneg hw hh s n)
    (mul_nonneg (pow_nonneg two_pos.le s)
      (pow_nonneg (dualPrefixMaximalOpNorm_nonneg (p / (p - 1)) w) s))

private noncomputable def dualRubioTerm (p : ℝ) (w h : ℕ+ → ℝ) (s : ℕ) (n : ℕ+) : ℝ :=
  ((dualPrefixMaximal w)^[s] h n) /
    ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)

private theorem dualRubioTerm_nonneg (p : ℝ) {w h : ℕ+ → ℝ} (hw : IsPositiveWeight w)
    (hh : ∀ k, 0 ≤ h k) (s : ℕ) (n : ℕ+) : 0 ≤ dualRubioTerm p w h s n :=
  div_nonneg (dualPrefixMaximal_iterate_nonneg hw hh s n)
    (mul_nonneg (pow_nonneg two_pos.le s)
      (pow_nonneg (dualPrefixMaximalOpNorm_nonneg (p / (p - 1)) w) s))

private theorem dualRubioTerm_eq_smul (p : ℝ) (w h : ℕ+ → ℝ) (s : ℕ) :
    dualRubioTerm p w h s =
      (((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)⁻¹) •
        ((dualPrefixMaximal w)^[s] h) := by
  ext n
  simp [dualRubioTerm, div_eq_inv_mul]

private theorem memWeightedLp_dualRubioTerm {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp (p / (p - 1)) w h) (s : ℕ) :
    MemWeightedLp (p / (p - 1)) w (dualRubioTerm p w h s) := by
  have hp'0 : 0 < p / (p - 1) := zero_lt_one.trans (conjExp_gt_one hp)
  rw [dualRubioTerm_eq_smul]
  exact (hh_lp.dualPrefixMaximal_iterate hp hw s).smul hp'0 _

private theorem weightedLpNorm_dualRubioTerm_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp (p / (p - 1)) w h) (s : ℕ) :
    weightedLpNorm (p / (p - 1)) w (dualRubioTerm p w h s) ≤
      (1 / 2 : ℝ) ^ s * weightedLpNorm (p / (p - 1)) w h := by
  have hp'0 : 0 < p / (p - 1) := zero_lt_one.trans (conjExp_gt_one hp)
  have hop_pos : 0 < dualPrefixMaximalOpNorm (p / (p - 1)) w :=
    dualPrefixMaximalOpNorm_pos hp hw
  have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos two_pos s
  have hops_pos : 0 < (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s := pow_pos hop_pos s
  have hden_pos : 0 < (2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s :=
    mul_pos h2s_pos hops_pos
  rw [dualRubioTerm_eq_smul, weightedLpNorm_smul hp'0, abs_of_pos (inv_pos.mpr hden_pos)]
  have hiter := weightedLpNorm_dualPrefixMaximal_iterate_le hp hw hh_lp s
  calc
    ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)⁻¹ *
        weightedLpNorm (p / (p - 1)) w ((dualPrefixMaximal w)^[s] h) ≤
      ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)⁻¹ *
        ((dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s *
          weightedLpNorm (p / (p - 1)) w h) :=
      mul_le_mul_of_nonneg_left hiter (inv_nonneg.mpr hden_pos.le)
    _ = (1 / 2 : ℝ) ^ s * weightedLpNorm (p / (p - 1)) w h := by
      rw [mul_inv, one_div, inv_pow]
      field_simp [hops_pos.ne']

private theorem summable_weightedLpNorm_dualRubioTerm {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    Summable (fun s : ℕ ↦ weightedLpNorm (p / (p - 1)) w (dualRubioTerm p w h s)) :=
  Summable.of_nonneg_of_le (fun s ↦ weightedLpNorm_nonneg (p / (p - 1)) w _)
    (weightedLpNorm_dualRubioTerm_le hp hw hh_lp)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)

private theorem prefixMaximalENorm_mul_lt_top_of_mem_dual {p : ℝ} (hp : 1 < p) {w f : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hf : MemWeightedLp (p / (p - 1)) w f) (n : ℕ+) :
    prefixMaximalENorm (fun k ↦ w k * f k) n < ⊤ := by
  have hσ_ap : IsPrefixAp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1))) :=
    (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
  have hwf_lp : MemWeightedLp (p / (p - 1)) (fun k ↦ (w k) ^ (1 - p / (p - 1)))
      (fun k ↦ w k * f k) := by
    rw [memWeightedLp_def, ← weightedLpENorm_dual_mul_eq hw.isPositiveWeight f]
    exact memWeightedLp_iff.mp hf
  exact hσ_ap.prefixMaximalENorm_lt_top hwf_lp n

/-- Pointwise summability of the dual Rubio de Francia series for $1 < p$, $w \in \mathcal{A}_p$,
and nonnegative $h \in \ell_{p/(p-1)}(w)$. -/
theorem summable_dualRubioAlgo_term {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h) (n : ℕ+) :
    Summable (fun s : ℕ ↦
      ((dualPrefixMaximal w)^[s] h n) /
        ((2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s)) :=
  summable_of_summable_weightedLpNorm (conjExp_gt_one hp).le hw.isPositiveWeight
    (dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn)
    (memWeightedLp_dualRubioTerm hp hw hh_lp)
    (summable_weightedLpNorm_dualRubioTerm hp hw hh_lp) n

/-- Pointwise domination $h(n) \le \mathcal{N}'h(n)$ for the dual Rubio de Francia algorithm. -/
theorem le_dualRubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h) (n : ℕ+) :
    h n ≤ dualRubioAlgo p w h n := by
  have hsum := summable_dualRubioAlgo_term hp hw hh_nn hh_lp n
  have h0 := hsum.le_tsum 0 fun s _ ↦ dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn s n
  simpa [dualRubioAlgo_def] using h0

/-- Strict positivity of `dualRubioAlgo p w h` at every coordinate when `h` is nonnegative and not
identically zero. -/
theorem isPositiveWeight_dualRubioAlgo_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPositiveWeight (dualRubioAlgo p w h) := by
  rw [isPositiveWeight_def]
  intro n
  obtain ⟨m, hm⟩ := hh_pos
  have hwm_ne : w m * h m ≠ 0 := (mul_pos (hw.isPositiveWeight.pos m) hm).ne'
  have hmax_pos : 0 < prefixMaximal (fun k ↦ w k * h k) n :=
    prefixMaximal_pos_of_exists_ne_zero ⟨m, hwm_ne⟩
      (prefixMaximalENorm_mul_lt_top_of_mem_dual hp hw hh_lp n)
  have hdmax_pos : 0 < dualPrefixMaximal w h n :=
    div_pos hmax_pos (hw.isPositiveWeight.pos n)
  have hterm1_pos : 0 < ((dualPrefixMaximal w)^[1] h n) /
      ((2 : ℝ) ^ (1 : ℕ) * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ (1 : ℕ)) := by
    simp only [Function.iterate_one, pow_one]
    exact div_pos hdmax_pos (mul_pos two_pos (dualPrefixMaximalOpNorm_pos hp hw))
  have hle1 := (summable_dualRubioAlgo_term hp hw hh_nn hh_lp n).le_tsum 1
    fun s _ ↦ dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn s n
  exact hterm1_pos.trans_le hle1

/-- Strict positivity of `dualRubioAlgo p w h` when `IsPositiveWeight h`. -/
theorem isPositiveWeight_dualRubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPositiveWeight (dualRubioAlgo p w h) :=
  isPositiveWeight_dualRubioAlgo_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Closure of `MemWeightedLp (p / (p - 1)) w` under `dualRubioAlgo p w` for nonnegative
sequences. -/
theorem MemWeightedLp.dualRubioAlgo {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w)
    (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    MemWeightedLp (p / (p - 1)) w (Papers.arxiv_2304_14250.dualRubioAlgo p w h) :=
  memWeightedLp_tsum (conjExp_gt_one hp).le hw.isPositiveWeight
    (dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn)
    (memWeightedLp_dualRubioTerm hp hw hh_lp)
    (summable_weightedLpNorm_dualRubioTerm hp hw hh_lp)

/-- Norm bound $\|\mathcal{N}'h\|_{\ell_{p'}(w)} \le 2 \|h\|_{\ell_{p'}(w)}$ in `ℝ` for
`dualRubioAlgo`. -/
theorem weightedLpNorm_dualRubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    weightedLpNorm (p / (p - 1)) w (dualRubioAlgo p w h) ≤
      2 * weightedLpNorm (p / (p - 1)) w h := by
  have htsum := weightedLpNorm_tsum_le (conjExp_gt_one hp).le hw.isPositiveWeight
    (dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn)
    (memWeightedLp_dualRubioTerm hp hw hh_lp)
    (summable_weightedLpNorm_dualRubioTerm hp hw hh_lp)
  have hgeom : Summable (fun s : ℕ ↦ (1 / 2 : ℝ) ^ s * weightedLpNorm (p / (p - 1)) w h) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hcmp := (summable_weightedLpNorm_dualRubioTerm hp hw hh_lp).tsum_le_tsum
    (weightedLpNorm_dualRubioTerm_le hp hw hh_lp) hgeom
  rw [tsum_mul_right, tsum_half_pow] at hcmp
  exact htsum.trans hcmp

/-- Extended-norm bound $\|\mathcal{N}'h\|_{\ell_{p'}(w)} \le 2 \|h\|_{\ell_{p'}(w)}$ in `ℝ≥0∞` for
`dualRubioAlgo`. -/
theorem weightedLpENorm_dualRubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    weightedLpENorm (p / (p - 1)) w (dualRubioAlgo p w h) ≤
      2 * weightedLpENorm (p / (p - 1)) w h := by
  have hmem : MemWeightedLp (p / (p - 1)) w (dualRubioAlgo p w h) :=
    hh_lp.dualRubioAlgo hp hw hh_nn
  rw [← ofReal_weightedLpNorm hmem, ← ofReal_weightedLpNorm hh_lp,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  exact ENNReal.ofReal_le_ofReal (weightedLpNorm_dualRubioAlgo_le hp hw hh_nn hh_lp)

/-- Pointwise dual maximal eigenbound
$\mathcal{M}'(\mathcal{N}'h)(n) \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)} \mathcal{N}'h(n)$. -/
theorem dualPrefixMaximal_dualRubioAlgo_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h)
    (n : ℕ+) :
    dualPrefixMaximal w (dualRubioAlgo p w h) n ≤
      2 * dualPrefixMaximalOpNorm (p / (p - 1)) w * dualRubioAlgo p w h n := by
  have hop_pos : 0 < dualPrefixMaximalOpNorm (p / (p - 1)) w :=
    dualPrefixMaximalOpNorm_pos hp hw
  have hmax_term : ∀ s : ℕ, dualPrefixMaximal w (dualRubioTerm p w h s) n =
      2 * dualPrefixMaximalOpNorm (p / (p - 1)) w * dualRubioTerm p w h (s + 1) n := fun s ↦ by
    have h2s_pos : 0 < (2 : ℝ) ^ s := pow_pos two_pos s
    have hops_pos : 0 < (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s := pow_pos hop_pos s
    have hden_pos : 0 < (2 : ℝ) ^ s * (dualPrefixMaximalOpNorm (p / (p - 1)) w) ^ s :=
      mul_pos h2s_pos hops_pos
    rw [dualRubioTerm_eq_smul, dualPrefixMaximal_smul, abs_of_pos (inv_pos.mpr hden_pos),
      ← Function.iterate_succ_apply' (dualPrefixMaximal w) s h]
    dsimp [dualRubioTerm]
    rw [pow_succ, pow_succ]
    field_simp [(two_pos : (0 : ℝ) < 2).ne', hop_pos.ne', h2s_pos.ne', hops_pos.ne']
  have hpt : ∀ j : ℕ+, Summable (fun s ↦ dualRubioTerm p w h s j) :=
    summable_dualRubioAlgo_term hp hw hh_nn hh_lp
  have hsum_shift : Summable (fun s : ℕ ↦ dualRubioTerm p w h (s + 1) n) :=
    (summable_nat_add_iff 1).mpr (hpt n)
  have hsum_max : Summable (fun s : ℕ ↦ dualPrefixMaximal w (dualRubioTerm p w h s) n) := by
    simp_rw [hmax_term]
    exact hsum_shift.mul_left _
  have hfin : prefixMaximalENorm (fun j ↦ w j * dualRubioAlgo p w h j) n < ⊤ :=
    prefixMaximalENorm_mul_lt_top_of_mem_dual hp hw (hh_lp.dualRubioAlgo hp hw hh_nn) n
  have hsub := dualPrefixMaximal_tsum_le hw.isPositiveWeight
    (dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn) hpt hfin hsum_max
  change dualPrefixMaximal w (dualRubioAlgo p w h) n ≤ _ at hsub
  refine hsub.trans ?_
  simp_rw [hmax_term]
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg two_pos.le hop_pos.le)
  have hsplit := (hpt n).sum_add_tsum_nat_add 1
  have h0_nn : 0 ≤ ∑ i ∈ Finset.range 1, dualRubioTerm p w h i n :=
    Finset.sum_nonneg fun i _ ↦ dualRubioTerm_nonneg p hw.isPositiveWeight hh_nn i n
  change ∑' s : ℕ, dualRubioTerm p w h (s + 1) n ≤ ∑' s : ℕ, dualRubioTerm p w h s n
  linarith

/-- Pointwise maximal eigenbound
$\mathcal{M}((\mathcal{N}'h) w)(n) \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)} (\mathcal{N}'h(n) w(n))$.
-/
theorem prefixMaximal_dualRubioAlgo_mul_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_lp : MemWeightedLp (p / (p - 1)) w h)
    (n : ℕ+) :
    prefixMaximal (fun k ↦ dualRubioAlgo p w h k * w k) n ≤
      2 * dualPrefixMaximalOpNorm (p / (p - 1)) w * (dualRubioAlgo p w h n * w n) := by
  have hcomm : (fun k ↦ dualRubioAlgo p w h k * w k) = fun k ↦ w k * dualRubioAlgo p w h k := by
    ext k; ring
  have hd := dualPrefixMaximal_dualRubioAlgo_le hp hw hh_nn hh_lp n
  rw [dualPrefixMaximal_def, div_le_iff₀ (hw.isPositiveWeight.pos n)] at hd
  rw [hcomm]
  exact hd.trans_eq (by ring)

private theorem isPrefixA1_and_norm_dualRubioAlgo_mul_of_exists_pos {p : ℝ} (hp : 1 < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixA1 (fun k ↦ dualRubioAlgo p w h k * w k) ∧
      prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k) ≤
        2 * dualPrefixMaximalOpNorm (p / (p - 1)) w := by
  have hpos : IsPositiveWeight (fun k ↦ dualRubioAlgo p w h k * w k) :=
    (isPositiveWeight_dualRubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp).mul hw.isPositiveWeight
  have hC_nn : 0 ≤ 2 * dualPrefixMaximalOpNorm (p / (p - 1)) w :=
    mul_nonneg two_pos.le (dualPrefixMaximalOpNorm_nonneg (p / (p - 1)) w)
  refine prefixA1Norm_le_of_forall_le hpos hC_nn fun k ↦ ?_
  have hcomm : (fun j ↦ dualRubioAlgo p w h j * w j) = fun j ↦ w j * dualRubioAlgo p w h j := by
    ext j; ring
  have hfin : prefixMaximalENorm (fun j ↦ dualRubioAlgo p w h j * w j) k < ⊤ := by
    rw [hcomm]
    exact prefixMaximalENorm_mul_lt_top_of_mem_dual hp hw (hh_lp.dualRubioAlgo hp hw hh_nn) k
  rw [← ofReal_prefixMaximal hfin, ← ENNReal.ofReal_mul hC_nn]
  exact ENNReal.ofReal_le_ofReal (prefixMaximal_dualRubioAlgo_mul_le hp hw hh_nn hh_lp k)

/-- Membership $(\mathcal{N}'h) w \in \mathcal{A}_1$ for nonnegative, not identically zero
$h \in \ell_{p/(p-1)}(w)$. -/
theorem isPrefixA1_dualRubioAlgo_mul_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixA1 (fun k ↦ dualRubioAlgo p w h k * w k) :=
  (isPrefixA1_and_norm_dualRubioAlgo_mul_of_exists_pos hp hw hh_nn hh_pos hh_lp).1

/-- Bound $[(\mathcal{N}'h) w]_{\mathcal{A}_1} \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)}$ for
nonnegative, not identically zero $h \in \ell_{p/(p-1)}(w)$. -/
theorem prefixA1Norm_dualRubioAlgo_mul_le_of_exists_pos {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k) ≤
      2 * dualPrefixMaximalOpNorm (p / (p - 1)) w :=
  (isPrefixA1_and_norm_dualRubioAlgo_mul_of_exists_pos hp hw hh_nn hh_pos hh_lp).2

/-- Membership $(\mathcal{N}'h) w \in \mathcal{A}_1$ when `IsPositiveWeight h` and
$h \in \ell_{p/(p-1)}(w)$. -/
theorem isPrefixA1_dualRubioAlgo_mul {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixA1 (fun k ↦ dualRubioAlgo p w h k * w k) :=
  isPrefixA1_dualRubioAlgo_mul_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Bound $[(\mathcal{N}'h) w]_{\mathcal{A}_1} \le 2 \|\mathcal{M}'\|_{\ell_{p'}(w)}$ when
`IsPositiveWeight h` and $h \in \ell_{p/(p-1)}(w)$. -/
theorem prefixA1Norm_dualRubioAlgo_mul_le {p : ℝ} (hp : 1 < p) {w h : ℕ+ → ℝ}
    (hw : IsPrefixAp p w) (hh : IsPositiveWeight h) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k) ≤
      2 * dualPrefixMaximalOpNorm (p / (p - 1)) w :=
  prefixA1Norm_dualRubioAlgo_mul_le_of_exists_pos hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-! ### Section 5: Reverse factorization of weights -/

private theorem isPrefixA1_rpow_neg_le {v : ℕ+ → ℝ} (hv : IsPrefixA1 v) {r : ℝ} (hr : 0 ≤ r)
    {k n : ℕ+} (hk : k ∈ prefixInterval n) :
    (v k) ^ (-r) ≤
      (prefixA1Norm v) ^ r * ((∑ j ∈ prefixInterval n, v j) / (n : ℝ)) ^ (-r) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hA_pos : 0 < (∑ j ∈ prefixInterval n, v j) / (n : ℝ) :=
    div_pos (hv.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
  have hC_pos : 0 < prefixA1Norm v := lt_of_lt_of_le zero_lt_one hv.one_le_norm
  have hdiv_le : ((∑ j ∈ prefixInterval n, v j) / (n : ℝ)) / prefixA1Norm v ≤ v k :=
    (div_le_iff₀' hC_pos).mpr (hv.avg_le_norm_mul (mem_prefixInterval.mp hk))
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hA_pos hC_pos) hdiv_le (neg_nonpos.mpr hr)
  rwa [Real.div_rpow hA_pos.le hC_pos.le, div_eq_mul_inv, ← Real.rpow_neg hC_pos.le,
    neg_neg, mul_comm] at hpow

private theorem isPrefixAp_and_norm_mul_rpow_neg_of_isPrefixA1 {p p₀ : ℝ} (hp : 1 < p)
    (hp₀ : p < p₀) {w v : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hv : IsPrefixA1 v) :
    IsPrefixAp p₀ (fun k ↦ w k * (v k) ^ (-(p₀ - p))) ∧
      prefixApNorm p₀ (fun k ↦ w k * (v k) ^ (-(p₀ - p))) ≤
        (prefixA1Norm v) ^ (p₀ - p) * prefixApNorm p w := by
  have hp₀_gt : 1 < p₀ := hp.trans hp₀
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀_gt
  have hp₀p : 0 < p₀ - p := sub_pos.mpr hp₀
  have hu_pos : IsPositiveWeight (fun k ↦ w k * (v k) ^ (-(p₀ - p))) :=
    hw.isPositiveWeight.mul (hv.isPositiveWeight.rpow _)
  have hC_nn : 0 ≤ (prefixA1Norm v) ^ (p₀ - p) * prefixApNorm p w :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv.one_le_norm) _)
      (zero_le_one.trans hw.one_le_norm)
  refine prefixApNorm_le_of_forall_le hp₀_gt hu_pos hC_nn fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let W : ℝ := (∑ k ∈ prefixInterval n, w k) / (n : ℝ)
  let V : ℝ := (∑ k ∈ prefixInterval n, v k) / (n : ℝ)
  let S : ℝ := (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)
  have hW_nn : 0 ≤ W := div_nonneg (hw.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le
  have hV_pos : 0 < V := div_pos (hv.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
  have hS_nn : 0 ≤ S :=
    div_nonneg ((hw.isPositiveWeight.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hsum1 : ∑ k ∈ prefixInterval n, w k * (v k) ^ (-(p₀ - p)) ≤
      ((prefixA1Norm v) ^ (p₀ - p) * V ^ (-(p₀ - p))) * ∑ k ∈ prefixInterval n, w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_comm (w k)]
    exact mul_le_mul_of_nonneg_right (isPrefixA1_rpow_neg_le hv hp₀p.le hk)
      (hw.isPositiveWeight.nonneg k)
  have hfac1 : (∑ k ∈ prefixInterval n, w k * (v k) ^ (-(p₀ - p))) / (n : ℝ) ≤
      (prefixA1Norm v) ^ (p₀ - p) * W * V ^ (-(p₀ - p)) :=
    (div_le_div_of_nonneg_right hsum1 hn_pos.le).trans_eq (by dsimp [W]; ring)
  let γ : ℝ := (p₀ - 1) / (p - 1)
  let ν : ℝ := (p₀ - 1) / (p₀ - p)
  have hγν : γ.HolderConjugate ν :=
    ⟨by dsimp [γ, ν]; field_simp [hp1.ne', hp₀1.ne', hp₀p.ne']; ring,
      div_pos hp₀1 hp1, div_pos hp₀1 hp₀p⟩
  have hcongr2 : ∑ k ∈ prefixInterval n,
      (w k * (v k) ^ (-(p₀ - p))) ^ (-(1 / (p₀ - 1))) =
      ∑ k ∈ prefixInterval n,
        (w k) ^ (-(1 / (p₀ - 1))) * (v k) ^ ((p₀ - p) / (p₀ - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Real.mul_rpow (hw.isPositiveWeight.nonneg k)
          (Real.rpow_nonneg (hv.isPositiveWeight.nonneg k) _),
        ← Real.rpow_mul (hv.isPositiveWeight.nonneg k),
        show -(p₀ - p) * -(1 / (p₀ - 1)) = (p₀ - p) / (p₀ - 1) by field_simp [hp₀1.ne']]
  have hhold := unweighted_holder_finset (prefixInterval n) hγν
    (f := fun k ↦ (w k) ^ (-(1 / (p₀ - 1))))
    (g := fun k ↦ (v k) ^ ((p₀ - p) / (p₀ - 1)))
    (fun k _ ↦ Real.rpow_nonneg (hw.isPositiveWeight.nonneg k) _)
    (fun k _ ↦ Real.rpow_nonneg (hv.isPositiveWeight.nonneg k) _)
  have hfγ : ∑ k ∈ prefixInterval n, ((w k) ^ (-(1 / (p₀ - 1)))) ^ γ =
      ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hw.isPositiveWeight.nonneg k)]
      congr 1; dsimp [γ]; field_simp [hp1.ne', hp₀1.ne']
  have hgν : ∑ k ∈ prefixInterval n, ((v k) ^ ((p₀ - p) / (p₀ - 1))) ^ ν =
      ∑ k ∈ prefixInterval n, v k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hv.isPositiveWeight.nonneg k),
        show ((p₀ - p) / (p₀ - 1)) * ν = 1 by dsimp [ν]; field_simp [hp₀1.ne', hp₀p.ne'],
        Real.rpow_one]
  rw [← hcongr2, hfγ, hgν] at hhold
  have havg2_nn : 0 ≤ (∑ k ∈ prefixInterval n,
      (w k * (v k) ^ (-(p₀ - p))) ^ (-(1 / (p₀ - 1)))) / (n : ℝ) :=
    div_nonneg ((hu_pos.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hfac2 : ((∑ k ∈ prefixInterval n,
      (w k * (v k) ^ (-(p₀ - p))) ^ (-(1 / (p₀ - 1)))) / (n : ℝ)) ^ (p₀ - 1) ≤
      S ^ (p - 1) * V ^ (p₀ - p) := by
    have hdiv := div_le_div_of_nonneg_right hhold hn_pos.le
    have hr := Real.rpow_le_rpow havg2_nn hdiv hp₀1.le
    have hSw_nn : 0 ≤ ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1))) :=
      (hw.isPositiveWeight.rpow _).sum_prefixInterval_nonneg n
    have hSv_nn : 0 ≤ ∑ k ∈ prefixInterval n, v k :=
      hv.isPositiveWeight.sum_prefixInterval_nonneg n
    have h1γ : (1 / γ) * (p₀ - 1) = p - 1 := by dsimp [γ]; field_simp [hp1.ne', hp₀1.ne']
    have h1ν : (1 / ν) * (p₀ - 1) = p₀ - p := by dsimp [ν]; field_simp [hp₀1.ne', hp₀p.ne']
    have hn_split : (n : ℝ) ^ (p₀ - 1) = (n : ℝ) ^ (p - 1) * (n : ℝ) ^ (p₀ - p) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hSw_nn _) (Real.rpow_nonneg hSv_nn _))
        hn_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hSw_nn _) (Real.rpow_nonneg hSv_nn _),
      ← Real.rpow_mul hSw_nn, h1γ, ← Real.rpow_mul hSv_nn, h1ν, hn_split,
      ← div_mul_div_comm, ← Real.div_rpow hSw_nn hn_pos.le,
      ← Real.div_rpow hSv_nn hn_pos.le] at hr
    exact hr
  have hmul := mul_le_mul hfac1 hfac2 (Real.rpow_nonneg havg2_nn _)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv.one_le_norm) _) hW_nn)
      (Real.rpow_nonneg hV_pos.le _))
  have hVc : V ^ (-(p₀ - p)) * V ^ (p₀ - p) = 1 := by
    rw [← Real.rpow_add hV_pos, neg_add_cancel, Real.rpow_zero]
  have hrew : ((prefixA1Norm v) ^ (p₀ - p) * W * V ^ (-(p₀ - p))) *
      (S ^ (p - 1) * V ^ (p₀ - p)) =
      (prefixA1Norm v) ^ (p₀ - p) * (W * S ^ (p - 1)) := by
    calc
      ((prefixA1Norm v) ^ (p₀ - p) * W * V ^ (-(p₀ - p))) * (S ^ (p - 1) * V ^ (p₀ - p)) =
          (prefixA1Norm v) ^ (p₀ - p) * (W * S ^ (p - 1)) *
            (V ^ (-(p₀ - p)) * V ^ (p₀ - p)) := by ring
      _ = (prefixA1Norm v) ^ (p₀ - p) * (W * S ^ (p - 1)) := by rw [hVc, mul_one]
  exact (hmul.trans_eq hrew).trans (mul_le_mul_of_nonneg_left (hw.pairing_le_norm hp n)
    (Real.rpow_nonneg (zero_le_one.trans hv.one_le_norm) _))

/-- Reverse factorization membership $w (\mathcal{N}h)^{-(p_0 - p)} \in \mathcal{A}_{p_0}$ for
$1 < p < p_0$, $w \in \mathcal{A}_p$, and nonnegative, not identically zero $h \in \ell_p(w)$. -/
theorem isPrefixAp_mul_rubioAlgo_rpow_neg_of_exists_pos {p p₀ : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp p w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (rubioAlgo p w h k) ^ (-(p₀ - p))) :=
  (isPrefixAp_and_norm_mul_rpow_neg_of_isPrefixA1 hp hp₀ hw
    (isPrefixA1_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp)).1

/-- Reverse factorization norm bound
$[w (\mathcal{N}h)^{-(p_0 - p)}]_{\mathcal{A}_{p_0}} \le
[\mathcal{N}h]_{\mathcal{A}_1}^{p_0 - p} [w]_{\mathcal{A}_p}$ for nonnegative, not identically
zero $h \in \ell_p(w)$. -/
theorem prefixApNorm_mul_rubioAlgo_rpow_neg_le_of_exists_pos {p p₀ : ℝ} (hp : 1 < p)
    (hp₀ : p < p₀) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k)
    (hh_pos : ∃ m : ℕ+, 0 < h m) (hh_lp : MemWeightedLp p w h) :
    prefixApNorm p₀ (fun k ↦ w k * (rubioAlgo p w h k) ^ (-(p₀ - p))) ≤
      (prefixA1Norm (rubioAlgo p w h)) ^ (p₀ - p) * prefixApNorm p w :=
  (isPrefixAp_and_norm_mul_rpow_neg_of_isPrefixA1 hp hp₀ hw
    (isPrefixA1_rubioAlgo_of_exists_pos hp hw hh_nn hh_pos hh_lp)).2

/-- Reverse factorization membership $w (\mathcal{N}h)^{-(p_0 - p)} \in \mathcal{A}_{p_0}$ for
$1 < p < p_0$, $w \in \mathcal{A}_p$, and positive weight $h \in \ell_p(w)$. -/
theorem isPrefixAp_mul_rubioAlgo_rpow_neg {p p₀ : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp p w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (rubioAlgo p w h k) ^ (-(p₀ - p))) :=
  isPrefixAp_mul_rubioAlgo_rpow_neg_of_exists_pos hp hp₀ hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Reverse factorization norm bound
$[w (\mathcal{N}h)^{-(p_0 - p)}]_{\mathcal{A}_{p_0}} \le
[\mathcal{N}h]_{\mathcal{A}_1}^{p_0 - p} [w]_{\mathcal{A}_p}$ for $1 < p < p_0$,
$w \in \mathcal{A}_p$, and positive weight $h \in \ell_p(w)$. -/
theorem prefixApNorm_mul_rubioAlgo_rpow_neg_le {p p₀ : ℝ} (hp : 1 < p) (hp₀ : p < p₀)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp p w h) :
    prefixApNorm p₀ (fun k ↦ w k * (rubioAlgo p w h k) ^ (-(p₀ - p))) ≤
      (prefixA1Norm (rubioAlgo p w h)) ^ (p₀ - p) * prefixApNorm p w :=
  prefixApNorm_mul_rubioAlgo_rpow_neg_le_of_exists_pos hp hp₀ hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

private theorem isPrefixAp_and_norm_mul_dual_rpow_of_isPrefixA1 {p₀ p : ℝ} (hp₀ : 1 < p₀)
    (hp : p₀ < p) {w v : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hv_pos : IsPositiveWeight v)
    (hvw_a1 : IsPrefixA1 (fun k ↦ v k * w k)) :
    IsPrefixAp p₀ (fun k ↦ w k * (v k) ^ ((p - p₀) / (p - 1))) ∧
      prefixApNorm p₀ (fun k ↦ w k * (v k) ^ ((p - p₀) / (p - 1))) ≤
        (prefixA1Norm (fun k ↦ v k * w k)) ^ ((p - p₀) / (p - 1)) *
          (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) := by
  have hp_gt : 1 < p := hp₀.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp_gt
  have hp₀1 : 0 < p₀ - 1 := sub_pos.mpr hp₀
  have hpp₀ : 0 < p - p₀ := sub_pos.mpr hp
  have hw₀_pos : IsPositiveWeight (fun k ↦ w k * (v k) ^ ((p - p₀) / (p - 1))) :=
    hw.isPositiveWeight.mul (hv_pos.rpow _)
  have hC1_nn : 0 ≤ prefixA1Norm (fun k ↦ v k * w k) :=
    zero_le_one.trans hvw_a1.one_le_norm
  have hCp_nn : 0 ≤ prefixApNorm p w := zero_le_one.trans hw.one_le_norm
  have hC_nn : 0 ≤ (prefixA1Norm (fun k ↦ v k * w k)) ^ ((p - p₀) / (p - 1)) *
      (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) :=
    mul_nonneg (Real.rpow_nonneg hC1_nn _) (Real.rpow_nonneg hCp_nn _)
  refine prefixApNorm_le_of_forall_le hp₀ hw₀_pos hC_nn fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let W : ℝ := (∑ k ∈ prefixInterval n, w k) / (n : ℝ)
  let U : ℝ := (∑ k ∈ prefixInterval n, v k * w k) / (n : ℝ)
  let S : ℝ := (∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1)))) / (n : ℝ)
  have hW_nn : 0 ≤ W := div_nonneg (hw.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le
  have hU_pos : 0 < U := div_pos (hvw_a1.isPositiveWeight.sum_prefixInterval_pos n) hn_pos
  have hS_nn : 0 ≤ S :=
    div_nonneg ((hw.isPositiveWeight.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  let ν : ℝ := (p - 1) / (p₀ - 1)
  let γ : ℝ := (p - 1) / (p - p₀)
  have hνγ : ν.HolderConjugate γ :=
    ⟨by dsimp [ν, γ]; field_simp [hp1.ne', hp₀1.ne', hpp₀.ne']; ring,
      div_pos hp1 hp₀1, div_pos hp1 hpp₀⟩
  have hhold := weighted_holder_finset (prefixInterval n) hνγ
    (w := w) (f := fun _ ↦ 1) (g := fun k ↦ (v k) ^ ((p - p₀) / (p - 1)))
    (fun k _ ↦ hw.isPositiveWeight.nonneg k)
    (fun _ _ ↦ zero_le_one)
    (fun k _ ↦ Real.rpow_nonneg (hv_pos.nonneg k) _)
  have hlhs1 : ∑ k ∈ prefixInterval n, w k * 1 * (v k) ^ ((p - p₀) / (p - 1)) =
      ∑ k ∈ prefixInterval n, w k * (v k) ^ ((p - p₀) / (p - 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hfν : ∑ k ∈ prefixInterval n, w k * (1 : ℝ) ^ ν = ∑ k ∈ prefixInterval n, w k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Real.one_rpow, mul_one]
  have hgγ : ∑ k ∈ prefixInterval n, w k * ((v k) ^ ((p - p₀) / (p - 1))) ^ γ =
      ∑ k ∈ prefixInterval n, v k * w k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hv_pos.nonneg k),
        show ((p - p₀) / (p - 1)) * γ = 1 by dsimp [γ]; field_simp [hp1.ne', hpp₀.ne'],
        Real.rpow_one, mul_comm]
  have h1ν : 1 / ν = (p₀ - 1) / (p - 1) := by dsimp [ν]; field_simp [hp1.ne', hp₀1.ne']
  have h1γ : 1 / γ = (p - p₀) / (p - 1) := by dsimp [γ]; field_simp [hp1.ne', hpp₀.ne']
  rw [hlhs1, hfν, hgγ, h1ν, h1γ] at hhold
  have hfac1 : (∑ k ∈ prefixInterval n, w k * (v k) ^ ((p - p₀) / (p - 1))) / (n : ℝ) ≤
      W ^ ((p₀ - 1) / (p - 1)) * U ^ ((p - p₀) / (p - 1)) := by
    have hn_split : (n : ℝ) =
        (n : ℝ) ^ ((p₀ - 1) / (p - 1)) * (n : ℝ) ^ ((p - p₀) / (p - 1)) := by
      rw [← Real.rpow_add hn_pos,
        show (p₀ - 1) / (p - 1) + (p - p₀) / (p - 1) = 1 by field_simp [hp1.ne']; ring,
        Real.rpow_one]
    have hdiv := div_le_div_of_nonneg_right hhold hn_pos.le
    refine hdiv.trans_eq ?_
    nth_rw 1 [hn_split]
    rw [← div_mul_div_comm,
      ← Real.div_rpow (hw.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le,
      ← Real.div_rpow (hvw_a1.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le]
  let r : ℝ := (p - p₀) / ((p₀ - 1) * (p - 1))
  have hr_pos : 0 < r := div_pos hpp₀ (mul_pos hp₀1 hp1)
  have hcongr2 : ∑ k ∈ prefixInterval n,
      (w k * (v k) ^ ((p - p₀) / (p - 1))) ^ (-(1 / (p₀ - 1))) =
      ∑ k ∈ prefixInterval n, (v k * w k) ^ (-r) * (w k) ^ (-(1 / (p - 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hw_split : (w k) ^ (-(1 / (p₀ - 1))) =
          (w k) ^ (-r) * (w k) ^ (-(1 / (p - 1))) := by
        rw [← Real.rpow_add (hw.isPositiveWeight.pos k)]
        congr 1; dsimp [r]; field_simp [hp1.ne', hp₀1.ne']; ring
      have hv_exp : ((p - p₀) / (p - 1)) * -(1 / (p₀ - 1)) = -r := by
        dsimp [r]; field_simp [hp1.ne', hp₀1.ne']
      rw [Real.mul_rpow (hw.isPositiveWeight.nonneg k) (Real.rpow_nonneg (hv_pos.nonneg k) _),
        ← Real.rpow_mul (hv_pos.nonneg k), hv_exp, hw_split,
        Real.mul_rpow (hv_pos.nonneg k) (hw.isPositiveWeight.nonneg k)]
      ring
  have hsum2 : ∑ k ∈ prefixInterval n, (v k * w k) ^ (-r) * (w k) ^ (-(1 / (p - 1))) ≤
      ((prefixA1Norm (fun j ↦ v j * w j)) ^ r * U ^ (-r)) *
        ∑ k ∈ prefixInterval n, (w k) ^ (-(1 / (p - 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (isPrefixA1_rpow_neg_le hvw_a1 hr_pos.le hk)
      (Real.rpow_nonneg (hw.isPositiveWeight.nonneg k) _)
  have havg2_nn : 0 ≤ (∑ k ∈ prefixInterval n,
      (w k * (v k) ^ ((p - p₀) / (p - 1))) ^ (-(1 / (p₀ - 1)))) / (n : ℝ) :=
    div_nonneg ((hw₀_pos.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
  have hfac2 : ((∑ k ∈ prefixInterval n,
      (w k * (v k) ^ ((p - p₀) / (p - 1))) ^ (-(1 / (p₀ - 1)))) / (n : ℝ)) ^ (p₀ - 1) ≤
      (prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
        U ^ (-((p - p₀) / (p - 1))) * S ^ (p₀ - 1) := by
    have hdiv : (∑ k ∈ prefixInterval n,
        (w k * (v k) ^ ((p - p₀) / (p - 1))) ^ (-(1 / (p₀ - 1)))) / (n : ℝ) ≤
        ((prefixA1Norm (fun j ↦ v j * w j)) ^ r * U ^ (-r)) * S := by
      rw [hcongr2]
      exact (div_le_div_of_nonneg_right hsum2 hn_pos.le).trans_eq (by dsimp [S]; ring)
    have hr_pow := Real.rpow_le_rpow havg2_nn hdiv hp₀1.le
    have hr1 : r * (p₀ - 1) = (p - p₀) / (p - 1) := by
      dsimp [r]; field_simp [hp1.ne', hp₀1.ne']
    have hr2 : -r * (p₀ - 1) = -((p - p₀) / (p - 1)) := by
      dsimp [r]; field_simp [hp1.ne', hp₀1.ne']
    rwa [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC1_nn _) (Real.rpow_nonneg hU_pos.le _))
        hS_nn,
      Real.mul_rpow (Real.rpow_nonneg hC1_nn _) (Real.rpow_nonneg hU_pos.le _),
      ← Real.rpow_mul hC1_nn, hr1, ← Real.rpow_mul hU_pos.le, hr2] at hr_pow
  have hmul := mul_le_mul hfac1 hfac2 (Real.rpow_nonneg havg2_nn _)
    (mul_nonneg (Real.rpow_nonneg hW_nn _) (Real.rpow_nonneg hU_pos.le _))
  have hUc : U ^ ((p - p₀) / (p - 1)) * U ^ (-((p - p₀) / (p - 1))) = 1 := by
    rw [← Real.rpow_add hU_pos, add_neg_cancel, Real.rpow_zero]
  have hWS : W ^ ((p₀ - 1) / (p - 1)) * S ^ (p₀ - 1) =
      (W * S ^ (p - 1)) ^ ((p₀ - 1) / (p - 1)) := by
    rw [Real.mul_rpow hW_nn (Real.rpow_nonneg hS_nn _), ← Real.rpow_mul hS_nn,
      show (p - 1) * ((p₀ - 1) / (p - 1)) = p₀ - 1 by field_simp [hp1.ne']]
  have hrew : (W ^ ((p₀ - 1) / (p - 1)) * U ^ ((p - p₀) / (p - 1))) *
      ((prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
        U ^ (-((p - p₀) / (p - 1))) * S ^ (p₀ - 1)) =
      (prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
        (W * S ^ (p - 1)) ^ ((p₀ - 1) / (p - 1)) := by
    calc
      (W ^ ((p₀ - 1) / (p - 1)) * U ^ ((p - p₀) / (p - 1))) *
          ((prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
            U ^ (-((p - p₀) / (p - 1))) * S ^ (p₀ - 1)) =
        (prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
          (W ^ ((p₀ - 1) / (p - 1)) * S ^ (p₀ - 1)) *
          (U ^ ((p - p₀) / (p - 1)) * U ^ (-((p - p₀) / (p - 1)))) := by ring
      _ = (prefixA1Norm (fun j ↦ v j * w j)) ^ ((p - p₀) / (p - 1)) *
            (W * S ^ (p - 1)) ^ ((p₀ - 1) / (p - 1)) := by rw [hUc, mul_one, hWS]
  exact (hmul.trans_eq hrew).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hW_nn (Real.rpow_nonneg hS_nn _))
      (hw.pairing_le_norm hp_gt n) (div_pos hp₀1 hp1).le)
    (Real.rpow_nonneg hC1_nn _))

/-- Dual reverse factorization membership
$w (\mathcal{N}'h)^{(p - p_0)/(p - 1)} \in \mathcal{A}_{p_0}$ for $1 < p_0 < p$,
$w \in \mathcal{A}_p$, and nonnegative, not identically zero $h \in \ell_{p/(p-1)}(w)$. -/
theorem isPrefixAp_mul_dualRubioAlgo_rpow_of_exists_pos {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : p₀ < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k) (hh_pos : ∃ m : ℕ+, 0 < h m)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) :=
  (isPrefixAp_and_norm_mul_dual_rpow_of_isPrefixA1 hp₀ hp hw
    (isPositiveWeight_dualRubioAlgo_of_exists_pos (hp₀.trans hp) hw hh_nn hh_pos hh_lp)
    (isPrefixA1_dualRubioAlgo_mul_of_exists_pos (hp₀.trans hp) hw hh_nn hh_pos hh_lp)).1

/-- Dual reverse factorization norm bound for $1 < p_0 < p$, $w \in \mathcal{A}_p$, and
nonnegative, not identically zero $h \in \ell_{p/(p-1)}(w)$. -/
theorem prefixApNorm_mul_dualRubioAlgo_rpow_le_of_exists_pos {p₀ p : ℝ} (hp₀ : 1 < p₀)
    (hp : p₀ < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k)
    (hh_pos : ∃ m : ℕ+, 0 < h m) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixApNorm p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) ≤
      (prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k)) ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) :=
  (isPrefixAp_and_norm_mul_dual_rpow_of_isPrefixA1 hp₀ hp hw
    (isPositiveWeight_dualRubioAlgo_of_exists_pos (hp₀.trans hp) hw hh_nn hh_pos hh_lp)
    (isPrefixA1_dualRubioAlgo_mul_of_exists_pos (hp₀.trans hp) hw hh_nn hh_pos hh_lp)).2

/-- Dual reverse factorization membership
$w (\mathcal{N}'h)^{(p - p_0)/(p - 1)} \in \mathcal{A}_{p_0}$ for $1 < p_0 < p$,
$w \in \mathcal{A}_p$, and positive weight $h \in \ell_{p/(p-1)}(w)$. -/
theorem isPrefixAp_mul_dualRubioAlgo_rpow {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : p₀ < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) :=
  isPrefixAp_mul_dualRubioAlgo_rpow_of_exists_pos hp₀ hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Dual reverse factorization norm bound
$[w (\mathcal{N}'h)^{(p - p_0)/(p - 1)}]_{\mathcal{A}_{p_0}} \le
[(\mathcal{N}'h) w]_{\mathcal{A}_1}^{(p - p_0)/(p - 1)} [w]_{\mathcal{A}_p}^{(p_0 - 1)/(p - 1)}$
for $1 < p_0 < p$, $w \in \mathcal{A}_p$, and positive weight $h \in \ell_{p/(p-1)}(w)$. -/
theorem prefixApNorm_mul_dualRubioAlgo_rpow_le {p₀ p : ℝ} (hp₀ : 1 < p₀) (hp : p₀ < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixApNorm p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) ≤
      (prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k)) ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) :=
  prefixApNorm_mul_dualRubioAlgo_rpow_le_of_exists_pos hp₀ hp hw hh.nonneg ⟨1, hh.pos 1⟩ hh_lp

/-- Unified dual reverse factorization membership
$w (\mathcal{N}'h)^{(p - p_0)/(p - 1)} \in \mathcal{A}_{p_0}$ for $1 \le p_0 < p$ and nonnegative,
not identically zero $h \in \ell_{p/(p-1)}(w)$ (including the endpoint $p_0 = 1$). -/
theorem isPrefixAp_mul_dualRubioAlgo_rpow_of_one_le_of_exists_pos {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : p₀ < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k)
    (hh_pos : ∃ m : ℕ+, 0 < h m) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) := by
  rcases hp₀.eq_or_lt with rfl | hp₀_lt
  · have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hfn : (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - 1) / (p - 1))) =
        fun k ↦ dualRubioAlgo p w h k * w k := by
      ext k; rw [div_self hp1, Real.rpow_one, mul_comm]
    rw [hfn, isPrefixAp_one_iff]
    exact isPrefixA1_dualRubioAlgo_mul_of_exists_pos hp hw hh_nn hh_pos hh_lp
  · exact isPrefixAp_mul_dualRubioAlgo_rpow_of_exists_pos hp₀_lt hp hw hh_nn hh_pos hh_lp

/-- Unified dual reverse factorization norm bound for $1 \le p_0 < p$ and nonnegative, not
identically zero $h \in \ell_{p/(p-1)}(w)$ (including the endpoint $p_0 = 1$). -/
theorem prefixApNorm_mul_dualRubioAlgo_rpow_le_of_one_le_of_exists_pos {p₀ p : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : p₀ < p) {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh_nn : ∀ k, 0 ≤ h k)
    (hh_pos : ∃ m : ℕ+, 0 < h m) (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixApNorm p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) ≤
      (prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k)) ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) := by
  rcases hp₀.eq_or_lt with rfl | hp₀_lt
  · have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hfn : (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - 1) / (p - 1))) =
        fun k ↦ dualRubioAlgo p w h k * w k := by
      ext k; rw [div_self hp1, Real.rpow_one, mul_comm]
    rw [hfn, prefixApNorm_one, div_self hp1, sub_self, zero_div, Real.rpow_one, Real.rpow_zero,
      mul_one]
  · exact prefixApNorm_mul_dualRubioAlgo_rpow_le_of_exists_pos hp₀_lt hp hw hh_nn hh_pos hh_lp

/-- Unified dual reverse factorization membership
$w (\mathcal{N}'h)^{(p - p_0)/(p - 1)} \in \mathcal{A}_{p_0}$ for $1 \le p_0 < p$,
$w \in \mathcal{A}_p$, and positive weight $h \in \ell_{p/(p-1)}(w)$. -/
theorem isPrefixAp_mul_dualRubioAlgo_rpow_of_one_le {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    IsPrefixAp p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) :=
  isPrefixAp_mul_dualRubioAlgo_rpow_of_one_le_of_exists_pos hp₀ hp hw hh.nonneg ⟨1, hh.pos 1⟩
    hh_lp

/-- Unified dual reverse factorization norm bound
$[w (\mathcal{N}'h)^{(p - p_0)/(p - 1)}]_{\mathcal{A}_{p_0}} \le
[(\mathcal{N}'h) w]_{\mathcal{A}_1}^{(p - p_0)/(p - 1)} [w]_{\mathcal{A}_p}^{(p_0 - 1)/(p - 1)}$
for $1 \le p_0 < p$, $w \in \mathcal{A}_p$, and positive weight $h \in \ell_{p/(p-1)}(w)$. -/
theorem prefixApNorm_mul_dualRubioAlgo_rpow_le_of_one_le {p₀ p : ℝ} (hp₀ : 1 ≤ p₀) (hp : p₀ < p)
    {w h : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hh : IsPositiveWeight h)
    (hh_lp : MemWeightedLp (p / (p - 1)) w h) :
    prefixApNorm p₀ (fun k ↦ w k * (dualRubioAlgo p w h k) ^ ((p - p₀) / (p - 1))) ≤
      (prefixA1Norm (fun k ↦ dualRubioAlgo p w h k * w k)) ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) :=
  prefixApNorm_mul_dualRubioAlgo_rpow_le_of_one_le_of_exists_pos hp₀ hp hw hh.nonneg ⟨1, hh.pos 1⟩
    hh_lp

end Papers.arxiv_2304_14250
