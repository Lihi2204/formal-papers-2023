module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_08536.PenalizedObjective
public import Papers.arxiv_2305_08536.RandomRounding

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cosine Approximation Ratio, Penalized Phase-Range Guarantees, and Rounding Benchmarks

Formalization of the Goemans–Williamson cosine approximation ratio, numerical bounds
$\alpha \in (0.878, 0.879)$, the penalized phase-range approximation guarantee (Proposition 5),
and concrete rounding benchmarks on $K_3$ ($\mu = 0$) and $K_2$ ($\mu = 1 > 0$) from Section 3.3
(Eqs. `\eqref{eq: ratio}`–`\eqref{thm:I_mu}`, lines 434–459) and `appendix.tex` (lines 36–73) of
Tong Guanchun and Michael Muehlebach, *A Dynamical Systems Perspective on Discrete Optimization*
(`arXiv:2305.08536v1`).

For any global minimizer $\underline{\theta}$ of the angle-penalized Ising energy
$L(\theta; -A, \mu)$ whose distinct-vertex phase distances lie in $I_\mu \subseteq [0, \pi]$,
the expected random hyperplane rounding cut value satisfies
$$\mathbb{E}[W_{\underline{\theta}}]
  \ge \mathrm{cosApproxRatioOn}(I_\mu) \cdot W_{\mathrm{mc}},$$
improving monotonically as $I_\mu$ shrinks toward $\{0, \pi\}$, bounded below by the universal
Goemans–Williamson constant $\alpha = \mathrm{cosApproxRatioOn}([0, \pi]) \in (0.878, 0.879)$,
and recovering the exact maximum cut $W_{\mathrm{mc}}$ when $I_\mu \subseteq \{0, \pi\}$.

## Main declarations

- **Cosine approximation ratio and Goemans–Williamson numerical bounds**:
  `Papers.arxiv_2305_08536.cosApproxRatioOn`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_def`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_of_nonempty`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_of_not_nonempty`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_nonneg`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_singleton_pi`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_zero_pi`,
  `Papers.arxiv_2305_08536.cosApproxRatioOn_anti`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio_def`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio_eq_iInf`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio_le_cosApproxRatioOn`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio_gt`,
  `Papers.arxiv_2305_08536.goemansWilliamsonRatio_lt`.
- **Pairwise angle differences and penalized relaxation guarantee (Proposition 5)**:
  `Papers.arxiv_2305_08536.pairwiseAngleDiffs`,
  `Papers.arxiv_2305_08536.pairwiseAngleDiffs_def`,
  `Papers.arxiv_2305_08536.mem_pairwiseAngleDiffs`,
  `Papers.arxiv_2305_08536.pairwiseAngleDiffs_subset_Icc`,
  `Papers.arxiv_2305_08536.relaxationCutSum_ge_maxCutSize_of_isMinOn`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ge_cosApproxRatioOn_mul_relaxation`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ge_pairwise_cosApproxRatioOn_mul_maxCutSize`,
  `Papers.arxiv_2305_08536.expectedRandomCut_ge_goemansWilliamsonRatio_mul_maxCutSize`,
  `Papers.arxiv_2305_08536.expectedRandomCut_eq_maxCutSize_of_pairwiseAngleDiffs_subset`,
  `Papers.arxiv_2305_08536.expectedRandomCut_eq_maxCutSize_of_isPolarAngleConstrained`.
- **Concrete rounding benchmarks on $K_3$ ($\mu = 0$) and $K_2$ ($\mu = 1 > 0$)**:
  `Papers.arxiv_2305_08536.symmetricThreePhase`,
  `Papers.arxiv_2305_08536.symmetricThreePhase_def`,
  `Papers.arxiv_2305_08536.symmetricThreePhase_zero`,
  `Papers.arxiv_2305_08536.symmetricThreePhase_one`,
  `Papers.arxiv_2305_08536.symmetricThreePhase_two`,
  `Papers.arxiv_2305_08536.randomRounding_top_fin_three_benchmark`,
  `Papers.arxiv_2305_08536.penalizedRounding_top_fin_two_pos_penalty_benchmark`.

## Source correspondence

Anchored to `l4dc2023-dsco.tex` and
`appendix.tex` (`arXiv:2305.08536v1`):
- Section 2.2 (line 190) and Section 4 (line 866), Goemans–Williamson ratio $\alpha \approx 0.878$:
  `goemansWilliamsonRatio`, `goemansWilliamsonRatio_eq_iInf`, `goemansWilliamsonRatio_gt`,
  `goemansWilliamsonRatio_lt`.
- Section 3.3, Eq. (10) (`\label{eq: ratio}`, lines 434–439): `cosApproxRatioOn`,
  `cosApproxRatioOn_singleton_pi`, `cosApproxRatioOn_zero_pi`, `cosApproxRatioOn_anti`,
  `goemansWilliamsonRatio_le_cosApproxRatioOn`.
- Section 3.3, Proposition 5 & Eq. (11) (`\label{thm:I_mu}`, lines 440–459) and Appendix proof
  (`appendix.tex` lines 36–73): `pairwiseAngleDiffs`,
  `relaxationCutSum_ge_maxCutSize_of_isMinOn`,
  `expectedRandomCut_ge_cosApproxRatioOn_mul_relaxation`,
  `expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize`,
  `expectedRandomCut_ge_pairwise_cosApproxRatioOn_mul_maxCutSize`,
  `expectedRandomCut_ge_goemansWilliamsonRatio_mul_maxCutSize`,
  `expectedRandomCut_eq_maxCutSize_of_pairwiseAngleDiffs_subset`,
  `expectedRandomCut_eq_maxCutSize_of_isPolarAngleConstrained`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2305_08536

open scoped Papers.arxiv_2305_08536

/-! ### 1. Cosine Approximation Ratio and Goemans–Williamson Numerical Bounds -/

/-- Guarded cosine lower-bound approximation ratio over a phase-difference set
$I \subseteq \mathbb{R}$:
$$\inf_{x \in I \setminus \{0\}} \frac{2}{\pi} \frac{x}{1 - \cos x},$$
defaulting to `1` when $I \setminus \{0\}$ is empty. -/
noncomputable def cosApproxRatioOn (I : Set ℝ) : ℝ :=
  @ite ℝ (I \ {0}).Nonempty (Classical.propDecidable _)
    (⨅ x : ↑(I \ {0}), (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x))) 1

/-- Definitional unfolding of `cosApproxRatioOn`. -/
theorem cosApproxRatioOn_def (I : Set ℝ) [Decidable (I \ {0}).Nonempty] :
    cosApproxRatioOn I =
      if (I \ {0}).Nonempty then
        ⨅ x : ↑(I \ {0}), (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x))
      else 1 := by
  simp only [cosApproxRatioOn]; congr

/-- When `I \ {0}` is nonempty, `cosApproxRatioOn I` equals the infimum of
`(2 / π) * (x / (1 - cos x))` over `I \ {0}`. -/
theorem cosApproxRatioOn_of_nonempty {I : Set ℝ} (h : (I \ {0}).Nonempty) :
    cosApproxRatioOn I = ⨅ x : ↑(I \ {0}), (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x)) := by
  simp only [cosApproxRatioOn, h, ↓reduceIte]

/-- When `I \ {0}` is empty, `cosApproxRatioOn I` evaluates to `1`. -/
theorem cosApproxRatioOn_of_not_nonempty {I : Set ℝ} (h : ¬ (I \ {0}).Nonempty) :
    cosApproxRatioOn I = 1 := by
  simp only [cosApproxRatioOn, h, ↓reduceIte]

/-- The Goemans–Williamson approximation constant
$$\alpha = \inf_{x \in (0, \pi]} \frac{2}{\pi} \frac{x}{1 - \cos x}.$$ -/
noncomputable def goemansWilliamsonRatio : ℝ :=
  cosApproxRatioOn (Set.Icc 0 Real.pi)

/-- Definitional unfolding of `goemansWilliamsonRatio`. -/
theorem goemansWilliamsonRatio_def :
    goemansWilliamsonRatio = cosApproxRatioOn (Set.Icc 0 Real.pi) := by
  rw [goemansWilliamsonRatio]

private lemma Icc_zero_pi_sdiff_zero :
    Set.Icc (0 : ℝ) Real.pi \ {0} = Set.Ioc (0 : ℝ) Real.pi := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
  exact ⟨fun ⟨⟨h0, hpi⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h0 (Ne.symm hne), hpi⟩,
    fun ⟨h0, hpi⟩ ↦ ⟨⟨h0.le, hpi⟩, h0.ne'⟩⟩

/-- Representation of `goemansWilliamsonRatio` as an indexed infimum over `Set.Ioc 0 π`. -/
theorem goemansWilliamsonRatio_eq_iInf :
    goemansWilliamsonRatio =
      ⨅ x : Set.Ioc (0 : ℝ) Real.pi, (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x)) := by
  rw [goemansWilliamsonRatio_def]
  have hne : (Set.Icc (0 : ℝ) Real.pi \ {0}).Nonempty :=
    ⟨Real.pi, ⟨⟨Real.pi_pos.le, le_rfl⟩, Real.pi_ne_zero⟩⟩
  rw [cosApproxRatioOn_of_nonempty hne, Icc_zero_pi_sdiff_zero]

private lemma one_sub_cos_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < 1 - Real.cos x := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rw [Real.cos_zero] at hlt; linarith

private lemma cosRatio_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 < (2 / Real.pi) * (x / (1 - Real.cos x)) :=
  mul_pos (div_pos two_pos Real.pi_pos) (div_pos hx.1 (one_sub_cos_pos_of_mem_Ioc hx))

private lemma bddBelow_cosRatio_on {I : Set ℝ} (hI : I ⊆ Set.Icc 0 Real.pi) :
    BddBelow (Set.range fun x : ↑(I \ {0}) ↦ (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (cosRatio_pos_of_mem_Ioc ⟨lt_of_le_of_ne (hI x.2.1).1 (Ne.symm x.2.2), (hI x.2.1).2⟩).le

/-- Nonnegativity of `cosApproxRatioOn I` for every subset `I ⊆ [0, π]`. -/
theorem cosApproxRatioOn_nonneg {I : Set ℝ} (hI : I ⊆ Set.Icc 0 Real.pi) :
    0 ≤ cosApproxRatioOn I := by
  by_cases hne : (I \ {0}).Nonempty
  · rw [cosApproxRatioOn_of_nonempty hne]
    have : Nonempty ↑(I \ {0}) := hne.to_subtype
    exact le_ciInf fun x ↦
      (cosRatio_pos_of_mem_Ioc ⟨lt_of_le_of_ne (hI x.2.1).1 (Ne.symm x.2.2), (hI x.2.1).2⟩).le
  · rw [cosApproxRatioOn_of_not_nonempty hne]; norm_num

private lemma cosApproxRatioOn_singleton {a : ℝ} (ha : a ≠ 0) :
    cosApproxRatioOn {a} = (2 / Real.pi) * (a / (1 - Real.cos a)) := by
  have hsdiff : ({a} : Set ℝ) \ {0} = {a} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ ha⟩⟩
  have hne : (({a} : Set ℝ) \ {0}).Nonempty := by rw [hsdiff]; exact Set.singleton_nonempty a
  rw [cosApproxRatioOn_of_nonempty hne, hsdiff, ciInf_unique]
  simp only [Set.default_coe_singleton]

/-- At the antipodal phase difference `{π}`, the cosine approximation ratio equals `1`. -/
@[simp]
theorem cosApproxRatioOn_singleton_pi : cosApproxRatioOn {Real.pi} = 1 := by
  rw [cosApproxRatioOn_singleton Real.pi_ne_zero, Real.cos_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- On the bi-stable phase-difference set `{0, π}`, the cosine approximation ratio equals `1`. -/
@[simp]
theorem cosApproxRatioOn_zero_pi : cosApproxRatioOn {0, Real.pi} = 1 := by
  have hsdiff : ({0, Real.pi} : Set ℝ) \ {0} = ({Real.pi} : Set ℝ) \ {0} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hne : (({Real.pi} : Set ℝ) \ {0}).Nonempty :=
    ⟨Real.pi, Set.mem_singleton Real.pi, Real.pi_ne_zero⟩
  rw [cosApproxRatioOn_of_nonempty (hsdiff ▸ hne), hsdiff, ← cosApproxRatioOn_of_nonempty hne,
    cosApproxRatioOn_singleton_pi]

/-- Shrinking the range of nonzero pairwise phase differences inside `[0, π]` can only increase
`cosApproxRatioOn`: if `I₁ \ {0}` is nonempty and `I₁ ⊆ I₂ ⊆ [0, π]`, then
`cosApproxRatioOn I₂ ≤ cosApproxRatioOn I₁`. -/
theorem cosApproxRatioOn_anti {I₁ I₂ : Set ℝ} (h₁ : (I₁ \ {0}).Nonempty)
    (hsub : I₁ ⊆ I₂) (hbdd : I₂ ⊆ Set.Icc 0 Real.pi) :
    cosApproxRatioOn I₂ ≤ cosApproxRatioOn I₁ := by
  have h₂ : (I₂ \ {0}).Nonempty := h₁.mono (Set.sdiff_subset_sdiff_left hsub)
  rw [cosApproxRatioOn_of_nonempty h₂, cosApproxRatioOn_of_nonempty h₁]
  have : Nonempty ↑(I₁ \ {0}) := h₁.to_subtype
  exact le_ciInf fun x ↦
    ciInf_le (bddBelow_cosRatio_on hbdd) ⟨x.1, Set.sdiff_subset_sdiff_left hsub x.2⟩

/-- For every subset `I ⊆ [0, π]`, `goemansWilliamsonRatio ≤ cosApproxRatioOn I`. -/
theorem goemansWilliamsonRatio_le_cosApproxRatioOn {I : Set ℝ} (hI : I ⊆ Set.Icc 0 Real.pi) :
    goemansWilliamsonRatio ≤ cosApproxRatioOn I := by
  rw [goemansWilliamsonRatio_def]
  by_cases hne : (I \ {0}).Nonempty
  · exact cosApproxRatioOn_anti hne hI Set.Subset.rfl
  · rw [cosApproxRatioOn_of_not_nonempty hne, ← cosApproxRatioOn_singleton_pi]
    refine cosApproxRatioOn_anti ⟨Real.pi, Set.mem_singleton Real.pi, Real.pi_ne_zero⟩ ?_
      Set.Subset.rfl
    rintro x rfl; exact ⟨Real.pi_pos.le, le_rfl⟩

/-! #### Elementary alternating Taylor bounds for `cos` and `sin` -/

private lemma cos_neg_of_mem_Ioo_pi_div_two {y : ℝ} (hy1 : Real.pi / 2 < y)
    (hy2 : y < 3 * Real.pi / 2) : Real.cos y < 0 := by
  have hpos := Real.cos_pos_of_mem_Ioo (x := y - Real.pi) ⟨by linarith, by linarith⟩
  have hcos : Real.cos y = -Real.cos (y - Real.pi) := by
    nth_rw 1 [show y = (y - Real.pi) + Real.pi by ring]
    exact Real.cos_add_pi (y - Real.pi)
  linarith

private lemma pos_of_deriv_pos_Ici (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_pos : ∀ t : ℝ, 0 < t → 0 < deriv f t) {y : ℝ} (hy : 0 < y) :
    0 < f y := by
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont fun t ht ↦ by
      rw [interior_Ici, Set.mem_Ioi] at ht; exact hf_pos t ht
  have hlt := hmono (by simp) hy.le hy
  rwa [hf0] at hlt

private lemma cos_lt_taylor_four {y : ℝ} (hy : 0 < y) :
    Real.cos y < 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
  have hpos := pos_of_deriv_pos_Ici (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by fun_prop) (by simp) (fun t ht ↦ ?_) hy
  · linarith
  · have hd : deriv (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) t =
        Real.sin t - (t - t ^ 3 / 6) := by simp (disch := fun_prop); ring
    rw [hd]; linarith [Real.sin_gt_sub_cube ht]

private lemma sin_lt_taylor_five {y : ℝ} (hy : 0 < y) :
    Real.sin y < y - y ^ 3 / 6 + y ^ 5 / 120 := by
  have hpos := pos_of_deriv_pos_Ici (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by fun_prop) (by simp) (fun t ht ↦ ?_) hy
  · linarith
  · have hd : deriv (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u) t =
        1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by simp (disch := fun_prop); ring
    rw [hd]; linarith [cos_lt_taylor_four ht]

private lemma cos_gt_taylor_six {y : ℝ} (hy : 0 < y) :
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 < Real.cos y := by
  have hpos := pos_of_deriv_pos_Ici
    (fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by fun_prop) (by simp) (fun t ht ↦ ?_) hy
  · linarith
  · have hd : deriv (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) t =
        t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by simp (disch := fun_prop); ring
    rw [hd]; linarith [sin_lt_taylor_five ht]

private lemma sin_gt_taylor_seven {y : ℝ} (hy : 0 < y) :
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 < Real.sin y := by
  have hpos := pos_of_deriv_pos_Ici
    (fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by fun_prop) (by simp) (fun t ht ↦ ?_) hy
  · linarith
  · have hd : deriv (fun u : ℝ ↦ Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) t =
        Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
      simp (disch := fun_prop); ring
    rw [hd]; linarith [cos_gt_taylor_six ht]

/-- Explicit upper bound on the Goemans–Williamson constant: `goemansWilliamsonRatio < 0.879`. -/
theorem goemansWilliamsonRatio_lt : goemansWilliamsonRatio < 0.879 := by
  rw [goemansWilliamsonRatio_def]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hx₀_mem : (233 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi \ {0} :=
    ⟨⟨by norm_num, by linarith⟩, by norm_num⟩
  have hne : (Set.Icc (0 : ℝ) Real.pi \ {0}).Nonempty := ⟨233 / 100, hx₀_mem⟩
  rw [cosApproxRatioOn_of_nonempty hne]
  refine lt_of_le_of_lt (ciInf_le (bddBelow_cosRatio_on Set.Subset.rfl) ⟨233 / 100, hx₀_mem⟩) ?_
  set y : ℝ := Real.pi - 233 / 100 with hy_def
  have hy_lo : (1623 / 2000 : ℝ) < y := by rw [hy_def]; linarith
  have hy_hi : y < (2029 / 2500 : ℝ) := by rw [hy_def]; linarith
  have hy_pos : 0 < y := by linarith
  have hcos_eq : Real.cos (233 / 100 : ℝ) = -Real.cos y := by
    rw [show (233 / 100 : ℝ) = Real.pi - y by ring, Real.cos_pi_sub]
  have hy2 : y ^ 2 < (2029 / 2500 : ℝ) ^ 2 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
  have hy4 : (1623 / 2000 : ℝ) ^ 4 < y ^ 4 := pow_lt_pow_left₀ hy_lo (by norm_num) (by norm_num)
  have hy6 : y ^ 6 < (2029 / 2500 : ℝ) ^ 6 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
  have hcos_y : 1 - (2029 / 2500 : ℝ) ^ 2 / 2 + (1623 / 2000 : ℝ) ^ 4 / 24 -
      (2029 / 2500 : ℝ) ^ 6 / 720 < Real.cos y := by linarith [cos_gt_taylor_six hy_pos]
  have hdenom_gt : 0 < 1 - Real.cos (233 / 100 : ℝ) :=
    one_sub_cos_pos_of_mem_Ioc ⟨by norm_num, by linarith⟩
  rw [show (⟨233 / 100, hx₀_mem⟩ : ↑(Set.Icc (0 : ℝ) Real.pi \ {0})).1 = (233 / 100 : ℝ) from rfl,
    div_mul_div_comm, div_lt_iff₀ (mul_pos Real.pi_pos hdenom_gt)]
  have h1_sub : 1 + (1 - (2029 / 2500 : ℝ) ^ 2 / 2 + (1623 / 2000 : ℝ) ^ 4 / 24 -
      (2029 / 2500 : ℝ) ^ 6 / 720) < 1 - Real.cos (233 / 100 : ℝ) := by linarith [hcos_eq]
  have hprod : (3.1415 : ℝ) * (1 + (1 - (2029 / 2500 : ℝ) ^ 2 / 2 + (1623 / 2000 : ℝ) ^ 4 / 24 -
      (2029 / 2500 : ℝ) ^ 6 / 720)) < Real.pi * (1 - Real.cos (233 / 100 : ℝ)) :=
    mul_lt_mul hpi_gt h1_sub.le (by norm_num) Real.pi_pos.le
  have hnum : 2 * (233 / 100 : ℝ) < (0.879 : ℝ) * ((3.1415 : ℝ) *
      (1 + (1 - (2029 / 2500 : ℝ) ^ 2 / 2 + (1623 / 2000 : ℝ) ^ 4 / 24 -
        (2029 / 2500 : ℝ) ^ 6 / 720))) := by norm_num
  linarith

private lemma gw_aux_nonneg {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) Real.pi) :
    0 ≤ (2 / Real.pi) * x - (8781 / 10000 : ℝ) * (1 - Real.cos x) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let h : ℝ → ℝ := fun t ↦ (2 / Real.pi) * t - (8781 / 10000 : ℝ) * (1 - Real.cos t)
  let hp : ℝ → ℝ := fun t ↦ 2 / Real.pi - (8781 / 10000 : ℝ) * Real.sin t
  have h_diff : Differentiable ℝ h := by fun_prop
  have hp_diff : Differentiable ℝ hp := by fun_prop
  have h_deriv : ∀ t : ℝ, deriv h t = hp t := fun t ↦ by
    simp (disch := fun_prop) [h, hp]
  have hp_deriv : ∀ t : ℝ, deriv hp t = -(8781 / 10000 : ℝ) * Real.cos t := fun t ↦ by
    simp (disch := fun_prop) [hp]
  change 0 ≤ h x
  by_cases hhalf : x ≤ Real.pi / 2
  · have hp_anti : AntitoneOn hp (Set.Icc 0 (Real.pi / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) hp_diff.continuous.continuousOn
        hp_diff.differentiableOn fun t ht ↦ by
          rw [interior_Icc] at ht; rw [hp_deriv t]
          have := Real.cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
          linarith
    by_cases hpx : 0 ≤ hp x
    · have hmono : MonotoneOn h (Set.Icc 0 x) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 x) h_diff.continuous.continuousOn
          h_diff.differentiableOn fun t ht ↦ by
            rw [interior_Icc] at ht; rw [h_deriv t]
            exact hpx.trans (hp_anti ⟨ht.1.le, ht.2.le.trans hhalf⟩ ⟨hx.1.le, hhalf⟩ ht.2.le)
      have h0 : h 0 = 0 := by simp [h]
      rw [← h0]
      exact hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1.le
    · push Not at hpx
      have hanti : AntitoneOn h (Set.Icc x (Real.pi / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x (Real.pi / 2)) h_diff.continuous.continuousOn
          h_diff.differentiableOn fun t ht ↦ by
            rw [interior_Icc] at ht; rw [h_deriv t]
            exact (hp_anti ⟨hx.1.le, hhalf⟩ ⟨hx.1.le.trans ht.1.le, ht.2.le⟩ ht.1.le).trans hpx.le
      have hval : 0 ≤ h (Real.pi / 2) := by
        dsimp [h]; rw [Real.cos_pi_div_two]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp; norm_num
      exact hval.trans (hanti ⟨le_rfl, hhalf⟩ ⟨hhalf, le_rfl⟩ hhalf)
  · push Not at hhalf
    have hp_mono : MonotoneOn hp (Set.Icc (Real.pi / 2) Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (Real.pi / 2) Real.pi) hp_diff.continuous.continuousOn
        hp_diff.differentiableOn fun t ht ↦ by
          rw [interior_Icc] at ht; rw [hp_deriv t]
          have := cos_neg_of_mem_Ioo_pi_div_two ht.1 (by linarith [ht.2, Real.pi_pos])
          linarith
    set y : ℝ := Real.pi - 233 / 100 with hy_def
    have hy_lo : (1623 / 2000 : ℝ) < y := by rw [hy_def]; linarith
    have hy_hi : y < (2029 / 2500 : ℝ) := by rw [hy_def]; linarith
    have hy_pos : 0 < y := by linarith
    have hcos_eq : Real.cos (233 / 100 : ℝ) = -Real.cos y := by
      rw [show (233 / 100 : ℝ) = Real.pi - y by ring, Real.cos_pi_sub]
    have hsin_eq : Real.sin (233 / 100 : ℝ) = Real.sin y := by
      rw [show (233 / 100 : ℝ) = Real.pi - y by ring, Real.sin_pi_sub]
    have hy2_lo : (1623 / 2000 : ℝ) ^ 2 < y ^ 2 :=
      pow_lt_pow_left₀ hy_lo (by norm_num) (by norm_num)
    have hy3_lo : (1623 / 2000 : ℝ) ^ 3 < y ^ 3 :=
      pow_lt_pow_left₀ hy_lo (by norm_num) (by norm_num)
    have hy3_hi : y ^ 3 < (2029 / 2500 : ℝ) ^ 3 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
    have hy4_hi : y ^ 4 < (2029 / 2500 : ℝ) ^ 4 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
    have hy5_lo : (1623 / 2000 : ℝ) ^ 5 < y ^ 5 :=
      pow_lt_pow_left₀ hy_lo (by norm_num) (by norm_num)
    have hy5_hi : y ^ 5 < (2029 / 2500 : ℝ) ^ 5 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
    have hy7_hi : y ^ 7 < (2029 / 2500 : ℝ) ^ 7 := pow_lt_pow_left₀ hy_hi hy_pos.le (by norm_num)
    have hcos_ub : Real.cos y < 1 - (1623 / 2000 : ℝ) ^ 2 / 2 + (2029 / 2500 : ℝ) ^ 4 / 24 := by
      linarith [cos_lt_taylor_four hy_pos]
    have hsin_ub : Real.sin y <
        (2029 / 2500 : ℝ) - (1623 / 2000 : ℝ) ^ 3 / 6 + (2029 / 2500 : ℝ) ^ 5 / 120 := by
      linarith [sin_lt_taylor_five hy_pos]
    have hsin_lb : (1623 / 2000 : ℝ) - (2029 / 2500 : ℝ) ^ 3 / 6 +
        (1623 / 2000 : ℝ) ^ 5 / 120 - (2029 / 2500 : ℝ) ^ 7 / 5040 < Real.sin y := by
      linarith [sin_gt_taylor_seven hy_pos]
    have hinv_pi_lo : (2 / 3.1416 : ℝ) < 2 / Real.pi :=
      div_lt_div_of_pos_left two_pos Real.pi_pos hpi_lt
    have hinv_pi_hi : 2 / Real.pi < (2 / 3.1415 : ℝ) :=
      div_lt_div_of_pos_left two_pos (by norm_num) hpi_gt
    set hx0_lo : ℝ := (2 / 3.1416) * (233 / 100) -
      (8781 / 10000) * (1 + (1 - (1623 / 2000) ^ 2 / 2 + (2029 / 2500) ^ 4 / 24)) with hhx0_def
    have hh_x0 : hx0_lo < h (233 / 100) := by
      rw [hhx0_def]; dsimp only [h]
      linarith [hcos_eq, hcos_ub, hinv_pi_lo]
    have hhp_neg : hp (233 / 100) < 0 := by
      dsimp only [hp]; rw [hsin_eq]
      have h2 : (2 / 3.1415 : ℝ) < (8781 / 10000 : ℝ) * ((1623 / 2000 : ℝ) - (2029 / 2500) ^ 3 / 6 +
          (1623 / 2000) ^ 5 / 120 - (2029 / 2500) ^ 7 / 5040) := by norm_num
      linarith [hsin_lb, hinv_pi_hi]
    set hp_lo : ℝ := 2 / 3.1416 - (8781 / 10000) *
      ((2029 / 2500) - (1623 / 2000) ^ 3 / 6 + (2029 / 2500) ^ 5 / 120) with hhp_def
    have hhp_lb : hp_lo < hp (233 / 100) := by
      rw [hhp_def]; dsimp only [hp]; rw [hsin_eq]
      linarith [hsin_ub, hinv_pi_lo]
    have hx₀_Icc : (233 / 100 : ℝ) ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
    by_cases hxx₀ : x ≤ 233 / 100
    · have hanti : AntitoneOn h (Set.Icc x (233 / 100)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x (233 / 100)) h_diff.continuous.continuousOn
          h_diff.differentiableOn fun t ht ↦ by
            rw [interior_Icc] at ht; rw [h_deriv t]
            exact (hp_mono ⟨hhalf.le.trans ht.1.le, ht.2.le.trans hx₀_Icc.2⟩ hx₀_Icc ht.2.le).trans
              hhp_neg.le
      have hh_x0_pos : 0 < hx0_lo := by rw [hhx0_def]; norm_num
      exact (hh_x0_pos.trans hh_x0).le.trans (hanti ⟨le_rfl, hxx₀⟩ ⟨hxx₀, le_rfl⟩ hxx₀)
    · push Not at hxx₀
      have hmvt : hp_lo * (x - 233 / 100) ≤ h x - h (233 / 100) :=
        (convex_Icc (233 / 100) x).mul_sub_le_image_sub_of_le_deriv
          h_diff.continuous.continuousOn h_diff.differentiableOn
          (fun t ht ↦ by
            rw [interior_Icc] at ht; rw [h_deriv t]
            exact hhp_lb.le.trans
              (hp_mono hx₀_Icc ⟨hx₀_Icc.1.trans ht.1.le, ht.2.le.trans hx.2⟩ ht.1.le))
          (233 / 100) ⟨le_rfl, hxx₀.le⟩ x ⟨hxx₀.le, le_rfl⟩ hxx₀.le
      have hhp_lo_neg : hp_lo < 0 := by rw [hhp_def]; norm_num
      have hdx : x - 233 / 100 ≤ 2029 / 2500 := by linarith [hx.2]
      have hmul : hp_lo * (2029 / 2500 : ℝ) ≤ hp_lo * (x - 233 / 100) :=
        mul_le_mul_of_nonpos_left hdx hhp_lo_neg.le
      have hpos_end : 0 < hx0_lo + hp_lo * (2029 / 2500 : ℝ) := by
        rw [hhx0_def, hhp_def]; norm_num
      linarith

/-- Explicit lower bound on the Goemans–Williamson constant: `0.878 < goemansWilliamsonRatio`. -/
theorem goemansWilliamsonRatio_gt : (0.878 : ℝ) < goemansWilliamsonRatio := by
  rw [goemansWilliamsonRatio_eq_iInf]
  have : Nonempty (Set.Ioc (0 : ℝ) Real.pi) := ⟨⟨Real.pi, Real.pi_pos, le_rfl⟩⟩
  have hle : (8781 / 10000 : ℝ) ≤
      ⨅ x : Set.Ioc (0 : ℝ) Real.pi, (2 / Real.pi) * ((x : ℝ) / (1 - Real.cos x)) := by
    refine le_ciInf fun x ↦ ?_
    have hpos := one_sub_cos_pos_of_mem_Ioc x.2
    have hnonneg := gw_aux_nonneg x.2
    rw [mul_div_assoc', le_div_iff₀ hpos]; linarith
  linarith

/-! ### 2. Pairwise Angle Differences and Penalized Relaxation Guarantee -/

/-- Set of pairwise geodesic angle distances `‖θ i - θ j‖` across distinct vertices `i ≠ j`. -/
@[expose] def pairwiseAngleDiffs {V : Type*} (θ : V → Real.Angle) : Set ℝ :=
  {x : ℝ | ∃ i j : V, i ≠ j ∧ x = ‖θ i - θ j‖}

/-- Definitional unfolding of `pairwiseAngleDiffs`. -/
theorem pairwiseAngleDiffs_def {V : Type*} (θ : V → Real.Angle) :
    pairwiseAngleDiffs θ = {x : ℝ | ∃ i j : V, i ≠ j ∧ x = ‖θ i - θ j‖} :=
  rfl

@[simp, grind =]
theorem mem_pairwiseAngleDiffs {V : Type*} {θ : V → Real.Angle} {x : ℝ} :
    x ∈ pairwiseAngleDiffs θ ↔ ∃ i j : V, i ≠ j ∧ x = ‖θ i - θ j‖ :=
  Iff.rfl

/-- Every pairwise geodesic angle distance lies in `[0, π]`. -/
theorem pairwiseAngleDiffs_subset_Icc {V : Type*} (θ : V → Real.Angle) :
    pairwiseAngleDiffs θ ⊆ Set.Icc 0 Real.pi := by
  rintro x ⟨i, j, -, rfl⟩
  exact ⟨norm_nonneg _, norm_angle_le_pi _⟩

private lemma double_sum_adjMatrix_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j = 2 * (G.edgeFinset.card : ℝ) := by
  have hdeg : ∀ i : V, ∑ j : V, G.adjMatrix ℝ i j = (G.degree i : ℝ) := fun i ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, Nat.cast_inj]
    congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

section PenalizedGuarantee

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma torusPenalizedObj_neg_adjMatrix_eq (μ : ℝ) (θ : V → Real.Angle) :
    torusPenalizedObj (-G.adjMatrix ℝ) μ θ =
      (G.edgeFinset.card : ℝ) -
        2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          G.adjMatrix ℝ i j * ((1 - Real.Angle.cos (θ i - θ j)) / 2)) +
        (μ / 2) * ∑ i : V, Real.Angle.sin (θ i) ^ 2 := by
  rw [torusPenalizedObj_def]
  have herase : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, (-G.adjMatrix ℝ) i j * Real.Angle.cos (θ i - θ j) =
        -∑ j : V, G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j) := fun i ↦ by
    rw [← Finset.sum_neg_distrib]
    have hdiag : G.adjMatrix ℝ i i * Real.Angle.cos (θ i - θ i) = 0 := by simp
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ -(G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j))) (Finset.mem_univ i),
      hdiag, neg_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.neg_apply, neg_mul]
  simp_rw [herase, Finset.sum_neg_distrib]
  have hsplit : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * ((1 - Real.Angle.cos (θ i - θ j)) / 2)) =
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j) -
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j) := by
    simp_rw [show ∀ i j : V, G.adjMatrix ℝ i j * ((1 - Real.Angle.cos (θ i - θ j)) / 2) =
        (1 / 2 : ℝ) * G.adjMatrix ℝ i j -
          (1 / 2 : ℝ) * (G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j))
      from fun i j ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, double_sum_adjMatrix_eq_two_mul_card_edgeFinset]; ring

private lemma torusPenalizedObj_spinToAngle_cutSpinVec (ν : ℝ) {V₁ V₂ : Finset V}
    (h : SimpleGraph.IsBipartition V₁ V₂) :
    torusPenalizedObj (-G.adjMatrix ℝ) ν
        (fun i ↦ spinToAngle (cutSpinVec V₁ i)) =
      (G.edgeFinset.card : ℝ) - 2 * (G.cutEdgeCount V₁ V₂ : ℝ) := by
  rw [torusPenalizedObj_def]
  have hsin : ∑ i : V,
      Real.Angle.sin (spinToAngle (cutSpinVec V₁ i)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [sin_spinToAngle, sq, zero_mul]
  rw [hsin, mul_zero, add_zero, ← polarIsingObj_def,
    polarIsingObj_spinToAngle_eq_isingGraphHamiltonian_top _
      (isIsingSpinVec_cutSpinVec V₁),
    ← isingGraphHamiltonian_eq_top_of_eq_zero G (fun i j _ hadj ↦ by simp [hadj]),
    ← isingMaxCutObj_eq_isingGraphHamiltonian, isingMaxCutObj_cutSpinVec G h]

/-- At any global minimizer `θ_min` of `torusPenalizedObj (-G.adjMatrix ℝ) μ` on the torus (for
arbitrary penalty parameter `μ : ℝ`, positive, zero, or negative), the continuous Max-Cut cosine
relaxation sum is at least `G.maxCutSize`. -/
theorem relaxationCutSum_ge_maxCutSize_of_isMinOn (μ : ℝ) {θ_min : V → Real.Angle}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        G.adjMatrix ℝ i j * ((1 - Real.Angle.cos (θ_min i - θ_min j)) / 2) ≥
      (G.maxCutSize : ℝ) := by
  obtain ⟨V₁, V₂, hmc⟩ := G.exists_isMaxCut
  obtain ⟨hbip, hcut⟩ := (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmc
  let θ_star : V → Real.Angle := fun i ↦ spinToAngle (cutSpinVec V₁ i)
  by_cases hμ : 0 ≤ μ
  · have hle : torusPenalizedObj (-G.adjMatrix ℝ) μ θ_min ≤
        torusPenalizedObj (-G.adjMatrix ℝ) μ θ_star := hmin (Set.mem_univ θ_star)
    rw [torusPenalizedObj_neg_adjMatrix_eq, torusPenalizedObj_spinToAngle_cutSpinVec G μ hbip,
      hcut] at hle
    have hpen_nonneg : 0 ≤ (μ / 2) * ∑ i : V, Real.Angle.sin (θ_min i) ^ 2 :=
      mul_nonneg (div_nonneg hμ zero_le_two) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  · push Not at hμ
    let θ_shift : V → Real.Angle := fun i ↦ θ_star i + (Real.pi / 2 : ℝ)
    have hle : torusPenalizedObj (-G.adjMatrix ℝ) μ θ_min ≤
        torusPenalizedObj (-G.adjMatrix ℝ) μ θ_shift := hmin (Set.mem_univ θ_shift)
    rw [torusPenalizedObj_neg_adjMatrix_eq, torusPenalizedObj_add_pi_div_two,
      torusPenalizedObj_spinToAngle_cutSpinVec G (-μ) hbip, hcut] at hle
    have hsin_le_card : ∑ i : V, Real.Angle.sin (θ_min i) ^ 2 ≤ (Fintype.card V : ℝ) := by
      calc
        ∑ i : V, Real.Angle.sin (θ_min i) ^ 2 ≤ ∑ _i : V, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by
            linarith [Real.Angle.cos_sq_add_sin_sq (θ_min i), sq_nonneg (Real.Angle.cos (θ_min i))]
        _ = (Fintype.card V : ℝ) := by simp
    nlinarith

/-- Pointwise phase-range ratio inequality for any torus configuration `θ` whose distinct-vertex
geodesic angle differences lie in `I_μ ⊆ [0, π]`. -/
theorem expectedRandomCut_ge_cosApproxRatioOn_mul_relaxation (θ : V → Real.Angle)
    {I_μ : Set ℝ} (hI_sub : pairwiseAngleDiffs θ ⊆ I_μ)
    (hI_bdd : I_μ ⊆ Set.Icc 0 Real.pi) :
    expectedRandomCut G θ ≥
      cosApproxRatioOn I_μ *
        ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          G.adjMatrix ℝ i j * ((1 - Real.Angle.cos (θ i - θ j)) / 2)) := by
  rw [expectedRandomCut_eq_half_sum, ← mul_assoc, mul_comm (cosApproxRatioOn I_μ) (1 / 2 : ℝ),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hx0 : ‖θ i - θ j‖ = 0
    · rw [hx0, norm_eq_zero.mp hx0, Real.Angle.cos_zero]; ring_nf; exact le_rfl
    · let x : ℝ := ‖θ i - θ j‖
      have hx_mem : x ∈ I_μ \ {0} := ⟨hI_sub ⟨i, j, hij, rfl⟩, hx0⟩
      have hratio_le : cosApproxRatioOn I_μ ≤ (2 / Real.pi) * (x / (1 - Real.cos x)) := by
        rw [cosApproxRatioOn_of_nonempty ⟨x, hx_mem⟩]
        exact ciInf_le (bddBelow_cosRatio_on hI_bdd) ⟨x, hx_mem⟩
      have h1cos_pos : 0 < 1 - Real.cos x :=
        one_sub_cos_pos_of_mem_Ioc
          ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0), norm_angle_le_pi _⟩
      have hadj_nonneg : 0 ≤ G.adjMatrix ℝ i j := by by_cases h : G.Adj i j <;> simp [h]
      rw [cos_eq_cos_norm_angle (θ i - θ j)]
      change cosApproxRatioOn I_μ * (G.adjMatrix ℝ i j * ((1 - Real.cos x) / 2)) ≤
        G.adjMatrix ℝ i j * (x / Real.pi)
      calc
        cosApproxRatioOn I_μ * (G.adjMatrix ℝ i j * ((1 - Real.cos x) / 2))
          ≤ ((2 / Real.pi) * (x / (1 - Real.cos x))) *
              (G.adjMatrix ℝ i j * ((1 - Real.cos x) / 2)) :=
          mul_le_mul_of_nonneg_right hratio_le
            (mul_nonneg hadj_nonneg (div_nonneg h1cos_pos.le zero_le_two))
        _ = G.adjMatrix ℝ i j * (x / Real.pi) := by
          have hne_cos : 1 - Real.cos x ≠ 0 := h1cos_pos.ne'
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp

/-- **Penalized random-rounding approximation guarantee** (Proposition 5): for any global minimizer
`θ_min` of `torusPenalizedObj (-G.adjMatrix ℝ) μ` on the torus whose distinct-vertex phase
differences lie in `I_μ ⊆ [0, π]`, the expected cut value satisfies
$$\mathbb{E}[W_{\theta_{\min}}] \ge \mathrm{cosApproxRatioOn}(I_\mu) \cdot W_{\mathrm{mc}}.$$ -/
theorem expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize (μ : ℝ)
    {θ_min : V → Real.Angle} {I_μ : Set ℝ}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min)
    (hI_sub : pairwiseAngleDiffs θ_min ⊆ I_μ) (hI_bdd : I_μ ⊆ Set.Icc 0 Real.pi) :
    expectedRandomCut G θ_min ≥ cosApproxRatioOn I_μ * (G.maxCutSize : ℝ) :=
  (mul_le_mul_of_nonneg_left (relaxationCutSum_ge_maxCutSize_of_isMinOn G μ hmin)
    (cosApproxRatioOn_nonneg hI_bdd)).trans
    (expectedRandomCut_ge_cosApproxRatioOn_mul_relaxation G θ_min hI_sub hI_bdd)

/-- Intrinsic specialization of `expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize` to the exact
set `pairwiseAngleDiffs θ_min` of pairwise phase distances of the minimizer. -/
theorem expectedRandomCut_ge_pairwise_cosApproxRatioOn_mul_maxCutSize (μ : ℝ)
    {θ_min : V → Real.Angle}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min) :
    expectedRandomCut G θ_min ≥
      cosApproxRatioOn (pairwiseAngleDiffs θ_min) * (G.maxCutSize : ℝ) :=
  expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize G μ hmin Set.Subset.rfl
    (pairwiseAngleDiffs_subset_Icc θ_min)

/-- Worst-case Goemans–Williamson lower bound on the torus: every global minimizer `θ_min` of
`torusPenalizedObj (-G.adjMatrix ℝ) μ` achieves expected random-rounding cut value at least
`goemansWilliamsonRatio * G.maxCutSize`. -/
theorem expectedRandomCut_ge_goemansWilliamsonRatio_mul_maxCutSize (μ : ℝ)
    {θ_min : V → Real.Angle}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min) :
    expectedRandomCut G θ_min ≥ goemansWilliamsonRatio * (G.maxCutSize : ℝ) := by
  rw [goemansWilliamsonRatio_def]
  exact expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize G μ hmin
    (pairwiseAngleDiffs_subset_Icc θ_min) Set.Subset.rfl

/-- Bi-stability optimality corollary: if a global minimizer `θ_min` of
`torusPenalizedObj (-G.adjMatrix ℝ) μ` has all distinct-vertex phase differences in `{0, π}`, then
random hyperplane rounding recovers the exact max-cut value `G.maxCutSize` in expectation. -/
theorem expectedRandomCut_eq_maxCutSize_of_pairwiseAngleDiffs_subset (μ : ℝ)
    {θ_min : V → Real.Angle}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min)
    (hbistab : pairwiseAngleDiffs θ_min ⊆ {0, Real.pi}) :
    expectedRandomCut G θ_min = (G.maxCutSize : ℝ) := by
  have h0pi_bdd : ({0, Real.pi} : Set ℝ) ⊆ Set.Icc 0 Real.pi := by
    rintro x (rfl | rfl)
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨Real.pi_pos.le, le_rfl⟩
  have hge := expectedRandomCut_ge_cosApproxRatioOn_mul_maxCutSize G μ hmin hbistab h0pi_bdd
  rw [cosApproxRatioOn_zero_pi, one_mul] at hge
  exact le_antisymm (expectedRandomCut_le_maxCutSize G θ_min) hge

/-- Bi-stability optimality under `IsPolarAngleConstrained`: any polar angle-constrained
(`sin θ_i = 0`) global minimizer of `torusPenalizedObj (-G.adjMatrix ℝ) μ` achieves expected
random-rounding cut value equal to `G.maxCutSize`. -/
theorem expectedRandomCut_eq_maxCutSize_of_isPolarAngleConstrained (μ : ℝ)
    {θ_min : V → Real.Angle}
    (hmin : IsMinOn (torusPenalizedObj (-G.adjMatrix ℝ) μ) Set.univ θ_min)
    (hpolar : IsPolarAngleConstrained θ_min) :
    expectedRandomCut G θ_min = (G.maxCutSize : ℝ) := by
  refine expectedRandomCut_eq_maxCutSize_of_pairwiseAngleDiffs_subset G μ hmin ?_
  rintro x ⟨i, j, -, rfl⟩
  rcases isPolarAngleConstrained_iff_eq_zero_or_pi.mp hpolar i with hi | hi <;>
    rcases isPolarAngleConstrained_iff_eq_zero_or_pi.mp hpolar j with hj | hj
  · left; simp [hi, hj]
  · right; simp [hi, hj, norm_angle_coe_pi]
  · right; simp [hi, hj, norm_angle_coe_pi]
  · left; simp [hi, hj]

end PenalizedGuarantee

/-! ### 3. Concrete Benchmarks on $K_3$ ($\mu = 0$) and $K_2$ ($\mu = 1 > 0$) -/

/-- Symmetric ternary phase configuration `(0, 2π / 3, 4π / 3)` on `Fin 3`. -/
noncomputable def symmetricThreePhase : Fin 3 → Real.Angle :=
  ![(0 : Real.Angle), (2 * Real.pi / 3 : ℝ), (4 * Real.pi / 3 : ℝ)]

/-- Definitional unfolding of `symmetricThreePhase`. -/
theorem symmetricThreePhase_def :
    symmetricThreePhase = ![(0 : Real.Angle), (2 * Real.pi / 3 : ℝ), (4 * Real.pi / 3 : ℝ)] := by
  rw [symmetricThreePhase]

@[simp, grind =]
theorem symmetricThreePhase_zero : symmetricThreePhase 0 = 0 := by
  rw [symmetricThreePhase_def]; rfl

@[simp, grind =]
theorem symmetricThreePhase_one : symmetricThreePhase 1 = (2 * Real.pi / 3 : ℝ) := by
  rw [symmetricThreePhase_def]; rfl

@[simp, grind =]
theorem symmetricThreePhase_two : symmetricThreePhase 2 = (4 * Real.pi / 3 : ℝ) := by
  rw [symmetricThreePhase_def]; rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma four_pi_div_three_coe_eq :
    ((4 * Real.pi / 3 : ℝ) : Real.Angle) = -(2 * Real.pi / 3 : ℝ) := by
  rw [← Real.Angle.coe_neg, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨1, by ring⟩

private lemma norm_two_pi_div_three_angle :
    ‖((2 * Real.pi / 3 : ℝ) : Real.Angle)‖ = 2 * Real.pi / 3 :=
  norm_angle_coe_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩

private lemma fin_three_sum_Ioi (F : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, F i j) = F 0 1 + F 0 2 + F 1 2 := by
  rw [Fin.sum_univ_three]
  have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  rw [hI0, hI1, hI2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  ring

/-- Complete random-rounding benchmark on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) at zero penalty
`μ = 0`:
1. `symmetricThreePhase` is a non-binarized global minimizer of
   `torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0` on `Set.univ` with energy
   `-3 / 2`;
2. its pairwise distinct-vertex phase differences all equal `2 * π / 3`;
3. `cosApproxRatioOn {2 * π / 3} = 8 / 9`;
4. `expectedRandomCut (⊤ : SimpleGraph (Fin 3)) symmetricThreePhase = 2`, matching `maxCutSize`. -/
theorem randomRounding_top_fin_three_benchmark :
    ¬ IsPolarAngleConstrained symmetricThreePhase ∧
      IsMinOn (torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0)
        Set.univ symmetricThreePhase ∧
      torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 symmetricThreePhase =
        -(3 / 2 : ℝ) ∧
      pairwiseAngleDiffs symmetricThreePhase ⊆ {2 * Real.pi / 3} ∧
      cosApproxRatioOn {2 * Real.pi / 3} = 8 / 9 ∧
      expectedRandomCut (⊤ : SimpleGraph (Fin 3)) symmetricThreePhase = 2 ∧
      ((⊤ : SimpleGraph (Fin 3)).maxCutSize : ℝ) = 2 := by
  have hsymm : (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).IsSymm :=
    ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix (α := ℝ)).neg
  have h0 : symmetricThreePhase 0 = 0 := symmetricThreePhase_zero
  have h1 : symmetricThreePhase 1 = (2 * Real.pi / 3 : ℝ) := symmetricThreePhase_one
  have h2 : symmetricThreePhase 2 = (4 * Real.pi / 3 : ℝ) := symmetricThreePhase_two
  have hdiff01 : symmetricThreePhase 0 - symmetricThreePhase 1 = -(2 * Real.pi / 3 : ℝ) := by
    rw [h0, h1, zero_sub]
  have hdiff02 : symmetricThreePhase 0 - symmetricThreePhase 2 = (2 * Real.pi / 3 : ℝ) := by
    rw [h0, h2, four_pi_div_three_coe_eq, zero_sub, neg_neg]
  have hdiff12 : symmetricThreePhase 1 - symmetricThreePhase 2 = -(2 * Real.pi / 3 : ℝ) := by
    rw [h1, h2, ← Real.Angle.coe_sub, ← Real.Angle.coe_neg]; congr 1; ring
  have hnon_polar : ¬ IsPolarAngleConstrained symmetricThreePhase := by
    intro hp
    have hp1 := isPolarAngleConstrained_iff.mp hp 1
    rw [h1, Real.Angle.sin_coe] at hp1
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos])]
  have hobj_formula : ∀ θ : Fin 3 → Real.Angle,
      torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 θ =
        Real.Angle.cos (θ 0 - θ 1) + Real.Angle.cos (θ 0 - θ 2) + Real.Angle.cos (θ 1 - θ 2) := by
    intro θ
    rw [torusPenalizedObj_fin_eq hsymm, zero_div, zero_mul, add_zero, fin_three_sum_Ioi]
    have ha01 : (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 1 = -1 := by simp
    have ha02 : (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 2 = -1 := by simp
    have ha12 : (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 1 2 = -1 := by simp
    rw [ha01, ha02, ha12]; ring
  have hval : torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 symmetricThreePhase =
      -(3 / 2 : ℝ) := by
    rw [hobj_formula, hdiff01, hdiff02, hdiff12, Real.Angle.cos_neg, Real.Angle.cos_coe,
      cos_two_pi_div_three]
    ring
  have hmin : IsMinOn (torusPenalizedObj (-(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0)
      Set.univ symmetricThreePhase := by
    rw [isMinOn_iff]
    intro θ _
    rw [hval, hobj_formula]
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ polarUnitVec (θ i)
    have hnorm_nonneg : 0 ≤ ‖(u 0 + u 1) + u 2‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at hnorm_nonneg
    simp only [u, norm_polarUnitVec, inner_polarUnitVec] at hnorm_nonneg
    linarith
  have hpair : pairwiseAngleDiffs symmetricThreePhase ⊆ {2 * Real.pi / 3} := by
    rintro x ⟨i, j, hij, rfl⟩
    rw [Set.mem_singleton_iff]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (hij rfl).elim
    · rw [hdiff01, norm_neg, norm_two_pi_div_three_angle]
    · rw [hdiff02, norm_two_pi_div_three_angle]
    · rw [norm_sub_rev, hdiff01, norm_neg, norm_two_pi_div_three_angle]
    · exact (hij rfl).elim
    · rw [hdiff12, norm_neg, norm_two_pi_div_three_angle]
    · rw [norm_sub_rev, hdiff02, norm_two_pi_div_three_angle]
    · rw [norm_sub_rev, hdiff12, norm_neg, norm_two_pi_div_three_angle]
    · exact (hij rfl).elim
  have hratio : cosApproxRatioOn {2 * Real.pi / 3} = 8 / 9 := by
    rw [cosApproxRatioOn_singleton (by positivity), cos_two_pi_div_three]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hexp : expectedRandomCut (⊤ : SimpleGraph (Fin 3)) symmetricThreePhase = 2 := by
    rw [expectedRandomCut_fin_eq, fin_three_sum_Ioi]
    have ha01 : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ 0 1 = 1 := by simp
    have ha02 : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ 0 2 = 1 := by simp
    have ha12 : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ 1 2 = 1 := by simp
    rw [ha01, ha02, ha12, hdiff01, hdiff02, hdiff12, norm_neg, norm_two_pi_div_three_angle]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  have hmc : ((⊤ : SimpleGraph (Fin 3)).maxCutSize : ℝ) = 2 := by
    exact_mod_cast maxCutSize_top_fin_three
  exact ⟨hnon_polar, hmin, hval, hpair, hratio, hexp, hmc⟩

/-- Strictly positive penalty witness on $K_2$ (`⊤ : SimpleGraph (Fin 2)`) at `μ = 1 > 0`:
1. `![(0 : Real.Angle), (Real.pi : Real.Angle)]` is polar angle-constrained and is a global
   minimizer of `torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1` on `Set.univ` with
   energy `-1`;
2. its pairwise distinct-vertex phase differences lie in `{0, π}`;
3. `expectedRandomCut (⊤ : SimpleGraph (Fin 2)) ![0, Real.pi] = 1` equals `maxCutSize`. -/
theorem penalizedRounding_top_fin_two_pos_penalty_benchmark :
    (0 : ℝ) < 1 ∧
      IsPolarAngleConstrained (![(0 : Real.Angle), (Real.pi : Real.Angle)] : Fin 2 → Real.Angle) ∧
      IsMinOn (torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1)
        Set.univ ![(0 : Real.Angle), (Real.pi : Real.Angle)] ∧
      torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1
        ![(0 : Real.Angle), (Real.pi : Real.Angle)] = -1 ∧
      pairwiseAngleDiffs (![(0 : Real.Angle), (Real.pi : Real.Angle)] : Fin 2 → Real.Angle) ⊆
        {0, Real.pi} ∧
      expectedRandomCut (⊤ : SimpleGraph (Fin 2))
        ![(0 : Real.Angle), (Real.pi : Real.Angle)] = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).maxCutSize : ℝ) = 1 := by
  have hμ : (0 : ℝ) < 1 := zero_lt_one
  let θ_k2 : Fin 2 → Real.Angle := ![(0 : Real.Angle), (Real.pi : Real.Angle)]
  have h0 : θ_k2 0 = 0 := rfl
  have h1 : θ_k2 1 = (Real.pi : Real.Angle) := rfl
  have hpolar : IsPolarAngleConstrained θ_k2 := by
    rw [isPolarAngleConstrained_iff]
    intro i
    fin_cases i <;> simp [h0, h1]
  have hsymm : (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).IsSymm :=
    ((⊤ : SimpleGraph (Fin 2)).isSymm_adjMatrix (α := ℝ)).neg
  have hI0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  have hobj_formula : ∀ θ : Fin 2 → Real.Angle,
      torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1 θ =
        Real.Angle.cos (θ 0 - θ 1) +
          (1 / 2 : ℝ) * (Real.Angle.sin (θ 0) ^ 2 + Real.Angle.sin (θ 1) ^ 2) := by
    intro θ
    rw [torusPenalizedObj_fin_eq hsymm, Fin.sum_univ_two, Fin.sum_univ_two, hI0, hI1,
      Finset.sum_singleton, Finset.sum_empty]
    have ha01 : (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 0 1 = -1 := by simp
    rw [ha01]; ring
  have hval : torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1 θ_k2 = -1 := by
    rw [hobj_formula, h0, h1, zero_sub, Real.Angle.cos_neg, Real.Angle.cos_coe_pi,
      Real.Angle.sin_zero, Real.Angle.sin_coe_pi]
    ring
  have hmin : IsMinOn (torusPenalizedObj (-(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1)
      Set.univ θ_k2 := by
    rw [isMinOn_iff]
    intro θ _
    rw [hval, hobj_formula]
    have hcos : -1 ≤ Real.Angle.cos (θ 0 - θ 1) := by
      rw [← (θ 0 - θ 1).cos_toReal]
      exact Real.neg_one_le_cos _
    have hs0 : 0 ≤ Real.Angle.sin (θ 0) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ Real.Angle.sin (θ 1) ^ 2 := sq_nonneg _
    linarith
  have hpair : pairwiseAngleDiffs θ_k2 ⊆ {0, Real.pi} := by
    rintro x ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact (hij rfl).elim
    · right; rw [h0, h1, zero_sub, norm_neg, norm_angle_coe_pi]; exact Set.mem_singleton Real.pi
    · right; rw [h1, h0, sub_zero, norm_angle_coe_pi]; exact Set.mem_singleton Real.pi
    · exact (hij rfl).elim
  have hmc : ((⊤ : SimpleGraph (Fin 2)).maxCutSize : ℝ) = 1 := by
    have hmc_nat : (⊤ : SimpleGraph (Fin 2)).maxCutSize = 1 := by decide
    exact_mod_cast hmc_nat
  have hexp : expectedRandomCut (⊤ : SimpleGraph (Fin 2)) θ_k2 = 1 := by
    rw [expectedRandomCut_eq_maxCutSize_of_isPolarAngleConstrained
      (⊤ : SimpleGraph (Fin 2)) 1 hmin hpolar, hmc]
  exact ⟨hμ, hpolar, hmin, hval, hpair, hexp, hmc⟩

end Papers.arxiv_2305_08536
