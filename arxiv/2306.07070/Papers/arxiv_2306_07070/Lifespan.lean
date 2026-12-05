module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.LowerBoundConvergence
public import Papers.arxiv_2306_07070.UpperBound

/-!
# Sharp Small-Data Lifespan Estimate (eq. 1.2)

Combines Theorem 2.1 (`exists_classicalSolution_lower_bound`) and Theorem 2.2
(`not_exists_classicalSolution_upper_bound`) into the two-sided lifespan characterization
$C_1 \varepsilon^{-(p - 1)} \le T(\varepsilon) \le C_2 \varepsilon^{-(p - 1)}$ (eq. 1.2) for
small classical solutions of $u_{tt} - u_{xx} = |u_x|^p$ ($p > 1$) in one space dimension,
following Sections 1–2 of `arXiv:2306.07070v1`.

## Main declarations

- `lifespan_lower_and_upper_bounds`: simultaneous existence for
  $0 < T \le C_1 \varepsilon^{-(p - 1)}$ and nonexistence for $T > C_2 \varepsilon^{-(p - 1)}$
  for all $0 < \varepsilon \le \varepsilon_0$ (eq. 1.2).

## Source correspondence

- `\label{result}` (eq. 1.2): `lifespan_lower_and_upper_bounds`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function Filter
open scoped Topology ContDiff

/-! ### Two-sided small-data lifespan estimate (eq. 1.2) -/

section LifespanSummary

/-- **Sharp small-data lifespan estimate (`\label{result}`, eq. 1.2)**: for $p > 1$, $R \ge 1$,
and nonnegative initial data $(f, g) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$ supported in
$[-R, R]$ with $f \not\equiv 0$, there exist $\varepsilon_0 > 0$ and constants $0 < C_1 \le C_2$
(independent of $\varepsilon$) such that for every $0 < \varepsilon \le \varepsilon_0$:
1. for every $0 < T \le C_1 \varepsilon^{-(p - 1)}$, a classical solution
   `IsClassicalSolution f g p ε T u` exists;
2. for every $T > C_2 \varepsilon^{-(p - 1)}$, no classical solution
   `IsClassicalSolution f g p ε T u` exists. -/
theorem lifespan_lower_and_upper_bounds {f g : ℝ → ℝ} {p R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hf_ne : ∃ x : ℝ, f x ≠ 0) :
    ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, C₁ ≤ C₂ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∀ T : ℝ, 0 < T → T ≤ C₁ * ε ^ (-(p - 1)) →
          ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution f g p ε T u) ∧
        (∀ T : ℝ, C₂ * ε ^ (-(p - 1)) < T →
          ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution f g p ε T u) := by
  obtain ⟨ε₁, hε₁, C₁, hC₁, h_low⟩ :=
    exists_classicalSolution_lower_bound hp hR hf hg hf_supp hg_supp
  obtain ⟨ε₂, hε₂, C₂, hC₂, h_up⟩ :=
    not_exists_classicalSolution_upper_bound hp hR hf hg hf_supp hg_supp hf_nn hg_nn hf_ne
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    by_contra hgt
    have hC₂_lt_C₁ : C₂ < C₁ := lt_of_not_ge hgt
    have hpow_pos : 0 < ε₀ ^ (-(p - 1)) := Real.rpow_pos_of_pos hε₀ _
    let T₀ : ℝ := C₁ * ε₀ ^ (-(p - 1))
    have hT₀_pos : 0 < T₀ := mul_pos hC₁ hpow_pos
    have hT₀_gt : C₂ * ε₀ ^ (-(p - 1)) < T₀ :=
      mul_lt_mul_of_pos_right hC₂_lt_C₁ hpow_pos
    exact h_up ε₀ hε₀ (min_le_right _ _) T₀ hT₀_gt
      (h_low ε₀ hε₀ (min_le_left _ _) T₀ hT₀_pos le_rfl)
  refine ⟨ε₀, hε₀, C₁, hC₁, C₂, hC₂, hC₁_le_C₂, fun ε hε hε_le ↦ ?_⟩
  exact ⟨fun T hT hT_le ↦ h_low ε hε (hε_le.trans (min_le_left _ _)) T hT hT_le,
    fun T hT_gt ↦ h_up ε hε (hε_le.trans (min_le_right _ _)) T hT_gt⟩

end LifespanSummary

end Papers.arxiv_2306_07070
