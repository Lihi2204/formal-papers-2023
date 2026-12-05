module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Ajay Prajapati, Abhilash
   Sahu, Tanmoy Som, "Some results on Continuous dependence of fractal functions on the
   Sierpi\'nski gasket", arXiv:2304.11866, https://arxiv.org/abs/2304.11866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11866.FractalFunction

/-!
# Continuous Dependence of $\alpha$-Fractal Functions on $\alpha$ and $b$

Formalizes Section 3 of Agrawal–Prajapati–Sahu–Som (`arXiv:2304.11866`), establishing:

1. **Theorem 3.1 (`continuous_alphaMapW`)**: For fixed $f \in C(\triangle, \mathbb{R})$,
   $b \in X_f$, and $r < 1$, the parameter map
   $W : \{\alpha \in \mathbb{R}^3 \mid \|\alpha\|_\infty \le r\} \to C(\triangle, \mathbb{R})$,
   $W(\alpha) = f_b^\alpha$, satisfies
   $\|W(\alpha) - W(\beta)\|_\infty \le \frac{\|\alpha - \beta\|_\infty}{1 - r}
   (\|f_b^\alpha\|_\infty + \|b\|_\infty)$
   and is continuous.
2. **Theorem 3.2 (`lipschitzWith_baseMapT`)**: For fixed $f \in C(\triangle, \mathbb{R})$ and
   $\alpha \in \mathbb{R}^3$ with $\|\alpha\|_\infty < 1$, the base-function map
   $T : X_f \to C(\triangle, \mathbb{R})$, $T(b) = f_b^\alpha$, is Lipschitz continuous with
   Lipschitz constant $\frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty}$.
3. **Intended-domain witness (`fig1Witness_joint`)**: concrete non-constant example from Figure 1
   on the unit equilateral Sierpiński gasket with $f(x, y) = \frac{x}{4} + \frac{y}{9}$ and
   $b(x, y) = \frac{x}{4} + \frac{y}{9} - 1.3\,y\,(x - 0.5)$ ($b \in X_f$, $b \ne f$).

## Main declarations

- `Papers.arxiv_2304_11866.scaleBall`:
  $S = \{\alpha \in \mathbb{R}^3 \mid \|\alpha\|_\infty \le r\}$.
- `Papers.arxiv_2304_11866.alphaMapW`: $W(\alpha) = f_b^\alpha$ on $S$.
- `Papers.arxiv_2304_11866.norm_alphaMapW_sub_le`,
  `Papers.arxiv_2304_11866.continuous_alphaMapW`: quantitative bound (6) and Theorem 3.1.
- `Papers.arxiv_2304_11866.baseMapT`: $T(b) = f_b^\alpha$ on $X_f$.
- `Papers.arxiv_2304_11866.norm_baseMapT_sub_le`,
  `Papers.arxiv_2304_11866.lipschitzWith_baseMapT`,
  `Papers.arxiv_2304_11866.continuous_baseMapT`: Lipschitz bound and Theorem 3.2.
- `Papers.arxiv_2304_11866.fig1OrigFun`, `Papers.arxiv_2304_11866.fig1BaseFun`,
  `Papers.arxiv_2304_11866.fig1BaseFun_mem_interpSubspace`,
  `Papers.arxiv_2304_11866.fig1AlphaFractal_ne_orig`,
  `Papers.arxiv_2304_11866.fig1Witness_joint`: non-trivial joint inhabitation witness.

## Source correspondence

- Section 3, Theorem 3.1, Theorem 3.2, and Figure 1
  (`Hokaa.tex`, lines 169–285).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11866

open Set TopologicalSpace Metric Filter
open scoped NNReal

section Theorem31ContinuousInAlpha

/-- The closed $\ell^\infty$-ball $S = \{\alpha \in \mathbb{R}^3 : \|\alpha\|_\infty \le r\}$. -/
def scaleBall (r : ℝ) : Set (Fin 3 → ℝ) := {α : Fin 3 → ℝ | ‖α‖ ≤ r}

lemma scaleBall_def (r : ℝ) : scaleBall r = {α : Fin 3 → ℝ | ‖α‖ ≤ r} := rfl

@[simp, grind =]
lemma mem_scaleBall_iff {r : ℝ} {α : Fin 3 → ℝ} : α ∈ scaleBall r ↔ ‖α‖ ≤ r := Iff.rfl

/-- The parameter-to-fractal-function map $W : S \to C(\triangle, \mathbb{R})$,
$W(\alpha) = f_b^\alpha$. -/
noncomputable def alphaMapW {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) {r : ℝ} (hr : r < 1)
    (α : scaleBall r) : C(Gasket v, ℝ) :=
  alphaFractal hv f b hb α.1 (lt_of_le_of_lt α.2 hr)

lemma alphaMapW_def {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) {r : ℝ} (hr : r < 1)
    (α : scaleBall r) :
    alphaMapW hv f b hb hr α = alphaFractal hv f b hb α.1 (lt_of_le_of_lt α.2 hr) := rfl

/-- Quantitative estimate (6) from the proof of Theorem 3.1:
$\|W(\alpha) - W(\beta)\|_\infty \le \frac{\|\alpha - \beta\|_\infty}{1 - r}
(\|W(\alpha)\|_\infty + \|b\|_\infty)$. -/
theorem norm_alphaMapW_sub_le {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) {r : ℝ} (hr : r < 1)
    (α β : scaleBall r) :
    ‖alphaMapW hv f b hb hr α - alphaMapW hv f b hb hr β‖ ≤
      (‖α.1 - β.1‖ / (1 - r)) * (‖alphaMapW hv f b hb hr α‖ + ‖b‖) := by
  set g₁ := alphaMapW hv f b hb hr α
  set g₂ := alphaMapW hv f b hb hr β
  have hr_sub : 0 < 1 - r := sub_pos.mpr hr
  have hpt : ∀ t : Gasket v,
      ‖(g₁ - g₂) t‖ ≤ ‖α.1 - β.1‖ * (‖g₁‖ + ‖b‖) + r * ‖g₁ - g₂‖ := by
    intro t
    have ht_u : t.1 ∈ ⋃ i : Fin 3, gasketMap v i '' gasketSet v :=
      (iUnion_gasketMap_gasketSet v).symm ▸ t.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht_u
    let s : Gasket v := ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet hi⟩
    have hg₁ := alphaFractal_functional_eq hv f b hb α.1 (lt_of_le_of_lt α.2 hr) i hi
    have hg₂ := alphaFractal_functional_eq hv f b hb β.1 (lt_of_le_of_lt β.2 hr) i hi
    change |g₁ t - g₂ t| ≤ _
    have hdiff :
        g₁ t - g₂ t =
          (α.1 i - β.1 i) * g₁ s + β.1 i * (g₁ s - g₂ s) + (β.1 i - α.1 i) * b s := by
      rw [show g₁ t = alphaFractal hv f b hb α.1 (lt_of_le_of_lt α.2 hr) t from rfl,
        show g₂ t = alphaFractal hv f b hb β.1 (lt_of_le_of_lt β.2 hr) t from rfl, hg₁, hg₂]
      change (f t + α.1 i * (g₁ s - b s)) - (f t + β.1 i * (g₂ s - b s)) = _
      ring
    rw [hdiff]
    have h1 : |(α.1 i - β.1 i) * g₁ s| ≤ ‖α.1 - β.1‖ * ‖g₁‖ := by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm (α.1 - β.1) i) (g₁.norm_coe_le_norm s)
        (abs_nonneg _) (norm_nonneg _)
    have h2 : |β.1 i * (g₁ s - g₂ s)| ≤ r * ‖g₁ - g₂‖ := by
      rw [abs_mul]
      have hβi : |β.1 i| ≤ r := (norm_le_pi_norm β.1 i).trans β.2
      exact mul_le_mul hβi ((g₁ - g₂).norm_coe_le_norm s) (abs_nonneg _)
        ((abs_nonneg (β.1 i)).trans hβi)
    have h3 : |(β.1 i - α.1 i) * b s| ≤ ‖α.1 - β.1‖ * ‖b‖ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (norm_le_pi_norm (α.1 - β.1) i) (b.norm_coe_le_norm s)
        (abs_nonneg _) (norm_nonneg _)
    calc |(α.1 i - β.1 i) * g₁ s + β.1 i * (g₁ s - g₂ s) + (β.1 i - α.1 i) * b s|
        ≤ |(α.1 i - β.1 i) * g₁ s + β.1 i * (g₁ s - g₂ s)| + |(β.1 i - α.1 i) * b s| :=
          abs_add_le _ _
      _ ≤ (|(α.1 i - β.1 i) * g₁ s| + |β.1 i * (g₁ s - g₂ s)|) + |(β.1 i - α.1 i) * b s| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (‖α.1 - β.1‖ * ‖g₁‖ + r * ‖g₁ - g₂‖) + ‖α.1 - β.1‖ * ‖b‖ :=
          add_le_add (add_le_add h1 h2) h3
      _ = ‖α.1 - β.1‖ * (‖g₁‖ + ‖b‖) + r * ‖g₁ - g₂‖ := by ring
  have hr0 : 0 ≤ r := (norm_nonneg β.1).trans β.2
  have hnorm : ‖g₁ - g₂‖ ≤ ‖α.1 - β.1‖ * (‖g₁‖ + ‖b‖) + r * ‖g₁ - g₂‖ :=
    (ContinuousMap.norm_le (g₁ - g₂) (by positivity)).mpr hpt
  have hmul : (1 - r) * ‖g₁ - g₂‖ ≤ ‖α.1 - β.1‖ * (‖g₁‖ + ‖b‖) := by linarith
  calc ‖g₁ - g₂‖ = ((1 - r) * ‖g₁ - g₂‖) / (1 - r) := by
        rw [mul_div_cancel_left₀ _ hr_sub.ne']
    _ ≤ (‖α.1 - β.1‖ * (‖g₁‖ + ‖b‖)) / (1 - r) := div_le_div_of_nonneg_right hmul hr_sub.le
    _ = (‖α.1 - β.1‖ / (1 - r)) * (‖g₁‖ + ‖b‖) := by ring

/-- Theorem 3.1: For fixed $f \in C(\triangle, \mathbb{R})$ and $b \in X_f$, the map
$W : S \to C(\triangle, \mathbb{R})$, $W(\alpha) = f_b^\alpha$, is continuous. -/
theorem continuous_alphaMapW {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) {r : ℝ} (hr : r < 1) :
    Continuous (alphaMapW hv f b hb hr) := by
  rw [Metric.continuous_iff]
  intro α ε hε
  let C : ℝ := ‖alphaMapW hv f b hb hr α‖ + ‖b‖
  have hC_nonneg : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr_sub : 0 < 1 - r := sub_pos.mpr hr
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, fun β _ ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle := norm_alphaMapW_sub_le hv f b hb hr α β
    rw [show ‖alphaMapW hv f b hb hr α‖ + ‖b‖ = C from rfl, hC0, mul_zero] at hle
    exact hle.trans_lt hε
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    refine ⟨ε * (1 - r) / C, div_pos (mul_pos hε hr_sub) hC_pos, fun β hβα ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hdist : ‖α.1 - β.1‖ < ε * (1 - r) / C := by
      simpa only [Subtype.dist_eq, dist_comm, dist_eq_norm] using hβα
    have hle := norm_alphaMapW_sub_le hv f b hb hr α β
    calc ‖alphaMapW hv f b hb hr α - alphaMapW hv f b hb hr β‖
        ≤ (‖α.1 - β.1‖ / (1 - r)) * C := hle
      _ < ((ε * (1 - r) / C) / (1 - r)) * C := by
          refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hdist hr_sub) hC_pos
      _ = ε := by field_simp

end Theorem31ContinuousInAlpha

section Theorem32LipschitzInBase

/-- The base-function-to-fractal-function map $T : X_f \to C(\triangle, \mathbb{R})$,
$T(b) = f_b^\alpha$. -/
noncomputable def baseMapT {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f : C(Gasket v, ℝ)) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) (b : interpSubspace v f) :
    C(Gasket v, ℝ) :=
  alphaFractal hv f b.1 b.2 α hα

lemma baseMapT_def {v : Fin 3 → Plane} (hv : IsEquilateralTriple v) (f : C(Gasket v, ℝ))
    (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) (b : interpSubspace v f) :
    baseMapT hv f α hα b = alphaFractal hv f b.1 b.2 α hα := rfl

/-- Quantitative Lipschitz estimate from Theorem 3.2:
$\|T(b) - T(c)\|_\infty \le \frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty} \|b - c\|_\infty$. -/
theorem norm_baseMapT_sub_le {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f : C(Gasket v, ℝ)) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) (b c : interpSubspace v f) :
    ‖baseMapT hv f α hα b - baseMapT hv f α hα c‖ ≤
      (‖α‖ / (1 - ‖α‖)) * ‖b.1 - c.1‖ := by
  set g₁ := baseMapT hv f α hα b
  set g₂ := baseMapT hv f α hα c
  have hα_sub : 0 < 1 - ‖α‖ := sub_pos.mpr hα
  have hpt : ∀ t : Gasket v,
      ‖(g₁ - g₂) t‖ ≤ ‖α‖ * ‖g₁ - g₂‖ + ‖α‖ * ‖b.1 - c.1‖ := by
    intro t
    have ht_u : t.1 ∈ ⋃ i : Fin 3, gasketMap v i '' gasketSet v :=
      (iUnion_gasketMap_gasketSet v).symm ▸ t.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht_u
    let s : Gasket v := ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet hi⟩
    have hg₁ := alphaFractal_functional_eq hv f b.1 b.2 α hα i hi
    have hg₂ := alphaFractal_functional_eq hv f c.1 c.2 α hα i hi
    change |g₁ t - g₂ t| ≤ _
    have hdiff : g₁ t - g₂ t = α i * (g₁ s - g₂ s) + α i * (c.1 s - b.1 s) := by
      rw [show g₁ t = alphaFractal hv f b.1 b.2 α hα t from rfl,
        show g₂ t = alphaFractal hv f c.1 c.2 α hα t from rfl, hg₁, hg₂]
      change (f t + α i * (g₁ s - b.1 s)) - (f t + α i * (g₂ s - c.1 s)) = _
      ring
    rw [hdiff]
    have h1 : |α i * (g₁ s - g₂ s)| ≤ ‖α‖ * ‖g₁ - g₂‖ := by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm α i) ((g₁ - g₂).norm_coe_le_norm s)
        (abs_nonneg _) (norm_nonneg _)
    have h2 : |α i * (c.1 s - b.1 s)| ≤ ‖α‖ * ‖b.1 - c.1‖ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (norm_le_pi_norm α i) ((b.1 - c.1).norm_coe_le_norm s)
        (abs_nonneg _) (norm_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hnorm : ‖g₁ - g₂‖ ≤ ‖α‖ * ‖g₁ - g₂‖ + ‖α‖ * ‖b.1 - c.1‖ :=
    (ContinuousMap.norm_le (g₁ - g₂) (by positivity)).mpr hpt
  have hmul : (1 - ‖α‖) * ‖g₁ - g₂‖ ≤ ‖α‖ * ‖b.1 - c.1‖ := by linarith
  calc ‖g₁ - g₂‖ = ((1 - ‖α‖) * ‖g₁ - g₂‖) / (1 - ‖α‖) := by
        rw [mul_div_cancel_left₀ _ hα_sub.ne']
    _ ≤ (‖α‖ * ‖b.1 - c.1‖) / (1 - ‖α‖) := div_le_div_of_nonneg_right hmul hα_sub.le
    _ = (‖α‖ / (1 - ‖α‖)) * ‖b.1 - c.1‖ := by ring

/-- Theorem 3.2: For fixed $f \in C(\triangle, \mathbb{R})$ and $\alpha \in \mathbb{R}^3$ with
$\|\alpha\|_\infty < 1$, the map $T : X_f \to C(\triangle, \mathbb{R})$, $T(b) = f_b^\alpha$,
is Lipschitz continuous with constant $\frac{\|\alpha\|_\infty}{1 - \|\alpha\|_\infty}$. -/
theorem lipschitzWith_baseMapT {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f : C(Gasket v, ℝ)) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    LipschitzWith (Real.toNNReal (‖α‖ / (1 - ‖α‖))) (baseMapT hv f α hα) := by
  refine LipschitzWith.of_dist_le_mul fun b c ↦ ?_
  have hconst_nonneg : 0 ≤ ‖α‖ / (1 - ‖α‖) := div_nonneg (norm_nonneg α) (sub_pos.mpr hα).le
  rw [Real.coe_toNNReal _ hconst_nonneg, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact norm_baseMapT_sub_le hv f α hα b c

theorem continuous_baseMapT {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f : C(Gasket v, ℝ)) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    Continuous (baseMapT hv f α hα) :=
  (lipschitzWith_baseMapT hv f α hα).continuous

end Theorem32LipschitzInBase

section Figure1JointWitness

/-- Original function $f(x, y) = \frac{x}{4} + \frac{y}{9}$ from Figure 1 on the standard
Sierpiński gasket. -/
noncomputable def fig1OrigFun : C(Gasket stdVertices, ℝ) where
  toFun t := t.1 0 / 4 + t.1 1 / 9
  continuous_toFun := by fun_prop

/-- Base function $b(x, y) = \frac{x}{4} + \frac{y}{9} - 1.3\,y\,(x - 0.5)$ from Figure 1 on the
standard Sierpiński gasket. -/
noncomputable def fig1BaseFun : C(Gasket stdVertices, ℝ) where
  toFun t := t.1 0 / 4 + t.1 1 / 9 - (13 / 10 : ℝ) * t.1 1 * (t.1 0 - 1 / 2)
  continuous_toFun := by fun_prop

/-- Figure 1's base function satisfies the interpolation condition $b|_{V_0} = f|_{V_0}$. -/
theorem fig1BaseFun_mem_interpSubspace :
    fig1BaseFun ∈ interpSubspace stdVertices fig1OrigFun := by
  intro p hp
  rcases hp with ⟨i, hi⟩
  have hpi : p.1 = stdVertices i := hi.symm
  simp only [fig1BaseFun, fig1OrigFun, ContinuousMap.coe_mk, hpi]
  fin_cases i <;> dsimp
  · rw [stdVertices_zero]; norm_num
  · rw [stdVertices_one]; norm_num
  · rw [stdVertices_two]; norm_num

/-- Figure 1's base function $b$ is strictly distinct from the original function $f$. -/
theorem fig1BaseFun_ne_fig1OrigFun : fig1BaseFun ≠ fig1OrigFun := by
  intro heq
  let t : Gasket stdVertices :=
    gasketSubMap stdVertices 0 ⟨stdVertices 2, vertex_mem_gasketSet stdVertices 2⟩
  have ht := congr_fun (congr_arg DFunLike.coe heq) t
  have ht0 : t.1 0 = 1 / 4 := by
    simp [t, gasketMap_apply, stdVertices_two, stdVertices_zero]
    norm_num
  have ht1 : t.1 1 = Real.sqrt 3 / 4 := by
    simp [t, gasketMap_apply, stdVertices_two, stdVertices_zero]
    ring
  simp only [fig1BaseFun, fig1OrigFun, ContinuousMap.coe_mk] at ht
  rw [ht0, ht1] at ht
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hprod : (13 / 10 : ℝ) * (Real.sqrt 3 / 4) * (1 / 4 - 1 / 2) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · norm_num at h1
    · exact hsq (by linarith)
  · norm_num at h3

/-- On Figure 1 with $\alpha = (0.1, 0.1, 0.1)$, the $\alpha$-fractal function $f_b^\alpha$ is
strictly distinct from the original function $f$ (at the level-2 point $u_0(u_0(v_2))$). -/
theorem fig1AlphaFractal_ne_orig :
    alphaFractal isEquilateralTriple_stdVertices fig1OrigFun fig1BaseFun
      fig1BaseFun_mem_interpSubspace (fun _ : Fin 3 ↦ (1 / 10 : ℝ))
      (by rw [pi_norm_const, Real.norm_of_nonneg (by norm_num)]; norm_num) ≠ fig1OrigFun := by
  let α₀ : Fin 3 → ℝ := fun _ ↦ 1 / 10
  have hα₀ : ‖α₀‖ < 1 := by
    dsimp only [α₀]
    rw [pi_norm_const, Real.norm_of_nonneg (by norm_num)]
    norm_num
  intro heq
  let s : Gasket stdVertices :=
    gasketSubMap stdVertices 0 ⟨stdVertices 2, vertex_mem_gasketSet stdVertices 2⟩
  let t : Gasket stdVertices := gasketSubMap stdVertices 0 s
  have ht_eq := congr_fun (congr_arg DFunLike.coe heq) t
  have hfunc := alphaFractal_gasketSubMap isEquilateralTriple_stdVertices fig1OrigFun fig1BaseFun
    fig1BaseFun_mem_interpSubspace α₀ hα₀ 0 s
  have hs_v1 : s.1 ∈ vertexSet1 stdVertices := by
    rw [vertexSet1_eq_iUnion_gasketMap]
    exact mem_iUnion.mpr ⟨0, stdVertices 2, vertex_mem_vertexSet0 stdVertices 2, rfl⟩
  have hfs := alphaFractal_eq_on_vertexSet1 isEquilateralTriple_stdVertices fig1OrigFun fig1BaseFun
    fig1BaseFun_mem_interpSubspace α₀ hα₀ hs_v1
  have hdiff0 : fig1OrigFun s - fig1BaseFun s = 0 := by
    have hmul : (1 / 10 : ℝ) * (fig1OrigFun s - fig1BaseFun s) = 0 := by
      have h1 : fig1OrigFun t =
          fig1OrigFun t + (1 / 10 : ℝ) * (fig1OrigFun s - fig1BaseFun s) := by
        simpa only [t, α₀, hfs] using ht_eq.symm.trans hfunc
      linarith
    linarith
  have hs0 : s.1 0 = 1 / 4 := by
    simp [s, gasketMap_apply, stdVertices_two, stdVertices_zero]
    norm_num
  have hs1 : s.1 1 = Real.sqrt 3 / 4 := by
    simp [s, gasketMap_apply, stdVertices_two, stdVertices_zero]
    ring
  simp only [fig1OrigFun, fig1BaseFun, ContinuousMap.coe_mk] at hdiff0
  rw [hs0, hs1] at hdiff0
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hprod : (13 / 10 : ℝ) * (Real.sqrt 3 / 4) * (1 / 4 - 1 / 2) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · norm_num at h1
    · exact hsq (by linarith)
  · norm_num at h3

/-- Joint non-vacuity witness on the standard equilateral Sierpiński gasket with non-constant
$f$, distinct $b \in X_f$, $b \ne f$, and $\alpha = (0.1, 0.1, 0.1) \in S_{0.9}$, jointly inhabiting
Theorems 2.1, 3.1, and 3.2. -/
theorem fig1Witness_joint :
    ∃ (v : Fin 3 → Plane) (hv : IsEquilateralTriple v) (f b : C(Gasket v, ℝ))
      (hb : b ∈ interpSubspace v f) (r : ℝ) (hr : r < 1) (α : scaleBall r),
      b ≠ f ∧ ‖α.1‖ = 1 / 10 ∧
      (∀ t : Gasket v, alphaMapW hv f b hb hr α t =
        alphaFractal hv f b hb α.1 (lt_of_le_of_lt α.2 hr) t) := by
  let α₀ : Fin 3 → ℝ := fun _ ↦ 1 / 10
  have hα₀_norm : ‖α₀‖ = 1 / 10 := by
    dsimp only [α₀]
    rw [pi_norm_const, Real.norm_of_nonneg (by norm_num)]
  refine ⟨stdVertices, isEquilateralTriple_stdVertices, fig1OrigFun, fig1BaseFun,
    fig1BaseFun_mem_interpSubspace, 9 / 10, by norm_num,
    ⟨α₀, by rw [mem_scaleBall_iff, hα₀_norm]; norm_num⟩,
    fig1BaseFun_ne_fig1OrigFun, hα₀_norm, fun _ ↦ rfl⟩

end Figure1JointWitness

end Papers.arxiv_2304_11866
