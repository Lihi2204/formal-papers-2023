module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.Equilibria

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotonicity and Asymptotic Limits of Equilibria (`arXiv:2306.09041v1`)

This module formalizes the comparative statics with respect to the bilingual social status $s_B$
and the $\alpha - \beta \to 1^-$ limiting behavior of the equilibria $E_6$ and $E_7$ from
Sections 4.1–4.3 and Appendix 2.4 of `LD_preprint.tex` (`arXiv:2306.09041v1`):

1. **Monotonicity in bilingual status $s_B$** (`eqE7_strictMono_b_sB`, `eqE7_strictAnti_m1_sB`,
   `eqE7_strictAnti_m2_sB`, `eqE6_strictMono_b_sB`, `eqE6_strictAnti_m2_sB`):
   for $\alpha - \beta < 1$, increasing $s_B$ strictly increases the bilingual equilibrium share
   $b^*$ and strictly decreases the monolingual shares $m_1^*, m_2^*$ at $E_7$ and $E_6$.
2. **Asymptotic limits as $\alpha - \beta \to 1^-$** (`tendsto_eqE7_eqE3`, `tendsto_eqE6_eqE3`,
   `tendsto_eqE7_eqE2`, `tendsto_eqE7_eqE1`, `tendsto_eqE6_eqE2`):
   - When $s_B > \max(s_{M_1}, s_{M_2})$, both $E_7$ and $E_6$ (for $s_B > s_{M_2}$) converge to
     the purely bilingual equilibrium $E_3 = (0, 0, 1)$ as $\alpha - \beta \to 1^-$.
   - When $s_{M_1} < s_{M_2}$ and $s_B < s_{M_2}$, $E_7$ and $E_6$ converge to the $M_2$-dominant
     equilibrium $E_2 = (0, 1, 0)$ as $\alpha - \beta \to 1^-$.
   - Symmetrically (`LD_preprint.tex`, line 348, "$s_{M_1} > s_{M_2}$ or vice versa"), when
     $s_{M_2} < s_{M_1}$ and $s_B < s_{M_1}$, $E_7$ converges to $E_1 = (1, 0, 0)$ as
     $\alpha - \beta \to 1^-$.
   - `appendix2_4_counterexample` demonstrates that $s_B > s_{M_1}$ alone is insufficient for
     $\lim_{\alpha - \beta \to 1^-} E_7 = E_3$ when $s_B < s_{M_2}$.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`):
  - Section 4.1, line 348 & Fig. 3: `eqE7_strictMono_b_sB`,
    `eqE7_strictAnti_m1_sB`, `eqE7_strictAnti_m2_sB`.
  - Section 4.2, line 355: `eqE6_strictMono_b_sB`, `eqE6_strictAnti_m2_sB`, `tendsto_eqE6_eqE3`,
    `tendsto_eqE6_eqE2`.
  - Section 4.3, line 399 & Appendix 2.4, line 746: `tendsto_eqE7_eqE3`, `tendsto_eqE7_eqE2`,
    `tendsto_eqE7_eqE1`, `appendix2_4_counterexample`.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

/-! ### 1. Monotonicity of $E_7$ and $E_6$ with Respect to Bilingual Status $s_B$ -/

section StatusMonotonicity

private lemma rpow_div_strictAnti_of_pos {a x y δ : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hxy : x < y) (hδ : 0 < δ) : (a / y) ^ δ < (a / x) ^ δ :=
  Real.rpow_lt_rpow (div_pos ha (hx.trans hxy)).le (div_lt_div_of_pos_left ha hx hxy) hδ

private lemma rpow_div_cross_mul {a b x y δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    (a / y) ^ δ * (b / x) ^ δ = (a / x) ^ δ * (b / y) ^ δ := by
  rw [← Real.mul_rpow (div_pos ha hy).le (div_pos hb hx).le,
    ← Real.mul_rpow (div_pos ha hx).le (div_pos hb hy).le]
  congr 1; ring

/-- For fixed $s_{M_1}, s_{M_2}, \alpha, \beta$ with $\alpha - \beta < 1$, the bilingual
population share $b^*$ at $E_7$ is strictly increasing in the bilingual status $s_B$. -/
theorem eqE7_strictMono_b_sB {p₁ p₂ : ModelParams}
    (hs1 : p₁.sM1 = p₂.sM1) (hs2 : p₁.sM2 = p₂.sM2)
    (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : p₁.alpha - p₁.beta < 1) (hsB : p₁.sB < p₂.sB) :
    eqE7 p₁ 2 < eqE7 p₂ 2 := by
  have hδ : 0 < deltaExp p₁ := deltaExp_pos hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  have hr₁ : (p₂.sM1 / p₂.sB) ^ deltaExp p₂ < (p₁.sM1 / p₁.sB) ^ deltaExp p₁ := by
    rw [← hs1, ← hδ_eq]; exact rpow_div_strictAnti_of_pos p₁.sM1_pos p₁.sB_pos hsB hδ
  have hr₂ : (p₂.sM2 / p₂.sB) ^ deltaExp p₂ < (p₁.sM2 / p₁.sB) ^ deltaExp p₁ := by
    rw [← hs2, ← hδ_eq]; exact rpow_div_strictAnti_of_pos p₁.sM2_pos p₁.sB_pos hsB hδ
  have hd₂ : 0 < 1 + (p₂.sM1 / p₂.sB) ^ deltaExp p₂ + (p₂.sM2 / p₂.sB) ^ deltaExp p₂ := by
    have : 0 < (p₂.sM1 / p₂.sB) ^ deltaExp p₂ :=
      Real.rpow_pos_of_pos (div_pos p₂.sM1_pos p₂.sB_pos) _
    have : 0 < (p₂.sM2 / p₂.sB) ^ deltaExp p₂ :=
      Real.rpow_pos_of_pos (div_pos p₂.sM2_pos p₂.sB_pos) _
    positivity
  simp only [eqE7_def, Matrix.cons_val]
  exact div_lt_div_of_pos_left one_pos hd₂ (by linarith)

/-- For fixed $s_{M_1}, s_{M_2}, \alpha, \beta$ with $\alpha - \beta < 1$, the monolingual share
$m_1^*$ at $E_7$ is strictly decreasing in the bilingual status $s_B$. -/
theorem eqE7_strictAnti_m1_sB {p₁ p₂ : ModelParams}
    (hs1 : p₁.sM1 = p₂.sM1) (hs2 : p₁.sM2 = p₂.sM2)
    (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : p₁.alpha - p₁.beta < 1) (hsB : p₁.sB < p₂.sB) :
    eqE7 p₂ 0 < eqE7 p₁ 0 := by
  have hδ : 0 < deltaExp p₁ := deltaExp_pos hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  set r₁ := (p₁.sM1 / p₁.sB) ^ deltaExp p₁
  set r₂ := (p₁.sM2 / p₁.sB) ^ deltaExp p₁
  set q₁ := (p₂.sM1 / p₂.sB) ^ deltaExp p₂
  set q₂ := (p₂.sM2 / p₂.sB) ^ deltaExp p₂
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p₁.sM1_pos p₁.sB_pos) _
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos (div_pos p₂.sM1_pos p₂.sB_pos) _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p₁.sM2_pos p₁.sB_pos) _
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos (div_pos p₂.sM2_pos p₂.sB_pos) _
  have hq₁_lt : q₁ < r₁ := by
    dsimp only [q₁, r₁]; rw [← hs1, ← hδ_eq]
    exact rpow_div_strictAnti_of_pos p₁.sM1_pos p₁.sB_pos hsB hδ
  have hcross : q₁ * r₂ = r₁ * q₂ := by
    dsimp only [q₁, r₁, q₂, r₂]; rw [← hs1, ← hs2, ← hδ_eq]
    exact rpow_div_cross_mul p₁.sM1_pos p₁.sM2_pos p₁.sB_pos p₂.sB_pos
  have hd₁ : 0 < 1 + r₁ + r₂ := by positivity
  have hd₂ : 0 < 1 + q₁ + q₂ := by positivity
  change q₁ / (1 + q₁ + q₂) < r₁ / (1 + r₁ + r₂)
  rw [div_lt_div_iff₀ hd₂ hd₁]; nlinarith

/-- For fixed $s_{M_1}, s_{M_2}, \alpha, \beta$ with $\alpha - \beta < 1$, the monolingual share
$m_2^*$ at $E_7$ is strictly decreasing in the bilingual status $s_B$. -/
theorem eqE7_strictAnti_m2_sB {p₁ p₂ : ModelParams}
    (hs1 : p₁.sM1 = p₂.sM1) (hs2 : p₁.sM2 = p₂.sM2)
    (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : p₁.alpha - p₁.beta < 1) (hsB : p₁.sB < p₂.sB) :
    eqE7 p₂ 1 < eqE7 p₁ 1 := by
  have hδ : 0 < deltaExp p₁ := deltaExp_pos hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  set r₁ := (p₁.sM1 / p₁.sB) ^ deltaExp p₁
  set r₂ := (p₁.sM2 / p₁.sB) ^ deltaExp p₁
  set q₁ := (p₂.sM1 / p₂.sB) ^ deltaExp p₂
  set q₂ := (p₂.sM2 / p₂.sB) ^ deltaExp p₂
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p₁.sM1_pos p₁.sB_pos) _
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos (div_pos p₂.sM1_pos p₂.sB_pos) _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p₁.sM2_pos p₁.sB_pos) _
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos (div_pos p₂.sM2_pos p₂.sB_pos) _
  have hq₂_lt : q₂ < r₂ := by
    dsimp only [q₂, r₂]; rw [← hs2, ← hδ_eq]
    exact rpow_div_strictAnti_of_pos p₁.sM2_pos p₁.sB_pos hsB hδ
  have hcross : q₂ * r₁ = r₂ * q₁ := by
    dsimp only [q₁, r₁, q₂, r₂]; rw [← hs1, ← hs2, ← hδ_eq]
    exact rpow_div_cross_mul p₁.sM2_pos p₁.sM1_pos p₁.sB_pos p₂.sB_pos
  have hd₁ : 0 < 1 + r₁ + r₂ := by positivity
  have hd₂ : 0 < 1 + q₁ + q₂ := by positivity
  change q₂ / (1 + q₁ + q₂) < r₂ / (1 + r₁ + r₂)
  rw [div_lt_div_iff₀ hd₂ hd₁]; nlinarith

/-- For fixed $s_{M_2}, \alpha, \beta$ with $\alpha - \beta < 1$, the bilingual share $b^*$ at
$E_6$ is strictly increasing in the bilingual status $s_B$. -/
theorem eqE6_strictMono_b_sB {p₁ p₂ : ModelParams}
    (hs2 : p₁.sM2 = p₂.sM2) (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : p₁.alpha - p₁.beta < 1) (hsB : p₁.sB < p₂.sB) :
    eqE6 p₁ 2 < eqE6 p₂ 2 := by
  have hδ : 0 < deltaExp p₁ := deltaExp_pos hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  have hr₂ : (p₂.sM2 / p₂.sB) ^ deltaExp p₂ < (p₁.sM2 / p₁.sB) ^ deltaExp p₁ := by
    rw [← hs2, ← hδ_eq]; exact rpow_div_strictAnti_of_pos p₁.sM2_pos p₁.sB_pos hsB hδ
  have hd₂ : 0 < 1 + (p₂.sM2 / p₂.sB) ^ deltaExp p₂ := by
    have : 0 < (p₂.sM2 / p₂.sB) ^ deltaExp p₂ :=
      Real.rpow_pos_of_pos (div_pos p₂.sM2_pos p₂.sB_pos) _
    positivity
  simp only [eqE6_def, Matrix.cons_val]
  exact div_lt_div_of_pos_left one_pos hd₂ (by linarith)

/-- For fixed $s_{M_2}, \alpha, \beta$ with $\alpha - \beta < 1$, the monolingual share $m_2^*$ at
$E_6$ is strictly decreasing in the bilingual status $s_B$. -/
theorem eqE6_strictAnti_m2_sB {p₁ p₂ : ModelParams}
    (hs2 : p₁.sM2 = p₂.sM2) (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : p₁.alpha - p₁.beta < 1) (hsB : p₁.sB < p₂.sB) :
    eqE6 p₂ 1 < eqE6 p₁ 1 := by
  have hδ : 0 < deltaExp p₁ := deltaExp_pos hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  set r₂ := (p₁.sM2 / p₁.sB) ^ deltaExp p₁
  set q₂ := (p₂.sM2 / p₂.sB) ^ deltaExp p₂
  have hq₂_lt : q₂ < r₂ := by
    dsimp only [q₂, r₂]; rw [← hs2, ← hδ_eq]
    exact rpow_div_strictAnti_of_pos p₁.sM2_pos p₁.sB_pos hsB hδ
  have hd₁ : 0 < 1 + r₂ := by
    have : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p₁.sM2_pos p₁.sB_pos) _; positivity
  have hd₂ : 0 < 1 + q₂ := by
    have : 0 < q₂ := Real.rpow_pos_of_pos (div_pos p₂.sM2_pos p₂.sB_pos) _; positivity
  change q₂ / (1 + q₂) < r₂ / (1 + r₂)
  rw [div_lt_div_iff₀ hd₂ hd₁]; nlinarith

end StatusMonotonicity

/-! ### 2. Asymptotic Limits as $\alpha - \beta \to 1^-$ -/

section LimitingEquilibria

private lemma tendsto_delta_atTop :
    Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht⟩
    have hc : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsub

private lemma tendsto_rpow_zero_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun t : ℝ ↦ q ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
  (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp tendsto_delta_atTop

private lemma tendsto_div_of_tendsto {f g : ℝ → ℝ} {F : Filter ℝ} {a b : ℝ}
    (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun t ↦ f t / g t) F (𝓝 (a / b)) :=
  hf.div hg hb

private lemma deltaExp_eq_one_div (p : ModelParams) :
    deltaExp p = 1 / (1 - (p.alpha - p.beta)) := by
  rw [deltaExp_def]; ring_nf

private lemma inv_rpow_div {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u / v) ^ δ = ((v / u) ^ δ)⁻¹ := by
  rw [← Real.inv_rpow (div_pos hv hu).le, inv_div]

private lemma div_rpow_div {w u v δ : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : 0 < v) :
    (w / v) ^ δ = (w / u) ^ δ / (v / u) ^ δ := by
  rw [← Real.div_rpow (div_pos hw hu).le (div_pos hv hu).le]
  congr 1; field_simp [hu.ne', hv.ne']

/-- When a family of parameter records `p : ι → ModelParams` fixes $s_{M_1}, s_{M_2}, s_B$ with
$s_B > \max(s_{M_1}, s_{M_2})$ and satisfies $(p\, i).\alpha - (p\, i).\beta \to 1^-$ along `l`,
the interior equilibrium `eqE7 (p i)` converges to `eqE3 = (0, 0, 1)`. -/
theorem tendsto_eqE7_eqE3 {ι : Type*} {l : Filter ι} (p : ι → ModelParams)
    (sM1 sM2 sB : ℝ) (hs1 : ∀ i, (p i).sM1 = sM1) (hs2 : ∀ i, (p i).sM2 = sM2)
    (hsB : ∀ i, (p i).sB = sB) (hs1B : sM1 < sB) (hs2B : sM2 < sB)
    (htend : Tendsto (fun i ↦ (p i).alpha - (p i).beta) l (𝓝[<] 1)) :
    Tendsto (fun i ↦ eqE7 (p i)) l (𝓝 eqE3) := by
  by_cases hbot : l = ⊥
  · simp [hbot]
  have hnb : l.NeBot := Filter.neBot_iff.mpr hbot
  obtain ⟨i₀⟩ := @Filter.nonempty_of_neBot _ l hnb
  have hs1_pos : 0 < sM1 := hs1 i₀ ▸ (p i₀).sM1_pos
  have hs2_pos : 0 < sM2 := hs2 i₀ ▸ (p i₀).sM2_pos
  have hsB_pos : 0 < sB := hs1_pos.trans hs1B
  have hr1 : Tendsto (fun t : ℝ ↦ (sM1 / sB) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hs1_pos hsB_pos) ((div_lt_one hsB_pos).mpr hs1B)
  have hr2 : Tendsto (fun t : ℝ ↦ (sM2 / sB) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hs2_pos hsB_pos) ((div_lt_one hsB_pos).mpr hs2B)
  have hd : Tendsto (fun t : ℝ ↦ 1 + (sM1 / sB) ^ (1 / (1 - t)) +
      (sM2 / sB) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hr1).add hr2
  have hparam : Tendsto (fun t : ℝ ↦
      let r₁ := (sM1 / sB) ^ (1 / (1 - t))
      let r₂ := (sM2 / sB) ^ (1 / (1 - t))
      let d := 1 + r₁ + r₂
      ![r₁ / d, r₂ / d, 1 / d]) (𝓝[<] 1) (𝓝 eqE3) := by
    rw [tendsto_pi_nhds]; intro j; fin_cases j
    · simpa [eqE3_def] using tendsto_div_of_tendsto hr1 hd one_ne_zero
    · simpa [eqE3_def] using tendsto_div_of_tendsto hr2 hd one_ne_zero
    · simpa [eqE3_def] using tendsto_div_of_tendsto (tendsto_const_nhds (x :=
      (1 : ℝ))) hd one_ne_zero
  have heq : (fun i ↦ eqE7 (p i)) = fun i ↦
      let t := (p i).alpha - (p i).beta
      let r₁ := (sM1 / sB) ^ (1 / (1 - t))
      let r₂ := (sM2 / sB) ^ (1 / (1 - t))
      let d := 1 + r₁ + r₂
      ![r₁ / d, r₂ / d, 1 / d] := by
    ext i j; simp only [eqE7_def, hs1, hs2, hsB, deltaExp_eq_one_div]
  rw [heq]; exact hparam.comp htend

/-- When a family of parameter records `p : ι → ModelParams` fixes $s_{M_2}, s_B$ with
$s_B > s_{M_2}$ and satisfies $(p\, i).\alpha - (p\, i).\beta \to 1^-$ along `l`, the boundary
equilibrium `eqE6 (p i)` converges to `eqE3 = (0, 0, 1)`. -/
theorem tendsto_eqE6_eqE3 {ι : Type*} {l : Filter ι} (p : ι → ModelParams)
    (sM2 sB : ℝ) (hs2 : ∀ i, (p i).sM2 = sM2) (hsB : ∀ i, (p i).sB = sB)
    (hs2B : sM2 < sB)
    (htend : Tendsto (fun i ↦ (p i).alpha - (p i).beta) l (𝓝[<] 1)) :
    Tendsto (fun i ↦ eqE6 (p i)) l (𝓝 eqE3) := by
  by_cases hbot : l = ⊥
  · simp [hbot]
  have hnb : l.NeBot := Filter.neBot_iff.mpr hbot
  obtain ⟨i₀⟩ := @Filter.nonempty_of_neBot _ l hnb
  have hs2_pos : 0 < sM2 := hs2 i₀ ▸ (p i₀).sM2_pos
  have hsB_pos : 0 < sB := hs2_pos.trans hs2B
  have hr2 : Tendsto (fun t : ℝ ↦ (sM2 / sB) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hs2_pos hsB_pos) ((div_lt_one hsB_pos).mpr hs2B)
  have hd : Tendsto (fun t : ℝ ↦ 1 + (sM2 / sB) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hr2
  have hparam : Tendsto (fun t : ℝ ↦
      let r₂ := (sM2 / sB) ^ (1 / (1 - t))
      ![0, r₂ / (1 + r₂), 1 / (1 + r₂)]) (𝓝[<] 1) (𝓝 eqE3) := by
    rw [tendsto_pi_nhds]; intro j; fin_cases j
    · simp [eqE3_def]
    · simpa [eqE3_def] using tendsto_div_of_tendsto hr2 hd one_ne_zero
    · simpa [eqE3_def] using tendsto_div_of_tendsto (tendsto_const_nhds (x :=
      (1 : ℝ))) hd one_ne_zero
  have heq : (fun i ↦ eqE6 (p i)) = fun i ↦
      let t := (p i).alpha - (p i).beta
      let r₂ := (sM2 / sB) ^ (1 / (1 - t))
      ![0, r₂ / (1 + r₂), 1 / (1 + r₂)] := by
    ext i j; simp only [eqE6_def, hs2, hsB, deltaExp_eq_one_div]
  rw [heq]; exact hparam.comp htend

/-- When a family of parameter records `p : ι → ModelParams` fixes $s_{M_1}, s_{M_2}, s_B$ with
$s_{M_1} < s_{M_2}$ and $s_B < s_{M_2}$ and satisfies $(p\, i).\alpha - (p\, i).\beta \to 1^-$
along `l`, the interior equilibrium `eqE7 (p i)` converges to `eqE2 = (0, 1, 0) = eqE4 0`,
so the bilingual group disappears while $M_2$ captures the entire population. -/
theorem tendsto_eqE7_eqE2 {ι : Type*} {l : Filter ι} (p : ι → ModelParams)
    (sM1 sM2 sB : ℝ) (hs1 : ∀ i, (p i).sM1 = sM1) (hs2 : ∀ i, (p i).sM2 = sM2)
    (hsB : ∀ i, (p i).sB = sB) (hs12 : sM1 < sM2) (hsB2 : sB < sM2)
    (htend : Tendsto (fun i ↦ (p i).alpha - (p i).beta) l (𝓝[<] 1)) :
    Tendsto (fun i ↦ eqE7 (p i)) l (𝓝 eqE2) := by
  by_cases hbot : l = ⊥
  · simp [hbot]
  have hnb : l.NeBot := Filter.neBot_iff.mpr hbot
  obtain ⟨i₀⟩ := @Filter.nonempty_of_neBot _ l hnb
  have hs1_pos : 0 < sM1 := hs1 i₀ ▸ (p i₀).sM1_pos
  have hsB_pos : 0 < sB := hsB i₀ ▸ (p i₀).sB_pos
  have hs2_pos : 0 < sM2 := hsB_pos.trans hsB2
  have hB2 : Tendsto (fun t : ℝ ↦ (sB / sM2) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hsB_pos hs2_pos) ((div_lt_one hs2_pos).mpr hsB2)
  have h12 : Tendsto (fun t : ℝ ↦ (sM1 / sM2) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hs1_pos hs2_pos) ((div_lt_one hs2_pos).mpr hs12)
  have hden : Tendsto (fun t : ℝ ↦ (sB / sM2) ^ (1 / (1 - t)) +
      (sM1 / sM2) ^ (1 / (1 - t)) + 1) (𝓝[<] 1) (𝓝 1) := by
    simpa using (hB2.add h12).add tendsto_const_nhds
  let e7 : ℝ → Fin 3 → ℝ := fun t ↦
    let r₁ := (sM1 / sB) ^ (1 / (1 - t))
    let r₂ := (sM2 / sB) ^ (1 / (1 - t))
    let d := 1 + r₁ + r₂
    ![r₁ / d, r₂ / d, 1 / d]
  have heq_lt : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      e7 t = fun i : Fin 3 ↦
        let den := (sB / sM2) ^ (1 / (1 - t)) + (sM1 / sM2) ^ (1 / (1 - t)) + 1
        match i with
        | 0 => (sM1 / sM2) ^ (1 / (1 - t)) / den
        | 1 => 1 / den
        | 2 => (sB / sM2) ^ (1 / (1 - t)) / den := by
    refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
    set δ := 1 / (1 - t)
    set r₁ := (sM1 / sB) ^ δ
    set r₂ := (sM2 / sB) ^ δ
    have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hs2_pos hsB_pos) _
    have hd_pos : 0 < 1 + r₁ + r₂ := by
      have : 0 < r₁ := Real.rpow_pos_of_pos (div_pos hs1_pos hsB_pos) _; positivity
    ext j; fin_cases j
    · change r₁ / (1 + r₁ + r₂) = (sM1 / sM2) ^ δ / ((sB / sM2) ^ δ + (sM1 / sM2) ^ δ + 1)
      rw [inv_rpow_div hsB_pos hs2_pos, div_rpow_div hs1_pos hsB_pos hs2_pos]
      field_simp [hd_pos.ne', hr₂_pos.ne']; ring
    · change r₂ / (1 + r₁ + r₂) = 1 / ((sB / sM2) ^ δ + (sM1 / sM2) ^ δ + 1)
      rw [inv_rpow_div hsB_pos hs2_pos, div_rpow_div hs1_pos hsB_pos hs2_pos]
      field_simp [hd_pos.ne', hr₂_pos.ne']; ring
    · change 1 / (1 + r₁ + r₂) = (sB / sM2) ^ δ / ((sB / sM2) ^ δ + (sM1 / sM2) ^ δ + 1)
      rw [inv_rpow_div hsB_pos hs2_pos, div_rpow_div hs1_pos hsB_pos hs2_pos]
      field_simp [hd_pos.ne', hr₂_pos.ne']; ring
  have hparam : Tendsto e7 (𝓝[<] 1) (𝓝 eqE2) := by
    rw [tendsto_congr' heq_lt, tendsto_pi_nhds]; intro j; fin_cases j
    · simpa [eqE2_def] using tendsto_div_of_tendsto h12 hden one_ne_zero
    · simpa [eqE2_def] using tendsto_div_of_tendsto (tendsto_const_nhds (x :=
      (1 : ℝ))) hden one_ne_zero
    · simpa [eqE2_def] using tendsto_div_of_tendsto hB2 hden one_ne_zero
  have heq : (fun i ↦ eqE7 (p i)) = fun i ↦ e7 ((p i).alpha - (p i).beta) := by
    ext i j; simp only [e7, eqE7_def, hs1, hs2, hsB, deltaExp_eq_one_div]
  rw [heq]; exact hparam.comp htend

/-- Symmetric counterpart to `tendsto_eqE7_eqE2` (`LD_preprint.tex`, line 348,
"$s_{M_1} > s_{M_2}$ or vice versa"): when $s_{M_2} < s_{M_1}$ and $s_B < s_{M_1}$ and
$(p\, i).\alpha - (p\, i).\beta \to 1^-$ along `l`, the interior equilibrium `eqE7 (p i)`
converges to `eqE1 = (1, 0, 0)`. -/
theorem tendsto_eqE7_eqE1 {ι : Type*} {l : Filter ι} (p : ι → ModelParams)
    (sM1 sM2 sB : ℝ) (hs1 : ∀ i, (p i).sM1 = sM1) (hs2 : ∀ i, (p i).sM2 = sM2)
    (hsB : ∀ i, (p i).sB = sB) (hs21 : sM2 < sM1) (hsB1 : sB < sM1)
    (htend : Tendsto (fun i ↦ (p i).alpha - (p i).beta) l (𝓝[<] 1)) :
    Tendsto (fun i ↦ eqE7 (p i)) l (𝓝 eqE1) := by
  by_cases hbot : l = ⊥
  · simp [hbot]
  have hnb : l.NeBot := Filter.neBot_iff.mpr hbot
  obtain ⟨i₀⟩ := @Filter.nonempty_of_neBot _ l hnb
  have hs2_pos : 0 < sM2 := hs2 i₀ ▸ (p i₀).sM2_pos
  have hsB_pos : 0 < sB := hsB i₀ ▸ (p i₀).sB_pos
  have hs1_pos : 0 < sM1 := hsB_pos.trans hsB1
  have hB1 : Tendsto (fun t : ℝ ↦ (sB / sM1) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hsB_pos hs1_pos) ((div_lt_one hs1_pos).mpr hsB1)
  have h21 : Tendsto (fun t : ℝ ↦ (sM2 / sM1) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hs2_pos hs1_pos) ((div_lt_one hs1_pos).mpr hs21)
  have hden : Tendsto (fun t : ℝ ↦ (sB / sM1) ^ (1 / (1 - t)) + 1 +
      (sM2 / sM1) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 1) := by
    simpa using (hB1.add tendsto_const_nhds).add h21
  let e7 : ℝ → Fin 3 → ℝ := fun t ↦
    let r₁ := (sM1 / sB) ^ (1 / (1 - t))
    let r₂ := (sM2 / sB) ^ (1 / (1 - t))
    let d := 1 + r₁ + r₂
    ![r₁ / d, r₂ / d, 1 / d]
  have heq_lt : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      e7 t = fun i : Fin 3 ↦
        let den := (sB / sM1) ^ (1 / (1 - t)) + 1 + (sM2 / sM1) ^ (1 / (1 - t))
        match i with
        | 0 => 1 / den
        | 1 => (sM2 / sM1) ^ (1 / (1 - t)) / den
        | 2 => (sB / sM1) ^ (1 / (1 - t)) / den := by
    refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
    set δ := 1 / (1 - t)
    set r₁ := (sM1 / sB) ^ δ
    set r₂ := (sM2 / sB) ^ δ
    have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos hs1_pos hsB_pos) _
    have hd_pos : 0 < 1 + r₁ + r₂ := by
      have : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hs2_pos hsB_pos) _; positivity
    ext j; fin_cases j
    · change r₁ / (1 + r₁ + r₂) = 1 / ((sB / sM1) ^ δ + 1 + (sM2 / sM1) ^ δ)
      rw [inv_rpow_div hsB_pos hs1_pos, div_rpow_div hs2_pos hsB_pos hs1_pos]
      field_simp [hd_pos.ne', hr₁_pos.ne']; ring
    · change r₂ / (1 + r₁ + r₂) = (sM2 / sM1) ^ δ / ((sB / sM1) ^ δ + 1 + (sM2 / sM1) ^ δ)
      rw [inv_rpow_div hsB_pos hs1_pos, div_rpow_div hs2_pos hsB_pos hs1_pos]
      field_simp [hd_pos.ne', hr₁_pos.ne']; ring
    · change 1 / (1 + r₁ + r₂) = (sB / sM1) ^ δ / ((sB / sM1) ^ δ + 1 + (sM2 / sM1) ^ δ)
      rw [inv_rpow_div hsB_pos hs1_pos, div_rpow_div hs2_pos hsB_pos hs1_pos]
      field_simp [hd_pos.ne', hr₁_pos.ne']; ring
  have hparam : Tendsto e7 (𝓝[<] 1) (𝓝 eqE1) := by
    rw [tendsto_congr' heq_lt, tendsto_pi_nhds]; intro j; fin_cases j
    · simpa [eqE1_def] using tendsto_div_of_tendsto (tendsto_const_nhds (x :=
      (1 : ℝ))) hden one_ne_zero
    · simpa [eqE1_def] using tendsto_div_of_tendsto h21 hden one_ne_zero
    · simpa [eqE1_def] using tendsto_div_of_tendsto hB1 hden one_ne_zero
  have heq : (fun i ↦ eqE7 (p i)) = fun i ↦ e7 ((p i).alpha - (p i).beta) := by
    ext i j; simp only [e7, eqE7_def, hs1, hs2, hsB, deltaExp_eq_one_div]
  rw [heq]; exact hparam.comp htend

/-- Complementary limit to `tendsto_eqE6_eqE3`: when $s_B < s_{M_2}$ and
$(p\, i).\alpha - (p\, i).\beta \to 1^-$ along `l`, the boundary equilibrium `eqE6 (p i)`
converges to `eqE2 = (0, 1, 0)`. -/
theorem tendsto_eqE6_eqE2 {ι : Type*} {l : Filter ι} (p : ι → ModelParams)
    (sM2 sB : ℝ) (hs2 : ∀ i, (p i).sM2 = sM2) (hsB : ∀ i, (p i).sB = sB)
    (hsB2 : sB < sM2)
    (htend : Tendsto (fun i ↦ (p i).alpha - (p i).beta) l (𝓝[<] 1)) :
    Tendsto (fun i ↦ eqE6 (p i)) l (𝓝 eqE2) := by
  by_cases hbot : l = ⊥
  · simp [hbot]
  have hnb : l.NeBot := Filter.neBot_iff.mpr hbot
  obtain ⟨i₀⟩ := @Filter.nonempty_of_neBot _ l hnb
  have hsB_pos : 0 < sB := hsB i₀ ▸ (p i₀).sB_pos
  have hs2_pos : 0 < sM2 := hsB_pos.trans hsB2
  have hB2 : Tendsto (fun t : ℝ ↦ (sB / sM2) ^ (1 / (1 - t))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_rpow_zero_of_lt_one (div_pos hsB_pos hs2_pos) ((div_lt_one hs2_pos).mpr hsB2)
  have hden : Tendsto (fun t : ℝ ↦ (sB / sM2) ^ (1 / (1 - t)) + 1) (𝓝[<] 1) (𝓝 1) := by
    simpa using hB2.add tendsto_const_nhds
  let e6 : ℝ → Fin 3 → ℝ := fun t ↦
    let r₂ := (sM2 / sB) ^ (1 / (1 - t))
    ![0, r₂ / (1 + r₂), 1 / (1 + r₂)]
  have heq_lt : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      e6 t = fun i : Fin 3 ↦
        let den := (sB / sM2) ^ (1 / (1 - t)) + 1
        match i with
        | 0 => 0
        | 1 => 1 / den
        | 2 => (sB / sM2) ^ (1 / (1 - t)) / den := by
    refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
    set δ := 1 / (1 - t)
    set r₂ := (sM2 / sB) ^ δ
    have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos hs2_pos hsB_pos) _
    have hd_pos : 0 < 1 + r₂ := by positivity
    ext j; fin_cases j
    · rfl
    · change r₂ / (1 + r₂) = 1 / ((sB / sM2) ^ δ + 1)
      rw [inv_rpow_div hsB_pos hs2_pos]; field_simp [hd_pos.ne', hr₂_pos.ne']; ring
    · change 1 / (1 + r₂) = (sB / sM2) ^ δ / ((sB / sM2) ^ δ + 1)
      rw [inv_rpow_div hsB_pos hs2_pos]; field_simp [hd_pos.ne', hr₂_pos.ne']; ring
  have hparam : Tendsto e6 (𝓝[<] 1) (𝓝 eqE2) := by
    rw [tendsto_congr' heq_lt, tendsto_pi_nhds]; intro j; fin_cases j
    · simp [eqE2_def]
    · simpa [eqE2_def] using tendsto_div_of_tendsto (tendsto_const_nhds (x :=
      (1 : ℝ))) hden one_ne_zero
    · simpa [eqE2_def] using tendsto_div_of_tendsto hB2 hden one_ne_zero
  have heq : (fun i ↦ eqE6 (p i)) = fun i ↦ e6 ((p i).alpha - (p i).beta) := by
    ext i j; simp only [e6, eqE6_def, hs2, hsB, deltaExp_eq_one_div]
  rw [heq]; exact hparam.comp htend

/-- Counterexample showing that $s_B > s_{M_1}$ alone is insufficient for
$\lim_{\alpha - \beta \to 1^-} E_7 = E_3$: on the simulation parameters $s_{M_1} = 0.3,
s_{M_2} = 0.7$ with $s_B = 0.5 > s_{M_1}$ and $\beta = 1.1$, $\alpha = \beta + t$, the interior
equilibrium `eqE7 (p t)` converges to `eqE2 = (0, 1, 0) ≠ eqE3 = (0, 0, 1)` as $t \to 1^-$. -/
theorem appendix2_4_counterexample :
    let p : ℝ → ModelParams := fun t ↦
      simulationParams (1 / 2) (max 1 (11 / 10 + t)) (11 / 10)
        (by norm_num) (by norm_num) (le_max_left _ _) (by norm_num)
    Tendsto (fun t ↦ eqE7 (p t)) (𝓝[<] 1) (𝓝 eqE2) ∧ eqE2 ≠ eqE3 := by
  intro p
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), (p t).alpha - (p t).beta = t := by
    have hmem : Ioo (-1 / 10 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi (-1 / 10), Ioi_mem_nhds (by norm_num), fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2⟩⟩
    filter_upwards [hmem] with t ht
    have hge : (1 : ℝ) ≤ 11 / 10 + t := by linarith [ht.1]
    dsimp only [p]
    rw [simulationParams_alpha, simulationParams_beta, max_eq_right hge]
    ring
  have htend : Tendsto (fun t : ℝ ↦ (p t).alpha - (p t).beta) (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_id.congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨tendsto_eqE7_eqE2 p (3 / 10) (7 / 10) (1 / 2)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num) (by norm_num) htend, ?_⟩
  intro h
  have := congrFun h 1
  simp only [eqE2_one, eqE3_one] at this
  norm_num at this

end LimitingEquilibria

end Papers.arxiv_2306_09041
