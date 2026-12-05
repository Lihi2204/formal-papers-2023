module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.OperatorDefs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.FourierParseval
public import Papers.arxiv_2304_02090.CharacteristicRep
public import Papers.arxiv_2304_02090.CanonicalProduct
public import Papers.arxiv_2304_02090.OperatorMultiplicity
public import Papers.arxiv_2304_02090.HadamardFactorization
public import Papers.arxiv_2304_02090.KernelStability
public import Papers.arxiv_2304_02090.SpectralRoots

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FinCases
import Papers.arxiv_2304_02090.FourierSystem

/-!
# Uniform Stability of Recovering Sturm–Liouville Operators with Frozen Argument

Main uniform stability theorems (Theorem 1 and Theorem 2), Inverse Problem 1 uniqueness
corollaries, and concrete isospectral non-vacuity / sharpness witnesses in Lean with standard Lean
axioms for Maria Kuznetsova, *Uniform stability of recovering the Sturm-Liouville operators with
frozen argument* (`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Three-ball Schwarz `dslope` estimate (`\eqref{hat Delta}`–`\eqref{g}`)**:
  `Papers.arxiv_2304_02090.norm_sub_apply_le_of_dslope_balls`.
* **Main uniform stability theorems**:
  `Papers.arxiv_2304_02090.theorem1_uniform_stability`,
  `Papers.arxiv_2304_02090.theorem2_dirichlet_eigenvalue_stability`.
* **Inverse Problem 1 uniqueness and sharpness witnesses**:
  `Papers.arxiv_2304_02090.unique_recovery_of_same_active_roots`,
  `Papers.arxiv_2304_02090.unique_recovery_of_same_algebraicMultiplicity`,
  `Papers.arxiv_2304_02090.sinTwoPotential`,
  `Papers.arxiv_2304_02090.isospectral_sin_two_potential_pi_div_two`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - **Theorem 1**, `\eqref{bounded}`–`\eqref{result}` (`lines 111–123`, proof in Section 3,
    `lines 199–265`): `theorem1_uniform_stability`.
  - **Theorem 2**, `\eqref{lambda stab}` (`lines 270–284`):
    `theorem2_dirichlet_eigenvalue_stability`.
  - **Inverse problem 1** uniqueness & necessity of $\{\xi_n\}_{n \in \Omega}$ (`lines 92–97`):
    `unique_recovery_of_same_active_roots`, `unique_recovery_of_same_algebraicMultiplicity`,
    `sinTwoPotential`, `isospectral_sin_two_potential_pi_div_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Master three-ball Schwarz `dslope` estimate (`\eqref{hat Delta}`–`\eqref{g}`) -/

private lemma entire_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) (c : ℂ) :
    Differentiable ℂ (dslope F c) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ c))).mpr
    hF.differentiableOn

/-- Master three-ball Schwarz `dslope` estimate formalizing `\eqref{hat Delta}`–`\eqref{g}`
(`main.tex:220–261`) simultaneously for Theorem 1 and Theorem 2. -/
theorem norm_sub_apply_le_of_dslope_balls {F₁ F₂ : ℂ → ℂ}
    (hF₁ : Differentiable ℂ F₁) (hF₂ : Differentiable ℂ F₂)
    {u v w : ℂ} {s B₁ B₂ D : ℝ} (hs : 0 < s) (hB₁ : 0 ≤ B₁)
    (hu0 : F₁ u = 0) (hv0 : F₂ v = 0) (huw : ‖u - w‖ ≤ s) (hvw : ‖v - w‖ ≤ s)
    (hbounds : ∀ z ∈ ball w (6 * s), ‖F₁ z‖ ≤ B₁ ∧ ‖F₂ z‖ ≤ B₂ ∧ ‖F₁ z - F₂ z‖ ≤ D) :
    ‖F₁ w - F₂ w‖ ≤ ((B₁ + 4 * B₂) / (8 * s)) * ‖u - v‖ + (D / (2 * s)) * ‖u - w‖ := by
  have huv : ‖v - u‖ ≤ 2 * s := by
    have hid : v - u = (v - w) - (u - w) := by ring
    rw [hid]; exact (norm_sub_le _ _).trans (by linarith)
  have hsub_vu : ball v (2 * s) ⊆ ball u (4 * s) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hid : z - u = (z - v) + (v - u) := by ring
    rw [hid]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hsub_uw : ball u (4 * s) ⊆ ball w (6 * s) := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hid : z - w = (z - u) + (u - w) := by ring
    rw [hid]; exact (norm_add_le _ _).trans_lt (by linarith)
  have hw_in_v : w ∈ ball v (2 * s) := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
  let f₁ : ℂ → ℂ := dslope F₁ u
  let f₂ : ℂ → ℂ := dslope F₂ v
  have hf₁_diff : Differentiable ℂ f₁ := entire_dslope hF₁ u
  have hf₂_diff : Differentiable ℂ f₂ := entire_dslope hF₂ v
  have hF₁_eq : ∀ z : ℂ, F₁ z = (z - u) * f₁ z := fun z ↦ by
    have h := sub_smul_dslope F₁ u z
    rw [hu0, sub_zero, smul_eq_mul] at h; exact h.symm
  have hF₂_eq : ∀ z : ℂ, F₂ z = (z - v) * f₂ z := fun z ↦ by
    have h := sub_smul_dslope F₂ v z
    rw [hv0, sub_zero, smul_eq_mul] at h; exact h.symm
  have hf₂_bd : ‖f₂ w‖ ≤ B₂ / (2 * s) := by
    refine Complex.norm_dslope_le_div_of_mapsTo_ball hF₂.differentiableOn
      (fun z hz ↦ ?_) hw_in_v
    rw [mem_closedBall, dist_eq_norm, hv0, sub_zero]
    exact (hbounds z (hsub_uw (hsub_vu hz))).2.1
  have hf₁_bd : ∀ z ∈ ball u (4 * s), ‖f₁ z‖ ≤ B₁ / (4 * s) := fun z hz ↦ by
    refine Complex.norm_dslope_le_div_of_mapsTo_ball hF₁.differentiableOn
      (fun ζ hζ ↦ ?_) hz
    rw [mem_closedBall, dist_eq_norm, hu0, sub_zero]
    exact (hbounds ζ (hsub_uw hζ)).1
  let G : ℂ → ℂ := fun z ↦ (F₁ z - F₂ z) + (u - v) * f₁ z
  have hG_diff : Differentiable ℂ G := (hF₁.sub hF₂).add (hf₁_diff.const_mul _)
  have hG_alt : ∀ z : ℂ, G z = (z - v) * f₁ z - F₂ z := fun z ↦ by
    dsimp [G]; rw [hF₁_eq z]; ring
  have hGv0 : G v = 0 := by rw [hG_alt v, sub_self, zero_mul, hv0, sub_self]
  have hdG_ne : ∀ z : ℂ, z ≠ v → dslope G v z = f₁ z - f₂ z := fun z hne ↦ by
    rw [dslope_of_ne G hne, show f₂ z = dslope F₂ v z from rfl, dslope_of_ne F₂ hne,
      slope_def_module, slope_def_module, hGv0, hv0, sub_zero, sub_zero, hG_alt z,
      smul_eq_mul, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hne]
  have hdG_w : dslope G v w = f₁ w - f₂ w := by
    by_cases hwv : w = v
    · subst hwv
      let seq : ℕ → ℂ := fun k ↦ w + (((k + 1 : ℕ) : ℝ) : ℂ)⁻¹
      have hseq_ne : ∀ k : ℕ, seq k ≠ w := fun k h ↦ by
        have h0 : (((k + 1 : ℕ) : ℝ) : ℂ)⁻¹ = 0 := by
          simpa [seq] using congrArg (fun z ↦ z - w) h
        exact (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)) h0
      have ht_r : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have ht_seq : Tendsto seq atTop (𝓝 w) := by
        simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp ht_r)
      exact tendsto_nhds_unique
        (((entire_dslope hG_diff w).continuous.tendsto w).comp ht_seq)
        ((((hf₁_diff.sub hf₂_diff).continuous.tendsto w).comp ht_seq).congr
          fun k ↦ (hdG_ne (seq k) (hseq_ne k)).symm)
    · exact hdG_ne w hwv
  have hdG_bd : ‖f₁ w - f₂ w‖ ≤ (D + (B₁ / (4 * s)) * ‖u - v‖) / (2 * s) := by
    rw [← hdG_w]
    refine Complex.norm_dslope_le_div_of_mapsTo_ball hG_diff.differentiableOn
      (fun z hz ↦ ?_) hw_in_v
    rw [mem_closedBall, dist_eq_norm, hGv0, sub_zero]
    dsimp [G]
    have h1 := (hbounds z (hsub_uw (hsub_vu hz))).2.2
    have h2 := hf₁_bd z (hsub_vu hz)
    calc ‖F₁ z - F₂ z + (u - v) * f₁ z‖
        ≤ ‖F₁ z - F₂ z‖ + ‖u - v‖ * ‖f₁ z‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ D + ‖u - v‖ * (B₁ / (4 * s)) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = D + (B₁ / (4 * s)) * ‖u - v‖ := by ring
  have hsplit : F₁ w - F₂ w = -(u - v) * f₂ w + (w - u) * (f₁ w - f₂ w) := by
    rw [hF₁_eq w, hF₂_eq w]; ring
  have hterm2 : ‖w - u‖ * ((D + (B₁ / (4 * s)) * ‖u - v‖) / (2 * s)) ≤
      (D / (2 * s)) * ‖u - w‖ + (B₁ / (8 * s)) * ‖u - v‖ := by
    rw [norm_sub_rev]
    have h1 : ‖u - w‖ * ((B₁ / (4 * s)) * ‖u - v‖ / (2 * s)) ≤
        s * ((B₁ / (4 * s)) * ‖u - v‖ / (2 * s)) :=
      mul_le_mul_of_nonneg_right huw (by positivity)
    have h2 : s * ((B₁ / (4 * s)) * ‖u - v‖ / (2 * s)) = (B₁ / (8 * s)) * ‖u - v‖ := by
      field_simp [hs.ne']; ring
    have h3 : ‖u - w‖ * ((D + (B₁ / (4 * s)) * ‖u - v‖) / (2 * s)) =
        (D / (2 * s)) * ‖u - w‖ + ‖u - w‖ * ((B₁ / (4 * s)) * ‖u - v‖ / (2 * s)) := by ring
    linarith
  calc ‖F₁ w - F₂ w‖
      ≤ ‖-(u - v) * f₂ w‖ + ‖(w - u) * (f₁ w - f₂ w)‖ := hsplit ▸ norm_add_le _ _
    _ = ‖u - v‖ * ‖f₂ w‖ + ‖w - u‖ * ‖f₁ w - f₂ w‖ := by
        rw [norm_mul, norm_neg, norm_mul]
    _ ≤ ‖u - v‖ * (B₂ / (2 * s)) +
          ‖w - u‖ * ((D + (B₁ / (4 * s)) * ‖u - v‖) / (2 * s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hf₂_bd (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hdG_bd (norm_nonneg _))
    _ ≤ ‖u - v‖ * (B₂ / (2 * s)) +
          ((D / (2 * s)) * ‖u - w‖ + (B₁ / (8 * s)) * ‖u - v‖) := by
        gcongr
    _ = ((B₁ + 4 * B₂) / (8 * s)) * ‖u - v‖ + (D / (2 * s)) * ‖u - w‖ := by ring

/-! ### 2. Theorem 1 and Theorem 2: Uniform Lipschitz Stability -/

private lemma lemma2_charFunFromW_bound_uniform {M : ℝ} (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ (α β : Fin 2) (W : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) →
      ‖W‖ ≤ M →
      ∀ (n : ℕ+) (ρ : ℂ), ‖ρ - (asympNode α β n : ℂ)‖ ≤ M →
        ‖charFunFromW α β W (ρ ^ 2)‖ ≤
          C * (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) := by
  obtain ⟨c00, hc00_pos, hc00⟩ := lemma2_charFunFromW_bound hM 0 0
  obtain ⟨c01, _, hc01⟩ := lemma2_charFunFromW_bound hM 0 1
  obtain ⟨c10, _, hc10⟩ := lemma2_charFunFromW_bound hM 1 0
  obtain ⟨c11, _, hc11⟩ := lemma2_charFunFromW_bound hM 1 1
  let C : ℝ := max (max c00 c01) (max c10 c11)
  have hC_pos : 0 < C := lt_of_lt_of_le hc00_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun α β W hW0 hWM n ρ hρ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  have hzpow_nn : 0 ≤ (((n : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) :=
    zpow_nonneg hn_pos.le _
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · exact (hc00 W hW0 hWM n ρ hρ).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hzpow_nn)
  · exact (hc01 W hW0 hWM n ρ hρ).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hzpow_nn)
  · exact (hc10 W hW0 hWM n ρ hρ).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hzpow_nn)
  · exact (hc11 W hW0 hWM n ρ hρ).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hzpow_nn)

private lemma exists_charFunFromW_sub_bound_uniform (M : ℝ) :
    ∃ C > (0 : ℝ), ∀ (α β : Fin 2) (W₁ W₂ : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₁ : ℝ → ℂ) t = 0) →
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W₂ : ℝ → ℂ) t = 0) →
      ∀ (n : ℕ+) (ρ : ℂ), ‖ρ - (asympNode α β n : ℂ)‖ ≤ M →
        ‖charFunFromW α β W₁ (ρ ^ 2) - charFunFromW α β W₂ (ρ ^ 2)‖ ≤
          C / (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * ‖W₁ - W₂‖ := by
  obtain ⟨c00, hc00_pos, hc00⟩ := exists_charFunFromW_sub_bound M 0 0
  obtain ⟨c01, _, hc01⟩ := exists_charFunFromW_sub_bound M 0 1
  obtain ⟨c10, _, hc10⟩ := exists_charFunFromW_sub_bound M 1 0
  obtain ⟨c11, _, hc11⟩ := exists_charFunFromW_sub_bound M 1 1
  let C : ℝ := max (max c00 c01) (max c10 c11)
  have hC_pos : 0 < C := lt_of_lt_of_le hc00_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun α β W₁ W₂ hW₁ hW₂ n ρ hρ ↦ ?_⟩
  have hden_pos : (0 : ℝ) < (((n : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) := by positivity
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · exact (hc00 W₁ W₂ hW₁ hW₂ n ρ hρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hden_pos.le)
      (norm_nonneg _))
  · exact (hc01 W₁ W₂ hW₁ hW₂ n ρ hρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hden_pos.le)
      (norm_nonneg _))
  · exact (hc10 W₁ W₂ hW₁ hW₂ n ρ hρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hden_pos.le)
      (norm_nonneg _))
  · exact (hc11 W₁ W₂ hW₁ hW₂ n ρ hρ).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hden_pos.le)
      (norm_nonneg _))

private lemma charFun_root_eq_zero {q : PotentialL2} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    {α β : Fin 2} {ρ : ℕ+ → ℂ} (hρ : IsSpectralRootSeq q a α β ρ) (n : ℕ+) :
    charFun q a α β ((ρ n) ^ 2) = 0 := by
  obtain ⟨hmult, _⟩ := isSpectralRootSeq_iff.mp hρ
  obtain ⟨hfin, hncard⟩ := hmult ((ρ n) ^ 2)
  rw [algebraicMultiplicity_eq_analyticOrderNatAt q ha α β] at hncard
  have hpos : 0 < {k : ℕ+ | (ρ k) ^ 2 = (ρ n) ^ 2}.ncard :=
    Set.ncard_pos hfin |>.mpr ⟨n, rfl⟩
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)

/-- **Theorem 1** (`\eqref{bounded}`–`\eqref{result}`, `main.tex:111–123`): for every $r > 0$,
there exists a constant $C_r > 0$ depending **only on $r$** such that for all $a \in [0, \pi]$,
all boundary orders $\alpha, \beta \in \{0, 1\}$, and all potentials $q_1, q_2 \in L_2(0, \pi)$
whose spectral root sequences $\rho_1, \rho_2$ satisfy `\eqref{bounded}`,
$$\|q_1 - q_2\|_{L_2(0, \pi)} \le C_r \Xi +
  \sqrt{\frac{2}{\pi}}\,\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \Omega}\|_{\ell_2}, \quad
  \Xi := \|\{n(\rho_{1,n} - \rho_{2,n})\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}.$$ -/
theorem theorem1_uniform_stability {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} (_ : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2)
      (q₁ q₂ : PotentialL2) (ρ₁ ρ₂ : ℕ+ → ℂ),
      IsSpectralRootSeq q₁ a α β ρ₁ →
      IsSpectralRootSeq q₂ a α β ρ₂ →
      weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))) ≤ r →
      weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
        ((n.1 : ℕ) : ℂ) * (ρ₂ n.1 - (asympNode α β n.1 : ℂ))) ≤ r →
      ‖q₁ - q₂‖ ≤
        C * weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
          ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)) +
        Real.sqrt (2 / Real.pi) *
          ell2SeqNorm (fun n : zeroTriggerSet a α β ↦
            potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := lemma1_kernelW_stability hr
  let M : ℝ := max C₁ (6 * r)
  have hM_pos : 0 < M := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := lemma2_charFunFromW_bound_uniform hM_pos
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_charFunFromW_sub_bound_uniform M
  let K : ℝ := 5 * C₂ / (8 * r) + C₃ * C₁ / 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let C : ℝ := Real.sqrt (2 / Real.pi) * K
  refine ⟨C, by dsimp [C]; positivity, fun {a} ha α β q₁ q₂ ρ₁ ρ₂ hρ₁ hρ₂ hb₁ hb₂ ↦ ?_⟩
  have hb₁_full := hρ₁.ell2SeqNorm_le_weightedSpecNorm.trans hb₁
  have hb₂_full := hρ₂.ell2SeqNorm_le_weightedSpecNorm.trans hb₂
  obtain ⟨hW₁_bd, hW₂_bd, hW_diff⟩ := hC₁ ha α β q₁ q₂ ρ₁ ρ₂ hρ₁ hρ₂ hb₁_full hb₂_full
  set Ξ : ℝ := weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
    ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1))
  have hΞ_nn : 0 ≤ Ξ := weightedSpecNorm_nonneg _ _ _ _
  have hW_diff_Ξ : ‖kernelW q₁ a α β - kernelW q₂ a α β‖ ≤ C₁ * Ξ :=
    hW_diff.trans (mul_le_mul_of_nonneg_left (hρ₁.ell2SeqNorm_diff_le_weightedSpecNorm hρ₂)
      hC₁_pos.le)
  have hW₁_M : ‖kernelW q₁ a α β‖ ≤ M := hW₁_bd.trans (le_max_left _ _)
  have hW₂_M : ‖kernelW q₂ a α β‖ ≤ M := hW₂_bd.trans (le_max_left _ _)
  have hW₁0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (kernelW q₁ a α β : ℝ → ℂ) t = 0 :=
    fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₁
  have hW₂0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (kernelW q₂ a α β : ℝ → ℂ) t = 0 :=
    fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q₂
  let w_diff : activeSpecSet a α β → ℂ :=
    weightedSpecSeq a α β (fun n ↦ ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1))
  let w_shift : activeSpecSet a α β → ℂ :=
    weightedSpecSeq a α β (fun n ↦ ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ)))
  have hw_diff_mem : Memℓp w_diff 2 := hρ₁.memℓp_weighted_diff hρ₂
  have hw_shift_mem : Memℓp w_shift 2 := hρ₁.memℓp_weighted
  set c₁ : ℝ := 5 * C₂ / (8 * r)
  set c₂ : ℝ := (C₃ * C₁ / (2 * r)) * Ξ
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (by positivity) hΞ_nn
  let maj : activeSpecSet a α β → ℂ := fun n ↦
    ((c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖ : ℝ) : ℂ)
  have hmaj_eq : maj =
      (fun n ↦ (c₁ : ℂ) * ((‖w_diff n‖ : ℝ) : ℂ)) +
      (fun n ↦ (c₂ : ℂ) * ((‖w_shift n‖ : ℝ) : ℂ)) := by
    ext n; simp only [maj, Pi.add_apply]; push_cast; ring
  have hm1_norm : Memℓp (fun n ↦ ((‖w_diff n‖ : ℝ) : ℂ)) 2 :=
    memℓp_of_forall_norm_le hw_diff_mem fun n ↦ by simp
  have hm2_norm : Memℓp (fun n ↦ ((‖w_shift n‖ : ℝ) : ℂ)) 2 :=
    memℓp_of_forall_norm_le hw_shift_mem fun n ↦ by simp
  have hmaj_mem : Memℓp maj 2 := hmaj_eq ▸ (hm1_norm.const_mul _).add (hm2_norm.const_mul _)
  have hpt : ∀ n : activeSpecSet a α β,
      ‖weightedSpecSeq a α β (fun m : activeSpecSet a α β ↦
        ((asympNode α β m.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
          (charFun q₁ a α β (((asympNode α β m.1 : ℝ) : ℂ) ^ 2) -
            charFun q₂ a α β (((asympNode α β m.1 : ℝ) : ℂ) ^ 2))) n‖ ≤ ‖maj n‖ := by
    intro n
    have hn_pos : (0 : ℝ) < ((n.1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.1.pos
    have hn1 : (1 : ℝ) ≤ ((n.1 : ℕ) : ℝ) := by exact_mod_cast n.1.pos
    let F₁ : ℂ → ℂ := fun z ↦ charFun q₁ a α β (z ^ 2)
    let F₂ : ℂ → ℂ := fun z ↦ charFun q₂ a α β (z ^ 2)
    have hF₁_diff : Differentiable ℂ F₁ :=
      (differentiable_charFun q₁ ha α β).comp (differentiable_pow 2)
    have hF₂_diff : Differentiable ℂ F₂ :=
      (differentiable_charFun q₂ ha α β).comp (differentiable_pow 2)
    have hu_le : ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ ≤ r := by
      have h := (norm_apply_le_ell2SeqNorm hρ₁.memℓp_nat_mul_sub n.1).trans hb₁_full
      rw [norm_mul, Complex.norm_natCast] at h
      nlinarith [norm_nonneg (ρ₁ n.1 - (asympNode α β n.1 : ℂ))]
    have hv_le : ‖ρ₂ n.1 - (asympNode α β n.1 : ℂ)‖ ≤ r := by
      have h := (norm_apply_le_ell2SeqNorm hρ₂.memℓp_nat_mul_sub n.1).trans hb₂_full
      rw [norm_mul, Complex.norm_natCast] at h
      nlinarith [norm_nonneg (ρ₂ n.1 - (asympNode α β n.1 : ℂ))]
    let B : ℝ := C₂ * (((n.1 : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1))
    let D : ℝ := (C₃ / (((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)))) * (C₁ * Ξ)
    have hB_nn : 0 ≤ B := mul_nonneg hC₂_pos.le (zpow_nonneg hn_pos.le _)
    have hschwarz := norm_sub_apply_le_of_dslope_balls hF₁_diff hF₂_diff hr hB_nn
      (charFun_root_eq_zero ha hρ₁ n.1) (charFun_root_eq_zero ha hρ₂ n.1) hu_le hv_le
      fun z hz ↦ by
        have hzM : ‖z - (asympNode α β n.1 : ℂ)‖ ≤ M := by
          have hz6 : ‖z - (asympNode α β n.1 : ℂ)‖ < 6 * r := by
            simpa [mem_ball, dist_eq_norm] using hz
          exact hz6.le.trans (le_max_right _ _)
        refine ⟨?_, ?_, ?_⟩
        · dsimp [F₁]; rw [charFun_eq_charFunFromW q₁ ha α β]
          exact hC₂ α β _ hW₁0 hW₁_M n.1 z hzM
        · dsimp [F₂]; rw [charFun_eq_charFunFromW q₂ ha α β]
          exact hC₂ α β _ hW₂0 hW₂_M n.1 z hzM
        · dsimp [F₁, F₂]
          rw [charFun_eq_charFunFromW q₁ ha α β, charFun_eq_charFunFromW q₂ ha α β]
          exact (hC₃ α β _ _ hW₁0 hW₂0 n.1 z hzM).trans
            (mul_le_mul_of_nonneg_left hW_diff_Ξ (by positivity))
    have hpow_le : ‖((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ))‖ ≤
        ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n.1)]
      exact pow_le_pow_left₀ (asympNode_nonneg α β n.1) (asympNode_le_nat α β n.1) _
    have hexp_prod : ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        (((n.1 : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) = ((n.1 : ℕ) : ℝ) := by
      have hid : (((2 - (α : ℕ) - (β : ℕ) : ℕ) : ℤ) +
          (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) = 1 := by
        fin_cases α <;> fin_cases β <;> decide
      rw [← zpow_natCast, ← zpow_add₀ hn_pos.ne', hid, zpow_one]
    have hpow_pos : (0 : ℝ) < ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) := by positivity
    have hnum_bd : ‖((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
        (F₁ (asympNode α β n.1 : ℂ) - F₂ (asympNode α β n.1 : ℂ))‖ ≤
        c₁ * ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)‖ +
          c₂ * ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))‖ := by
      rw [norm_mul, norm_mul ((n.1 : ℕ) : ℂ), norm_mul ((n.1 : ℕ) : ℂ), Complex.norm_natCast]
      calc ‖((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ))‖ *
            ‖F₁ (asympNode α β n.1 : ℂ) - F₂ (asympNode α β n.1 : ℂ)‖
          ≤ ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
              (((B + 4 * B) / (8 * r)) * ‖ρ₁ n.1 - ρ₂ n.1‖ +
                (D / (2 * r)) * ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖) :=
            mul_le_mul hpow_le hschwarz (norm_nonneg _) hpow_pos.le
        _ = c₁ * (((n.1 : ℕ) : ℝ) * ‖ρ₁ n.1 - ρ₂ n.1‖) +
              c₂ * ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ := by
            dsimp [B, D, c₁, c₂]
            have hcancel : ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
                (C₃ / ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) * (C₁ * Ξ) / (2 * r)) =
                C₃ * C₁ / (2 * r) * Ξ := by field_simp [hpow_pos.ne', hr.ne']
            calc ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
                  (((C₂ * ((n.1 : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1) +
                      4 * (C₂ * ((n.1 : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1))) /
                    (8 * r)) * ‖ρ₁ n.1 - ρ₂ n.1‖ +
                  ((C₃ / ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ))) * (C₁ * Ξ) / (2 * r)) *
                    ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖)
                = (5 * C₂ / (8 * r)) *
                    (((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
                      ((n.1 : ℕ) : ℝ) ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 1)) *
                    ‖ρ₁ n.1 - ρ₂ n.1‖ +
                  (((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) *
                    (C₃ / ((n.1 : ℕ) : ℝ) ^ (2 - (α : ℕ) - (β : ℕ)) * (C₁ * Ξ) / (2 * r))) *
                    ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ := by ring
              _ = (5 * C₂ / (8 * r)) * (((n.1 : ℕ) : ℝ) * ‖ρ₁ n.1 - ρ₂ n.1‖) +
                    (C₃ * C₁ / (2 * r) * Ξ) * ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ := by
                  rw [hexp_prod, hcancel]; ring
        _ ≤ c₁ * (((n.1 : ℕ) : ℝ) * ‖ρ₁ n.1 - ρ₂ n.1‖) +
              c₂ * (((n.1 : ℕ) : ℝ) * ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖) := by
            have hle1 : ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ ≤
                ((n.1 : ℕ) : ℝ) * ‖ρ₁ n.1 - (asympNode α β n.1 : ℂ)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hn1
            exact add_le_add_right (mul_le_mul_of_nonneg_left hle1 hc₂_nn) _ |> fun h ↦ by linarith
    have hmaj_norm : ‖maj n‖ = c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖ := by
      simp only [maj, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (mul_nonneg hc₁_nn (norm_nonneg _))
          (mul_nonneg hc₂_nn (norm_nonneg _)))]
    rw [hmaj_norm, weightedSpecSeq_apply]
    have hφ_pos : 0 < ‖trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (trigMode_ne_zero_of_mem_activeSpecSet n)
    rw [norm_div, div_le_iff₀ hφ_pos]
    have hwd : ‖w_diff n‖ * ‖trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)‖ =
        ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)‖ := by
      dsimp [w_diff]; rw [weightedSpecSeq_apply, norm_div, div_mul_cancel₀ _ hφ_pos.ne']
    have hws : ‖w_shift n‖ * ‖trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)‖ =
        ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))‖ := by
      dsimp [w_shift]; rw [weightedSpecSeq_apply, norm_div, div_mul_cancel₀ _ hφ_pos.ne']
    calc ‖((asympNode α β n.1 : ℝ) : ℂ) ^ (2 - (α : ℕ) - (β : ℕ)) *
            (charFun q₁ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2) -
              charFun q₂ a α β (((asympNode α β n.1 : ℝ) : ℂ) ^ 2))‖
        ≤ c₁ * ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)‖ +
            c₂ * ‖((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))‖ := hnum_bd
      _ = (c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖) *
            ‖trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)‖ := by
          rw [← hwd, ← hws]; ring
  have hact_bd : ell2SeqNorm (fun n : activeSpecSet a α β ↦
      potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) ≤ K * Ξ := by
    rw [ell2SeqNorm_potentialCoeff_sub_active_eq q₁ q₂ ha α β, weightedSpecNorm_def]
    calc ell2SeqNorm _ ≤ ell2SeqNorm maj := ell2SeqNorm_le_of_forall_norm_le hmaj_mem hpt
      _ ≤ ell2SeqNorm (fun n ↦ (c₁ : ℂ) * ((‖w_diff n‖ : ℝ) : ℂ)) +
            ell2SeqNorm (fun n ↦ (c₂ : ℂ) * ((‖w_shift n‖ : ℝ) : ℂ)) := by
          rw [hmaj_eq]; exact ell2SeqNorm_add_le (hm1_norm.const_mul _) (hm2_norm.const_mul _)
      _ = c₁ * Ξ + c₂ * weightedSpecNorm a α β (fun n ↦
            ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ))) := by
          rw [ell2SeqNorm_const_mul, ell2SeqNorm_const_mul,
            Complex.norm_real, Real.norm_of_nonneg hc₁_nn,
            Complex.norm_real, Real.norm_of_nonneg hc₂_nn,
            ell2SeqNorm_congr_norm (fun n ↦ by simp : ∀ n, ‖((‖w_diff n‖ : ℝ) : ℂ)‖ = ‖w_diff n‖),
            ell2SeqNorm_congr_norm (fun n ↦ by simp : ∀ n, ‖((‖w_shift n‖ : ℝ) : ℂ)‖ = ‖w_shift n‖),
            show Ξ = weightedSpecNorm a α β (fun n ↦ ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)) from rfl,
            weightedSpecNorm_def, weightedSpecNorm_def]
      _ ≤ c₁ * Ξ + c₂ * r := by gcongr
      _ = K * Ξ := by
          simp only [c₁, c₂, K]; field_simp [hr.ne']
  calc ‖q₁ - q₂‖
      ≤ Real.sqrt (2 / Real.pi) *
          (ell2SeqNorm (fun n : zeroTriggerSet a α β ↦
              potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) +
            ell2SeqNorm (fun n : activeSpecSet a α β ↦
              potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1)) :=
        norm_sub_le_potentialCoeff_split q₁ q₂ a α β
    _ ≤ Real.sqrt (2 / Real.pi) *
          (ell2SeqNorm (fun n : zeroTriggerSet a α β ↦
              potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) + K * Ξ) := by
        gcongr
    _ = C * Ξ + Real.sqrt (2 / Real.pi) *
          ell2SeqNorm (fun n : zeroTriggerSet a α β ↦
            potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) := by
        dsimp [C]; ring

private lemma exists_sq_re_nonneg' (μ : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = μ ∧ 0 ≤ ρ.re := by
  by_cases h0 : μ = 0
  · subst h0; exact ⟨0, by simp, le_rfl⟩
  · let ρ₀ : ℂ := Complex.exp (Complex.log μ / 2)
    have hsq : ρ₀ ^ 2 = μ := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by ring,
        Complex.exp_log h0]
    rcases le_or_gt 0 ρ₀.re with hre | hre
    · exact ⟨ρ₀, hsq, hre⟩
    · exact ⟨-ρ₀, by rw [neg_sq, hsq], by simp [hre.le]⟩

private lemma charFun_spec_eq_zero {q : PotentialL2} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    {α β : Fin 2} {Λ : ℕ+ → ℂ} (hΛ : IsSpectrumSeq q a α β Λ) (n : ℕ+) :
    charFun q a α β (Λ n) = 0 := by
  obtain ⟨ρ, hρ, hEq⟩ := isSpectrumSeq_iff.mp hΛ
  rw [hEq n]
  exact charFun_root_eq_zero ha hρ n

/-- **Theorem 2** (`\eqref{lambda stab}`, `main.tex:270–278`): for every $r > 0$, there exists a
constant $C_r > 0$ depending **only on $r$** such that for all $a \in [0, \pi]$ and all Dirichlet
($\alpha = \beta = 0$) potentials $q_1, q_2 \in L_2(0, \pi)$ whose spectra $\Lambda_1, \Lambda_2$
satisfy $\|\{\Lambda_{j,n} - n^2\}_{n \in \overline{\Omega}}\|_{\mathbf{a}} \le r$,
$$\|q_1 - q_2\|_{L_2(0, \pi)} \le
  C_r\,\|\{\Lambda_{1,n} - \Lambda_{2,n}\}_{n \in \overline{\Omega}}\|_{\mathbf{a}} +
  \sqrt{\frac{2}{\pi}}\,\|\{\xi_{1,n} - \xi_{2,n}\}_{n \in \Omega}\|_{\ell_2}.$$ -/
theorem theorem2_dirichlet_eigenvalue_stability {r : ℝ} (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} (_ : a ∈ Icc (0 : ℝ) Real.pi)
      (q₁ q₂ : PotentialL2) (Λ₁ Λ₂ : ℕ+ → ℂ),
      IsSpectrumSeq q₁ a 0 0 Λ₁ →
      IsSpectrumSeq q₂ a 0 0 Λ₂ →
      weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦
        Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) ≤ r →
      weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦
        Λ₂ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) ≤ r →
      ‖q₁ - q₂‖ ≤
        C * weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦
          Λ₁ n.1 - Λ₂ n.1) +
        Real.sqrt (2 / Real.pi) *
          ell2SeqNorm (fun n : zeroTriggerSet a 0 0 ↦
            potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_kernelW_stability_lambda hr
  let M : ℝ := max C₁ (6 * r)
  have hM_pos : 0 < M := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := lemma2_charFunFromW_bound hM_pos 0 0
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_charFunFromW_sub_bound M 0 0
  let K : ℝ := 5 * C₂ / (8 * r) + C₃ * C₁ / 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let C : ℝ := Real.sqrt (2 / Real.pi) * K
  refine ⟨C, by dsimp [C]; positivity, fun {a} ha q₁ q₂ Λ₁ Λ₂ hΛ₁ hΛ₂ hb₁ hb₂ ↦ ?_⟩
  have hb₁_full : ell2SeqNorm (fun n : ℕ+ ↦ Λ₁ n - ((asympNode 0 0 n : ℝ) : ℂ) ^ 2) ≤ r := by
    simpa [asympNode_zero_zero] using hΛ₁.ell2SeqNorm_le_weightedSpecNorm_zero_zero.trans hb₁
  have hb₂_full : ell2SeqNorm (fun n : ℕ+ ↦ Λ₂ n - ((asympNode 0 0 n : ℝ) : ℂ) ^ 2) ≤ r := by
    simpa [asympNode_zero_zero] using hΛ₂.ell2SeqNorm_le_weightedSpecNorm_zero_zero.trans hb₂
  obtain ⟨hW₁_bd, hW₂_bd, hW_diff⟩ := hC₁ ha 0 0 q₁ q₂ Λ₁ Λ₂ hΛ₁ hΛ₂ hb₁_full hb₂_full
  set Ξ : ℝ := weightedSpecNorm a 0 0 (fun n : activeSpecSet a 0 0 ↦ Λ₁ n.1 - Λ₂ n.1)
  have hΞ_nn : 0 ≤ Ξ := weightedSpecNorm_nonneg _ _ _ _
  have hW_diff_Ξ : ‖kernelW q₁ a 0 0 - kernelW q₂ a 0 0‖ ≤ C₁ * Ξ :=
    hW_diff.trans (mul_le_mul_of_nonneg_left
      (hΛ₁.ell2SeqNorm_diff_le_weightedSpecNorm_zero_zero hΛ₂) hC₁_pos.le)
  have hW₁_M : ‖kernelW q₁ a 0 0‖ ≤ M := hW₁_bd.trans (le_max_left _ _)
  have hW₂_M : ‖kernelW q₂ a 0 0‖ ≤ M := hW₂_bd.trans (le_max_left _ _)
  have hW₁0 : (0 : Fin 2) = 0 → (0 : Fin 2) = 0 →
      ∫ t in (0 : ℝ)..Real.pi, (kernelW q₁ a 0 0 : ℝ → ℂ) t = 0 :=
    fun _ _ ↦ integral_kernelW_eq_zero ha q₁
  have hW₂0 : (0 : Fin 2) = 0 → (0 : Fin 2) = 0 →
      ∫ t in (0 : ℝ)..Real.pi, (kernelW q₂ a 0 0 : ℝ → ℂ) t = 0 :=
    fun _ _ ↦ integral_kernelW_eq_zero ha q₂
  let w_diff : activeSpecSet a 0 0 → ℂ := weightedSpecSeq a 0 0 (fun n ↦ Λ₁ n.1 - Λ₂ n.1)
  let w_shift : activeSpecSet a 0 0 → ℂ :=
    weightedSpecSeq a 0 0 (fun n ↦ Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2)
  have hw_shift_mem : Memℓp w_shift 2 := hΛ₁.memℓp_weighted_zero_zero
  have hw_diff_mem : Memℓp w_diff 2 := by
    have heq : w_diff = w_shift -
        weightedSpecSeq a 0 0 (fun n ↦ Λ₂ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) := by
      ext n; simp only [w_diff, w_shift, Pi.sub_apply, weightedSpecSeq_apply, ← sub_div]
      congr 1; ring
    rw [heq]; exact hw_shift_mem.sub hΛ₂.memℓp_weighted_zero_zero
  set c₁ : ℝ := 5 * C₂ / (8 * r)
  set c₂ : ℝ := (C₃ * C₁ / (2 * r)) * Ξ
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (by positivity) hΞ_nn
  let maj : activeSpecSet a 0 0 → ℂ := fun n ↦
    ((c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖ : ℝ) : ℂ)
  have hmaj_eq : maj =
      (fun n ↦ (c₁ : ℂ) * ((‖w_diff n‖ : ℝ) : ℂ)) +
      (fun n ↦ (c₂ : ℂ) * ((‖w_shift n‖ : ℝ) : ℂ)) := by
    ext n; simp only [maj, Pi.add_apply]; push_cast; ring
  have hm1_norm : Memℓp (fun n ↦ ((‖w_diff n‖ : ℝ) : ℂ)) 2 :=
    memℓp_of_forall_norm_le hw_diff_mem fun n ↦ by simp
  have hm2_norm : Memℓp (fun n ↦ ((‖w_shift n‖ : ℝ) : ℂ)) 2 :=
    memℓp_of_forall_norm_le hw_shift_mem fun n ↦ by simp
  have hmaj_mem : Memℓp maj 2 := hmaj_eq ▸ (hm1_norm.const_mul _).add (hm2_norm.const_mul _)
  have hpt : ∀ n : activeSpecSet a 0 0,
      ‖weightedSpecSeq a 0 0 (fun m : activeSpecSet a 0 0 ↦
        ((asympNode 0 0 m.1 : ℝ) : ℂ) ^ (2 - (0 : ℕ) - (0 : ℕ)) *
          (charFun q₁ a 0 0 (((asympNode 0 0 m.1 : ℝ) : ℂ) ^ 2) -
            charFun q₂ a 0 0 (((asympNode 0 0 m.1 : ℝ) : ℂ) ^ 2))) n‖ ≤ ‖maj n‖ := by
    intro n
    have hn_pos : (0 : ℝ) < ((n.1 : ℕ) : ℝ) := Nat.cast_pos.mpr n.1.pos
    have hn1 : (1 : ℝ) ≤ ((n.1 : ℕ) : ℝ) := by exact_mod_cast n.1.pos
    let s : ℝ := r * ((n.1 : ℕ) : ℝ)
    have hs_pos : 0 < s := mul_pos hr hn_pos
    have hu_le : ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ ≤ s := by
      have h := (norm_apply_le_ell2SeqNorm hΛ₁.memℓp_sub_sq_zero_zero n.1).trans
        (hΛ₁.ell2SeqNorm_le_weightedSpecNorm_zero_zero.trans hb₁)
      exact h.trans (le_mul_of_one_le_right hr.le hn1)
    have hv_le : ‖Λ₂ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ ≤ s := by
      have h := (norm_apply_le_ell2SeqNorm hΛ₂.memℓp_sub_sq_zero_zero n.1).trans
        (hΛ₂.ell2SeqNorm_le_weightedSpecNorm_zero_zero.trans hb₂)
      exact h.trans (le_mul_of_one_le_right hr.le hn1)
    let B : ℝ := C₂ * (((n.1 : ℕ) : ℝ) ^ (-1 : ℤ))
    let D : ℝ := (C₃ / ((n.1 : ℕ) : ℝ) ^ 2) * (C₁ * Ξ)
    have hB_nn : 0 ≤ B := mul_nonneg hC₂_pos.le (zpow_nonneg hn_pos.le _)
    have hschwarz := norm_sub_apply_le_of_dslope_balls (B₂ := B) (D := D)
      (differentiable_charFun q₁ ha 0 0) (differentiable_charFun q₂ ha 0 0) hs_pos hB_nn
      (charFun_spec_eq_zero ha hΛ₁ n.1) (charFun_spec_eq_zero ha hΛ₂ n.1) hu_le hv_le
      fun μ hμ ↦ by
        obtain ⟨ρ, rfl, hρ_re⟩ := exists_sq_re_nonneg' μ
        have hd : ‖ρ ^ 2 - ((n.1 : ℕ) : ℂ) ^ 2‖ < 6 * s := by
          simpa [mem_ball, dist_eq_norm] using hμ
        have hsum_lb : ((n.1 : ℕ) : ℝ) ≤ ‖ρ + ((n.1 : ℕ) : ℂ)‖ := by
          have hre : (ρ + ((n.1 : ℕ) : ℂ)).re = ρ.re + ((n.1 : ℕ) : ℝ) := by simp
          calc ((n.1 : ℕ) : ℝ) ≤ ρ.re + ((n.1 : ℕ) : ℝ) := by linarith
            _ ≤ |ρ.re + ((n.1 : ℕ) : ℝ)| := le_abs_self _
            _ ≤ ‖ρ + ((n.1 : ℕ) : ℂ)‖ := hre ▸ Complex.abs_re_le_norm _
        have hρ_dist : ‖ρ - (asympNode 0 0 n.1 : ℂ)‖ ≤ M := by
          rw [asympNode_zero_zero, Complex.ofReal_natCast]
          have hprod : ‖ρ - ((n.1 : ℕ) : ℂ)‖ * ((n.1 : ℕ) : ℝ) ≤ 6 * (r * ((n.1 : ℕ) : ℝ)) := by
            calc ‖ρ - ((n.1 : ℕ) : ℂ)‖ * ((n.1 : ℕ) : ℝ)
                ≤ ‖ρ - ((n.1 : ℕ) : ℂ)‖ * ‖ρ + ((n.1 : ℕ) : ℂ)‖ :=
                  mul_le_mul_of_nonneg_left hsum_lb (norm_nonneg _)
              _ = ‖ρ ^ 2 - ((n.1 : ℕ) : ℂ) ^ 2‖ := by
                  rw [← norm_mul]; congr 1; ring
              _ ≤ 6 * (r * ((n.1 : ℕ) : ℝ)) := hd.le
          have h6r : ‖ρ - ((n.1 : ℕ) : ℂ)‖ ≤ 6 * r := by nlinarith
          exact h6r.trans (le_max_right _ _)
        refine ⟨?_, ?_, ?_⟩
        · rw [charFun_eq_charFunFromW q₁ ha 0 0]
          simpa [B] using hC₂ _ hW₁0 hW₁_M n.1 ρ hρ_dist
        · rw [charFun_eq_charFunFromW q₂ ha 0 0]
          simpa [B] using hC₂ _ hW₂0 hW₂_M n.1 ρ hρ_dist
        · rw [charFun_eq_charFunFromW q₁ ha 0 0, charFun_eq_charFunFromW q₂ ha 0 0]
          have hsub_bd : ‖charFunFromW 0 0 (kernelW q₁ a 0 0) (ρ ^ 2) -
              charFunFromW 0 0 (kernelW q₂ a 0 0) (ρ ^ 2)‖ ≤
              C₃ / ((n.1 : ℕ) : ℝ) ^ 2 * ‖kernelW q₁ a 0 0 - kernelW q₂ a 0 0‖ := by
            simpa using hC₃ _ _ hW₁0 hW₂0 n.1 ρ hρ_dist
          exact hsub_bd.trans (mul_le_mul_of_nonneg_left hW_diff_Ξ (by positivity))
    have hnum_bd : ‖((asympNode 0 0 n.1 : ℝ) : ℂ) ^ 2 *
        (charFun q₁ a 0 0 (((asympNode 0 0 n.1 : ℝ) : ℂ) ^ 2) -
          charFun q₂ a 0 0 (((asympNode 0 0 n.1 : ℝ) : ℂ) ^ 2))‖ ≤
        c₁ * ‖Λ₁ n.1 - Λ₂ n.1‖ + c₂ * ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ := by
      simp only [asympNode_zero_zero, Complex.ofReal_natCast, norm_mul, norm_pow,
        Complex.norm_natCast]
      calc ((n.1 : ℕ) : ℝ) ^ 2 *
            ‖charFun q₁ a 0 0 (((n.1 : ℕ) : ℂ) ^ 2) - charFun q₂ a 0 0 (((n.1 : ℕ) : ℂ) ^ 2)‖
          ≤ ((n.1 : ℕ) : ℝ) ^ 2 *
              (((B + 4 * B) / (8 * s)) * ‖Λ₁ n.1 - Λ₂ n.1‖ +
                (D / (2 * s)) * ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖) :=
            mul_le_mul_of_nonneg_left hschwarz (by positivity)
        _ = c₁ * ‖Λ₁ n.1 - Λ₂ n.1‖ +
              (c₂ / ((n.1 : ℕ) : ℝ)) * ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ := by
            dsimp [B, D, s, c₁, c₂]
            rw [zpow_neg_one]
            field_simp [hn_pos.ne', hr.ne']
            ring
        _ ≤ c₁ * ‖Λ₁ n.1 - Λ₂ n.1‖ + c₂ * ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ := by
            have hdiv_le : c₂ / ((n.1 : ℕ) : ℝ) ≤ c₂ := div_le_self hc₂_nn hn1
            gcongr
    have hmaj_norm : ‖maj n‖ = c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖ := by
      simp only [maj, Complex.norm_real,
        Real.norm_of_nonneg (add_nonneg (mul_nonneg hc₁_nn (norm_nonneg _))
          (mul_nonneg hc₂_nn (norm_nonneg _)))]
    rw [hmaj_norm, weightedSpecSeq_apply]
    have hφ_pos : 0 < ‖trigMode 0 ((a * asympNode 0 0 n.1 : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (trigMode_ne_zero_of_mem_activeSpecSet n)
    rw [norm_div, div_le_iff₀ hφ_pos]
    have hwd : ‖w_diff n‖ * ‖trigMode 0 ((a * asympNode 0 0 n.1 : ℝ) : ℂ)‖ =
        ‖Λ₁ n.1 - Λ₂ n.1‖ := by
      dsimp [w_diff]; rw [weightedSpecSeq_apply, norm_div, div_mul_cancel₀ _ hφ_pos.ne']
    have hws : ‖w_shift n‖ * ‖trigMode 0 ((a * asympNode 0 0 n.1 : ℝ) : ℂ)‖ =
        ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ := by
      dsimp [w_shift]; rw [weightedSpecSeq_apply, norm_div, div_mul_cancel₀ _ hφ_pos.ne']
    calc ‖((asympNode 0 0 n.1 : ℝ) : ℂ) ^ (2 - 0 - 0) *
            (charFun q₁ a 0 0 (((asympNode 0 0 n.1 : ℝ) : ℂ) ^ 2) -
              charFun q₂ a 0 0 (((asympNode 0 0 n.1 : ℝ) : ℂ) ^ 2))‖
        ≤ c₁ * ‖Λ₁ n.1 - Λ₂ n.1‖ + c₂ * ‖Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2‖ := hnum_bd
      _ = (c₁ * ‖w_diff n‖ + c₂ * ‖w_shift n‖) *
            ‖trigMode 0 ((a * asympNode 0 0 n.1 : ℝ) : ℂ)‖ := by
          rw [← hwd, ← hws]; ring
  have hact_bd : ell2SeqNorm (fun n : activeSpecSet a 0 0 ↦
      potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1) ≤ K * Ξ := by
    rw [ell2SeqNorm_potentialCoeff_sub_active_eq q₁ q₂ ha 0 0, weightedSpecNorm_def]
    calc ell2SeqNorm _ ≤ ell2SeqNorm maj := ell2SeqNorm_le_of_forall_norm_le hmaj_mem hpt
      _ ≤ ell2SeqNorm (fun n ↦ (c₁ : ℂ) * ((‖w_diff n‖ : ℝ) : ℂ)) +
            ell2SeqNorm (fun n ↦ (c₂ : ℂ) * ((‖w_shift n‖ : ℝ) : ℂ)) := by
          rw [hmaj_eq]; exact ell2SeqNorm_add_le (hm1_norm.const_mul _) (hm2_norm.const_mul _)
      _ = c₁ * Ξ + c₂ * weightedSpecNorm a 0 0 (fun n ↦
            Λ₁ n.1 - ((n.1 : ℕ) : ℂ) ^ 2) := by
          rw [ell2SeqNorm_const_mul, ell2SeqNorm_const_mul,
            Complex.norm_real, Real.norm_of_nonneg hc₁_nn,
            Complex.norm_real, Real.norm_of_nonneg hc₂_nn,
            ell2SeqNorm_congr_norm (fun n ↦ by simp : ∀ n, ‖((‖w_diff n‖ : ℝ) : ℂ)‖ = ‖w_diff n‖),
            ell2SeqNorm_congr_norm (fun n ↦ by simp : ∀ n, ‖((‖w_shift n‖ : ℝ) : ℂ)‖ = ‖w_shift n‖),
            show Ξ = weightedSpecNorm a 0 0 (fun n ↦ Λ₁ n.1 - Λ₂ n.1) from rfl,
            weightedSpecNorm_def, weightedSpecNorm_def]
      _ ≤ c₁ * Ξ + c₂ * r := by gcongr
      _ = K * Ξ := by simp only [c₁, c₂, K]; field_simp [hr.ne']
  calc ‖q₁ - q₂‖
      ≤ Real.sqrt (2 / Real.pi) *
          (ell2SeqNorm (fun n : zeroTriggerSet a 0 0 ↦
              potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1) +
            ell2SeqNorm (fun n : activeSpecSet a 0 0 ↦
              potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1)) :=
        norm_sub_le_potentialCoeff_split q₁ q₂ a 0 0
    _ ≤ Real.sqrt (2 / Real.pi) *
          (ell2SeqNorm (fun n : zeroTriggerSet a 0 0 ↦
              potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1) + K * Ξ) := by
        gcongr
    _ = C * Ξ + Real.sqrt (2 / Real.pi) *
          ell2SeqNorm (fun n : zeroTriggerSet a 0 0 ↦
            potentialCoeff q₁ 0 0 n.1 - potentialCoeff q₂ 0 0 n.1) := by
        dsimp [C]; ring

/-! ### 3. Inverse Problem 1 Uniqueness and Concrete Sharpness Witness -/

/-- Uniqueness of **Inverse Problem 1** (`main.tex:92–97`) from the active spectral roots
$\{\rho_n\}_{n \in \overline{\Omega}}$ and the complementary Fourier data
$\{\xi_n\}_{n \in \Omega}$, deduced directly from **Theorem 1**. -/
theorem unique_recovery_of_same_active_roots {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    {α β : Fin 2} {q₁ q₂ : PotentialL2} {ρ₁ ρ₂ : ℕ+ → ℂ}
    (hρ₁ : IsSpectralRootSeq q₁ a α β ρ₁) (hρ₂ : IsSpectralRootSeq q₂ a α β ρ₂)
    (hact : ∀ n : activeSpecSet a α β, ρ₁ n.1 = ρ₂ n.1)
    (hzt : ∀ n : zeroTriggerSet a α β, potentialCoeff q₁ α β n.1 = potentialCoeff q₂ α β n.1) :
    q₁ = q₂ := by
  let r₁ : ℝ := weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
    ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - (asympNode α β n.1 : ℂ)))
  let r₂ : ℝ := weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦
    ((n.1 : ℕ) : ℂ) * (ρ₂ n.1 - (asympNode α β n.1 : ℂ)))
  let r : ℝ := max (max r₁ r₂) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C, _, hC⟩ := theorem1_uniform_stability hr
  have hle := hC ha α β q₁ q₂ ρ₁ ρ₂ hρ₁ hρ₂
    ((le_max_left r₁ r₂).trans (le_max_left _ 1))
    ((le_max_right r₁ r₂).trans (le_max_left _ 1))
  have hΞ0 : (fun n : activeSpecSet a α β ↦ ((n.1 : ℕ) : ℂ) * (ρ₁ n.1 - ρ₂ n.1)) = 0 := by
    ext n; simp [hact n]
  have hΩ0 : (fun n : zeroTriggerSet a α β ↦
      potentialCoeff q₁ α β n.1 - potentialCoeff q₂ α β n.1) = 0 := by
    ext n; simp [hzt n]
  rw [hΞ0, weightedSpecNorm_zero, mul_zero, zero_add, hΩ0, ell2SeqNorm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Unconditional operator-level uniqueness of **Inverse Problem 1** (`main.tex:92–97`): if two
potentials $q_1, q_2 \in L_2(0, \pi; \mathbb{C})$ induce identical algebraic multiplicities across
$\mathbb{C}$ and identical Fourier data $\{\xi_n\}_{n \in \Omega}$, then $q_1 = q_2$. -/
theorem unique_recovery_of_same_algebraicMultiplicity {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi)
    (α β : Fin 2) {q₁ q₂ : PotentialL2}
    (hmult : ∀ μ : ℂ, algebraicMultiplicity q₁ a α β μ = algebraicMultiplicity q₂ a α β μ)
    (hzt : ∀ n ∈ zeroTriggerSet a α β, potentialCoeff q₁ α β n = potentialCoeff q₂ α β n) :
    q₁ = q₂ := by
  obtain ⟨ρ, hρ₁⟩ := exists_isSpectralRootSeq q₁ ha α β
  have hρ₂ : IsSpectralRootSeq q₂ a α β ρ := by
    obtain ⟨hm, hν⟩ := isSpectralRootSeq_iff.mp hρ₁
    exact isSpectralRootSeq_iff.mpr ⟨fun μ ↦ ⟨(hm μ).1, (hm μ).2.trans (hmult μ)⟩, hν⟩
  exact unique_recovery_of_same_active_roots ha hρ₁ hρ₂ (fun _ ↦ rfl) fun n ↦ hzt n.1 n.2

/-- Explicit smooth potential $q(t) = \sin(2t)$ in $L_2(0, \pi; \mathbb{C})$, providing a concrete
nonzero potential that is completely isospectral to $q = 0$ at $a = \pi / 2$, $\alpha = \beta = 0$.
-/
noncomputable def sinTwoPotential : PotentialL2 :=
  potentialL2OfContinuousOn (fun t : ℝ ↦ Complex.sin (2 * (t : ℂ))) (by fun_prop)

theorem sinTwoPotential_def :
    sinTwoPotential =
      potentialL2OfContinuousOn (fun t : ℝ ↦ Complex.sin (2 * (t : ℂ))) (by fun_prop) := by rfl

/-- Non-vacuity and sharpness witness at $a = \pi / 2$, $\alpha = \beta = 0$: `sinTwoPotential` is
nonzero yet shares the exact characteristic function, algebraic multiplicities, and Dirichlet
spectrum $\{n^2\}_{n \in \mathbb{N}_+}$ with the zero potential $0$, demonstrating both the
necessity of the supplementary data $\{\xi_n\}_{n \in \Omega}$ in **Inverse Problem 1** and the
exact sharpness of the constant $\sqrt{2 / \pi}$ in `\eqref{result}` and `\eqref{lambda stab}`. -/
theorem isospectral_sin_two_potential_pi_div_two :
    sinTwoPotential ≠ 0 ∧
      (∀ μ : ℂ, charFun sinTwoPotential (Real.pi / 2) 0 0 μ = charFun 0 (Real.pi / 2) 0 0 μ) ∧
      (∀ μ : ℂ, algebraicMultiplicity sinTwoPotential (Real.pi / 2) 0 0 μ =
        algebraicMultiplicity 0 (Real.pi / 2) 0 0 μ) ∧
      IsSpectralRootSeq sinTwoPotential (Real.pi / 2) 0 0 (fun n ↦ ((n : ℕ) : ℂ)) ∧
      IsSpectrumSeq sinTwoPotential (Real.pi / 2) 0 0 (fun n ↦ ((n : ℕ) : ℂ) ^ 2) ∧
      ‖sinTwoPotential - 0‖ = Real.sqrt (2 / Real.pi) *
        ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
          potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  have hpi : Real.pi ∈ Icc (0 : ℝ) Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  have ha : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Complex.sin (2 * (t : ℂ))) (Icc (0 : ℝ) Real.pi) := by
    fun_prop
  have hne : sinTwoPotential ≠ 0 := by
    intro hzero
    have hcoeff : potentialCoeff sinTwoPotential 0 0 2 = (Real.pi / 2 : ℂ) := by
      rw [potentialCoeff_def, sinTwoPotential_def,
        integral_potentialL2OfContinuousOn_mul _ hf_cont h0 hpi]
      have hsq := integral_trigMode_sq 0 0 2
      simp only [zero_ne_one, false_and, ↓reduceIte] at hsq
      refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hsq
      rw [asympNode_zero_zero, trigMode_zero, sq]
      push_cast; rfl
    have hcoeff0 : potentialCoeff sinTwoPotential 0 0 2 = 0 := by
      rw [hzero, potentialCoeff_def, integral_potentialL2_zero_mul h0 hpi]
    rw [hcoeff0] at hcoeff
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero) hcoeff.symm
  have hchar : ∀ μ : ℂ,
      charFun sinTwoPotential (Real.pi / 2) 0 0 μ = charFun 0 (Real.pi / 2) 0 0 μ := fun μ ↦ by
    rw [charFun_zero_potential ha 0 0 μ, unperturbedCharFun_zero_zero, charFun_zero_zero,
      sinTwoPotential_def, integral_potentialL2OfContinuousOn_mul _ hf_cont h0 ha,
      integral_potentialL2OfContinuousOn_mul _ hf_cont ha hpi,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    have hodd : ∀ t : ℝ, Complex.sin (2 * (t : ℂ)) * sincSqrt (Real.pi - t) μ =
        -(Complex.sin (2 * ((Real.pi - t : ℝ) : ℂ)) * sincSqrt (Real.pi - t) μ) := fun t ↦ by
      have harg : (2 : ℂ) * (t : ℂ) =
          ((2 * Real.pi : ℝ) : ℂ) - 2 * ((Real.pi - t : ℝ) : ℂ) := by push_cast; ring
      have hsin2pi : Complex.sin ((2 * Real.pi : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sin, Real.sin_two_pi, Complex.ofReal_zero]
      have hcos2pi : Complex.cos ((2 * Real.pi : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
      rw [harg, Complex.sin_sub, hsin2pi, hcos2pi, zero_mul, one_mul, zero_sub, neg_mul]
    simp_rw [hodd]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Complex.sin (2 * (u : ℂ)) * sincSqrt u μ) Real.pi,
      sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, mul_neg]
    ring
  have hmult : ∀ μ : ℂ, algebraicMultiplicity sinTwoPotential (Real.pi / 2) 0 0 μ =
      algebraicMultiplicity 0 (Real.pi / 2) 0 0 μ := fun μ ↦ by
    rw [algebraicMultiplicity_eq_analyticOrderNatAt sinTwoPotential ha 0 0 μ,
      algebraicMultiplicity_eq_analyticOrderNatAt 0 ha 0 0 μ, funext hchar]
  have hρ0 : IsSpectralRootSeq 0 (Real.pi / 2) 0 0 (fun n ↦ ((n : ℕ) : ℂ)) := by
    simpa [asympNode_zero_zero] using isSpectralRootSeq_zero_potential ha 0 0
  have hρ_sin : IsSpectralRootSeq sinTwoPotential (Real.pi / 2) 0 0 (fun n ↦ ((n : ℕ) : ℂ)) := by
    obtain ⟨hm, hν⟩ := isSpectralRootSeq_iff.mp hρ0
    exact isSpectralRootSeq_iff.mpr ⟨fun μ ↦ ⟨(hm μ).1, (hm μ).2.trans (hmult μ).symm⟩, hν⟩
  have hΛ_sin : IsSpectrumSeq sinTwoPotential (Real.pi / 2) 0 0 (fun n ↦ ((n : ℕ) : ℂ) ^ 2) :=
    isSpectrumSeq_iff.mpr ⟨fun n ↦ ((n : ℕ) : ℂ), hρ_sin, fun _ ↦ rfl⟩
  have hsharp : ‖sinTwoPotential - 0‖ = Real.sqrt (2 / Real.pi) *
      ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
        potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) := by
    have hact_norm : ell2SeqNorm (fun n : activeSpecSet (Real.pi / 2) 0 0 ↦
        potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) = 0 := by
      rw [ell2SeqNorm_potentialCoeff_sub_active_eq sinTwoPotential 0 ha 0 0]
      convert weightedSpecNorm_zero (Real.pi / 2) 0 0
      simp [hchar]
    have hle := norm_sub_le_potentialCoeff_split sinTwoPotential 0 (Real.pi / 2) 0 0
    rw [hact_norm, add_zero] at hle
    have hdiff_mem : Memℓp (potentialCoeff (sinTwoPotential - 0) 0 0) 2 :=
      memℓp_potentialCoeff (sinTwoPotential - 0) 0 0
    have hsub_le : ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
        potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) ≤
        ell2SeqNorm (potentialCoeff (sinTwoPotential - 0) 0 0) := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum : Summable (fun n : ℕ+ ↦ ‖potentialCoeff (sinTwoPotential - 0) 0 0 n‖ ^ 2) := by
        simpa using hdiff_mem.summable hp
      have hsq := (Summable.tsum_subtype_add_tsum_subtype_compl hsum
        (zeroTriggerSet (Real.pi / 2) 0 0)).symm
      rw [← ell2SeqNorm_sq_eq_tsum hdiff_mem,
        ← ell2SeqNorm_sq_eq_tsum (memℓp_subtype hdiff_mem (zeroTriggerSet (Real.pi / 2) 0 0)),
        ← ell2SeqNorm_sq_eq_tsum
          (memℓp_subtype hdiff_mem (zeroTriggerSet (Real.pi / 2) 0 0)ᶜ)] at hsq
      have hcongr : ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
          potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) =
          ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
            potentialCoeff (sinTwoPotential - 0) 0 0 n.1) :=
        ell2SeqNorm_congr_norm fun n ↦ by rw [potentialCoeff_sub]
      rw [hcongr]
      exact le_of_sq_le_sq (by nlinarith) (ell2SeqNorm_nonneg _)
    have hge : Real.sqrt (2 / Real.pi) *
        ell2SeqNorm (fun n : zeroTriggerSet (Real.pi / 2) 0 0 ↦
          potentialCoeff sinTwoPotential 0 0 n.1 - potentialCoeff 0 0 0 n.1) ≤
        ‖sinTwoPotential - 0‖ := by
      rw [norm_potentialL2_eq_sqrt_two_div_pi_ell2SeqNorm (α := 0) (β := 0) (by decide)
        (sinTwoPotential - 0)]
      exact mul_le_mul_of_nonneg_left hsub_le (Real.sqrt_nonneg _)
    exact le_antisymm hle hge
  exact ⟨hne, hchar, hmult, hρ_sin, hΛ_sin, hsharp⟩

end Papers.arxiv_2304_02090
end
