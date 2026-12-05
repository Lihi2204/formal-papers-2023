module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.StationarizedFLRDT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Stationarized Interpolation Limit and Scalar-Channel Decoupling (Theorem 3 & Corollary 1)

Formalizes the total $t$-derivative of $\psi_1$ along boundary-pinned trajectories, Theorem 3,
the scalar-channel reduced functional $\psi_S$
(`\label{eq:thm6eq2}`–`\label{eq:thm6eq4}`), exact Gaussian MGF decoupling of the $u^{(4)}$
scalar channel on constant-norm families, and Corollary 1 (`\label{thm:thm6}`,
`\label{eq:thm6eq0}`–`\label{eq:thm6eq5}`) from Section 3 of Mihailo Stojnic,
*Generic proving of replica symmetry breaking*, `arXiv:2311.18106v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18106.hasDerivAt_flPsi1_comp_of_constNorm`,
  `Papers.arxiv_2311_18106.hasDerivAt_flPsi1_of_stationary`,
  `Papers.arxiv_2311_18106.thm3_stationarized_flPsi1_tendsto`,
  `Papers.arxiv_2311_18106.thm3_stationarized_flPsi1_limUnder_eq`:
  Theorem 3.
- `Papers.arxiv_2311_18106.flInnerSigmaS`, `Papers.arxiv_2311_18106.flOuterWeightS`,
  `Papers.arxiv_2311_18106.flBaseEnergyS`, `Papers.arxiv_2311_18106.flZetaS`,
  `Papers.arxiv_2311_18106.flPsiS`, `Papers.arxiv_2311_18106.flPsiS_zero_eq_flPsi_zero`,
  `Papers.arxiv_2311_18106.liftedCascade_const_coord_eq`,
  `Papers.arxiv_2311_18106.flPsi_eq_flPsiS_add_of_unitNorm`,
  `Papers.arxiv_2311_18106.flPsi1_one_eq_flPsiS_one_of_unitNorm`:
  scalar-channel decoupling (`\label{eq:thm6eq2}`–`\label{eq:thm6eq4}`).
- `Papers.arxiv_2311_18106.cor1_unitNorm_flPsiS_tendsto`,
  `Papers.arxiv_2311_18106.cor1_unitNorm_flPsiS_limUnder_eq`:
  Corollary 1 (`\label{thm:thm6}`, `\label{eq:thm6eq0}`–`\label{eq:thm6eq5}`).

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`), Section 3:
- Theorem 3 (`\label{thm:thm5}`, Eq. `\label{eq:thm5eq0}`): `thm3_stationarized_flPsi1_tendsto`,
  `thm3_stationarized_flPsi1_limUnder_eq`.
- Corollary 1 (`\label{thm:thm6}`, Eqs. `\label{eq:thm6eq0}`–`\label{eq:thm6eq5}`):
  `flBaseEnergyS`, `flZetaS`, `flPsiS`, `cor1_unitNorm_flPsiS_tendsto`,
  `cor1_unitNorm_flPsiS_limUnder_eq`.

## Formalization Notes

In Eq., line 1777, $D_{0, S}^{(i_1, i_2)}$ repeats the typographical slip
from Eq. (printing $\|\mathbf{x}^{(i_2)}\|_2$ and $\mathbf{x}^{(i)}$ in
place of $\|\mathbf{x}^{(i_1)}\|_2$ and $\mathbf{x}^{(i_1)}$); under Corollary 1's unit-norm
hypothesis $\|\mathbf{x}\|_2 = \|\mathbf{y}\|_2 = 1$, all configuration norms equal $1$.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

private lemma sum_telescope_fin_s {r : ℕ} (F : Fin (r + 1) → ℝ) :
    ∑ k₁ : Fin r, (F k₁.castSucc - F k₁.succ) = F 0 - F (Fin.last r) := by
  induction r with
  | zero => simp [Fin.last]
  | succ r ih =>
    have hcs (i : Fin r) : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
    simp_rw [Fin.sum_univ_castSucc, hcs, ih (fun j ↦ F j.castSucc)]
    change (F 0 - F (Fin.last r).castSucc) +
        (F (Fin.last r).castSucc - F (Fin.last (r + 1))) = F 0 - F (Fin.last (r + 1))
    ring

private lemma sum_sub_mul_m_eq_neg_sum {r : ℕ} (g : Fin (r + 1) → ℝ) (m : Fin (r + 2) → ℝ)
    (hg0 : g 0 = 0) (hm_last : m (Fin.last (r + 1)) = 0) :
    ∑ k₁ : Fin r, (g k₁.castSucc - g k₁.succ) * m k₁.succ.castSucc =
      -∑ k₁ : Fin r, g k₁.succ * (m k₁.succ.castSucc - m k₁.succ.succ) := by
  have htel := sum_telescope_fin_s (fun k : Fin (r + 1) ↦ g k * m k.succ)
  have hadd : ∑ k₁ : Fin r, (g k₁.castSucc - g k₁.succ) * m k₁.succ.castSucc +
      ∑ k₁ : Fin r, g k₁.succ * (m k₁.succ.castSucc - m k₁.succ.succ) =
      ∑ k₁ : Fin r, (g k₁.castSucc * m k₁.castSucc.succ - g k₁.succ * m k₁.succ.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    have hcs : k₁.castSucc.succ = k₁.succ.castSucc := Fin.ext (by simp)
    rw [hcs]; ring
  have hlast : (Fin.last r : Fin (r + 1)).succ = Fin.last (r + 1) := Fin.ext (by simp)
  rw [htel, hg0, zero_mul, hlast, hm_last, mul_zero, sub_zero] at hadd
  linarith

/-- Full total $t$-derivative of `t ↦ flPsi1 x y r (p_t t) (q_t t) (m_t t) β s t` at `t₀ ∈ Ioo 0 1`
for constant-norm families along boundary-pinned $C^1((0, 1)) \cap C([0, 1])$ trajectories. -/
theorem hasDerivAt_flPsi1_comp_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) {p_t q_t m_t : ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℝ → Fin r → ℝ}
    (β s : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hp_cont : ContinuousOn p_t (Icc 0 1))
    (hq_cont : ContinuousOn q_t (Icc 0 1))
    (hm_cont : ContinuousOn m_t (Icc 0 1))
    (hp0 : ∀ t ∈ Icc (0 : ℝ) 1, p_t t 0 = 1)
    (hq0 : ∀ t ∈ Icc (0 : ℝ) 1, q_t t 0 = 1)
    (hm0 : ∀ t ∈ Icc (0 : ℝ) 1, m_t t 0 = 1)
    (hp_last : ∀ t ∈ Icc (0 : ℝ) 1, p_t t (Fin.last (r + 1)) = 0)
    (hq_last : ∀ t ∈ Icc (0 : ℝ) 1, q_t t (Fin.last (r + 1)) = 0)
    (hm_last : ∀ t ∈ Icc (0 : ℝ) 1, m_t t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t t k₁.succ.castSucc)
    (hp_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ p_t v k₁.succ.castSucc) (p' u k₁) u)
    (hq_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ q_t v k₁.succ.castSucc) (q' u k₁) u)
    (hm_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ m_t v k₁.succ.castSucc) (m' u k₁) u)
    (hp'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ p' u k₁) (Ioo 0 1))
    (hq'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ q' u k₁) (Ioo 0 1))
    (hm'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ m' u k₁) (Ioo 0 1))
    (hstepA : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc * q_t t₀ k.castSucc - p_t t₀ k.succ * q_t t₀ k.succ ∨
        (fun u ↦ p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ) =ᶠ[𝓝 t₀] 0)
    (hstepB : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc - p_t t₀ k.succ ∨
        (fun u ↦ p_t u k.castSucc - p_t u k.succ) =ᶠ[𝓝 t₀] 0)
    (hstepC : ∀ k : Fin (r + 1),
      0 < q_t t₀ k.castSucc - q_t t₀ k.succ ∨
        (fun u ↦ q_t u k.castSucc - q_t u k.succ) =ᶠ[𝓝 t₀] 0) :
    HasDerivAt (fun t ↦ flPsi1 x y r (p_t t) (q_t t) (m_t t) β s t)
      ((Real.sign s * β / (2 * √(n : ℝ))) *
          (∑ k₁ : Fin (r + 1), flPhiLevel x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) +
        (∑ k₁ : Fin r, p' t₀ k₁ * flPsi1DerivP x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) +
        (∑ k₁ : Fin r, q' t₀ k₁ * flPsi1DerivQ x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) +
        (∑ k₁ : Fin r, m' t₀ k₁ * flPsi1DerivM x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁))
      t₀ := by
  set δ₀ : ℝ := min t₀ (1 - t₀) / 2
  have hδ₀ : 0 < δ₀ := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  have hK_sub_Ioo : Icc (t₀ - δ₀) (t₀ + δ₀) ⊆ Ioo 0 1 := fun u hu ↦ by
    dsimp only [δ₀] at hu
    exact ⟨by linarith [min_le_left t₀ (1 - t₀), hu.1, ht₀.1],
      by linarith [min_le_right t₀ (1 - t₀), hu.2, ht₀.2]⟩
  have hA_rad : ∀ k : Fin (r + 1), ∃ ηk > 0,
      0 < p_t t₀ k.castSucc * q_t t₀ k.castSucc - p_t t₀ k.succ * q_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ ηk,
          p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ = 0 := fun k ↦ by
    rcases hstepA k with hpos | hev
    · exact ⟨1, zero_lt_one, Or.inl hpos⟩
    · obtain ⟨ηk, hηk, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      exact ⟨ηk, hηk, Or.inr hball⟩
  have hB_rad : ∀ k : Fin (r + 1), ∃ ηk > 0,
      0 < p_t t₀ k.castSucc - p_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ ηk, p_t u k.castSucc - p_t u k.succ = 0 := fun k ↦ by
    rcases hstepB k with hpos | hev
    · exact ⟨1, zero_lt_one, Or.inl hpos⟩
    · obtain ⟨ηk, hηk, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      exact ⟨ηk, hηk, Or.inr hball⟩
  have hC_rad : ∀ k : Fin (r + 1), ∃ ηk > 0,
      0 < q_t t₀ k.castSucc - q_t t₀ k.succ ∨
        ∀ u ∈ Metric.ball t₀ ηk, q_t u k.castSucc - q_t u k.succ = 0 := fun k ↦ by
    rcases hstepC k with hpos | hev
    · exact ⟨1, zero_lt_one, Or.inl hpos⟩
    · obtain ⟨ηk, hηk, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      exact ⟨ηk, hηk, Or.inr hball⟩
  choose ηA hηA hA_b using hA_rad
  choose ηB hηB hB_b using hB_rad
  choose ηC hηC hC_b using hC_rad
  have hne_r1 : (Finset.univ : Finset (Fin (r + 1))).Nonempty := Finset.univ_nonempty
  set η₀ : ℝ := min δ₀ (Finset.univ.inf' hne_r1 fun k ↦ min (ηA k) (min (ηB k) (ηC k)))
  have hη₀ : 0 < η₀ := lt_min hδ₀
    ((Finset.lt_inf'_iff hne_r1).mpr fun k _ ↦ lt_min (hηA k) (lt_min (hηB k) (hηC k)))
  have hball_K : Metric.ball t₀ η₀ ⊆ Icc (t₀ - δ₀) (t₀ + δ₀) := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hle : η₀ ≤ δ₀ := min_le_left _ _
    exact ⟨by linarith [neg_lt_of_abs_lt hu], by linarith [lt_of_abs_lt hu]⟩
  have hball_Ioo : Metric.ball t₀ η₀ ⊆ Ioo 0 1 := fun _ hu ↦ hK_sub_Ioo (hball_K hu)
  have hball_Icc : Metric.ball t₀ η₀ ⊆ Icc 0 1 := fun _ hu ↦ Ioo_subset_Icc_self (hball_Ioo hu)
  obtain ⟨m_lo, M_m, hm_lo_pos, hm_lo_le, hm_le_M⟩ :
      ∃ m_lo M_m : ℝ, 0 < m_lo ∧
        (∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, m_lo ≤ m_t u k₁.succ.castSucc) ∧
        (∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, m_t u k₁.succ.castSucc ≤ M_m) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact ⟨1, 1, zero_lt_one, fun _ _ k₁ ↦ Fin.elim0 k₁, fun _ _ k₁ ↦ Fin.elim0 k₁⟩
    · have hne_r : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
      have hm_vec_cont : ContinuousOn (fun u ↦ fun k₁ : Fin r ↦ m_t u k₁.succ.castSucc)
          (Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        continuousOn_pi.mpr fun k₁ ↦
          (continuous_apply k₁.succ.castSucc).comp_continuousOn
            (hm_cont.mono (hK_sub_Ioo.trans Ioo_subset_Icc_self))
      obtain ⟨M_m, hM_m⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_vec_cont
      have hmin_c : ContinuousOn
          (fun u ↦ Finset.univ.inf' hne_r (fun k₁ : Fin r ↦ m_t u k₁.succ.castSucc))
          (Icc (t₀ - δ₀) (t₀ + δ₀)) := by
        have h : ∀ S : Finset (Fin r), ∀ hS : S.Nonempty,
            ContinuousOn (fun u ↦ S.inf' hS (fun k₁ : Fin r ↦ m_t u k₁.succ.castSucc))
              (Icc (t₀ - δ₀) (t₀ + δ₀)) := by
          intro S; induction S using Finset.induction_on with
          | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
          | @insert i S _ ih =>
            intro _; rcases S.eq_empty_or_nonempty with rfl | hSne
            · simp_rw [Finset.insert_empty, Finset.inf'_singleton]
              exact (continuous_apply i).comp_continuousOn hm_vec_cont
            · simp_rw [Finset.inf'_insert hSne]
              exact ((continuous_apply i).comp_continuousOn hm_vec_cont).inf (ih hSne)
        exact h Finset.univ hne_r
      have hne_K : (Icc (t₀ - δ₀) (t₀ + δ₀)).Nonempty := ⟨t₀, by linarith, by linarith⟩
      obtain ⟨u_min, hu_min, h_isMin⟩ := isCompact_Icc.exists_isMinOn hne_K hmin_c
      refine ⟨Finset.univ.inf' hne_r (fun k₁ : Fin r ↦ m_t u_min k₁.succ.castSucc), M_m,
        (Finset.lt_inf'_iff hne_r).mpr fun k₁ _ ↦
          hm_pos u_min (Ioo_subset_Icc_self (hK_sub_Ioo hu_min)) k₁,
        fun u hu k₁ ↦ (h_isMin (hball_K hu)).trans (Finset.inf'_le _ (Finset.mem_univ k₁)),
        fun u hu k₁ ↦ (le_abs_self _).trans ((Real.norm_eq_abs _) ▸
          (norm_le_pi_norm (fun j : Fin r ↦ m_t u j.succ.castSucc) k₁).trans
            (hM_m u (hball_K hu)))⟩
  have hbnd_on (f' : ℝ → Fin r → ℝ) (hf' : ∀ k₁, ContinuousOn (fun u ↦ f' u k₁) (Ioo 0 1)) :
      ∃ C, ∀ u ∈ Metric.ball t₀ η₀, ∀ k₁ : Fin r, |f' u k₁| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_pi.mpr fun k₁ ↦ (hf' k₁).mono hK_sub_Ioo)
    exact ⟨C, fun u hu k₁ ↦ (Real.norm_eq_abs _) ▸
      (norm_le_pi_norm (f' u) k₁).trans (hC u (hball_K hu))⟩
  have hd_psi := hasDerivAt_flPsi_comp x y r β s ht₀ hη₀ hm_lo_pos
    (fun u hu ↦ hp0 u (hball_Icc hu)) (fun u hu ↦ hq0 u (hball_Icc hu))
    (fun u hu ↦ hm0 u (hball_Icc hu)) (fun u hu ↦ hp_last u (hball_Icc hu))
    (fun u hu ↦ hq_last u (hball_Icc hu)) (fun u hu ↦ hm_last u (hball_Icc hu))
    hm_lo_le hm_le_M
    (fun k₁ u hu ↦ hp_d k₁ u (hball_Ioo hu))
    (fun k₁ u hu ↦ hq_d k₁ u (hball_Ioo hu))
    (fun k₁ u hu ↦ hm_d k₁ u (hball_Ioo hu))
    (hbnd_on p' hp'_cont) (hbnd_on q' hq'_cont) (hbnd_on m' hm'_cont)
    (fun k ↦ (hA_b k).imp id fun h0 u hu ↦ h0 u
      (Metric.ball_subset_ball ((min_le_right _ _).trans
        ((Finset.inf'_le _ (Finset.mem_univ k)).trans (min_le_left _ _))) hu))
    (fun k ↦ (hB_b k).imp id fun h0 u hu ↦ h0 u
      (Metric.ball_subset_ball ((min_le_right _ _).trans
        ((Finset.inf'_le _ (Finset.mem_univ k)).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) hu))
    (fun k ↦ (hC_b k).imp id fun h0 u hu ↦ h0 u
      (Metric.ball_subset_ball ((min_le_right _ _).trans
        ((Finset.inf'_le _ (Finset.mem_univ k)).trans
          ((min_le_right _ _).trans (min_le_right _ _)))) hu))
  set p'_ext : Fin (r + 1) → ℝ := fun j ↦
    if hj : j.val = 0 then 0 else p' t₀ ⟨j.val - 1, by omega⟩
  set q'_ext : Fin (r + 1) → ℝ := fun j ↦
    if hj : j.val = 0 then 0 else q' t₀ ⟨j.val - 1, by omega⟩
  have hp_ext_d (j : Fin (r + 1)) : HasDerivAt (fun v ↦ p_t v j.castSucc) (p'_ext j) t₀ := by
    dsimp only [p'_ext]; by_cases hj : j.val = 0
    · have hjeq : j.castSucc = 0 := Fin.ext (by simp [hj])
      simp only [hj, ↓reduceDIte]
      exact (hasDerivAt_const t₀ 1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun v hv ↦ by
          rw [hjeq]; exact hp0 v (Ioo_subset_Icc_self hv))
    · simp only [hj, ↓reduceDIte]
      have hjeq : j.castSucc = (⟨j.val - 1, by omega⟩ : Fin r).succ.castSucc :=
        Fin.ext (by simp; omega)
      exact (hp_d ⟨j.val - 1, by omega⟩ t₀ ht₀).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by rw [← hjeq])
  have hq_ext_d (j : Fin (r + 1)) : HasDerivAt (fun v ↦ q_t v j.castSucc) (q'_ext j) t₀ := by
    dsimp only [q'_ext]; by_cases hj : j.val = 0
    · have hjeq : j.castSucc = 0 := Fin.ext (by simp [hj])
      simp only [hj, ↓reduceDIte]
      exact (hasDerivAt_const t₀ 1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun v hv ↦ by
          rw [hjeq]; exact hq0 v (Ioo_subset_Icc_self hv))
    · simp only [hj, ↓reduceDIte]
      have hjeq : j.castSucc = (⟨j.val - 1, by omega⟩ : Fin r).succ.castSucc :=
        Fin.ext (by simp; omega)
      exact (hq_d ⟨j.val - 1, by omega⟩ t₀ ht₀).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by rw [← hjeq])
  set g : Fin (r + 1) → ℝ := fun j ↦
    p'_ext j * q_t t₀ j.castSucc + p_t t₀ j.castSucc * q'_ext j
  have hg0 : g 0 = 0 := by simp [g, p'_ext, q'_ext]
  have hg_succ (k₁ : Fin r) : g k₁.succ =
      p' t₀ k₁ * q_t t₀ k₁.succ.castSucc + p_t t₀ k₁.succ.castSucc * q' t₀ k₁ := by
    dsimp only [g, p'_ext, q'_ext]
    have hne : k₁.succ.val ≠ 0 := Nat.succ_ne_zero _
    simp only [hne, ↓reduceDIte]
    have hk_eq : (⟨k₁.succ.val - 1, by omega⟩ : Fin r) = k₁ := Fin.ext (by simp)
    rw [hk_eq]
  have hd_pref : HasDerivAt
      (fun u ↦ ∑ k : Fin (r + 1),
        (p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ) * m_t u k.succ)
      ((∑ k₁ : Fin r,
          (p_t t₀ k₁.castSucc.castSucc * q_t t₀ k₁.castSucc.castSucc -
            p_t t₀ k₁.succ.castSucc * q_t t₀ k₁.succ.castSucc) * m' t₀ k₁) -
        ∑ k₁ : Fin r,
          (p' t₀ k₁ * q_t t₀ k₁.succ.castSucc + p_t t₀ k₁.succ.castSucc * q' t₀ k₁) *
            (m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ)) t₀ := by
    have hev_sum : (fun u ↦ ∑ k : Fin (r + 1),
          (p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ) *
            m_t u k.succ) =ᶠ[𝓝 t₀]
        fun u ↦ ∑ k₁ : Fin r,
          (p_t u k₁.castSucc.castSucc * q_t u k₁.castSucc.castSucc -
            p_t u k₁.succ.castSucc * q_t u k₁.succ.castSucc) * m_t u k₁.succ.castSucc := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with u hu
      rw [Fin.sum_univ_castSucc]
      have hml : m_t u (Fin.last r).succ = 0 := hm_last u (Ioo_subset_Icc_self hu)
      rw [hml, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hcs : k₁.castSucc.succ = k₁.succ.castSucc := Fin.ext (by simp)
      rw [hcs]
    refine ((HasDerivAt.fun_sum fun k₁ _ ↦
      ((((hp_ext_d k₁.castSucc).fun_mul (hq_ext_d k₁.castSucc)).fun_sub
        ((hp_ext_d k₁.succ).fun_mul (hq_ext_d k₁.succ))).fun_mul
          (hm_d k₁ t₀ ht₀))).congr_deriv ?_).congr_of_eventuallyEq hev_sum
    simp_rw [Finset.sum_add_distrib]
    have hfold : (∑ x : Fin r,
        (p'_ext x.castSucc * q_t t₀ x.castSucc.castSucc +
            p_t t₀ x.castSucc.castSucc * q'_ext x.castSucc -
          (p'_ext x.succ * q_t t₀ x.succ.castSucc +
            p_t t₀ x.succ.castSucc * q'_ext x.succ)) * m_t t₀ x.succ.castSucc) =
        ∑ k₁ : Fin r, (g k₁.castSucc - g k₁.succ) * m_t t₀ k₁.succ.castSucc := rfl
    rw [hfold, sum_sub_mul_m_eq_neg_sum g (m_t t₀) hg0 (hm_last t₀ (Ioo_subset_Icc_self ht₀))]
    simp_rw [hg_succ]
    ring
  have hev_psi1 : (fun u ↦ flPsi1 x y r (p_t u) (q_t u) (m_t u) β s u) =ᶠ[𝓝 t₀]
      fun u ↦ -(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          (∑ k : Fin (r + 1),
            (p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ) * m_t u k.succ) +
        flPsi x y r (p_t u) (q_t u) (m_t u) β s u := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with u hu
    exact flPsi1_eq_of_constNorm x y hx hy r _ _ _ β s u (hm_pos u (Ioo_subset_Icc_self hu))
  refine (((hd_pref.const_mul (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2)).add
    hd_psi).congr_deriv ?_).congr_of_eventuallyEq hev_psi1
  have hm₀_pos := hm_pos t₀ (Ioo_subset_Icc_self ht₀)
  have hnp : flNormProd x y = fun _ _ ↦ cX ^ 2 * cY ^ 2 := by
    ext; simp only [flNormProd_def, hx, hy]; ring
  have hnorm_lvl (k₁ : Fin r) :
      flGammaLevelExpect x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁.succ
        (fun q₁ q₂ ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
      cX ^ 2 * cY ^ 2 := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦
        vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) =
      flNormProd x y := by ext; rw [flNormProd_def]
    rw [heq, hnp, flGammaLevelExpect_const x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁.succ hm₀_pos]
  have hP_term (k₁ : Fin r) :
      flPsi1DerivP x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ =
        (Real.sign s * s * β / (2 * √(n : ℝ))) *
          ((m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ) * q_t t₀ k₁.succ.castSucc *
            (cX ^ 2 * cY ^ 2) + flPhiP x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦ vecNorm (x q₁.1) * vecNorm (x q₂.1) *
        (q_t t₀ k₁.succ.castSucc * vecNorm (y q₁.2) * vecNorm (y q₂.2) -
          vecDot (y q₂.2) (y q₁.2))) =
        fun q₁ q₂ ↦ q_t t₀ k₁.succ.castSucc *
          (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) +
          (-1) * (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecDot (y q₂.2) (y q₁.2)) := by
      ext; ring
    rw [flPsi1DerivP_def, flPhiP_def, heq,
      flGammaLevelExpect_add_s x y r _ _ _ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_smul_s, flGammaLevelExpect_smul_s, hnorm_lvl k₁]; ring
  have hQ_term (k₁ : Fin r) :
      flPsi1DerivQ x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ =
        (Real.sign s * s * β / (2 * √(n : ℝ))) *
          ((m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ) * p_t t₀ k₁.succ.castSucc *
            (cX ^ 2 * cY ^ 2) + flPhiQ x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) := by
    have heq : (fun q₁ q₂ : Fin l × Fin l ↦ vecNorm (y q₁.2) * vecNorm (y q₂.2) *
        (p_t t₀ k₁.succ.castSucc * vecNorm (x q₁.1) * vecNorm (x q₂.1) -
          vecDot (x q₂.1) (x q₁.1))) =
        fun q₁ q₂ ↦ p_t t₀ k₁.succ.castSucc *
          (vecNorm (x q₁.1) * vecNorm (x q₂.1) * vecNorm (y q₁.2) * vecNorm (y q₂.2)) +
          (-1) * (vecNorm (y q₁.2) * vecNorm (y q₂.2) * vecDot (x q₁.1) (x q₂.1)) := by
      ext q₁ q₂; rw [vecDot_comm (x q₂.1) (x q₁.1)]; ring
    rw [flPsi1DerivQ_def, flPhiQ_def, heq,
      flGammaLevelExpect_add_s x y r _ _ _ β s t₀ k₁.succ hm₀_pos,
      flGammaLevelExpect_smul_s, flGammaLevelExpect_smul_s, hnorm_lvl k₁]; ring
  have hM_term (k₁ : Fin r) :
      flPsi1DerivM x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ =
        -(Real.sign s * s * β / (2 * √(n : ℝ))) * (cX ^ 2 * cY ^ 2) *
          (p_t t₀ k₁.castSucc.castSucc * q_t t₀ k₁.castSucc.castSucc -
            p_t t₀ k₁.succ.castSucc * q_t t₀ k₁.succ.castSucc) +
          flPsiMDeriv x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ := by
    rw [flPsi1DerivM_def, hnp,
      flGammaLevelExpectExt_const x y r _ _ _ β s t₀ k₁.castSucc.castSucc hm₀_pos,
      flGammaLevelExpectExt_const x y r _ _ _ β s t₀ k₁.succ.castSucc hm₀_pos]; ring
  simp_rw [hP_term, hQ_term, hM_term, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have h1 : (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
      ∑ k₁ : Fin r, (p_t t₀ k₁.castSucc.castSucc * q_t t₀ k₁.castSucc.castSucc -
        p_t t₀ k₁.succ.castSucc * q_t t₀ k₁.succ.castSucc) * m' t₀ k₁) =
      ∑ k₁ : Fin r, m' t₀ k₁ * (-(Real.sign s * s * β / (2 * √(n : ℝ))) * (cX ^ 2 * cY ^ 2) *
        (p_t t₀ k₁.castSucc.castSucc * q_t t₀ k₁.castSucc.castSucc -
          p_t t₀ k₁.succ.castSucc * q_t t₀ k₁.succ.castSucc)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (-(Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
      ∑ k₁ : Fin r, (p' t₀ k₁ * q_t t₀ k₁.succ.castSucc + p_t t₀ k₁.succ.castSucc * q' t₀ k₁) *
        (m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ)) =
      -(∑ k₁ : Fin r, p' t₀ k₁ * ((Real.sign s * s * β / (2 * √(n : ℝ))) *
          ((m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ) * q_t t₀ k₁.succ.castSucc *
            (cX ^ 2 * cY ^ 2))) +
        ∑ k₁ : Fin r, q' t₀ k₁ * ((Real.sign s * s * β / (2 * √(n : ℝ))) *
          ((m_t t₀ k₁.succ.castSucc - m_t t₀ k₁.succ.succ) * p_t t₀ k₁.succ.castSucc *
            (cX ^ 2 * cY ^ 2)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [← Finset.mul_sum] at h1 h2 ⊢
  linarith [h1, h2]

/-- Along any trajectory satisfying the stationarity system at `t₀ ∈ Ioo 0 1`,
the total $t$-derivative of `flPsi1` reduces to the pure overlap-fluctuation sum
$\frac{\mathrm{sign}(s) \beta}{2\sqrt{n}} \sum_{k_1=1}^{r+1} \phi_{k_1}^{(r)}$. -/
theorem hasDerivAt_flPsi1_of_stationary {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) {p_t q_t m_t : ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℝ → Fin r → ℝ}
    (β s : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hp_cont : ContinuousOn p_t (Icc 0 1))
    (hq_cont : ContinuousOn q_t (Icc 0 1))
    (hm_cont : ContinuousOn m_t (Icc 0 1))
    (hp0 : ∀ t ∈ Icc (0 : ℝ) 1, p_t t 0 = 1)
    (hq0 : ∀ t ∈ Icc (0 : ℝ) 1, q_t t 0 = 1)
    (hm0 : ∀ t ∈ Icc (0 : ℝ) 1, m_t t 0 = 1)
    (hp_last : ∀ t ∈ Icc (0 : ℝ) 1, p_t t (Fin.last (r + 1)) = 0)
    (hq_last : ∀ t ∈ Icc (0 : ℝ) 1, q_t t (Fin.last (r + 1)) = 0)
    (hm_last : ∀ t ∈ Icc (0 : ℝ) 1, m_t t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t t k₁.succ.castSucc)
    (hp_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ p_t v k₁.succ.castSucc) (p' u k₁) u)
    (hq_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ q_t v k₁.succ.castSucc) (q' u k₁) u)
    (hm_d : ∀ k₁ : Fin r, ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v ↦ m_t v k₁.succ.castSucc) (m' u k₁) u)
    (hp'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ p' u k₁) (Ioo 0 1))
    (hq'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ q' u k₁) (Ioo 0 1))
    (hm'_cont : ∀ k₁ : Fin r, ContinuousOn (fun u ↦ m' u k₁) (Ioo 0 1))
    (hstepA : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc * q_t t₀ k.castSucc - p_t t₀ k.succ * q_t t₀ k.succ ∨
        (fun u ↦ p_t u k.castSucc * q_t u k.castSucc - p_t u k.succ * q_t u k.succ) =ᶠ[𝓝 t₀] 0)
    (hstepB : ∀ k : Fin (r + 1),
      0 < p_t t₀ k.castSucc - p_t t₀ k.succ ∨
        (fun u ↦ p_t u k.castSucc - p_t u k.succ) =ᶠ[𝓝 t₀] 0)
    (hstepC : ∀ k : Fin (r + 1),
      0 < q_t t₀ k.castSucc - q_t t₀ k.succ ∨
        (fun u ↦ q_t u k.castSucc - q_t u k.succ) =ᶠ[𝓝 t₀] 0)
    (hstat_p : ∀ k₁ : Fin r, flPsi1DerivP x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ = 0)
    (hstat_q : ∀ k₁ : Fin r, flPsi1DerivQ x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ = 0)
    (hstat_m : ∀ k₁ : Fin r, flPsi1DerivM x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁ = 0) :
    HasDerivAt (fun t ↦ flPsi1 x y r (p_t t) (q_t t) (m_t t) β s t)
      ((Real.sign s * β / (2 * √(n : ℝ))) *
        ∑ k₁ : Fin (r + 1), flPhiLevel x y r (p_t t₀) (q_t t₀) (m_t t₀) β s t₀ k₁) t₀ := by
  refine (hasDerivAt_flPsi1_comp_of_constNorm x y hx hy r β s ht₀ hp_cont hq_cont hm_cont
    hp0 hq0 hm0 hp_last hq_last hm_last hm_pos hp_d hq_d hm_d hp'_cont hq'_cont hm'_cont
    hstepA hstepB hstepC).congr_deriv ?_
  simp [hstat_p, hstat_q, hstat_m]

/-- **Theorem 3**: along solutions of stationarity system with $\bar{\mathbf{p}}_0(t) =
\bar{\mathbf{q}}_0(t) = \bar{\mathbf{m}}_0(t)
= 1$, $\bar{\mathbf{p}}_{r+1}(t) = \bar{\mathbf{q}}_{r+1}(t) = \bar{\mathbf{m}}_{r+1}(t) = 0$,
$\bar{\mathbf{m}}_1(t) \to 1$, and vanishing single-channel overlap fluctuations as $n \to \infty$,
$\psi_1(t) - \psi_1(0) \to 0$ and $\psi_1(t) - \psi_1(1) \to 0$ for every $t \in [0, 1]$. -/
theorem thm3_stationarized_flPsi1_tendsto (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    {r : ℕ} (hr : 0 < r) (β : ℕ → ℝ) (s : ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {cX cY : ℕ → ℝ} (hx : ∀ᶠ n in atTop, ∀ i, vecNorm (x n i) = cX n)
    (hy : ∀ᶠ n in atTop, ∀ i, vecNorm (y n i) = cY n)
    (hnorm_bnd : ∃ C_norm, ∀ᶠ n in atTop, cX n ≤ C_norm ∧ cY n ≤ C_norm)
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℕ → ℝ → Fin r → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 1)) = 0 ∧ q_t n t (Fin.last (r + 1)) = 0 ∧
      m_t n t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin r,
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 1),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin r,
      flPsi1DerivP (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, hr⟩ : Fin r).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin r,
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) *
          √(flOverlapVarY (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) ≤
          δ_ov n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦
        flPsi1 (x n) (y n) r (p_t n t) (q_t n t) (m_t n t) (β n) s t -
          flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        flPsi1 (x n) (y n) r (p_t n t) (q_t n t) (m_t n t) (β n) s t -
          flPsi1 (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1) atTop (𝓝 0) := by
  obtain ⟨C_norm', hC_norm'⟩ := hnorm_bnd
  obtain ⟨C_β', hC_β'⟩ := hβ_bnd
  obtain ⟨δ_m, hδ_m_lim, hδ_m⟩ := hm1_lim
  obtain ⟨δ_ov, hδ_ov_lim, hδ_ov⟩ := hov_lim
  set C_norm := max C_norm' 0
  set C_β := max C_β' 0
  have hCn0 : 0 ≤ C_norm := le_max_right _ _
  have hCβ0 : 0 ≤ C_β := le_max_right _ _
  set ε : ℕ → ℝ := fun n ↦
    (C_β / 2) * (4 * |s| * C_norm ^ 4 * max (δ_m n) 0 + (r : ℝ) * |s| * max (δ_ov n) 0)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hm0' : Tendsto (fun n ↦ max (δ_m n) 0) atTop (𝓝 0) := by
      simpa using hδ_m_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hov0' : Tendsto (fun n ↦ max (δ_ov n) 0) atTop (𝓝 0) := by
      simpa using hδ_ov_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hz : (C_β / 2) * (4 * |s| * C_norm ^ 4 * 0 + (r : ℝ) * |s| * 0) = 0 := by ring
    exact hz ▸ ((hm0'.const_mul _).add (hov0'.const_mul _)).const_mul (C_β / 2)
  have hdiff_zero (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n ↦
        flPsi1 (x n) (y n) r (p_t n u) (q_t n u) (m_t n u) (β n) s u -
          flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hε_lim
    filter_upwards [hx, hy, hC_norm', hC_β', hcont, hbnd_pin, hm_pos, hderiv, hsteps, hstat,
      hδ_m, hδ_ov] with n hxn hyn hCn hCβ hc hb hmp hd hst hst0 hdm hdov
    rw [Real.norm_eq_abs]
    have hε0 : 0 ≤ ε n := by dsimp [ε]; positivity
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [sub_self, abs_zero]; exact hε0
    · set f : ℝ → ℝ := fun v ↦ flPsi1 (x n) (y n) r (p_t n v) (q_t n v) (m_t n v) (β n) s v
      set f' : ℝ → ℝ := fun v ↦ (Real.sign s * β n / (2 * √(n : ℝ))) *
        ∑ k₁ : Fin (r + 1), flPhiLevel (x n) (y n) r (p_t n v) (q_t n v) (m_t n v) (β n) s v k₁
      have hf_cont : ContinuousOn f (Icc 0 u) :=
        (continuousOn_flPsi1_traj_of_constNorm (x n) (y n) hxn hyn r (β n) s
          hc.1 hc.2.1 hc.2.2 hmp).mono (Icc_subset_Icc_right hu.2)
      have hf_deriv : ∀ v ∈ Ioo 0 u, HasDerivAt f (f' v) v := fun v hv ↦ by
        have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_le hu.2⟩
        exact hasDerivAt_flPsi1_of_stationary (x n) (y n) hxn hyn r (β n) s hv1
          hc.1 hc.2.1 hc.2.2 (fun w hw ↦ (hb w hw).1) (fun w hw ↦ (hb w hw).2.1)
          (fun w hw ↦ (hb w hw).2.2.1) (fun w hw ↦ (hb w hw).2.2.2.1)
          (fun w hw ↦ (hb w hw).2.2.2.2.1) (fun w hw ↦ (hb w hw).2.2.2.2.2) hmp
          (fun k₁ w hw ↦ ((hd k₁).1 w hw).1) (fun k₁ w hw ↦ ((hd k₁).1 w hw).2.1)
          (fun k₁ w hw ↦ ((hd k₁).1 w hw).2.2) (fun k₁ ↦ (hd k₁).2.1)
          (fun k₁ ↦ (hd k₁).2.2.1) (fun k₁ ↦ (hd k₁).2.2.2)
          (fun k ↦ (hst v hv1 k).1) (fun k ↦ (hst v hv1 k).2.1) (fun k ↦ (hst v hv1 k).2.2)
          (fun k₁ ↦ (hst0 v hv1 k₁).1) (fun k₁ ↦ (hst0 v hv1 k₁).2.1)
          (fun k₁ ↦ (hst0 v hv1 k₁).2.2)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hu_pos hf_cont hf_deriv
      have hc1 : c ∈ Ioo (0 : ℝ) 1 := ⟨hc_mem.1, hc_mem.2.trans_le hu.2⟩
      have hslope : f u - f 0 = u * f' c := by
        rw [sub_zero] at hc_eq; field_simp [hu_pos.ne'] at hc_eq; linarith
      have hcX0 : 0 ≤ cX n := hxn ⟨0, NeZero.pos _⟩ ▸ vecNorm_nonneg _
      have hcY0 : 0 ≤ cY n := hyn ⟨0, NeZero.pos _⟩ ▸ vecNorm_nonneg _
      have hcX_le : cX n ≤ C_norm := hCn.1.trans (le_max_left _ _)
      have hcY_le : cY n ≤ C_norm := hCn.2.trans (le_max_left _ _)
      have hcXY_pow : (cX n) ^ 2 * (cY n) ^ 2 ≤ C_norm ^ 4 := by
        have h1 : (cX n) ^ 2 ≤ C_norm ^ 2 := pow_le_pow_left₀ hcX0 hcX_le 2
        have h2 : (cY n) ^ 2 ≤ C_norm ^ 2 := pow_le_pow_left₀ hcY0 hcY_le 2
        exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have hphi0 : |flPhiLevel (x n) (y n) r (p_t n c) (q_t n c) (m_t n c) (β n) s c 0| ≤
          4 * |s| * C_norm ^ 4 * max (δ_m n) 0 := by
        have h0 := abs_flPhiLevel_zero_le_of_constNorm (x n) (y n) hxn hyn r
          (p_t n c) (q_t n c) (m_t n c) (β n) s c
          (hb c (Ioo_subset_Icc_self hc1)).1 (hb c (Ioo_subset_Icc_self hc1)).2.1
          (hb c (Ioo_subset_Icc_self hc1)).2.2.1 (hmp c (Ioo_subset_Icc_self hc1))
        have hidx : (0 : Fin (r + 1)).succ = (⟨0, hr⟩ : Fin r).succ.castSucc := Fin.ext rfl
        rw [hidx] at h0
        have hm1_b : |1 - m_t n c (⟨0, hr⟩ : Fin r).succ.castSucc| ≤ max (δ_m n) 0 :=
          (hdm c hc1).trans (le_max_left _ _)
        calc |flPhiLevel (x n) (y n) r (p_t n c) (q_t n c) (m_t n c) (β n) s c 0|
            ≤ 4 * |s| * ((cX n) ^ 2 * (cY n) ^ 2) *
                |1 - m_t n c (⟨0, hr⟩ : Fin r).succ.castSucc| := by linarith
          _ ≤ 4 * |s| * C_norm ^ 4 * max (δ_m n) 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcXY_pow (by positivity)) hm1_b
                (abs_nonneg _) (by positivity)
      have hphi_succ (k₁ : Fin r) :
          |flPhiLevel (x n) (y n) r (p_t n c) (q_t n c) (m_t n c) (β n) s c k₁.succ| ≤
            |s| * max (δ_ov n) 0 := by
        have hk := abs_flPhiLevel_le_sqrt_flOverlapVar (x n) (y n) r (p_t n c) (q_t n c) (m_t n c)
          (β n) s c k₁.succ (hmp c (Ioo_subset_Icc_self hc1))
        rw [mul_assoc |s|, mul_assoc |s|] at hk
        exact hk.trans (mul_le_mul_of_nonneg_left ((hdov c hc1 k₁).trans (le_max_left _ _))
          (abs_nonneg s))
      have hsum_phi : |∑ k₁ : Fin (r + 1),
          flPhiLevel (x n) (y n) r (p_t n c) (q_t n c) (m_t n c) (β n) s c k₁| ≤
          4 * |s| * C_norm ^ 4 * max (δ_m n) 0 + (r : ℝ) * |s| * max (δ_ov n) 0 := by
        rw [Fin.sum_univ_succ]
        refine (abs_add_le _ _).trans (add_le_add hphi0 ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum fun k₁ _ ↦ hphi_succ k₁).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have hpref : |Real.sign s * β n / (2 * √(n : ℝ))| ≤ C_β / 2 := by
        have hsign : |Real.sign s| ≤ 1 := by
          rcases lt_trichotomy s 0 with hs | rfl | hs
          · simp [Real.sign_of_neg hs]
          · simp
          · simp [Real.sign_of_pos hs]
        have h1 : |Real.sign s * β n / (2 * √(n : ℝ))| =
            (|Real.sign s| * (|β n| / √(n : ℝ))) / 2 := by
          rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √(n : ℝ))]
          ring
        rw [h1]
        have hβ1 : |Real.sign s| * (|β n| / √(n : ℝ)) ≤ C_β :=
          (mul_le_mul hsign (hCβ.trans (le_max_left _ _))
            (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).trans_eq (one_mul _)
        linarith
      have hf'c : |f' c| ≤ ε n := by
        dsimp only [f', ε]; rw [abs_mul]
        exact mul_le_mul hpref hsum_phi (abs_nonneg _) (by positivity)
      rw [show flPsi1 (x n) (y n) r (p_t n u) (q_t n u) (m_t n u) (β n) s u -
          flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0 = u * f' c from hslope,
        abs_mul, abs_of_pos hu_pos]
      exact (mul_le_mul hu.2 hf'c (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hdiff_zero t ht, ?_⟩
  simpa only [sub_sub_sub_cancel_right, sub_self] using
    (hdiff_zero t ht).sub (hdiff_zero 1 ⟨zero_le_one, le_rfl⟩)

/-- `limUnder atTop` formulation of **Theorem 3**: when
$\psi_1(0)$ converges as $n \to \infty$, $\lim_{n \to \infty} \psi_1(t) = \lim_{n \to \infty}
\psi_1(0) = \lim_{n \to \infty} \psi_1(1)$ for every $t \in [0, 1]$. -/
theorem thm3_stationarized_flPsi1_limUnder_eq (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    {r : ℕ} (hr : 0 < r) (β : ℕ → ℝ) (s : ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {cX cY : ℕ → ℝ} (hx : ∀ᶠ n in atTop, ∀ i, vecNorm (x n i) = cX n)
    (hy : ∀ᶠ n in atTop, ∀ i, vecNorm (y n i) = cY n)
    (hnorm_bnd : ∃ C_norm, ∀ᶠ n in atTop, cX n ≤ C_norm ∧ cY n ≤ C_norm)
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℕ → ℝ → Fin r → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 1)) = 0 ∧ q_t n t (Fin.last (r + 1)) = 0 ∧
      m_t n t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin r,
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 1),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin r,
      flPsi1DerivP (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, hr⟩ : Fin r).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin r,
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) *
          √(flOverlapVarY (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) ≤
          δ_ov n)
    {L : ℝ} (hL0 : Tendsto
      (fun n ↦ flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) atTop (𝓝 L))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    limUnder atTop (fun n ↦ flPsi1 (x n) (y n) r (p_t n t) (q_t n t) (m_t n t) (β n) s t) =
        limUnder atTop (fun n ↦ flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) ∧
      limUnder atTop (fun n ↦ flPsi1 (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) =
        limUnder atTop (fun n ↦ flPsi1 (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1) := by
  have ht0 := (thm3_stationarized_flPsi1_tendsto mSeq lSeq hr β s x y hx hy hnorm_bnd hβ_bnd
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim ht).1
  have h10 := (thm3_stationarized_flPsi1_tendsto mSeq lSeq hr β s x y hx hy hnorm_bnd hβ_bnd
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).1
  have hLt : Tendsto (fun n ↦ flPsi1 (x n) (y n) r (p_t n t) (q_t n t) (m_t n t) (β n) s t)
      atTop (𝓝 L) := by
    simpa only [sub_add_cancel, zero_add] using ht0.add hL0
  have hL1 : Tendsto (fun n ↦ flPsi1 (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1)
      atTop (𝓝 L) := by
    simpa only [sub_add_cancel, zero_add] using h10.add hL0
  rw [hLt.limUnder_eq, hL0.limUnder_eq, hL1.limUnder_eq]
  exact ⟨rfl, rfl⟩

/-! ### 4. Scalar-Channel Decoupling (`flPsiS`) and Corollary 1 -/

/-- Inner Gaussian amplitude vector $\sigma_{S, i}$ (`i : Fin r`) for the scalar-channel reduced
functional $\psi_S$ (`\label{eq:thm6eq2}`–`\label{eq:thm6eq4}`), omitting the $u^{(4)}$ channel. -/
noncomputable def flInnerSigmaS (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (α : Fin (flGaussDim mDim n)) : ℝ :=
  let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
  match (flGaussEquiv mDim n).symm α with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p k
  | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q k

lemma flInnerSigmaS_def (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ) (i : Fin r)
    (α : Fin (flGaussDim mDim n)) :
    flInnerSigmaS mDim n r p q t i α =
      let k : Fin (r + 1) := ⟨r - 1 - i.val, by omega⟩
      match (flGaussEquiv mDim n).symm α with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl ()) => 0
      | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p k
      | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q k := by rfl

/-- Outer quenched Gaussian amplitude vector for $\psi_S$ (`\label{eq:thm6eq2}`–
`\label{eq:thm6eq4}`), omitting the scalar $u^{(4)}$ channel. -/
noncomputable def flOuterWeightS (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (α : Fin (flGaussDim mDim n)) : ℝ :=
  match (flGaussEquiv mDim n).symm α with
  | Sum.inl _ => √t
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p (Fin.last r)
  | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q (Fin.last r)

lemma flOuterWeightS_def (mDim n r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (α : Fin (flGaussDim mDim n)) :
    flOuterWeightS mDim n r p q t α =
      match (flGaussEquiv mDim n).symm α with
      | Sum.inl _ => √t
      | Sum.inr (Sum.inl ()) => 0
      | Sum.inr (Sum.inr (Sum.inl _)) => √(1 - t) * flStepB r p (Fin.last r)
      | Sum.inr (Sum.inr (Sum.inr _)) => √(1 - t) * flStepC r q (Fin.last r) := by rfl

/-- Explicit scalar-channel reduced base energy $D_{0, S}^{(i_1, i_2)}$. -/
noncomputable def flBaseEnergyS {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ)
    (u2 : Fin (r + 1) → Fin mDim → ℝ) (h : Fin (r + 1) → Fin n → ℝ)
    (q_idx : Fin l × Fin l) : ℝ :=
  √t * bilinearHamiltonian G (x q_idx.1) (y q_idx.2) +
    √(1 - t) * vecNorm (x q_idx.1) *
      vecDot (y q_idx.2) (fun i ↦ ∑ k : Fin (r + 1), flStepB r p k * u2 k i) +
    √(1 - t) * vecNorm (y q_idx.2) *
      vecDot (fun j ↦ ∑ k : Fin (r + 1), flStepC r q k * h k j) (x q_idx.1)

lemma flBaseEnergyS_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (G : Matrix (Fin mDim) (Fin n) ℝ)
    (u2 : Fin (r + 1) → Fin mDim → ℝ) (h : Fin (r + 1) → Fin n → ℝ)
    (q_idx : Fin l × Fin l) :
    flBaseEnergyS x y r p q t G u2 h q_idx =
      √t * bilinearHamiltonian G (x q_idx.1) (y q_idx.2) +
        √(1 - t) * vecNorm (x q_idx.1) *
          vecDot (y q_idx.2) (fun i ↦ ∑ k : Fin (r + 1), flStepB r p k * u2 k i) +
        √(1 - t) * vecNorm (y q_idx.2) *
          vecDot (fun j ↦ ∑ k : Fin (r + 1), flStepC r q k * h k j) (x q_idx.1) := by rfl

/-- Exact decomposition of $D_{0, S}^{(i_1, i_2)}$ (`flBaseEnergyS`) as the
outer `cascadeShift` along `flOuterWeightS` plus the sum of the $r$ inner `cascadeShift`s along
`flInnerSigmaS`. -/
theorem flBaseEnergyS_eq_sum_cascadeShift {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q : Fin (r + 2) → ℝ) (t : ℝ)
    (zOuter : Fin (flGaussDim mDim n) → ℝ)
    (zInner : Fin r → Fin (flGaussDim mDim n) → ℝ) (q_idx : Fin l × Fin l) :
    let zLvl : Fin (r + 1) → Fin (flGaussDim mDim n) → ℝ := fun k ↦
      if hk : k.val < r then zInner ⟨r - 1 - k.val, by omega⟩ else zOuter
    flBaseEnergyS x y r p q t
      (Matrix.of fun i j ↦ zOuter (flGaussEquiv mDim n (Sum.inl (i, j))))
      (fun k i ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))
      (fun k j ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) q_idx =
      cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) zOuter q_idx +
        ∑ i : Fin r,
          cascadeShift (flBasisTable x y) (flInnerSigmaS mDim n r p q t i) (zInner i) q_idx := by
  intro zLvl
  set α₀ := flGaussEquiv mDim n (Sum.inr (Sum.inl ()))
  have h0 : flBaseEnergyS x y r p q t
      (Matrix.of fun i j ↦ zOuter (flGaussEquiv mDim n (Sum.inl (i, j))))
      (fun k i ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))
      (fun k j ↦ zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))))) q_idx =
      flBaseEnergy x y r p q t
        (Matrix.of fun i j ↦ Function.update zOuter α₀ 0 (flGaussEquiv mDim n (Sum.inl (i, j))))
        (fun k ↦ (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) α₀)
        (fun k i ↦ (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))))
        (fun k j ↦ (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))))
        q_idx := by
    have hneG (i : Fin mDim) (j : Fin n) : flGaussEquiv mDim n (Sum.inl (i, j)) ≠ α₀ :=
      (flGaussEquiv mDim n).injective.ne (by simp)
    have hneu2 (i : Fin mDim) : flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i))) ≠ α₀ :=
      (flGaussEquiv mDim n).injective.ne (by simp)
    have hneh (j : Fin n) : flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))) ≠ α₀ :=
      (flGaussEquiv mDim n).injective.ne (by simp)
    have hu4 (k : Fin (r + 1)) :
        (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) α₀ = 0 := by split_ifs <;> simp
    have hu2 (k : Fin (r + 1)) (i : Fin mDim) :
        (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) =
        zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) := by
      dsimp only [zLvl]; split_ifs <;> simp [Function.update_of_ne (hneu2 i)]
    have hh (k : Fin (r + 1)) (j : Fin n) :
        (if hk : k.val < r then Function.update (zInner ⟨r - 1 - k.val, by omega⟩) α₀ 0
          else Function.update zOuter α₀ 0) (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) =
        zLvl k (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) := by
      dsimp only [zLvl]; split_ifs <;> simp [Function.update_of_ne (hneh j)]
    simp only [flBaseEnergyS_def, flBaseEnergy_def, Function.update_of_ne (hneG _ _),
      hu4, hu2, hh, mul_zero, Finset.sum_const_zero]
    ring
  rw [h0, flBaseEnergy_eq_sum_cascadeShift x y r p q t
    (Function.update zOuter α₀ 0) (fun i ↦ Function.update (zInner i) α₀ 0) q_idx]
  congr 1
  · simp only [cascadeShift_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α = α₀
    · subst hα; simp [α₀, flOuterWeightS_def]
    · rw [Function.update_of_ne hα]
      have hw : flOuterWeight mDim n r p q t α = flOuterWeightS mDim n r p q t α := by
        simp only [flOuterWeight_def, flOuterWeightS_def]
        rcases h : (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
        · simp
        · exact absurd ((flGaussEquiv mDim n).symm_apply_eq.mp h) hα
        · simp
        · simp
      rw [hw]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cascadeShift_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α = α₀
    · subst hα; simp [α₀, flInnerSigmaS_def]
    · rw [Function.update_of_ne hα]
      have hw : flInnerSigma mDim n r p q t i α = flInnerSigmaS mDim n r p q t i α := by
        simp only [flInnerSigma_def, flInnerSigmaS_def]
        rcases h : (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
        · simp
        · exact absurd ((flGaussEquiv mDim n).symm_apply_eq.mp h) hα
        · simp
        · simp
      rw [hw]

/-- Scalar-channel reduced partition cascade $\zeta_{r, S}$ (`\label{eq:thm6eq2}`–
`\label{eq:thm6eq3}`). -/
noncomputable def flZetaS {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (z : Fin (flGaussDim mDim n) → ℝ) : ℝ :=
  liftedZeta (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
    (flInnerSigmaS mDim n r p q t)
    (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) z q_idx)

lemma flZetaS_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) (z : Fin (flGaussDim mDim n) → ℝ) :
    flZetaS x y r p q m β s t z =
      liftedZeta (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
        (flInnerSigmaS mDim n r p q t)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) z q_idx) := by
  rfl

/-- Scalar-channel reduced interpolating functional $\psi_S(\mathcal{X}, \mathcal{Y}, \mathbf{p},
\mathbf{q}, \mathbf{m}, \beta, s, t)$. -/
noncomputable def flPsiS {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
    liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
      (flInnerSigmaS mDim n r p q t)
      (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) z q_idx)
    ∂gaussVecCascade (flGaussDim mDim n)

lemma flPsiS_def {mDim n l : ℕ} (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ) :
    flPsiS x y r p q m β s t =
      (β * |s| * √(n : ℝ))⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigmaS mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n) := by rfl

/-- Equivalence of `flPsiS` with $\frac{1}{\beta |s| \sqrt{n} \mathbf{m}_r} \mathbb{E}[\log
\zeta_{r, S}]$. -/
theorem flPsiS_eq_log_flZetaS {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm0 : m 0 = 1) (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsiS x y r p q m β s t =
      (β * |s| * √(n : ℝ) * m ⟨r, by omega⟩)⁻¹ *
        ∫ z : Fin (flGaussDim mDim n) → ℝ,
          Real.log (flZetaS x y r p q m β s t z) ∂gaussVecCascade (flGaussDim mDim n) := by
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  have hpad : mPad (flCascadeM r m) 0 = m ⟨r, by omega⟩ := by simpa using mPad_flCascadeM hm0 0
  rw [flPsiS_def]
  have hcongr : (∫ z : Fin (flGaussDim mDim n) → ℝ,
        liftedCascade (flGaussDim mDim n) l β s (flBasisTable x y) r (flCascadeM r m)
          (flInnerSigmaS mDim n r p q t)
          (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q t) z q_idx)
        ∂gaussVecCascade (flGaussDim mDim n)) =
      (m ⟨r, by omega⟩)⁻¹ * ∫ z : Fin (flGaussDim mDim n) → ℝ,
        Real.log (flZetaS x y r p q m β s t z) ∂gaussVecCascade (flGaussDim mDim n) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only
      rw [← hpad, flZetaS_def, inv_mul_log_liftedZeta_eq_liftedCascade β s (flBasisTable x y) hmc])
  rw [hcongr, ← mul_assoc, mul_inv_rev, mul_inv_rev]; ring

/-- At $t = 0$, $\psi_S$ and $\psi$ coincide identically. -/
theorem flPsiS_zero_eq_flPsi_zero {mDim n l : ℕ} (x : Fin l → Fin n → ℝ)
    (y : Fin l → Fin mDim → ℝ) (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ) :
    flPsiS x y r p q m β s 0 = flPsi x y r p q m β s 0 := by
  have hσ : flInnerSigmaS mDim n r p q 0 = flInnerSigma mDim n r p q 0 := by
    ext i α; simp only [flInnerSigmaS_def, flInnerSigma_def]
    rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _)) <;> simp
  have ha : flOuterWeightS mDim n r p q 0 = flOuterWeight mDim n r p q 0 := by
    ext α; simp only [flOuterWeightS_def, flOuterWeight_def]
    rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _)) <;> simp
  rw [flPsiS_def, flPsi_def, hσ, ha]

private lemma integral_coord_mul_indep {N : ℕ} (α₀ : Fin N) (f : ℝ → ℝ)
    (g : (Fin N → ℝ) → ℝ) (hg : ∀ z, g z = g (Function.update z α₀ 0)) :
    (∫ z : Fin N → ℝ, f (z α₀) * g z ∂gaussVecCascade N) =
      (∫ u : ℝ, f u ∂gaussianReal 0 1) * (∫ z : Fin N → ℝ, g z ∂gaussVecCascade N) := by
  classical
  let p : Fin N → Prop := fun α ↦ ∃ _ : Unit, α₀ = α
  let eSub : Unit ≃ {α : Fin N // p α} :=
    ⟨fun _ ↦ ⟨α₀, ⟨(), rfl⟩⟩, fun _ ↦ (), fun _ ↦ rfl,
      fun x ↦ Subtype.ext (Classical.choose_spec x.2)⟩
  let eMeas : (Fin N → ℝ) ≃ᵐ ℝ × ({α : Fin N // ¬p α} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) p).trans
      (((MeasurableEquiv.piCongrLeft (fun _ : {α : Fin N // p α} ↦ ℝ) eSub).symm.trans
        (MeasurableEquiv.piUnique (fun _ : Unit ↦ ℝ))).prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving eMeas (gaussVecCascade N)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {α : Fin N // ¬p α} ↦ gaussianReal 0 1)) := by
    rw [gaussVecCascade_def]
    exact (((measurePreserving_piUnique (fun _ : Unit ↦ gaussianReal 0 1)).comp
      (measurePreserving_piCongrLeft (fun _ : {α : Fin N // p α} ↦ gaussianReal 0 1)
        eSub).symm).prod (MeasurePreserving.id _)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ gaussianReal 0 1) p)
  let g_rest : ({α : Fin N // ¬p α} → ℝ) → ℝ :=
    fun w ↦ g (fun α ↦ if h : p α then 0 else w ⟨α, h⟩)
  have hg_eq (z : Fin N → ℝ) : g z = g_rest (eMeas z).2 := by
    rw [hg z]
    congr 1; ext α
    by_cases h : α = α₀
    · subst h
      have hp0 : p α := ⟨(), rfl⟩
      simp [hp0]
    · have hnp0 : ¬p α := fun ⟨_, heq⟩ ↦ h heq.symm
      simp only [Function.update_of_ne h, hnp0, ↓reduceDIte]
      rfl
  have hf_eq (z : Fin N → ℝ) : (eMeas z).1 = z α₀ := rfl
  have hprod (h : ℝ → ℝ) : (∫ z : Fin N → ℝ, h (z α₀) * g z ∂gaussVecCascade N) =
      (∫ u : ℝ, h u ∂gaussianReal 0 1) *
        (∫ w : {α : Fin N // ¬p α} → ℝ, g_rest w
          ∂(Measure.pi fun _ : {α : Fin N // ¬p α} ↦ gaussianReal 0 1)) := by
    have hpt : (fun z : Fin N → ℝ ↦ h (z α₀) * g z) =
        fun z ↦ (fun q : ℝ × ({α : Fin N // ¬p α} → ℝ) ↦ h q.1 * g_rest q.2) (eMeas z) :=
      funext fun z ↦ by rw [← hf_eq z, hg_eq z]
    rw [hpt]
    exact (hmp.integral_comp'
      (fun q : ℝ × ({α : Fin N // ¬p α} → ℝ) ↦ h q.1 * g_rest q.2)).trans
      (integral_prod_mul h g_rest)
  have h1 := hprod (fun _ ↦ (1 : ℝ))
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h1
  rw [hprod f, h1]

private lemma cascadeShift_split_coord {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (α₀ : Fin N) (z : Fin N → ℝ) (q_idx : Fin l × Fin l) :
    cascadeShift V a z q_idx =
      cascadeShift V (Function.update a α₀ 0) z q_idx + a α₀ * V α₀ q_idx * z α₀ := by
  simp only [cascadeShift_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀),
    ← Finset.add_sum_erase _ (fun α ↦ Function.update a α₀ 0 α * V α q_idx * z α)
      (Finset.mem_univ α₀)]
  simp only [Function.update_self, zero_mul, zero_add]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hα).1]

private lemma cascadeShift_indep_coord {N l : ℕ} (V : Fin N → Fin l × Fin l → ℝ)
    (a : Fin N → ℝ) (α₀ : Fin N) (z : Fin N → ℝ) :
    (fun q_idx ↦ cascadeShift V (Function.update a α₀ 0) z q_idx) =
      fun q_idx ↦ cascadeShift V (Function.update a α₀ 0) (Function.update z α₀ 0) q_idx := by
  ext q_idx; simp only [cascadeShift_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : α = α₀
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Exact Gaussian MGF decoupling of a single coordinate `α₀ : Fin N` whose basis column
`V α₀ = fun _ ↦ c_V` is constant across all configuration pairs. -/
theorem liftedCascade_const_coord_eq {N l r : ℕ} [NeZero l] (β s : ℝ)
    (V : Fin N → Fin l × Fin l → ℝ) (α₀ : Fin N) {c_V : ℝ} (hV : ∀ q_idx, V α₀ q_idx = c_V)
    {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (σ : Fin r → Fin N → ℝ) (D : Fin l × Fin l → ℝ) :
    liftedCascade N l β s V r m σ D =
      liftedCascade N l β s V r m (fun i ↦ Function.update (σ i) α₀ 0) D +
        ∑ i : Fin r, m i * s ^ 2 * β ^ 2 * (σ i α₀) ^ 2 * c_V ^ 2 / 2 := by
  induction r generalizing D with
  | zero => simp
  | succ r ih =>
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set σ_upd : Fin (r + 1) → Fin N → ℝ := fun i ↦ Function.update (σ i) α₀ 0
    set C_tail : ℝ := ∑ i : Fin r, m' i * s ^ 2 * β ^ 2 * (σ i.succ α₀) ^ 2 * c_V ^ 2 / 2
    set a₀ : ℝ := m 0 * (s * β * (σ 0 α₀ * c_V))
    have hstep (z : Fin N → ℝ) :
        Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ i.succ)
          (fun q_idx ↦ D q_idx + cascadeShift V (σ 0) z q_idx)) =
        Real.exp (m 0 * C_tail) *
          (Real.exp (a₀ * z α₀) *
            Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ_upd i.succ)
              (fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) z q_idx))) := by
      have hD_eq : (fun q_idx ↦ D q_idx + cascadeShift V (σ 0) z q_idx) =
          fun q_idx ↦ (D q_idx + cascadeShift V (σ_upd 0) z q_idx) + (σ 0 α₀ * c_V * z α₀) := by
        ext q_idx; dsimp only [σ_upd]; rw [cascadeShift_split_coord V (σ 0) α₀ z q_idx, hV]; ring
      rw [ih hm' (fun i ↦ σ i.succ), hD_eq, liftedCascade_add_const β s V hm']
      dsimp only [C_tail, a₀, σ_upd]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hindep (z : Fin N → ℝ) :
        Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ_upd i.succ)
          (fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) z q_idx)) =
        Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ_upd i.succ)
          (fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) (Function.update z α₀ 0) q_idx)) := by
      have hD : (fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) z q_idx) =
          fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) (Function.update z α₀ 0) q_idx :=
        funext fun q_idx ↦
          congrArg (D q_idx + ·) (congr_fun (cascadeShift_indep_coord V (σ 0) α₀ z) q_idx)
      rw [hD]
    rw [liftedCascade_succ, integral_congr_ae (ae_of_all _ hstep), integral_const_mul,
      integral_coord_mul_indep α₀ (fun u ↦ Real.exp (a₀ * u)) _ hindep,
      TauCeti.Probability.gaussian_exp_integral,
      Real.log_mul (Real.exp_ne_zero _) (mul_pos (Real.exp_pos _)
        (integral_exp_liftedCascade_pos β s V hm σ_upd D)).ne',
      Real.log_mul (Real.exp_ne_zero _) (integral_exp_liftedCascade_pos β s V hm σ_upd D).ne',
      Real.log_exp, Real.log_exp]
    have hlog_upd : (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
        Real.exp (m 0 * liftedCascade N l β s V r m' (fun i ↦ σ_upd i.succ)
          (fun q_idx ↦ D q_idx + cascadeShift V (σ_upd 0) z q_idx)) ∂gaussVecCascade N) =
        liftedCascade N l β s V (r + 1) m σ_upd D := (liftedCascade_succ β s V m σ_upd D).symm
    rw [Fin.sum_univ_succ]
    dsimp only [C_tail, m', a₀, σ_upd] at hlog_upd ⊢
    have hm0_ne : m 0 ≠ 0 := (hm 0).ne'
    calc (m 0)⁻¹ *
            (m 0 * (∑ i : Fin r, m i.succ * s ^ 2 * β ^ 2 * (σ i.succ α₀) ^ 2 * c_V ^ 2 / 2) +
            ((m 0 * (s * β * (σ 0 α₀ * c_V))) ^ 2 / 2 +
              Real.log (∫ z : Fin N → ℝ,
                Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
                  (fun i ↦ Function.update (σ i.succ) α₀ 0)
                  (fun q_idx ↦ D q_idx + cascadeShift V (Function.update (σ 0) α₀ 0) z q_idx))
                ∂gaussVecCascade N)))
        = (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
            Real.exp (m 0 * liftedCascade N l β s V r (fun i ↦ m i.succ)
              (fun i ↦ Function.update (σ i.succ) α₀ 0)
              (fun q_idx ↦ D q_idx + cascadeShift V (Function.update (σ 0) α₀ 0) z q_idx))
            ∂gaussVecCascade N) +
          (m 0 * s ^ 2 * β ^ 2 * (σ 0 α₀) ^ 2 * c_V ^ 2 / 2 +
            ∑ i : Fin r, m i.succ * s ^ 2 * β ^ 2 * (σ i.succ α₀) ^ 2 * c_V ^ 2 / 2) := by
          rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hm0_ne, one_mul]
          have h0sq : (m 0)⁻¹ * ((m 0 * (s * β * (σ 0 α₀ * c_V))) ^ 2 / 2) =
              m 0 * s ^ 2 * β ^ 2 * (σ 0 α₀) ^ 2 * c_V ^ 2 / 2 := by
            field_simp [hm0_ne]
          rw [h0sq]; ring
      _ = _ := by rw [hlog_upd]

/-- Exact finite-$n$ scalar-channel decoupling identity relating `flPsi` and `flPsiS` for
constant-norm families when `0 ≤ t`, `m (Fin.last (r + 1)) = 0`, and `p * q` is antitone. -/
theorem flPsi_eq_flPsiS_add_of_constNorm {mDim n l : ℕ} [NeZero l]
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    {cX cY : ℝ} (hx : ∀ i, vecNorm (x i) = cX) (hy : ∀ i, vecNorm (y i) = cY)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (ht0 : 0 ≤ t)
    (hpq_mono : ∀ k : Fin (r + 1), p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc) :
    flPsi x y r p q m β s t =
      flPsiS x y r p q m β s t +
        t * (Real.sign s * s * β / (2 * √(n : ℝ))) * cX ^ 2 * cY ^ 2 *
          ∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ := by
  set N := flGaussDim mDim n
  set V := flBasisTable x y
  set α₀ : Fin N := flGaussEquiv mDim n (Sum.inr (Sum.inl ()))
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  have hVα₀ : ∀ q_idx : Fin l × Fin l, V α₀ q_idx = cX * cY := fun q_idx ↦ by
    simp [V, α₀, hx, hy]
  have hσ_upd : (fun i ↦ Function.update (flInnerSigma mDim n r p q t i) α₀ 0) =
      flInnerSigmaS mDim n r p q t := by
    ext i α; by_cases h : α = α₀
    · subst h; simp [α₀, flInnerSigmaS_def]
    · rw [Function.update_of_ne h]
      simp only [flInnerSigma_def, flInnerSigmaS_def]
      rcases heq : (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · simp
      · exact absurd ((flGaussEquiv mDim n).symm_apply_eq.mp heq) h
      · simp
      · simp
  have ha_upd : Function.update (flOuterWeight mDim n r p q t) α₀ 0 =
      flOuterWeightS mDim n r p q t := by
    ext α; by_cases h : α = α₀
    · subst h; simp [α₀, flOuterWeightS_def]
    · rw [Function.update_of_ne h]
      simp only [flOuterWeight_def, flOuterWeightS_def]
      rcases heq : (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _))
      · simp
      · exact absurd ((flGaussEquiv mDim n).symm_apply_eq.mp heq) h
      · simp
      · simp
  set C_in : ℝ := ∑ i : Fin r,
    flCascadeM r m i * s ^ 2 * β ^ 2 * (flInnerSigma mDim n r p q t i α₀) ^ 2 * (cX * cY) ^ 2 / 2
  set c_out : ℝ := s * β * (flOuterWeight mDim n r p q t α₀ * (cX * cY))
  have hpt (z : Fin N → ℝ) :
      liftedCascade N l β s V r (flCascadeM r m) (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx) =
      (liftedCascade N l β s V r (flCascadeM r m) (flInnerSigmaS mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeightS mDim n r p q t) z q_idx) + C_in) +
        c_out * z α₀ := by
    rw [liftedCascade_const_coord_eq β s V α₀ hVα₀ hmc, hσ_upd]
    have hsh : (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx) =
        fun q_idx ↦ cascadeShift V (flOuterWeightS mDim n r p q t) z q_idx +
          (flOuterWeight mDim n r p q t α₀ * (cX * cY) * z α₀) := by
      ext q_idx
      rw [cascadeShift_split_coord V _ α₀ z q_idx, ha_upd, hVα₀]
    rw [hsh, liftedCascade_add_const β s V hmc]; dsimp only [C_in, c_out]; ring
  have hint_S : Integrable (fun z : Fin N → ℝ ↦
      liftedCascade N l β s V r (flCascadeM r m) (flInnerSigmaS mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeightS mDim n r p q t) z q_idx))
      (gaussVecCascade N) := by
    obtain ⟨K, _, hK⟩ := exists_bound_liftedCascade_zero β s V hmc
      (norm_nonneg (flInnerSigmaS mDim n r p q t))
    refine (((integrable_prodExpAbs 0).const_mul K).add
      ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul
        (|s * β| * ‖flOuterWeightS mDim n r p q t‖ * ‖V‖))).mono'
      (by
        simpa [zero_add] using (continuous_z_shift V (flOuterWeightS mDim n r p q t) 0
          ((continuous_liftedCascade β s V hmc).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    rw [prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one, mul_one]
    simpa [zero_add, mul_zero] using abs_shift_of_lip β s V
      (abs_liftedCascade_sub_le β s V hmc _) (hK _ le_rfl) le_rfl (D := 0) (R := 0)
      (norm_zero (E := Fin l × Fin l → ℝ)).le z
  have hint_z : Integrable (fun z : Fin N → ℝ ↦ c_out * z α₀) (gaussVecCascade N) := by
    refine ((integrable_vecAbsSum_mul_prodExpAbs 0).const_mul |c_out|).mono'
      (continuous_const.mul (continuous_apply α₀)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, prodExpAbs_eq_exp, zero_mul, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun α _ ↦ abs_nonneg (z α)) (Finset.mem_univ α₀)) (abs_nonneg _)
  have hz_zero : (∫ z : Fin N → ℝ, c_out * z α₀ ∂gaussVecCascade N) = 0 := by
    have h1 := integral_coord_mul_indep α₀ (fun u ↦ c_out * u) (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    rw [h1, integral_const_mul,
      show (∫ u : ℝ, u ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal, mul_zero]
  rw [flPsi_def, flPsiS_def]
  change (β * |s| * √(n : ℝ))⁻¹ *
      (∫ z : Fin N → ℝ, liftedCascade N l β s V r (flCascadeM r m)
        (flInnerSigma mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeight mDim n r p q t) z q_idx)
        ∂gaussVecCascade N) =
    (β * |s| * √(n : ℝ))⁻¹ *
      (∫ z : Fin N → ℝ, liftedCascade N l β s V r (flCascadeM r m)
        (flInnerSigmaS mDim n r p q t)
        (fun q_idx ↦ cascadeShift V (flOuterWeightS mDim n r p q t) z q_idx)
        ∂gaussVecCascade N) + _
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add (f := fun z ↦ _ + C_in) (g := fun z ↦ c_out * z α₀)
      (hint_S.add (integrable_const C_in)) hint_z,
    hz_zero, add_zero,
    integral_add (f := fun z ↦ liftedCascade N l β s V r _ _ _) (g := fun _ ↦ C_in)
      hint_S (integrable_const C_in),
    integral_const, probReal_univ, one_smul, mul_add]
  congr 1
  have hCin_eq : C_in = (s ^ 2 * β ^ 2 / 2) * t * cX ^ 2 * cY ^ 2 *
      ∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ := by
    dsimp only [C_in]
    let eRev : Fin r ≃ Fin r :=
      { toFun := fun i ↦ ⟨r - 1 - i.val, by omega⟩
        invFun := fun k₁ ↦ ⟨r - 1 - k₁.val, by omega⟩
        left_inv := fun i ↦ Fin.ext (by simp; omega)
        right_inv := fun k₁ ↦ Fin.ext (by simp; omega) }
    have hterm (i : Fin r) :
        flCascadeM r m i * s ^ 2 * β ^ 2 * (flInnerSigma mDim n r p q t i α₀) ^ 2 *
          (cX * cY) ^ 2 / 2 =
        (s ^ 2 * β ^ 2 / 2) * t * cX ^ 2 * cY ^ 2 *
          ((p (eRev i).castSucc.castSucc * q (eRev i).castSucc.castSucc -
            p (eRev i).castSucc.succ * q (eRev i).castSucc.succ) * m (eRev i).castSucc.succ) := by
      have hσ_val : flInnerSigma mDim n r p q t i α₀ = √t * flStepA r p q (eRev i).castSucc := by
        simp [α₀, flInnerSigma_def, eRev]
      have hm_val : flCascadeM r m i = m (eRev i).castSucc.succ := by
        rw [flCascadeM_def]; congr 1; exact Fin.ext (by simp [eRev]; omega)
      rw [hσ_val, hm_val, mul_pow, Real.sq_sqrt ht0, sq_flStepA (hpq_mono (eRev i).castSucc)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [eRev.sum_comp (fun k₁ : Fin r ↦
      (p k₁.castSucc.castSucc * q k₁.castSucc.castSucc - p k₁.castSucc.succ * q k₁.castSucc.succ) *
        m k₁.castSucc.succ),
      Fin.sum_univ_castSucc (f := fun k : Fin (r + 1) ↦
        (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ)]
    have hml : m (Fin.last r).succ = 0 := hm_last
    rw [hml, mul_zero, add_zero]
  rw [hCin_eq]
  have hpref : (β * |s| * √(n : ℝ))⁻¹ * (s ^ 2 * β ^ 2 / 2) =
      Real.sign s * s * β / (2 * √(n : ℝ)) := by
    by_cases hβ : β = 0
    · subst hβ; simp
    by_cases hs : s = 0
    · subst hs; simp
    by_cases hn : √(n : ℝ) = 0
    · simp [hn]
    have hss : s ^ 2 = (Real.sign s * s) * |s| := by
      rcases lt_trichotomy s 0 with h | rfl | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [hss]; field_simp [hβ, abs_ne_zero.mpr hs, hn]
  calc (β * |s| * √(n : ℝ))⁻¹ * ((s ^ 2 * β ^ 2 / 2) * t * cX ^ 2 * cY ^ 2 *
        ∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ)
      = ((β * |s| * √(n : ℝ))⁻¹ * (s ^ 2 * β ^ 2 / 2)) * t * cX ^ 2 * cY ^ 2 *
          ∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ := by
        ring
    _ = _ := by rw [hpref]; ring

/-- Unit-norm specialization of `flPsi_eq_flPsiS_add_of_constNorm`. -/
theorem flPsi_eq_flPsiS_add_of_unitNorm {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s t : ℝ)
    (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) (ht0 : 0 ≤ t)
    (hpq_mono : ∀ k : Fin (r + 1), p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc) :
    flPsi x y r p q m β s t =
      flPsiS x y r p q m β s t +
        t * (Real.sign s * s * β / (2 * √(n : ℝ))) *
          ∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ := by
  rw [flPsi_eq_flPsiS_add_of_constNorm x y (fun i ↦ isUnitNormVec_iff.mp (hx i))
    (fun i ↦ isUnitNormVec_iff.mp (hy i)) r p q m β s t hm_last hm ht0 hpq_mono]
  ring

/-- At $t = 1$ on unit-norm families, the scalar $u^{(4)}$ variance shift cancels the prefix sum of
`flPsi1` identically, yielding $\psi_1(\dots, 1) = \psi_S(\dots, 1)$. -/
theorem flPsi1_one_eq_flPsiS_one_of_unitNorm {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    (hm_last : m (Fin.last (r + 1)) = 0)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc)
    (hpq_mono : ∀ k : Fin (r + 1), p k.succ * q k.succ ≤ p k.castSucc * q k.castSucc) :
    flPsi1 x y r p q m β s 1 = flPsiS x y r p q m β s 1 := by
  rw [flPsi1_eq_of_unitNorm hx hy r p q m β s 1 hm,
    flPsi_eq_flPsiS_add_of_unitNorm hx hy r p q m β s 1 hm_last hm zero_le_one hpq_mono]
  ring

/-- At $t = 0$ on unit-norm families, `flPsi1` equals the explicit right-hand side of Corollary 1
Eq.. -/
theorem flPsi1_zero_eq_flPsiS_zero_of_unitNorm {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β s : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsi1 x y r p q m β s 0 =
      -(Real.sign s * s * β / (2 * √(n : ℝ))) *
          (∑ k : Fin (r + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * m k.succ) +
        flPsiS x y r p q m β s 0 := by
  rw [flPsi1_eq_of_unitNorm hx hy r p q m β s 0 hm, flPsiS_zero_eq_flPsi_zero]

/-- **Corollary 1** (`\label{thm:thm6}`, Eqs. `\label{eq:thm6eq0}`–`\label{eq:thm6eq5}`): for
unit-norm families `(x n, y n)`, under the hypotheses of Theorem 3 together with monotone product
overlaps at $t = 1$, the difference between $\psi_S(\dots, 1)$ and the explicit $t = 0$ expression
in Eq. tends to $0$ as $n \to \infty$. -/
theorem cor1_unitNorm_flPsiS_tendsto (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    {r : ℕ} (hr : 0 < r) (β : ℕ → ℝ) (s : ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (hx : ∀ᶠ n in atTop, IsUnitNormFamily (x n)) (hy : ∀ᶠ n in atTop, IsUnitNormFamily (y n))
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℕ → ℝ → Fin r → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 1)) = 0 ∧ q_t n t (Fin.last (r + 1)) = 0 ∧
      m_t n t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin r,
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 1),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin r,
      flPsi1DerivP (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, hr⟩ : Fin r).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin r,
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) *
          √(flOverlapVarY (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) ≤
          δ_ov n)
    (hpq1 : ∀ᶠ n in atTop, ∀ k : Fin (r + 1),
      p_t n 1 k.succ * q_t n 1 k.succ ≤ p_t n 1 k.castSucc * q_t n 1 k.castSucc) :
    Tendsto (fun n ↦
      flPsiS (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1 -
        (-(Real.sign s * s * β n / (2 * √(n : ℝ))) *
            (∑ k : Fin (r + 1),
              (p_t n 0 k.castSucc * q_t n 0 k.castSucc - p_t n 0 k.succ * q_t n 0 k.succ) *
                m_t n 0 k.succ) +
          flPsiS (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0)) atTop (𝓝 0) := by
  have h10 := (thm3_stationarized_flPsi1_tendsto mSeq lSeq hr β s x y
    (cX := fun _ ↦ 1) (cY := fun _ ↦ 1)
    (hx.mono fun _ h i ↦ isUnitNormVec_iff.mp (h i))
    (hy.mono fun _ h i ↦ isUnitNormVec_iff.mp (h i))
    ⟨1, Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩ hβ_bnd
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).1
  refine h10.congr' ?_
  filter_upwards [hx, hy, hbnd_pin, hm_pos, hpq1] with n hxn hyn hb hmp hpq
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [flPsi1_one_eq_flPsiS_one_of_unitNorm hxn hyn r _ _ _ (β n) s
      (hb 1 h1).2.2.2.2.2 (hmp 1 h1) hpq,
    flPsi1_zero_eq_flPsiS_zero_of_unitNorm hxn hyn r _ _ _ (β n) s (hmp 0 h0)]

/-- `limUnder atTop` formulation of **Corollary 1** (`\label{thm:thm6}`, Eq. `\label{eq:thm6eq5}`):
$\lim_{n \to \infty} \psi_S(\dots, 1) = -\lim_{n \to \infty} \frac{\mathrm{sign}(s) s
\beta_n}{2\sqrt{n}} \sum (\bar{\mathbf{p}}_k(0) \bar{\mathbf{q}}_k(0) - \bar{\mathbf{p}}_{k+1}(0)
\bar{\mathbf{q}}_{k+1}(0)) \bar{\mathbf{m}}_{k+1}(0) + \lim_{n \to \infty} \psi_S(\dots, 0)$. -/
theorem cor1_unitNorm_flPsiS_limUnder_eq (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    {r : ℕ} (hr : 0 < r) (β : ℕ → ℝ) (s : ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (hx : ∀ᶠ n in atTop, IsUnitNormFamily (x n)) (hy : ∀ᶠ n in atTop, IsUnitNormFamily (y n))
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 2) → ℝ} {p' q' m' : ℕ → ℝ → Fin r → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 1)) = 0 ∧ q_t n t (Fin.last (r + 1)) = 0 ∧
      m_t n t (Fin.last (r + 1)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin r, 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin r,
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 1),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin r,
      flPsi1DerivP (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, hr⟩ : Fin r).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin r,
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) *
          √(flOverlapVarY (x n) (y n) r (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) s t₀ k₁.succ) ≤
          δ_ov n)
    (hpq1 : ∀ᶠ n in atTop, ∀ k : Fin (r + 1),
      p_t n 1 k.succ * q_t n 1 k.succ ≤ p_t n 1 k.castSucc * q_t n 1 k.castSucc)
    {L_pref L_psi0 : ℝ}
    (hL_pref : Tendsto (fun n ↦ (Real.sign s * s * β n / (2 * √(n : ℝ))) *
      ∑ k : Fin (r + 1),
        (p_t n 0 k.castSucc * q_t n 0 k.castSucc - p_t n 0 k.succ * q_t n 0 k.succ) *
          m_t n 0 k.succ) atTop (𝓝 L_pref))
    (hL_psi0 : Tendsto
      (fun n ↦ flPsiS (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) atTop (𝓝 L_psi0)) :
    limUnder atTop (fun n ↦ flPsiS (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1) =
      -limUnder atTop (fun n ↦ (Real.sign s * s * β n / (2 * √(n : ℝ))) *
          ∑ k : Fin (r + 1),
            (p_t n 0 k.castSucc * q_t n 0 k.castSucc - p_t n 0 k.succ * q_t n 0 k.succ) *
              m_t n 0 k.succ) +
        limUnder atTop
          (fun n ↦ flPsiS (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0) := by
  have hd := cor1_unitNorm_flPsiS_tendsto mSeq lSeq hr β s x y hx hy hβ_bnd
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim hpq1
  have h_rhs : Tendsto (fun n ↦
      -(Real.sign s * s * β n / (2 * √(n : ℝ))) *
          (∑ k : Fin (r + 1),
            (p_t n 0 k.castSucc * q_t n 0 k.castSucc - p_t n 0 k.succ * q_t n 0 k.succ) *
              m_t n 0 k.succ) +
        flPsiS (x n) (y n) r (p_t n 0) (q_t n 0) (m_t n 0) (β n) s 0)
      atTop (𝓝 (-L_pref + L_psi0)) := by
    simpa only [neg_mul] using hL_pref.neg.add hL_psi0
  have h_lhs : Tendsto (fun n ↦ flPsiS (x n) (y n) r (p_t n 1) (q_t n 1) (m_t n 1) (β n) s 1)
      atTop (𝓝 (-L_pref + L_psi0)) := by
    simpa only [sub_add_cancel, zero_add] using hd.add h_rhs
  rw [h_lhs.limUnder_eq, hL_pref.limUnder_eq, hL_psi0.limUnder_eq]

end Papers.arxiv_2311_18106
