module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.RiccatiRecursion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite-Horizon Riccati Limits for $(R_k, \tau_k)$ and Uniform Norm Bounds

Convergence $R_{k,K} \to R_k$ and $\tau_{k,K} \to \tau_k$ as the horizon $K \to \infty$,
infinite-horizon backward Riccati step equations, and uniform Frobenius/Euclidean norm bounds
supporting Section 3.2 Theorem 2 and Appendix A
(`appendix-a-proofs.tex` lines 59–75) from Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees
for Blockchain Resources*.

## Main declarations

- `Papers.arxiv_2309_12735.lindyRLimit`, `Papers.arxiv_2309_12735.lindyTauLimit`:
  infinite-horizon limits $R_k = \lim_{K \to \infty} R_{k,K}$ and
  $\tau_k = \lim_{K \to \infty} \tau_{k,K}$.
- `Papers.arxiv_2309_12735.tendsto_lindyRHorizon`,
  `Papers.arxiv_2309_12735.tendsto_lindyTauHorizon`: $K \to \infty$ convergence of
  $R_{k,K} \to R_k$ and $\tau_{k,K} \to \tau_k$ under uniform sensitivity and contraction bounds.
- `Papers.arxiv_2309_12735.lindyRLimit_eq_lindyRStep`,
  `Papers.arxiv_2309_12735.lindyTauLimit_eq_lindyTauStep`: infinite-horizon backward Riccati
  step equations for $R_k$ and $\tau_k$.
- `Papers.arxiv_2309_12735.matFrobSq_lindyRLimit_le`,
  `Papers.arxiv_2309_12735.vecNormSq_lindyTauLimit_le`: uniform Frobenius and squared Euclidean
  norm bounds on the infinite-horizon sequences `lindyRLimit` and `lindyTauLimit`.
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix Filter Topology

/-! ### Infinite-Horizon Limits $(R_k, \tau_k)$ and Uniform Norm Bounds -/

section InfiniteHorizonRiccatiLimits
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinite-horizon bilinear cost-to-go matrix $R_k = \lim_{K \to \infty} R_{k,K}$
(Appendix A, `appendix-a-proofs.tex` line 59). -/
noncomputable def lindyRLimit
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  limUnder atTop (fun K ↦ lindyRHorizon lam Ad B K k)

/-- Infinite-horizon linear cost-to-go vector $\tau_k = \lim_{K \to \infty} \tau_{k,K}$
(Appendix A, `appendix-a-proofs.tex` line 59). -/
noncomputable def lindyTauLimit
    (lam : ℝ) (Ad : Matrix ι ι ℝ) (μd t : ι → ℝ)
    (B : ℕ → Matrix ι ι ℝ) (k : ℕ) : ι → ℝ :=
  limUnder atTop (fun K ↦ lindyTauHorizon lam Ad μd t B K k)

omit [DecidableEq ι] in
private lemma matFrobNorm_cauchy_of_tendsto {L : Matrix ι ι ℝ} {g : ℕ → Matrix ι ι ℝ}
    (hg : Tendsto g atTop (𝓝 L)) :
    ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀, matFrobNorm (g K₁ - g K₂) < ε := by
  intro ε hε
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ matFrobNorm (M - L) :=
    continuous_matFrobNorm.comp (continuous_id.sub continuous_const)
  have h0 : Tendsto (fun K ↦ matFrobNorm (g K - L)) atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto L).comp hg
    rw [sub_self, matFrobNorm_zero] at hcomp
    exact hcomp
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨K₀, hK₀⟩ := h0 (ε / 2) (half_pos hε)
  refine ⟨K₀, fun K₁ h1 K₂ h2 ↦ ?_⟩
  have d1 : matFrobNorm (g K₁ - L) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (matFrobNorm_nonneg _)] using hK₀ K₁ h1
  have d2 : matFrobNorm (g K₂ - L) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (matFrobNorm_nonneg _)] using hK₀ K₂ h2
  have hsplit : g K₁ - g K₂ = (g K₁ - L) - (g K₂ - L) := by abel
  rw [hsplit]
  exact (matFrobNorm_sub_le _ _).trans_lt (by linarith)

private lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  have h := geom_sum_eq (ne_of_lt hq1) N
  rw [h, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  have hnum : 1 - q ^ N ≤ 1 := by linarith [pow_nonneg hq0 N]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 - q))

private lemma exists_uniform_pair_bound_lt {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ j, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀, P j K₁ K₂) (N : ℕ) :
    ∃ K₁, ∀ j < N, ∀ K₁' ≥ K₁, ∀ K₂' ≥ K₁, P j K₁' K₂' := by
  induction N with
  | zero => exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ n ihn =>
    obtain ⟨Ka, hKa⟩ := ihn
    obtain ⟨Kb, hKb⟩ := hP n
    refine ⟨max Ka Kb, fun j hj K₁' h1 K₂' h2 ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hKa j hlt K₁' ((le_max_left _ _).trans h1) K₂' ((le_max_left _ _).trans h2)
    · exact hKb K₁' ((le_max_right _ _).trans h1) K₂' ((le_max_right _ _).trans h2)

private lemma matFrobNorm_lindyRHorizonAux_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v)
    (m : ℕ) :
    ∀ k : ℕ,
      matFrobNorm (lindyRHorizonAux lam Ad B k m) ≤
        ((lam / (lam + c)) * (CB * Real.sqrt (Fintype.card ι : ℝ))) /
          (1 - (lam / (lam + c)) * ρd) := by
  set r := lam / (lam + c)
  set MB := CB * Real.sqrt (Fintype.card ι : ℝ)
  set q := r * ρd
  set MR := r * MB / (1 - q)
  have hr : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hMB : 0 ≤ MB := mul_nonneg hCB (Real.sqrt_nonneg _)
  have hq1 : 0 < 1 - q := by linarith
  have hMR : 0 ≤ MR := div_nonneg (mul_nonneg hr hMB) hq1.le
  have hBnorm : ∀ s, matFrobNorm (B s)ᵀ ≤ MB :=
    fun s ↦ matFrobNorm_transpose_le_of_mulVec_le hCB (hB_hi s)
  induction m with
  | zero =>
    intro k
    simpa only [lindyRHorizonAux_zero, matFrobNorm_zero] using hMR
  | succ m ih =>
    intro k
    have hQ : (lindyQHorizonAux lam B (k + 1) m).PosSemidef :=
      posSemidef_lindyQHorizonAux hlam B m (k + 1)
    have hF : ∀ v, vecNormSq ((lam • (lindyHessian lam (lindyQHorizonAux lam B (k + 1) m)
        (B (k + 1)))⁻¹) *ᵥ v) ≤ r ^ 2 * vecNormSq v :=
      vecNormSq_smul_inv_lindyHessian_mulVec_le hlam hc hQ (hB_lo (k + 1))
    rw [← matFrobNorm_transpose, lindyRHorizonAux_succ, transpose_lindyRStep]
    have h1 :
        matFrobNorm (lam • (lindyHessian lam (lindyQHorizonAux lam B (k + 1) m) (B (k + 1)))⁻¹ *
          ((B (k + 1))ᵀ + (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad)) ≤
          r * matFrobNorm ((B (k + 1))ᵀ + (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad) :=
      matFrobNorm_mul_le_of_mulVec_le hr hF
        ((B (k + 1))ᵀ + (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad)
    have h2 :
        matFrobNorm ((B (k + 1))ᵀ + (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad) ≤
          MB + ρd * MR := by
      calc
        matFrobNorm ((B (k + 1))ᵀ + (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad)
            ≤ matFrobNorm (B (k + 1))ᵀ +
                matFrobNorm ((lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * Ad) :=
          matFrobNorm_add_le _ _
        _ ≤ MB + ρd * matFrobNorm (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ := by
          gcongr
          · exact hBnorm (k + 1)
          · exact matFrobNorm_mul_right_le_of_mulVec_le hρ hAd _
        _ ≤ MB + ρd * MR := by
          rw [matFrobNorm_transpose]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (k + 1)) hρ)
    have h3 : r * (MB + ρd * MR) = MR := by
      dsimp only [MR, q]
      have hqne : 1 - r * ρd ≠ 0 := hq1.ne'
      field_simp [hqne]
      ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hr).trans h3.le)

private lemma matFrobNorm_lindyRHorizon_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (K k : ℕ) :
    matFrobNorm (lindyRHorizon lam Ad B K k) ≤
      ((lam / (lam + c)) * (CB * Real.sqrt (Fintype.card ι : ℝ))) /
        (1 - (lam / (lam + c)) * ρd) := by
  rw [lindyRHorizon_eq_aux]
  exact matFrobNorm_lindyRHorizonAux_le hlam hc hCB hρ hContr hB_lo hB_hi hAd (K - k) k

private lemma lindyRHorizon_diff_step
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v)
    {s K₁ K₂ : ℕ} (hK₁ : s < K₁) (hK₂ : s < K₂) :
    let r := lam / (lam + c)
    let MB := CB * Real.sqrt (Fintype.card ι : ℝ)
    let q := r * ρd
    let MR := r * MB / (1 - q)
    let F := fun K t ↦ lam • (lindyHessian lam (lindyQHorizon lam B K (t + 1)) (B (t + 1)))⁻¹
    matFrobNorm (lindyRHorizon lam Ad B K₁ s - lindyRHorizon lam Ad B K₂ s) ≤
      matFrobNorm (F K₁ s - F K₂ s) * (MB + ρd * MR) +
        q * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
          lindyRHorizon lam Ad B K₂ (s + 1)) := by
  intro r MB q MR F
  have hr : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hBnorm : matFrobNorm (B (s + 1))ᵀ ≤ MB :=
    matFrobNorm_transpose_le_of_mulVec_le hCB (hB_hi (s + 1))
  have hR₁ : matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1)) ≤ MR :=
    matFrobNorm_lindyRHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K₁ (s + 1)
  have hF₂ : ∀ v, vecNormSq (F K₂ s *ᵥ v) ≤ r ^ 2 * vecNormSq v :=
    vecNormSq_smul_inv_lindyHessian_mulVec_le hlam hc
      (posSemidef_lindyQHorizon hlam B K₂ (s + 1)) (hB_lo (s + 1))
  rw [← matFrobNorm_transpose, Matrix.transpose_sub,
    lindyRHorizon_lt lam Ad B hK₁, lindyRHorizon_lt lam Ad B hK₂,
    transpose_lindyRStep, transpose_lindyRStep]
  have hsplit :
      lam • (lindyHessian lam (lindyQHorizon lam B K₁ (s + 1)) (B (s + 1)))⁻¹ *
          ((B (s + 1))ᵀ + (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * Ad) -
        lam • (lindyHessian lam (lindyQHorizon lam B K₂ (s + 1)) (B (s + 1)))⁻¹ *
          ((B (s + 1))ᵀ + (lindyRHorizon lam Ad B K₂ (s + 1))ᵀ * Ad) =
        (F K₁ s - F K₂ s) * ((B (s + 1))ᵀ + (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * Ad) +
          F K₂ s * (((lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1))ᵀ) * Ad) := by
    dsimp only [F]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]
    abel
  rw [hsplit]
  have hterm1 :
      matFrobNorm ((F K₁ s - F K₂ s) *
          ((B (s + 1))ᵀ + (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * Ad)) ≤
        matFrobNorm (F K₁ s - F K₂ s) * (MB + ρd * MR) := by
    refine (matFrobNorm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (matFrobNorm_nonneg _)
    calc
      matFrobNorm ((B (s + 1))ᵀ + (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * Ad)
          ≤ matFrobNorm (B (s + 1))ᵀ +
              matFrobNorm ((lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * Ad) :=
        matFrobNorm_add_le _ _
      _ ≤ MB + ρd * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ := by
        gcongr
        exact matFrobNorm_mul_right_le_of_mulVec_le hρ hAd _
      _ ≤ MB + ρd * MR := by
        rw [matFrobNorm_transpose]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hR₁ hρ)
  have hterm2 :
      matFrobNorm (F K₂ s * (((lindyRHorizon lam Ad B K₁ (s + 1) -
          lindyRHorizon lam Ad B K₂ (s + 1))ᵀ) * Ad)) ≤
        q * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
          lindyRHorizon lam Ad B K₂ (s + 1)) := by
    calc
      matFrobNorm (F K₂ s * (((lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1))ᵀ) * Ad))
          ≤ r * matFrobNorm (((lindyRHorizon lam Ad B K₁ (s + 1) -
              lindyRHorizon lam Ad B K₂ (s + 1))ᵀ) * Ad) :=
        matFrobNorm_mul_le_of_mulVec_le hr hF₂ _
      _ ≤ r * (ρd * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1))ᵀ) :=
        mul_le_mul_of_nonneg_left (matFrobNorm_mul_right_le_of_mulVec_le hρ hAd _) hr
      _ = q * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) := by
        rw [matFrobNorm_transpose, ← mul_assoc]
  exact (matFrobNorm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma sum_geom_step_bound {q : ℝ} (hq : 0 ≤ q) (a b : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ j < N, a j ≤ b j + q * a (j + 1)) :
    a 0 ≤ (∑ j ∈ Finset.range N, q ^ j * b j) + q ^ N * a N := by
  induction N generalizing a b with
  | zero => simp
  | succ N ih =>
    have h0 : a 0 ≤ b 0 + q * a 1 := hstep 0 (Nat.zero_lt_succ N)
    have hrec : a 1 ≤ (∑ j ∈ Finset.range N, q ^ j * b (j + 1)) + q ^ N * a (N + 1) :=
      ih (fun j ↦ a (j + 1)) (fun j ↦ b (j + 1)) (fun j hj ↦ hstep (j + 1) (Nat.succ_lt_succ hj))
    calc
      a 0 ≤ b 0 + q * ((∑ j ∈ Finset.range N, q ^ j * b (j + 1)) + q ^ N * a (N + 1)) :=
        h0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec hq))
      _ = (b 0 + ∑ j ∈ Finset.range N, q ^ (j + 1) * b (j + 1)) + q ^ (N + 1) * a (N + 1) := by
        rw [mul_add, Finset.mul_sum, ← mul_assoc, ← pow_succ', ← add_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← pow_succ']
      _ = (∑ j ∈ Finset.range (N + 1), q ^ j * b j) + q ^ (N + 1) * a (N + 1) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm (b 0)]

/-- Convergence $R_{k,K} \to R_k$ as $K \to \infty$ under uniform sensitivity bounds and
$(\frac{\lambda}{\lambda + c}) \rho_d < 1$. -/
theorem tendsto_lindyRHorizon
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    Tendsto (fun K ↦ lindyRHorizon lam Ad B K k) atTop (𝓝 (lindyRLimit lam Ad B k)) := by
  set r := lam / (lam + c)
  set MB := CB * Real.sqrt (Fintype.card ι : ℝ)
  set q := r * ρd
  set MR := r * MB / (1 - q)
  set F := fun K t ↦ lam • (lindyHessian lam (lindyQHorizon lam B K (t + 1)) (B (t + 1)))⁻¹
  have hr : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hq0 : 0 ≤ q := mul_nonneg hr hρ
  have hq1 : q < 1 := hContr
  have hMR : 0 ≤ MR := div_nonneg (mul_nonneg hr (mul_nonneg hCB (Real.sqrt_nonneg _)))
    (by linarith)
  have hMB_nonneg : 0 ≤ MB + ρd * MR :=
    add_nonneg (mul_nonneg hCB (Real.sqrt_nonneg _)) (mul_nonneg hρ hMR)
  have hF_cauchy : ∀ t, ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      matFrobNorm (F K₁ t - F K₂ t) < ε := fun t ↦
    matFrobNorm_cauchy_of_tendsto
      (tendsto_const_nhds.smul (tendsto_inv_lindyHessian_lindyQHorizon hlam B t))
  have hCauchy : ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      matFrobNorm (lindyRHorizon lam Ad B K₁ k - lindyRHorizon lam Ad B K₂ k) < ε := by
    intro ε hε
    have hpow : Tendsto (fun N : ℕ ↦ q ^ N * (2 * MR)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (2 * MR)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (ε / 2) (half_pos hε)
    have htail : q ^ N * (2 * MR) < ε / 2 := by
      have h := hN N le_rfl
      have hnn : 0 ≤ q ^ N * (2 * MR) := mul_nonneg (pow_nonneg hq0 N) (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    set δ := (ε / 2) * (1 - q) / (MB + ρd * MR + 1)
    have hδ : 0 < δ := div_pos (mul_pos (half_pos hε) (by linarith)) (by linarith)
    obtain ⟨Kfin, hKfin⟩ := exists_uniform_pair_bound_lt
      (P := fun j K₁' K₂' ↦ matFrobNorm (F K₁' (k + j) - F K₂' (k + j)) < δ)
      (fun j ↦ hF_cauchy (k + j) δ hδ) N
    refine ⟨max Kfin (k + N), fun K₁ h1 K₂ h2 ↦ ?_⟩
    have h1fin : Kfin ≤ K₁ := (le_max_left _ _).trans h1
    have h2fin : Kfin ≤ K₂ := (le_max_left _ _).trans h2
    have h1N : k + N ≤ K₁ := (le_max_right _ _).trans h1
    have h2N : k + N ≤ K₂ := (le_max_right _ _).trans h2
    have hiter := sum_geom_step_bound hq0
      (fun j ↦ matFrobNorm (lindyRHorizon lam Ad B K₁ (k + j) -
        lindyRHorizon lam Ad B K₂ (k + j)))
      (fun j ↦ matFrobNorm (F K₁ (k + j) - F K₂ (k + j)) * (MB + ρd * MR)) N
      (fun j hj ↦ by
        have hlt1 : k + j < K₁ := by omega
        have hlt2 : k + j < K₂ := by omega
        rw [← Nat.add_assoc k j 1]
        exact lindyRHorizon_diff_step hlam hc hCB hρ hContr hB_lo hB_hi hAd hlt1 hlt2)
    have hsum_le :
        (∑ j ∈ Finset.range N,
            q ^ j * (matFrobNorm (F K₁ (k + j) - F K₂ (k + j)) * (MB + ρd * MR))) ≤
          (∑ j ∈ Finset.range N, q ^ j) * (δ * (MB + ρd * MR)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hFj := (hKfin j hj K₁ h1fin K₂ h2fin).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFj hMB_nonneg)
        (pow_nonneg hq0 j)
    have hgeom : ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ :=
      sum_range_pow_le_inv_one_sub hq0 hq1 N
    have hfirst : (∑ j ∈ Finset.range N, q ^ j) * (δ * (MB + ρd * MR)) ≤ ε / 2 := by
      calc
        (∑ j ∈ Finset.range N, q ^ j) * (δ * (MB + ρd * MR))
            ≤ (1 - q)⁻¹ * (δ * (MB + ρd * MR)) :=
          mul_le_mul_of_nonneg_right hgeom (mul_nonneg hδ.le hMB_nonneg)
        _ = (ε / 2) * ((MB + ρd * MR) / (MB + ρd * MR + 1)) := by
          dsimp only [δ]
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 - q),
            ne_of_gt (by linarith : (0 : ℝ) < MB + ρd * MR + 1)]
        _ ≤ ε / 2 := by
          have hfrac : (MB + ρd * MR) / (MB + ρd * MR + 1) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          nlinarith [half_pos hε]
    have hrem :
        matFrobNorm (lindyRHorizon lam Ad B K₁ (k + N) - lindyRHorizon lam Ad B K₂ (k + N)) ≤
          2 * MR := by
      have h1r := matFrobNorm_lindyRHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K₁ (k + N)
      have h2r := matFrobNorm_lindyRHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K₂ (k + N)
      exact (matFrobNorm_sub_le _ _).trans (by linarith)
    have hterm_tail :
        q ^ N * matFrobNorm (lindyRHorizon lam Ad B K₁ (k + N) -
          lindyRHorizon lam Ad B K₂ (k + N)) < ε / 2 :=
      (mul_le_mul_of_nonneg_left hrem (pow_nonneg hq0 N)).trans_lt htail
    have hfinal : matFrobNorm (lindyRHorizon lam Ad B K₁ k - lindyRHorizon lam Ad B K₂ k) < ε := by
      have h0 := hiter
      simp only [Nat.add_zero] at h0
      linarith
    exact hfinal
  have hConv : ∃ L : Matrix ι ι ℝ, Tendsto (fun K ↦ lindyRHorizon lam Ad B K k) atTop (𝓝 L) := by
    have hentry : ∀ i j, ∃ Lij : ℝ,
        Tendsto (fun K ↦ lindyRHorizon lam Ad B K k i j) atTop (𝓝 Lij) := by
      intro i j
      refine cauchySeq_tendsto_of_complete ?_
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hCauchy ε hε
      refine ⟨K₀, fun K₁ h1 K₂ h2 ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_entry_le_matFrobNorm _ i j).trans_lt (hK₀ K₁ h1 K₂ h2)
    choose L hL using hentry
    refine ⟨Matrix.of L, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hL i j⟩
  obtain ⟨L, hL⟩ := hConv
  have hEq : lindyRLimit lam Ad B k = L := hL.limUnder_eq
  rw [hEq]
  exact hL

/-- Infinite-horizon backward Riccati equation for $R_k$:
$R_k = \mathrm{lindyRStep}(\lambda, A^d, Q_{k+1}, R_{k+1}, B_{k+1})$
(Appendix A, `appendix-a-proofs.tex` line 74). -/
theorem lindyRLimit_eq_lindyRStep
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    lindyRLimit lam Ad B k =
      lindyRStep lam Ad (lindyQLimit lam B (k + 1))
        (lindyRLimit lam Ad B (k + 1)) (B (k + 1)) := by
  have hLHS := tendsto_lindyRHorizon hlam hc hCB hρ hContr hB_lo hB_hi hAd k
  have hInv := tendsto_inv_lindyHessian_lindyQHorizon hlam B k
  have hR1 := tendsto_lindyRHorizon hlam hc hCB hρ hContr hB_lo hB_hi hAd (k + 1)
  have hRHS :
      Tendsto (fun K ↦ lindyRStep lam Ad (lindyQHorizon lam B K (k + 1))
          (lindyRHorizon lam Ad B K (k + 1)) (B (k + 1))) atTop
        (𝓝 (lindyRStep lam Ad (lindyQLimit lam B (k + 1))
          (lindyRLimit lam Ad B (k + 1)) (B (k + 1)))) := by
    simp only [lindyRStep_def]
    have hInv_ij : ∀ i j, Tendsto
        (fun K ↦ (lindyHessian lam (lindyQHorizon lam B K (k + 1)) (B (k + 1)))⁻¹ i j) atTop
        (𝓝 ((lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))⁻¹ i j)) :=
      fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j
    have hR1_ij : ∀ i j, Tendsto
        (fun K ↦ lindyRHorizon lam Ad B K (k + 1) i j) atTop
        (𝓝 (lindyRLimit lam Ad B (k + 1) i j)) :=
      fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR1 i) j
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
    refine (tendsto_const_nhds.mul (hInv_ij j l)).mul ?_
    refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun m _ ↦ ?_)
    exact (hR1_ij m l).mul tendsto_const_nhds
  have hEv :
      (fun K ↦ lindyRHorizon lam Ad B K k) =ᶠ[atTop]
        (fun K ↦ lindyRStep lam Ad (lindyQHorizon lam B K (k + 1))
          (lindyRHorizon lam Ad B K (k + 1)) (B (k + 1))) := by
    filter_upwards [eventually_gt_atTop k] with K hK
    exact lindyRHorizon_lt lam Ad B hK
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

private lemma vecNorm_lindyTauHorizonAux_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v)
    (m : ℕ) :
    ∀ k : ℕ,
      let r := lam / (lam + c)
      let MB := CB * Real.sqrt (Fintype.card ι : ℝ)
      let MR := r * MB / (1 - r * ρd)
      let Mτ0 := MB * vecNorm t + MR * vecNorm ((1 - Ad) *ᵥ μd)
      vecNorm (lindyTauHorizonAux lam Ad μd t B k m) ≤ r * Mτ0 / (1 - r) := by
  set r := lam / (lam + c)
  set MB := CB * Real.sqrt (Fintype.card ι : ℝ)
  set MR := r * MB / (1 - r * ρd)
  set Mτ0 := MB * vecNorm t + MR * vecNorm ((1 - Ad) *ᵥ μd)
  set Mτ := r * Mτ0 / (1 - r)
  have hr : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hr1 : 0 < 1 - r := by
    have : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hMR : 0 ≤ MR := div_nonneg (mul_nonneg hr (mul_nonneg hCB (Real.sqrt_nonneg _)))
    (by linarith)
  have hMτ0 : 0 ≤ Mτ0 := add_nonneg (mul_nonneg (mul_nonneg hCB (Real.sqrt_nonneg _))
    (vecNorm_nonneg t)) (mul_nonneg hMR (vecNorm_nonneg _))
  have hMτ : 0 ≤ Mτ := div_nonneg (mul_nonneg hr hMτ0) hr1.le
  have hBnorm : ∀ s, matFrobNorm (B s)ᵀ ≤ MB :=
    fun s ↦ matFrobNorm_transpose_le_of_mulVec_le hCB (hB_hi s)
  induction m with
  | zero =>
    intro k
    simpa [lindyTauHorizonAux_zero, vecNorm_zero] using hMτ
  | succ m ih =>
    intro k
    have hQ : (lindyQHorizonAux lam B (k + 1) m).PosSemidef :=
      posSemidef_lindyQHorizonAux hlam B m (k + 1)
    have hF : ∀ v, vecNormSq ((lam • (lindyHessian lam (lindyQHorizonAux lam B (k + 1) m)
        (B (k + 1)))⁻¹) *ᵥ v) ≤ r ^ 2 * vecNormSq v :=
      vecNormSq_smul_inv_lindyHessian_mulVec_le hlam hc hQ (hB_lo (k + 1))
    have hR : matFrobNorm (lindyRHorizonAux lam Ad B (k + 1) m) ≤ MR :=
      matFrobNorm_lindyRHorizonAux_le hlam hc hCB hρ hContr hB_lo hB_hi hAd m (k + 1)
    rw [lindyTauHorizonAux_succ, lindyTauStep_def]
    set w := (B (k + 1))ᵀ *ᵥ t + lindyTauHorizonAux lam Ad μd t B (k + 1) m -
      (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ *ᵥ ((1 - Ad) *ᵥ μd)
    set u := (lam • (lindyHessian lam (lindyQHorizonAux lam B (k + 1) m) (B (k + 1)))⁻¹) *ᵥ w
    have h1 : vecNorm u ≤ r * vecNorm w := by
      have hsq : (vecNorm u) ^ 2 ≤ (r * vecNorm w) ^ 2 := by
        rw [vecNorm_sq, mul_pow, vecNorm_sq]
        exact hF w
      nlinarith [vecNorm_nonneg u, mul_nonneg hr (vecNorm_nonneg w)]
    have h2 : vecNorm w ≤ Mτ0 + Mτ := by
      calc
        vecNorm w ≤ vecNorm ((B (k + 1))ᵀ *ᵥ t + lindyTauHorizonAux lam Ad μd t B (k + 1) m) +
            vecNorm ((lindyRHorizonAux lam Ad B (k + 1) m)ᵀ *ᵥ ((1 - Ad) *ᵥ μd)) :=
          vecNorm_sub_le _ _
        _ ≤ vecNorm ((B (k + 1))ᵀ *ᵥ t) + vecNorm (lindyTauHorizonAux lam Ad μd t B (k + 1) m) +
            vecNorm ((lindyRHorizonAux lam Ad B (k + 1) m)ᵀ *ᵥ ((1 - Ad) *ᵥ μd)) := by
          gcongr
          exact vecNorm_add_le _ _
        _ ≤ matFrobNorm (B (k + 1))ᵀ * vecNorm t + Mτ +
            matFrobNorm (lindyRHorizonAux lam Ad B (k + 1) m)ᵀ * vecNorm ((1 - Ad) *ᵥ μd) := by
          gcongr
          · exact vecNorm_mulVec_le_matFrobNorm _ _
          · exact ih (k + 1)
          · exact vecNorm_mulVec_le_matFrobNorm _ _
        _ ≤ MB * vecNorm t + Mτ + MR * vecNorm ((1 - Ad) *ᵥ μd) := by
          rw [matFrobNorm_transpose (lindyRHorizonAux lam Ad B (k + 1) m)]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right (hBnorm (k + 1)) (vecNorm_nonneg t)) le_rfl)
            (mul_le_mul_of_nonneg_right
              (matFrobNorm_lindyRHorizonAux_le hlam hc hCB hρ hContr hB_lo hB_hi hAd m (k + 1))
              (vecNorm_nonneg _))
        _ = Mτ0 + Mτ := by dsimp only [Mτ0]; ring
    have h3 : r * (Mτ0 + Mτ) = Mτ := by
      dsimp only [Mτ]
      field_simp [hr1.ne']
      ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hr).trans h3.le)

private lemma vecNorm_lindyTauHorizon_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (K k : ℕ) :
    let r := lam / (lam + c)
    let MB := CB * Real.sqrt (Fintype.card ι : ℝ)
    let MR := r * MB / (1 - r * ρd)
    let Mτ0 := MB * vecNorm t + MR * vecNorm ((1 - Ad) *ᵥ μd)
    vecNorm (lindyTauHorizon lam Ad μd t B K k) ≤ r * Mτ0 / (1 - r) := by
  rw [lindyTauHorizon_eq_aux]
  exact vecNorm_lindyTauHorizonAux_le hlam hc hCB hρ hContr hB_lo hB_hi hAd (K - k) k

/-- Convergence $\tau_{k,K} \to \tau_k$ as $K \to \infty$ under uniform sensitivity bounds and
$(\frac{\lambda}{\lambda + c}) \rho_d < 1$. -/
theorem tendsto_lindyTauHorizon
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    Tendsto (fun K ↦ lindyTauHorizon lam Ad μd t B K k) atTop
      (𝓝 (lindyTauLimit lam Ad μd t B k)) := by
  set r := lam / (lam + c)
  set MB := CB * Real.sqrt (Fintype.card ι : ℝ)
  set MR := r * MB / (1 - r * ρd)
  set Mτ0 := MB * vecNorm t + MR * vecNorm ((1 - Ad) *ᵥ μd)
  set Mτ := r * Mτ0 / (1 - r)
  set F := fun K s ↦ lam • (lindyHessian lam (lindyQHorizon lam B K (s + 1)) (B (s + 1)))⁻¹
  set vμ := (1 - Ad) *ᵥ μd
  have hr0 : 0 ≤ r := div_nonneg hlam.le (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hMR : 0 ≤ MR := div_nonneg (mul_nonneg hr0 (mul_nonneg hCB (Real.sqrt_nonneg _)))
    (by linarith)
  have hMτ0 : 0 ≤ Mτ0 := add_nonneg (mul_nonneg (mul_nonneg hCB (Real.sqrt_nonneg _))
    (vecNorm_nonneg t)) (mul_nonneg hMR (vecNorm_nonneg _))
  have hMτ : 0 ≤ Mτ := div_nonneg (mul_nonneg hr0 hMτ0) (by linarith)
  have hBnorm : ∀ s, matFrobNorm (B s)ᵀ ≤ MB :=
    fun s ↦ matFrobNorm_transpose_le_of_mulVec_le hCB (hB_hi s)
  have hrv_pos : 0 < r * vecNorm vμ + 1 := by
    have hnn : 0 ≤ r * vecNorm vμ := mul_nonneg hr0 (vecNorm_nonneg vμ)
    linarith
  have hδ_cauchy : ∀ s, ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ) +
        r * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
          lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ < ε := by
    intro s ε hε
    have hFlim : Tendsto (fun K ↦ F K s) atTop
        (𝓝 (lam • (lindyHessian lam (lindyQLimit lam B (s + 1)) (B (s + 1)))⁻¹)) :=
      tendsto_const_nhds.smul (tendsto_inv_lindyHessian_lindyQHorizon hlam B s)
    have hRlim : Tendsto (fun K ↦ lindyRHorizon lam Ad B K (s + 1)) atTop
        (𝓝 (lindyRLimit lam Ad B (s + 1))) :=
      tendsto_lindyRHorizon hlam hc hCB hρ hContr hB_lo hB_hi hAd (s + 1)
    obtain ⟨Ka, hKa⟩ := matFrobNorm_cauchy_of_tendsto hFlim ((ε / 2) / (Mτ0 + Mτ + 1))
      (div_pos (half_pos hε) (by linarith))
    obtain ⟨Kb, hKb⟩ := matFrobNorm_cauchy_of_tendsto hRlim ((ε / 2) / (r * vecNorm vμ + 1))
      (div_pos (half_pos hε) hrv_pos)
    refine ⟨max Ka Kb, fun K₁ h1 K₂ h2 ↦ ?_⟩
    have ha := hKa K₁ ((le_max_left _ _).trans h1) K₂ ((le_max_left _ _).trans h2)
    have hb := hKb K₁ ((le_max_right _ _).trans h1) K₂ ((le_max_right _ _).trans h2)
    have hta : matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ) < ε / 2 := by
      have h1' : matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ) ≤
          matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (matFrobNorm_nonneg _)
      exact h1'.trans_lt ((lt_div_iff₀ (by linarith : (0 : ℝ) < Mτ0 + Mτ + 1)).mp ha)
    have htb :
        r * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
          lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ < ε / 2 := by
      have h1' : r * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ ≤
          matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) * (r * vecNorm vμ + 1) := by
        have : r * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ =
            matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) * (r * vecNorm vμ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (matFrobNorm_nonneg _)
      exact h1'.trans_lt ((lt_div_iff₀ hrv_pos).mp hb)
    linarith
  have hstep : ∀ s K₁ K₂, s < K₁ → s < K₂ →
      vecNorm (lindyTauHorizon lam Ad μd t B K₁ s - lindyTauHorizon lam Ad μd t B K₂ s) ≤
        (matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ) +
          r * matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ) +
        r * vecNorm (lindyTauHorizon lam Ad μd t B K₁ (s + 1) -
          lindyTauHorizon lam Ad μd t B K₂ (s + 1)) := by
    intro s K₁ K₂ hK₁ hK₂
    rw [lindyTauHorizon_lt lam Ad μd t B hK₁, lindyTauHorizon_lt lam Ad μd t B hK₂,
      lindyTauStep_def, lindyTauStep_def]
    set u₁ := (B (s + 1))ᵀ *ᵥ t + lindyTauHorizon lam Ad μd t B K₁ (s + 1) -
      (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ *ᵥ vμ
    set u₂ := (B (s + 1))ᵀ *ᵥ t + lindyTauHorizon lam Ad μd t B K₂ (s + 1) -
      (lindyRHorizon lam Ad B K₂ (s + 1))ᵀ *ᵥ vμ
    have hsplit : F K₁ s *ᵥ u₁ - F K₂ s *ᵥ u₂ =
        (F K₁ s - F K₂ s) *ᵥ u₁ + F K₂ s *ᵥ (u₁ - u₂) := by
      rw [Matrix.sub_mulVec (F K₁ s) (F K₂ s) u₁, Matrix.mulVec_sub (F K₂ s) u₁ u₂]
      abel
    have hdiff_u :
        u₁ - u₂ =
          (lindyTauHorizon lam Ad μd t B K₁ (s + 1) -
            lindyTauHorizon lam Ad μd t B K₂ (s + 1)) -
          (lindyRHorizon lam Ad B K₁ (s + 1) -
            lindyRHorizon lam Ad B K₂ (s + 1))ᵀ *ᵥ vμ := by
      dsimp only [u₁, u₂]
      rw [Matrix.transpose_sub, Matrix.sub_mulVec]
      abel
    have hu₁_le : vecNorm u₁ ≤ Mτ0 + Mτ := by
      have hτ₁ : vecNorm (lindyTauHorizon lam Ad μd t B K₁ (s + 1)) ≤ Mτ :=
        vecNorm_lindyTauHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K₁ (s + 1)
      have hR₁ : matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1)) ≤ MR :=
        matFrobNorm_lindyRHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K₁ (s + 1)
      calc
        vecNorm u₁ ≤ vecNorm ((B (s + 1))ᵀ *ᵥ t + lindyTauHorizon lam Ad μd t B K₁ (s + 1)) +
            vecNorm ((lindyRHorizon lam Ad B K₁ (s + 1))ᵀ *ᵥ vμ) := vecNorm_sub_le _ _
        _ ≤ vecNorm ((B (s + 1))ᵀ *ᵥ t) + vecNorm (lindyTauHorizon lam Ad μd t B K₁ (s + 1)) +
            vecNorm ((lindyRHorizon lam Ad B K₁ (s + 1))ᵀ *ᵥ vμ) := by
          gcongr; exact vecNorm_add_le _ _
        _ ≤ matFrobNorm (B (s + 1))ᵀ * vecNorm t + Mτ +
            matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1))ᵀ * vecNorm vμ := by
          gcongr
          · exact vecNorm_mulVec_le_matFrobNorm _ _
          · exact vecNorm_mulVec_le_matFrobNorm _ _
        _ ≤ MB * vecNorm t + Mτ + MR * vecNorm vμ := by
          rw [matFrobNorm_transpose (lindyRHorizon lam Ad B K₁ (s + 1))]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right (hBnorm (s + 1)) (vecNorm_nonneg t)) le_rfl)
            (mul_le_mul_of_nonneg_right hR₁ (vecNorm_nonneg vμ))
        _ = Mτ0 + Mτ := by dsimp only [Mτ0, vμ]; ring
    have hF₂ : ∀ v, vecNorm (F K₂ s *ᵥ v) ≤ r * vecNorm v := by
      intro v
      have hsq : (vecNorm (F K₂ s *ᵥ v)) ^ 2 ≤ (r * vecNorm v) ^ 2 := by
        rw [vecNorm_sq, mul_pow, vecNorm_sq]
        exact vecNormSq_smul_inv_lindyHessian_mulVec_le hlam hc
          (posSemidef_lindyQHorizon hlam B K₂ (s + 1)) (hB_lo (s + 1)) v
      nlinarith [vecNorm_nonneg (F K₂ s *ᵥ v), mul_nonneg hr0 (vecNorm_nonneg v)]
    change vecNorm (F K₁ s *ᵥ u₁ - F K₂ s *ᵥ u₂) ≤ _
    rw [hsplit]
    calc
      vecNorm ((F K₁ s - F K₂ s) *ᵥ u₁ + F K₂ s *ᵥ (u₁ - u₂))
          ≤ vecNorm ((F K₁ s - F K₂ s) *ᵥ u₁) + vecNorm (F K₂ s *ᵥ (u₁ - u₂)) :=
        vecNorm_add_le _ _
      _ ≤ matFrobNorm (F K₁ s - F K₂ s) * vecNorm u₁ + r * vecNorm (u₁ - u₂) :=
        add_le_add (vecNorm_mulVec_le_matFrobNorm _ _) (hF₂ _)
      _ ≤ matFrobNorm (F K₁ s - F K₂ s) * (Mτ0 + Mτ) +
          r * (vecNorm (lindyTauHorizon lam Ad μd t B K₁ (s + 1) -
              lindyTauHorizon lam Ad μd t B K₂ (s + 1)) +
            matFrobNorm (lindyRHorizon lam Ad B K₁ (s + 1) -
              lindyRHorizon lam Ad B K₂ (s + 1)) * vecNorm vμ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hu₁_le (matFrobNorm_nonneg _)) ?_
        refine mul_le_mul_of_nonneg_left ?_ hr0
        rw [hdiff_u]
        refine (vecNorm_sub_le _ _).trans ?_
        have hv := vecNorm_mulVec_le_matFrobNorm
          (lindyRHorizon lam Ad B K₁ (s + 1) - lindyRHorizon lam Ad B K₂ (s + 1))ᵀ vμ
        rw [matFrobNorm_transpose] at hv
        exact add_le_add le_rfl hv
      _ = _ := by ring
  have hCauchy : ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      vecNorm (lindyTauHorizon lam Ad μd t B K₁ k - lindyTauHorizon lam Ad μd t B K₂ k) < ε := by
    intro ε hε
    have hpow : Tendsto (fun N : ℕ ↦ r ^ N * (2 * Mτ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (2 * Mτ)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (ε / 2) (half_pos hε)
    have htail : r ^ N * (2 * Mτ) < ε / 2 := by
      have h := hN N le_rfl
      have hnn : 0 ≤ r ^ N * (2 * Mτ) := mul_nonneg (pow_nonneg hr0 N) (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    set δ := (ε / 2) * (1 - r)
    have hδ : 0 < δ := mul_pos (half_pos hε) (by linarith)
    obtain ⟨Kfin, hKfin⟩ := exists_uniform_pair_bound_lt
      (P := fun j K₁' K₂' ↦
        matFrobNorm (F K₁' (k + j) - F K₂' (k + j)) * (Mτ0 + Mτ) +
          r * matFrobNorm (lindyRHorizon lam Ad B K₁' (k + j + 1) -
            lindyRHorizon lam Ad B K₂' (k + j + 1)) * vecNorm vμ < δ)
      (fun j ↦ hδ_cauchy (k + j) δ hδ) N
    refine ⟨max Kfin (k + N), fun K₁ h1 K₂ h2 ↦ ?_⟩
    have h1fin : Kfin ≤ K₁ := (le_max_left _ _).trans h1
    have h2fin : Kfin ≤ K₂ := (le_max_left _ _).trans h2
    have h1N : k + N ≤ K₁ := (le_max_right _ _).trans h1
    have h2N : k + N ≤ K₂ := (le_max_right _ _).trans h2
    have hiter := sum_geom_step_bound hr0
      (fun j ↦ vecNorm (lindyTauHorizon lam Ad μd t B K₁ (k + j) -
        lindyTauHorizon lam Ad μd t B K₂ (k + j)))
      (fun j ↦ matFrobNorm (F K₁ (k + j) - F K₂ (k + j)) * (Mτ0 + Mτ) +
        r * matFrobNorm (lindyRHorizon lam Ad B K₁ (k + j + 1) -
          lindyRHorizon lam Ad B K₂ (k + j + 1)) * vecNorm vμ) N
      (fun j hj ↦ by
        have hlt1 : k + j < K₁ := by omega
        have hlt2 : k + j < K₂ := by omega
        simpa [Nat.add_assoc] using hstep (k + j) K₁ K₂ hlt1 hlt2)
    have hsum_le :
        (∑ j ∈ Finset.range N, r ^ j *
          (matFrobNorm (F K₁ (k + j) - F K₂ (k + j)) * (Mτ0 + Mτ) +
            r * matFrobNorm (lindyRHorizon lam Ad B K₁ (k + j + 1) -
              lindyRHorizon lam Ad B K₂ (k + j + 1)) * vecNorm vμ)) ≤
        (∑ j ∈ Finset.range N, r ^ j) * δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact mul_le_mul_of_nonneg_left (hKfin j hj K₁ h1fin K₂ h2fin).le (pow_nonneg hr0 j)
    have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ :=
      sum_range_pow_le_inv_one_sub hr0 hr1 N
    have hfirst : (∑ j ∈ Finset.range N, r ^ j) * δ ≤ ε / 2 := by
      calc
        (∑ j ∈ Finset.range N, r ^ j) * δ ≤ (1 - r)⁻¹ * δ :=
          mul_le_mul_of_nonneg_right hgeom hδ.le
        _ = ε / 2 := by
          dsimp only [δ]
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 - r)]
    have hrem :
        vecNorm (lindyTauHorizon lam Ad μd t B K₁ (k + N) -
          lindyTauHorizon lam Ad μd t B K₂ (k + N)) ≤ 2 * Mτ := by
      have h1t := vecNorm_lindyTauHorizon_le (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi
        hAd K₁ (k + N)
      have h2t := vecNorm_lindyTauHorizon_le (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi
        hAd K₂ (k + N)
      exact (vecNorm_sub_le _ _).trans (by linarith)
    have hterm_tail :
        r ^ N * vecNorm (lindyTauHorizon lam Ad μd t B K₁ (k + N) -
          lindyTauHorizon lam Ad μd t B K₂ (k + N)) < ε / 2 :=
      (mul_le_mul_of_nonneg_left hrem (pow_nonneg hr0 N)).trans_lt htail
    have h0 := hiter
    simp only [Nat.add_zero] at h0
    linarith
  have hConv : ∃ L : ι → ℝ, Tendsto (fun K ↦ lindyTauHorizon lam Ad μd t B K k) atTop (𝓝 L) := by
    have hcoord : ∀ i, ∃ Li : ℝ,
        Tendsto (fun K ↦ lindyTauHorizon lam Ad μd t B K k i) atTop (𝓝 Li) := by
      intro i
      refine cauchySeq_tendsto_of_complete ?_
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hCauchy ε hε
      refine ⟨K₀, fun K₁ h1 K₂ h2 ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_apply_le_vecNorm _ i).trans_lt (hK₀ K₁ h1 K₂ h2)
    choose L hL using hcoord
    refine ⟨L, tendsto_pi_nhds.mpr hL⟩
  obtain ⟨L, hL⟩ := hConv
  have hEq : lindyTauLimit lam Ad μd t B k = L := hL.limUnder_eq
  rw [hEq]
  exact hL

/-- Infinite-horizon backward Riccati equation for $\tau_k$:
$\tau_k = \mathrm{lindyTauStep}(\lambda, A^d, \mu^d, t, Q_{k+1}, R_{k+1}, \tau_{k+1}, B_{k+1})$
(Appendix A, `appendix-a-proofs.tex` line 75). -/
theorem lindyTauLimit_eq_lindyTauStep
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    lindyTauLimit lam Ad μd t B k =
      lindyTauStep lam Ad μd t (lindyQLimit lam B (k + 1))
        (lindyRLimit lam Ad B (k + 1))
        (lindyTauLimit lam Ad μd t B (k + 1)) (B (k + 1)) := by
  have hLHS := tendsto_lindyTauHorizon (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi hAd k
  have hInv := tendsto_inv_lindyHessian_lindyQHorizon hlam B k
  have hR1 := tendsto_lindyRHorizon hlam hc hCB hρ hContr hB_lo hB_hi hAd (k + 1)
  have hτ1 := tendsto_lindyTauHorizon (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi hAd
    (k + 1)
  have hRHS :
      Tendsto (fun K ↦ lindyTauStep lam Ad μd t (lindyQHorizon lam B K (k + 1))
          (lindyRHorizon lam Ad B K (k + 1))
          (lindyTauHorizon lam Ad μd t B K (k + 1)) (B (k + 1))) atTop
        (𝓝 (lindyTauStep lam Ad μd t (lindyQLimit lam B (k + 1))
          (lindyRLimit lam Ad B (k + 1))
          (lindyTauLimit lam Ad μd t B (k + 1)) (B (k + 1)))) := by
    simp only [lindyTauStep_def]
    have hInv_ij : ∀ i j, Tendsto
        (fun K ↦ (lindyHessian lam (lindyQHorizon lam B K (k + 1)) (B (k + 1)))⁻¹ i j) atTop
        (𝓝 ((lindyHessian lam (lindyQLimit lam B (k + 1)) (B (k + 1)))⁻¹ i j)) :=
      fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j
    have hR1_ij : ∀ i j, Tendsto
        (fun K ↦ lindyRHorizon lam Ad B K (k + 1) i j) atTop
        (𝓝 (lindyRLimit lam Ad B (k + 1) i j)) :=
      fun i j ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR1 i) j
    have hτ1_i : ∀ i, Tendsto
        (fun K ↦ lindyTauHorizon lam Ad μd t B K (k + 1) i) atTop
        (𝓝 (lindyTauLimit lam Ad μd t B (k + 1) i)) :=
      fun i ↦ tendsto_pi_nhds.mp hτ1 i
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.add_apply, Matrix.transpose_apply]
    refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
    refine (tendsto_const_nhds.mul (hInv_ij i l)).mul ?_
    refine (tendsto_const_nhds.add (hτ1_i l)).sub ?_
    refine tendsto_finsetSum Finset.univ fun m _ ↦ ?_
    exact (hR1_ij m l).mul tendsto_const_nhds
  have hEv :
      (fun K ↦ lindyTauHorizon lam Ad μd t B K k) =ᶠ[atTop]
        (fun K ↦ lindyTauStep lam Ad μd t (lindyQHorizon lam B K (k + 1))
          (lindyRHorizon lam Ad B K (k + 1))
          (lindyTauHorizon lam Ad μd t B K (k + 1)) (B (k + 1))) := by
    filter_upwards [eventually_gt_atTop k] with K hK
    exact lindyTauHorizon_lt lam Ad μd t B hK
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

/-- Uniform Frobenius-norm bound on the infinite-horizon matrix sequence `lindyRLimit`. -/
theorem matFrobSq_lindyRLimit_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    (∑ i : ι, ∑ j : ι, (lindyRLimit lam Ad B k i j) ^ 2) ≤
      (((lam / (lam + c)) * (CB * Real.sqrt (Fintype.card ι : ℝ))) /
        (1 - (lam / (lam + c)) * ρd)) ^ 2 := by
  rw [← matFrobSq_eq_sum]
  have htend := (continuous_matFrobSq.tendsto _).comp
    (tendsto_lindyRHorizon hlam hc hCB hρ hContr hB_lo hB_hi hAd k)
  refine le_of_tendsto htend (Eventually.of_forall fun K ↦ ?_)
  dsimp only [Function.comp_apply]
  have hle := matFrobNorm_lindyRHorizon_le hlam hc hCB hρ hContr hB_lo hB_hi hAd K k
  rw [← matFrobNorm_sq]
  exact pow_le_pow_left₀ (matFrobNorm_nonneg _) hle 2

/-- Uniform squared Euclidean-norm bound on the infinite-horizon vector sequence `lindyTauLimit`. -/
theorem vecNormSq_lindyTauLimit_le
    {lam c CB ρd : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hCB : 0 ≤ CB) (hρ : 0 ≤ ρd)
    (hContr : (lam / (lam + c)) * ρd < 1)
    {Ad : Matrix ι ι ℝ} {μd t : ι → ℝ} {B : ℕ → Matrix ι ι ℝ}
    (hB_lo : ∀ s v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((B s)ᵀ * B s) *ᵥ v))
    (hB_hi : ∀ s v, vecNormSq (B s *ᵥ v) ≤ CB ^ 2 * vecNormSq v)
    (hAd : ∀ v, vecNormSq (Ad *ᵥ v) ≤ ρd ^ 2 * vecNormSq v) (k : ℕ) :
    let r := lam / (lam + c)
    let MB := CB * Real.sqrt (Fintype.card ι : ℝ)
    let MR := r * MB / (1 - r * ρd)
    let Mτ0 := MB * Real.sqrt (vecNormSq t) + MR * Real.sqrt (vecNormSq ((1 - Ad) *ᵥ μd))
    vecNormSq (lindyTauLimit lam Ad μd t B k) ≤ (r * Mτ0 / (1 - r)) ^ 2 := by
  have hsqrt : ∀ v : ι → ℝ, Real.sqrt (vecNormSq v) = vecNorm v :=
    fun v ↦ by rw [← vecNorm_sq, Real.sqrt_sq (vecNorm_nonneg v)]
  dsimp only
  simp only [hsqrt]
  have hcont : Continuous fun v : ι → ℝ ↦ vecNormSq v := by
    have heq : (fun v : ι → ℝ ↦ vecNormSq v) = fun v ↦ ∑ i : ι, v i * v i :=
      funext fun v ↦ vecNormSq_apply v
    rw [heq]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      Continuous.mul (continuous_apply i) (continuous_apply i)
  have htend := (hcont.tendsto _).comp
    (tendsto_lindyTauHorizon (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi hAd k)
  refine le_of_tendsto htend (Eventually.of_forall fun K ↦ ?_)
  dsimp only [Function.comp_apply]
  have hle := vecNorm_lindyTauHorizon_le (μd := μd) (t := t) hlam hc hCB hρ hContr hB_lo hB_hi hAd
    K k
  rw [← vecNorm_sq]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) hle 2

end InfiniteHorizonRiccatiLimits

end Papers.arxiv_2309_12735
