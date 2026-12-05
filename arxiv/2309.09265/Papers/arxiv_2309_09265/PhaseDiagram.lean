module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09265.TwoClusterAndSlowSwitching

/-!
# Phase-Diagram Symmetries, Exclusion Theorems, and Symmetric Classification

Formalization of global phase-diagram symmetries (Section II, Section IV, and Fig. 2(a)),
the pure pairwise Kuramoto–Sakaguchi baseline at $K = 0$ (Section III and Fig. 1(a)), the
complete classification of stable two-cluster equilibria at zero phase lags $\alpha = \beta = 0$
(Section IV remark and the negative-$K$ absence for $\beta = 0$), and general exclusion theorems
for bistability and slow switching (Section IV and Appendix D) from León, Muolo, Hata, and Nakao
(`arXiv:2309.09265v2`), proved under standard Lean axioms.

## Main declarations

- `twoThreeBodyRHS_neg_couplings`, `twoThreeBodyRHS_neg_lags_and_phases`: coupling-sign /
  phase-lag reversal $(K_1, K_2, \alpha, \beta) \mapsto (-K_1, -K_2, \alpha + \pi, \beta + \pi)$
  justifying $K_1 > 0$, and full $(\omega, \alpha, \beta, \theta) \mapsto (-\omega, -\alpha, -\beta,
  -\theta)$ parity symmetry of Eq. (1).
- `isLinearlyStableFullSync_neg_lags`, `isLinearlyStableIncoherent_neg_lag`,
  `isLinearlyStableTwoCluster_neg_lags_iff`, `slowSwitching_neg_lags_cycle_swap`: symmetry of
  all four dynamical regimes under $(\alpha, \beta) \mapsto (-\alpha, -\beta)$ (with cluster
  exchange $p \mapsto 1 - p$ swapping $\lambda_A \leftrightarrow \lambda_B$ in the slow-switching
  heteroclinic cycle), explaining the reflection symmetry $\alpha \leftrightarrow -\alpha$ of
  Fig. 2(a) ($\beta = 0$).
- `isLinearlyStableFullSync_zero_iff`, `no_stable_twoCluster_at_zero_K`,
  `no_slowSwitching_at_zero_K`: at $K = 0$ (Kuramoto–Sakaguchi model), no linearly stable
  two-cluster states or slow-switching cycles exist, and full synchronization and incoherence
  exchange stability sharply at $\cos\alpha = 0$ (Section III, Fig. 1(a)).
- `twoClusterEquilibrium_pi_of_zero_lags_pos_K`, `no_stable_twoCluster_zero_lags_of_neg_half_lt`:
  for $\alpha = \beta = 0$, every linearly stable two-cluster state at $K > 0$ has $\Delta = \pi$
  (Section IV remark), and no linearly stable two-cluster state exists for $-1/2 < K \le 0$.
- `bistable_sync_incoh_requires_pos_threeBody_cos`, `slowSwitching_implies_unstable_incoherent`,
  `slowSwitching_implies_no_stable_twoCluster_same_p`: coexistence of full synchronization and
  incoherence requires $K\cos\beta > 0$ (Section IV), slow switching unconditionally forces
  incoherence to be linearly unstable ($\cos\alpha > 0$), and no cluster fraction $p$ witnessing
  slow switching admits a stable two-cluster equilibrium at that same fraction $p$.
-/

public section

namespace Papers.arxiv_2309_09265

/-! ### Coupling-Sign, Lag-Parity, and $\beta = 0$ Reflection Symmetries (Sections II & IV) -/

/-- Reversing both coupling strengths $(K_1, K_2) \mapsto (-K_1, -K_2)$ is equivalent to shifting
both phase lags $(\alpha, \beta) \mapsto (\alpha + \pi, \beta + \pi)$ in Eq. (1), justifying
the convention $K_1 > 0$ in Section II. -/
theorem twoThreeBodyRHS_neg_couplings (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) :
    twoThreeBodyRHS ω (-K₁) (-K₂) α β θ j =
      twoThreeBodyRHS ω K₁ K₂ (α + Real.pi) (β + Real.pi) θ j := by
  simp only [twoThreeBodyRHS_def]
  have h₁ : ∀ k : Fin N, Real.sin (θ k - θ j + (α + Real.pi)) =
      -Real.sin (θ k - θ j + α) := by
    intro k
    have harg : θ k - θ j + (α + Real.pi) = (θ k - θ j + α) + Real.pi := by ring
    rw [harg, Real.sin_add_pi]
  have h₂ : ∀ k l : Fin N, Real.sin (θ k + θ l - 2 * θ j + (β + Real.pi)) =
      -Real.sin (θ k + θ l - 2 * θ j + β) := by
    intro k l
    have harg : θ k + θ l - 2 * θ j + (β + Real.pi) =
        (θ k + θ l - 2 * θ j + β) + Real.pi := by ring
    rw [harg, Real.sin_add_pi]
  simp_rw [h₁, h₂, Finset.sum_neg_distrib]
  ring

/-- Reversing the natural frequency, phase lags, and all phases simultaneously
$(\omega, \alpha, \beta, \theta) \mapsto (-\omega, -\alpha, -\beta, -\theta)$ negates the
vector field of Eq. (1). -/
theorem twoThreeBodyRHS_neg_lags_and_phases (ω K₁ K₂ α β : ℝ) {N : ℕ} (θ : Fin N → ℝ)
    (j : Fin N) :
    twoThreeBodyRHS (-ω) K₁ K₂ (-α) (-β) (fun k ↦ -θ k) j =
      -twoThreeBodyRHS ω K₁ K₂ α β θ j := by
  simp only [twoThreeBodyRHS_def]
  have h₁ : ∀ k : Fin N, Real.sin (-θ k - -θ j + -α) = -Real.sin (θ k - θ j + α) := by
    intro k
    have harg : -θ k - -θ j + -α = -(θ k - θ j + α) := by ring
    rw [harg, Real.sin_neg]
  have h₂ : ∀ k l : Fin N,
      Real.sin (-θ k + -θ l - 2 * -θ j + -β) = -Real.sin (θ k + θ l - 2 * θ j + β) := by
    intro k l
    have harg : -θ k + -θ l - 2 * -θ j + -β = -(θ k + θ l - 2 * θ j + β) := by ring
    rw [harg, Real.sin_neg]
  simp_rw [h₁, h₂, Finset.sum_neg_distrib]
  ring

/-- Linear stability of full synchronization is invariant under $(\alpha, \beta) \mapsto
(-\alpha, -\beta)$. -/
theorem isLinearlyStableFullSync_neg_lags (K α β : ℝ) :
    IsLinearlyStableFullSync K (-α) (-β) ↔ IsLinearlyStableFullSync K α β := by
  simp only [isLinearlyStableFullSync_def, Real.cos_neg]

/-- Linear stability of incoherence is invariant under $\alpha \mapsto -\alpha$. -/
theorem isLinearlyStableIncoherent_neg_lag (α : ℝ) :
    IsLinearlyStableIncoherent (-α) ↔ IsLinearlyStableIncoherent α := by
  simp only [isLinearlyStableIncoherent_def, Real.cos_neg]

private lemma cos_neg_twoPi_sub_neg (x y : ℝ) :
    Real.cos (-(2 * Real.pi - x) + -y) = Real.cos (-x + y) := by
  have harg : -(2 * Real.pi - x) + -y = -(-x + y) - 2 * Real.pi := by ring
  rw [harg, Real.cos_sub_two_pi, Real.cos_neg]

private lemma cos_pos_twoPi_sub_neg (x y : ℝ) :
    Real.cos ((2 * Real.pi - x) + -y) = Real.cos (x + y) := by
  have harg : (2 * Real.pi - x) + -y = -(x + y) + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi, Real.cos_neg]

private lemma cos_neg_two_twoPi_sub_neg (x y : ℝ) :
    Real.cos (-2 * (2 * Real.pi - x) + -y) = Real.cos (-2 * x + y) := by
  have harg : -2 * (2 * Real.pi - x) + -y =
      -(-2 * x + y) + ((-2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma cos_two_twoPi_sub_neg (x y : ℝ) :
    Real.cos (2 * (2 * Real.pi - x) + -y) = Real.cos (2 * x + y) := by
  have harg : 2 * (2 * Real.pi - x) + -y =
      -(2 * x + y) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma clusterDiffRHS_neg_lags_twoPiSub (K α β p Δ : ℝ) :
    clusterDiffRHS K (-α) (-β) p (2 * Real.pi - Δ) = -clusterDiffRHS K α β p Δ := by
  have h1 : Real.sin (-(2 * Real.pi - Δ) + -α) = -Real.sin (-Δ + α) := by
    have harg : -(2 * Real.pi - Δ) + -α = -(-Δ + α) - 2 * Real.pi := by ring
    rw [harg, Real.sin_sub_two_pi, Real.sin_neg]
  have h2 : Real.sin (2 * Real.pi - Δ + -α) = -Real.sin (Δ + α) := by
    have harg : 2 * Real.pi - Δ + -α = -(Δ + α) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg]
  have h3 : Real.sin (-(2 * Real.pi - Δ) + -β) = -Real.sin (-Δ + β) := by
    have harg : -(2 * Real.pi - Δ) + -β = -(-Δ + β) - 2 * Real.pi := by ring
    rw [harg, Real.sin_sub_two_pi, Real.sin_neg]
  have h4 : Real.sin (2 * Real.pi - Δ + -β) = -Real.sin (Δ + β) := by
    have harg : 2 * Real.pi - Δ + -β = -(Δ + β) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg]
  have h5 : Real.sin (-2 * (2 * Real.pi - Δ) + -β) = -Real.sin (-2 * Δ + β) := by
    have harg : -2 * (2 * Real.pi - Δ) + -β =
        -(-2 * Δ + β) + ((-2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have h6 : Real.sin (2 * (2 * Real.pi - Δ) + -β) = -Real.sin (2 * Δ + β) := by
    have harg : 2 * (2 * Real.pi - Δ) + -β =
        -(2 * Δ + β) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add,
    Real.sin_neg, h1, h2, h3, h4, h5, h6]
  ring

private lemma clusterDiffRHS_neg_lags_swap (K α β p Δ : ℝ) :
    clusterDiffRHS K (-α) (-β) (1 - p) Δ = clusterDiffRHS K α β p Δ := by
  have h1 : Real.sin (-Δ + -α) = -Real.sin (Δ + α) := by
    have harg : -Δ + -α = -(Δ + α) := by ring
    rw [harg, Real.sin_neg]
  have h2 : Real.sin (Δ + -α) = -Real.sin (-Δ + α) := by
    have harg : Δ + -α = -(-Δ + α) := by ring
    rw [harg, Real.sin_neg]
  have h3 : Real.sin (-Δ + -β) = -Real.sin (Δ + β) := by
    have harg : -Δ + -β = -(Δ + β) := by ring
    rw [harg, Real.sin_neg]
  have h4 : Real.sin (Δ + -β) = -Real.sin (-Δ + β) := by
    have harg : Δ + -β = -(-Δ + β) := by ring
    rw [harg, Real.sin_neg]
  have h5 : Real.sin (-2 * Δ + -β) = -Real.sin (2 * Δ + β) := by
    have harg : -2 * Δ + -β = -(2 * Δ + β) := by ring
    rw [harg, Real.sin_neg]
  have h6 : Real.sin (2 * Δ + -β) = -Real.sin (-2 * Δ + β) := by
    have harg : 2 * Δ + -β = -(-2 * Δ + β) := by ring
    rw [harg, Real.sin_neg]
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add,
    Real.sin_neg, h1, h2, h3, h4, h5, h6]
  ring

private lemma isTwoClusterEquilibrium_neg_lags_swap_iff (K α β p Δ : ℝ) :
    IsTwoClusterEquilibrium K (-α) (-β) (1 - p) Δ ↔ IsTwoClusterEquilibrium K α β p Δ := by
  simp only [isTwoClusterEquilibrium_def, clusterDiffRHS_neg_lags_swap]
  constructor <;> rintro ⟨h0, h1, hd0, hd1, hr⟩ <;> exact ⟨by linarith, by linarith, hd0, hd1, hr⟩

private lemma clusterLockingEigenvalue_neg_lags_swap (K α β p Δ : ℝ) :
    clusterLockingEigenvalue K (-α) (-β) (1 - p) Δ = clusterLockingEigenvalue K α β p Δ := by
  have h1 : Real.cos (-Δ + -α) = Real.cos (Δ + α) := by
    have harg : -Δ + -α = -(Δ + α) := by ring
    rw [harg, Real.cos_neg]
  have h2 : Real.cos (Δ + -α) = Real.cos (-Δ + α) := by
    have harg : Δ + -α = -(-Δ + α) := by ring
    rw [harg, Real.cos_neg]
  have h3 : Real.cos (-Δ + -β) = Real.cos (Δ + β) := by
    have harg : -Δ + -β = -(Δ + β) := by ring
    rw [harg, Real.cos_neg]
  have h4 : Real.cos (Δ + -β) = Real.cos (-Δ + β) := by
    have harg : Δ + -β = -(-Δ + β) := by ring
    rw [harg, Real.cos_neg]
  have h5 : Real.cos (-2 * Δ + -β) = Real.cos (2 * Δ + β) := by
    have harg : -2 * Δ + -β = -(2 * Δ + β) := by ring
    rw [harg, Real.cos_neg]
  have h6 : Real.cos (2 * Δ + -β) = Real.cos (-2 * Δ + β) := by
    have harg : 2 * Δ + -β = -(-2 * Δ + β) := by ring
    rw [harg, Real.cos_neg]
  simp only [clusterLockingEigenvalue_def, h1, h2, h3, h4, h5, h6]
  ring

private lemma clusterADisintegrationEigenvalue_neg_lags_swap (K α β p Δ : ℝ) :
    clusterADisintegrationEigenvalue K (-α) (-β) (1 - p) Δ =
      clusterBDisintegrationEigenvalue K α β p Δ := by
  have h1 : Real.cos (-Δ + -α) = Real.cos (Δ + α) := by
    have harg : -Δ + -α = -(Δ + α) := by ring
    rw [harg, Real.cos_neg]
  have h2 : Real.cos (-Δ + -β) = Real.cos (Δ + β) := by
    have harg : -Δ + -β = -(Δ + β) := by ring
    rw [harg, Real.cos_neg]
  have h3 : Real.cos (-2 * Δ + -β) = Real.cos (2 * Δ + β) := by
    have harg : -2 * Δ + -β = -(2 * Δ + β) := by ring
    rw [harg, Real.cos_neg]
  simp only [clusterADisintegrationEigenvalue_def, clusterBDisintegrationEigenvalue_def,
    Real.cos_neg, h1, h2, h3]
  ring

private lemma clusterBDisintegrationEigenvalue_neg_lags_swap (K α β p Δ : ℝ) :
    clusterBDisintegrationEigenvalue K (-α) (-β) (1 - p) Δ =
      clusterADisintegrationEigenvalue K α β p Δ := by
  have h := clusterADisintegrationEigenvalue_neg_lags_swap K (-α) (-β) (1 - p) Δ
  simp only [neg_neg, sub_sub_cancel] at h
  exact h.symm

/-- Linear stability of a two-cluster state is invariant under
$(\alpha, \beta, \Delta) \mapsto (-\alpha, -\beta, 2\pi - \Delta)$, matching the $\alpha
\leftrightarrow -\alpha$ symmetry in Fig. 2(a) ($\beta = 0$). -/
theorem isLinearlyStableTwoCluster_neg_lags_iff (K α β p Δ : ℝ) :
    IsLinearlyStableTwoCluster K (-α) (-β) p (2 * Real.pi - Δ) ↔
      IsLinearlyStableTwoCluster K α β p Δ := by
  have hL : clusterLockingEigenvalue K (-α) (-β) p (2 * Real.pi - Δ) =
      clusterLockingEigenvalue K α β p Δ := by
    simp only [clusterLockingEigenvalue_def, cos_neg_twoPi_sub_neg, cos_pos_twoPi_sub_neg,
      cos_neg_two_twoPi_sub_neg, cos_two_twoPi_sub_neg]
  have hA : clusterADisintegrationEigenvalue K (-α) (-β) p (2 * Real.pi - Δ) =
      clusterADisintegrationEigenvalue K α β p Δ := by
    simp only [clusterADisintegrationEigenvalue_def, Real.cos_neg, cos_neg_twoPi_sub_neg,
      cos_neg_two_twoPi_sub_neg]
  have hB : clusterBDisintegrationEigenvalue K (-α) (-β) p (2 * Real.pi - Δ) =
      clusterBDisintegrationEigenvalue K α β p Δ := by
    simp only [clusterBDisintegrationEigenvalue_def, Real.cos_neg, cos_pos_twoPi_sub_neg,
      cos_two_twoPi_sub_neg]
  simp only [isLinearlyStableTwoCluster_def, isTwoClusterEquilibrium_def,
    clusterDiffRHS_neg_lags_twoPiSub, hL, hA, hB, neg_eq_zero]
  constructor
  · rintro ⟨⟨hp0, hp1, hd0, hd1, hr⟩, h1, h2, h3⟩
    exact ⟨⟨hp0, hp1, by linarith, by linarith, hr⟩, h1, h2, h3⟩
  · rintro ⟨⟨hp0, hp1, hd0, hd1, hr⟩, h1, h2, h3⟩
    exact ⟨⟨hp0, hp1, by linarith, by linarith, hr⟩, h1, h2, h3⟩

/-- Under $(\alpha, \beta) \mapsto (-\alpha, -\beta)$ and cluster exchange $p \mapsto 1 - p$,
any slow-switching triple $\Delta_1 < \Delta_2 < \Delta_3$ remains a heteroclinic cycle between
$\Delta_1$ and $\Delta_3$ with the roles of the cluster-$A$ and cluster-$B$ disintegration
eigenvalues swapped ($\lambda_A \leftrightarrow \lambda_B$). -/
theorem slowSwitching_neg_lags_cycle_swap {K α β : ℝ}
    (h : IsStableSlowSwitching K (-α) (-β)) :
    ∃ p Δ₁ Δ₂ Δ₃ : ℝ,
      IsTwoClusterEquilibrium K α β p Δ₁ ∧
      IsTwoClusterEquilibrium K α β p Δ₂ ∧
      IsTwoClusterEquilibrium K α β p Δ₃ ∧
      Δ₁ < Δ₂ ∧ Δ₂ < Δ₃ ∧
      ¬ IsLinearlyStableFullSync K α β ∧
      0 < clusterLockingEigenvalue K α β p Δ₂ ∧
      clusterLockingEigenvalue K α β p Δ₁ < 0 ∧
      clusterLockingEigenvalue K α β p Δ₃ < 0 ∧
      clusterADisintegrationEigenvalue K α β p Δ₁ < 0 ∧
      0 < clusterBDisintegrationEigenvalue K α β p Δ₁ ∧
      0 < clusterADisintegrationEigenvalue K α β p Δ₃ ∧
      clusterBDisintegrationEigenvalue K α β p Δ₃ < 0 := by
  rcases h with ⟨p, Δ₁, Δ₂, Δ₃, he1, he2, he3, h12, h23, hsync, hL2, hL1, hL3,
    hA1, hB1, hA3, hB3⟩
  have he1' : IsTwoClusterEquilibrium K α β (1 - p) Δ₁ := by
    have hs := (isTwoClusterEquilibrium_neg_lags_swap_iff K (-α) (-β) p Δ₁).mpr he1
    simpa only [neg_neg] using hs
  have he2' : IsTwoClusterEquilibrium K α β (1 - p) Δ₂ := by
    have hs := (isTwoClusterEquilibrium_neg_lags_swap_iff K (-α) (-β) p Δ₂).mpr he2
    simpa only [neg_neg] using hs
  have he3' : IsTwoClusterEquilibrium K α β (1 - p) Δ₃ := by
    have hs := (isTwoClusterEquilibrium_neg_lags_swap_iff K (-α) (-β) p Δ₃).mpr he3
    simpa only [neg_neg] using hs
  have hL : ∀ Δ : ℝ, clusterLockingEigenvalue K α β (1 - p) Δ =
      clusterLockingEigenvalue K (-α) (-β) p Δ := by
    intro Δ
    have hs := clusterLockingEigenvalue_neg_lags_swap K (-α) (-β) p Δ
    simpa only [neg_neg] using hs
  have hA : ∀ Δ : ℝ, clusterADisintegrationEigenvalue K α β (1 - p) Δ =
      clusterBDisintegrationEigenvalue K (-α) (-β) p Δ := by
    intro Δ
    have hs := clusterADisintegrationEigenvalue_neg_lags_swap K (-α) (-β) p Δ
    simpa only [neg_neg] using hs
  have hB : ∀ Δ : ℝ, clusterBDisintegrationEigenvalue K α β (1 - p) Δ =
      clusterADisintegrationEigenvalue K (-α) (-β) p Δ := by
    intro Δ
    have hs := clusterBDisintegrationEigenvalue_neg_lags_swap K (-α) (-β) p Δ
    simpa only [neg_neg] using hs
  refine ⟨1 - p, Δ₁, Δ₂, Δ₃, he1', he2', he3', h12, h23,
    by rwa [isLinearlyStableFullSync_neg_lags] at hsync,
    by rwa [hL], by rwa [hL], by rwa [hL],
    by rwa [hA], by rwa [hB], by rwa [hA], by rwa [hB]⟩

private lemma sin_ne_zero_of_Ioo_two_pi {Δ : ℝ} (hd0 : 0 < Δ) (hd2pi : Δ < 2 * Real.pi)
    (hne : Δ ≠ Real.pi) : Real.sin Δ ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have h0 : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
  have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
  have hk1 : k = 1 := by
    have hk0 : 0 < k := by exact_mod_cast h0
    have hk2 : k < 2 := by exact_mod_cast h2
    omega
  rw [hk1, Int.cast_one, one_mul] at hk
  exact hne hk.symm

/-! ### Pure Pairwise Kuramoto–Sakaguchi Baseline at $K = 0$ (Section III, Fig. 1(a)) -/

/-- At $K = 0$ (Kuramoto–Sakaguchi model), linear stability of full synchronization is exact
complementarity with linear stability of incoherence (`cos α > 0`). -/
theorem isLinearlyStableFullSync_zero_iff (α β : ℝ) :
    IsLinearlyStableFullSync 0 α β ↔ IsLinearlyUnstableIncoherent α := by
  simp [isLinearlyStableFullSync_def, isLinearlyUnstableIncoherent_def]

/-- At $K = 0$, the Kuramoto–Sakaguchi model admits no linearly stable two-cluster state for any
phase lags $(\alpha, \beta)$, cluster fraction $p$, or separation $\Delta$. -/
theorem no_stable_twoCluster_at_zero_K (α β p Δ : ℝ) :
    ¬ IsLinearlyStableTwoCluster 0 α β p Δ := by
  rintro ⟨⟨_, _, hd0, hd2pi, hr⟩, _, hA, hB⟩
  have hid :
      (1 - Real.cos Δ) *
        (clusterADisintegrationEigenvalue 0 α β p Δ +
          clusterBDisintegrationEigenvalue 0 α β p Δ) =
      Real.sin Δ * clusterDiffRHS 0 α β p Δ := by
    have hs1 : Real.sin (-Δ + α) = -Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α := by
      have h : -Δ + α = α - Δ := by ring
      rw [h, Real.sin_sub]
      ring
    have hs2 : Real.sin (Δ + α) = Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α :=
      Real.sin_add Δ α
    have hc1 : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
      have h : -Δ + α = α - Δ := by ring
      rw [h, Real.cos_sub]
      ring
    have hc2 : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
      Real.cos_add Δ α
    have hpyth : Real.sin Δ ^ 2 + Real.cos Δ ^ 2 = 1 := Real.sin_sq_add_cos_sq Δ
    simp only [clusterADisintegrationEigenvalue_def, clusterBDisintegrationEigenvalue_def,
      clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add, zero_mul, mul_zero,
      sub_zero, add_zero, hs1, hs2, hc1, hc2]
    linear_combination Real.cos α * hpyth
  rw [hr, mul_zero] at hid
  have hcos_lt : Real.cos Δ < 1 := by
    by_contra hge
    push Not at hge
    have hcos1 : Real.cos Δ = 1 := le_antisymm (Real.cos_le_one Δ) hge
    have hsin0 : Real.sin Δ = 0 := by nlinarith [Real.sin_sq_add_cos_sq Δ]
    have hpi : Δ = Real.pi := by
      by_contra hne
      exact sin_ne_zero_of_Ioo_two_pi hd0 hd2pi hne hsin0
    rw [hpi, Real.cos_pi] at hcos1
    linarith
  have hpos : 0 < 1 - Real.cos Δ := sub_pos.mpr hcos_lt
  have hsum :
      clusterADisintegrationEigenvalue 0 α β p Δ +
        clusterBDisintegrationEigenvalue 0 α β p Δ = 0 :=
    (mul_eq_zero.mp hid).resolve_left hpos.ne'
  linarith

/-- At $K = 0$, the Kuramoto–Sakaguchi model admits no stable slow-switching heteroclinic cycle. -/
theorem no_slowSwitching_at_zero_K (α β : ℝ) :
    ¬ IsStableSlowSwitching 0 α β := by
  rintro ⟨p, Δ₁, Δ₂, Δ₃, he1, he2, he3, h12, h23, _, hL2, _⟩
  have hfactor : ∀ Δ : ℝ, clusterDiffRHS 0 α β p Δ =
      2 * Real.sin (Δ / 2) *
        ((2 * p - 1) * Real.sin α * Real.sin (Δ / 2) - Real.cos α * Real.cos (Δ / 2)) := by
    intro Δ
    have hs1 : Real.sin (-Δ + α) = -Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α := by
      have h : -Δ + α = α - Δ := by ring
      rw [h, Real.sin_sub]
      ring
    have hs2 : Real.sin (Δ + α) = Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α :=
      Real.sin_add Δ α
    have hsd : Real.sin Δ = 2 * Real.sin (Δ / 2) * Real.cos (Δ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (Δ / 2)
    have hcd : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
      have hc : Real.cos Δ = Real.cos (Δ / 2) ^ 2 - Real.sin (Δ / 2) ^ 2 := by
        simpa [two_mul, sq] using Real.cos_two_mul' (Δ / 2)
      linarith [Real.cos_sq_add_sin_sq (Δ / 2)]
    simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add, zero_mul,
      mul_zero, sub_zero, add_zero, hs1, hs2, hsd, hcd]
    ring
  have hzero : ∀ Δ : ℝ, 0 < Δ → Δ < 2 * Real.pi → clusterDiffRHS 0 α β p Δ = 0 →
      (2 * p - 1) * Real.sin α * Real.sin (Δ / 2) = Real.cos α * Real.cos (Δ / 2) := by
    intro Δ hd0 hd2pi hrhs
    rw [hfactor] at hrhs
    have hsin_pos : 0 < Real.sin (Δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlin := (mul_eq_zero.mp hrhs).resolve_left (mul_pos two_pos hsin_pos).ne'
    linarith
  have eq1 := hzero Δ₁ he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2
  have eq2 := hzero Δ₂ he2.2.2.1 he2.2.2.2.1 he2.2.2.2.2
  have hcos_prod :
      Real.cos α * Real.sin ((Δ₂ - Δ₁) / 2) = 0 := by
    have hsub : Real.sin ((Δ₂ - Δ₁) / 2) =
        Real.sin (Δ₂ / 2) * Real.cos (Δ₁ / 2) - Real.cos (Δ₂ / 2) * Real.sin (Δ₁ / 2) := by
      have harg : (Δ₂ - Δ₁) / 2 = Δ₂ / 2 - Δ₁ / 2 := by ring
      rw [harg, Real.sin_sub]
    rw [hsub, mul_sub]
    have hmul1 : Real.cos α * (Real.sin (Δ₂ / 2) * Real.cos (Δ₁ / 2)) =
        (2 * p - 1) * Real.sin α * Real.sin (Δ₁ / 2) * Real.sin (Δ₂ / 2) := by
      calc
        Real.cos α * (Real.sin (Δ₂ / 2) * Real.cos (Δ₁ / 2))
          = (Real.cos α * Real.cos (Δ₁ / 2)) * Real.sin (Δ₂ / 2) := by ring
        _ = ((2 * p - 1) * Real.sin α * Real.sin (Δ₁ / 2)) * Real.sin (Δ₂ / 2) := by rw [← eq1]
        _ = (2 * p - 1) * Real.sin α * Real.sin (Δ₁ / 2) * Real.sin (Δ₂ / 2) := by ring
    have hmul2 : Real.cos α * (Real.cos (Δ₂ / 2) * Real.sin (Δ₁ / 2)) =
        (2 * p - 1) * Real.sin α * Real.sin (Δ₁ / 2) * Real.sin (Δ₂ / 2) := by
      calc
        Real.cos α * (Real.cos (Δ₂ / 2) * Real.sin (Δ₁ / 2))
          = (Real.cos α * Real.cos (Δ₂ / 2)) * Real.sin (Δ₁ / 2) := by ring
        _ = ((2 * p - 1) * Real.sin α * Real.sin (Δ₂ / 2)) * Real.sin (Δ₁ / 2) := by rw [← eq2]
        _ = (2 * p - 1) * Real.sin α * Real.sin (Δ₁ / 2) * Real.sin (Δ₂ / 2) := by ring
    linarith
  have hdiff_sin_pos : 0 < Real.sin ((Δ₂ - Δ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [he1.2.2.1, he2.2.2.2.1])
  have hcos_zero : Real.cos α = 0 := (mul_eq_zero.mp hcos_prod).resolve_right hdiff_sin_pos.ne'
  have hsin_ne : Real.sin α ≠ 0 := by
    intro hs
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hp_half : p = 1 / 2 := by
    have hsin1_pos : 0 < Real.sin (Δ₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [he1.2.2.1]) (by linarith [he1.2.2.2.1])
    rw [hcos_zero, zero_mul] at eq1
    have hp0 : 2 * p - 1 = 0 :=
      ((mul_eq_zero.mp ((mul_eq_zero.mp eq1).resolve_right hsin1_pos.ne')).resolve_right hsin_ne)
    linarith
  have hL2_zero : clusterLockingEigenvalue 0 α β p Δ₂ = 0 := by
    have hc1 : Real.cos (-Δ₂ + α) = Real.cos Δ₂ * Real.cos α + Real.sin Δ₂ * Real.sin α := by
      have h : -Δ₂ + α = α - Δ₂ := by ring
      rw [h, Real.cos_sub]
      ring
    have hc2 : Real.cos (Δ₂ + α) = Real.cos Δ₂ * Real.cos α - Real.sin Δ₂ * Real.sin α :=
      Real.cos_add Δ₂ α
    simp only [clusterLockingEigenvalue_def, zero_mul, add_zero, sub_zero, mul_zero,
      hc1, hc2, hcos_zero, hp_half]
    ring
  linarith

/-! ### Symmetric $\alpha = \beta = 0$ Classification and Negative-$K$ Absence (Section IV) -/

/-- When $\alpha = \beta = 0$ and $K > 0$, every linearly stable two-cluster equilibrium
satisfies $\Delta = \pi$ (completing the uniqueness half of the Section IV remark). -/
theorem twoClusterEquilibrium_pi_of_zero_lags_pos_K {K p Δ : ℝ} (hK : 0 < K)
    (h : IsLinearlyStableTwoCluster K 0 0 p Δ) :
    Δ = Real.pi := by
  by_contra hne
  rcases h with ⟨⟨hp0, hp1, hd0, hd2pi, hr⟩, hL, _, _⟩
  have hsin_ne : Real.sin Δ ≠ 0 := sin_ne_zero_of_Ioo_two_pi hd0 hd2pi hne
  have hr_fac :
      clusterDiffRHS K 0 0 p Δ =
        -Real.sin Δ *
          (1 + 4 * p * (1 - p) * K + 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ) := by
    have h2s : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
    have hneg2 : Real.sin (-2 * Δ) = -Real.sin (2 * Δ) := by
      rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.sin_neg]
    simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, add_zero, Real.sin_zero,
      Real.sin_neg, hneg2, h2s]
    ring
  rw [hr_fac, mul_eq_zero] at hr
  have hroot : 1 + 4 * p * (1 - p) * K + 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ = 0 :=
    hr.resolve_left (neg_ne_zero.mpr hsin_ne)
  have hL_id :
      2 * K * (p ^ 2 + (1 - p) ^ 2) * clusterLockingEigenvalue K 0 0 p Δ =
        (2 * K * (p ^ 2 + (1 - p) ^ 2) * Real.sin Δ) ^ 2 -
          (1 + 4 * p * (1 - p) * K + 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ) *
            (2 * K * (p ^ 2 + (1 - p) ^ 2) * Real.cos Δ) := by
    have hc2 : Real.cos (2 * Δ) = 2 * Real.cos Δ ^ 2 - 1 := Real.cos_two_mul Δ
    have hneg2 : Real.cos (-2 * Δ) = Real.cos (2 * Δ) := by
      rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.cos_neg]
    have hpyth : Real.sin Δ ^ 2 + Real.cos Δ ^ 2 = 1 := Real.sin_sq_add_cos_sq Δ
    simp only [clusterLockingEigenvalue_def, add_zero, Real.cos_neg, hneg2, hc2]
    linear_combination -((2 * K * (p ^ 2 + (1 - p) ^ 2)) ^ 2) * hpyth
  rw [hroot, zero_mul, sub_zero] at hL_id
  have hcoeff_pos : 0 < 2 * K * (p ^ 2 + (1 - p) ^ 2) := by
    have hsq : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith
    nlinarith
  have hsq_pos : 0 < (2 * K * (p ^ 2 + (1 - p) ^ 2) * Real.sin Δ) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hcoeff_pos.ne' hsin_ne)
  have hL_neg : 2 * K * (p ^ 2 + (1 - p) ^ 2) * clusterLockingEigenvalue K 0 0 p Δ < 0 :=
    mul_neg_of_pos_of_neg hcoeff_pos hL
  linarith

/-- For zero phase lags $\alpha = \beta = 0$ and $-1/2 < K \le 0$ (where full synchronization
is stable), no linearly stable two-cluster state exists (in contrast to $\beta = 1$, where
bistability with full synchronization persists into $K < 0$; Section IV and Fig. 2). -/
theorem no_stable_twoCluster_zero_lags_of_neg_half_lt {K : ℝ} (hK_low : -(1 / 2 : ℝ) < K)
    (hK_le : K ≤ 0) (p Δ : ℝ) :
    ¬ IsLinearlyStableTwoCluster K 0 0 p Δ := by
  rintro ⟨⟨hp0, hp1, hd0, hd2pi, hr⟩, hL, _, _⟩
  by_cases hpi : Δ = Real.pi
  · subst hpi
    have hpos : 0 < clusterLockingEigenvalue K 0 0 p Real.pi := by
      rw [clusterLockingEigenvalue_pi_zero_lags]
      have hsq : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg _
      have : 2 * K * (2 * p - 1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
      linarith
    linarith
  · have hsin_ne : Real.sin Δ ≠ 0 := sin_ne_zero_of_Ioo_two_pi hd0 hd2pi hpi
    have hr_fac :
        clusterDiffRHS K 0 0 p Δ =
          -Real.sin Δ *
            (1 + 4 * p * (1 - p) * K + 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ) := by
      have h2s : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
      have hneg2 : Real.sin (-2 * Δ) = -Real.sin (2 * Δ) := by
        rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.sin_neg]
      simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, add_zero,
        Real.sin_zero, Real.sin_neg, hneg2, h2s]
      ring
    rw [hr_fac, mul_eq_zero] at hr
    have hroot : 1 + 4 * p * (1 - p) * K + 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ = 0 :=
      hr.resolve_left (neg_ne_zero.mpr hsin_ne)
    have hcos_le : Real.cos Δ ≤ 1 := Real.cos_le_one Δ
    have hcos_ge : -1 ≤ Real.cos Δ := Real.neg_one_le_cos Δ
    have hsq_nonneg : 0 ≤ p ^ 2 + (1 - p) ^ 2 := by positivity
    have hK_cos : 2 * (p ^ 2 + (1 - p) ^ 2) * K * Real.cos Δ ≥
        -2 * (p ^ 2 + (1 - p) ^ 2) * (-K) := by
      have hc : 0 ≤ 2 * (p ^ 2 + (1 - p) ^ 2) * (-K) := by
        exact mul_nonneg (mul_nonneg two_pos.le hsq_nonneg) (by linarith)
      have h1 : (2 * (p ^ 2 + (1 - p) ^ 2) * (-K)) * (-1) ≤
          (2 * (p ^ 2 + (1 - p) ^ 2) * (-K)) * (-Real.cos Δ) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hc
      linarith
    have hid_sum : 4 * p * (1 - p) + 2 * (p ^ 2 + (1 - p) ^ 2) = 2 := by ring
    nlinarith

/-! ### General Exclusion Theorems: Bistability and Slow Switching (Section IV & Appendix D) -/

/-- Coexistence (bistability) of full synchronization and the incoherent state requires
$K\cos\beta > 0$, explaining why bistability vanishes at $K = 0$ and is induced by the
three-body coupling term (Section IV). -/
theorem bistable_sync_incoh_requires_pos_threeBody_cos (K α β : ℝ)
    (hsync : IsLinearlyStableFullSync K α β) (hincoh : IsLinearlyStableIncoherent α) :
    0 < K * Real.cos β := by
  rw [isLinearlyStableFullSync_def] at hsync
  rw [isLinearlyStableIncoherent_def] at hincoh
  linarith

private lemma clusterDiffRHS_cot_half_cubic_general (K α β p x : ℝ)
    (hsin : Real.sin (x / 2) ≠ 0) :
    let c : ℝ := Real.cos (x / 2)
    let s : ℝ := Real.sin (x / 2)
    let A : ℝ := -(Real.cos α + 2 * K * Real.cos β)
    let B : ℝ := (2 * p - 1) * (Real.sin α + 4 * K * Real.sin β)
    let C : ℝ := -Real.cos α + 2 * (2 * p - 1) ^ 2 * K * Real.cos β
    let D : ℝ := (2 * p - 1) * Real.sin α
    clusterDiffRHS K α β p x =
      2 * s ^ 4 * (A * (c / s) ^ 3 + B * (c / s) ^ 2 + C * (c / s) + D) := by
  dsimp only
  set c : ℝ := Real.cos (x / 2)
  set s : ℝ := Real.sin (x / 2)
  have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
  have hsx : Real.sin x = 2 * s * c := by
    simpa [c, s, two_mul, mul_comm, mul_left_comm, mul_assoc] using Real.sin_two_mul (x / 2)
  have hcx : Real.cos x = c ^ 2 - s ^ 2 := by
    simpa [c, s, two_mul, sq] using Real.cos_two_mul' (x / 2)
  have hs2x : Real.sin (2 * x) = 4 * s * c * (c ^ 2 - s ^ 2) := by
    rw [Real.sin_two_mul, hsx, hcx]
    ring
  have hc2x : Real.cos (2 * x) = c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4 := by
    rw [Real.cos_two_mul', hsx, hcx]
    ring
  have hsin_neg_a : Real.sin (-x + α) = -Real.sin x * Real.cos α + Real.cos x * Real.sin α := by
    rw [show (-x + α : ℝ) = α - x by ring, Real.sin_sub]; ring
  have hsin_pos_a : Real.sin (x + α) = Real.sin x * Real.cos α + Real.cos x * Real.sin α :=
    Real.sin_add x α
  have hsin_neg_b : Real.sin (-x + β) = -Real.sin x * Real.cos β + Real.cos x * Real.sin β := by
    rw [show (-x + β : ℝ) = β - x by ring, Real.sin_sub]; ring
  have hsin_pos_b : Real.sin (x + β) = Real.sin x * Real.cos β + Real.cos x * Real.sin β :=
    Real.sin_add x β
  have hsin_neg_2b :
      Real.sin (-2 * x + β) = -Real.sin (2 * x) * Real.cos β + Real.cos (2 * x) * Real.sin β := by
    rw [show (-2 * x + β : ℝ) = β - 2 * x by ring, Real.sin_sub]; ring
  have hsin_pos_2b :
      Real.sin (2 * x + β) = Real.sin (2 * x) * Real.cos β + Real.cos (2 * x) * Real.sin β :=
    Real.sin_add (2 * x) β
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add,
    hsin_neg_a, hsin_pos_a, hsin_neg_b, hsin_pos_b, hsin_neg_2b, hsin_pos_2b,
    hsx, hcx, hs2x, hc2x]
  field_simp [hsin]
  linear_combination
    (2 * s * c * (Real.cos α + 4 * p * (1 - p) * K * Real.cos β) -
      (2 * p - 1) * Real.sin α * (1 + 2 * s ^ 2) -
      (2 * p - 1) * K * Real.sin β * (c ^ 2 + s ^ 2 + 1)) * hpyth

private lemma clusterDiffRHS_eq_zero_of_cubic_zero (K α β p Δ₂ : ℝ)
    (hA : -(Real.cos α + 2 * K * Real.cos β) = 0)
    (hB : (2 * p - 1) * (Real.sin α + 4 * K * Real.sin β) = 0)
    (hC : -Real.cos α + 2 * (2 * p - 1) ^ 2 * K * Real.cos β = 0)
    (hD : (2 * p - 1) * Real.sin α = 0) :
    clusterLockingEigenvalue K α β p Δ₂ = 0 := by
  have hrhs_zero : (fun x : ℝ ↦ clusterDiffRHS K α β p x) = fun _ ↦ 0 := by
    funext x
    by_cases hsin : Real.sin (x / 2) = 0
    · rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨k, hk⟩
      have hx : x = k * (2 * Real.pi) := by linarith
      have hsin_k : Real.sin (-x + α) = Real.sin α := by
        rw [hx, show -(k * (2 * Real.pi)) + α = α + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
      have hsin_k' : Real.sin (x + α) = Real.sin α := by
        rw [hx, show k * (2 * Real.pi) + α = α + (k : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      have hsin_b : Real.sin (-x + β) = Real.sin β := by
        rw [hx, show -(k * (2 * Real.pi)) + β = β + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
      have hsin_b' : Real.sin (x + β) = Real.sin β := by
        rw [hx, show k * (2 * Real.pi) + β = β + (k : ℝ) * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]
      have hsin_2b : Real.sin (-2 * x + β) = Real.sin β := by
        rw [hx, show -2 * (k * (2 * Real.pi)) + β = β + ((-2 * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
      have hsin_2b' : Real.sin (2 * x + β) = Real.sin β := by
        rw [hx, show 2 * (k * (2 * Real.pi)) + β = β + ((2 * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
      simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add,
        hsin_k, hsin_k', hsin_b, hsin_b', hsin_2b, hsin_2b']
      ring
    · rw [clusterDiffRHS_cot_half_cubic_general K α β p x hsin, hA, hB, hC, hD]
      ring
  have hder := hasDerivAt_clusterDiffRHS K α β p Δ₂
  rw [hrhs_zero] at hder
  exact ((hasDerivAt_const Δ₂ (0 : ℝ)).unique hder).symm

private lemma cot_half_strictAntiOn {Δ₁ Δ₂ : ℝ} (h10 : 0 < Δ₁) (h12 : Δ₁ < Δ₂)
    (h2pi : Δ₂ < 2 * Real.pi) :
    Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) < Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) := by
  have hs1 : 0 < Real.sin (Δ₁ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (Δ₂ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_lt_div_iff₀ hs2 hs1]
  have hsub : Real.sin ((Δ₂ - Δ₁) / 2) =
      Real.sin (Δ₂ / 2) * Real.cos (Δ₁ / 2) - Real.cos (Δ₂ / 2) * Real.sin (Δ₁ / 2) := by
    rw [show (Δ₂ - Δ₁) / 2 = Δ₂ / 2 - Δ₁ / 2 by ring, Real.sin_sub]
  have hpos : 0 < Real.sin ((Δ₂ - Δ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

private lemma cubic_factor_from_three_roots {A B C D t₁ t₂ t₃ : ℝ}
    (h1 : A * t₁ ^ 3 + B * t₁ ^ 2 + C * t₁ + D = 0)
    (h2 : A * t₂ ^ 3 + B * t₂ ^ 2 + C * t₂ + D = 0)
    (h3 : A * t₃ ^ 3 + B * t₃ ^ 2 + C * t₃ + D = 0)
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃) :
    B = -A * (t₁ + t₂ + t₃) ∧
      C = A * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ∧
      D = -A * (t₁ * t₂ * t₃) := by
  have h12' : A * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + B * (t₁ + t₂) + C = 0 := by
    have hdiff : (t₁ - t₂) * (A * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) + B * (t₁ + t₂) + C) = 0 := by
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12)
  have h23' : A * (t₂ ^ 2 + t₂ * t₃ + t₃ ^ 2) + B * (t₂ + t₃) + C = 0 := by
    have hdiff : (t₂ - t₃) * (A * (t₂ ^ 2 + t₂ * t₃ + t₃ ^ 2) + B * (t₂ + t₃) + C) = 0 := by
      linear_combination h2 - h3
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h23)
  have hB : B = -A * (t₁ + t₂ + t₃) := by
    have hdiff : (t₁ - t₃) * (A * (t₁ + t₂ + t₃) + B) = 0 := by
      linear_combination h12' - h23'
    have hlin := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h13)
    linarith
  have hC : C = A * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by
    subst hB
    linarith
  have hD : D = -A * (t₁ * t₂ * t₃) := by
    subst hB hC
    linear_combination h1
  exact ⟨hB, hC, hD⟩

private lemma clusterADisintegration_sub_clusterBDisintegration_cot (K α β p Δ : ℝ)
    (hd0 : 0 < Δ) (hd2pi : Δ < 2 * Real.pi) :
    let t : ℝ := Real.cos (Δ / 2) / Real.sin (Δ / 2)
    let q : ℝ := 2 * p - 1
    let ca : ℝ := Real.cos α
    let sa : ℝ := Real.sin α
    let kbc : ℝ := K * Real.cos β
    let kbs : ℝ := K * Real.sin β
    (t ^ 2 + 1) ^ 2 *
        (clusterADisintegrationEigenvalue K α β p Δ - clusterBDisintegrationEigenvalue K α β p Δ) =
      -2 * q * ca * (t ^ 2 + 1) - 2 * sa * t * (t ^ 2 + 1) -
        16 * q * kbc * t ^ 2 - 4 * (1 - q ^ 2) * kbs * t * (t ^ 2 + 1) -
        4 * (1 + q ^ 2) * kbs * t * (t ^ 2 - 1) := by
  dsimp only
  have hsin_ne : Real.sin (Δ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  set c : ℝ := Real.cos (Δ / 2)
  set s : ℝ := Real.sin (Δ / 2)
  have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Δ / 2)
  have hsΔ : Real.sin Δ = 2 * s * c := by
    simpa [c, s, two_mul, mul_comm, mul_left_comm, mul_assoc] using Real.sin_two_mul (Δ / 2)
  have hcΔ : Real.cos Δ = c ^ 2 - s ^ 2 := by
    simpa [c, s, two_mul, sq] using Real.cos_two_mul' (Δ / 2)
  have hs2Δ : Real.sin (2 * Δ) = 4 * s * c * (c ^ 2 - s ^ 2) := by
    rw [Real.sin_two_mul, hsΔ, hcΔ]
    ring
  have hc2Δ : Real.cos (2 * Δ) = c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4 := by
    rw [Real.cos_two_mul', hsΔ, hcΔ]
    ring
  have hc_neg_a : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
    rw [show (-Δ + α : ℝ) = α - Δ by ring, Real.cos_sub]; ring
  have hc_pos_a : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
    Real.cos_add Δ α
  have hc_neg_b : Real.cos (-Δ + β) = Real.cos Δ * Real.cos β + Real.sin Δ * Real.sin β := by
    rw [show (-Δ + β : ℝ) = β - Δ by ring, Real.cos_sub]; ring
  have hc_pos_b : Real.cos (Δ + β) = Real.cos Δ * Real.cos β - Real.sin Δ * Real.sin β :=
    Real.cos_add Δ β
  have hc_neg_2b :
      Real.cos (-2 * Δ + β) = Real.cos (2 * Δ) * Real.cos β + Real.sin (2 * Δ) * Real.sin β := by
    rw [show (-2 * Δ + β : ℝ) = β - 2 * Δ by ring, Real.cos_sub]; ring
  have hc_pos_2b :
      Real.cos (2 * Δ + β) = Real.cos (2 * Δ) * Real.cos β - Real.sin (2 * Δ) * Real.sin β :=
    Real.cos_add (2 * Δ) β
  have hdiff_hom :
      clusterADisintegrationEigenvalue K α β p Δ - clusterBDisintegrationEigenvalue K α β p Δ =
        -2 * (2 * p - 1) * Real.cos α * s ^ 2 - 2 * Real.sin α * s * c -
          16 * (2 * p - 1) * (K * Real.cos β) * c ^ 2 * s ^ 2 -
          4 * (1 - (2 * p - 1) ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 + s ^ 2) -
          4 * (1 + (2 * p - 1) ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 - s ^ 2) := by
    have hpyth2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hpyth, one_pow]
    simp only [clusterADisintegrationEigenvalue_def, clusterBDisintegrationEigenvalue_def,
      hc_neg_a, hc_pos_a, hc_neg_b, hc_pos_b, hc_neg_2b, hc_pos_2b, hsΔ, hcΔ, hs2Δ, hc2Δ]
    calc
      -p * Real.cos α - (1 - p) * ((c ^ 2 - s ^ 2) * Real.cos α + 2 * s * c * Real.sin α) -
          2 * p ^ 2 * (K * Real.cos β) -
          4 * p * (1 - p) * (K * ((c ^ 2 - s ^ 2) * Real.cos β + 2 * s * c * Real.sin β)) -
          2 * (1 - p) ^ 2 *
            (K * ((c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * Real.cos β +
              4 * s * c * (c ^ 2 - s ^ 2) * Real.sin β)) -
        (-(1 - p) * Real.cos α - p * ((c ^ 2 - s ^ 2) * Real.cos α - 2 * s * c * Real.sin α) -
          2 * (1 - p) ^ 2 * (K * Real.cos β) -
          4 * p * (1 - p) * (K * ((c ^ 2 - s ^ 2) * Real.cos β - 2 * s * c * Real.sin β)) -
          2 * p ^ 2 *
            (K * ((c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * Real.cos β -
              4 * s * c * (c ^ 2 - s ^ 2) * Real.sin β)))
        = (1 - 2 * p) * Real.cos α * 1 - (1 - 2 * p) * (c ^ 2 - s ^ 2) * Real.cos α -
            2 * s * c * Real.sin α +
            2 * ((1 - p) ^ 2 - p ^ 2) * (K * Real.cos β) * 1 -
            2 * ((1 - p) ^ 2 - p ^ 2) * (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * (K * Real.cos β) -
            16 * p * (1 - p) * (K * Real.sin β) * s * c * 1 -
            8 * ((1 - p) ^ 2 + p ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 - s ^ 2) := by ring
      _ = (1 - 2 * p) * Real.cos α * (c ^ 2 + s ^ 2) -
            (1 - 2 * p) * (c ^ 2 - s ^ 2) * Real.cos α -
            2 * s * c * Real.sin α +
            2 * ((1 - p) ^ 2 - p ^ 2) * (K * Real.cos β) * ((c ^ 2 + s ^ 2) ^ 2) -
            2 * ((1 - p) ^ 2 - p ^ 2) * (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) * (K * Real.cos β) -
            16 * p * (1 - p) * (K * Real.sin β) * s * c * (c ^ 2 + s ^ 2) -
            8 * ((1 - p) ^ 2 + p ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 - s ^ 2) := by
          linear_combination
            ((1 - 2 * p) * Real.cos α - 16 * p * (1 - p) * (K * Real.sin β) * s * c) * hpyth.symm +
            (2 * ((1 - p) ^ 2 - p ^ 2) * (K * Real.cos β)) * hpyth2.symm
      _ = -2 * (2 * p - 1) * Real.cos α * s ^ 2 - 2 * Real.sin α * s * c -
            16 * (2 * p - 1) * (K * Real.cos β) * c ^ 2 * s ^ 2 -
            4 * (1 - (2 * p - 1) ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 + s ^ 2) -
            4 * (1 + (2 * p - 1) ^ 2) * (K * Real.sin β) * s * c * (c ^ 2 - s ^ 2) := by ring
  have hcs_add : (c / s) ^ 2 + 1 = 1 / s ^ 2 := by
    field_simp [hsin_ne]
    exact hpyth
  have hcs_sub : (c / s) ^ 2 - 1 = (c ^ 2 - s ^ 2) / s ^ 2 := by
    field_simp [hsin_ne]
  rw [hdiff_hom, hpyth, hcs_add, hcs_sub]
  field_simp [hsin_ne]

private lemma vieta_lambdaDiff_identity
    {A q ca sa kbc kbs u₁ u₂ u₃ : ℝ}
    (hB : q * (sa + 4 * kbs) = -A * (u₁ + u₂ + u₃))
    (hC : -ca + 2 * q ^ 2 * kbc = A * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁))
    (hD : q * sa = -A * (u₁ * u₂ * u₃))
    (hA_def : A = -(ca + 2 * kbc)) :
    let X : ℝ := u₁ ^ 2 * (2 - q ^ 2) + q ^ 2
    let E₂ : ℝ := u₁ * u₂ + u₂ * u₃ + u₃ * u₁ + q ^ 2
    (1 + q ^ 2) * q *
        (-2 * q * ca * (u₁ ^ 2 + 1) - 2 * sa * u₁ * (u₁ ^ 2 + 1) -
          16 * q * kbc * u₁ ^ 2 - 4 * (1 - q ^ 2) * kbs * u₁ * (u₁ ^ 2 + 1) -
          4 * (1 + q ^ 2) * kbs * u₁ * (u₁ ^ 2 - 1)) =
      A * ((1 - q ^ 2) * X * E₂ + q ^ 2 * (1 + q ^ 2) * (u₁ ^ 2 + 1) * (u₁ - u₂) * (u₁ - u₃) +
        X * (1 + q ^ 2) * (u₁ ^ 2 + q ^ 2)) := by
  dsimp only
  have h1 : (1 + q ^ 2) * ca = -A * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁ + q ^ 2) := by
    linear_combination -hC + q ^ 2 * hA_def
  have h2 : (1 + q ^ 2) * (2 * kbc) = A * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁ - 1) := by
    linear_combination hC + hA_def
  have h3 : 4 * (q * kbs) = -A * (u₁ + u₂ + u₃) - q * sa := by
    linear_combination hB
  linear_combination
    -2 * q ^ 2 * (u₁ ^ 2 + 1) * h1 -
    8 * q ^ 2 * u₁ ^ 2 * h2 -
    2 * u₁ * (1 + q ^ 2) ^ 2 * hD -
    2 * (1 + q ^ 2) * u₁ * (u₁ ^ 2 - q ^ 2) * h3

/-- Slow switching can only occur when the incoherent state is linearly unstable
($\cos\alpha > 0$), proved in full generality across all parameters $(K, \alpha, \beta)$
(Appendix D). -/
theorem slowSwitching_implies_unstable_incoherent (K α β : ℝ)
    (h : IsStableSlowSwitching K α β) :
    IsLinearlyUnstableIncoherent α := by
  rw [isLinearlyUnstableIncoherent_def]
  by_contra hcos_le
  push Not at hcos_le
  rcases h with ⟨p, Δ₁, Δ₂, Δ₃, he1, he2, he3, h12, h23, hsync, hL2, _, _, hA1, hB1, hA3, hB3⟩
  have hroot : ∀ Δ : ℝ, 0 < Δ → Δ < 2 * Real.pi → clusterDiffRHS K α β p Δ = 0 →
      -(Real.cos α + 2 * K * Real.cos β) * (Real.cos (Δ / 2) / Real.sin (Δ / 2)) ^ 3 +
        (2 * p - 1) * (Real.sin α + 4 * K * Real.sin β) *
          (Real.cos (Δ / 2) / Real.sin (Δ / 2)) ^ 2 +
        (-Real.cos α + 2 * (2 * p - 1) ^ 2 * K * Real.cos β) *
          (Real.cos (Δ / 2) / Real.sin (Δ / 2)) +
        (2 * p - 1) * Real.sin α = 0 := by
    intro Δ hd0 hd2pi hrhs
    have hsin_pos : 0 < Real.sin (Δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hfac := clusterDiffRHS_cot_half_cubic_general K α β p Δ hsin_pos.ne'
    dsimp only at hfac
    rw [hrhs] at hfac
    have h4 : 0 < 2 * Real.sin (Δ / 2) ^ 4 := by positivity
    exact (mul_eq_zero.mp hfac.symm).resolve_left h4.ne'
  have ht₁₂_raw : Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) <
      Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) :=
    cot_half_strictAntiOn he1.2.2.1 h12 he2.2.2.2.1
  have ht₂₃_raw : Real.cos (Δ₃ / 2) / Real.sin (Δ₃ / 2) <
      Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) :=
    cot_half_strictAntiOn he2.2.2.1 h23 he3.2.2.2.1
  have hr₁_raw := hroot Δ₁ he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2
  have hr₂_raw := hroot Δ₂ he2.2.2.1 he2.2.2.2.1 he2.2.2.2.2
  have hr₃_raw := hroot Δ₃ he3.2.2.1 he3.2.2.2.1 he3.2.2.2.2
  have hcot1 := clusterADisintegration_sub_clusterBDisintegration_cot K α β p Δ₁
    he1.2.2.1 he1.2.2.2.1
  have hcot3 := clusterADisintegration_sub_clusterBDisintegration_cot K α β p Δ₃
    he3.2.2.1 he3.2.2.2.1
  dsimp only at hcot1 hcot3
  have hA_nonneg : 0 ≤ -(Real.cos α + 2 * K * Real.cos β) := by
    rw [isLinearlyStableFullSync_def, not_lt] at hsync
    linarith
  have hq_lt1 : (2 * p - 1) ^ 2 < 1 := by
    have hp0 : 0 < p := he1.1
    have hp1 : p < 1 := he1.2.1
    nlinarith
  generalize ht₁_def : Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) = t₁ at ht₁₂_raw hr₁_raw hcot1
  generalize ht₂_def : Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) = t₂ at ht₁₂_raw ht₂₃_raw hr₂_raw
  generalize ht₃_def : Real.cos (Δ₃ / 2) / Real.sin (Δ₃ / 2) = t₃ at ht₂₃_raw hr₃_raw hcot3
  generalize hq_def : 2 * p - 1 = q at hr₁_raw hr₂_raw hr₃_raw hcot1 hcot3 hq_lt1
  generalize hA_def : -(Real.cos α + 2 * K * Real.cos β) = A at hr₁_raw hr₂_raw hr₃_raw hA_nonneg
  generalize hB_def : q * (Real.sin α + 4 * K * Real.sin β) = B at hr₁_raw hr₂_raw hr₃_raw
  generalize hC_def : -Real.cos α + 2 * q ^ 2 * K * Real.cos β = C at hr₁_raw hr₂_raw hr₃_raw
  generalize hD_def : q * Real.sin α = D at hr₁_raw hr₂_raw hr₃_raw
  obtain ⟨hB_v, hC_v, hD_v⟩ := cubic_factor_from_three_roots hr₁_raw hr₂_raw hr₃_raw
    ht₁₂_raw.ne' ht₂₃_raw.ne' (lt_trans ht₂₃_raw ht₁₂_raw).ne'
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
    · have hB0 : B = 0 := by rw [hB_v, ← hA0]; ring
      have hC0 : C = 0 := by rw [hC_v, ← hA0]; ring
      have hD0 : D = 0 := by rw [hD_v, ← hA0]; ring
      have hL0 := clusterDiffRHS_eq_zero_of_cubic_zero K α β p Δ₂
        (hA_def.trans hA0.symm)
        (by rw [← hq_def] at hB_def; exact hB_def.trans hB0)
        (by rw [← hq_def] at hC_def; exact hC_def.trans hC0)
        (by rw [← hq_def] at hD_def; exact hD_def.trans hD0)
      linarith
    · exact hApos
  by_cases hq0 : q = 0
  · have hB0 : B = 0 := by rw [← hB_def, hq0, zero_mul]
    have hD0 : D = 0 := by rw [← hD_def, hq0, zero_mul]
    have hC0 : C = -Real.cos α := by rw [← hC_def, hq0]; ring
    have ht_zero : ∀ t : ℝ, A * t ^ 3 + B * t ^ 2 + C * t + D = 0 → t = 0 := by
      intro t ht
      rw [hB0, hD0, hC0] at ht
      have hfac : t * (A * t ^ 2 - Real.cos α) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ht0 | hpos
      · exact ht0
      · by_cases htsq : t = 0
        · exact htsq
        · exfalso
          have : 0 < A * t ^ 2 := mul_pos hA_pos (sq_pos_of_ne_zero htsq)
          linarith
    have ht1_0 := ht_zero t₁ hr₁_raw
    have ht2_0 := ht_zero t₂ hr₂_raw
    linarith
  · have hE₂_nonneg : 0 ≤ t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + q ^ 2 := by
      have hid : A * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + q ^ 2) = -(1 + q ^ 2) * Real.cos α := by
        linear_combination -hC_v - hC_def - q ^ 2 * hA_def
      have hrhs_nonneg : 0 ≤ -(1 + q ^ 2) * Real.cos α :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [sq_nonneg q]) hcos_le
      by_contra hlt
      push Not at hlt
      have hneg : A * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + q ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hA_pos hlt
      linarith
    have hpos_of_ordered : ∀ u₁ u₂ u₃ : ℝ, u₂ < u₁ → u₃ < u₂ →
        0 ≤ u₁ * u₂ + u₂ * u₃ + u₃ * u₁ + q ^ 2 →
        let X : ℝ := u₁ ^ 2 * (2 - q ^ 2) + q ^ 2
        0 < A * ((1 - q ^ 2) * X * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁ + q ^ 2) +
          q ^ 2 * (1 + q ^ 2) * (u₁ ^ 2 + 1) * (u₁ - u₂) * (u₁ - u₃) +
          X * (1 + q ^ 2) * (u₁ ^ 2 + q ^ 2)) := by
      intro u₁ u₂ u₃ hu12 hu23 hE₂ X
      have hX_pos : 0 < X := by
        dsimp only [X]
        have h1 : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
        have h2 : 0 ≤ u₁ ^ 2 * (2 - q ^ 2) := mul_nonneg (sq_nonneg u₁) (by linarith)
        linarith
      have hterm1 : 0 ≤ (1 - q ^ 2) * X * (u₁ * u₂ + u₂ * u₃ + u₃ * u₁ + q ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) hX_pos.le) hE₂
      have hterm2 : 0 < q ^ 2 * (1 + q ^ 2) * (u₁ ^ 2 + 1) * (u₁ - u₂) * (u₁ - u₃) := by
        have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
        have hdiff1 : 0 < u₁ - u₂ := sub_pos.mpr hu12
        have hdiff2 : 0 < u₁ - u₃ := sub_pos.mpr (lt_trans hu23 hu12)
        have h1q : 0 < 1 + q ^ 2 := by positivity
        have hu1sq : 0 < u₁ ^ 2 + 1 := by positivity
        positivity
      have hterm3 : 0 ≤ X * (1 + q ^ 2) * (u₁ ^ 2 + q ^ 2) := by positivity
      exact mul_pos hA_pos (by linarith)
    have hA_eq : A = -(Real.cos α + 2 * (K * Real.cos β)) := by linarith [hA_def]
    have hB_v' : q * (Real.sin α + 4 * (K * Real.sin β)) = -A * (t₁ + t₂ + t₃) := by
      linear_combination hB_def + hB_v
    have hC_v' : -Real.cos α + 2 * q ^ 2 * (K * Real.cos β) =
        A * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by
      linear_combination hC_def + hC_v
    have hD_v' : q * Real.sin α = -A * (t₁ * t₂ * t₃) := by
      linear_combination hD_def + hD_v
    have hid1 := vieta_lambdaDiff_identity hB_v' hC_v' hD_v' hA_eq
    dsimp only at hid1
    have hval1_pos : 0 < q * (clusterADisintegrationEigenvalue K α β p Δ₁ -
        clusterBDisintegrationEigenvalue K α β p Δ₁) := by
      have hprod_pos := hpos_of_ordered t₁ t₂ t₃ ht₁₂_raw ht₂₃_raw hE₂_nonneg
      dsimp only at hprod_pos
      rw [← hcot1] at hid1
      have hfac_pos : 0 < (1 + q ^ 2) * (t₁ ^ 2 + 1) ^ 2 := by positivity
      have hprod_eq : (1 + q ^ 2) * (t₁ ^ 2 + 1) ^ 2 *
          (q * (clusterADisintegrationEigenvalue K α β p Δ₁ -
            clusterBDisintegrationEigenvalue K α β p Δ₁)) =
          A * ((1 - q ^ 2) * (t₁ ^ 2 * (2 - q ^ 2) + q ^ 2) *
              (t₁ * t₂ + t₂ * t₃ + t₃ * t₁ + q ^ 2) +
            q ^ 2 * (1 + q ^ 2) * (t₁ ^ 2 + 1) * (t₁ - t₂) * (t₁ - t₃) +
            (t₁ ^ 2 * (2 - q ^ 2) + q ^ 2) * (1 + q ^ 2) * (t₁ ^ 2 + q ^ 2)) := by
        calc
          (1 + q ^ 2) * (t₁ ^ 2 + 1) ^ 2 *
              (q * (clusterADisintegrationEigenvalue K α β p Δ₁ -
                clusterBDisintegrationEigenvalue K α β p Δ₁))
            = (1 + q ^ 2) * q *
                ((t₁ ^ 2 + 1) ^ 2 *
                  (clusterADisintegrationEigenvalue K α β p Δ₁ -
                    clusterBDisintegrationEigenvalue K α β p Δ₁)) := by ring
          _ = _ := hid1
      rw [← hprod_eq] at hprod_pos
      exact (mul_pos_iff.mp hprod_pos).elim (fun h ↦ h.2) (fun h ↦ by linarith)
    have hB_rev : (-q) * (Real.sin α + 4 * (K * Real.sin β)) = -A * (-t₃ + -t₂ + -t₁) := by
      linear_combination -hB_v'
    have hC_rev : -Real.cos α + 2 * (-q) ^ 2 * (K * Real.cos β) =
        A * (-t₃ * -t₂ + -t₂ * -t₁ + -t₁ * -t₃) := by
      linear_combination hC_v'
    have hD_rev : (-q) * Real.sin α = -A * (-t₃ * -t₂ * -t₁) := by
      linear_combination -hD_v'
    have hid3 := vieta_lambdaDiff_identity hB_rev hC_rev hD_rev hA_eq
    dsimp only at hid3
    have hval3_pos : 0 < (-q) * (clusterBDisintegrationEigenvalue K α β p Δ₃ -
        clusterADisintegrationEigenvalue K α β p Δ₃) := by
      have hE₂' : 0 ≤ -t₃ * -t₂ + -t₂ * -t₁ + -t₁ * -t₃ + (-q) ^ 2 := by linarith
      have hqneg_ne : -q ≠ 0 := neg_ne_zero.mpr hq0
      have hX3_pos : 0 < (-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2 := by
        have h1 : 0 < (-q) ^ 2 := sq_pos_of_ne_zero hqneg_ne
        have h2 : 0 ≤ (-t₃) ^ 2 * (2 - (-q) ^ 2) := mul_nonneg (sq_nonneg (-t₃)) (by linarith)
        linarith
      have ht1_3 : 0 ≤ (1 - (-q) ^ 2) * ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) *
          (-t₃ * -t₂ + -t₂ * -t₁ + -t₁ * -t₃ + (-q) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) hX3_pos.le) hE₂'
      have ht2_3 : 0 < (-q) ^ 2 * (1 + (-q) ^ 2) * ((-t₃) ^ 2 + 1) *
          (-t₃ - -t₂) * (-t₃ - -t₁) := by
        have hq2 : 0 < (-q) ^ 2 := sq_pos_of_ne_zero hqneg_ne
        have hd1 : 0 < -t₃ - -t₂ := sub_pos.mpr (neg_lt_neg ht₂₃_raw)
        have hd2 : 0 < -t₃ - -t₁ := sub_pos.mpr (neg_lt_neg (lt_trans ht₂₃_raw ht₁₂_raw))
        have h1q : 0 < 1 + (-q) ^ 2 := by positivity
        have hu1sq : 0 < (-t₃) ^ 2 + 1 := by positivity
        positivity
      have ht3_3 : 0 ≤ ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) *
          (1 + (-q) ^ 2) * ((-t₃) ^ 2 + (-q) ^ 2) := by positivity
      have hprod_pos : 0 < A * ((1 - (-q) ^ 2) * ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) *
          (-t₃ * -t₂ + -t₂ * -t₁ + -t₁ * -t₃ + (-q) ^ 2) +
          (-q) ^ 2 * (1 + (-q) ^ 2) * ((-t₃) ^ 2 + 1) * (-t₃ - -t₂) * (-t₃ - -t₁) +
          ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) * (1 + (-q) ^ 2) * ((-t₃) ^ 2 + (-q) ^ 2)) :=
        mul_pos hA_pos (by linarith)
      have hswap_rhs :
          -2 * (-q) * Real.cos α * ((-t₃) ^ 2 + 1) - 2 * Real.sin α * (-t₃) * ((-t₃) ^ 2 + 1) -
            16 * (-q) * (K * Real.cos β) * (-t₃) ^ 2 -
            4 * (1 - (-q) ^ 2) * (K * Real.sin β) * (-t₃) * ((-t₃) ^ 2 + 1) -
            4 * (1 + (-q) ^ 2) * (K * Real.sin β) * (-t₃) * ((-t₃) ^ 2 - 1) =
          -((t₃ ^ 2 + 1) ^ 2 *
            (clusterADisintegrationEigenvalue K α β p Δ₃ -
              clusterBDisintegrationEigenvalue K α β p Δ₃)) := by
        linear_combination hcot3
      have hprod_eq : (1 + (-q) ^ 2) * (t₃ ^ 2 + 1) ^ 2 *
          ((-q) * (clusterBDisintegrationEigenvalue K α β p Δ₃ -
            clusterADisintegrationEigenvalue K α β p Δ₃)) =
          A * ((1 - (-q) ^ 2) * ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) *
              (-t₃ * -t₂ + -t₂ * -t₁ + -t₁ * -t₃ + (-q) ^ 2) +
            (-q) ^ 2 * (1 + (-q) ^ 2) * ((-t₃) ^ 2 + 1) * (-t₃ - -t₂) * (-t₃ - -t₁) +
            ((-t₃) ^ 2 * (2 - (-q) ^ 2) + (-q) ^ 2) *
              (1 + (-q) ^ 2) * ((-t₃) ^ 2 + (-q) ^ 2)) := by
        calc
          (1 + (-q) ^ 2) * (t₃ ^ 2 + 1) ^ 2 *
              ((-q) * (clusterBDisintegrationEigenvalue K α β p Δ₃ -
                clusterADisintegrationEigenvalue K α β p Δ₃))
            = (1 + (-q) ^ 2) * (-q) *
                (-(t₃ ^ 2 + 1) ^ 2 *
                  (clusterADisintegrationEigenvalue K α β p Δ₃ -
                    clusterBDisintegrationEigenvalue K α β p Δ₃)) := by ring
          _ = (1 + (-q) ^ 2) * (-q) *
                (-2 * (-q) * Real.cos α * ((-t₃) ^ 2 + 1) -
                  2 * Real.sin α * (-t₃) * ((-t₃) ^ 2 + 1) -
                  16 * (-q) * (K * Real.cos β) * (-t₃) ^ 2 -
                  4 * (1 - (-q) ^ 2) * (K * Real.sin β) * (-t₃) * ((-t₃) ^ 2 + 1) -
                  4 * (1 + (-q) ^ 2) * (K * Real.sin β) * (-t₃) * ((-t₃) ^ 2 - 1)) := by
              rw [hswap_rhs]
              ring
          _ = _ := hid3
      rw [← hprod_eq] at hprod_pos
      have hfac_pos : 0 < (1 + (-q) ^ 2) * (t₃ ^ 2 + 1) ^ 2 := by positivity
      exact (mul_pos_iff.mp hprod_pos).elim (fun h ↦ h.2) (fun h ↦ by linarith)
    have hdiff1 : 0 < clusterADisintegrationEigenvalue K α β p Δ₁ -
        clusterBDisintegrationEigenvalue K α β p Δ₁ := by linarith
    have hdiff3 : 0 < clusterBDisintegrationEigenvalue K α β p Δ₃ -
        clusterADisintegrationEigenvalue K α β p Δ₃ := by linarith
    rcases lt_or_gt_of_ne hq0 with hqneg | hqpos
    · have : q * (clusterADisintegrationEigenvalue K α β p Δ₁ -
          clusterBDisintegrationEigenvalue K α β p Δ₁) < 0 :=
        mul_neg_of_neg_of_pos hqneg hdiff1
      linarith
    · have : (-q) * (clusterBDisintegrationEigenvalue K α β p Δ₃ -
          clusterADisintegrationEigenvalue K α β p Δ₃) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqpos) hdiff3
      linarith

/-- If `(p, Δ₁, Δ₂, Δ₃)` witnesses `IsStableSlowSwitching K α β`, then **no** two-cluster state
at that same cluster fraction `p` can be linearly stable (since the equilibrium equation is a
nondegenerate cubic in $\cot(\Delta/2)$ having at most three roots in $(0, 2\pi)$). -/
theorem slowSwitching_implies_no_stable_twoCluster_same_p (K α β p Δ₁ Δ₂ Δ₃ : ℝ)
    (he1 : IsTwoClusterEquilibrium K α β p Δ₁)
    (he2 : IsTwoClusterEquilibrium K α β p Δ₂)
    (he3 : IsTwoClusterEquilibrium K α β p Δ₃)
    (h12 : Δ₁ < Δ₂) (h23 : Δ₂ < Δ₃)
    (hA1 : 0 < clusterADisintegrationEigenvalue K α β p Δ₁)
    (hA3 : clusterADisintegrationEigenvalue K α β p Δ₃ < 0)
    (hB3 : 0 < clusterBDisintegrationEigenvalue K α β p Δ₃)
    (hL2 : 0 < clusterLockingEigenvalue K α β p Δ₂)
    (Δ : ℝ) :
    ¬ IsLinearlyStableTwoCluster K α β p Δ := by
  intro hstab
  have he : IsTwoClusterEquilibrium K α β p Δ := hstab.1
  by_cases hΔ₁ : Δ = Δ₁
  · subst hΔ₁; linarith [hstab.2.2.1]
  by_cases hΔ₂ : Δ = Δ₂
  · subst hΔ₂; linarith [hstab.2.1]
  by_cases hΔ₃ : Δ = Δ₃
  · subst hΔ₃; linarith [hstab.2.2.2]
  have hroot : ∀ x : ℝ, 0 < x → x < 2 * Real.pi → clusterDiffRHS K α β p x = 0 →
      -(Real.cos α + 2 * K * Real.cos β) * (Real.cos (x / 2) / Real.sin (x / 2)) ^ 3 +
        (2 * p - 1) * (Real.sin α + 4 * K * Real.sin β) *
          (Real.cos (x / 2) / Real.sin (x / 2)) ^ 2 +
        (-Real.cos α + 2 * (2 * p - 1) ^ 2 * K * Real.cos β) *
          (Real.cos (x / 2) / Real.sin (x / 2)) +
        (2 * p - 1) * Real.sin α = 0 := by
    intro x hx0 hx2pi hrhs
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hfac := clusterDiffRHS_cot_half_cubic_general K α β p x hsin_pos.ne'
    dsimp only at hfac
    rw [hrhs] at hfac
    have h4 : 0 < 2 * Real.sin (x / 2) ^ 4 := by positivity
    exact (mul_eq_zero.mp hfac.symm).resolve_left h4.ne'
  have ht₁₂_raw : Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) <
      Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) :=
    cot_half_strictAntiOn he1.2.2.1 h12 he2.2.2.2.1
  have ht₂₃_raw : Real.cos (Δ₃ / 2) / Real.sin (Δ₃ / 2) <
      Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) :=
    cot_half_strictAntiOn he2.2.2.1 h23 he3.2.2.2.1
  have ht_ne₁_raw : Real.cos (Δ / 2) / Real.sin (Δ / 2) ≠
      Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) := by
    rcases lt_or_gt_of_ne hΔ₁ with hlt | hgt
    · exact (cot_half_strictAntiOn he.2.2.1 hlt he1.2.2.2.1).ne'
    · exact (cot_half_strictAntiOn he1.2.2.1 hgt he.2.2.2.1).ne
  have ht_ne₂_raw : Real.cos (Δ / 2) / Real.sin (Δ / 2) ≠
      Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) := by
    rcases lt_or_gt_of_ne hΔ₂ with hlt | hgt
    · exact (cot_half_strictAntiOn he.2.2.1 hlt he2.2.2.2.1).ne'
    · exact (cot_half_strictAntiOn he2.2.2.1 hgt he.2.2.2.1).ne
  have ht_ne₃_raw : Real.cos (Δ / 2) / Real.sin (Δ / 2) ≠
      Real.cos (Δ₃ / 2) / Real.sin (Δ₃ / 2) := by
    rcases lt_or_gt_of_ne hΔ₃ with hlt | hgt
    · exact (cot_half_strictAntiOn he.2.2.1 hlt he3.2.2.2.1).ne'
    · exact (cot_half_strictAntiOn he3.2.2.1 hgt he.2.2.2.1).ne
  have hr₁_raw := hroot Δ₁ he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2
  have hr₂_raw := hroot Δ₂ he2.2.2.1 he2.2.2.2.1 he2.2.2.2.2
  have hr₃_raw := hroot Δ₃ he3.2.2.1 he3.2.2.2.1 he3.2.2.2.2
  have hr_raw := hroot Δ he.2.2.1 he.2.2.2.1 he.2.2.2.2
  generalize ht₁_def : Real.cos (Δ₁ / 2) / Real.sin (Δ₁ / 2) = t₁ at *
  generalize ht₂_def : Real.cos (Δ₂ / 2) / Real.sin (Δ₂ / 2) = t₂ at *
  generalize ht₃_def : Real.cos (Δ₃ / 2) / Real.sin (Δ₃ / 2) = t₃ at *
  generalize ht_def : Real.cos (Δ / 2) / Real.sin (Δ / 2) = t at *
  generalize hA_def : -(Real.cos α + 2 * K * Real.cos β) = A at *
  generalize hB_def : (2 * p - 1) * (Real.sin α + 4 * K * Real.sin β) = B at *
  generalize hC_def : -Real.cos α + 2 * (2 * p - 1) ^ 2 * K * Real.cos β = C at *
  generalize hD_def : (2 * p - 1) * Real.sin α = D at *
  obtain ⟨hB_v, hC_v, hD_v⟩ := cubic_factor_from_three_roots hr₁_raw hr₂_raw hr₃_raw
    ht₁₂_raw.ne' ht₂₃_raw.ne' (lt_trans ht₂₃_raw ht₁₂_raw).ne'
  have hfac_t : A * t ^ 3 + B * t ^ 2 + C * t + D = A * (t - t₁) * (t - t₂) * (t - t₃) := by
    rw [hB_v, hC_v, hD_v]
    ring
  rw [hfac_t, mul_eq_zero, mul_eq_zero, mul_eq_zero] at hr_raw
  have hA0 : A = 0 := by
    rcases hr_raw with ((hA0 | h1) | h2) | h3
    · exact hA0
    · exact absurd (sub_eq_zero.mp h1) ht_ne₁_raw
    · exact absurd (sub_eq_zero.mp h2) ht_ne₂_raw
    · exact absurd (sub_eq_zero.mp h3) ht_ne₃_raw
  have hB0 : B = 0 := by rw [hB_v, hA0]; ring
  have hC0 : C = 0 := by rw [hC_v, hA0]; ring
  have hD0 : D = 0 := by rw [hD_v, hA0]; ring
  have hL0 := clusterDiffRHS_eq_zero_of_cubic_zero K α β p Δ₂
    (hA_def.trans hA0) (hB_def.trans hB0) (hC_def.trans hC0) (hD_def.trans hD0)
  linarith

end Papers.arxiv_2309_09265
