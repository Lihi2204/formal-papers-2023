module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.TranslationInvariantCertificate

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Sparsistency for Translation-Invariant Super-Resolved Lasso (Theorem 3)

Formalizes the on-grid stable support recovery corollary and **Theorem 3** (`thm_G_uniform`,
`thm_G`) establishing off-grid stable support recovery for translation-invariant kernels at the
scaling `δ_min ≲ min(1 - τ², μ)`, `|t_i| ≲ h (1 - τ²)`, and `λ ~ (1 - τ²) h √|κ''(0)|` under
standard Lean axioms.

## Main declarations

- `thm_G_on_grid`: on-grid (`t = 0`) literal Definition 1 `StableSupportRecovery` corollary.
- `thm_G_uniform`: uniform-constant form of **Theorem 3** (`thm_G`) over kernel, grid,
  amplitude, and `τ ∈ [τ_lo, 1)` families.
- `thm_G`: **Theorem 3** (`thm_G`), establishing `StableSupportRecoveryAt` with uniform
  constants `c_t, c_lam_lo, c_lam_hi, C`.

## Source correspondence

- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: Theorem `thm_G`, L78–98,
  L201–257).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

section Theorem3OnGridAndShift

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On-grid (`t = 0`) corollary of **Theorem 3** (`thm_G`): under the kernel curvature, separation
decay, and single-spike `K_0, K_2` assumptions, literal Definition 1 `StableSupportRecovery` holds
for the on-grid observation `y = ∑_{i ∈ I} a_i φ(x_i)`. -/
theorem thm_G_on_grid {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ3 : ContDiff ℝ 3 φ)
    (hκ4 : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin B M₂ M₃ r δ μ h : ℝ}
    (hτ_pos : 0 < τ)
    (hτ_lo : iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ≤ τ ^ 2) (hτ_hi : τ < 1)
    (hB_nonneg : 0 ≤ B) (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    (hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ M₂)
    (hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤ M₃)
    (hr_pos : 0 < r) (hr_le : r ≤ Δmin / 2)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hμ_pos : 0 < μ) (hμ_lt : μ < 1)
    (hh_pos : 0 < h)
    (hdec : IsKernelDecayBound κ Δmin δmin)
    (hδmin_le : δmin ≤ thmGDeltaThreshold τ δ μ B)
    {I : Finset ι} {xGrid a : ι → ℝ}
    (ha_ne : ∀ i ∈ I, a i ≠ 0) (ha_zero : ∀ i ∉ I, a i = 0)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hK_near : ∀ x ∈ Set.Icc (-r) r,
      iteratedDeriv 2 (kernelK0 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK0 κ τ) 0 ∧
      iteratedDeriv 2 (kernelK2 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK2 κ τ) 0)
    (hK_far : ∀ x : ℝ, r ≤ |x| →
      |kernelK0 κ τ x| ≤ 1 - μ ∧ |kernelK2 κ τ x| ≤ 1 - μ) :
    StableSupportRecovery φ xGrid τ (∑ i ∈ I, a i • φ (xGrid i)) I a 0 := by
  classical
  have hc₁_pos : 0 < Real.sqrt |iteratedDeriv 2 κ 0| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_lt hκ2neg))
  obtain ⟨_, hSupp, hN, hIC, hf₀_deriv, hf₀_hess, hf₀_far, hM_pos, hε₁_nn, hgrad_ratio⟩ :=
    thm_G_certificate (t := 0) (T := 0) hφ hφ3 hκ4 heven hκ0 hκ2neg hτ_pos hτ_lo hτ_hi
      hB_nonneg hB hM₂ hM₃ hr_pos hr_le hδ_pos hδ_lt hμ_pos hμ_lt hh_pos hdec hδmin_le
      ha_ne ha_zero hsep hgrid le_rfl (by positivity) (by positivity) (fun _ _ ↦ by simp)
      (fun _ _ x hx ↦ by simpa using hK_near x hx) (fun _ _ x hx ↦ by simpa using hK_far x hx)
  obtain ⟨hψ_cd, _, B₀, hB₀_pos, B₁, hB₁_pos, B₂, hB₂_pos, hB₀, hB₁, hB₂⟩ :=
    srAtoms_operator_bounds_of_ti hφ hφ3 hκ4 hκ0 hκ2neg hτ_pos hM₂ hM₃
  have hb0 : (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * (0 : ι → ℝ) i / τ) = 0 := by
    ext i; simp
  rw [hb0] at hSupp hN hIC hf₀_deriv hf₀_hess hf₀_far
  set m : ℝ := if hI : I.Nonempty then I.inf' hI (fun i ↦ |a i|) else 1
  have hm_pos : 0 < m := by
    dsimp only [m]
    split_ifs with hI
    · exact (Finset.lt_inf'_iff hI).mpr fun i hi ↦ abs_pos.mpr (ha_ne i hi)
    · exact zero_lt_one
  have hab : ∀ i : I, m ≤ Real.sqrt (a i.1 ^ 2 + (0 : ι → ℝ) i.1 ^ 2) := fun i ↦ by
    have hI : I.Nonempty := ⟨i.1, i.2⟩
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs, m, hI, ↓reduceDIte]
    exact Finset.inf'_le (fun j ↦ |a j|) i.2
  have hOp_eq : groupOp (discretizedGamma (srAtoms φ τ) xGrid) (srPack a 0) =
      ∑ i ∈ I, a i • φ (xGrid i) := by
    rw [groupOp_apply]
    have hsub : ∑ i : ι, discretizedGamma (srAtoms φ τ) xGrid i (srPack a 0 i) =
        ∑ i ∈ I, discretizedGamma (srAtoms φ τ) xGrid i (srPack a 0 i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
      rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two]
      simp [ha_zero i hi]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two]
    simp
  rw [stableSupportRecovery_iff]
  obtain ⟨lam0, hlam0, C, hC, hrec⟩ := thm_nondegen_srLasso_noiseless (hφ3.of_le (by decide))
    hψ_cd xGrid hSupp hN hIC hB₀_pos hB₁_pos hB₂_pos hB₀ hB₁ hB₂ hf₀_deriv hf₀_hess hf₀_far
    hgrid hM_pos (by positivity) (by norm_num) (by norm_num) hε₁_nn hgrad_ratio hm_pos hab
  rw [hOp_eq] at hrec
  exact ⟨lam0, hlam0, C, hC, fun lam h1 h2 ↦ (stableSupportRecoveryAt_iff _ _ _ _ _ _ _ _ _).mpr
    (hrec lam h1 h2)⟩

private lemma discretizedRadius_antitone_p0 {p₀₁ p₀₂ B₀ B₁ B₂ ε₁ M μ δ₂ h : ℝ}
    (hp₁ : 0 ≤ p₀₁) (hle : p₀₁ ≤ p₀₂) (hB₀ : 0 < B₀) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hM : 0 < M) (hμ : 0 < μ) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2) :
    discretizedRadius p₀₂ B₀ B₁ B₂ ε₁ M μ δ₂ h ≤
      discretizedRadius p₀₁ B₀ B₁ B₂ ε₁ M μ δ₂ h := by
  rw [discretizedRadius_def, discretizedRadius_def]
  have hM1_pos : 0 < M * (1 - δ₂) := mul_pos hM (sub_pos.mpr hδ₂_lt)
  have hnum_pos : 0 < M * (1 - δ₂) * (h / 2) - ε₁ := by
    have hlt := (div_lt_iff₀ hM1_pos).mp hh_gt; linarith
  have hmin_pos : 0 < min (μ / B₀) (min (δ₂ * M / (2 * B₂))
      ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))) :=
    lt_min (div_pos hμ hB₀) (lt_min (div_pos (mul_pos hδ₂_pos hM) (by positivity))
      (div_pos hnum_pos (by positivity)))
  refine min_le_min_left 1 (mul_le_mul_of_nonneg_right ?_ hmin_pos.le)
  exact inv_anti₀ (by linarith) (by linarith)

private lemma srSign_two_ratio_bound {c₁ τ a t T_max : ℝ} (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (ha : a ≠ 0) (ht_half : |t| ≤ τ / c₁) (ht_max : |t| ≤ T_max) :
    let b := c₁ * a * t / τ
    let n := Real.sqrt (a ^ 2 + b ^ 2)
    2 * (b / n) / (τ * (a / n)) = 2 * (c₁ * t / τ ^ 2) ∧
      |c₁ * t / τ ^ 2| ≤ c₁ * T_max / τ ^ 2 := by
  dsimp only
  obtain ⟨_, _, _, hratio, _⟩ := srSign_props hc₁ hτ ha ht_half
  refine ⟨by rw [mul_div_assoc, hratio], ?_⟩
  rw [abs_div, abs_mul, abs_of_pos hc₁, abs_of_pos (sq_pos_of_pos hτ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_max hc₁.le) (sq_nonneg τ)

private lemma norm_srUnpack_add_le_ti {I : Finset ι} {a b : ι → ℝ}
    (hSupp : groupSupport (srPack a b) = I) (z : GroupSubspace (fun _ : ι ↦ 2) I) :
    ‖WithLp.toLp 2 (srUnpackA (extendByZero I z) - a)‖ +
        ‖WithLp.toLp 2 (srUnpackB (extendByZero I z) - b)‖ ≤
      2 * ‖z - restrictToSupport I (srPack a b)‖ := by
  classical
  set zHat := extendByZero I z
  have hsq : ‖WithLp.toLp 2 (srUnpackA zHat - a)‖ ^ 2 +
      ‖WithLp.toLp 2 (srUnpackB zHat - b)‖ ^ 2 =
      ‖z - restrictToSupport I (srPack a b)‖ ^ 2 := by
    have hA : ‖WithLp.toLp 2 (srUnpackA zHat - a)‖ ^ 2 = ∑ i : ι, (zHat i 0 - a i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hAe : srUnpackA zHat i = zHat i 0 := by
        rw [← srPack_apply_zero (srUnpackA zHat) (srUnpackB zHat) i, srPack_unpack]
      simp [hAe, sq]
    have hB : ‖WithLp.toLp 2 (srUnpackB zHat - b)‖ ^ 2 = ∑ i : ι, (zHat i 1 - b i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBe : srUnpackB zHat i = zHat i 1 := by
        rw [← srPack_apply_one (srUnpackA zHat) (srUnpackB zHat) i, srPack_unpack]
      simp [hBe, sq]
    have hZ : ‖z - restrictToSupport I (srPack a b)‖ ^ 2 =
        ∑ i : I, ((z i 0 - a i.1) ^ 2 + (z i 1 - b i.1) ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [sq]
    rw [hA, hB, hZ, ← Finset.sum_add_distrib]
    have hsub : ∑ i : ι, ((zHat i 0 - a i) ^ 2 + (zHat i 1 - b i) ^ 2) =
        ∑ i ∈ I, ((zHat i 0 - a i) ^ 2 + (zHat i 1 - b i) ^ 2) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
      have hz0 : srPack a b i = 0 := by
        by_contra hne; exact hi (hSupp ▸ mem_groupSupport.mpr hne)
      have ha0 : a i = 0 := by
        simpa only [srPack_apply_zero, PiLp.zero_apply] using congrArg (fun v ↦ v 0) hz0
      have hb0 : b i = 0 := by
        simpa only [srPack_apply_one, PiLp.zero_apply] using congrArg (fun v ↦ v 1) hz0
      simp [zHat, extendByZero_apply_of_not_mem z hi, ha0, hb0]
    rw [hsub, ← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [zHat, i.2]
  have h1 : ‖WithLp.toLp 2 (srUnpackA zHat - a)‖ ≤ ‖z - restrictToSupport I (srPack a b)‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖WithLp.toLp 2 (srUnpackB zHat - b)‖]) (norm_nonneg _)
  have h2 : ‖WithLp.toLp 2 (srUnpackB zHat - b)‖ ≤ ‖z - restrictToSupport I (srPack a b)‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖WithLp.toLp 2 (srUnpackA zHat - a)‖]) (norm_nonneg _)
  linarith

private lemma norm_preCertificate_le_max
    (Γ : ι → EuclideanSpace ℝ (Fin 2) →L[ℝ] H) {I : Finset ι}
    {zStar : GroupSpace (fun _ : ι ↦ 2)} (hSupp : groupSupport zStar = I) :
    ‖preCertificate Γ I zStar‖ ≤
      ‖groupOpRestrict Γ I‖ *
        ‖(gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)‖ *
        Real.sqrt (I.card : ℝ) := by
  rw [preCertificate_def]
  have hne : ∀ i : I, restrictToSupport I zStar i ≠ 0 := fun i ↦ by
    rw [restrictToSupport_apply]; exact mem_groupSupport.mp (hSupp.symm ▸ i.2)
  calc
    ‖groupOpRestrict Γ I ((gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)
        (groupSignOn (restrictToSupport I zStar)))‖
        ≤ ‖groupOpRestrict Γ I‖ * ‖(gramRestrict Γ I).moorePenrose
            (gramRestrict_isClosed_range Γ I) (groupSignOn (restrictToSupport I zStar))‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖groupOpRestrict Γ I‖ * (‖(gramRestrict Γ I).moorePenrose
          (gramRestrict_isClosed_range Γ I)‖ * ‖groupSignOn (restrictToSupport I zStar)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖groupOpRestrict Γ I‖ * (‖(gramRestrict Γ I).moorePenrose
          (gramRestrict_isClosed_range Γ I)‖ * Real.sqrt (I.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_groupSignOn_le_sqrt_card hne) (norm_nonneg _))
        (norm_nonneg _)
    _ = ‖groupOpRestrict Γ I‖ *
          ‖(gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)‖ *
          Real.sqrt (I.card : ℝ) := by ring

private lemma thm_G_stableRecovery_at_shift {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ) (hκ2c : ContDiff ℝ 2 κ)
    (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ B₀ B₁ B₂ M μ ε₁ r h m C_unif r_bar cBar R_unif lam : ℝ}
    (hτ_pos : 0 < τ) (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hM_pos : 0 < M) (hμ_pos : 0 < μ) (hε₁_nn : 0 ≤ ε₁)
    (hgrad_max : ε₁ / (M * (1 - 1 / 2 : ℝ)) < h / 2)
    (hm_pos : 0 < m) (hC_unif_pos : 0 < C_unif)
    {I : Finset ι} {xGrid a t : ι → ℝ}
    (ha_zero : ∀ i ∉ I, a i = 0)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hsr_cd : ∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k))
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
      (discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
        (discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hm_le_a : ∀ i : I, m ≤ |a i.1|)
    (hBall_unif : ∀ {zStar : GroupSpace (fun _ : ι ↦ 2)},
      (∀ i : I, m ≤ ‖zStar i.1‖) →
      ∀ z : GroupSubspace (fun _ : ι ↦ 2) I, ‖z - restrictToSupport I zStar‖ ≤ m / 2 →
        (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
        (∀ i : I, z i ≠ 0) ∧
        SatisfiesNullspaceCondition (discretizedGamma (srAtoms φ τ) xGrid) I (extendByZero I z) ∧
        ∀ lam' : ℝ, 0 ≤ lam' → lam' ≤ m / 2 →
          ‖kktSolFDeriv (discretizedGamma (srAtoms φ τ) xGrid) I z lam'‖ ≤ C_unif)
    (hSupp : groupSupport (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ)) = I)
    (hN : SatisfiesNullspaceCondition (discretizedGamma (srAtoms φ τ) xGrid) I
      (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ)))
    (hIC : SatisfiesIC (discretizedGamma (srAtoms φ τ) xGrid) I
      (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ)))
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I
          (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ))))
        (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I
          (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ)))) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn (srAtoms φ τ)
        (preCertificate (discretizedGamma (srAtoms φ τ) xGrid) I
          (srPack a (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ))) x < 1 - μ / 3)
    (hr_bar_eq : r_bar = min (m / 2) ((m / 2) / (4 * C_unif)))
    (hcBar_eq : cBar = 4 * C_unif *
      ‖(groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I).moorePenrose
        (groupOpRestrict_isClosed_range (discretizedGamma (srAtoms φ τ) xGrid) I)‖ / m)
    (hR_unif_eq : R_unif = discretizedRadius
      (‖groupOpRestrict (discretizedGamma (srAtoms φ τ) xGrid) I‖ *
        ‖(gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I).moorePenrose
          (gramRestrict_isClosed_range (discretizedGamma (srAtoms φ τ) xGrid) I)‖ *
        Real.sqrt (I.card : ℝ))
      B₀ B₁ B₂ ε₁ M (μ / 3) (1 / 2 : ℝ) h)
    (hlam_pos : 0 < lam) (hlam_lt_rbar : lam < r_bar)
    (hw_le_lam : ‖srTaylorRemainder φ I xGrid a t‖ ≤ lam)
    (hstab_ineq : ‖srTaylorRemainder φ I xGrid a t‖ / lam + cBar * lam < R_unif) :
    StableSupportRecoveryAt φ xGrid τ (∑ i ∈ I, a i • φ (xGrid i + t i)) I a
      (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ) lam (4 * C_unif) := by
  classical
  set Γ := discretizedGamma (srAtoms φ τ) xGrid
  set c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_lt hκ2neg))
  set b : ι → ℝ := fun i ↦ c₁ * a i * t i / τ
  set zStar := srPack a b
  have hzStar_m : ∀ i : I, m ≤ ‖zStar i.1‖ := fun i ↦ by
    rw [norm_srPack_apply]
    exact (hm_le_a i).trans (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨g, _, hg_stab⟩ :=
    thm_nondegen_of_kktBall_bound hsr_cd xGrid hSupp hN hIC hB₀_pos hB₁_pos hB₂_pos hB₀ hB₁ hB₂
      hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos (by norm_num) (by norm_num) hε₁_nn hgrad_max
      hm_pos hzStar_m (half_pos hm_pos) hC_unif_pos (hBall_unif hzStar_m)
  set w : H := srTaylorRemainder φ I xGrid a t
  have hp₀_le_max := norm_preCertificate_le_max Γ hSupp
  have hR_le : R_unif ≤ discretizedRadius ‖preCertificate Γ I zStar‖ B₀ B₁ B₂ ε₁ M
      (μ / 3) (1 / 2 : ℝ) h := by
    rw [hR_unif_eq]
    exact discretizedRadius_antitone_p0 (norm_nonneg _) hp₀_le_max hB₀_pos hB₁_pos hB₂_pos hM_pos
      (div_pos hμ_pos (by norm_num)) (by norm_num) (by norm_num) hgrad_max
  have hmem : (lam, w) ∈ discretizedStabilityRegion
      (min (m / 2) ((m / 2) / (4 * C_unif)))
      (4 * C_unif *
        ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ / m)
      (discretizedRadius ‖preCertificate Γ I zStar‖ B₀ B₁ B₂ ε₁ M (μ / 3) (1 / 2 : ℝ) h) := by
    rw [← hr_bar_eq, ← hcBar_eq]
    exact mem_discretizedStabilityRegion.mpr
      ⟨mem_kktBox.mpr ⟨hlam_pos, hlam_lt_rbar, lt_of_le_of_lt hw_le_lam hlam_lt_rbar⟩,
        hw_le_lam, lt_of_lt_of_le hstab_ineq hR_le⟩
  obtain ⟨hmin, huniq, hsupp_g, _, hlip2, _⟩ := hg_stab (lam, w) hmem
  have hy_eq : (∑ i ∈ I, a i • φ (xGrid i + t i)) = groupOp Γ zStar + w :=
    sum_smul_shift_eq_groupOp_add_srTaylorRemainder φ I xGrid a b t hτ_pos.ne'
      ha_zero (fun j hj ↦ by simp [b, ha_zero j hj])
      (fun j _ ↦ by
        simp only [b]
        rw [norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2c hκ2neg (xGrid j)]
        ring)
      (fun j _ ↦ norm_pos_iff.mp (by
        rw [norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2c hκ2neg (xGrid j)]
        exact hc₁_pos))
  set zHat := extendByZero I (g (lam, w))
  set aHat := srUnpackA zHat
  set bHat := srUnpackB zHat
  rw [stableSupportRecoveryAt_iff]
  refine ⟨(aHat, bHat), ?_, fun q hq ↦ ?_, ?_, ?_⟩
  · rw [hy_eq, isSRLassoMinimizer_iff_isGroupLassoMinimizer, srPack_unpack]
    exact hmin
  · have hq_min : IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam (srPack q.1 q.2) := by
      rw [← hy_eq]
      exact (isSRLassoMinimizer_iff_isGroupLassoMinimizer _ _ _ _ _ _ _).mp hq
    have hz' : srPack q.1 q.2 = zHat := huniq (srPack q.1 q.2) hq_min
    exact Prod.ext
      (by simpa only [srUnpackA_srPack] using congrArg srUnpackA hz')
      (by simpa only [srUnpackB_srPack] using congrArg srUnpackB hz')
  · rw [srPack_unpack]; exact hsupp_g
  · exact (norm_srUnpack_add_le_ti hSupp (g (lam, w))).trans
      ((mul_le_mul_of_nonneg_left hlip2 zero_le_two).trans_eq (by ring))

end Theorem3OnGridAndShift

section Theorem3UniformHelpers

private lemma norm_discretizedBlockOp_adjoint_sq_le' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ : Fin 2 → ℝ → H} (x : ℝ)
    {c0 c1 : ℝ} (h0 : ‖γ 0 x‖ ≤ c0) (h1 : ‖γ 1 x‖ ≤ c1) :
    ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ c0 ^ 2 + c1 ^ 2 := by
  have hbound : ‖(discretizedBlockOp γ x).adjoint‖ ≤ Real.sqrt (c0 ^ 2 + c1 ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun p ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg p))
    rw [mul_pow, Real.sq_sqrt (by positivity), ← dualCertificateFn_def, dualCertificateFn_eq_sum,
      Fin.sum_univ_two]
    have hi0 : ⟪γ 0 x, p⟫ ^ 2 ≤ (c0 * ‖p‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h0 (norm_nonneg p))) 2
    have hi1 : ⟪γ 1 x, p⟫ ^ 2 ≤ (c1 * ‖p‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg p))) 2
    linarith [hi0, hi1, show (c0 * ‖p‖) ^ 2 + (c1 * ‖p‖) ^ 2 = (c0 ^ 2 + c1 ^ 2) * ‖p‖ ^ 2 by ring]
  calc
    ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ (Real.sqrt (c0 ^ 2 + c1 ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = c0 ^ 2 + c1 ^ 2 := Real.sq_sqrt (by positivity)

private lemma norm_discretizedBlockOp_le_of_adjoint' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ : Fin 2 → ℝ → H} (x : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ C) :
    ‖discretizedBlockOp γ x‖ ≤ Real.sqrt C := by
  have hadj : ‖(discretizedBlockOp γ x).adjoint‖ ≤ Real.sqrt C :=
    le_of_sq_le_sq (by rwa [Real.sq_sqrt hC]) (Real.sqrt_nonneg C)
  rwa [LinearIsometryEquiv.norm_map] at hadj

private lemma abs_iteratedDeriv_two_kernel_zero_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ0 : κ 0 = 1) :
    |iteratedDeriv 2 κ 0| ≤ ‖iteratedDeriv 2 φ 0‖ := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  have hφ'd : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_eq_iterate] using hφ2.differentiable_iteratedDeriv' 1
  have hκd : Differentiable ℝ κ := hκ2.differentiable (by decide)
  have hκ'd : Differentiable ℝ (deriv κ) := by
    simpa [iteratedDeriv_eq_iterate] using hκ2.differentiable_iteratedDeriv' 1
  have h02 : ⟪φ 0, iteratedDeriv 2 φ 0⟫ = iteratedDeriv 2 κ 0 := by
    have h1 : HasDerivAt (fun t ↦ ⟪φ 0, deriv φ t⟫) ⟪φ 0, iteratedDeriv 2 φ 0⟫ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [inner_zero_left] using (hasDerivAt_const (0 : ℝ) (φ 0)).inner ℝ (hφ'd 0).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ -deriv κ (0 - t)) (iteratedDeriv 2 κ 0) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 0 - t) (-1 : ℝ) 0 := (hasDerivAt_id 0).const_sub 0
      have hcomp := (hκ'd (0 - 0)).hasDerivAt.comp 0 hsub
      rw [sub_zero, ← iteratedDeriv_one, ← iteratedDeriv_succ] at hcomp
      simpa [Function.comp_def, mul_neg, mul_one] using hcomp.fun_neg
    have heq : (fun t ↦ ⟪φ 0, deriv φ t⟫) = fun t ↦ -deriv κ (0 - t) :=
      funext fun t ↦ inner_deriv_right_of_isTranslationInvariantKernel hφ hφd hκd 0 t
    rw [heq] at h1
    exact h1.unique h2
  rw [← h02]
  calc |⟪φ 0, iteratedDeriv 2 φ 0⟫|
      ≤ ‖φ 0‖ * ‖iteratedDeriv 2 φ 0‖ := abs_real_inner_le_norm _ _
    _ = ‖iteratedDeriv 2 φ 0‖ := by
        rw [norm_of_isTranslationInvariantKernel hφ hκ0 0, one_mul]

private lemma iteratedDeriv_four_pos_of_ti' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ4 : ContDiff ℝ 4 κ) (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0) :
    0 < iteratedDeriv 4 κ 0 := by
  have hφ'd : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_eq_iterate] using hφ2.differentiable_iteratedDeriv' 1
  have hκ2c : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hκ2d : Differentiable ℝ (iteratedDeriv 2 κ) :=
    hκ4.differentiable_iteratedDeriv 2 (by decide)
  have hκ3d : Differentiable ℝ (iteratedDeriv 3 κ) :=
    hκ4.differentiable_iteratedDeriv 3 (by decide)
  have h12 : ∀ x : ℝ, ⟪deriv φ x, iteratedDeriv 2 φ 0⟫ = iteratedDeriv 3 κ x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ ⟪deriv φ x, deriv φ t⟫)
        ⟪deriv φ x, iteratedDeriv 2 φ 0⟫ 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa [inner_zero_left] using
        (hasDerivAt_const (0 : ℝ) (deriv φ x)).inner ℝ (hφ'd 0).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ -iteratedDeriv 2 κ (x - t)) (iteratedDeriv 3 κ x) 0 := by
      have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1 : ℝ) 0 := (hasDerivAt_id 0).const_sub x
      have hcomp := (hκ2d (x - 0)).hasDerivAt.comp 0 hsub
      rw [sub_zero, ← iteratedDeriv_succ] at hcomp
      simpa [Function.comp_def, mul_neg, mul_one] using hcomp.fun_neg
    have heq : (fun t ↦ ⟪deriv φ x, deriv φ t⟫) = fun t ↦ -iteratedDeriv 2 κ (x - t) :=
      funext fun t ↦ inner_deriv_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2c x t
    rw [heq] at h1
    exact h1.unique h2
  have h22 : ‖iteratedDeriv 2 φ 0‖ ^ 2 = iteratedDeriv 4 κ 0 := by
    have h1 : HasDerivAt (fun x ↦ ⟪deriv φ x, iteratedDeriv 2 φ 0⟫)
        ⟪iteratedDeriv 2 φ 0, iteratedDeriv 2 φ 0⟫ 0 := by
      have hd := (hφ'd 0).hasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (iteratedDeriv 2 φ 0))
      rw [inner_zero_right, zero_add] at hd
      have h2φ : deriv (deriv φ) 0 = iteratedDeriv 2 φ 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [h2φ] at hd
    have h2 : HasDerivAt (iteratedDeriv 3 κ) (iteratedDeriv 4 κ 0) 0 := by
      have hd := (hκ3d 0).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    rw [show (fun x ↦ ⟪deriv φ x, iteratedDeriv 2 φ 0⟫) = iteratedDeriv 3 κ from funext h12] at h1
    rw [← real_inner_self_eq_norm_sq]
    exact h1.unique h2
  have hcs := abs_iteratedDeriv_two_kernel_zero_le hφ hφ2 hκ2c hκ0
  have hsq : iteratedDeriv 2 κ 0 ^ 2 ≤ iteratedDeriv 4 κ 0 := by
    rw [← sq_abs, ← h22]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  exact lt_of_lt_of_le (sq_pos_of_neg hκ2neg) hsq

private lemma srAtoms_operator_bounds_explicit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ3 : ContDiff ℝ 3 φ)
    (hκ4 : ContDiff ℝ 4 κ) (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ M₂ M₃ m₂ m₃ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ M₂)
    (hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤ M₃)
    (hM₂_sc : M₂ ≤ m₂ * Real.sqrt |iteratedDeriv 2 κ 0| ^ 2)
    (hM₃_sc : M₃ ≤ m₃ * Real.sqrt |iteratedDeriv 2 κ 0| ^ 2 * Real.sqrt |iteratedDeriv 2 κ 0|) :
    let c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
    let d₁ : ℝ := c₁ ^ 2 + (τ * c₁⁻¹ * M₂) ^ 2
    let d₂ : ℝ := M₂ ^ 2 + (τ * c₁⁻¹ * M₃) ^ 2
    let B₀ : ℝ := 1 + τ ^ 2
    let B₁ : ℝ := Real.sqrt B₀ * Real.sqrt d₁
    let B₂ : ℝ := Real.sqrt B₀ * Real.sqrt d₂ + d₁
    (∀ k : Fin 2, ContDiff ℝ 2 (srAtoms φ τ k)) ∧
    0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂ ∧
    (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀) ∧
    (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
      (discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ B₁) ∧
    (∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).comp
        (discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ B₂) ∧
    B₀ ≤ 2 ∧
    B₁ ≤ (Real.sqrt 2 * Real.sqrt (1 + m₂ ^ 2)) * c₁ ∧
    B₂ ≤ (Real.sqrt 2 * Real.sqrt (m₂ ^ 2 + m₃ ^ 2) + (1 + m₂ ^ 2) + 1) * c₁ ^ 2 := by
  dsimp only
  obtain ⟨_, hsr_cd, _⟩ := srAtoms_operator_bounds_of_ti hφ hφ3 hκ4 hκ0 hκ2neg hτ_pos hM₂ hM₃
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by decide)
  have hκ2 : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hc2_le : |iteratedDeriv 2 κ 0| ≤ M₂ :=
    (abs_iteratedDeriv_two_kernel_zero_le hφ hφ2 hκ2 hκ0).trans (hM₂ 0)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (abs_pos.mpr hκ2neg.ne) hc2_le
  have hM₃_nn : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ 0)
  set c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (abs_pos.mpr hκ2neg.ne)
  have hψ_eq : normalizedDeriv φ = fun x ↦ c₁⁻¹ • deriv φ x := by
    funext x
    rw [normalizedDeriv_def, norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]
  have hsr0_eq : srAtoms φ τ 0 = φ := funext (srAtoms_zero φ τ)
  have hsr1_eq : srAtoms φ τ 1 = (τ * c₁⁻¹) • deriv φ := by
    funext x
    rw [srAtoms_one, hψ_eq, smul_smul]; rfl
  have hsr1_d1 : ∀ x : ℝ, iteratedDeriv 1 (srAtoms φ τ 1) x =
      (τ * c₁⁻¹) • iteratedDeriv 2 φ x := fun x ↦ by
    rw [hsr1_eq, iteratedDeriv_const_smul_field, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsr1_d2 : ∀ x : ℝ, iteratedDeriv 2 (srAtoms φ τ 1) x =
      (τ * c₁⁻¹) • iteratedDeriv 3 φ x := fun x ↦ by
    rw [hsr1_eq, iteratedDeriv_const_smul_field, ← iteratedDeriv_succ']
  set B₀ : ℝ := 1 + τ ^ 2
  set d₁ : ℝ := c₁ ^ 2 + (τ * c₁⁻¹ * M₂) ^ 2
  set d₂ : ℝ := M₂ ^ 2 + (τ * c₁⁻¹ * M₃) ^ 2
  set B₁ : ℝ := Real.sqrt B₀ * Real.sqrt d₁
  set B₂ : ℝ := Real.sqrt B₀ * Real.sqrt d₂ + d₁
  have hB₀_pos : 0 < B₀ := by positivity
  have hd₁_pos : 0 < d₁ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hc₁_pos) (sq_nonneg _)
  have hd₂_pos : 0 < d₂ := add_pos_of_pos_of_nonneg (sq_pos_of_pos hM₂_pos) (sq_nonneg _)
  have hB₁_pos : 0 < B₁ := mul_pos (Real.sqrt_pos.mpr hB₀_pos) (Real.sqrt_pos.mpr hd₁_pos)
  have hB₂_pos : 0 < B₂ := by positivity
  have h0_bd : ∀ x : ℝ, ‖(discretizedBlockOp (srAtoms φ τ) x).adjoint‖ ^ 2 ≤ B₀ := fun x ↦ by
    have h0 : ‖srAtoms φ τ 0 x‖ ≤ 1 := by
      rw [srAtoms_zero, norm_of_isTranslationInvariantKernel hφ hκ0 x]
    have h1 : ‖srAtoms φ τ 1 x‖ ≤ τ := by
      rw [hsr1_eq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x, mul_assoc,
        inv_mul_cancel₀ hc₁_pos.ne', mul_one]
    simpa [B₀] using norm_discretizedBlockOp_adjoint_sq_le' x h0 h1
  have h1_bd : ∀ x : ℝ, ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ^ 2 ≤ d₁ :=
    fun x ↦ by
      rw [discretizedBlockDerivOp_def]
      have ha0 : ‖iteratedDeriv 1 (srAtoms φ τ 0) x‖ ≤ c₁ := by
        rw [hsr0_eq, iteratedDeriv_one,
          norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x]
      have ha1 : ‖iteratedDeriv 1 (srAtoms φ τ 1) x‖ ≤ τ * c₁⁻¹ * M₂ := by
        rw [hsr1_d1 x, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM₂ x) (by positivity)
      exact norm_discretizedBlockOp_adjoint_sq_le'
        (γ := fun k ↦ iteratedDeriv 1 (srAtoms φ τ k)) x ha0 ha1
  have h2_bd : ∀ x : ℝ, ‖(discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ ^ 2 ≤ d₂ :=
    fun x ↦ by
      rw [discretizedBlockDerivOp_def]
      have ha0 : ‖iteratedDeriv 2 (srAtoms φ τ 0) x‖ ≤ M₂ := by
        rw [hsr0_eq]; exact hM₂ x
      have ha1 : ‖iteratedDeriv 2 (srAtoms φ τ 1) x‖ ≤ τ * c₁⁻¹ * M₃ := by
        rw [hsr1_d2 x, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hM₃ x) (by positivity)
      exact norm_discretizedBlockOp_adjoint_sq_le'
        (γ := fun k ↦ iteratedDeriv 2 (srAtoms φ τ k)) x ha0 ha1
  have hB₀_le : B₀ ≤ 2 := by dsimp only [B₀]; nlinarith
  have hsqrt_B₀ : Real.sqrt B₀ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hB₀_le
  have hc1M2 : τ * c₁⁻¹ * M₂ ≤ m₂ * c₁ := by
    have h1 : τ * c₁⁻¹ * M₂ ≤ 1 * c₁⁻¹ * (m₂ * c₁ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hτ_lt.le (by positivity))
        hM₂_sc hM₂_pos.le (by positivity)
    exact h1.trans_eq (by field_simp [hc₁_pos.ne'])
  have hd₁_le : d₁ ≤ (1 + m₂ ^ 2) * c₁ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hc1M2 2
    dsimp only [d₁]; linarith [show c₁ ^ 2 + (m₂ * c₁) ^ 2 = (1 + m₂ ^ 2) * c₁ ^ 2 by ring]
  have hsqrt_d₁ : Real.sqrt d₁ ≤ Real.sqrt (1 + m₂ ^ 2) * c₁ := by
    calc Real.sqrt d₁ ≤ Real.sqrt ((1 + m₂ ^ 2) * c₁ ^ 2) := Real.sqrt_le_sqrt hd₁_le
      _ = Real.sqrt (1 + m₂ ^ 2) * c₁ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc₁_pos.le]
  have hB₁_le : B₁ ≤ (Real.sqrt 2 * Real.sqrt (1 + m₂ ^ 2)) * c₁ :=
    (mul_le_mul hsqrt_B₀ hsqrt_d₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hc1M3 : τ * c₁⁻¹ * M₃ ≤ m₃ * c₁ ^ 2 := by
    have h1 : τ * c₁⁻¹ * M₃ ≤ 1 * c₁⁻¹ * (m₃ * c₁ ^ 2 * c₁) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hτ_lt.le (by positivity))
        hM₃_sc hM₃_nn (by positivity)
    exact h1.trans_eq (by field_simp [hc₁_pos.ne'])
  have hd₂_le : d₂ ≤ (m₂ ^ 2 + m₃ ^ 2) * (c₁ ^ 2) ^ 2 := by
    have hm2_sq := pow_le_pow_left₀ hM₂_pos.le hM₂_sc 2
    have hm3_sq := pow_le_pow_left₀ (by positivity) hc1M3 2
    dsimp only [d₂]
    linarith [show (m₂ * c₁ ^ 2) ^ 2 + (m₃ * c₁ ^ 2) ^ 2 =
      (m₂ ^ 2 + m₃ ^ 2) * (c₁ ^ 2) ^ 2 by ring]
  have hsqrt_d₂ : Real.sqrt d₂ ≤ Real.sqrt (m₂ ^ 2 + m₃ ^ 2) * c₁ ^ 2 := by
    calc Real.sqrt d₂ ≤ Real.sqrt ((m₂ ^ 2 + m₃ ^ 2) * (c₁ ^ 2) ^ 2) := Real.sqrt_le_sqrt hd₂_le
      _ = Real.sqrt (m₂ ^ 2 + m₃ ^ 2) * c₁ ^ 2 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg c₁)]
  have hB₂_le : B₂ ≤ (Real.sqrt 2 * Real.sqrt (m₂ ^ 2 + m₃ ^ 2) + (1 + m₂ ^ 2) + 1) * c₁ ^ 2 := by
    calc B₂ = Real.sqrt B₀ * Real.sqrt d₂ + d₁ := rfl
      _ ≤ Real.sqrt 2 * (Real.sqrt (m₂ ^ 2 + m₃ ^ 2) * c₁ ^ 2) + (1 + m₂ ^ 2) * c₁ ^ 2 :=
          add_le_add (mul_le_mul hsqrt_B₀ hsqrt_d₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hd₁_le
      _ = (Real.sqrt 2 * Real.sqrt (m₂ ^ 2 + m₃ ^ 2) + (1 + m₂ ^ 2)) * c₁ ^ 2 := by ring
      _ ≤ (Real.sqrt 2 * Real.sqrt (m₂ ^ 2 + m₃ ^ 2) + (1 + m₂ ^ 2) + 1) * c₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg c₁)
  refine ⟨hsr_cd, hB₀_pos, hB₁_pos, hB₂_pos, h0_bd, fun x ↦ ?_, fun x ↦ ?_,
    hB₀_le, hB₁_le, hB₂_le⟩
  · have hA0 := norm_discretizedBlockOp_le_of_adjoint' x hB₀_pos.le (h0_bd x)
    have hA1 : ‖(discretizedBlockDerivOp (srAtoms φ τ) 1 x).adjoint‖ ≤ Real.sqrt d₁ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hd₁_pos.le]; exact h1_bd x) (Real.sqrt_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA0 hA1 (norm_nonneg _) (Real.sqrt_nonneg _))
  · have hA0 := norm_discretizedBlockOp_le_of_adjoint' x hB₀_pos.le (h0_bd x)
    have hA2 : ‖(discretizedBlockDerivOp (srAtoms φ τ) 2 x).adjoint‖ ≤ Real.sqrt d₂ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hd₂_pos.le]; exact h2_bd x) (Real.sqrt_nonneg _)
    have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hA0 hA2 (norm_nonneg _) (Real.sqrt_nonneg _))
    linarith [h1_bd x]

private lemma sum_offdiag_symm_normKernel_le {ι : Type*} [DecidableEq ι] {κ : ℝ → ℝ}
    (heven : ∀ x, κ (-x) = κ x) {Δmin δmin : ℝ} (hdec : IsKernelDecayBound κ Δmin δmin)
    (hΔ : 0 ≤ Δmin) {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {ℓ : ℕ} (hℓ : ℓ ≤ 4) (f g : I → ℝ) :
    ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        f i * g j * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| ≤
      (δmin / 2) * (∑ i : I, f i ^ 2 + ∑ i : I, g i ^ 2) := by
  have hδ0 : 0 ≤ δmin := ((isKernelDecayBound_iff κ Δmin δmin).mp hdec).1
  have hterm : ∀ (i : I) (j : I), j ∈ Finset.univ.erase i →
      f i * g j * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| ≤
        (f i ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| +
          (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| := fun i j _ ↦ by
    have h2ab : f i * g j ≤ f i ^ 2 / 2 + g j ^ 2 / 2 := by nlinarith [sq_nonneg (f i - g j)]
    exact (mul_le_mul_of_nonneg_right h2ab (abs_nonneg _)).trans_eq (by ring)
  have hsum1 : ∑ i : I, ∑ j ∈ Finset.univ.erase i,
      (f i ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| ≤
      (δmin / 2) * ∑ i : I, f i ^ 2 := by
    calc ∑ i : I, ∑ j ∈ Finset.univ.erase i,
          (f i ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|
        ≤ ∑ i : I, (f i ^ 2 / 2) * δmin := Finset.sum_le_sum fun i _ ↦ by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left
              (sum_normKernel_le_of_decay hdec hΔ hsep hℓ fun j hj ↦ ?_) (by positivity)
            have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
            linarith [hsep i.1 i.2 j.1 j.2 hne]
      _ = (δmin / 2) * ∑ i : I, f i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hswap : ∀ F : I → I → ℝ,
      (∑ i : I, ∑ j ∈ Finset.univ.erase i, F i j) =
        ∑ j : I, ∑ i ∈ Finset.univ.erase j, F i j := fun F ↦ by
    have hL : ∀ i : I, (∑ j ∈ Finset.univ.erase i, F i j) =
        ∑ j : I, (if i = j then 0 else F i j) := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      refine Finset.sum_congr rfl fun j hj ↦
        (ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm (Finset.mem_erase.mp hj).1))).symm
    have hR : ∀ j : I, (∑ i ∈ Finset.univ.erase j, F i j) =
        ∑ i : I, (if i = j then 0 else F i j) := fun j ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
      refine Finset.sum_congr rfl fun i hi ↦
        (ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hi).1)).symm
    simp_rw [hL, hR]; exact Finset.sum_comm
  have hsum2 : ∑ i : I, ∑ j ∈ Finset.univ.erase i,
      (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| ≤
      (δmin / 2) * ∑ j : I, g j ^ 2 := by
    rw [hswap (fun i j ↦ (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|)]
    calc ∑ j : I, ∑ i ∈ Finset.univ.erase j,
          (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|
        ≤ ∑ j : I, (g j ^ 2 / 2) * δmin := Finset.sum_le_sum fun j _ ↦ by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hev : ∑ i ∈ Finset.univ.erase j, |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| =
                ∑ i ∈ Finset.univ.erase j, |normKernel κ ℓ (xGrid j.1 - xGrid i.1)| :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [show xGrid i.1 - xGrid j.1 = -(xGrid j.1 - xGrid i.1) by ring,
                  normKernel_even_neg heven ℓ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            rw [hev]
            refine sum_normKernel_le_of_decay hdec hΔ hsep hℓ fun i hi ↦ ?_
            have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h.symm)
            linarith [hsep j.1 j.2 i.1 i.2 hne]
      _ = (δmin / 2) * ∑ j : I, g j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ i : I, ∑ j ∈ Finset.univ.erase i, f i * g j * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|
      ≤ ∑ i : I, ∑ j ∈ Finset.univ.erase i,
          ((f i ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)| +
            (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm i j hj
    _ = (∑ i : I, ∑ j ∈ Finset.univ.erase i,
          (f i ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|) +
        (∑ i : I, ∑ j ∈ Finset.univ.erase i,
          (g j ^ 2 / 2) * |normKernel κ ℓ (xGrid i.1 - xGrid j.1)|) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (δmin / 2) * ∑ i : I, f i ^ 2 + (δmin / 2) * ∑ j : I, g j ^ 2 :=
        add_le_add hsum1 hsum2
    _ = (δmin / 2) * (∑ i : I, f i ^ 2 + ∑ i : I, g i ^ 2) := by ring

private lemma norm_groupOpRestrict_srAtoms_sq_bounds {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : ℝ → H} {κ : ℝ → ℝ} (hφ : IsTranslationInvariantKernel φ κ)
    (hφ2 : ContDiff ℝ 2 φ) (hκ2c : ContDiff ℝ 2 κ) (heven : ∀ x, κ (-x) = κ x)
    (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    (w : GroupSubspace (fun _ : ι ↦ 2) I) :
    let Γ := discretizedGamma (srAtoms φ τ) xGrid
    (1 - 2 * δmin) * τ ^ 2 * ‖w‖ ^ 2 ≤ ‖groupOpRestrict Γ I w‖ ^ 2 ∧
      ‖groupOpRestrict Γ I w‖ ^ 2 ≤ (1 + 2 * δmin) * ‖w‖ ^ 2 := by
  classical
  dsimp only
  set Γ := discretizedGamma (srAtoms φ τ) xGrid
  set u : I → ℝ := fun i ↦ w i 0
  set v : I → ℝ := fun i ↦ w i 1
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have hδ0 : 0 ≤ δmin := ((isKernelDecayBound_iff κ Δmin δmin).mp hdec).1
  have hvec : groupOpRestrict Γ I w =
      ∑ i : I, (u i • φ (xGrid i.1) + (τ * v i) • normalizedDeriv φ (xGrid i.1)) := by
    rw [groupOpRestrict_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Γ]
    rw [discretizedGamma_apply, discretizedBlockOp_apply, Fin.sum_univ_two,
      srAtoms_zero, srAtoms_one, smul_smul]
    dsimp only [u, v]
    rw [mul_comm (w i 1) τ]
  let F : I → I → ℝ := fun i j ↦
    u i * u j * κ (xGrid i.1 - xGrid j.1) -
      u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1) +
      (τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1) -
      (τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)
  have hexpand : ‖groupOpRestrict Γ I w‖ ^ 2 = ∑ i : I, ∑ j : I, F i j := by
    rw [← real_inner_self_eq_norm_sq, hvec, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [hφ' (xGrid i.1) (xGrid j.1),
      inner_normalizedDeriv_right hφ hφ2 hκ2c hκ2neg (xGrid i.1) (xGrid j.1),
      inner_normalizedDeriv_left hφ hφ2 hκ2c hκ2neg (xGrid i.1) (xGrid j.1),
      inner_normalizedDeriv_normalizedDeriv hφ hφ2 hκ2c hκ2neg (xGrid i.1) (xGrid j.1)]
    dsimp only [F]; ring
  set D : ℝ := ∑ i : I, (u i ^ 2 + (τ * v i) ^ 2)
  have hsplit : ‖groupOpRestrict Γ I w‖ ^ 2 =
      D + ∑ i : I, ∑ j ∈ Finset.univ.erase i, F i j := by
    rw [hexpand, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    dsimp only [F]
    rw [sub_self, hκ0, normKernel_one_zero heven, normKernel_two_zero hκ2neg]; ring
  set U : I → ℝ := fun i ↦ |u i|
  set V : I → ℝ := fun i ↦ τ * |v i|
  have hterm_ij : ∀ i j : I, |F i j| ≤
      U i * U j * |normKernel κ 0 (xGrid i.1 - xGrid j.1)| +
        U i * V j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        V i * U j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        V i * V j * |normKernel κ 2 (xGrid i.1 - xGrid j.1)| := fun i j ↦ by
    dsimp only [F]
    have htri : |u i * u j * κ (xGrid i.1 - xGrid j.1) -
        u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1) +
        (τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1) -
        (τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| ≤
      |u i * u j * κ (xGrid i.1 - xGrid j.1)| +
        |u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        |(τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        |(τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| :=
      calc |u i * u j * κ (xGrid i.1 - xGrid j.1) -
              u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1) +
              (τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1) -
              (τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)|
          ≤ |u i * u j * κ (xGrid i.1 - xGrid j.1) -
              u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1) +
              (τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              |(τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| := abs_sub _ _
        _ ≤ |u i * u j * κ (xGrid i.1 - xGrid j.1) -
              u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              |(τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              |(τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |u i * u j * κ (xGrid i.1 - xGrid j.1)| +
              |u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              |(τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              |(τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    have habs_eq : |u i * u j * κ (xGrid i.1 - xGrid j.1)| +
        |u i * (τ * v j) * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        |(τ * v i) * u j * normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
        |(τ * v i) * (τ * v j) * normKernel κ 2 (xGrid i.1 - xGrid j.1)| =
        U i * U j * |normKernel κ 0 (xGrid i.1 - xGrid j.1)| +
          U i * V j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
          V i * U j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
          V i * V j * |normKernel κ 2 (xGrid i.1 - xGrid j.1)| := by
      simp only [U, V, normKernel_zero, abs_mul, abs_of_pos hτ_pos]
    exact htri.trans_eq habs_eq
  have hUV_eq : (∑ i : I, U i ^ 2) + ∑ i : I, V i ^ 2 = D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp only [U, V, sq_abs, mul_pow]
  have h0_off := sum_offdiag_symm_normKernel_le heven hdec hΔ hsep (by decide : 0 ≤ 4) U U
  have h1_off := sum_offdiag_symm_normKernel_le heven hdec hΔ hsep (by decide : 1 ≤ 4) U V
  have h2_off := sum_offdiag_symm_normKernel_le heven hdec hΔ hsep (by decide : 1 ≤ 4) V U
  have h3_off := sum_offdiag_symm_normKernel_le heven hdec hΔ hsep (by decide : 2 ≤ 4) V V
  have hE_le : |‖groupOpRestrict Γ I w‖ ^ 2 - D| ≤ 2 * δmin * D := by
    rw [show ‖groupOpRestrict Γ I w‖ ^ 2 - D =
      ∑ i : I, ∑ j ∈ Finset.univ.erase i, F i j by linarith [hsplit]]
    calc |∑ i : I, ∑ j ∈ Finset.univ.erase i, F i j|
        ≤ ∑ i : I, |∑ j ∈ Finset.univ.erase i, F i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, ∑ j ∈ Finset.univ.erase i, |F i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, ∑ j ∈ Finset.univ.erase i,
            (U i * U j * |normKernel κ 0 (xGrid i.1 - xGrid j.1)| +
              U i * V j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              V i * U j * |normKernel κ 1 (xGrid i.1 - xGrid j.1)| +
              V i * V j * |normKernel κ 2 (xGrid i.1 - xGrid j.1)|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_ij i j
      _ ≤ (δmin / 2) * (∑ i : I, U i ^ 2 + ∑ i : I, U i ^ 2) +
          (δmin / 2) * (∑ i : I, U i ^ 2 + ∑ i : I, V i ^ 2) +
          (δmin / 2) * (∑ i : I, V i ^ 2 + ∑ i : I, U i ^ 2) +
          (δmin / 2) * (∑ i : I, V i ^ 2 + ∑ i : I, V i ^ 2) := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (add_le_add (add_le_add h0_off h1_off) h2_off) h3_off
      _ = 2 * δmin * D := by rw [← hUV_eq]; ring
  have hw_sq : ‖w‖ ^ 2 = ∑ i : I, (u i ^ 2 + v i ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u, v,
      sq]
  have hτ2_le_one : τ ^ 2 ≤ 1 := by nlinarith
  have hD_lb : τ ^ 2 * ‖w‖ ^ 2 ≤ D := by
    rw [hw_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right hτ2_le_one (sq_nonneg (u i))
    linarith [show τ ^ 2 * (u i ^ 2 + v i ^ 2) = τ ^ 2 * u i ^ 2 + (τ * v i) ^ 2 by ring]
  have hD_ub : D ≤ ‖w‖ ^ 2 := by
    rw [hw_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right hτ2_le_one (sq_nonneg (v i))
    linarith [show (τ * v i) ^ 2 = τ ^ 2 * v i ^ 2 by ring]
  have hA_lb : (1 - 2 * δmin) * D ≤ ‖groupOpRestrict Γ I w‖ ^ 2 := by linarith [(abs_le.mp hE_le).1]
  have hA_ub : ‖groupOpRestrict Γ I w‖ ^ 2 ≤ (1 + 2 * δmin) * D := by linarith [(abs_le.mp hE_le).2]
  refine ⟨?_, hA_ub.trans (mul_le_mul_of_nonneg_left hD_ub (by linarith))⟩
  calc (1 - 2 * δmin) * τ ^ 2 * ‖w‖ ^ 2
      = (1 - 2 * δmin) * (τ ^ 2 * ‖w‖ ^ 2) := by ring
    _ ≤ (1 - 2 * δmin) * D := mul_le_mul_of_nonneg_left hD_lb (by linarith)
    _ ≤ ‖groupOpRestrict Γ I w‖ ^ 2 := hA_lb

private lemma srAtoms_gram_operator_bounds {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : ℝ → H} {κ : ℝ → ℝ} (hφ : IsTranslationInvariantKernel φ κ)
    (hφ2 : ContDiff ℝ 2 φ) (hκ2c : ContDiff ℝ 2 κ) (heven : ∀ x, κ (-x) = κ x)
    (hκ0 : κ 0 = 1) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ_lo τ Δmin δmin : ℝ} (hτ_lo_pos : 0 < τ_lo) (hτ_lo : τ_lo ≤ τ) (hτ_lt : τ < 1)
    (hΔ : 0 ≤ Δmin) (hdec : IsKernelDecayBound κ Δmin δmin) (hδq : δmin ≤ 1 / 4)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|) :
    let Γ := discretizedGamma (srAtoms φ τ) xGrid
    let α_min := τ_lo / Real.sqrt 2
    let G_max := Real.sqrt (3 / 2)
    Function.Bijective (gramRestrict Γ I) ∧
    (∀ w : GroupSubspace (fun _ : ι ↦ 2) I, α_min * ‖w‖ ≤ ‖groupOpRestrict Γ I w‖) ∧
    ‖groupOpRestrict Γ I‖ ≤ G_max ∧
    ‖(groupOpRestrict Γ I).adjoint‖ ≤ G_max ∧
    ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ ≤ α_min⁻¹ ∧
    ‖(gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)‖ ≤ (α_min ^ 2)⁻¹ := by
  dsimp only
  set Γ := discretizedGamma (srAtoms φ τ) xGrid
  set α_min := τ_lo / Real.sqrt 2
  set G_max := Real.sqrt (3 / 2)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ_lo_pos hτ_lo
  have hδ : δmin < 1 / 2 := by linarith
  have hbij : Function.Bijective (gramRestrict Γ I) :=
    (gramRestrict_srAtoms_bijective_and_bounds hφ hφ2 hκ2c heven hκ0 hκ2neg hτ_pos hΔ hdec
      hδ hsep).1
  have hα_pos : 0 < α_min := div_pos hτ_lo_pos (Real.sqrt_pos.mpr two_pos)
  have hG_pos : 0 < G_max := Real.sqrt_pos.mpr (by norm_num)
  have hcoerc : ∀ w : GroupSubspace (fun _ : ι ↦ 2) I, α_min * ‖w‖ ≤ ‖groupOpRestrict Γ I w‖ :=
    fun w ↦ by
      obtain ⟨hlb, _⟩ := norm_groupOpRestrict_srAtoms_sq_bounds hφ hφ2 hκ2c heven hκ0 hκ2neg
        hτ_pos hτ_lt hΔ hdec hδ hsep w
      have h1m : (1 / 2 : ℝ) ≤ 1 - 2 * δmin := by linarith
      have hτ_sq : τ_lo ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hτ_lo_pos.le hτ_lo 2
      have hcoef : α_min ^ 2 ≤ (1 - 2 * δmin) * τ ^ 2 := by
        dsimp only [α_min]; rw [div_pow, Real.sq_sqrt two_pos.le]; nlinarith [sq_nonneg τ_lo]
      have hsq : (α_min * ‖w‖) ^ 2 ≤ ‖groupOpRestrict Γ I w‖ ^ 2 := by
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖w‖)).trans hlb
      exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hOp_norm : ‖groupOpRestrict Γ I‖ ≤ G_max := by
    refine ContinuousLinearMap.opNorm_le_bound _ hG_pos.le fun w ↦ ?_
    obtain ⟨_, hub⟩ := norm_groupOpRestrict_srAtoms_sq_bounds hφ hφ2 hκ2c heven hκ0 hκ2neg
      hτ_pos hτ_lt hΔ hdec hδ hsep w
    have h1p : 1 + 2 * δmin ≤ 3 / 2 := by linarith
    have hsq : ‖groupOpRestrict Γ I w‖ ^ 2 ≤ (G_max * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hub.trans (mul_le_mul_of_nonneg_right h1p (sq_nonneg ‖w‖))
    exact le_of_sq_le_sq hsq (mul_nonneg hG_pos.le (norm_nonneg w))
  have hAdj_norm : ‖(groupOpRestrict Γ I).adjoint‖ ≤ G_max := by
    rw [LinearIsometryEquiv.norm_map]; exact hOp_norm
  have hMP_op : ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ ≤
      α_min⁻¹ := by
    set A := groupOpRestrict Γ I; set hA := groupOpRestrict_isClosed_range Γ I
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα_pos.le) fun y ↦ ?_
    have hle_y : ‖A (A.moorePenrose hA y)‖ ≤ ‖y‖ := by
      rw [A.apply_moorePenrose_eq_starProjection hA y]
      exact Submodule.norm_starProjection_apply_le A.range y
    rw [inv_mul_eq_div, le_div_iff₀' hα_pos]
    exact (hcoerc (A.moorePenrose hA y)).trans hle_y
  have hMP_gram : ‖(gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)‖ ≤
      (α_min ^ 2)⁻¹ := by
    set U := gramRestrict Γ I; set hU := gramRestrict_isClosed_range Γ I
    have hα2_pos : 0 < α_min ^ 2 := sq_pos_of_pos hα_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα2_pos.le) fun s ↦ ?_
    set w := U.moorePenrose hU s
    by_cases hw : w = 0
    · rw [hw, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hUw : U w = s :=
        U.apply_moorePenrose_of_mem_range hU (by obtain ⟨u, hu⟩ := hbij.2 s; exact ⟨u, hu⟩)
      have hgram : ⟪w, s⟫ = ‖groupOpRestrict Γ I w‖ ^ 2 := by
        rw [← hUw, gramRestrict_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
      have h1 : α_min ^ 2 * ‖w‖ ^ 2 ≤ ‖groupOpRestrict Γ I w‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (mul_nonneg hα_pos.le (norm_nonneg w)) (hcoerc w) 2
        rwa [mul_pow] at h2
      have h3 : ⟪w, s⟫ ≤ ‖w‖ * ‖s‖ := real_inner_le_norm w s
      have hmul : α_min ^ 2 * ‖w‖ * ‖w‖ ≤ ‖s‖ * ‖w‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' hα2_pos]
      exact le_of_mul_le_mul_right hmul hw_pos
  exact ⟨hbij, hcoerc, hOp_norm, hAdj_norm, hMP_op, hMP_gram⟩

private lemma inner_self_groupOrthProjPerp_nonneg' {ι : Type*} {n : ι → ℕ}
    {I : Finset ι} (z v : GroupSubspace n I) (i : I) :
    0 ≤ ⟪v i, groupOrthProjPerp z v i⟫ := by
  have horth : ⟪z i, groupOrthProjPerp z v i⟫ = 0 := by
    by_cases hzi : z i = 0
    · simp [hzi]
    · rw [groupOrthProjPerp_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖z i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzi)
      field_simp [hne]; ring
  have hdecomp : v i = groupOrthProjPerp z v i + ((‖z i‖ ^ 2)⁻¹ * ⟪z i, v i⟫) • z i := by
    rw [groupOrthProjPerp_apply]; abel
  conv_rhs => rw [hdecomp]
  rw [inner_add_left, inner_smul_left, conj_trivial, horth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma satisfiesNullspaceCondition_of_gram_bijective' {ι : Type*} [Fintype ι]
    {n : ι → ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hbij : Function.Bijective (gramRestrict Γ I)) (z : GroupSpace n) :
    SatisfiesNullspaceCondition Γ I z := by
  rw [satisfiesNullspaceCondition_iff]
  intro v hv _
  exact hbij.1 (by simp [gramRestrict_apply, hv])

private lemma norm_linearizedGroupOp_ge_of_coercive' {ι : Type*} {n : ι → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : GroupSubspace n I, α * ‖v‖ ≤ ‖groupOpRestrict Γ I v‖)
    (z : GroupSubspace n I) {lam : ℝ} (hlam : 0 ≤ lam) (v : GroupSubspace n I) :
    α ^ 2 * ‖v‖ ≤ ‖linearizedGroupOp Γ I z lam v‖ := by
  by_cases hv : v = 0
  · rw [hv, norm_zero, mul_zero]; exact norm_nonneg _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpen_nonneg : 0 ≤ ∑ i : I, ⟪v i, lam • ((‖z i‖)⁻¹ • groupOrthProjPerp z v i)⟫ :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [inner_smul_right, inner_smul_right]
        exact mul_nonneg hlam
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inner_self_groupOrthProjPerp_nonneg' z v i))
    have hgram : ⟪v, gramRestrict Γ I v⟫ = ‖groupOpRestrict Γ I v‖ ^ 2 := by
      rw [gramRestrict_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hinner : ⟪v, linearizedGroupOp Γ I z lam v⟫ =
        ⟪v, gramRestrict Γ I v⟫ +
          ∑ i : I, ⟪v i, lam • ((‖z i‖)⁻¹ • groupOrthProjPerp z v i)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [linearizedGroupOp_apply, inner_add_right]
    have hcs : ⟪v, linearizedGroupOp Γ I z lam v⟫ ≤ ‖v‖ * ‖linearizedGroupOp Γ I z lam v‖ :=
      real_inner_le_norm _ _
    have hsq : α ^ 2 * ‖v‖ ^ 2 ≤ ‖groupOpRestrict Γ I v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg v)) (hcoerc v) 2
      rwa [mul_pow] at h1
    have hmul : α ^ 2 * ‖v‖ * ‖v‖ ≤ ‖linearizedGroupOp Γ I z lam v‖ * ‖v‖ := by nlinarith
    exact le_of_mul_le_mul_right hmul hv_pos

private lemma uniform_kktBall_bound_of_coercive {ι : Type*} [Fintype ι] {n : ι → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι}
    (hbij : Function.Bijective (gramRestrict Γ I))
    {α_min C_unif : ℝ} (hα_pos : 0 < α_min)
    (hcoerc : ∀ v : GroupSubspace n I, α_min * ‖v‖ ≤ ‖groupOpRestrict Γ I v‖)
    (hC_ge : (α_min ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) + 1 ≤
      C_unif)
    {m : ℝ} (hm : 0 < m) {zStar : GroupSpace n} (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖)
    (z : GroupSubspace n I) (hz_ball : ‖z - restrictToSupport I zStar‖ ≤ m / 2) :
    (∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖) ∧
    (∀ i : I, z i ≠ 0) ∧
    SatisfiesNullspaceCondition Γ I (extendByZero I z) ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ m / 2 →
      ‖kktSolFDeriv Γ I z lam‖ ≤ C_unif := by
  have hα2_pos : 0 < α_min ^ 2 := sq_pos_of_pos hα_pos
  have hclose : ∀ i : I, ‖z i - zStar i.1‖ ≤ (1 / 2 : ℝ) * ‖zStar i.1‖ := fun i ↦ by
    have hi : ‖z i - zStar i.1‖ ≤ ‖z - restrictToSupport I zStar‖ := by
      simpa [PiLp.sub_apply, restrictToSupport_apply] using
        PiLp.norm_apply_le (z - restrictToSupport I zStar) i
    linarith [hzStar i]
  have hne : ∀ i : I, z i ≠ 0 := fun i ↦ by
    have htri : ‖zStar i.1‖ ≤ ‖z i‖ + ‖z i - zStar i.1‖ := by
      have h1 := norm_add_le (z i) (zStar i.1 - z i)
      rwa [add_sub_cancel, norm_sub_rev] at h1
    exact norm_ne_zero_iff.mp (by linarith [hclose i, hzStar i, hm] : 0 < ‖z i‖).ne'
  have hN : SatisfiesNullspaceCondition Γ I (extendByZero I z) :=
    satisfiesNullspaceCondition_of_gram_bijective' Γ hbij (extendByZero I z)
  refine ⟨hclose, hne, hN, fun lam hlam _ ↦ ?_⟩
  have hdw_le : ‖dwOp Γ I z lam‖ ≤ (α_min ^ 2)⁻¹ * ‖(groupOpRestrict Γ I).adjoint‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw ↦ ?_
    have hcomp := congrArg (fun T : H →L[ℝ] GroupSubspace n I ↦ T dw)
      (linearizedGroupOp_comp_dwOp Γ hne hN hlam)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    have hlb := norm_linearizedGroupOp_ge_of_coercive' Γ hα_pos hcoerc z hlam (dwOp Γ I z lam dw)
    rw [hcomp] at hlb
    have hmul := mul_le_mul_of_nonneg_left
      (hlb.trans (ContinuousLinearMap.le_opNorm _ _)) (inv_nonneg.mpr hα2_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα2_pos.ne', one_mul] at hmul
    simpa [mul_assoc] using hmul
  have hdlam_le : ‖dlamVec Γ I z lam‖ ≤ (α_min ^ 2)⁻¹ * Real.sqrt (I.card : ℝ) := by
    have hmem : groupSignOn z ∈ (groupOpRestrict Γ I).adjoint.range := by
      obtain ⟨w, hw⟩ := hbij.2 (groupSignOn z)
      rw [gramRestrict_apply] at hw
      exact ⟨groupOpRestrict Γ I w, hw⟩
    have hlb := norm_linearizedGroupOp_ge_of_coercive' Γ hα_pos hcoerc z hlam (dlamVec Γ I z lam)
    rw [linearizedGroupOp_dlamVec Γ hne hN hlam hmem, norm_neg] at hlb
    have hmul := mul_le_mul_of_nonneg_left (hlb.trans (norm_groupSignOn_le_sqrt_card hne))
      (inv_nonneg.mpr hα2_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα2_pos.ne', one_mul] at hmul
  have htotal : ‖kktSolFDeriv Γ I z lam‖ ≤ ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨dlam, dw⟩ ↦ ?_
    have h1 : |dlam| ≤ ‖(dlam, dw)‖ := by simp [Real.norm_eq_abs]
    have h2 : ‖dw‖ ≤ ‖(dlam, dw)‖ := le_max_right ‖dlam‖ ‖dw‖
    rw [kktSolFDeriv_apply]
    calc ‖dlam • dlamVec Γ I z lam + dwOp Γ I z lam dw‖
        ≤ ‖dlam • dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam dw‖ := norm_add_le _ _
      _ ≤ |dlam| * ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ * ‖dw‖ := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(dlam, dw)‖ * ‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖ * ‖(dlam, dw)‖ := by gcongr
      _ = (‖dlamVec Γ I z lam‖ + ‖dwOp Γ I z lam‖) * ‖(dlam, dw)‖ := by ring
  have hsum : (α_min ^ 2)⁻¹ * Real.sqrt (I.card : ℝ) +
        (α_min ^ 2)⁻¹ * ‖(groupOpRestrict Γ I).adjoint‖ =
      (α_min ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) := by ring
  linarith

private lemma thmG_uniform_R_lower
    {δ μ c_h τ c₁ h T_req C_B1 C_B2 B₀ B₁ B₂ M ε₁ P₀_unif P₀_max : ℝ}
    (h1δ : 0 < 1 - δ) (hμ_pos : 0 < μ) (hch_pos : 0 < c_h) (hτ_pos : 0 < τ)
    (h1τ : 0 < 1 - τ ^ 2) (h1τ_le : 1 - τ ^ 2 ≤ 1) (hc₁_pos : 0 < c₁) (hh_pos : 0 < h)
    (hCB1_pos : 0 < C_B1) (hCB2_pos : 0 < C_B2) (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁)
    (hB₂_pos : 0 < B₂) (hP₀_max_nn : 0 ≤ P₀_max) (hP₀_le : P₀_max ≤ P₀_unif)
    (hB₀_le : B₀ ≤ 2) (hB₁_le : B₁ ≤ C_B1 * c₁) (hB₂_le : B₂ ≤ C_B2 * c₁ ^ 2)
    (hM_eq : M = ((1 - δ) / 2) * (1 - τ ^ 2) * c₁ ^ 2)
    (hε₁_eq : ε₁ = (4 / τ ^ 2) * (1 - τ ^ 2) * c₁ ^ 2 * T_req)
    (hTreq_grad : T_req ≤ (τ ^ 2 * (1 - δ) / 64) * h) (hh_le : h * c₁ ≤ c_h) :
    min (1 / c_h) ((1 + 2 * P₀_unif)⁻¹ * min (μ / (6 * c_h))
      (min ((1 - δ) / (8 * C_B2 * c_h)) ((1 - δ) / (32 * C_B1)))) * ((1 - τ ^ 2) * h * c₁) ≤
      discretizedRadius P₀_max B₀ B₁ B₂ ε₁ M (μ / 3) (1 / 2 : ℝ) h := by
  set scale : ℝ := (1 - τ ^ 2) * h * c₁
  set R_inner : ℝ :=
    min (μ / (6 * c_h)) (min ((1 - δ) / (8 * C_B2 * c_h)) ((1 - δ) / (32 * C_B1)))
  set R_coef : ℝ := min (1 / c_h) ((1 + 2 * P₀_unif)⁻¹ * R_inner)
  have hscale_pos : 0 < scale := mul_pos (mul_pos h1τ hh_pos) hc₁_pos
  have hscale_le_ch : scale ≤ c_h :=
    (show scale = (1 - τ ^ 2) * (h * c₁) by dsimp only [scale]; ring).trans_le
      ((mul_le_mul h1τ_le hh_le (mul_pos hh_pos hc₁_pos).le zero_le_one).trans_eq (one_mul c_h))
  have hR_inner_pos : 0 < R_inner := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hR_term1 : (μ / (6 * c_h)) * scale ≤ (μ / 3) / B₀ := calc
    (μ / (6 * c_h)) * scale ≤ (μ / (6 * c_h)) * c_h :=
        mul_le_mul_of_nonneg_left hscale_le_ch (by positivity)
    _ = (μ / 3) / 2 := by field_simp [hch_pos.ne']; ring
    _ ≤ (μ / 3) / B₀ :=
        div_le_div_of_nonneg_left (div_nonneg hμ_pos.le (by norm_num)) hB₀_pos hB₀_le
  have hR_term2 : ((1 - δ) / (8 * C_B2 * c_h)) * scale ≤ (1 / 2 : ℝ) * M / (2 * B₂) := by
    have hnum_eq : (1 / 2 : ℝ) * M = (1 - δ) / 4 * (1 - τ ^ 2) * c₁ ^ 2 := by rw [hM_eq]; ring
    calc ((1 - δ) / (8 * C_B2 * c_h)) * scale
        = ((1 - δ) / (8 * C_B2 * c_h)) * ((1 - τ ^ 2) * (h * c₁)) := by dsimp only [scale]; ring
      _ ≤ ((1 - δ) / (8 * C_B2 * c_h)) * ((1 - τ ^ 2) * c_h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_le h1τ.le) (by positivity)
      _ = ((1 - δ) / 4 * (1 - τ ^ 2) * c₁ ^ 2) / (2 * (C_B2 * c₁ ^ 2)) := by
          field_simp [hch_pos.ne', hCB2_pos.ne', hc₁_pos.ne']; ring
      _ ≤ ((1 - δ) / 4 * (1 - τ ^ 2) * c₁ ^ 2) / (2 * B₂) := div_le_div_of_nonneg_left
          (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hB₂_le zero_le_two)
      _ = (1 / 2 : ℝ) * M / (2 * B₂) := by rw [← hnum_eq]
  have hR_term3 : ((1 - δ) / (32 * C_B1)) * scale ≤
      (M * (1 - 1 / 2 : ℝ) * (h / 2) - ε₁) / (2 * B₁) := by
    have hM_term : M * (1 - 1 / 2 : ℝ) * (h / 2) =
        ((1 - δ) / 8) * (1 - τ ^ 2) * c₁ ^ 2 * h := by rw [hM_eq]; ring
    have hε₁_le : ε₁ ≤ ((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h := calc
      ε₁ = (4 / τ ^ 2) * (1 - τ ^ 2) * c₁ ^ 2 * T_req := hε₁_eq
      _ ≤ (4 / τ ^ 2) * (1 - τ ^ 2) * c₁ ^ 2 * ((τ ^ 2 * (1 - δ) / 64) * h) :=
          mul_le_mul_of_nonneg_left hTreq_grad (by positivity)
      _ = ((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h := by field_simp [hτ_pos.ne']; ring
    have hdiff_lb : ((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h ≤
        M * (1 - 1 / 2 : ℝ) * (h / 2) - ε₁ := by
      rw [hM_term]
      exact (show ((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h = ((1 - δ) / 8) * (1 - τ ^ 2) *
          c₁ ^ 2 * h - ((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h by ring).trans_le
        (sub_le_sub_left hε₁_le _)
    calc ((1 - δ) / (32 * C_B1)) * scale
        = (((1 - δ) / 16) * (1 - τ ^ 2) * c₁ ^ 2 * h) / (2 * (C_B1 * c₁)) := by
          dsimp only [scale]; field_simp [hCB1_pos.ne', hc₁_pos.ne']; ring
      _ ≤ (M * (1 - 1 / 2 : ℝ) * (h / 2) - ε₁) / (2 * (C_B1 * c₁)) :=
          div_le_div_of_nonneg_right hdiff_lb (by positivity)
      _ ≤ (M * (1 - 1 / 2 : ℝ) * (h / 2) - ε₁) / (2 * B₁) := div_le_div_of_nonneg_left
          (le_trans (by positivity) hdiff_lb) (by positivity)
          (mul_le_mul_of_nonneg_left hB₁_le zero_le_two)
  have hR_inner_le : R_inner * scale ≤
      min ((μ / 3) / B₀) (min ((1 / 2 : ℝ) * M / (2 * B₂))
        ((M * (1 - 1 / 2 : ℝ) * (h / 2) - ε₁) / (2 * B₁))) :=
    le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hscale_pos.le).trans hR_term1)
      (le_min ((mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        hscale_pos.le).trans hR_term2) ((mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) hscale_pos.le).trans hR_term3))
  rw [discretizedRadius_def]
  have hinv_le : (1 + 2 * P₀_unif)⁻¹ ≤ (1 + 2 * P₀_max)⁻¹ :=
    inv_anti₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two hP₀_max_nn))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP₀_le zero_le_two))
  refine le_min ((mul_le_mul (min_le_left _ _) hscale_le_ch hscale_pos.le
      (div_nonneg zero_le_one hch_pos.le)).trans_eq (one_div_mul_cancel hch_pos.ne')) ?_
  exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hscale_pos.le).trans_eq (by ring)).trans
    (mul_le_mul hinv_le hR_inner_le (mul_nonneg hR_inner_pos.le hscale_pos.le)
      (inv_nonneg.mpr (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg zero_le_two hP₀_max_nn)).le))

end Theorem3UniformHelpers

section Theorem3Main

universe u v

/-- Uniform-constant form of **Theorem 3** (`thm_G`, `sections/trans-inv-kernels.tex`): yields
shift-, grid-, and `τ`-uniform constants `c_t > 0`, `0 < c_lam_lo < c_lam_hi`, `C ≥ 0` giving
`StableSupportRecoveryAt` for off-grid shifts `|t_i| ≤ c_t h (1 - τ²)` and
`λ ∈ [c_lam_lo (1 - τ²) h √|κ''(0)|, c_lam_hi (1 - τ²) h √|κ''(0)|]`. -/
theorem thm_G_uniform {τ_lo δ μ m₂ m₃ γ_max c_h m_min A_max : ℝ}
    (hτ_lo_pos : 0 < τ_lo) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hμ_pos : 0 < μ) (hμ_lt : μ < 1) (hm₂_nn : 0 ≤ m₂)
    (hγmax_pos : 0 < γ_max) (hch_pos : 0 < c_h) (hm_min : 0 < m_min) (hA_max : 0 ≤ A_max) :
    ∃ c_t > 0, ∃ c_lam_lo > 0, ∃ c_lam_hi > 0, ∃ C ≥ 0, c_lam_lo < c_lam_hi ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {φ : ℝ → H} {κ : ℝ → ℝ},
        IsTranslationInvariantKernel φ κ → ContDiff ℝ 3 φ → ContDiff ℝ 4 κ →
        (∀ x, κ (-x) = κ x) → κ 0 = 1 → iteratedDeriv 2 κ 0 < 0 →
        ∀ {τ Δmin δmin B r h : ℝ},
          τ_lo ≤ τ → iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ≤ τ ^ 2 → τ < 1 → 0 ≤ B →
          (∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B) →
          (∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ m₂ * |iteratedDeriv 2 κ 0|) →
          (∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤
            m₃ * |iteratedDeriv 2 κ 0| * Real.sqrt |iteratedDeriv 2 κ 0|) →
          0 < r → r ≤ Δmin / 2 → 0 < h → h * Real.sqrt |iteratedDeriv 2 κ 0| ≤ c_h →
          IsKernelDecayBound κ Δmin δmin → δmin ≤ thmGDeltaThreshold τ δ μ B →
          ∀ {ι : Type v} [Fintype ι] {I : Finset ι} {xGrid a : ι → ℝ},
            (∀ i ∈ I, m_min ≤ |a i|) → (∑ i ∈ I, |a i| ≤ A_max) → (∀ i ∉ I, a i = 0) →
            (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|) →
            (∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|) →
            (∀ γ : ℝ, |γ| ≤ γ_max * (1 - τ ^ 2) → ∀ x ∈ Set.Icc (-r) r,
              iteratedDeriv 2 (kernelK0 κ τ) x - 2 * γ * iteratedDeriv 2 (kernelK1 κ τ) x ≤
                (1 - δ) * iteratedDeriv 2 (kernelK0 κ τ) 0 ∧
              iteratedDeriv 2 (kernelK2 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK2 κ τ) 0) →
            (∀ γ : ℝ, |γ| ≤ γ_max * (1 - τ ^ 2) → ∀ x : ℝ, r ≤ |x| →
              |kernelK0 κ τ x - 2 * γ * kernelK1 κ τ x| ≤ 1 - μ ∧ |kernelK2 κ τ x| ≤ 1 - μ) →
            ∀ t : ι → ℝ, (∀ i ∈ I, |t i| ≤ c_t * h * (1 - τ ^ 2)) → ∀ lam : ℝ,
              c_lam_lo * (1 - τ ^ 2) * h * Real.sqrt |iteratedDeriv 2 κ 0| ≤ lam →
              lam ≤ c_lam_hi * (1 - τ ^ 2) * h * Real.sqrt |iteratedDeriv 2 κ 0| →
              StableSupportRecoveryAt φ xGrid τ (∑ i ∈ I, a i • φ (xGrid i + t i)) I a
                (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ) lam C := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt
  let α_min : ℝ := τ_lo / Real.sqrt 2
  have hα_pos : 0 < α_min := div_pos hτ_lo_pos (Real.sqrt_pos.mpr two_pos)
  let G_max : ℝ := Real.sqrt (3 / 2)
  have hG_pos : 0 < G_max := Real.sqrt_pos.mpr (by norm_num)
  let C_unif : ℝ := (α_min ^ 2)⁻¹ * (Real.sqrt (A_max / m_min) + G_max) + 1
  have hC_unif_pos : 0 < C_unif := by positivity
  let r_bar : ℝ := min (m_min / 2) ((m_min / 2) / (4 * C_unif))
  have hr_bar_pos : 0 < r_bar :=
    lt_min (half_pos hm_min) (div_pos (half_pos hm_min) (mul_pos (by norm_num) hC_unif_pos))
  let cBar_unif : ℝ := 4 * C_unif * α_min⁻¹ / m_min
  have hcBar_unif_pos : 0 < cBar_unif := by positivity
  let C_B1 : ℝ := Real.sqrt 2 * Real.sqrt (1 + m₂ ^ 2)
  have hCB1_pos : 0 < C_B1 :=
    mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr (by positivity))
  let C_B2 : ℝ := Real.sqrt 2 * Real.sqrt (m₂ ^ 2 + m₃ ^ 2) + (1 + m₂ ^ 2) + 1
  have hCB2_pos : 0 < C_B2 := by positivity
  let P₀_unif : ℝ := G_max * (α_min ^ 2)⁻¹ * Real.sqrt (A_max / m_min)
  have hP₀_unif_nn : 0 ≤ P₀_unif := by positivity
  let R_inner : ℝ :=
    min (μ / (6 * c_h)) (min ((1 - δ) / (8 * C_B2 * c_h)) ((1 - δ) / (32 * C_B1)))
  have hR_inner_pos : 0 < R_inner := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let R_coef : ℝ := min (1 / c_h) ((1 + 2 * P₀_unif)⁻¹ * R_inner)
  have hR_coef_pos : 0 < R_coef := lt_min (by positivity) (by positivity)
  let c_lam_hi : ℝ := min (r_bar / (2 * c_h)) (R_coef / (4 * (cBar_unif + 1)))
  have hc_lam_hi_pos : 0 < c_lam_hi := lt_min (by positivity) (by positivity)
  let c_lam_lo : ℝ := c_lam_hi / 2
  have hc_lam_lo_pos : 0 < c_lam_lo := half_pos hc_lam_hi_pos
  let d_w : ℝ := (m₂ * A_max + 1) / 2
  have hd_w_pos : 0 < d_w := by positivity
  let c_t : ℝ := min (τ_lo ^ 2 * (1 - δ) / 64) (min (τ_lo / c_h)
    (min (γ_max * τ_lo ^ 2 / c_h) (Real.sqrt ((c_lam_lo * min (1 / c_h) (R_coef / 4)) / d_w))))
  have hc_t_pos : 0 < c_t := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (Real.sqrt_pos.mpr (div_pos (mul_pos hc_lam_lo_pos (lt_min (by positivity) (by positivity)))
      hd_w_pos))))
  refine ⟨c_t, hc_t_pos, c_lam_lo, hc_lam_lo_pos, c_lam_hi, hc_lam_hi_pos, 4 * C_unif,
    by positivity, half_lt_self hc_lam_hi_pos, ?_⟩
  intro H _ _ _ φ κ hφ hφ3 hκ4 heven hκ0 hκ2neg τ Δmin δmin B r h hτ_lo hτ_curv hτ_hi
    hB_nonneg hB hM₂ hM₃ hr_pos hr_le hh_pos hh_le hdec hδmin_le ι _ I xGrid a ha_min ha_sum
    ha_zero hsep hgrid hK_near hK_far t ht lam hlam_lo hlam_hi
  classical
  set Γ := discretizedGamma (srAtoms φ τ) xGrid
  let c₁ : ℝ := Real.sqrt |iteratedDeriv 2 κ 0|
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by decide)
  have hκ2c : ContDiff ℝ 2 κ := hκ4.of_le (by decide)
  have hc2_pos : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr hκ2neg.ne
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr hc2_pos
  have hc₁_sq : c₁ ^ 2 = |iteratedDeriv 2 κ 0| := Real.sq_sqrt hc2_pos.le
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτ_lo_pos hτ_lo
  have h1τ : 0 < 1 - τ ^ 2 := sub_pos.mpr (pow_lt_one₀ hτ_pos.le hτ_hi (by decide))
  have h1τ_le : 1 - τ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg τ)
  have hΔ_nn : 0 ≤ Δmin :=
    (mul_nonneg (hr_pos.le.trans hr_le) zero_le_two).trans_eq (div_mul_cancel₀ Δmin two_ne_zero)
  have hδ_q : δmin ≤ 1 / 4 :=
    le_trans (thmGDeltaThreshold_def τ δ μ B ▸ hδmin_le) (min_le_left _ _)
  have ha_ne : ∀ i ∈ I, a i ≠ 0 := fun i hi ↦ abs_pos.mp (lt_of_lt_of_le hm_min (ha_min i hi))
  have hcard_le : (I.card : ℝ) ≤ A_max / m_min := by
    rw [le_div_iff₀ hm_min]
    calc (I.card : ℝ) * m_min = ∑ _i ∈ I, m_min := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, |a i| := Finset.sum_le_sum fun i hi ↦ ha_min i hi
      _ ≤ A_max := ha_sum
  have hsqrt_card : Real.sqrt (I.card : ℝ) ≤ Real.sqrt (A_max / m_min) :=
    Real.sqrt_le_sqrt hcard_le
  obtain ⟨hbij, hcoerc, hOp_norm, _, hMP_op, hMP_gram⟩ :=
    srAtoms_gram_operator_bounds hφ hφ2 hκ2c heven hκ0 hκ2neg hτ_lo_pos hτ_lo hτ_hi
      hΔ_nn hdec hδ_q hsep
  have hC_ge :
      (α_min ^ 2)⁻¹ * (Real.sqrt (I.card : ℝ) + ‖(groupOpRestrict Γ I).adjoint‖) + 1 ≤
        C_unif := by dsimp only [C_unif]; gcongr
  let d₁ : ℝ := c₁ ^ 2 + (τ * c₁⁻¹ * (m₂ * |iteratedDeriv 2 κ 0|)) ^ 2
  let d₂ : ℝ :=
    (m₂ * |iteratedDeriv 2 κ 0|) ^ 2 + (τ * c₁⁻¹ * (m₃ * |iteratedDeriv 2 κ 0| * c₁)) ^ 2
  let B₀ : ℝ := 1 + τ ^ 2
  let B₁ : ℝ := Real.sqrt B₀ * Real.sqrt d₁
  let B₂ : ℝ := Real.sqrt B₀ * Real.sqrt d₂ + d₁
  obtain ⟨hsr_cd, hB₀_pos, hB₁_pos, hB₂_pos, hB₀, hB₁, hB₂, hB₀_le, hB₁_le, hB₂_le⟩ :=
    srAtoms_operator_bounds_explicit hφ hφ3 hκ4 hκ0 hκ2neg hτ_pos hτ_hi hM₂ hM₃
      (by rw [Real.sq_sqrt hc2_pos.le]) (by rw [Real.sq_sqrt hc2_pos.le])
  let scale : ℝ := (1 - τ ^ 2) * h * c₁
  have hscale_pos : 0 < scale := mul_pos (mul_pos h1τ hh_pos) hc₁_pos
  have hscale_le_ch : scale ≤ c_h :=
    (show scale = (1 - τ ^ 2) * (h * c₁) by dsimp only [scale]; ring).trans_le
      ((mul_le_mul h1τ_le hh_le (mul_pos hh_pos hc₁_pos).le zero_le_one).trans_eq (one_mul c_h))
  let T_req : ℝ := c_t * h * (1 - τ ^ 2)
  have hT_req_pos : 0 < T_req := mul_pos (mul_pos hc_t_pos hh_pos) h1τ
  have hc₁T_eq : c₁ * T_req = c_t * scale := by dsimp only [T_req, scale]; ring
  have hTreq_half : T_req ≤ τ / c₁ := by
    rw [le_div_iff₀ hc₁_pos, mul_comm, hc₁T_eq]
    calc c_t * scale ≤ (τ_lo / c_h) * c_h := mul_le_mul
          ((min_le_right _ _).trans (min_le_left _ _)) hscale_le_ch hscale_pos.le
          (div_nonneg hτ_lo_pos.le hch_pos.le)
      _ = τ_lo := div_mul_cancel₀ τ_lo hch_pos.ne'
      _ ≤ τ := hτ_lo
  have hTreq_grad : T_req ≤ (τ ^ 2 * (1 - δ) / 64) * h := by
    have h1 : c_t * (1 - τ ^ 2) ≤ τ ^ 2 * (1 - δ) / 64 :=
      ((mul_le_mul (min_le_left _ _) h1τ_le h1τ.le
        (div_nonneg (mul_nonneg (sq_nonneg _) h1δ.le) (by norm_num))).trans_eq (mul_one _)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hτ_lo_pos.le hτ_lo 2) h1δ.le) (by norm_num))
    exact (show T_req = c_t * (1 - τ ^ 2) * h by dsimp only [T_req]; ring).trans_le
      (mul_le_mul_of_nonneg_right h1 hh_pos.le)
  have hgam_le : c₁ * T_req / τ ^ 2 ≤ γ_max * (1 - τ ^ 2) := by
    have hτ_sq : τ_lo ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hτ_lo_pos.le hτ_lo 2
    have hc1T_le : c₁ * T_req ≤ γ_max * τ ^ 2 * (1 - τ ^ 2) := calc
      c₁ * T_req = (c_t * (h * c₁)) * (1 - τ ^ 2) := by dsimp only [T_req]; ring
      _ ≤ ((γ_max * τ_lo ^ 2 / c_h) * c_h) * (1 - τ ^ 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            hh_le (mul_pos hh_pos hc₁_pos).le
            (div_nonneg (mul_nonneg hγmax_pos.le (sq_nonneg _)) hch_pos.le)) h1τ.le
      _ = γ_max * τ_lo ^ 2 * (1 - τ ^ 2) := by rw [div_mul_cancel₀ _ hch_pos.ne']
      _ ≤ γ_max * τ ^ 2 * (1 - τ ^ 2) := by gcongr
    rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]
    exact hc1T_le.trans_eq (by ring)
  have hK_near_t : ∀ i ∈ I,
      let b_i := c₁ * a i * t i / τ; let n_i := Real.sqrt (a i ^ 2 + b_i ^ 2);
      let sa_i := a i / n_i; let sb_i := b_i / n_i; ∀ x ∈ Set.Icc (-r) r,
        iteratedDeriv 2 (kernelK0 κ τ) x - (2 * sb_i / (τ * sa_i)) *
          iteratedDeriv 2 (kernelK1 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK0 κ τ) 0 ∧
        iteratedDeriv 2 (kernelK2 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK2 κ τ) 0 := by
    intro i hi; dsimp only
    obtain ⟨h2eq, hγ_le⟩ := srSign_two_ratio_bound hc₁_pos hτ_pos (ha_ne i hi)
      ((ht i hi).trans hTreq_half) (ht i hi)
    exact fun x hx ↦ by rw [h2eq]; exact hK_near (c₁ * t i / τ ^ 2) (hγ_le.trans hgam_le) x hx
  have hK_far_t : ∀ i ∈ I,
      let b_i := c₁ * a i * t i / τ; let n_i := Real.sqrt (a i ^ 2 + b_i ^ 2);
      let sa_i := a i / n_i; let sb_i := b_i / n_i; ∀ x : ℝ, r ≤ |x| →
        |kernelK0 κ τ x - (2 * sb_i / (τ * sa_i)) * kernelK1 κ τ x| ≤ 1 - μ ∧
        |kernelK2 κ τ x| ≤ 1 - μ := by
    intro i hi; dsimp only
    obtain ⟨h2eq, hγ_le⟩ := srSign_two_ratio_bound hc₁_pos hτ_pos (ha_ne i hi)
      ((ht i hi).trans hTreq_half) (ht i hi)
    exact fun x hx ↦ by rw [h2eq]; exact hK_far (c₁ * t i / τ ^ 2) (hγ_le.trans hgam_le) x hx
  obtain ⟨_, hSupp, hN, hIC, hf₀_deriv, hf₀_hess, hf₀_far, hM_pos, hε₁_nn, hgrad_max⟩ :=
    thm_G_certificate hφ hφ3 hκ4 heven hκ0 hκ2neg hτ_pos hτ_curv hτ_hi
      hB_nonneg hB hM₂ hM₃ hr_pos hr_le hδ_pos hδ_lt hμ_pos hμ_lt hh_pos hdec hδmin_le
      ha_ne ha_zero hsep hgrid hT_req_pos.le hTreq_half hTreq_grad ht hK_near_t hK_far_t
  let M : ℝ := ((1 - δ) / 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0|
  let ε₁ : ℝ := (4 / τ ^ 2) * (1 - τ ^ 2) * |iteratedDeriv 2 κ 0| * T_req
  let cBar_local : ℝ := 4 * C_unif *
    ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ / m_min
  let P₀_max : ℝ := ‖groupOpRestrict Γ I‖ *
    ‖(gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)‖ * Real.sqrt (I.card : ℝ)
  let R_local : ℝ := discretizedRadius P₀_max B₀ B₁ B₂ ε₁ M (μ / 3) (1 / 2 : ℝ) h
  have hcBar_le : cBar_local ≤ cBar_unif := by
    dsimp only [cBar_local, cBar_unif]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMP_op (mul_nonneg (by norm_num) hC_unif_pos.le)) hm_min.le
  have hP₀_le : P₀_max ≤ P₀_unif := by
    dsimp only [P₀_max, P₀_unif]
    exact mul_le_mul (mul_le_mul hOp_norm hMP_gram (norm_nonneg _) hG_pos.le)
      hsqrt_card (Real.sqrt_nonneg _) (mul_nonneg hG_pos.le (inv_nonneg.mpr (sq_nonneg α_min)))
  have hP₀_max_nn : 0 ≤ P₀_max := by
    dsimp only [P₀_max]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hR_ge : R_coef * scale ≤ R_local := by
    dsimp only [R_local, R_coef, R_inner, scale]
    exact thmG_uniform_R_lower (C_B1 := C_B1) (C_B2 := C_B2) (B₀ := B₀) (B₁ := B₁) (B₂ := B₂)
      (M := M) (ε₁ := ε₁) (P₀_unif := P₀_unif) (P₀_max := P₀_max) h1δ hμ_pos hch_pos hτ_pos h1τ
      h1τ_le hc₁_pos hh_pos hCB1_pos hCB2_pos hB₀_pos hB₁_pos hB₂_pos hP₀_max_nn hP₀_le
      hB₀_le hB₁_le hB₂_le (by dsimp only [M]; rw [hc₁_sq]) (by dsimp only [ε₁]; rw [hc₁_sq])
      hTreq_grad hh_le
  have hlam_lo' : c_lam_lo * scale ≤ lam := by
    rw [show c_lam_lo * scale = c_lam_lo * (1 - τ ^ 2) * h * c₁ by dsimp only [scale]; ring]
    exact hlam_lo
  have hlam_hi' : lam ≤ c_lam_hi * scale := by
    rw [show c_lam_hi * scale = c_lam_hi * (1 - τ ^ 2) * h * c₁ by dsimp only [scale]; ring]
    exact hlam_hi
  have hlam_pos : 0 < lam := lt_of_lt_of_le (mul_pos hc_lam_lo_pos hscale_pos) hlam_lo'
  have hlam_lt_rbar : lam < r_bar :=
    lt_of_le_of_lt ((hlam_hi'.trans (mul_le_mul (min_le_left _ _) hscale_le_ch hscale_pos.le
      (div_nonneg hr_bar_pos.le (mul_pos two_pos hch_pos).le))).trans_eq
      (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hch_pos.ne'])) (half_lt_self hr_bar_pos)
  have hmin_nn : 0 ≤ min (1 / c_h) (R_coef / 4) :=
    le_min (div_nonneg zero_le_one hch_pos.le) (div_nonneg hR_coef_pos.le (by norm_num))
  have hw_le_sq : ‖srTaylorRemainder φ I xGrid a t‖ ≤
      c_lam_lo * min (1 / c_h) (R_coef / 4) * scale ^ 2 := by
    have hm2_le : m₂ * (∑ i ∈ I, |a i|) / 2 ≤ d_w := by
      dsimp only [d_w]; exact div_le_div_of_nonneg_right
        (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ha_sum hm₂_nn) zero_le_one) zero_le_two
    have hcoef_le : m₂ * |iteratedDeriv 2 κ 0| / 2 * (∑ i ∈ I, |a i|) ≤ d_w * c₁ ^ 2 :=
      (show m₂ * |iteratedDeriv 2 κ 0| / 2 * (∑ i ∈ I, |a i|) = (m₂ * (∑ i ∈ I, |a i|) / 2) *
        c₁ ^ 2 by rw [← hc₁_sq]; ring).trans_le (mul_le_mul_of_nonneg_right hm2_le (sq_nonneg c₁))
    have hct_sq : c_t ^ 2 ≤ (c_lam_lo * min (1 / c_h) (R_coef / 4)) / d_w := by
      have hsq := pow_le_pow_left₀ hc_t_pos.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) 2
      rwa [Real.sq_sqrt (div_nonneg (mul_nonneg hc_lam_lo_pos.le hmin_nn) hd_w_pos.le)] at hsq
    calc ‖srTaylorRemainder φ I xGrid a t‖
        ≤ (m₂ * |iteratedDeriv 2 κ 0| / 2) * (∑ i ∈ I, |a i|) * T_req ^ 2 :=
          norm_srTaylorRemainder_le_of_abs_le hφ2 hM₂ I xGrid a t ht
      _ ≤ (d_w * c₁ ^ 2) * T_req ^ 2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg T_req)
      _ = d_w * (c_t ^ 2 * scale ^ 2) := by
          rw [show (d_w * c₁ ^ 2) * T_req ^ 2 = d_w * (c₁ * T_req) ^ 2 by ring, hc₁T_eq, mul_pow]
      _ ≤ d_w * (((c_lam_lo * min (1 / c_h) (R_coef / 4)) / d_w) * scale ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hct_sq (sq_nonneg scale))
            hd_w_pos.le
      _ = c_lam_lo * min (1 / c_h) (R_coef / 4) * scale ^ 2 := by
          rw [← mul_assoc, mul_div_cancel₀ _ hd_w_pos.ne']
  have hw_le_lam : ‖srTaylorRemainder φ I xGrid a t‖ ≤ lam := by
    calc
      ‖srTaylorRemainder φ I xGrid a t‖
          ≤ c_lam_lo * min (1 / c_h) (R_coef / 4) * scale ^ 2 := hw_le_sq
      _ = c_lam_lo * (min (1 / c_h) (R_coef / 4) * scale) * scale := by ring
      _ ≤ c_lam_lo * ((1 / c_h) * c_h) * scale := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) hscale_le_ch hscale_pos.le
            (div_nonneg zero_le_one hch_pos.le)) hc_lam_lo_pos.le) hscale_pos.le
      _ = c_lam_lo * scale := by rw [one_div_mul_cancel hch_pos.ne', mul_one]
      _ ≤ lam := hlam_lo'
  have hstab_ineq : ‖srTaylorRemainder φ I xGrid a t‖ / lam + cBar_local * lam < R_local := by
    have hdiv_le : ‖srTaylorRemainder φ I xGrid a t‖ / lam ≤ R_coef * scale / 4 := by
      rw [div_le_iff₀ hlam_pos]
      calc ‖srTaylorRemainder φ I xGrid a t‖
          ≤ c_lam_lo * min (1 / c_h) (R_coef / 4) * scale ^ 2 := hw_le_sq
        _ ≤ c_lam_lo * (R_coef / 4) * scale ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_lam_lo_pos.le) (sq_nonneg scale)
        _ = (R_coef * scale / 4) * (c_lam_lo * scale) := by ring
        _ ≤ (R_coef * scale / 4) * lam := mul_le_mul_of_nonneg_left hlam_lo'
            (div_nonneg (mul_nonneg hR_coef_pos.le hscale_pos.le) (by norm_num))
    have hc1_pos : 0 < cBar_unif + 1 := add_pos hcBar_unif_pos zero_lt_one
    have hcBar_lt : cBar_local * lam < R_coef * scale / 4 := by
      have h1 := mul_le_mul hcBar_le (hlam_hi'.trans (mul_le_mul_of_nonneg_right
        (min_le_right _ _) hscale_pos.le)) hlam_pos.le hcBar_unif_pos.le
      have h2 := mul_lt_mul_of_pos_right (lt_add_one cBar_unif)
        (mul_pos (div_pos hR_coef_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) hc1_pos))
          hscale_pos)
      exact lt_of_le_of_lt h1 (h2.trans_eq (by
        rw [← div_div, ← mul_assoc, mul_div_cancel₀ _ hc1_pos.ne', div_mul_eq_mul_div]))
    have hq_le : R_coef * scale / 4 + R_coef * scale / 4 ≤ R_coef * scale :=
      (show R_coef * scale / 4 + R_coef * scale / 4 = (1 / 2 : ℝ) * (R_coef * scale) by
        ring).trans_le ((mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        (mul_pos hR_coef_pos hscale_pos).le).trans_eq (one_mul _))
    exact (add_lt_add_of_le_of_lt hdiv_le hcBar_lt).trans_le (hq_le.trans hR_ge)
  exact thm_G_stableRecovery_at_shift (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) (M := M) (ε₁ := ε₁)
    (r_bar := r_bar) (cBar := cBar_local) (R_unif := R_local) hφ hφ2 hκ2c hκ2neg hτ_pos
    hB₀_pos hB₁_pos hB₂_pos hM_pos hμ_pos hε₁_nn hgrad_max hm_min hC_unif_pos ha_zero hgrid hsr_cd
    hB₀ hB₁ hB₂ (fun i ↦ ha_min i.1 i.2) (fun {zStar} hzStar z hz_ball ↦
      uniform_kktBall_bound_of_coercive Γ hbij hα_pos hcoerc hC_ge hm_min hzStar z hz_ball)
    hSupp hN hIC hf₀_deriv hf₀_hess hf₀_far rfl rfl rfl hlam_pos hlam_lt_rbar hw_le_lam
    hstab_ineq

/-- **Theorem 3** (`thm_G`, `sections/trans-inv-kernels.tex`): for a `C³` translation-invariant
feature map `φ` with `C⁴` even normalized kernel `κ`, there exist uniform shift-, grid-, and
`τ`-independent constants `c_t > 0`, `0 < c_lam_lo < c_lam_hi`, `C ≥ 0` giving
`StableSupportRecoveryAt` for `y = ∑_{i ∈ I} a_i φ(x_i + t_i)` with
`b_i = √|κ''(0)| a_i t_i / τ`. -/
theorem thm_G {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : ℝ → H} {κ : ℝ → ℝ} (hφ : IsTranslationInvariantKernel φ κ) (hφ3 : ContDiff ℝ 3 φ)
    (hκ4 : ContDiff ℝ 4 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {B M₂ M₃ r δ μ γ_max c_h m_min A_max : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ m : ℕ, m ≤ 4 → ∀ y : ℝ, |normKernel κ m y| ≤ B)
    (hM₂ : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ M₂) (hM₃ : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤ M₃)
    (hr_pos : 0 < r) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hμ_pos : 0 < μ) (hμ_lt : μ < 1)
    (hγmax_pos : 0 < γ_max) (hch_pos : 0 < c_h) (hm_min : 0 < m_min) (hA_max : 0 ≤ A_max) :
    ∃ c_t > 0, ∃ c_lam_lo > 0, ∃ c_lam_hi > 0, ∃ C ≥ 0, c_lam_lo < c_lam_hi ∧
      ∀ {ι : Type v} [Fintype ι] {τ Δmin δmin h : ℝ},
        0 < τ → iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ≤ τ ^ 2 → τ < 1 →
        r ≤ Δmin / 2 → 0 < h → h * Real.sqrt |iteratedDeriv 2 κ 0| ≤ c_h →
        IsKernelDecayBound κ Δmin δmin → δmin ≤ thmGDeltaThreshold τ δ μ B →
        ∀ {I : Finset ι} {xGrid a : ι → ℝ},
          (∀ i ∈ I, m_min ≤ |a i|) → (∑ i ∈ I, |a i| ≤ A_max) → (∀ i ∉ I, a i = 0) →
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|) →
          (∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|) →
          (∀ γ : ℝ, |γ| ≤ γ_max * (1 - τ ^ 2) → ∀ x ∈ Set.Icc (-r) r,
            iteratedDeriv 2 (kernelK0 κ τ) x - 2 * γ * iteratedDeriv 2 (kernelK1 κ τ) x ≤
              (1 - δ) * iteratedDeriv 2 (kernelK0 κ τ) 0 ∧
            iteratedDeriv 2 (kernelK2 κ τ) x ≤ (1 - δ) * iteratedDeriv 2 (kernelK2 κ τ) 0) →
          (∀ γ : ℝ, |γ| ≤ γ_max * (1 - τ ^ 2) → ∀ x : ℝ, r ≤ |x| →
            |kernelK0 κ τ x - 2 * γ * kernelK1 κ τ x| ≤ 1 - μ ∧ |kernelK2 κ τ x| ≤ 1 - μ) →
          ∀ t : ι → ℝ, (∀ i ∈ I, |t i| ≤ c_t * h * (1 - τ ^ 2)) → ∀ lam : ℝ,
            c_lam_lo * (1 - τ ^ 2) * h * Real.sqrt |iteratedDeriv 2 κ 0| ≤ lam →
            lam ≤ c_lam_hi * (1 - τ ^ 2) * h * Real.sqrt |iteratedDeriv 2 κ 0| →
            StableSupportRecoveryAt φ xGrid τ (∑ i ∈ I, a i • φ (xGrid i + t i)) I a
              (fun i ↦ Real.sqrt |iteratedDeriv 2 κ 0| * a i * t i / τ) lam C := by
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by decide)
  have hc2_pos : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr hκ2neg.ne
  have hc1_pos : 0 < Real.sqrt |iteratedDeriv 2 κ 0| := Real.sqrt_pos.mpr hc2_pos
  let τ_lo : ℝ := Real.sqrt (iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0)
  have hτ_lo_pos : 0 < τ_lo := Real.sqrt_pos.mpr
    (div_pos (sq_pos_of_neg hκ2neg) (iteratedDeriv_four_pos_of_ti' hφ hφ2 hκ4 hκ0 hκ2neg))
  let m₂ : ℝ := M₂ / |iteratedDeriv 2 κ 0|
  have hm₂_nn : 0 ≤ m₂ := div_nonneg (le_trans (norm_nonneg _) (hM₂ 0)) hc2_pos.le
  let m₃ : ℝ := M₃ / (|iteratedDeriv 2 κ 0| * Real.sqrt |iteratedDeriv 2 κ 0|)
  obtain ⟨c_t, hc_t, c_lam_lo, hc_lam_lo, c_lam_hi, hc_lam_hi, C, hC, hlo_lt_hi, hrec⟩ :=
    thm_G_uniform.{u, v} (m₃ := m₃) hτ_lo_pos hδ_pos hδ_lt hμ_pos hμ_lt hm₂_nn
      hγmax_pos hch_pos hm_min hA_max
  refine ⟨c_t, hc_t, c_lam_lo, hc_lam_lo, c_lam_hi, hc_lam_hi, C, hC, hlo_lt_hi, ?_⟩
  intro ι _ τ Δmin δmin h hτ_pos hτ_lo hτ_hi hr_le hh_pos hh_le hdec hδmin_le I xGrid a
    ha_min ha_sum ha_zero hsep hgrid hK_near hK_far t ht lam hlam_lo hlam_hi
  have hτ_lo' : τ_lo ≤ τ := (Real.sqrt_le_sqrt hτ_lo).trans_eq (Real.sqrt_sq hτ_pos.le)
  have hM₂' : ∀ x : ℝ, ‖iteratedDeriv 2 φ x‖ ≤ m₂ * |iteratedDeriv 2 κ 0| := fun x ↦ by
    dsimp only [m₂]; rw [div_mul_cancel₀ M₂ hc2_pos.ne']; exact hM₂ x
  have hM₃' : ∀ x : ℝ, ‖iteratedDeriv 3 φ x‖ ≤
      m₃ * |iteratedDeriv 2 κ 0| * Real.sqrt |iteratedDeriv 2 κ 0| := fun x ↦ by
    dsimp only [m₃]; rw [mul_assoc, div_mul_cancel₀ M₃ (mul_pos hc2_pos hc1_pos).ne']; exact hM₃ x
  exact hrec hφ hφ3 hκ4 heven hκ0 hκ2neg hτ_lo' hτ_lo hτ_hi hB_nonneg hB hM₂' hM₃'
    hr_pos hr_le hh_pos hh_le hdec hδmin_le ha_min ha_sum ha_zero hsep hgrid hK_near hK_far
    t ht lam hlam_lo hlam_hi

end Theorem3Main

end

end Papers.arxiv_2311_09928
