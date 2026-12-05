module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.InjectiveTensor
public import Papers.arxiv_2303_07348.WickAlgebra

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.UniformConvergence

/-!
# Nuclear Tensor Products and Generalized Stochastic Processes

Formalization of Subsection 0.2.2 (`Definition 1.2` and `\eqref{C^k proc}`) of Levajković,
Pilipović, Seleši, and Žigić, *Stochastic evolution equations with Wick-analytic nonlinearities*
(`arXiv:2303.07348`):

1. `BanachHidaDist X` (`HidaTestSpace →L[ℝ] X`) and nuclear topological tensor equivalences
   `hidaTensorEquivCLM` and `hidaTensorProjectiveEquivInjective`.
2. Chaos coefficient extraction `banachHidaDistCoeff`, reconstruction `banachHidaDistOfCoeff`,
   and extensionality `BanachHidaDist.ext_coeff`.
3. Generalized stochastic process spaces `InGenProcessC0`, `InGenProcessC0Union`, `InGenProcessC1`,
   `InGenProcessC1Union`, and strong-topology continuity `continuousOn_genProcess_of_inGenProcessC0`
   (`\eqref{C^k proc}`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 3. Nuclear tensor product and generalized stochastic processes (Definition 1.2) -/

section GeneralizedProcesses

/-- The space `X ⊗ (FS)' ≅ ℒ((FS), X)` of Banach-space-valued generalized random variables. -/
abbrev BanachHidaDist (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type _ :=
  HidaTestSpace →L[ℝ] X

/-- Topological isomorphism `(FS)' ⊗̂_π X ≃L[ℝ] ℒ((FS), X)` for any real Banach space `X`
(`main.tex:290-296`). -/
noncomputable def hidaTensorEquivCLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    LocallyConvex.CompletedProjectiveTensor ℝ HidaDistSpace X ≃L[ℝ] BanachHidaDist X :=
  let _ : IsNuclearSpace ℝ HidaTestSpace := isNuclearSpace_hidaTestSpace
  IsNuclearSpace.strongDualCompletedProjectiveTensorCLE

/-- Grothendieck nuclear `π = ε` topological isomorphism
`(FS)' ⊗̂_π X ≃L[ℝ] (FS)' ⊗̂_ε X` (`main.tex:290`). -/
noncomputable def hidaTensorProjectiveEquivInjective (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    LocallyConvex.CompletedProjectiveTensor ℝ HidaDistSpace X ≃L[ℝ]
      LocallyConvex.CompletedInjectiveTensorProduct ℝ HidaDistSpace X :=
  let _ : IsNuclearSpace ℝ HidaDistSpace := isNuclearSpace_hidaDistSpace
  IsNuclearSpace.completedProjectiveToInjectiveCLE

/-- Chaos coefficient `b_α = (α!)⁻¹ • F(H_α) ∈ X` of `F : BanachHidaDist X`. -/
noncomputable def banachHidaDistCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : BanachHidaDist X) (α : ℕ →₀ ℕ) : X :=
  ((miFact α : ℝ)⁻¹) • F (hidaBasisTest α)

theorem banachHidaDistCoeff_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    banachHidaDistCoeff (X := X) = fun F α ↦ ((miFact α : ℝ)⁻¹) • F (hidaBasisTest α) := (rfl)

theorem banachHidaDistCoeff_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    banachHidaDistCoeff F α = ((miFact α : ℝ)⁻¹) • F (hidaBasisTest α) := (rfl)

theorem banachHidaDist_apply_hidaBasisTest {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    F (hidaBasisTest α) = (miFact α : ℝ) • banachHidaDistCoeff F α := by
  rw [banachHidaDistCoeff_apply, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (miFact_ne_zero α)), one_smul]

@[simp]
theorem banachHidaDistCoeff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (α : ℕ →₀ ℕ) : banachHidaDistCoeff (0 : BanachHidaDist X) α = 0 := by
  simp [banachHidaDistCoeff_apply]

@[simp]
theorem banachHidaDistCoeff_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F G : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    banachHidaDistCoeff (F + G) α = banachHidaDistCoeff F α + banachHidaDistCoeff G α := by
  simp [banachHidaDistCoeff_apply, smul_add]

@[simp]
theorem banachHidaDistCoeff_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    banachHidaDistCoeff (-F) α = -banachHidaDistCoeff F α := by
  rw [banachHidaDistCoeff_apply, banachHidaDistCoeff_apply, neg_apply, smul_neg]

@[simp]
theorem banachHidaDistCoeff_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F G : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    banachHidaDistCoeff (F - G) α = banachHidaDistCoeff F α - banachHidaDistCoeff G α := by
  simp [banachHidaDistCoeff_apply, smul_sub]

@[simp]
theorem banachHidaDistCoeff_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (F : BanachHidaDist X) (α : ℕ →₀ ℕ) :
    banachHidaDistCoeff (c • F) α = c • banachHidaDistCoeff F α := by
  rw [banachHidaDistCoeff_apply, banachHidaDistCoeff_apply, smul_apply, smul_comm]

theorem hasSum_banachHidaDist_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : BanachHidaDist X) (f : HidaTestSpace) :
    HasSum (fun α : ℕ →₀ ℕ ↦ ((miFact α : ℝ) * f α) • banachHidaDistCoeff F α) (F f) := by
  have h := (KotheSeqSpace.hasSum_smul_single_one f).map F.toLinearMap.toAddMonoidHom F.continuous
  refine h.congr_fun fun α ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← congrFun hidaBasisTest_def α]
  change ((miFact α : ℝ) * f α) • banachHidaDistCoeff F α = F (f α • hidaBasisTest α)
  rw [map_smul, banachHidaDist_apply_hidaBasisTest, smul_smul, mul_comm]

theorem BanachHidaDist.ext_coeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F G : BanachHidaDist X}
    (h : ∀ α : ℕ →₀ ℕ, banachHidaDistCoeff F α = banachHidaDistCoeff G α) : F = G := by
  ext f
  have hF := hasSum_banachHidaDist_apply F f
  have hG := hasSum_banachHidaDist_apply G f
  simp_rw [h] at hF
  exact hF.unique hG

private lemma banach_pairing_summable_and_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {b : (ℕ →₀ ℕ) → X} {f : (ℕ →₀ ℕ) → ℝ} {r p : ℝ} (hr : 2 ≤ r)
    (hb : InBanachHidaDist r p b) (hf : InHidaTestHilbert r p f) :
    Summable (fun α : ℕ →₀ ℕ ↦ ‖((miFact α : ℝ) * f α) • b α‖) ∧
      ∑' α : ℕ →₀ ℕ, ‖((miFact α : ℝ) * f α) • b α‖ ≤
        banachHidaDistNorm r p b * hidaTestNorm r p f := by
  rw [inBanachHidaDist_iff] at hb
  rw [inHidaTestHilbert_iff] at hf
  let u : (ℕ →₀ ℕ) → ℝ := fun α ↦ ‖b α‖ * Real.sqrt (hidaDualWeight r p α)
  let v : (ℕ →₀ ℕ) → ℝ := fun α ↦ |f α| * Real.sqrt (hidaWeightSq r p α)
  have huv : ∀ α, ‖((miFact α : ℝ) * f α) • b α‖ = u α * v α := by
    intro α
    dsimp [u, v]
    have hprod : Real.sqrt (hidaDualWeight r p α) * Real.sqrt (hidaWeightSq r p α) =
        (miFact α : ℝ) := by
      rw [← Real.sqrt_mul (hidaDualWeight_nonneg hr α), hidaDualWeight_mul_hidaWeightSq hr α,
        Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (miFact α : ℝ) * |f α| * ‖b α‖
        = (Real.sqrt (hidaDualWeight r p α) * Real.sqrt (hidaWeightSq r p α)) * |f α| * ‖b α‖ := by
          rw [hprod]
      _ = ‖b α‖ * Real.sqrt (hidaDualWeight r p α) * (|f α| * Real.sqrt (hidaWeightSq r p α)) := by
          ring
  have hu2 : ∀ α, (u α) ^ 2 = ‖b α‖ ^ 2 * hidaDualWeight r p α := fun α ↦ by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr α)]
  have hv2 : ∀ α, (v α) ^ 2 = (f α) ^ 2 * hidaWeightSq r p α := fun α ↦ by
    dsimp [v]; rw [mul_pow, sq_abs, Real.sq_sqrt (hidaWeightSq_nonneg hr α)]
  have hnorm_sum : Summable (fun α ↦ ‖((miFact α : ℝ) * f α) • b α‖) := by
    refine ((hb.add hf).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_
    rw [huv α, ← hu2 α, ← hv2 α]
    nlinarith [sq_nonneg (u α - v α)]
  refine ⟨hnorm_sum, ?_⟩
  simp_rw [huv] at hnorm_sum ⊢
  refine hnorm_sum.tsum_le_of_sum_le fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hsu : ∑ α ∈ s, (u α) ^ 2 ≤ banachHidaDistNormSq r p b := by
    rw [banachHidaDistNormSq_apply]
    simp_rw [hu2]
    exact hb.sum_le_tsum s fun α _ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)
  have hsv : ∑ α ∈ s, (v α) ^ 2 ≤ hidaTestNormSq r p f := by
    rw [hidaTestNormSq_apply]
    simp_rw [hv2]
    exact hf.sum_le_tsum s fun α _ ↦ mul_nonneg (sq_nonneg _) (hidaWeightSq_nonneg hr α)
  have hnonneg_sum : 0 ≤ ∑ α ∈ s, u α * v α :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsq : (∑ α ∈ s, u α * v α) ^ 2 ≤
      (banachHidaDistNorm r p b * hidaTestNorm r p f) ^ 2 := by
    rw [mul_pow, banachHidaDistNorm_sq hr b, hidaTestNorm_sq hr f]
    exact hcs.trans (mul_le_mul hsu hsv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (banachHidaDistNormSq_nonneg hr b))
  rw [← Real.sqrt_sq hnonneg_sum,
    ← Real.sqrt_sq (mul_nonneg (banachHidaDistNorm_nonneg r p b) (hidaTestNorm_nonneg r p f))]
  exact Real.sqrt_le_sqrt hsq

/-- Reconstruct a Banach-valued Hida distribution `BanachHidaDist X` from a coefficient family
`b ∈ X ⊗ (FS)_{-r, -p}`. -/
noncomputable def banachHidaDistOfCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : (ℕ →₀ ℕ) → X) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InBanachHidaDist r p b) : BanachHidaDist X :=
  let L : HidaTestSpace →ₗ[ℝ] X :=
    { toFun := fun f ↦ ∑' α : ℕ →₀ ℕ, ((miFact α : ℝ) * f α) • b α
      map_add' := fun f g ↦ by
        have hf := (banach_pairing_summable_and_bound hr hb
          (inHidaTestHilbert_of_hidaTestSpace f hr hp)).1.of_norm
        have hg := (banach_pairing_summable_and_bound hr hb
          (inHidaTestHilbert_of_hidaTestSpace g hr hp)).1.of_norm
        simp_rw [KotheSeqSpace.coe_add, mul_add, add_smul]
        exact hf.tsum_add hg
      map_smul' := fun c f ↦ by
        simp only [KotheSeqSpace.coe_smul, smul_eq_mul, RingHom.id_apply]
        simp_rw [show ∀ α, ((miFact α : ℝ) * (c * f α)) • b α =
          c • (((miFact α : ℝ) * f α) • b α) by intro α; rw [← mul_assoc, mul_comm _ c,
            mul_assoc, mul_smul]]
        exact ((banach_pairing_summable_and_bound hr hb
          (inHidaTestHilbert_of_hidaTestSpace f hr hp)).1.of_norm).tsum_const_smul c }
  { toLinearMap := L
    cont := by
      let k : ℕ := max ⌈r⌉₊ ⌈p⌉₊
      have hrk : r ≤ ((k + 2 : ℕ) : ℝ) := by
        have : r ≤ (k : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_left ⌈r⌉₊ ⌈p⌉₊)
        push_cast; linarith
      have hpk : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast le_max_right ⌈r⌉₊ ⌈p⌉₊)
      refine (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2).continuous_of_isBounded
        (norm_withSeminorms ℝ X) L fun _ ↦
          ⟨{k}, ⟨banachHidaDistNorm r p b, banachHidaDistNorm_nonneg r p b⟩, ?_⟩
      intro f
      simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
      have hpair := banach_pairing_summable_and_bound hr hb
        (inHidaTestHilbert_of_hidaTestSpace f hr hp)
      have hbd := (norm_tsum_le_tsum_norm hpair.1).trans hpair.2
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (banachHidaDistNorm_nonneg r p b))
      rw [← hidaTestNorm_nat_eq_seminorm k f]
      exact hidaTestNorm_le_of_le hr hrk hpk
        (inHidaTestHilbert_of_hidaTestSpace f (by exact_mod_cast (by omega : 2 ≤ k + 2))
          (Nat.cast_nonneg k)) }

theorem banachHidaDistOfCoeff_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : (ℕ →₀ ℕ) → X) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InBanachHidaDist r p b) (f : HidaTestSpace) :
    banachHidaDistOfCoeff b hr hp hb f = ∑' α : ℕ →₀ ℕ, ((miFact α : ℝ) * f α) • b α := (rfl)

theorem norm_banachHidaDistOfCoeff_apply_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (b : (ℕ →₀ ℕ) → X) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InBanachHidaDist r p b) (f : HidaTestSpace) :
    ‖banachHidaDistOfCoeff b hr hp hb f‖ ≤ banachHidaDistNorm r p b * hidaTestNorm r p f := by
  have hpair := banach_pairing_summable_and_bound hr hb
    (inHidaTestHilbert_of_hidaTestSpace f hr hp)
  exact (norm_tsum_le_tsum_norm hpair.1).trans hpair.2

@[simp]
theorem banachHidaDistCoeff_ofCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : (ℕ →₀ ℕ) → X) {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb : InBanachHidaDist r p b) :
    banachHidaDistCoeff (banachHidaDistOfCoeff b hr hp hb) = b := by
  funext α
  rw [banachHidaDistCoeff_apply, banachHidaDistOfCoeff_apply, tsum_eq_single α]
  · rw [hidaBasisTest_apply_self, mul_one, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (miFact_ne_zero α)), one_smul]
  · intro β hβ; rw [hidaBasisTest_apply_ne hβ, mul_zero, zero_smul]

theorem banachHidaDistOfCoeff_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {b₁ b₂ : (ℕ →₀ ℕ) → X} {r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    (hb₁ : InBanachHidaDist r p b₁) (hb₂ : InBanachHidaDist r p b₂)
    (hb_sub : InBanachHidaDist r p (fun α ↦ b₁ α - b₂ α)) :
    banachHidaDistOfCoeff b₁ hr hp hb₁ - banachHidaDistOfCoeff b₂ hr hp hb₂ =
      banachHidaDistOfCoeff (fun α ↦ b₁ α - b₂ α) hr hp hb_sub := by
  apply BanachHidaDist.ext_coeff
  intro α
  rw [banachHidaDistCoeff_sub, banachHidaDistCoeff_ofCoeff, banachHidaDistCoeff_ofCoeff,
    banachHidaDistCoeff_ofCoeff]

/-- Uniform supremum norm `sup_{t ∈ [0, T]} ‖g t‖` on `[0, T]`. -/
noncomputable def supNormOn {X : Type*} [NormedAddCommGroup X] (T : ℝ) (g : ℝ → X) : ℝ :=
  sSup ((fun t ↦ ‖g t‖) '' Icc 0 T)

theorem supNormOn_def {X : Type*} [NormedAddCommGroup X] :
    supNormOn (X := X) = fun T g ↦ sSup ((fun t ↦ ‖g t‖) '' Icc 0 T) := (rfl)

theorem supNormOn_apply {X : Type*} [NormedAddCommGroup X] (T : ℝ) (g : ℝ → X) :
    supNormOn T g = sSup ((fun t ↦ ‖g t‖) '' Icc 0 T) := (rfl)

theorem supNormOn_nonneg {X : Type*} [NormedAddCommGroup X] (T : ℝ) (g : ℝ → X) :
    0 ≤ supNormOn T g :=
  Real.sSup_nonneg (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg (g t))

theorem norm_le_supNormOn_of_continuousOn {X : Type*} [NormedAddCommGroup X] {T : ℝ}
    {g : ℝ → X} (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖g t‖ ≤ supNormOn T g :=
  le_csSup (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove (mem_image_of_mem _ ht)

theorem supNormOn_le_of_forall {X : Type*} [NormedAddCommGroup X] {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → X} {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ C) :
    supNormOn T g ≤ C :=
  csSup_le (Nonempty.image _ (nonempty_Icc.mpr hT)) (by rintro _ ⟨t, ht, rfl⟩; exact hC t ht)

/-- Membership in `C([0, T], X) ⊗ (FS)_{-r, -p}` (Definition 1.2 for `k = 0`). -/
def InGenProcessC0 {X : Type*} [NormedAddCommGroup X] (T r p : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  (∀ α : ℕ →₀ ℕ, ContinuousOn (u α) (Icc 0 T)) ∧
    Summable fun α : ℕ →₀ ℕ ↦ supNormOn T (u α) ^ 2 * hidaDualWeight r p α

theorem inGenProcessC0_def {X : Type*} [NormedAddCommGroup X] :
    InGenProcessC0 (X := X) = fun T r p u ↦
      (∀ α : ℕ →₀ ℕ, ContinuousOn (u α) (Icc 0 T)) ∧
        Summable fun α : ℕ →₀ ℕ ↦ supNormOn T (u α) ^ 2 * hidaDualWeight r p α := (rfl)

theorem inGenProcessC0_iff {X : Type*} [NormedAddCommGroup X] {T r p : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    InGenProcessC0 T r p u ↔
      (∀ α : ℕ →₀ ℕ, ContinuousOn (u α) (Icc 0 T)) ∧
        Summable fun α : ℕ →₀ ℕ ↦ supNormOn T (u α) ^ 2 * hidaDualWeight r p α := Iff.rfl

/-- Membership in the inductive union
`C([0, T], X) ⊗ (FS)' = ⋃_{r ≥ 2, p ≥ 0} C([0, T], X) ⊗ (FS)_{-r, -p}` (`\eqref{C^k proc}`). -/
def InGenProcessC0Union {X : Type*} [NormedAddCommGroup X] (T : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC0 T r p u

@[simp]
theorem inGenProcessC0Union_iff {X : Type*} [NormedAddCommGroup X] {T : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    InGenProcessC0Union T u ↔ ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC0 T r p u := Iff.rfl

/-- Membership in `C^1([0, T], X) ⊗ (FS)_{-r, -p}` (Definition 1.2 for `k = 1`). -/
def InGenProcessC1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T r p : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  (∀ α : ℕ →₀ ℕ, ∃ u' : ℝ → X, ContinuousOn u' (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (u α) (u' t) (Icc 0 T) t) ∧
    Summable fun α : ℕ →₀ ℕ ↦
      (supNormOn T (u α) + supNormOn T (derivWithin (u α) (Icc 0 T))) ^ 2 *
        hidaDualWeight r p α

theorem inGenProcessC1_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    InGenProcessC1 (X := X) = fun T r p u ↦
      (∀ α : ℕ →₀ ℕ, ∃ u' : ℝ → X, ContinuousOn u' (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (u α) (u' t) (Icc 0 T) t) ∧
      Summable fun α : ℕ →₀ ℕ ↦
        (supNormOn T (u α) + supNormOn T (derivWithin (u α) (Icc 0 T))) ^ 2 *
          hidaDualWeight r p α := (rfl)

theorem inGenProcessC1_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T r p : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    InGenProcessC1 T r p u ↔
      (∀ α : ℕ →₀ ℕ, ∃ u' : ℝ → X, ContinuousOn u' (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (u α) (u' t) (Icc 0 T) t) ∧
      Summable fun α : ℕ →₀ ℕ ↦
        (supNormOn T (u α) + supNormOn T (derivWithin (u α) (Icc 0 T))) ^ 2 *
          hidaDualWeight r p α := Iff.rfl

/-- Membership in the inductive union
`C^1([0, T], X) ⊗ (FS)' = ⋃_{r ≥ 2, p ≥ 0} C^1([0, T], X) ⊗ (FS)_{-r, -p}`
(`\eqref{C^k proc}`). -/
def InGenProcessC1Union {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ)
    (u : (ℕ →₀ ℕ) → ℝ → X) : Prop :=
  ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC1 T r p u

@[simp]
theorem inGenProcessC1Union_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}
    {u : (ℕ →₀ ℕ) → ℝ → X} :
    InGenProcessC1Union T u ↔ ∃ r ≥ (2 : ℝ), ∃ p ≥ (0 : ℝ), InGenProcessC1 T r p u := Iff.rfl

theorem InGenProcessC0.mono_r {X : Type*} [NormedAddCommGroup X] {T r₁ r₂ p : ℝ}
    (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) {u : (ℕ →₀ ℕ) → ℝ → X} (hu : InGenProcessC0 T r₁ p u) :
    InGenProcessC0 T r₂ p u :=
  ⟨hu.1, hu.2.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg (hr₁.trans hr) α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr₁ hr le_rfl α) (sq_nonneg _)⟩

theorem InGenProcessC0.mono_p {X : Type*} [NormedAddCommGroup X] {T r p q : ℝ}
    (hr : 2 ≤ r) (hpq : p ≤ q) {u : (ℕ →₀ ℕ) → ℝ → X} (hu : InGenProcessC0 T r p u) :
    InGenProcessC0 T r q u :=
  ⟨hu.1, hu.2.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr le_rfl hpq α) (sq_nonneg _)⟩

theorem InGenProcessC0.inBanachHidaDist {X : Type*} [NormedAddCommGroup X] {T r p : ℝ}
    (hr : 2 ≤ r) {u : (ℕ →₀ ℕ) → ℝ → X} (hu : InGenProcessC0 T r p u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : InBanachHidaDist r p (fun α ↦ u α t) :=
  inBanachHidaDist_iff.mpr <|
    hu.2.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)) fun α ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_supNormOn_of_continuousOn (hu.1 α) ht) 2)
        (hidaDualWeight_nonneg hr α)

theorem InGenProcessC1.inGenProcessC0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T r p : ℝ} (hr : 2 ≤ r) {u : (ℕ →₀ ℕ) → ℝ → X} (hu : InGenProcessC1 T r p u) :
    InGenProcessC0 T r p u := by
  refine ⟨fun α ↦ ?_, ?_⟩
  · obtain ⟨u', _, hd⟩ := hu.1 α
    exact fun t ht ↦ (hd t ht).continuousWithinAt
  · refine hu.2.of_nonneg_of_le
      (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)) fun α ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hidaDualWeight_nonneg hr α)
    exact pow_le_pow_left₀ (supNormOn_nonneg T _)
      (le_add_of_nonneg_right (supNormOn_nonneg T _)) 2

/-- **Topological continuity realization (`\eqref{C^k proc}`)**: every generalized stochastic
process `u ∈ C([0, T], X) ⊗ (FS)_{-r, -p}` induces a strongly continuous curve
`[0, T] → BanachHidaDist X` (`HidaTestSpace →L[ℝ] X`). -/
theorem continuousOn_genProcess_of_inGenProcessC0 {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T r p : ℝ} (hr : 2 ≤ r) (hp : 0 ≤ p)
    {u : (ℕ →₀ ℕ) → ℝ → X} (hu : InGenProcessC0 T r p u) :
    ContinuousOn
      (fun t : ℝ ↦ if ht : t ∈ Icc 0 T then
        banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hu.inBanachHidaDist hr ht) else 0)
      (Icc 0 T) := by
  intro t₀ ht₀
  let g : ℝ → BanachHidaDist X := fun t ↦
    if ht : t ∈ Icc 0 T then
      banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hu.inBanachHidaDist hr ht)
    else 0
  change ContinuousWithinAt g (Icc 0 T) t₀
  rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
  rw [(ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := ℝ) (𝕜₂ := ℝ)
    (E := HidaTestSpace) (F := X)).tendsto_right_iff]
  rintro ⟨S, V⟩ ⟨hS, hV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let k : ℕ := max ⌈r⌉₊ ⌈p⌉₊
  have hrk : r ≤ ((k + 2 : ℕ) : ℝ) := by
    have : r ≤ (k : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast le_max_left ⌈r⌉₊ ⌈p⌉₊)
    push_cast; linarith
  have hpk : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast le_max_right ⌈r⌉₊ ⌈p⌉₊)
  obtain ⟨R, hR, hSR⟩ :=
    ((WithSeminorms.isVonNBounded_iff_seminorm_bounded
      (KotheSeqSpace.withSeminorms ℝ hidaMatrix 2)).mp hS) k
  let δ_sq : ℝ := (ε / (2 * R)) ^ 2
  have hδ_pos : 0 < δ_sq := by positivity
  let w : (ℕ →₀ ℕ) → ℝ := fun α ↦ 4 * (supNormOn T (u α) ^ 2 * hidaDualWeight r p α)
  have hw_sum : Summable w := hu.2.mul_left 4
  have hw_nonneg : ∀ α, 0 ≤ w α := fun α ↦
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α))
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hw_sum.hasSum (δ_sq / 2) (half_pos hδ_pos)
  have h_tail : ∀ B : Finset (ℕ →₀ ℕ), Disjoint B s₀ → ∑ α ∈ B, w α < δ_sq / 2 := by
    intro B hdisj
    have h1 := hs₀ s₀ Subset.rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hw_sum.sum_le_tsum s₀ fun α _ ↦ hw_nonneg α)), neg_sub] at h1
    have h2 : ∑ α ∈ s₀, w α + ∑ α ∈ B, w α ≤ ∑' i : ℕ →₀ ℕ, w i := by
      rw [← Finset.sum_union hdisj.symm]
      exact hw_sum.sum_le_tsum (s₀ ∪ B) fun α _ ↦ hw_nonneg α
    linarith [h1, h2]
  let η : ℝ := (δ_sq / 2) / ((s₀.card : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have h_fin_ev : ∀ᶠ t in nhdsWithin t₀ (Icc 0 T),
      ∀ α ∈ s₀, ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α < η := by
    rw [eventually_all_finset]
    intro α _
    have hcont : ContinuousWithinAt (fun t ↦ ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α)
        (Icc 0 T) t₀ :=
      (((hu.1 α t₀ ht₀).sub continuousWithinAt_const).norm.pow 2).mul continuousWithinAt_const
    have hz : ‖u α t₀ - u α t₀‖ ^ 2 * hidaDualWeight r p α = 0 := by simp
    exact hcont.tendsto (hz ▸ gt_mem_nhds hη_pos)
  filter_upwards [self_mem_nhdsWithin, h_fin_ev] with t ht hfin
  have h_term_le : ∀ α : ℕ →₀ ℕ,
      ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α ≤ w α := fun α ↦ by
    have htri : ‖u α t - u α t₀‖ ≤ 2 * supNormOn T (u α) :=
      (norm_sub_le _ _).trans (by
        linarith [norm_le_supNormOn_of_continuousOn (hu.1 α) ht,
          norm_le_supNormOn_of_continuousOn (hu.1 α) ht₀])
    dsimp [w]
    calc ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α
        ≤ (2 * supNormOn T (u α)) ^ 2 * hidaDualWeight r p α :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) htri 2) (hidaDualWeight_nonneg hr α)
      _ = 4 * (supNormOn T (u α) ^ 2 * hidaDualWeight r p α) := by ring
  have h_summ : Summable (fun α ↦ ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α) :=
    hw_sum.of_nonneg_of_le
      (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)) h_term_le
  have hg_diff : g t - g t₀ =
      banachHidaDistOfCoeff (fun α ↦ u α t - u α t₀) hr hp (inBanachHidaDist_iff.mpr h_summ) := by
    have hgt : g t = banachHidaDistOfCoeff (fun α ↦ u α t) hr hp (hu.inBanachHidaDist hr ht) :=
      dite_eq_left ht
    have hgt₀ : g t₀ = banachHidaDistOfCoeff (fun α ↦ u α t₀) hr hp (hu.inBanachHidaDist hr ht₀) :=
      dite_eq_left ht₀
    rw [hgt, hgt₀]
    exact banachHidaDistOfCoeff_sub hr hp _ _ _
  have hnorm_sq_le : banachHidaDistNormSq r p (fun α ↦ u α t - u α t₀) ≤ δ_sq := by
    rw [banachHidaDistNormSq_apply]
    refine h_summ.tsum_le_of_sum_le fun A ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ s₀)]
    have h_in : ∑ α ∈ A with α ∈ s₀, ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α ≤ δ_sq / 2 := by
      calc ∑ α ∈ A with α ∈ s₀, ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α
          ≤ ∑ α ∈ s₀, ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun α hα ↦ (Finset.mem_filter.mp hα).2)
              (fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr _))
        _ ≤ ∑ _ ∈ s₀, η := Finset.sum_le_sum fun α hα ↦ (hfin α hα).le
        _ = (s₀.card : ℝ) * η := by simp
        _ ≤ δ_sq / 2 := by
            dsimp [η]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have h_out : ∑ α ∈ A with α ∉ s₀, ‖u α t - u α t₀‖ ^ 2 * hidaDualWeight r p α ≤ δ_sq / 2 := by
      have hdisj : Disjoint (A.filter (· ∉ s₀)) s₀ :=
        Finset.disjoint_left.mpr fun α hα hs ↦ (Finset.mem_filter.mp hα).2 hs
      exact ((Finset.sum_le_sum fun α _ ↦ h_term_le α).trans (h_tail _ hdisj).le)
    linarith
  have hnorm_le : banachHidaDistNorm r p (fun α ↦ u α t - u α t₀) ≤ ε / (2 * R) := by
    rw [banachHidaDistNorm_apply]
    exact (Real.sqrt_le_sqrt hnorm_sq_le).trans_eq (Real.sqrt_sq (by positivity))
  intro f hfS
  apply hball
  rw [Metric.mem_ball, dist_zero_right, hg_diff]
  refine (norm_banachHidaDistOfCoeff_apply_le _ hr hp _ f).trans_lt ?_
  have hf_norm : hidaTestNorm r p f ≤ R := by
    have h1 := hidaTestNorm_le_of_le hr hrk hpk
      (inHidaTestHilbert_of_hidaTestSpace f (by exact_mod_cast (by omega : 2 ≤ k + 2))
        (Nat.cast_nonneg k))
    rw [hidaTestNorm_nat_eq_seminorm] at h1
    exact h1.trans (hSR f hfS).le
  calc banachHidaDistNorm r p (fun α ↦ u α t - u α t₀) * hidaTestNorm r p f
      ≤ (ε / (2 * R)) * R := mul_le_mul hnorm_le hf_norm (hidaTestNorm_nonneg r p f) (by positivity)
    _ = ε / 2 := by field_simp [hR.ne']
    _ < ε := half_lt_self hε

end GeneralizedProcesses


end Papers.arxiv_2303_07348
