/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.SpectralTheory

/-!
# Iterated Landscape Functions and Spectral Convergence

Sobolev uniform energy embedding and exponential convergence of normalized and scaled iterated
landscape functions to the first eigenfunction and low-frequency spectral partial sums for regular
Sturm–Liouville operators `op : SturmLiouville.RegularOperator 0 L`, proved under standard Lean
axioms.

## Main declarations

* `supNormOn_repFn_le_sqrt_energy`, `supNormOn_repFn_le_sqrt_L_mul_energy`: uniform `L^∞([0, L])`
  energy embedding `‖φ‖_∞ ≤ √(L / pMin) * √(energyForm φ φ)` on `IntervalW120 0 L`.
* `norm_constOneWeightedL2_sq`, `norm_constOneWeightedL2_pos`,
  `norm_constOneWeightedL2_eq_sqrt_of_w_eq_one`: weighted `L²` norm identities for the constant
  function `1`.
* `iteratedLandscape_sub_first_eigenfunction_le_weighted`,
  `iteratedLandscape_sub_first_eigenfunction_le`,
  `iteratedLandscape_sub_first_eigenfunction_le_of_one_le_pMin`: exponential convergence of the
  `L²_w`-normalized iterated landscape function `ℓ̃_k / ‖ℓ̃_k‖` to the positive first
  eigenfunction `φ₁` in `L^∞([0, L])`.
* `scaledIteratedLandscape_sub_partialSum_le_weighted`,
  `scaledIteratedLandscape_sub_partialSum_le`,
  `scaledIteratedLandscape_sub_partialSum_le_of_one_le_pMin`,
  `scaledIteratedLandscape_threshold_iff`: exponential convergence of the scaled iterated
  landscape function `ℓ_{k, t}` solving `(t T)^k ℓ_{k, t} = 1` to the partial spectral sum
  `∑_{j ≤ m} (t λ_j)^{-k} P_j 1` in `L^∞([0, L])` and Remark 5 spectral threshold equivalence.

## Source correspondence

Formalizes the Sobolev energy embedding, Propositions 1 and 2, and Remark 5 in
`main.tex` (`arXiv:2306.16137`), Section 1 (lines 163–212,
including Remark 5 at lines 205–212) and Sections 4–5 (lines 403–460;
`\label{prop:landscape-function}`).

## Formalization Notes

At `main.tex` lines 183, 203, 211, and 441, the literal inequalities omit the factor
`op.pMin⁻¹/²` (equivalently assuming `1 ≤ op.pMin`), and line 211 (Remark 5) for non-constant
`w` additionally scales `L` to `√L * ‖op.constOneWeightedL2‖`. This module proves both the sharp
repaired bounds for general `p, w` (`supNormOn_repFn_le_sqrt_energy`,
`iteratedLandscape_sub_first_eigenfunction_le_weighted`,
`iteratedLandscape_sub_first_eigenfunction_le`,
`scaledIteratedLandscape_sub_partialSum_le_weighted`,
`scaledIteratedLandscape_sub_partialSum_le`) and the literal `main.tex` bounds under `1 ≤ op.pMin`
(`supNormOn_repFn_le_sqrt_L_mul_energy`,
`iteratedLandscape_sub_first_eigenfunction_le_of_one_le_pMin`,
`scaledIteratedLandscape_sub_partialSum_le_of_one_le_pMin`), while `WitnessesAndErrata.lean`
proves counterexamples to the unconditioned literal inequalities.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Sobolev `L^∞` Energy Embedding and `constOneWeightedL2` Norms -/

section SobolevEmbedding

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Uniform `L^∞([0, L])` energy embedding on `IntervalW120 0 L`:
`supNormOn 0 L (repFn op.hab u) ≤ √(L / op.pMin) * √(op.energyForm u u)`. -/
theorem supNormOn_repFn_le_sqrt_energy {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (u : SturmLiouville.IntervalW120 0 L) :
    supNormOn 0 L (repFn op.hab u) ≤ Real.sqrt (L / op.pMin) * Real.sqrt (op.energyForm u u) := by
  rw [supNormOn_repFn_eq op.hab u]
  simpa only [sub_zero] using op.norm_intervalRepresentativeL_le_sqrt_energy u

/-- Uniform `L^∞([0, L])` energy embedding when `1 ≤ op.pMin` (in particular when `p ≡ 1`):
`supNormOn 0 L (repFn op.hab u) ≤ √L * √(op.energyForm u u)`. -/
theorem supNormOn_repFn_le_sqrt_L_mul_energy {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hpMin : 1 ≤ op.pMin) (u : SturmLiouville.IntervalW120 0 L) :
    supNormOn 0 L (repFn op.hab u) ≤ Real.sqrt L * Real.sqrt (op.energyForm u u) := by
  refine (supNormOn_repFn_le_sqrt_energy op u).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_self op.hab.le hpMin)) (Real.sqrt_nonneg _)

/-- Squared weighted `L²` norm of `op.constOneWeightedL2`:
`‖op.constOneWeightedL2‖ ^ 2 = ∫ x in Ioo 0 L, op.w x`. -/
theorem norm_constOneWeightedL2_sq {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ‖op.constOneWeightedL2‖ ^ 2 = ∫ x in Ioo 0 L, op.w x := by
  rw [← real_inner_self_eq_norm_sq, op.inner_weightedL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [op.coeFn_toWeightedL2_ae_volume (g := fun _ ↦ 1) continuousOn_const] with x hx
  rw [SturmLiouville.RegularOperator.constOneWeightedL2_def, hx, one_mul, one_mul]

/-- Strict positivity of `‖op.constOneWeightedL2‖`. -/
theorem norm_constOneWeightedL2_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    0 < ‖op.constOneWeightedL2‖ := by
  have hsq : 0 < ‖op.constOneWeightedL2‖ ^ 2 := by
    rw [norm_constOneWeightedL2_sq]
    have hint : IntegrableOn op.w (Ioo 0 L) :=
      op.hw_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnonneg : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ op.w x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (op.hw_pos x (Ioo_subset_Icc_self hx)).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
    have hsup : Ioo 0 L ⊆ Function.support op.w ∩ Ioo 0 L := fun x hx ↦
      ⟨Function.mem_support.mpr (op.hw_pos x (Ioo_subset_Icc_self hx)).ne', hx⟩
    exact lt_of_lt_of_le (by simp [op.hab]) (measure_mono hsup)
  by_contra hle
  push Not at hle
  have h0 : ‖op.constOneWeightedL2‖ = 0 := le_antisymm hle (norm_nonneg _)
  rw [h0, zero_pow two_ne_zero] at hsq
  exact lt_irrefl 0 hsq

/-- Exact value `‖op.constOneWeightedL2‖ = √L` when `op.w` equals `1` on `[0, L]`. -/
theorem norm_constOneWeightedL2_eq_sqrt_of_w_eq_one {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) (hw : ∀ x ∈ Icc 0 L, op.w x = 1) :
    ‖op.constOneWeightedL2‖ = Real.sqrt L := by
  have hsq : ‖op.constOneWeightedL2‖ ^ 2 = Real.sqrt L ^ 2 := by
    rw [norm_constOneWeightedL2_sq, Real.sq_sqrt op.hab.le]
    have hae : op.w =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hw x (Ioo_subset_Icc_self hx)
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal op.hab.le]
  nlinarith [norm_nonneg op.constOneWeightedL2, Real.sqrt_nonneg L]

end SobolevEmbedding

/-! ### 2. Spectral Energy Identities and Tail Estimates -/

section SpectralEnergy

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma hasSum_sq_repr {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) (g : op.WeightedL2) :
    HasSum (fun n ↦ basis.repr g n ^ 2) (‖g‖ ^ 2) := by
  have h := basis.hasSum_inner_mul_inner g g
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 : ⟪g, basis n⟫_ℝ = basis.repr g n := by
    rw [real_inner_comm, basis.repr_apply_apply]
  have h2 : ⟪basis n, g⟫_ℝ = basis.repr g n := (basis.repr_apply_apply g n).symm
  rw [h1, h2, sq]

private lemma eq_solutionMap_of_isWeakEigenpair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) {lam : ℝ}
    {u : SturmLiouville.IntervalW120 0 L} (hu : IsWeakEigenpair op lam u) :
    u = op.solutionMap (lam • op.valueWeightedL u) := by
  refine op.isCoercive_energyForm.eq_formSolutionMap op.valueWeightedL fun v ↦ ?_
  rw [real_inner_smul_left]
  exact ((isWeakEigenpair_iff op lam u).mp hu).2 v

private lemma eq_solutionMap_of_isWeakDomainPair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) {k : ℕ} (hk : 1 ≤ k)
    {u : SturmLiouville.IntervalW120 0 L} {g : op.WeightedL2}
    (hu : IsWeakDomainPair op k (op.valueWeightedL u) g) :
    u = op.solutionMap ((op.solutionOp^[k - 1]) g) := by
  have hval : op.valueWeightedL u =
      op.valueWeightedL (op.solutionMap ((op.solutionOp^[k - 1]) g)) := by
    rw [← op.solutionOp_apply, ← Function.iterate_succ_apply' op.solutionOp,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    exact (isWeakDomainPair_iff_eq_iterate op).mp hu
  exact op.injective_valueWeightedL hval

private lemma eq_solutionMap_of_isWeakScaledDomainPair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) {t : ℝ} (ht : t ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {u : SturmLiouville.IntervalW120 0 L} {g : op.WeightedL2}
    (hu : IsWeakScaledDomainPair op t k (op.valueWeightedL u) g) :
    u = op.solutionMap ((t⁻¹) ^ k • (op.solutionOp^[k - 1]) g) := by
  have hval : op.valueWeightedL u =
      op.valueWeightedL (op.solutionMap ((t⁻¹) ^ k • (op.solutionOp^[k - 1]) g)) := by
    rw [← op.solutionOp_apply, map_smul, ← Function.iterate_succ_apply' op.solutionOp,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    exact (isWeakScaledDomainPair_iff_eq_iterate op ht).mp hu
  exact op.injective_valueWeightedL hval

private lemma energyForm_solutionMap_le_of_repr_bound {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) (basis : HilbertBasis ℕ ℝ op.WeightedL2)
    {eigval : ℕ → ℝ}
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    (h : op.WeightedL2) {f : ℕ → ℝ} {S : ℝ}
    (hle : ∀ n, (eigval n)⁻¹ * basis.repr h n ^ 2 ≤ f n) (hf : HasSum f S) :
    op.energyForm (op.solutionMap h) (op.solutionMap h) ≤ S :=
  hasSum_le hle (hasSum_energyForm_solutionMap op basis hsum h) hf

private lemma hasSum_ite_zero {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (c₀ : ℝ) :
    HasSum (fun n ↦ if n = 0 then c₀ else f n) (c₀ + (S - f 0)) := by
  have h0 : HasSum (fun n ↦ if n = 0 then c₀ else 0) c₀ := by
    refine (hasSum_single 0 fun n hn ↦ ?_).trans_eq ?_
    · exact ite_eq_right_iff.mpr fun h ↦ (hn h).elim
    · exact congrArg 𝓝 (ite_eq_left_iff.mpr fun (h : ¬ (0 : ℕ) = 0) ↦ (h rfl).elim)
  have hupd : HasSum (Function.update f 0 0) (0 - f 0 + S) := hf.update 0 0
  have htail : HasSum (fun n ↦ if n = 0 then 0 else f n) (S - f 0) := by
    have hcongr : Function.update f 0 0 = fun n ↦ if n = 0 then 0 else f n := by
      ext n
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp [Function.update, hn0]
    rw [hcongr] at hupd
    have hval : 0 - f 0 + S = S - f 0 := by ring
    rwa [hval] at hupd
  refine (h0.add htail).congr_fun fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp [hn0]

private lemma rpow_natCast_le_sub_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    r ^ k ≤ r ^ ((k : ℝ) - 1 / 2) := by
  rw [← Real.rpow_natCast r k]
  exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)

private lemma rpow_sub_half_sq {r : ℝ} (hr0 : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    (r ^ ((k : ℝ) - 1 / 2)) ^ 2 = r ^ (2 * k - 1) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr0, Nat.cast_ofNat]
  have hexp : ((k : ℝ) - 1 / 2) * 2 = ((2 * k - 1 : ℕ) : ℝ) := by
    have h2k : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hexp, Real.rpow_natCast]

end SpectralEnergy

/-! ### 3. Proposition 1: Iterated Landscape Convergence to the First Eigenfunction -/

section IteratedLandscapeFirstEigenfunction

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma iteratedLandscape_norm_estimates {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) (basis : HilbertBasis ℕ ℝ op.WeightedL2)
    {eigval : ℕ → ℝ} {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} {ellTilde : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakDomainPair op k (op.valueWeightedL ellTilde) op.constOneWeightedL2)
    {φ₁ : SturmLiouville.IntervalW120 0 L}
    (hφ₁ : IsWeakEigenpair op (eigval 0) φ₁)
    (hφ₁_norm : ‖op.valueWeightedL φ₁‖ = 1)
    (hφ₁_pos : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x) :
    let g := op.constOneWeightedL2
    let a₁ := ‖eigenspaceProj op (eigval 0) g‖
    let ellNorm := ‖op.valueWeightedL ellTilde‖
    0 < a₁ ∧
      0 < ellNorm ∧
      (eigval 0)⁻¹ ^ k * a₁ ≤ ellNorm ∧
      1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm ≤
        ‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
  intro g a₁ ellNorm
  have ha₁_pos : 0 < a₁ := (norm_eigenspaceProj_constOne_pos_of_pos op hφ₁ hφ₁_norm hφ₁_pos).1
  have ha₁_eq : a₁ = |basis.repr g 0| :=
    norm_eigenspaceProj_eq_abs_repr op basis hval heig 0 g
  have hval_ell : op.valueWeightedL ellTilde = (op.solutionOp^[k]) g :=
    (isWeakDomainPair_iff_eq_iterate op).mp hell
  have hrepr_ell : ∀ n, basis.repr (op.valueWeightedL ellTilde) n =
      (eigval n)⁻¹ ^ k * basis.repr g n := fun n ↦ by
    rw [hval_ell]
    exact repr_solutionOp_iterate op basis hsum k g n
  have hsum_ell : HasSum (fun n ↦ ((eigval n)⁻¹ ^ k * basis.repr g n) ^ 2) (ellNorm ^ 2) :=
    (hasSum_sq_repr basis (op.valueWeightedL ellTilde)).congr_fun fun n ↦ by
      rw [hrepr_ell n]
  have h0_le : ((eigval 0)⁻¹ ^ k * a₁) ^ 2 ≤ ellNorm ^ 2 := by
    have hterm := le_hasSum hsum_ell 0 fun n _ ↦ sq_nonneg _
    have hsq0 : ((eigval 0)⁻¹ ^ k * basis.repr g 0) ^ 2 = ((eigval 0)⁻¹ ^ k * a₁) ^ 2 := by
      rw [mul_pow, mul_pow, ha₁_eq, sq_abs]
    rwa [hsq0] at hterm
  have hlow_pos : 0 < (eigval 0)⁻¹ ^ k * a₁ :=
    mul_pos (pow_pos (inv_pos.mpr (hpos 0)) k) ha₁_pos
  have hlow_le : (eigval 0)⁻¹ ^ k * a₁ ≤ ellNorm := by
    nlinarith [norm_nonneg (op.valueWeightedL ellTilde)]
  have hell_pos : 0 < ellNorm := lt_of_lt_of_le hlow_pos hlow_le
  have hr_pos : 0 < eigval 0 / eigval 1 := div_pos (hpos 0) (hpos 1)
  have hr_le_one : eigval 0 / eigval 1 ≤ 1 :=
    (div_le_one (hpos 1)).mpr (hstrict zero_lt_one).le
  have hupper_sq : ellNorm ^ 2 ≤ ((eigval 0)⁻¹ ^ k * a₁) ^ 2 + ((eigval 1)⁻¹ ^ k * ‖g‖) ^ 2 := by
    let f : ℕ → ℝ := fun n ↦
      if n = 0 then ((eigval 0)⁻¹ ^ k * a₁) ^ 2 else ((eigval 1)⁻¹ ^ k) ^ 2 * basis.repr g n ^ 2
    have hsum_f : HasSum f
        (((eigval 0)⁻¹ ^ k * a₁) ^ 2 +
          (((eigval 1)⁻¹ ^ k) ^ 2 * ‖g‖ ^ 2 - ((eigval 1)⁻¹ ^ k) ^ 2 * basis.repr g 0 ^ 2)) :=
      hasSum_ite_zero ((hasSum_sq_repr basis g).mul_left (((eigval 1)⁻¹ ^ k) ^ 2))
        (((eigval 0)⁻¹ ^ k * a₁) ^ 2)
    have hle1 : ellNorm ^ 2 ≤
        ((eigval 0)⁻¹ ^ k * a₁) ^ 2 +
          (((eigval 1)⁻¹ ^ k) ^ 2 * ‖g‖ ^ 2 - ((eigval 1)⁻¹ ^ k) ^ 2 * basis.repr g 0 ^ 2) := by
      refine hasSum_le (fun n ↦ ?_) hsum_ell hsum_f
      by_cases hn0 : n = 0
      · subst hn0
        simp only [f, ↓reduceIte, mul_pow, ha₁_eq, sq_abs, le_refl]
      · simp only [f, hn0, ↓reduceIte, mul_pow]
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hinv : (eigval n)⁻¹ ≤ (eigval 1)⁻¹ := inv_anti₀ (hpos 1) (hstrict.monotone hn1)
        have hpow : (eigval n)⁻¹ ^ k ≤ (eigval 1)⁻¹ ^ k :=
          pow_le_pow_left₀ (inv_nonneg.mpr (hpos n).le) hinv k
        have hpow2 : ((eigval n)⁻¹ ^ k) ^ 2 ≤ ((eigval 1)⁻¹ ^ k) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr (hpos n).le) k) hpow 2
        exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
    have hnonneg : 0 ≤ ((eigval 1)⁻¹ ^ k) ^ 2 * basis.repr g 0 ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow]
    linarith
  have hdiff_le : ellNorm - (eigval 0)⁻¹ ^ k * a₁ ≤ (eigval 1)⁻¹ ^ k * ‖g‖ := by
    have hsq_diff : (ellNorm - (eigval 0)⁻¹ ^ k * a₁) ^ 2 ≤ ((eigval 1)⁻¹ ^ k * ‖g‖) ^ 2 := by
      have h2 : 0 ≤ 2 * ((eigval 0)⁻¹ ^ k * a₁) * (ellNorm - (eigval 0)⁻¹ ^ k * a₁) :=
        mul_nonneg (mul_nonneg zero_le_two hlow_pos.le) (sub_nonneg.mpr hlow_le)
      nlinarith
    have hrhs_nn : 0 ≤ (eigval 1)⁻¹ ^ k * ‖g‖ :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (hpos 1).le) k) (norm_nonneg g)
    nlinarith [sub_nonneg.mpr hlow_le]
  have hfrac : 1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm ≤
      ‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
    rw [one_sub_div hell_pos.ne']
    calc (ellNorm - (eigval 0)⁻¹ ^ k * a₁) / ellNorm
        ≤ ((eigval 1)⁻¹ ^ k * ‖g‖) / ((eigval 0)⁻¹ ^ k * a₁) :=
          div_le_div₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hpos 1).le) k) (norm_nonneg g))
            hdiff_le hlow_pos hlow_le
      _ = ‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ k := by
          rw [div_pow, inv_pow, inv_pow]
          field_simp [pow_ne_zero k (hpos 0).ne', pow_ne_zero k (hpos 1).ne', ha₁_pos.ne']
      _ ≤ ‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (rpow_natCast_le_sub_half hr_pos hr_le_one k)
            (mul_nonneg (norm_nonneg g) (inv_nonneg.mpr ha₁_pos.le))
  exact ⟨ha₁_pos, hell_pos, hlow_le, hfrac⟩

/-- **Proposition 1 (weighted form, Remark 5)**: exponential `L^∞([0, L])` convergence of the
`L²_w`-normalized iterated landscape function `‖ℓ̃_k‖⁻¹ ℓ̃_k` to the positive first eigenfunction
`φ₁` for any regular Sturm–Liouville operator `op : RegularOperator 0 L`. -/
theorem iteratedLandscape_sub_first_eigenfunction_le_weighted
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) {ellTilde : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakDomainPair op k (op.valueWeightedL ellTilde) op.constOneWeightedL2)
    {φ₁ : SturmLiouville.IntervalW120 0 L}
    (hφ₁ : IsWeakEigenpair op (eigval 0) φ₁)
    (hφ₁_norm : ‖op.valueWeightedL φ₁‖ = 1)
    (hφ₁_pos : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x) :
    supNormOn 0 L
        (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
          repFn op.hab φ₁ x) ≤
      2 * Real.sqrt (eigval 0) *
        (Real.sqrt L * ‖op.constOneWeightedL2‖ / Real.sqrt op.pMin) *
        ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
        (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
  let g := op.constOneWeightedL2
  let a₁ := ‖eigenspaceProj op (eigval 0) g‖
  let ellNorm := ‖op.valueWeightedL ellTilde‖
  obtain ⟨ha₁_pos, hell_pos, hlow_le, hfrac⟩ :=
    iteratedLandscape_norm_estimates op basis hpos hstrict hval heig hsum hell hφ₁ hφ₁_norm
      hφ₁_pos
  have ha₁_eq : a₁ = |basis.repr g 0| :=
    norm_eigenspaceProj_eq_abs_repr op basis hval heig 0 g
  have hφ₁_val : op.valueWeightedL φ₁ = a₁⁻¹ • eigenspaceProj op (eigval 0) g :=
    (norm_eigenspaceProj_constOne_pos_of_pos op hφ₁ hφ₁_norm hφ₁_pos).2
  have hproj0 : eigenspaceProj op (eigval 0) g = basis.repr g 0 • basis 0 :=
    eigenspaceProj_eq_repr_smul op basis hval heig 0 g
  let σ : ℝ := a₁⁻¹ * basis.repr g 0
  have hσ_sq : σ ^ 2 = 1 := by
    have hb0 : basis.repr g 0 ≠ 0 := abs_pos.mp (ha₁_eq ▸ ha₁_pos)
    dsimp only [σ]
    rw [mul_pow, ha₁_eq, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hb0)]
  have hφ₁_basis : op.valueWeightedL φ₁ = σ • basis 0 := by
    rw [hφ₁_val, hproj0, smul_smul]
  let u : SturmLiouville.IntervalW120 0 L := ellNorm⁻¹ • ellTilde - φ₁
  have hrep_u :
      (fun x ↦ ellNorm⁻¹ * repFn op.hab ellTilde x - repFn op.hab φ₁ x) = repFn op.hab u := by
    ext x
    dsimp only [u]
    rw [repFn_sub, repFn_smul]
  rw [hrep_u]
  let h : op.WeightedL2 :=
    ellNorm⁻¹ • (op.solutionOp^[k - 1]) g - eigval 0 • op.valueWeightedL φ₁
  have hu_sol : u = op.solutionMap h := by
    dsimp only [u, h]
    rw [map_sub, map_smul, ← eq_solutionMap_of_isWeakDomainPair op hk hell,
      ← eq_solutionMap_of_isWeakEigenpair op hφ₁]
  have hr_pos : 0 < eigval 0 / eigval 1 := div_pos (hpos 0) (hpos 1)
  have hr_le_one : eigval 0 / eigval 1 ≤ 1 :=
    (div_le_one (hpos 1)).mpr (hstrict zero_lt_one).le
  have ha₁_inv_nn : 0 ≤ a₁⁻¹ := inv_nonneg.mpr ha₁_pos.le
  let X : ℝ :=
    Real.sqrt (eigval 0) * ‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2)
  have hX_nn : 0 ≤ X := by
    dsimp only [X]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)) ha₁_inv_nn)
      (Real.rpow_nonneg hr_pos.le _)
  let c : ℝ := eigval 0 * a₁⁻¹ ^ 2 * (eigval 0 / eigval 1) ^ (2 * k - 1)
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    exact mul_nonneg (mul_nonneg (hpos 0).le (sq_nonneg _)) (pow_nonneg hr_pos.le _)
  let f : ℕ → ℝ := fun n ↦
    if n = 0 then eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2
    else c * basis.repr g n ^ 2
  have hsum_f : HasSum f
      (eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 +
        (c * ‖g‖ ^ 2 - c * basis.repr g 0 ^ 2)) :=
    hasSum_ite_zero ((hasSum_sq_repr basis g).mul_left c)
      (eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2)
  have henergy_le : op.energyForm u u ≤ (2 * X) ^ 2 := by
    rw [hu_sol]
    refine (energyForm_solutionMap_le_of_repr_bound op basis hsum h (fun n ↦ ?_) hsum_f).trans ?_
    · by_cases hn0 : n = 0
      · subst hn0
        simp only [f, ↓reduceIte]
        have hrepr0 : basis.repr h 0 =
            eigval 0 * σ * (((eigval 0)⁻¹ ^ k * a₁) / ellNorm - 1) := by
          dsimp only [h]
          rw [basis.repr_apply_apply, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, hφ₁_basis, real_inner_smul_right, real_inner_self_eq_norm_sq,
            basis.orthonormal.1 0, one_pow, mul_one, ← basis.repr_apply_apply,
            repr_solutionOp_iterate op basis hsum (k - 1) g 0]
          have hpow : (eigval 0)⁻¹ ^ (k - 1) = eigval 0 * (eigval 0)⁻¹ ^ k := by
            have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
            conv_rhs => rw [← hk_sub, pow_succ']
            rw [← mul_assoc, mul_inv_cancel₀ (hpos 0).ne', one_mul]
          have hbg0 : basis.repr g 0 = σ * a₁ := by
            dsimp only [σ]
            rw [mul_right_comm, inv_mul_cancel₀ ha₁_pos.ne', one_mul]
          rw [hpow, hbg0]
          ring
        rw [hrepr0]
        have halg : (eigval 0)⁻¹ * (eigval 0 * σ * (((eigval 0)⁻¹ ^ k * a₁) / ellNorm - 1)) ^ 2 =
            eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 := by
          calc (eigval 0)⁻¹ * (eigval 0 * σ * (((eigval 0)⁻¹ ^ k * a₁) / ellNorm - 1)) ^ 2
              = ((eigval 0)⁻¹ * eigval 0) * eigval 0 * σ ^ 2 *
                  (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 := by ring
            _ = eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 := by
                rw [inv_mul_cancel₀ (hpos 0).ne', hσ_sq]; ring
        rw [halg]
      · simp only [f, hn0, ↓reduceIte]
        have hrepr_n : basis.repr h n =
            ellNorm⁻¹ * (eigval n)⁻¹ ^ (k - 1) * basis.repr g n := by
          dsimp only [h]
          rw [basis.repr_apply_apply, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, hφ₁_basis, real_inner_smul_right,
            basis.orthonormal.2 hn0, mul_zero, mul_zero, sub_zero,
            ← basis.repr_apply_apply, repr_solutionOp_iterate op basis hsum (k - 1) g n, mul_assoc]
        rw [hrepr_n]
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hinv_n : (eigval n)⁻¹ ≤ (eigval 1)⁻¹ := inv_anti₀ (hpos 1) (hstrict.monotone hn1)
        have hpow_n : (eigval n)⁻¹ ^ (2 * k - 1) ≤ (eigval 1)⁻¹ ^ (2 * k - 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (hpos n).le) hinv_n (2 * k - 1)
        have hell_inv : ellNorm⁻¹ ^ 2 ≤ (eigval 0) ^ (2 * k) * a₁⁻¹ ^ 2 := by
          have h1 : ellNorm⁻¹ ≤ ((eigval 0)⁻¹ ^ k * a₁)⁻¹ :=
            inv_anti₀ (mul_pos (pow_pos (inv_pos.mpr (hpos 0)) k) ha₁_pos) hlow_le
          have h2 : ellNorm⁻¹ ^ 2 ≤ (((eigval 0)⁻¹ ^ k * a₁)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hell_pos.le) h1 2
          refine h2.trans_eq ?_
          rw [mul_inv, inv_pow, inv_inv, mul_pow, ← pow_mul, mul_comm k 2]
        have hexp_eq : (eigval n)⁻¹ * ((eigval n)⁻¹ ^ (k - 1)) ^ 2 =
            (eigval n)⁻¹ ^ (2 * k - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1
          omega
        have hcoeff_nn : 0 ≤ (eigval 0) ^ (2 * k) * a₁⁻¹ ^ 2 :=
          mul_nonneg (pow_nonneg (hpos 0).le _) (sq_nonneg _)
        calc (eigval n)⁻¹ * (ellNorm⁻¹ * (eigval n)⁻¹ ^ (k - 1) * basis.repr g n) ^ 2
            = ellNorm⁻¹ ^ 2 * ((eigval n)⁻¹ * ((eigval n)⁻¹ ^ (k - 1)) ^ 2) *
                basis.repr g n ^ 2 := by ring
          _ = ellNorm⁻¹ ^ 2 * (eigval n)⁻¹ ^ (2 * k - 1) * basis.repr g n ^ 2 := by rw [hexp_eq]
          _ ≤ ((eigval 0) ^ (2 * k) * a₁⁻¹ ^ 2) * (eigval 1)⁻¹ ^ (2 * k - 1) *
                basis.repr g n ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul hell_inv hpow_n
                (pow_nonneg (inv_nonneg.mpr (hpos n).le) _) hcoeff_nn
          _ = c * basis.repr g n ^ 2 := by
              dsimp only [c]
              have h2k_sub : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
              have h2k_split : eigval 0 ^ (2 * k) = eigval 0 * eigval 0 ^ (2 * k - 1) := by
                conv_lhs => rw [← h2k_sub, pow_succ']
              rw [h2k_split, div_pow, inv_pow]
              ring
    · have hX_sq : X ^ 2 = c * ‖g‖ ^ 2 := by
        dsimp only [X, c]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hpos 0).le, rpow_sub_half_sq hr_pos.le hk]
        ring
      have hterm1 : eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 ≤ X ^ 2 := by
        have hdiff_nn : 0 ≤ 1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm := by
          rw [sub_nonneg, div_le_one hell_pos]
          exact hlow_le
        have hsq : (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2 ≤
            (‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2)) ^ 2 :=
          pow_le_pow_left₀ hdiff_nn hfrac 2
        calc eigval 0 * (1 - ((eigval 0)⁻¹ ^ k * a₁) / ellNorm) ^ 2
            ≤ eigval 0 * (‖g‖ * a₁⁻¹ * (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (hpos 0).le
          _ = (Real.sqrt (eigval 0) * ‖g‖ * a₁⁻¹ *
                (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (hpos 0).le]
              ring
      have h2X : (2 * X) ^ 2 = X ^ 2 + X ^ 2 + 2 * X ^ 2 := by ring
      have hc0_nn : 0 ≤ c * basis.repr g 0 ^ 2 := mul_nonneg hc_nn (sq_nonneg _)
      have hX2_nn : 0 ≤ 2 * X ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
      linarith
  have hsqrt_u : Real.sqrt (op.energyForm u u) ≤ 2 * X := by
    calc Real.sqrt (op.energyForm u u)
        ≤ Real.sqrt ((2 * X) ^ 2) := Real.sqrt_le_sqrt henergy_le
      _ = 2 * X := Real.sqrt_sq (by linarith)
  refine (supNormOn_repFn_le_sqrt_energy op u).trans ?_
  calc Real.sqrt (L / op.pMin) * Real.sqrt (op.energyForm u u)
      ≤ Real.sqrt (L / op.pMin) * (2 * X) :=
        mul_le_mul_of_nonneg_left hsqrt_u (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (eigval 0) *
          (Real.sqrt L * ‖op.constOneWeightedL2‖ / Real.sqrt op.pMin) *
          ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
          (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
        rw [Real.sqrt_div op.hab.le]
        dsimp only [X, g, a₁]
        ring

/-- **Proposition 1 (`w ≡ 1`)**: exponential `L^∞([0, L])` convergence of the `L²`-normalized
iterated landscape function `‖ℓ̃_k‖⁻¹ ℓ̃_k` to the positive first eigenfunction `φ₁` when
`op.w ≡ 1`. -/
theorem iteratedLandscape_sub_first_eigenfunction_le
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hw : ∀ x ∈ Icc 0 L, op.w x = 1)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) {ellTilde : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakDomainPair op k (op.valueWeightedL ellTilde) op.constOneWeightedL2)
    {φ₁ : SturmLiouville.IntervalW120 0 L}
    (hφ₁ : IsWeakEigenpair op (eigval 0) φ₁)
    (hφ₁_norm : ‖op.valueWeightedL φ₁‖ = 1)
    (hφ₁_pos : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x) :
    supNormOn 0 L
        (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
          repFn op.hab φ₁ x) ≤
      2 * Real.sqrt (eigval 0) * (L / Real.sqrt op.pMin) *
        ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
        (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
  have h := iteratedLandscape_sub_first_eigenfunction_le_weighted op basis hpos hstrict hval heig
    hsum hk hell hφ₁ hφ₁_norm hφ₁_pos
  rwa [norm_constOneWeightedL2_eq_sqrt_of_w_eq_one op hw, Real.mul_self_sqrt op.hab.le] at h

/-- **Proposition 1 (`w ≡ 1`, `1 ≤ op.pMin`)**: exact Proposition 1 bound when `op.w ≡ 1` and
`1 ≤ op.pMin` (in particular when `op.p ≡ 1`). -/
theorem iteratedLandscape_sub_first_eigenfunction_le_of_one_le_pMin
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hw : ∀ x ∈ Icc 0 L, op.w x = 1) (hpMin : 1 ≤ op.pMin)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) {ellTilde : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakDomainPair op k (op.valueWeightedL ellTilde) op.constOneWeightedL2)
    {φ₁ : SturmLiouville.IntervalW120 0 L}
    (hφ₁ : IsWeakEigenpair op (eigval 0) φ₁)
    (hφ₁_norm : ‖op.valueWeightedL φ₁‖ = 1)
    (hφ₁_pos : ∀ x ∈ Ioo 0 L, 0 < repFn op.hab φ₁ x) :
    supNormOn 0 L
        (fun x ↦ ‖op.valueWeightedL ellTilde‖⁻¹ * repFn op.hab ellTilde x -
          repFn op.hab φ₁ x) ≤
      2 * Real.sqrt (eigval 0) * L *
        ‖eigenspaceProj op (eigval 0) op.constOneWeightedL2‖⁻¹ *
        (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) := by
  refine (iteratedLandscape_sub_first_eigenfunction_le op hw basis hpos hstrict hval heig hsum
    hk hell hφ₁ hφ₁_norm hφ₁_pos).trans ?_
  have hpMin_ge1 : 1 ≤ Real.sqrt op.pMin := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hpMin
  have hdiv : L / Real.sqrt op.pMin ≤ L := div_le_self op.hab.le hpMin_ge1
  have hr_nn : 0 ≤ (eigval 0 / eigval 1) ^ ((k : ℝ) - 1 / 2) :=
    Real.rpow_nonneg (div_nonneg (hpos 0).le (hpos 1).le) _
  refine mul_le_mul_of_nonneg_right ?_ hr_nn
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

end IteratedLandscapeFirstEigenfunction

/-! ### 4. Proposition 2: Scaled Iterated Landscape Partial-Sum Convergence -/

section ScaledIteratedLandscape

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- **Proposition 2 (weighted form, Remark 5)**: exponential `L^∞([0, L])` convergence of the
scaled iterated landscape function `ℓ_{k, t}` solving `(t T)^k ℓ_{k, t} = 1` to the low-frequency
spectral partial sum `∑_{j ≤ m} (t λ_j)^{-k} P_j 1` for `t ∈ ((λ_{m + 1})⁻¹, (λ_m)⁻¹)`. -/
theorem scaledIteratedLandscape_sub_partialSum_le_weighted
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((eigval (m + 1))⁻¹) ((eigval m)⁻¹))
    {ellKT : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakScaledDomainPair op t k (op.valueWeightedL ellKT) op.constOneWeightedL2) :
    supNormOn 0 L
        (fun x ↦ repFn op.hab ellKT x -
          ∑ j ∈ Finset.range (m + 1),
            (t * eigval j)⁻¹ ^ k * basis.repr op.constOneWeightedL2 j *
              repFn op.hab (eigvec j) x) ≤
      (Real.sqrt L * ‖op.constOneWeightedL2‖ / (Real.sqrt op.pMin * Real.sqrt t)) *
        (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2) := by
  let g := op.constOneWeightedL2
  have ht_pos : 0 < t := lt_trans (inv_pos.mpr (hpos (m + 1))) ht.1
  let partialSum : SturmLiouville.IntervalW120 0 L :=
    ∑ j ∈ Finset.range (m + 1),
      ((t * eigval j)⁻¹ ^ k * basis.repr g j) • eigvec j
  let u : SturmLiouville.IntervalW120 0 L := ellKT - partialSum
  have hrep_u :
      (fun x ↦ repFn op.hab ellKT x -
        ∑ j ∈ Finset.range (m + 1),
          (t * eigval j)⁻¹ ^ k * basis.repr g j * repFn op.hab (eigvec j) x) =
      repFn op.hab u := by
    ext x
    dsimp only [u, partialSum]
    rw [repFn_sub]
    congr 1
    induction (Finset.range (m + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, repFn_add, repFn_smul, ih]
  rw [hrep_u]
  let h : op.WeightedL2 :=
    (t⁻¹) ^ k • (op.solutionOp^[k - 1]) g -
      ∑ j ∈ Finset.range (m + 1),
        ((t * eigval j)⁻¹ ^ k * basis.repr g j * eigval j) • basis j
  have hu_sol : u = op.solutionMap h := by
    dsimp only [u, partialSum, h]
    rw [map_sub, ← eq_solutionMap_of_isWeakScaledDomainPair op ht_pos.ne' hk hell, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eq_solutionMap_of_isWeakEigenpair op (heig j), hval j, map_smul, smul_smul, ← map_smul]
  have hrepr_h : ∀ n, basis.repr h n =
      if n < m + 1 then 0 else (t⁻¹) ^ k * (eigval n)⁻¹ ^ (k - 1) * basis.repr g n := by
    intro n
    dsimp only [h]
    rw [basis.repr_apply_apply, inner_sub_right, real_inner_smul_right,
      ← basis.repr_apply_apply, repr_solutionOp_iterate op basis hsum (k - 1) g n,
      inner_sum]
    have hsum_repr :
        ∑ j ∈ Finset.range (m + 1),
          ⟪basis n, ((t * eigval j)⁻¹ ^ k * basis.repr g j * eigval j) • basis j⟫_ℝ =
        if n < m + 1 then
          (t * eigval n)⁻¹ ^ k * basis.repr g n * eigval n
        else 0 := by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ⟪basis n, ((t * eigval j)⁻¹ ^ k * basis.repr g j * eigval j) • basis j⟫_ℝ =
            if j = n then (t * eigval n)⁻¹ ^ k * basis.repr g n * eigval n else 0 := fun j _ ↦ by
        by_cases hjn : j = n
        · subst hjn
          have hjj : ⟪basis j, basis j⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow]
          rw [real_inner_smul_right, hjj, mul_one, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        · rw [real_inner_smul_right, basis.orthonormal.2 (Ne.symm hjn), mul_zero,
            ite_eq_right_iff.mpr fun h ↦ (hjn h).elim]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hnm : n < m + 1
      · have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr hnm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hnm).elim]
      · have hmem : n ∉ Finset.range (m + 1) := fun h ↦ hnm (Finset.mem_range.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnm h).elim]
    rw [hsum_repr]
    by_cases hnm : n < m + 1
    · simp only [hnm, ↓reduceIte, sub_eq_zero]
      have hpow : (eigval n)⁻¹ ^ (k - 1) = eigval n * (eigval n)⁻¹ ^ k := by
        have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
        conv_rhs => rw [← hk_sub, pow_succ']
        rw [← mul_assoc, mul_inv_cancel₀ (hpos n).ne', one_mul]
      rw [hpow, mul_inv, mul_pow]
      ring
    · simp only [hnm, ↓reduceIte, sub_zero, mul_assoc]
  have htail_h : ∀ n < m + 1, basis.repr h n = 0 := fun n hn ↦ by
    rw [hrepr_h n, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
  have hnorm_h : ‖h‖ ^ 2 ≤ ((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) * ‖g‖) ^ 2 := by
    let c : ℝ := ((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1)) ^ 2
    have hL : HasSum (fun n ↦ basis.repr h n ^ 2) (‖h‖ ^ 2) := hasSum_sq_repr basis h
    have hR : HasSum (fun n ↦ c * basis.repr g n ^ 2)
        (((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) * ‖g‖) ^ 2) := by
      have h1 := (hasSum_sq_repr basis g).mul_left c
      have hc : c * ‖g‖ ^ 2 = ((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) * ‖g‖) ^ 2 := by
        dsimp only [c]; ring
      rwa [hc] at h1
    have ht_inv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
    have hc_nn : 0 ≤ c := sq_nonneg _
    refine hasSum_le (fun n ↦ ?_) hL hR
    rw [hrepr_h n]
    by_cases hnm : n < m + 1
    · simp only [hnm, ↓reduceIte, zero_pow two_ne_zero]
      exact mul_nonneg hc_nn (sq_nonneg _)
    · simp only [hnm, ↓reduceIte]
      have hmn : m + 1 ≤ n := Nat.not_lt.mp hnm
      have he_n_nn : 0 ≤ (eigval n)⁻¹ := inv_nonneg.mpr (hpos n).le
      have hinv : (eigval n)⁻¹ ≤ (eigval (m + 1))⁻¹ :=
        inv_anti₀ (hpos (m + 1)) (hstrict.monotone hmn)
      have hpow : (eigval n)⁻¹ ^ (k - 1) ≤ (eigval (m + 1))⁻¹ ^ (k - 1) :=
        pow_le_pow_left₀ he_n_nn hinv (k - 1)
      have hmul : (t⁻¹) ^ k * (eigval n)⁻¹ ^ (k - 1) ≤
          (t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg ht_inv_nn k)
      have hsq : ((t⁻¹) ^ k * (eigval n)⁻¹ ^ (k - 1)) ^ 2 ≤ c :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht_inv_nn k) (pow_nonneg he_n_nn (k - 1))) hmul 2
      calc ((t⁻¹) ^ k * (eigval n)⁻¹ ^ (k - 1) * basis.repr g n) ^ 2
          = ((t⁻¹) ^ k * (eigval n)⁻¹ ^ (k - 1)) ^ 2 * basis.repr g n ^ 2 := by ring
        _ ≤ c * basis.repr g n ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hbase_nn : 0 ≤ 1 / (t * eigval (m + 1)) :=
    div_nonneg zero_le_one (mul_nonneg ht_pos.le (hpos (m + 1)).le)
  let Y : ℝ := (‖g‖ / Real.sqrt t) * (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2)
  have hY_nn : 0 ≤ Y := by
    dsimp only [Y]
    exact mul_nonneg (div_nonneg (norm_nonneg g) (Real.sqrt_nonneg t))
      (Real.rpow_nonneg hbase_nn _)
  have henergy_le : op.energyForm u u ≤ Y ^ 2 := by
    rw [hu_sol]
    refine (energyForm_solutionMap_tail_le op basis hpos hstrict.monotone hsum htail_h).trans ?_
    calc (eigval (m + 1))⁻¹ * ‖h‖ ^ 2
        ≤ (eigval (m + 1))⁻¹ * ((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) * ‖g‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_h (inv_nonneg.mpr (hpos (m + 1)).le)
      _ = t⁻¹ * (1 / (t * eigval (m + 1))) ^ (2 * k - 1) * ‖g‖ ^ 2 := by
          have hexp_e : (eigval (m + 1))⁻¹ * ((eigval (m + 1))⁻¹ ^ (k - 1)) ^ 2 =
              (eigval (m + 1))⁻¹ ^ (2 * k - 1) := by
            rw [← pow_mul, ← pow_succ']
            congr 1
            omega
          have hexp_t : ((t⁻¹) ^ k) ^ 2 = t⁻¹ * (t⁻¹) ^ (2 * k - 1) := by
            calc ((t⁻¹) ^ k) ^ 2
                = (t⁻¹) ^ ((2 * k - 1) + 1) := by
                    rw [← pow_mul]
                    congr 1
                    omega
              _ = t⁻¹ * (t⁻¹) ^ (2 * k - 1) := by rw [pow_succ', mul_comm]
          calc (eigval (m + 1))⁻¹ * ((t⁻¹) ^ k * (eigval (m + 1))⁻¹ ^ (k - 1) * ‖g‖) ^ 2
              = ((t⁻¹) ^ k) ^ 2 *
                  ((eigval (m + 1))⁻¹ * ((eigval (m + 1))⁻¹ ^ (k - 1)) ^ 2) * ‖g‖ ^ 2 := by ring
            _ = (t⁻¹ * (t⁻¹) ^ (2 * k - 1)) * (eigval (m + 1))⁻¹ ^ (2 * k - 1) * ‖g‖ ^ 2 := by
                rw [hexp_e, hexp_t]
            _ = t⁻¹ * (1 / (t * eigval (m + 1))) ^ (2 * k - 1) * ‖g‖ ^ 2 := by
                rw [one_div, mul_inv, mul_pow]
                ring
      _ = Y ^ 2 := by
          dsimp only [Y]
          conv_rhs =>
            rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le, rpow_sub_half_sq hbase_nn hk]
          ring
  have hsqrt_u : Real.sqrt (op.energyForm u u) ≤ Y := by
    calc Real.sqrt (op.energyForm u u)
        ≤ Real.sqrt (Y ^ 2) := Real.sqrt_le_sqrt henergy_le
      _ = Y := Real.sqrt_sq hY_nn
  refine (supNormOn_repFn_le_sqrt_energy op u).trans ?_
  calc Real.sqrt (L / op.pMin) * Real.sqrt (op.energyForm u u)
      ≤ Real.sqrt (L / op.pMin) * Y := mul_le_mul_of_nonneg_left hsqrt_u (Real.sqrt_nonneg _)
    _ = (Real.sqrt L * ‖op.constOneWeightedL2‖ / (Real.sqrt op.pMin * Real.sqrt t)) *
          (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2) := by
        rw [Real.sqrt_div op.hab.le]
        dsimp only [Y, g]
        ring

/-- **Proposition 2 (`w ≡ 1`)**: exponential `L^∞([0, L])` convergence of the scaled iterated
landscape function `ℓ_{k, t}` to the low-frequency spectral partial sum when `op.w ≡ 1`. -/
theorem scaledIteratedLandscape_sub_partialSum_le
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hw : ∀ x ∈ Icc 0 L, op.w x = 1)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((eigval (m + 1))⁻¹) ((eigval m)⁻¹))
    {ellKT : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakScaledDomainPair op t k (op.valueWeightedL ellKT) op.constOneWeightedL2) :
    supNormOn 0 L
        (fun x ↦ repFn op.hab ellKT x -
          ∑ j ∈ Finset.range (m + 1),
            (t * eigval j)⁻¹ ^ k * basis.repr op.constOneWeightedL2 j *
              repFn op.hab (eigvec j) x) ≤
      (L / (Real.sqrt op.pMin * Real.sqrt t)) *
        (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2) := by
  have h := scaledIteratedLandscape_sub_partialSum_le_weighted op basis hpos hstrict hval heig
    hsum hk m ht hell
  rwa [norm_constOneWeightedL2_eq_sqrt_of_w_eq_one op hw, Real.mul_self_sqrt op.hab.le] at h

/-- **Proposition 2 (`w ≡ 1`, `1 ≤ op.pMin`)**: exact Proposition 2 bound when `op.w ≡ 1` and
`1 ≤ op.pMin` (in particular when `op.p ≡ 1`). -/
theorem scaledIteratedLandscape_sub_partialSum_le_of_one_le_pMin
    {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hw : ∀ x ∈ Icc 0 L, op.w x = 1) (hpMin : 1 ≤ op.pMin)
    (basis : HilbertBasis ℕ ℝ op.WeightedL2) {eigval : ℕ → ℝ}
    {eigvec : ℕ → SturmLiouville.IntervalW120 0 L}
    (hpos : ∀ n, 0 < eigval n) (hstrict : StrictMono eigval)
    (hval : ∀ n, op.valueWeightedL (eigvec n) = basis n)
    (heig : ∀ n, IsWeakEigenpair op (eigval n) (eigvec n))
    (hsum : ∀ f : op.WeightedL2,
      HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr f n • basis n) (op.solutionOp f))
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((eigval (m + 1))⁻¹) ((eigval m)⁻¹))
    {ellKT : SturmLiouville.IntervalW120 0 L}
    (hell : IsWeakScaledDomainPair op t k (op.valueWeightedL ellKT) op.constOneWeightedL2) :
    supNormOn 0 L
        (fun x ↦ repFn op.hab ellKT x -
          ∑ j ∈ Finset.range (m + 1),
            (t * eigval j)⁻¹ ^ k * basis.repr op.constOneWeightedL2 j *
              repFn op.hab (eigvec j) x) ≤
      (L / Real.sqrt t) * (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2) := by
  refine (scaledIteratedLandscape_sub_partialSum_le op hw basis hpos hstrict hval heig hsum
    hk m ht hell).trans ?_
  have ht_pos : 0 < t := lt_trans (inv_pos.mpr (hpos (m + 1))) ht.1
  have hpMin_ge1 : 1 ≤ Real.sqrt op.pMin := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hpMin
  have hden : Real.sqrt t ≤ Real.sqrt op.pMin * Real.sqrt t :=
    le_mul_of_one_le_left (Real.sqrt_nonneg t) hpMin_ge1
  have hdiv : L / (Real.sqrt op.pMin * Real.sqrt t) ≤ L / Real.sqrt t :=
    div_le_div_of_nonneg_left op.hab.le (Real.sqrt_pos.mpr ht_pos) hden
  have hr_nn : 0 ≤ (1 / (t * eigval (m + 1))) ^ ((k : ℝ) - 1 / 2) :=
    Real.rpow_nonneg (div_nonneg zero_le_one (mul_nonneg ht_pos.le (hpos (m + 1)).le)) _
  exact mul_le_mul_of_nonneg_right hdiv hr_nn

/-- **Remark 5 (spectral threshold equivalence)**: for `0 < t` and `0 < a`, `0 < b`,
`t ∈ Ioo b⁻¹ a⁻¹` if and only if `(t * b)⁻¹ < 1 ∧ 1 < (t * a)⁻¹`. -/
theorem scaledIteratedLandscape_threshold_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    t ∈ Ioo b⁻¹ a⁻¹ ↔ (t * b)⁻¹ < 1 ∧ 1 < (t * a)⁻¹ := by
  have htb : 0 < t * b := mul_pos ht hb
  have hta : 0 < t * a := mul_pos ht ha
  rw [mem_Ioo, inv_lt_one₀ htb, one_lt_inv₀ hta,
    show b⁻¹ < t ↔ 1 < t * b by rw [← one_div, div_lt_iff₀ hb],
    show t < a⁻¹ ↔ t * a < 1 by rw [← one_div, lt_div_iff₀ ha]]

end ScaledIteratedLandscape

end Papers.arxiv_2306_16137

end
