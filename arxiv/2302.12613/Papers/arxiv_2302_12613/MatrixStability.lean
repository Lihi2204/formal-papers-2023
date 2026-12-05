module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.MatrixModulus
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Metzler Perron–Frobenius, M-Matrices, and Driessche–Watmough ODE Sign Theorem

This module formalizes Perron–Frobenius eigenvector existence for nonnegative and Metzler
matrices (`Matrix.IsMetzler`), the M-matrix inverse characterization, and the
van den Driessche–Watmough spectral sign equivalence (`sign(r(F V⁻¹) - 1) = sign(s(F - V))`)
cited in Section 2 of Xiao-Qiang Zhao, *The Linear Stability and Basic Reproduction Numbers for
Autonomous FDEs* (`arXiv:2302.12613v1`), under standard Lean axioms.

## Main declarations

* `exists_nonneg_eigenvector_of_nonneg`, `matrixStabilityModulus_eq_matrixSpectralRadius_of_nonneg`
* `exists_nonneg_eigenvector_of_isMetzler`, `le_matrixStabilityModulus_of_smul_le_mulVec`
* `isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg`
* `sign_matrixSpectralRadius_mul_inv_sub_one_eq`, `realSign_matrixSpectralRadius_mul_inv_sub_one_eq`

## Source correspondence

* `main.tex`, Section 2 (lines 181–186):
  Driessche–Watmough ODE basic reproduction number sign equivalence
  $\mathrm{sign}(r(\hat{\mathcal{F}} \mathcal{V}^{-1}) - 1) = \mathrm{sign}(s(\hat{L}))$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2302_12613

private lemma matrixSpectralRadius_eq_perronRoot {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixSpectralRadius A = Matrix.perronRoot A := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : Nontrivial (Matrix (Fin m) (Fin m) ℂ) :=
    ⟨1, 0, fun h10 ↦ one_ne_zero (congr_fun₂ h10 ⟨0, NeZero.pos m⟩ ⟨0, NeZero.pos m⟩)⟩
  obtain ⟨z₀, hz₀, hz₀_norm⟩ := (isGreatest_norm_matrixSpectralRadius A).1
  obtain ⟨w₀, hw₀_spec, hw₀_nn⟩ :=
    spectrum.exists_nnNorm_eq_spectralRadius (A.map Complex.ofReal)
  have hspec_iff : ∀ z : ℂ, z ∈ spectrum ℂ (A.map Complex.ofReal) ↔
      IsComplexMatrixEigenvalue A z := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, isComplexMatrixEigenvalue_iff]
  refine le_antisymm ?_ ?_
  · have hmem : z₀ ∈ spectrum ℂ (A.map Complex.ofReal) := (hspec_iff z₀).mpr hz₀
    have hle : (‖z₀‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le z₀ hmem le_rfl
    dsimp only at hz₀_norm
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, hz₀_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hle
  · rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm] at hw₀_nn
    have hw₀_eq : ‖w₀‖ = Matrix.perronRoot A := by
      simpa [ENNReal.toReal_ofReal (norm_nonneg w₀),
        ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg A)] using congrArg ENNReal.toReal hw₀_nn
    exact hw₀_eq ▸ le_matrixSpectralRadius_of_isComplexMatrixEigenvalue
      ((hspec_iff w₀).mp hw₀_spec)

theorem le_matrixSpectralRadius_of_smul_le_mulVec {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsEntrywiseNonneg) {x : Fin m → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) {α : ℝ}
    (hle : α • x ≤ P *ᵥ x) : α ≤ matrixSpectralRadius P := by
  obtain ⟨j, -⟩ := Function.ne_iff.mp hx0
  have _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
  rw [matrixSpectralRadius_eq_perronRoot]
  have h := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hP hx hx0 hle
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot P] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg P)).mp h

/-- **Perron–Frobenius eigenvector existence for nonnegative matrices** ($m \ge 1$). -/
theorem exists_nonneg_eigenvector_of_nonneg {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.IsEntrywiseNonneg) :
    ∃ v : Fin m → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ P *ᵥ v = matrixSpectralRadius P • v := by
  have _ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  obtain ⟨r, hr0, hspec, v, hv_nn, hv0, hPv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hP
  have hr_eq : matrixSpectralRadius P = r := by
    rw [matrixSpectralRadius_eq_perronRoot, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  exact ⟨v, hv_nn, hv0, hr_eq ▸ hPv⟩

/-- For $m \ge 1$ and entrywise nonnegative $P$, $s(P) = r(P)$. -/
theorem matrixStabilityModulus_eq_matrixSpectralRadius_of_nonneg {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.IsEntrywiseNonneg) :
    matrixStabilityModulus P = matrixSpectralRadius P := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hz_re⟩ := exists_isComplexMatrixEigenvalue_re_eq_matrixStabilityModulus P
    exact hz_re ▸ (Complex.re_le_norm z).trans
      (le_matrixSpectralRadius_of_isComplexMatrixEigenvalue hz)
  · obtain ⟨v, _, hv0, hPv⟩ := exists_nonneg_eigenvector_of_nonneg hP
    simpa using le_matrixStabilityModulus_of_isComplexMatrixEigenvalue
      (isComplexMatrixEigenvalue_ofReal_of_mulVec hv0 hPv)

private lemma exists_pos_add_smul_one_nonneg_of_isMetzler {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler) :
    ∃ c : ℝ, 0 < c ∧ (M + c • 1).IsEntrywiseNonneg := by
  obtain ⟨α, _, hshift⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg M).mp hM
  refine ⟨max α 0 + 1, by positivity, fun i j ↦ ?_⟩
  have h := hshift i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      at h ⊢
    linarith [le_max_left α 0]
  · simpa [hij] using h

/-- **Metzler Perron–Frobenius eigenvector theorem** ($m \ge 1$). -/
theorem exists_nonneg_eigenvector_of_isMetzler {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler) :
    ∃ v : Fin m → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ M *ᵥ v = matrixStabilityModulus M • v := by
  obtain ⟨c, _, hMc⟩ := exists_pos_add_smul_one_nonneg_of_isMetzler hM
  obtain ⟨v, hv, hv0, hPv⟩ := exists_nonneg_eigenvector_of_nonneg hMc
  rw [← matrixStabilityModulus_eq_matrixSpectralRadius_of_nonneg hMc,
    matrixStabilityModulus_add_smul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, add_smul] at hPv
  exact ⟨v, hv, hv0, add_right_cancel hPv⟩

theorem le_matrixStabilityModulus_of_smul_le_mulVec {m : ℕ} [NeZero m]
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsMetzler)
    {x : Fin m → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) {α : ℝ} (hle : α • x ≤ M *ᵥ x) :
    α ≤ matrixStabilityModulus M := by
  obtain ⟨c, _, hMc⟩ := exists_pos_add_smul_one_nonneg_of_isMetzler hM
  have h1 := le_matrixSpectralRadius_of_smul_le_mulVec hMc hx hx0 (α := α + c) (by
    rw [add_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact fun i ↦ add_le_add_left (hle i) _)
  rw [← matrixStabilityModulus_eq_matrixSpectralRadius_of_nonneg hMc,
    matrixStabilityModulus_add_smul_one] at h1; linarith

private lemma isUnit_one_sub_and_inv_nonneg_of_spectralRadius_lt_one {m : ℕ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.IsEntrywiseNonneg) (hr : matrixSpectralRadius P < 1) :
    IsUnit (1 - P) ∧ (1 - P)⁻¹.IsEntrywiseNonneg ∧
      ∀ i j, (1 : Matrix (Fin m) (Fin m) ℝ) i j ≤ (1 - P)⁻¹ i j := by
  let T := matrixToCLM P
  set ρ : ℝ := (matrixSpectralRadius P + 1) / 2 with hρ_def
  have hρ_lt : ρ < 1 := by linarith [hρ_def]
  have hT_lt_ρ : gelfandRadius T < ρ := by rw [← matrixSpectralRadius_def]; linarith [hρ_def]
  have hρ_nn : 0 ≤ ρ := by linarith [hρ_def, matrixSpectralRadius_nonneg P]
  obtain ⟨C, _, hCpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hT_lt_ρ
  have hsumm : Summable (fun k : ℕ ↦ T ^ k) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left C) hCpow
  let R_clm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := ∑' k : ℕ, T ^ k
  have h1T : Tendsto (fun n : ℕ ↦ (1 : (Fin m → ℝ) →L[ℝ] _) - T ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (squeeze_zero_norm hCpow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul C)
  have hmul_sub : (1 - T) * R_clm = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_left (1 - T)).tendsto_sum_nat <|
      h1T.congr fun n ↦ by rw [← Finset.mul_sum]; simpa [neg_sub] using (mul_neg_geom_sum T n).symm
  have hsub_mul : R_clm * (1 - T) = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_right (1 - T)).tendsto_sum_nat <|
      h1T.congr fun n ↦ by rw [← Finset.sum_mul]; simpa [neg_sub] using (geom_sum_mul_neg T n).symm
  let R : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' R_clm.toLinearMap
  have hmul_left : R * (1 - P) = 1 := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    have h := congrArg (fun L : (Fin m → ℝ) →L[ℝ] _ ↦ L (Pi.single j 1)) hsub_mul
    rw [mul_apply_eq_comp, one_apply_eq_self] at h
    simpa [R, T, matrixToCLM_apply, LinearMap.toMatrix'_mulVec] using h
  have hmul_right : (1 - P) * R = 1 := by
    apply Matrix.ext_of_mulVec_single; intro j
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    have h := congrArg (fun L : (Fin m → ℝ) →L[ℝ] _ ↦ L (Pi.single j 1)) hmul_sub
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, one_apply_eq_self] at h
    dsimp only [R]; rwa [LinearMap.toMatrix'_mulVec]
  have hPk_nn : ∀ k : ℕ, ∀ x : Fin m → ℝ, 0 ≤ x → 0 ≤ (T ^ k) x := fun k ↦ by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx; rw [pow_succ', mul_apply_eq_comp]
      change 0 ≤ P *ᵥ (T ^ k) x
      exact hP.mulVec_nonneg (ih x hx)
  have h1_le_R : ∀ i j, (1 : Matrix (Fin m) (Fin m) ℝ) i j ≤ R i j := fun i j ↦ by
    have heval : Continuous (fun L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) ↦ L (Pi.single j 1) i) :=
      (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)).continuous
    refine ge_of_tendsto ((heval.tendsto R_clm).comp hsumm.hasSum.tendsto_sum_nat) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsum_eval : ((∑ k ∈ Finset.range (m' + 1), T ^ k) (Pi.single j 1)) i =
        (Pi.single (M := fun _ : Fin m ↦ ℝ) j 1) i +
          ∑ k ∈ Finset.range m', ((T ^ (k + 1)) (Pi.single j 1)) i := by
      rw [Finset.sum_range_succ']
      simp only [add_apply, pow_zero, one_apply_eq_self, Pi.add_apply, FunLike.coe_sum,
        Finset.sum_apply]; rw [add_comm]
    change (1 : Matrix (Fin m) (Fin m) ℝ) i j ≤ ((∑ k ∈ Finset.range (m' + 1), T ^ k) _) i
    rw [hsum_eval, show (1 : Matrix (Fin m) (Fin m) ℝ) i j =
        (Pi.single (M := fun _ : Fin m ↦ ℝ) j 1) i by
      by_cases hij : i = j; · subst hij; simp
      · simp [hij, Matrix.one_apply_ne hij]]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun k _ ↦
      hPk_nn (k + 1) (Pi.single j 1) (Pi.single_nonneg.mpr zero_le_one) i
  rw [Matrix.inv_eq_left_inv hmul_left]
  exact ⟨⟨⟨1 - P, R, hmul_right, hmul_left⟩, rfl⟩,
    fun i j ↦ (Matrix.isEntrywiseNonneg_one i j).trans (h1_le_R i j), h1_le_R⟩

/-- **M-matrix characterization** ($m \ge 1$): if $-V$ is Metzler and $s(-V) < 0$, then $V$ is
invertible with entrywise nonnegative inverse and $\delta x \le V^{-1} x$ for all $x \ge 0$. -/
theorem isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg {m : ℕ} [NeZero m]
    {V : Matrix (Fin m) (Fin m) ℝ} (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    IsUnit V ∧ V⁻¹.IsEntrywiseNonneg ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin m → ℝ, 0 ≤ x →
      δ • x ≤ V⁻¹ *ᵥ x := by
  obtain ⟨c, hc, hPc⟩ := exists_pos_add_smul_one_nonneg_of_isMetzler hV_metz
  let P : Matrix (Fin m) (Fin m) ℝ := -V + c • 1
  have hrP : matrixSpectralRadius P < c := by
    rw [← matrixStabilityModulus_eq_matrixSpectralRadius_of_nonneg hPc,
      matrixStabilityModulus_add_smul_one]; linarith
  let Q : Matrix (Fin m) (Fin m) ℝ := c⁻¹ • P
  have hrQ : matrixSpectralRadius Q < 1 := by
    rw [matrixSpectralRadius_smul, abs_of_pos (inv_pos.mpr hc)]
    exact (inv_mul_lt_iff₀ hc).mpr (by linarith)
  obtain ⟨hunit_Q, hinv_Q_nn, h1_le_invQ⟩ :=
    isUnit_one_sub_and_inv_nonneg_of_spectralRadius_lt_one (hPc.smul (inv_nonneg.mpr hc.le)) hrQ
  have hV_eq : V = c • (1 - Q) := by
    ext i j; simp only [Q, P, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, smul_eq_mul]; field_simp; ring
  have hc_unit : IsUnit (c • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc.ne'], by simp [smul_smul, hc.ne']⟩, rfl⟩
  have hunit_V : IsUnit V :=
    (show V = (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * (1 - Q) by
      rw [hV_eq, smul_mul_assoc, one_mul]) ▸ hc_unit.mul hunit_Q
  have hVinv_eq : V⁻¹ = c⁻¹ • (1 - Q)⁻¹ := Matrix.inv_eq_left_inv <| by
    rw [hV_eq, smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_Q)]
  refine ⟨hunit_V, hVinv_eq ▸ hinv_Q_nn.smul (inv_nonneg.mpr hc.le),
    c⁻¹, inv_pos.mpr hc, fun x hx i ↦ ?_⟩
  rw [hVinv_eq, Matrix.smul_mulVec]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
  rw [show x i = ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) i by simp]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h1_le_invQ i j) (hx j)

theorem isUnit_of_neg_isMetzler_of_stabilityModulus_neg {m : ℕ} [NeZero m]
    {V : Matrix (Fin m) (Fin m) ℝ} (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) : IsUnit V :=
  (isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hV_metz hV_stab).1

theorem inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg {m : ℕ} [NeZero m]
    {V : Matrix (Fin m) (Fin m) ℝ} (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) : V⁻¹.IsEntrywiseNonneg :=
  (isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hV_metz hV_stab).2.1

theorem matrixSpectralRadius_mul_inv_lt_one_iff {m : ℕ} [NeZero m]
    {F V : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsEntrywiseNonneg) (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    matrixSpectralRadius (F * V⁻¹) < 1 ↔ matrixStabilityModulus (F - V) < 0 := by
  obtain ⟨hV_unit, hVinv_nn, -⟩ :=
    isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hV_metz hV_stab
  have hFVinv_nn : (F * V⁻¹).IsEntrywiseNonneg := hF.mul hVinv_nn
  have hFV_metz : (F - V).IsMetzler :=
    sub_eq_add_neg F V ▸ hF.isMetzler.add hV_metz
  constructor
  · intro hr
    obtain ⟨hunit_1, hinv_1_nn, -⟩ :=
      isUnit_one_sub_and_inv_nonneg_of_spectralRadius_lt_one hFVinv_nn hr
    obtain ⟨u, hu_nn, hu0, heig⟩ := exists_nonneg_eigenvector_of_isMetzler hFV_metz
    set s₀ := matrixStabilityModulus (F - V)
    have hVFu : (V - F) *ᵥ u = (-s₀) • u := by
      rw [show (V - F) *ᵥ u = -((F - V) *ᵥ u) by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, neg_sub], heig, neg_smul]
    let R : Matrix (Fin m) (Fin m) ℝ := V⁻¹ * (1 - F * V⁻¹)⁻¹
    have hR_left : R * (V - F) = 1 := by
      have hVF_eq : (1 - F * V⁻¹) * V = V - F := by
        rw [sub_mul, one_mul, mul_assoc,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit), mul_one]
      dsimp only [R]; rw [← hVF_eq, mul_assoc, ← mul_assoc (1 - F * V⁻¹)⁻¹,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_1), one_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)]
    have hu_eq : u = (-s₀) • (R *ᵥ u) := by
      calc u = (R * (V - F)) *ᵥ u := by rw [hR_left, Matrix.one_mulVec]
        _ = R *ᵥ ((V - F) *ᵥ u) := (Matrix.mulVec_mulVec u R (V - F)).symm
        _ = (-s₀) • (R *ᵥ u) := by rw [hVFu, Matrix.mulVec_smul]
    have hRu_nn : 0 ≤ R *ᵥ u := (hVinv_nn.mul hinv_1_nn).mulVec_nonneg hu_nn
    by_contra hnot; push Not at hnot
    refine hu0 (le_antisymm (fun i ↦ ?_) hu_nn)
    rw [congrFun hu_eq i, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hRu_nn i)
  · intro hs₀
    obtain ⟨hVF_unit, hVFinv_nn, -⟩ :=
      isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg
        (V := V - F) (by simpa [neg_sub] using hFV_metz) (by simpa [neg_sub] using hs₀)
    let Q : Matrix (Fin m) (Fin m) ℝ := 1 + F * (V - F)⁻¹
    have hQ_nn : Q.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_one.add (hF.mul hVFinv_nn)
    have hQ_left : Q * (1 - F * V⁻¹) = 1 := by
      have h1 : 1 - F * V⁻¹ = (V - F) * V⁻¹ := by
        rw [sub_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)]
      have h2 : Q = V * (V - F)⁻¹ := by
        rw [show V * (V - F)⁻¹ = ((V - F) + F) * (V - F)⁻¹ by rw [sub_add_cancel], add_mul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hVF_unit)]
      rw [h1, h2, mul_assoc, ← mul_assoc (V - F)⁻¹,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hVF_unit), one_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)]
    by_contra hge1; push Not at hge1
    obtain ⟨w, hw_nn, hw0, hw_eig⟩ := exists_nonneg_eigenvector_of_nonneg hFVinv_nn
    set r₀ := matrixSpectralRadius (F * V⁻¹)
    have hw_eq : w = (1 - r₀) • (Q *ᵥ w) := by
      have h1w : (1 - F * V⁻¹) *ᵥ w = (1 - r₀) • w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw_eig, sub_smul, one_smul]
      calc w = (Q * (1 - F * V⁻¹)) *ᵥ w := by rw [hQ_left, Matrix.one_mulVec]
        _ = Q *ᵥ ((1 - F * V⁻¹) *ᵥ w) := (Matrix.mulVec_mulVec w Q (1 - F * V⁻¹)).symm
        _ = (1 - r₀) • (Q *ᵥ w) := by rw [h1w, Matrix.mulVec_smul]
    have hQw_nn : 0 ≤ Q *ᵥ w := hQ_nn.mulVec_nonneg hw_nn
    refine hw0 (le_antisymm (fun i ↦ ?_) hw_nn)
    rw [congrFun hw_eq i, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hQw_nn i)

theorem one_lt_matrixSpectralRadius_mul_inv_iff {m : ℕ} [NeZero m]
    {F V : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsEntrywiseNonneg) (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    1 < matrixSpectralRadius (F * V⁻¹) ↔ 0 < matrixStabilityModulus (F - V) := by
  obtain ⟨hV_unit, hVinv_nn, δ, hδ, hVinv_lower⟩ :=
    isUnit_and_inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hV_metz hV_stab
  have hFVinv_nn : (F * V⁻¹).IsEntrywiseNonneg := hF.mul hVinv_nn
  constructor
  · intro hr1; by_contra hs_le; push Not at hs_le
    obtain ⟨w, hw_nn, hw0, hw_eig⟩ := exists_nonneg_eigenvector_of_nonneg hFVinv_nn
    set r₀ := matrixSpectralRadius (F * V⁻¹)
    set q : ℝ := (1 + r₀) / 2 with hq_def
    have hcont_inv : ContinuousAt (fun ε : ℝ ↦ (V + ε • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) 0 := by
      let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun ε ↦ V + ε • 1
      have hA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
      have hdet_ne : (A 0).det ≠ 0 := by
        simpa [A] using isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit)
      exact (((hA.matrix_det.continuousAt).inv₀ hdet_ne).smul
        hA.matrix_adjugate.continuousAt).congr (Eventually.of_forall fun ε ↦ by
          simp [A, Matrix.inv_def, Ring.inverse_eq_inv'])
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Fin m, 0 < w i →
        q * w i < ((F * (V + ε • 1)⁻¹) *ᵥ w) i := by
      refine eventually_all.mpr fun i ↦ ?_
      by_cases hwi : 0 < w i
      · have hlin : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ (M *ᵥ w) i) := by
          simp only [Matrix.mulVec, dotProduct]; fun_prop
        have hmul : ContinuousAt (fun ε : ℝ ↦ F * (V + ε • 1)⁻¹) 0 :=
          continuousAt_const.mul hcont_inv
        have hlim_i : Tendsto (fun ε : ℝ ↦ ((F * (V + ε • 1)⁻¹) *ᵥ w) i) (𝓝 0)
            (𝓝 (((F * V⁻¹) *ᵥ w) i)) := by
          simpa [Function.comp_def] using (hlin.continuousAt.comp hmul).tendsto
        rw [hw_eig, Pi.smul_apply, smul_eq_mul] at hlim_i
        have hq_lt_r₀ : q < r₀ := by linarith [hq_def]
        filter_upwards [hlim_i.eventually (lt_mem_nhds
          (mul_lt_mul_of_pos_right hq_lt_r₀ hwi))] with ε hε _ using hε
      · exact Eventually.of_forall fun _ h ↦ absurd h hwi
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let ε : ℝ := δ₀ / 2
    have hε_pos : 0 < ε := half_pos hδ₀
    have hε_dist : dist ε 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ₀
    let Vε : Matrix (Fin m) (Fin m) ℝ := V + ε • 1
    have hVε_eq : -Vε = -V + (-ε) • 1 := by ext; simp [Vε]; ring
    have hVε_metz : (-Vε).IsMetzler := by rwa [hVε_eq, Matrix.isMetzler_add_smul_one_iff]
    have hVε_stab : matrixStabilityModulus (-Vε) < 0 := by
      rw [hVε_eq, matrixStabilityModulus_add_smul_one]; linarith
    have hFVε_nn : (F * Vε⁻¹).IsEntrywiseNonneg :=
      hF.mul (inv_nonneg_of_neg_isMetzler_of_stabilityModulus_neg hVε_metz hVε_stab)
    have hq_le_vec : q • w ≤ (F * Vε⁻¹) *ᵥ w := fun i ↦ by
      rcases (hw_nn i).eq_or_lt with hwi0 | hwi_pos
      · have hwi0' : w i = 0 := hwi0.symm
        rw [Pi.smul_apply, smul_eq_mul, hwi0', mul_zero]
        exact hFVε_nn.mulVec_nonneg hw_nn i
      · exact (hball hε_dist i hwi_pos).le
    have hq_le_rad := le_matrixSpectralRadius_of_smul_le_mulVec hFVε_nn hw_nn hw0 hq_le_vec
    have hs_Vε : matrixStabilityModulus (F - Vε) < 0 := by
      rw [show F - Vε = (F - V) + (-ε) • 1 by ext; simp [Vε]; ring,
        matrixStabilityModulus_add_smul_one]; linarith
    linarith [(matrixSpectralRadius_mul_inv_lt_one_iff hF hVε_metz hVε_stab).mpr hs_Vε, hq_def]
  · intro hs₀
    set s₀ := matrixStabilityModulus (F - V)
    let V' : Matrix (Fin m) (Fin m) ℝ := V + s₀ • 1
    have hV'_eq : -V' = -V + (-s₀) • 1 := by ext; simp [V']; ring
    have hV'_metz : (-V').IsMetzler := by rwa [hV'_eq, Matrix.isMetzler_add_smul_one_iff]
    have hV'_stab : matrixStabilityModulus (-V') < 0 := by
      rw [hV'_eq, matrixStabilityModulus_add_smul_one]; linarith
    have hV'_unit := isUnit_of_neg_isMetzler_of_stabilityModulus_neg hV'_metz hV'_stab
    have hFV'_metz : (F - V').IsMetzler :=
      sub_eq_add_neg F V' ▸ hF.isMetzler.add hV'_metz
    have hFV'_stab : matrixStabilityModulus (F - V') = 0 := by
      rw [show F - V' = (F - V) + (-s₀) • 1 by ext; simp [V']; ring,
        matrixStabilityModulus_add_smul_one]; linarith
    obtain ⟨u, hu_nn, hu0, hu_eig⟩ := exists_nonneg_eigenvector_of_isMetzler hFV'_metz
    rw [hFV'_stab, zero_smul, Matrix.sub_mulVec, sub_eq_zero] at hu_eig
    let w' : Fin m → ℝ := F *ᵥ u
    have hw'_ne : w' ≠ 0 := fun h0 ↦ hu0 <| by
      have hV'u : V' *ᵥ u = 0 := hu_eig.symm.trans h0
      calc u = (V'⁻¹ * V') *ᵥ u := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV'_unit),
              Matrix.one_mulVec]
        _ = V'⁻¹ *ᵥ (V' *ᵥ u) := (Matrix.mulVec_mulVec u V'⁻¹ V').symm
        _ = 0 := by rw [hV'u, Matrix.mulVec_zero]
    have hVinv_w' : (1 + s₀ * δ) • u ≤ V⁻¹ *ᵥ w' := by
      have hrew : V⁻¹ *ᵥ w' = u + s₀ • (V⁻¹ *ᵥ u) := by
        dsimp only [w']; rw [hu_eig]; dsimp only [V']
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit),
          Matrix.one_mulVec, Matrix.mulVec_smul]
      rw [hrew]; intro i; have hlow := hVinv_lower u hu_nn i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlow ⊢; nlinarith
    have hcollatz : (1 + s₀ * δ) • w' ≤ (F * V⁻¹) *ᵥ w' := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      intro i; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hVinv_w' j) (hF i j)
    linarith [le_matrixSpectralRadius_of_smul_le_mulVec hFVinv_nn (hF.mulVec_nonneg hu_nn) hw'_ne
      hcollatz, mul_pos hs₀ hδ]

theorem matrixSpectralRadius_mul_inv_eq_one_iff {m : ℕ} [NeZero m]
    {F V : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsEntrywiseNonneg) (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    matrixSpectralRadius (F * V⁻¹) = 1 ↔ matrixStabilityModulus (F - V) = 0 := by
  have hlt := matrixSpectralRadius_mul_inv_lt_one_iff hF hV_metz hV_stab
  have hgt := one_lt_matrixSpectralRadius_mul_inv_iff hF hV_metz hV_stab
  constructor <;> intro h
  · rcases lt_trichotomy (matrixStabilityModulus (F - V)) 0 with h1 | h1 | h1
    · exact absurd (hlt.mpr h1) (by linarith)
    · exact h1
    · exact absurd (hgt.mpr h1) (by linarith)
  · rcases lt_trichotomy (matrixSpectralRadius (F * V⁻¹)) 1 with h1 | h1 | h1
    · exact absurd (hlt.mp h1) (by linarith)
    · exact h1
    · exact absurd (hgt.mp h1) (by linarith)

/-- **Driessche–Watmough ODE sign theorem (`SignType.sign` form)** ($m \ge 1$). -/
theorem sign_matrixSpectralRadius_mul_inv_sub_one_eq {m : ℕ} [NeZero m]
    {F V : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsEntrywiseNonneg) (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    SignType.sign (matrixSpectralRadius (F * V⁻¹) - 1) =
      SignType.sign (matrixStabilityModulus (F - V)) := by
  rcases lt_trichotomy (matrixStabilityModulus (F - V)) 0 with hs | hs | hs
  · rw [sign_neg (sub_neg.mpr ((matrixSpectralRadius_mul_inv_lt_one_iff hF hV_metz hV_stab).mpr
      hs)), sign_neg hs]
  · rw [sub_eq_zero.mpr ((matrixSpectralRadius_mul_inv_eq_one_iff hF hV_metz hV_stab).mpr hs), hs,
      sign_zero]
  · rw [sign_pos (sub_pos.mpr ((one_lt_matrixSpectralRadius_mul_inv_iff hF hV_metz hV_stab).mpr
      hs)), sign_pos hs]

/-- **Driessche–Watmough ODE sign theorem (`Real.sign` form)** ($m \ge 1$). -/
theorem realSign_matrixSpectralRadius_mul_inv_sub_one_eq {m : ℕ} [NeZero m]
    {F V : Matrix (Fin m) (Fin m) ℝ} (hF : F.IsEntrywiseNonneg) (hV_metz : (-V).IsMetzler)
    (hV_stab : matrixStabilityModulus (-V) < 0) :
    Real.sign (matrixSpectralRadius (F * V⁻¹) - 1) =
      Real.sign (matrixStabilityModulus (F - V)) := by
  rcases lt_trichotomy (matrixStabilityModulus (F - V)) 0 with hs | hs | hs
  · rw [Real.sign_of_neg (sub_neg.mpr ((matrixSpectralRadius_mul_inv_lt_one_iff hF hV_metz
      hV_stab).mpr hs)), Real.sign_of_neg hs]
  · rw [sub_eq_zero.mpr ((matrixSpectralRadius_mul_inv_eq_one_iff hF hV_metz hV_stab).mpr hs), hs,
      Real.sign_zero]
  · rw [Real.sign_of_pos (sub_pos.mpr ((one_lt_matrixSpectralRadius_mul_inv_iff hF hV_metz
      hV_stab).mpr hs)), Real.sign_of_pos hs]

end Papers.arxiv_2302_12613
