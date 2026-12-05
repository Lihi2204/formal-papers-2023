module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See Papers/arxiv_2308_06478/README.md.
-/

public import Papers.arxiv_2308_06478.OperatorMeans

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Multivariate Weighted Power Means and the Karcher Mean

Section 3.2 (bivariate power mean, Example 4: multivariate weighted power mean, and Example 5:
multivariate Karcher mean) and Corollary 1 limit properties of Shih-Yu Chang, *Tail bounds for
Multivariate Random Tensor Means*
(`arXiv:2308.06478v1`).

## Main declarations

- `karcherMean`, `karcherMean_def`, `existsUnique_posDef_karcher_eq`, `karcherMean_posDef`,
  `karcherMean_eq_zero`, `eq_karcherMean_of_posDef_eq`, `re_det_karcherMean`,
  `adjointMean_karcherMean`, `isMultivarKuboAndoMean_karcherMean`, `measurable_karcherMean_ite`.
- `weightedPowerMean`, `weightedPowerMean_def`, `weightedPowerMean_zero`,
  `weightedPowerMean_of_pos`, `weightedPowerMean_of_neg`, `weightedPowerMean_one`,
  `weightedPowerMean_neg_one`.
- `weightedPowerMean_posDef_of_mem_Ioc`, `weightedPowerMean_eq_weightedArithMean`,
  `eq_weightedPowerMean_of_posDef_arith_eq`, `sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc`,
  `isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc`, `weightedPowerMean_posDef_of_mem_Ico`,
  `weightedPowerMean_eq_weightedHarmMean`, `eq_weightedPowerMean_of_posDef_harm_eq`,
  `weightedPowerMean_neg_eq_adjointMean`, `isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ico`.
- `weightedPowerMean_neg_le_karcherMean`, `karcherMean_le_weightedPowerMean_pos`,
  `weightedPowerMean_mono`, `weightedPowerMean_posDef`,
  `weightedPowerMean_neg_eq_adjointMean_of_mem_Icc`, `isMultivarKuboAndoMean_weightedPowerMean`,
  `measurable_weightedPowerMean_ite`.
- `tendsto_weightedPowerMean_nhdsWithin_zero_right`,
  `tendsto_weightedPowerMean_neg_nhdsWithin_zero_right`, `tendsto_weightedPowerMean_nhds_zero`,
  `tendsto_eigMin_weightedPowerMean_nhdsWithin_zero_right`,
  `tendsto_eigMax_weightedPowerMean_neg_nhdsWithin_zero_right`,
  `monotoneOn_eigMin_weightedPowerMean`, `antitoneOn_eigMax_weightedPowerMean_neg`.

## Source correspondence

- `\label{eq:bivaraite power mean def}`: `Matrix.weightedGeometricMean`,
  `kuboAndoMean_rpow_eq_weightedGeometricMean`.
- `\label{exp:weighted power mean}`,
  `\label{eq2:exp:weighted power mean}` (Example 4): `weightedPowerMean`,
  `weightedPowerMean_eq_weightedArithMean`, `weightedPowerMean_eq_weightedHarmMean`,
  `weightedPowerMean_neg_eq_adjointMean`, `weightedPowerMean_mono`,
  `isMultivarKuboAndoMean_weightedPowerMean`.
- `\label{exp:Karcher mean}`, `\label{eq1:exp:Karcher mean}` (Example 5):
  `karcherMean`, `existsUnique_posDef_karcher_eq`, `karcherMean_posDef`, `karcherMean_eq_zero`,
  `weightedPowerMean_neg_le_karcherMean`, `karcherMean_le_weightedPowerMean_pos`,
  `isMultivarKuboAndoMean_karcherMean`.
- `\label{eq5:cor:3.4}`, `\label{eq6:cor:3.4}`:
  `tendsto_eigMin_weightedPowerMean_nhdsWithin_zero_right`,
  `tendsto_eigMax_weightedPowerMean_neg_nhdsWithin_zero_right`,
  `monotoneOn_eigMin_weightedPowerMean`, `antitoneOn_eigMax_weightedPowerMean_neg`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder
namespace Papers.arxiv_2308_06478

/-! ### Square-Root Sandwiches, Functional Calculus, and Loewner Convergence Helpers -/

section Helpers
private lemma real_smul_le_smul {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℂ}
    (h : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)
private lemma matrix_add_le_add_left {n : Type*} (C : Matrix n n ℂ) {A B : Matrix n n ℂ}
    (h : A ≤ B) : C + A ≤ C + B :=
  Matrix.le_iff.mpr (by simpa only [add_sub_add_left_eq_sub] using Matrix.le_iff.mp h)
private lemma conj_le_conj_hermitian {m : Type*} [Fintype m] {C A B : Matrix m m ℂ}
    (hC : C.IsHermitian) (hAB : A ≤ B) : C * A * C ≤ C * B * C :=
  Matrix.le_iff.mpr ((show C * B * C - C * A * C = C * (B - A) * Cᴴ by
    rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same C)
private lemma posDef_conj_hermitian {m : Type*} [Fintype m] {C A : Matrix m m ℂ}
    (hC : C.PosDef) (hA : A.PosDef) : (C * A * C).PosDef := by
  classical
  exact (show C * A * C = Cᴴ * A * C by rw [hC.isHermitian.eq]) ▸
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC.isUnit)
private lemma concaveOn_le_map_sum {ι n : Type*} {s : Set (Matrix n n ℂ)}
    {f : Matrix n n ℂ → Matrix n n ℂ} (hf : ConcaveOn ℝ s f) {t : Finset ι} (ht : t.Nonempty)
    {v : ι → ℝ} (hv : ∀ i ∈ t, 0 < v i) {p : ι → Matrix n n ℂ} (hp : ∀ i ∈ t, p i ∈ s) :
    (∑ i ∈ t, v i)⁻¹ • (∑ i ∈ t, v i • p i) ∈ s ∧
      (∑ i ∈ t, v i)⁻¹ • (∑ i ∈ t, v i • f (p i)) ≤
        f ((∑ i ∈ t, v i)⁻¹ • (∑ i ∈ t, v i • p i)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sum_singleton, inv_smul_smul₀ (hv i (Finset.mem_singleton_self i)).ne']
    exact ⟨hp i (Finset.mem_singleton_self i), le_rfl⟩
  | cons i u hiu hu ih =>
    have hvi : 0 < v i := hv i (Finset.mem_cons_self i u)
    have hvu : ∀ j ∈ u, 0 < v j := fun j hj ↦ hv j (Finset.mem_cons_of_mem hj)
    obtain ⟨hq_mem, hq_le⟩ := ih hvu fun j hj ↦ hp j (Finset.mem_cons_of_mem hj)
    let S : ℝ := ∑ j ∈ u, v j; have hS : 0 < S := Finset.sum_pos hvu hu
    let T : ℝ := v i + S; have hT : 0 < T := add_pos hvi hS
    have hab : v i / T + S / T = 1 := by rw [← add_div, div_self hT.ne']
    have hcomb : ∀ g : ι → Matrix n n ℂ,
        (v i + ∑ j ∈ u, v j)⁻¹ • (v i • g i + ∑ j ∈ u, v j • g j) =
          (v i / T) • g i + (S / T) • (S⁻¹ • ∑ j ∈ u, v j • g j) := fun g ↦ by
      change T⁻¹ • (v i • g i + ∑ j ∈ u, v j • g j) = _
      rw [smul_add, smul_smul, smul_smul]; congr 1
      · congr 1; field_simp [hT.ne']
      · congr 1; field_simp [hS.ne', hT.ne']
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, hcomb p, hcomb (fun j ↦ f (p j))]
    have hstep1 := matrix_add_le_add_left ((v i / T) • f (p i))
      (real_smul_le_smul (div_pos hS hT).le hq_le)
    have hstep2 := hf.2 (hp i (Finset.mem_cons_self i u)) hq_mem (div_pos hvi hT).le
      (div_pos hS hT).le hab
    exact ⟨hf.1 (hp i (Finset.mem_cons_self i u)) hq_mem (div_pos hvi hT).le
      (div_pos hS hT).le hab, hstep1.trans hstep2⟩
private lemma tendsto_of_antitone_loewner {n : Type*} [Finite n] {Y : ℕ → Matrix n n ℂ}
    {B : Matrix n n ℂ} (hanti : Antitone Y) (hbdd : ∀ m, B ≤ Y m) :
    ∃ Y₀ : Matrix n n ℂ, Tendsto Y atTop (𝓝 Y₀) ∧ ∀ m, B ≤ Y₀ ∧ Y₀ ≤ Y m := by
  cases nonempty_fintype n
  have hY_mem : ∀ m, Y m ∈ Set.Icc B (Y 0) := fun m ↦ ⟨hbdd m, hanti (Nat.zero_le m)⟩
  obtain ⟨Y₀, hY₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hY_mem
  have hY₀_le : ∀ k, Y₀ ≤ Y k := fun k ↦ le_of_tendsto hφ_lim <| by
    filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop k)] with r hr
      using hanti hr
  refine ⟨Y₀, tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_, fun m ↦ ⟨hY₀_mem.1, hY₀_le m⟩⟩
  obtain ⟨L, -, χ, hχ_mono, hχ_lim⟩ := isCompact_Icc.tendsto_subseq (fun s ↦ hY_mem (ψ s))
  have hY₀_L : Y₀ ≤ L := ge_of_tendsto' hχ_lim fun s ↦ hY₀_le (ψ (χ s))
  have hL_φ : ∀ r, L ≤ Y (φ r) := fun r ↦ le_of_tendsto hχ_lim <| by
    filter_upwards [(hψ.comp hχ_mono.tendsto_atTop).eventually (eventually_ge_atTop (φ r))]
      with s hs using hanti hs
  exact ⟨χ, le_antisymm (ge_of_tendsto' hφ_lim hL_φ) hY₀_L ▸ hχ_lim⟩
private lemma tendsto_of_monotone_loewner {n : Type*} [Finite n] {Y : ℕ → Matrix n n ℂ}
    {B : Matrix n n ℂ} (hmono : Monotone Y) (hbdd : ∀ m, Y m ≤ B) :
    ∃ Y₀ : Matrix n n ℂ, Tendsto Y atTop (𝓝 Y₀) ∧ ∀ m, Y m ≤ Y₀ ∧ Y₀ ≤ B := by
  obtain ⟨Z₀, hZ₀_lim, hZ₀_bounds⟩ :=
    tendsto_of_antitone_loewner (fun _ _ hij ↦ neg_le_neg (hmono hij)) fun m ↦ neg_le_neg (hbdd m)
  exact ⟨-Z₀, by simpa using hZ₀_lim.neg,
    fun m ↦ ⟨le_neg.mp (hZ₀_bounds m).2, neg_le.mp (hZ₀_bounds m).1⟩⟩

section FintypeHelpers
variable {m : Type*} [Fintype m] [DecidableEq m]
private lemma posDef_sqrt_inv_conj {X A : Matrix m m ℂ} (hX : X.PosDef) (hA : A.PosDef) :
    (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹).PosDef :=
  posDef_conj_hermitian (by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)) hA
private lemma sqrt_mul_sqrt_inv {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X * CFC.sqrt X⁻¹ = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    add_neg_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_mul_sqrt {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * CFC.sqrt X = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    neg_add_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_conj_self {X : Matrix m m ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * X * CFC.sqrt X⁻¹ = 1 := by
  conv_lhs => enter [1, 2]; rw [← CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (CFC.sqrt X), sqrt_inv_mul_sqrt hX, Matrix.one_mul,
    sqrt_mul_sqrt_inv hX]
private lemma sqrt_conj_sqrt_inv_conj {X : Matrix m m ℂ} (hX : X.PosDef) (A : Matrix m m ℂ) :
    CFC.sqrt X * (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) * CFC.sqrt X = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sqrt_mul_sqrt_inv hX, Matrix.one_mul,
    Matrix.mul_assoc, sqrt_inv_mul_sqrt hX, Matrix.mul_one]
private lemma sqrt_inv_conj_sqrt_conj {X : Matrix m m ℂ} (hX : X.PosDef) (A : Matrix m m ℂ) :
    CFC.sqrt X⁻¹ * (CFC.sqrt X * A * CFC.sqrt X) * CFC.sqrt X⁻¹ = A := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sqrt_inv_mul_sqrt hX, Matrix.one_mul,
    Matrix.mul_assoc, sqrt_mul_sqrt_inv hX, Matrix.mul_one]
private lemma inv_sqrt_inv_conj {X Y : Matrix m m ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹)⁻¹ = CFC.sqrt X * Y⁻¹ * CFC.sqrt X :=
  Matrix.inv_eq_right_inv <| by
    have hYinv := Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit)
    calc _ = CFC.sqrt X⁻¹ * (Y * ((CFC.sqrt X⁻¹ * CFC.sqrt X) * Y⁻¹)) * CFC.sqrt X := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [sqrt_inv_mul_sqrt hX, Matrix.one_mul, hYinv, Matrix.mul_one,
            sqrt_inv_mul_sqrt hX]
private lemma conj_sum_cfc_eq_weightedArithMean {k : ℕ} (w : Fin k → ℝ) (g : ℝ → ℝ)
    (X : Matrix m m ℂ) (A : Fin k → Matrix m m ℂ) :
    CFC.sqrt X * (∑ i, w i • cfc g (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹)) * CFC.sqrt X =
      weightedArithMean w (fun i ↦ kuboAndoMean g X (A i)) := by
  rw [weightedArithMean_apply, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, kuboAndoMean_def]
private lemma cfc_smul_one (f : ℝ → ℝ) (c : ℝ) :
    cfc f (c • (1 : Matrix m m ℂ)) = f c • (1 : Matrix m m ℂ) := by
  simpa [Algebra.algebraMap_eq_smul_one] using cfc_algebraMap (A := Matrix m m ℂ) c f
private lemma cfc_const_eq_smul_one {S : Matrix m m ℂ} (hS : S.PosDef) (r : ℝ) :
    cfc (fun _ : ℝ ↦ r) S = r • (1 : Matrix m m ℂ) := by
  rw [cfc_const r S hS.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
private lemma cfc_le_cfc_of_posDef {S : Matrix m m ℂ} (hS : S.PosDef) {f g : ℝ → ℝ}
    (h : ∀ x ∈ spectrum ℝ S, f x ≤ g x) : cfc f S ≤ cfc g S :=
  (cfc_le_iff f g S (S.finite_real_spectrum.continuousOn _)
    (S.finite_real_spectrum.continuousOn _) hS.isHermitian.isSelfAdjoint).mpr h
private lemma cfc_posDef_inv_eq {M : Matrix m m ℂ} (hM : M.PosDef) (f : ℝ → ℝ) :
    cfc f M⁻¹ = cfc (fun x ↦ f x⁻¹) M := by
  let u : (Matrix m m ℂ)ˣ := hM.isUnit.unit
  have hu : (u : Matrix m m ℂ) = M := IsUnit.unit_spec hM.isUnit
  have hu_inv : (↑u⁻¹ : Matrix m m ℂ) = M⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← hu, Units.mul_inv])).symm
  have hinv : M⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) M := by
    rw [← hu_inv, ← hu]; exact (cfc_inv_id (R := ℝ) u (hu ▸ hM.isHermitian.isSelfAdjoint)).symm
  rw [hinv, ← cfc_comp f (fun x : ℝ ↦ x⁻¹) M hM.isHermitian.isSelfAdjoint
    ((M.finite_real_spectrum.image _).continuousOn f) (M.finite_real_spectrum.continuousOn _)]; rfl
private lemma cfc_log_inv {M : Matrix m m ℂ} (hM : M.PosDef) :
    cfc Real.log M⁻¹ = -cfc Real.log M := by
  rw [cfc_posDef_inv_eq hM Real.log, ← neg_one_smul ℝ (cfc Real.log M),
    ← cfc_const_mul (-1) Real.log M (M.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x _ ↦ by rw [Real.log_inv, neg_one_mul]
private lemma continuousAt_posDef_inv {P : Matrix m m ℂ} (hP : P.PosDef) :
    ContinuousAt (fun M : Matrix m m ℂ ↦ M⁻¹) P :=
  continuousAt_id.matrix_inv fun h0 ↦ by
    have hp := (RCLike.pos_iff.mp hP.det_pos).1
    change P.det = 0 at h0; rw [h0] at hp; exact lt_irrefl 0 hp
open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_nonneg_of_le {D B : Matrix m m ℂ} (h0D : 0 ≤ D) (hDB : D ≤ B) :
    ‖D‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty m with hE | hNE
  · rw [Subsingleton.elim D B]
  · have hD : D.PosSemidef := nonneg_iff_posSemidef.mp h0D
    have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (h0D.trans hDB)
    rw [hD.l2_opNorm_eq_eigenvalues₀_zero, hB.l2_opNorm_eq_eigenvalues₀_zero,
      ← eigMax_eq_eigenvalues₀ hD.isHermitian, ← eigMax_eq_eigenvalues₀ hB.isHermitian]
    exact eigMax_mono hD.isHermitian hDB
end FintypeHelpers
end Helpers

/-! ### Definitions of the Karcher Mean and Multivariate Weighted Power Mean -/

section Defs
/-- **Example 5**: The multivariate Karcher (Riemannian geometric)
mean $\mathfrak{G}_w(A_1, \ldots, A_k)$, defined as the unique positive definite solution $X$ to
$\sum_i w_i \log(X^{-1/2} A_i X^{-1/2}) = 0$ when such a unique solution exists, and `1` otherwise.
-/
def karcherMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  @dite _
    (∃! X : Matrix n n ℂ, X.PosDef ∧
      ∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹) = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 1)
lemma karcherMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) :
    karcherMean w A =
      @dite _
        (∃! X : Matrix n n ℂ, X.PosDef ∧
          ∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹) = 0)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h.exists) (fun _ ↦ 1) := by rfl
/-- **Example 4**: The unified multivariate weighted power mean
$\mathfrak{P}_{w,q}(A_1, \ldots, A_k)$: deformed weighted arithmetic mean ($q > 0$), deformed
weighted harmonic mean ($q < 0$), and `karcherMean w A` ($q = 0$). -/
def weightedPowerMean {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (q : ℝ) (A : Fin k → Matrix n n ℂ) : Matrix n n ℂ :=
  if 0 < q then deformedMean (weightedArithMean w) (fun x ↦ x ^ q) A
  else if q < 0 then deformedMean (weightedHarmMean w) (fun x ↦ x ^ (-q)) A
  else karcherMean w A
lemma weightedPowerMean_def {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (q : ℝ) (A : Fin k → Matrix n n ℂ) :
    weightedPowerMean w q A =
      if 0 < q then deformedMean (weightedArithMean w) (fun x ↦ x ^ q) A
      else if q < 0 then deformedMean (weightedHarmMean w) (fun x ↦ x ^ (-q)) A
      else karcherMean w A := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
@[simp, grind =] theorem weightedPowerMean_zero (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) :
    weightedPowerMean w 0 A = karcherMean w A := by simp [weightedPowerMean_def]
/-- For `0 < q`, `weightedPowerMean w q A = deformedMean (weightedArithMean w) (· ^ q) A`. -/
theorem weightedPowerMean_of_pos (w : Fin k → ℝ) {q : ℝ} (hq : 0 < q)
    (A : Fin k → Matrix n n ℂ) :
    weightedPowerMean w q A = deformedMean (weightedArithMean w) (fun x ↦ x ^ q) A := by
  simp [weightedPowerMean_def, hq]
/-- For `q < 0`, `weightedPowerMean w q A = deformedMean (weightedHarmMean w) (· ^ (-q)) A`. -/
theorem weightedPowerMean_of_neg (w : Fin k → ℝ) {q : ℝ} (hq : q < 0)
    (A : Fin k → Matrix n n ℂ) :
    weightedPowerMean w q A = deformedMean (weightedHarmMean w) (fun x ↦ x ^ (-q)) A := by
  simp [weightedPowerMean_def, hq, not_lt_of_gt hq]

variable [NeZero k]
/-- At `q = 1`, `weightedPowerMean w 1 A = weightedArithMean w A` on positive definite tuples. -/
theorem weightedPowerMean_one {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w 1 A = weightedArithMean w A := by
  have hM := isMultivarKuboAndoMean_weightedArithMean (n := n) hw
  have hX : (weightedArithMean w A).PosDef := hM.posDef hA
  rw [weightedPowerMean_of_pos w zero_lt_one A]; symm
  refine eq_deformedMean_of_posDef_eq hM (isKuboAndoRepFun_rpow ⟨zero_le_one, le_rfl⟩)
    (isNonConstantRepFun_rpow one_ne_zero) hA hX ?_
  congr 1; ext1 i
  rw [kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) 1,
    hX.weightedGeometricMean_one (hA i).posSemidef]
/-- At `q = -1`, `weightedPowerMean w (-1) A = weightedHarmMean w A` on positive definite tuples. -/
theorem weightedPowerMean_neg_one {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-1) A = weightedHarmMean w A := by
  have hM := isMultivarKuboAndoMean_weightedHarmMean (n := n) hw
  have hX : (weightedHarmMean w A).PosDef := hM.posDef hA
  rw [weightedPowerMean_of_neg w (by norm_num : (-1 : ℝ) < 0) A, neg_neg]; symm
  refine eq_deformedMean_of_posDef_eq hM (isKuboAndoRepFun_rpow ⟨zero_le_one, le_rfl⟩)
    (isNonConstantRepFun_rpow one_ne_zero) hA hX ?_
  congr 1; ext1 i
  rw [kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) 1,
    hX.weightedGeometricMean_one (hA i).posSemidef]
end Defs

/-! ### Example 4: Weighted Power Mean Properties (`q ≠ 0`) -/

section Example4PowerMean
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]

/-- Positive definiteness of `weightedPowerMean w q A` for `q ∈ Ioc (0 : ℝ) 1`. -/
theorem weightedPowerMean_posDef_of_mem_Ioc {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (weightedPowerMean w q A).PosDef := by
  rw [weightedPowerMean_of_pos w hq.1 A]
  exact deformedMean_posDef (isMultivarKuboAndoMean_weightedArithMean hw)
    (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne') hA
/-- **Example 4**: Fixed-point equation
$X = \mathfrak{M}_{A,w}(X \#_q A_1, \ldots, X \#_q A_k)$ for `q ∈ Ioc (0 : ℝ) 1`. -/
theorem weightedPowerMean_eq_weightedArithMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w q A =
      weightedArithMean w (fun i ↦ weightedGeometricMean q (weightedPowerMean w q A) (A i)) := by
  have hX := weightedPowerMean_posDef_of_mem_Ioc hw hq hA
  conv_lhs =>
    rw [weightedPowerMean_of_pos w hq.1 A,
      deformedMean_eq (isMultivarKuboAndoMean_weightedArithMean hw)
        (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne') hA]
  rw [← weightedPowerMean_of_pos w hq.1 A]; congr 1; ext1 i
  exact kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) q
/-- Uniqueness characterization of `weightedPowerMean w q A` for `q ∈ Ioc (0 : ℝ) 1`. -/
theorem eq_weightedPowerMean_of_posDef_arith_eq {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef)
    (hfix : X = weightedArithMean w (fun i ↦ weightedGeometricMean q X (A i))) :
    X = weightedPowerMean w q A := by
  rw [weightedPowerMean_of_pos w hq.1 A]
  refine eq_deformedMean_of_posDef_eq (isMultivarKuboAndoMean_weightedArithMean hw)
    (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne') hA hX ?_
  conv_lhs => rw [hfix]
  congr 1; ext1 i; exact (kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) q).symm
/-- Normalized power-sum identity $\sum_i w_i (X^{-1/2} A_i X^{-1/2})^q = I$ for
`X = weightedPowerMean w q A` and `q ∈ Ioc (0 : ℝ) 1`. -/
theorem sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    ∑ i, w i •
      (CFC.sqrt (weightedPowerMean w q A)⁻¹ * A i * CFC.sqrt (weightedPowerMean w q A)⁻¹) ^ q =
      1 := by
  set X : Matrix n n ℂ := weightedPowerMean w q A
  have hX : X.PosDef := weightedPowerMean_posDef_of_mem_Ioc hw hq hA
  have hfix : X = weightedArithMean w (fun i ↦ kuboAndoMean (fun x : ℝ ↦ x ^ q) X (A i)) := by
    dsimp only [X]; rw [weightedPowerMean_of_pos w hq.1 A]
    exact deformedMean_eq (isMultivarKuboAndoMean_weightedArithMean hw)
      (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne') hA
  rw [← conj_sum_cfc_eq_weightedArithMean] at hfix
  have hconj := congrArg (fun M ↦ CFC.sqrt X⁻¹ * M * CFC.sqrt X⁻¹) hfix
  rw [sqrt_inv_conj_self hX, sqrt_inv_conj_sqrt_conj hX, eq_comm] at hconj
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hconj
  rw [CFC.rpow_eq_cfc_real (posDef_sqrt_inv_conj hX (hA i)).posSemidef.nonneg]
/-- **Example 4**: For `q ∈ Ioc (0 : ℝ) 1`,
`weightedPowerMean w q` satisfies `IsMultivarKuboAndoMean`. -/
theorem isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    IsMultivarKuboAndoMean (weightedPowerMean w q : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  rw [show (weightedPowerMean w q : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) =
    deformedMean (weightedArithMean w) (fun x ↦ x ^ q) from
      funext (weightedPowerMean_of_pos w hq.1)]
  exact isMultivarKuboAndoMean_deformedMean (isMultivarKuboAndoMean_weightedArithMean hw)
    (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne')
/-- Positive definiteness of `weightedPowerMean w q A` for `q ∈ Ico (-1 : ℝ) 0`. -/
theorem weightedPowerMean_posDef_of_mem_Ico {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (weightedPowerMean w q A).PosDef := by
  rw [weightedPowerMean_of_neg w hq.2 A]
  exact deformedMean_posDef (isMultivarKuboAndoMean_weightedHarmMean hw)
    (isKuboAndoRepFun_rpow ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    (isNonConstantRepFun_rpow (neg_ne_zero.mpr hq.2.ne)) hA
/-- **Example 4**: Fixed-point equation
$X = \mathfrak{M}_{H,w}(X \#_{-q} A_1, \ldots, X \#_{-q} A_k)$ for `q ∈ Ico (-1 : ℝ) 0`. -/
theorem weightedPowerMean_eq_weightedHarmMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w q A =
      weightedHarmMean w
        (fun i ↦ weightedGeometricMean (-q) (weightedPowerMean w q A) (A i)) := by
  have hX := weightedPowerMean_posDef_of_mem_Ico hw hq hA
  conv_lhs =>
    rw [weightedPowerMean_of_neg w hq.2 A,
      deformedMean_eq (isMultivarKuboAndoMean_weightedHarmMean hw)
        (isKuboAndoRepFun_rpow ⟨by linarith [hq.2], by linarith [hq.1]⟩)
        (isNonConstantRepFun_rpow (neg_ne_zero.mpr hq.2.ne)) hA]
  rw [← weightedPowerMean_of_neg w hq.2 A]; congr 1; ext1 i
  exact kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) (-q)
/-- Uniqueness characterization of `weightedPowerMean w q A` for `q ∈ Ico (-1 : ℝ) 0`. -/
theorem eq_weightedPowerMean_of_posDef_harm_eq {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef)
    (hfix : X = weightedHarmMean w (fun i ↦ weightedGeometricMean (-q) X (A i))) :
    X = weightedPowerMean w q A := by
  rw [weightedPowerMean_of_neg w hq.2 A]
  refine eq_deformedMean_of_posDef_eq (isMultivarKuboAndoMean_weightedHarmMean hw)
    (isKuboAndoRepFun_rpow ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    (isNonConstantRepFun_rpow (neg_ne_zero.mpr hq.2.ne)) hA hX ?_
  conv_lhs => rw [hfix]
  congr 1; ext1 i; exact (kuboAndoMean_rpow_eq_weightedGeometricMean hX (hA i) (-q)).symm
/-- **Example 4**: Adjoint duality
$\mathfrak{P}_{w,-q}(A) = \mathfrak{P}_{w,q}^*(A)$ for `0 < q ≤ 1`. -/
theorem weightedPowerMean_neg_eq_adjointMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-q) A = adjointMean (weightedPowerMean w q) A := by
  have hg : IsKuboAndoRepFun (fun x : ℝ ↦ x ^ q) := isKuboAndoRepFun_rpow ⟨hq0.le, hq1⟩
  have hg_nc : IsNonConstantRepFun (fun x : ℝ ↦ x ^ q) := isNonConstantRepFun_rpow hq0.ne'
  have hHarm := isMultivarKuboAndoMean_weightedHarmMean (n := n) hw
  have hadj := adjointMean_deformedMean (isMultivarKuboAndoMean_weightedArithMean hw) hg hg_nc hA
  rw [← weightedHarmMean_eq_adjointMean] at hadj
  have hY_pd := deformedMean_posDef hHarm (isKuboAndoRepFun_adjointRepFun hg)
    (isNonConstantRepFun_adjointRepFun hg_nc) hA
  have hY_eq := deformedMean_eq hHarm (isKuboAndoRepFun_adjointRepFun hg)
    (isNonConstantRepFun_adjointRepFun hg_nc) hA
  have hcongr : deformedMean (weightedHarmMean w) (adjointRepFun (fun x ↦ x ^ q)) A =
      deformedMean (weightedHarmMean w) (fun x ↦ x ^ q) A := by
    refine eq_deformedMean_of_posDef_eq hHarm hg hg_nc hA hY_pd ?_
    conv_lhs => rw [hY_eq]
    congr 1; ext1 i; rw [kuboAndoMean_def, kuboAndoMean_def]; congr 2
    refine cfc_congr fun x hx ↦ ?_
    have hx_pos := (posDef_sqrt_inv_conj hY_pd (hA i)).isStrictlyPositive.spectrum_pos hx
    rw [adjointRepFun_apply, Real.inv_rpow hx_pos.le, inv_inv]
  rw [weightedPowerMean_of_neg w (neg_lt_zero.mpr hq0) A, neg_neg, ← hcongr, ← hadj,
    adjointMean_apply, adjointMean_apply, weightedPowerMean_of_pos w hq0]
/-- **Example 4**: For `q ∈ Ico (-1 : ℝ) 0`,
`weightedPowerMean w q` satisfies `IsMultivarKuboAndoMean`. -/
theorem isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ico {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0) :
    IsMultivarKuboAndoMean (weightedPowerMean w q : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  rw [show (weightedPowerMean w q : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) =
    deformedMean (weightedHarmMean w) (fun x ↦ x ^ (-q)) from
      funext (weightedPowerMean_of_neg w hq.2)]
  exact isMultivarKuboAndoMean_deformedMean (isMultivarKuboAndoMean_weightedHarmMean hw)
    (isKuboAndoRepFun_rpow ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    (isNonConstantRepFun_rpow (neg_ne_zero.mpr hq.2.ne))

private lemma weightedPowerMean_mono_pos {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {r q : ℝ} (hr0 : 0 < r) (hrq : r ≤ q) (hq1 : q ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w r A ≤ weightedPowerMean w q A := by
  obtain ⟨hw_nonneg, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  have hq0 : 0 < q := hr0.trans_le hrq
  set X : Matrix n n ℂ := weightedPowerMean w q A
  have hX : X.PosDef := weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq0, hq1⟩ hA
  let M : Fin k → Matrix n n ℂ := fun i ↦ CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹
  have hM_pd : ∀ i, (M i).PosDef := fun i ↦ posDef_sqrt_inv_conj hX (hA i)
  let S : Fin k → Matrix n n ℂ := fun i ↦ (M i) ^ q
  have hS_pd : ∀ i, (S i).PosDef := fun i ↦ (hM_pd i).rpow_posDef q
  set θ : ℝ := r / q
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr0.le hq0.le, (div_le_one hq0).mpr hrq⟩
  classical
  let t : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < w i
  obtain ⟨i₀, hi₀⟩ := hw.exists_pos
  have ht : t.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hwt_pos : ∀ i ∈ t, 0 < w i := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hw_zero_of_notMem : ∀ i, i ∉ t → w i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
      (hw_nonneg i)
  have hwt_sum : ∑ i ∈ t, w i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hw_zero_of_notMem i hi).trans hw_sum
  have hsum_t : ∀ g : Fin k → Matrix n n ℂ, ∑ i ∈ t, w i • g i = ∑ i, w i • g i := fun g ↦
    Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      rw [hw_zero_of_notMem i hi, zero_smul]
  have hconc := (concaveOn_le_map_sum (isKuboAndoRepFun_rpow hθ).concaveOn_cfc
    ht hwt_pos (fun i _ ↦ hS_pd i)).2
  rw [hwt_sum, inv_one, one_smul, one_smul, hsum_t, hsum_t,
    show ∑ i, w i • S i = 1 from sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc hw ⟨hq0, hq1⟩ hA,
    ← CFC.rpow_eq_cfc_real PosDef.one.posSemidef.nonneg, CFC.one_rpow] at hconc
  have hS_rpow : ∀ i, cfc (fun x : ℝ ↦ x ^ θ) (S i) = cfc (fun x : ℝ ↦ x ^ r) (M i) := fun i ↦ by
    rw [← CFC.rpow_eq_cfc_real (hS_pd i).posSemidef.nonneg,
      CFC.rpow_rpow (M i) q θ (hM_pd i).isStrictlyPositive, mul_div_cancel₀ r hq0.ne',
      CFC.rpow_eq_cfc_real (hM_pd i).posSemidef.nonneg]
  simp only [hS_rpow, M] at hconc
  have hconj := conj_le_conj_hermitian
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian hconc
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg,
    conj_sum_cfc_eq_weightedArithMean] at hconj
  rw [weightedPowerMean_of_pos w hr0 A]
  exact deformedMean_le_of_ge (isMultivarKuboAndoMean_weightedArithMean hw)
    (isKuboAndoRepFun_rpow ⟨hr0.le, hrq.trans hq1⟩) (isNonConstantRepFun_rpow hr0.ne') hA hX hconj
private lemma two_smul_one_le_add_inv {P : Matrix n n ℂ} (hP : P.PosDef) :
    (2 : ℝ) • (1 : Matrix n n ℂ) ≤ P + P⁻¹ := by
  have hrhs : P + P⁻¹ = cfc (fun x : ℝ ↦ x + x⁻¹) P := by
    conv_lhs => enter [1]; rw [← cfc_id' ℝ P hP.isHermitian.isSelfAdjoint]
    conv_lhs => enter [2]; rw [← cfc_id' ℝ P⁻¹ hP.inv.isHermitian.isSelfAdjoint,
      cfc_posDef_inv_eq hP (fun x : ℝ ↦ x)]
    exact (cfc_add (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x⁻¹) (a := P)
      (P.finite_real_spectrum.continuousOn _) (P.finite_real_spectrum.continuousOn _)).symm
  rw [← cfc_const_eq_smul_one hP 2, hrhs]
  refine cfc_le_cfc_of_posDef hP fun x hx ↦ ?_
  have hx_pos := hP.isStrictlyPositive.spectrum_pos hx
  have hsq : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx_pos.le
  have hident : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by field_simp [hx_pos.ne']; ring
  linarith
private lemma weightedPowerMean_neg_le_pos {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-q) A ≤ weightedPowerMean w q A := by
  obtain ⟨hw_nonneg, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  set X : Matrix n n ℂ := weightedPowerMean w q A
  have hX : X.PosDef := weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq0, hq1⟩ hA
  let M : Fin k → Matrix n n ℂ := fun i ↦ CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹
  have hM_pd : ∀ i, (M i).PosDef := fun i ↦ posDef_sqrt_inv_conj hX (hA i)
  let S : Fin k → Matrix n n ℂ := fun i ↦ (M i) ^ q
  have hS_sum : ∑ i, w i • S i = 1 :=
    sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc hw ⟨hq0, hq1⟩ hA
  have hsum2 : (2 : ℝ) • (1 : Matrix n n ℂ) ≤ 1 + ∑ i, w i • (S i)⁻¹ := by
    calc (2 : ℝ) • (1 : Matrix n n ℂ)
        = ∑ i, w i • ((2 : ℝ) • (1 : Matrix n n ℂ)) := by rw [← sum_smul, hw_sum, one_smul]
      _ ≤ ∑ i, w i • (S i + (S i)⁻¹) := Finset.sum_le_sum fun i _ ↦
          real_smul_le_smul (hw_nonneg i) (two_smul_one_le_add_inv ((hM_pd i).rpow_posDef q))
      _ = 1 + ∑ i, w i • (S i)⁻¹ := by simp only [smul_add, sum_add_distrib, hS_sum]
  have h1_le : (1 : Matrix n n ℂ) ≤ ∑ i, w i • (S i)⁻¹ := by
    rw [Matrix.le_iff] at hsum2 ⊢; convert hsum2 using 1; rw [two_smul]; abel
  have hXii : (X⁻¹)⁻¹ = X :=
    Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
  have hS_inv : ∀ i, (S i)⁻¹ =
      cfc (fun x : ℝ ↦ x ^ q) (CFC.sqrt (X⁻¹)⁻¹ * (A i)⁻¹ * CFC.sqrt (X⁻¹)⁻¹) := fun i ↦ by
    simp only [S, hXii]
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow (M i) q (hM_pd i).isStrictlyPositive,
      (hM_pd i).rpow_neg, inv_sqrt_inv_conj hX (hA i),
      CFC.rpow_eq_cfc_real (posDef_conj_hermitian
        (by rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2)) (hA i).inv).posSemidef.nonneg]
  simp only [hS_inv] at h1_le
  have hconj := conj_le_conj_hermitian
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).isHermitian h1_le
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg,
    conj_sum_cfc_eq_weightedArithMean] at hconj
  have hinv_le : X⁻¹ ≤ weightedPowerMean w q (fun i ↦ (A i)⁻¹) := by
    rw [weightedPowerMean_of_pos w hq0]
    exact le_deformedMean_of_le (isMultivarKuboAndoMean_weightedArithMean hw)
      (isKuboAndoRepFun_rpow ⟨hq0.le, hq1⟩) (isNonConstantRepFun_rpow hq0.ne')
      (fun i ↦ (hA i).inv) hX.inv hconj
  have hstep := hX.inv.inv_le_inv hinv_le
  rwa [hXii, ← adjointMean_apply, ← weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 hA] at hstep
end Example4PowerMean

/-! ### Example 5: Lim–Pálfia Existence, Uniqueness, and Properties -/

section Example5KarcherMean
private noncomputable def karcherSum {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (w : Fin k → ℝ) (A : Fin k → Matrix n n ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹)
private lemma exp_sub_one_sub_bounds (t : ℝ) :
    0 ≤ Real.exp t - 1 - t ∧ Real.exp t - 1 - t ≤ t ^ 2 * Real.exp |t| := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : (-t + 1) * Real.exp t ≤ 1 := by
    calc (-t + 1) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨by linarith, (by nlinarith : Real.exp t - 1 - t ≤ t * (Real.exp t - 1)).trans ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · calc t * (Real.exp t - 1) ≤ t * (t * Real.exp t) :=
          mul_le_mul_of_nonneg_left (by nlinarith) ht
      _ = t ^ 2 * Real.exp |t| := by rw [abs_of_nonneg ht]; ring
  · calc t * (Real.exp t - 1) = (-t) * (1 - Real.exp t) := by ring
      _ ≤ (-t) * (-t) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = t ^ 2 * 1 := by ring
      _ ≤ t ^ 2 * Real.exp |t| := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg t))
          (sq_nonneg t)
private lemma rpow_sub_one_div_sub_log_bounds {c₁ c₂ q x : ℝ}
    (hc₁ : 0 < c₁) (hx₁ : c₁ ≤ x) (hx₂ : x ≤ c₂) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let M := max |Real.log c₁| |Real.log c₂|
    0 ≤ (x ^ q - 1) / q - Real.log x ∧
      (x ^ q - 1) / q - Real.log x ≤ q * (M ^ 2 * Real.exp M) := by
  intro M
  have hx_pos : 0 < x := hc₁.trans_le hx₁
  set u : ℝ := Real.log x
  have habs_u : |u| ≤ M := abs_le.mpr
    ⟨by linarith [neg_le_abs (Real.log c₁), le_max_left |Real.log c₁| |Real.log c₂|,
        Real.log_le_log hc₁ hx₁],
      (Real.log_le_log hx_pos hx₂).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hident : (x ^ q - 1) / q - Real.log x = (Real.exp (q * u) - 1 - q * u) / q := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]; field_simp [hq0.ne']; ring
  obtain ⟨hb1, hb2⟩ := exp_sub_one_sub_bounds (q * u)
  rw [hident]; refine ⟨div_nonneg hb1 hq0.le, (div_le_iff₀ hq0).mpr ?_⟩
  have habs_qu : |q * u| ≤ M := by
    rw [abs_mul, abs_of_pos hq0]; exact (mul_le_of_le_one_left (abs_nonneg u) hq1).trans habs_u
  have hsq : (q * u) ^ 2 ≤ q ^ 2 * M ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (habs_u.trans (le_abs_self M))) (sq_nonneg q)
  exact (hb2.trans (mul_le_mul hsq (Real.exp_le_exp.mpr habs_qu)
    (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
private lemma unit_inv_mem_Ioc (m : ℕ) : (1 / (m + 1 : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
private lemma continuousOn_karcherSum (w : Fin k → ℝ) :
    ContinuousOn (fun p : (Fin k → Matrix n n ℂ) × Matrix n n ℂ ↦ karcherSum w p.1 p.2)
      {p | (∀ i, (p.1 i).PosDef) ∧ p.2.PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  let dom : Set ((Fin k → Matrix n n ℂ) × Matrix n n ℂ) :=
    {p | (∀ i, (p.1 i).PosDef) ∧ p.2.PosDef}
  have hlog : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ) {M | M.PosDef} :=
    (contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 1)).continuousOn
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix n n ℂ → Matrix n n ℂ) {M | M.PosDef} :=
    (contDiffOn_sqrt (n := n) (𝕜 := ℂ) (k := 1)).continuousOn
  have hinv : ContinuousOn (fun M : Matrix n n ℂ ↦ M⁻¹) {M | M.PosDef} :=
    fun _ hM ↦ (continuousAt_posDef_inv hM).continuousWithinAt
  have hsqrt_inv : ContinuousOn
      (fun p : (Fin k → Matrix n n ℂ) × Matrix n n ℂ ↦ CFC.sqrt p.2⁻¹) dom :=
    hsqrt.comp (hinv.comp continuous_snd.continuousOn fun _ hp ↦ hp.2) fun _ hp ↦ hp.2.inv
  have hterm : ∀ i : Fin k, ContinuousOn
      (fun p : (Fin k → Matrix n n ℂ) × Matrix n n ℂ ↦
        w i • cfc Real.log (CFC.sqrt p.2⁻¹ * p.1 i * CFC.sqrt p.2⁻¹)) dom := fun i ↦ by
    have hAi : ContinuousOn (fun p : (Fin k → Matrix n n ℂ) × Matrix n n ℂ ↦ p.1 i) dom :=
      ((continuous_apply i).comp continuous_fst).continuousOn
    exact (hlog.comp ((hsqrt_inv.mul hAi).mul hsqrt_inv)
      fun _ hp ↦ posDef_sqrt_inv_conj hp.2 (hp.1 i)).const_smul (w i)
  have hsum : ∀ s : Finset (Fin k), ContinuousOn
      (fun p : (Fin k → Matrix n n ℂ) × Matrix n n ℂ ↦
        ∑ i ∈ s, w i • cfc Real.log (CFC.sqrt p.2⁻¹ * p.1 i * CFC.sqrt p.2⁻¹)) dom := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => intro p _; simp only [Finset.sum_empty]; exact continuousWithinAt_const
    | cons i t hit ih =>
      intro p hp; simp only [Finset.sum_cons]; exact Filter.Tendsto.add (hterm i p hp) (ih p hp)
  exact hsum Finset.univ
private lemma karcherSum_inv (w : Fin k → ℝ) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) :
    karcherSum w (fun i ↦ (A i)⁻¹) X⁻¹ = -karcherSum w A X := by
  have hXii : (X⁻¹)⁻¹ = X :=
    Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit)
  dsimp only [karcherSum]; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hXii, ← inv_sqrt_inv_conj hX (hA i), cfc_log_inv (posDef_sqrt_inv_conj hX (hA i)), smul_neg]
private lemma karcherSum_eq_zero_of_inv {w : Fin k → ℝ} {A : Fin k → Matrix n n ℂ}
    (hA : ∀ i, (A i).PosDef) {Y : Matrix n n ℂ} (hY : Y.PosDef)
    (hK : karcherSum w (fun i ↦ (A i)⁻¹) Y = 0) : karcherSum w A Y⁻¹ = 0 := by
  have h0 := karcherSum_inv w (fun i ↦ (hA i).inv) hY
  have hAii : (fun i ↦ ((A i)⁻¹)⁻¹) = A := funext fun i ↦
    Matrix.nonsing_inv_nonsing_inv (A i) ((Matrix.isUnit_iff_isUnit_det (A i)).mp (hA i).isUnit)
  rw [hAii, hK, neg_zero] at h0; exact h0
private lemma re_trace_cfc_log {S : Matrix n n ℂ} (hS : S.PosDef) :
    RCLike.re (cfc Real.log S).trace = Real.log (RCLike.re S.det) := by
  have htr := congrArg RCLike.re (hS.isHermitian.trace_cfc Real.log)
  simp only [map_sum, RCLike.ofReal_re] at htr
  have hdet : RCLike.re S.det = ∏ j, hS.isHermitian.eigenvalues j := by
    rw [hS.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  rw [htr, hdet, Real.log_prod fun j _ ↦ (hS.eigenvalues_pos j).ne']
private lemma re_det_sqrt_inv_conj {X Y : Matrix n n ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    RCLike.re (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹).det =
      (RCLike.re X.det)⁻¹ * RCLike.re Y.det := by
  have hdet_real : ∀ {H : Matrix n n ℂ}, H.IsHermitian →
      H.det = RCLike.ofReal (RCLike.re H.det) := fun {H} hH ↦ by
    have hc : star H.det = H.det := by rw [← det_conjTranspose, hH.eq]
    exact (RCLike.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hc)).symm
  have hmul : (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹).det = (X.det)⁻¹ * Y.det := by
    calc (CFC.sqrt X⁻¹ * Y * CFC.sqrt X⁻¹).det
        = ((CFC.sqrt X⁻¹).det * (CFC.sqrt X⁻¹).det) * Y.det := by rw [det_mul, det_mul]; ring
      _ = (X⁻¹).det * Y.det := by
            rw [← det_mul, CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg]
      _ = (X.det)⁻¹ * Y.det := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  conv_lhs => rw [hmul, hdet_real hX.isHermitian, hdet_real hY.isHermitian, ← RCLike.ofReal_inv,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]
private lemma re_det_of_karcherSum_eq_zero {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hK : karcherSum w A X = 0) :
    RCLike.re X.det = ∏ i, RCLike.re (A i).det ^ w i := by
  obtain ⟨_, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  have hXdet : 0 < RCLike.re X.det := (RCLike.pos_iff.mp hX.det_pos).1
  have hAdet : ∀ i, 0 < RCLike.re (A i).det := fun i ↦ (RCLike.pos_iff.mp (hA i).det_pos).1
  have htr0 : RCLike.re (karcherSum w A X).trace = 0 := by rw [hK, trace_zero, map_zero]
  dsimp only [karcherSum] at htr0
  simp only [trace_sum, trace_smul, map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at htr0
  have hstep : ∀ i, RCLike.re (cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹)).trace =
      Real.log (RCLike.re (A i).det) - Real.log (RCLike.re X.det) := fun i ↦ by
    rw [re_trace_cfc_log (posDef_sqrt_inv_conj hX (hA i)), re_det_sqrt_inv_conj hX (hA i),
      Real.log_mul (inv_pos.mpr hXdet).ne' (hAdet i).ne', Real.log_inv]; ring
  simp only [hstep, mul_sub, sum_sub_distrib, ← sum_mul, hw_sum, one_mul, sub_eq_zero] at htr0
  have hexp := congrArg Real.exp htr0.symm
  rw [Real.exp_log hXdet, Real.exp_sum] at hexp
  refine hexp.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [mul_comm, ← Real.rpow_def_of_pos (hAdet i)]

variable [NeZero k]
private lemma karcher_le_weightedPowerMean_pos_of_eq {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hK : karcherSum w A X = 0)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    X ≤ weightedPowerMean w q A := by
  obtain ⟨hw_nonneg, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  let S : Fin k → Matrix n n ℂ := fun i ↦ CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹
  have hS : ∀ i, (S i).PosDef := fun i ↦ posDef_sqrt_inv_conj hX (hA i)
  have hineq : ∀ i, 1 + q • cfc Real.log (S i) ≤ cfc (fun x : ℝ ↦ x ^ q) (S i) := fun i ↦ by
    have hc1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) (S i) = 1 := by
      rw [cfc_const_eq_smul_one (hS i) 1, one_smul]
    rw [← cfc_const_mul q Real.log (S i) ((S i).finite_real_spectrum.continuousOn _), ← hc1,
      ← cfc_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ q * Real.log x) (a := S i)
        ((S i).finite_real_spectrum.continuousOn _) ((S i).finite_real_spectrum.continuousOn _)]
    refine cfc_le_cfc_of_posDef (hS i) fun x hx ↦ ?_
    have hx_pos := (hS i).isStrictlyPositive.spectrum_pos hx
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) q, add_comm 1]
    exact Real.add_one_le_exp (q * Real.log x)
  have h1_le : (1 : Matrix n n ℂ) ≤ ∑ i, w i • cfc (fun x : ℝ ↦ x ^ q) (S i) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      real_smul_le_smul (hw_nonneg i) (hineq i)
    have hlhs : ∑ i, w i • ((1 : Matrix n n ℂ) + q • cfc Real.log (S i)) = 1 := by
      simp only [smul_add, sum_add_distrib, ← sum_smul, hw_sum, one_smul]
      have hqK : ∑ i, w i • (q • cfc Real.log (S i)) = q • karcherSum w A X := by
        dsimp only [karcherSum]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      rw [hqK, hK, smul_zero, add_zero]
    rwa [hlhs] at hsum
  have hconj := conj_le_conj_hermitian
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian h1_le
  dsimp only [S] at hconj
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg,
    conj_sum_cfc_eq_weightedArithMean] at hconj
  rw [weightedPowerMean_of_pos w hq0 A]
  exact le_deformedMean_of_le (isMultivarKuboAndoMean_weightedArithMean hw)
    (isKuboAndoRepFun_rpow ⟨hq0.le, hq1⟩) (isNonConstantRepFun_rpow hq0.ne') hA hX hconj
private lemma weightedPowerMean_neg_le_karcher_of_eq {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) (hK : karcherSum w A X = 0)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    weightedPowerMean w (-q) A ≤ X := by
  have hK_inv : karcherSum w (fun i ↦ (A i)⁻¹) X⁻¹ = 0 := by
    rw [karcherSum_inv w hA hX, hK, neg_zero]
  have hstep := hX.inv.inv_le_inv
    (karcher_le_weightedPowerMean_pos_of_eq hw (fun i ↦ (hA i).inv) hX.inv hK_inv hq0 hq1)
  rwa [Matrix.nonsing_inv_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit),
    ← adjointMean_apply, ← weightedPowerMean_neg_eq_adjointMean hw hq0 hq1 hA] at hstep
private lemma exists_upper_powerMean_limit_karcher [Nonempty n] {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    ∃ G : Matrix n n ℂ, G.PosDef ∧ karcherSum w A G = 0 ∧
      Tendsto (fun m : ℕ ↦ weightedPowerMean w (1 / (m + 1 : ℝ)) A) atTop (𝓝 G) := by
  obtain ⟨hw_nonneg, hw_sum⟩ := isProbabilityWeights_iff.mp hw
  let qSeq : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have hq_mem : ∀ m, qSeq m ∈ Ioc (0 : ℝ) 1 := unit_inv_mem_Ioc
  have hq_anti : Antitone qSeq := fun c d hcd ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hcd 1)
  set a : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  set b : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ eigMax (A i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ eigMin (A i))
  have ha_pos : 0 < a := by change 0 < Finset.univ.inf' _ _; rw [hi₀]; exact eigMin_pos (hA i₀)
  have hb_pos : 0 < b := (eigMax_pos (hA ⟨0, NeZero.pos k⟩)).trans_le
    (Finset.le_sup' (f := fun i ↦ eigMax (A i)) (Finset.mem_univ _))
  let X_seq : ℕ → Matrix n n ℂ := fun m ↦ weightedPowerMean w (qSeq m) A
  have hX_pd : ∀ m, (X_seq m).PosDef := fun m ↦
    weightedPowerMean_posDef_of_mem_Ioc hw (hq_mem m) hA
  have hX_bounds : ∀ m, a • (1 : Matrix n n ℂ) ≤ X_seq m ∧ X_seq m ≤ b • 1 := fun m ↦
    (isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw (hq_mem m)).eigMin_le_and_le_eigMax hA
  obtain ⟨G, hG_lim, hG_bounds⟩ := tendsto_of_antitone_loewner
    (fun c d hcd ↦ weightedPowerMean_mono_pos hw (hq_mem d).1 (hq_anti hcd) (hq_mem c).2 hA)
    (fun m ↦ (hX_bounds m).1)
  have hG_pd : G.PosDef := by
    simpa only [add_sub_cancel] using (PosDef.one.smul ha_pos).add_posSemidef
      (Matrix.le_iff.mp (hG_bounds 0).1)
  set c₁ : ℝ := a / b; set c₂ : ℝ := b / a
  set M : ℝ := max |Real.log c₁| |Real.log c₂|; set C : ℝ := M ^ 2 * Real.exp M
  let S : ℕ → Fin k → Matrix n n ℂ := fun m i ↦ CFC.sqrt (X_seq m)⁻¹ * A i * CFC.sqrt (X_seq m)⁻¹
  have hS_pd : ∀ m i, (S m i).PosDef := fun m i ↦ posDef_sqrt_inv_conj (hX_pd m) (hA i)
  have hinv_smul : ∀ {r : ℝ}, 0 < r → (r • (1 : Matrix n n ℂ))⁻¹ = r⁻¹ • 1 := fun {r} hr ↦
    Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
  have hS_spec : ∀ m i, ∀ x ∈ spectrum ℝ (S m i), c₁ ≤ x ∧ x ≤ c₂ := fun m i x hx ↦ by
    have hXinv_lo : b⁻¹ • (1 : Matrix n n ℂ) ≤ (X_seq m)⁻¹ :=
      hinv_smul hb_pos ▸ (hX_pd m).inv_le_inv (hX_bounds m).2
    have hXinv_hi : (X_seq m)⁻¹ ≤ a⁻¹ • (1 : Matrix n n ℂ) :=
      hinv_smul ha_pos ▸ (PosDef.one.smul ha_pos).inv_le_inv (hX_bounds m).1
    have hA_lo : a • (1 : Matrix n n ℂ) ≤ A i := (le_eigMin_iff (hA i).isHermitian a).mp
      (Finset.inf'_le (f := fun j ↦ eigMin (A j)) (Finset.mem_univ i))
    have hA_hi : A i ≤ b • (1 : Matrix n n ℂ) := (eigMax_le_iff (hA i).isHermitian b).mp
      (Finset.le_sup' (f := fun j ↦ eigMax (A j)) (Finset.mem_univ i))
    have hSh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X_seq m)⁻¹)).isHermitian
    have h1 := conj_le_conj_hermitian hSh hA_lo
    have h2 := conj_le_conj_hermitian hSh hA_hi
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self (X_seq m)⁻¹ (hX_pd m).inv.posSemidef.nonneg] at h1 h2
    have hlo : c₁ • (1 : Matrix n n ℂ) ≤ S m i :=
      (show c₁ • (1 : Matrix n n ℂ) = a • (b⁻¹ • 1) by
        dsimp only [c₁]; rw [smul_smul, div_eq_mul_inv]) ▸
        (real_smul_le_smul ha_pos.le hXinv_lo).trans h1
    have hhi : S m i ≤ c₂ • (1 : Matrix n n ℂ) := h2.trans
      ((real_smul_le_smul hb_pos.le hXinv_hi).trans_eq
        (by dsimp only [c₂]; rw [smul_smul, ← div_eq_mul_inv]))
    exact ⟨(algebraMap_le_iff_le_spectrum (R := ℝ) (ha := (hS_pd m i).isHermitian.isSelfAdjoint)).mp
        (by simpa [Algebra.algebraMap_eq_smul_one] using hlo) x hx,
      (le_algebraMap_iff_spectrum_le (R := ℝ) (ha := (hS_pd m i).isHermitian.isSelfAdjoint)).mp
        (by simpa [Algebra.algebraMap_eq_smul_one] using hhi) x hx⟩
  have hF_bounds : ∀ m, 0 ≤ -karcherSum w A (X_seq m) ∧
      -karcherSum w A (X_seq m) ≤ (qSeq m * C) • (1 : Matrix n n ℂ) := fun m ↦ by
    let dq : ℝ → ℝ := fun x ↦ (x ^ qSeq m - 1) / qSeq m - Real.log x
    have hdq_eq : ∀ i, cfc dq (S m i) =
        (qSeq m)⁻¹ • ((S m i) ^ qSeq m - 1) - cfc Real.log (S m i) := fun i ↦ by
      have hc1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) (S m i) = 1 := by
        rw [cfc_const_eq_smul_one (hS_pd m i) 1, one_smul]
      rw [CFC.rpow_eq_cfc_real (hS_pd m i).posSemidef.nonneg, ← hc1,
        ← cfc_sub (fun x : ℝ ↦ x ^ qSeq m) (fun _ : ℝ ↦ (1 : ℝ)) (a := S m i)
          ((S m i).finite_real_spectrum.continuousOn _)
          ((S m i).finite_real_spectrum.continuousOn _),
        ← cfc_const_mul (qSeq m)⁻¹ _ (S m i) ((S m i).finite_real_spectrum.continuousOn _),
        ← cfc_sub _ Real.log (a := S m i) ((S m i).finite_real_spectrum.continuousOn _)
          ((S m i).finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun x _ ↦ by dsimp only [dq]; rw [div_eq_inv_mul]
    have hzero : ∑ i, w i • ((qSeq m)⁻¹ • ((S m i) ^ qSeq m - 1)) = 0 := by
      have hcomm : ∑ i, w i • ((qSeq m)⁻¹ • ((S m i) ^ qSeq m - 1)) =
          (qSeq m)⁻¹ • ∑ i, w i • ((S m i) ^ qSeq m - 1) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      have hrpow1 : ∑ i, w i • (S m i) ^ qSeq m = 1 :=
        sum_smul_sqrt_inv_conj_rpow_eq_one_of_mem_Ioc hw (hq_mem m) hA
      rw [hcomm]; simp only [smul_sub, sum_sub_distrib, hrpow1, ← sum_smul, hw_sum, one_smul,
        sub_self, smul_zero]
    have hsum_dq : ∑ i, w i • cfc dq (S m i) = -karcherSum w A (X_seq m) := by
      calc ∑ i, w i • cfc dq (S m i)
          = (∑ i, w i • ((qSeq m)⁻¹ • ((S m i) ^ qSeq m - 1))) -
              ∑ i, w i • cfc Real.log (S m i) := by simp only [hdq_eq, smul_sub, sum_sub_distrib]
        _ = -karcherSum w A (X_seq m) := by rw [hzero, zero_sub]; rfl
    have hi_lo : ∀ i, 0 ≤ cfc dq (S m i) := fun i ↦ by
      rw [← show cfc (fun _ : ℝ ↦ (0 : ℝ)) (S m i) = 0 by
        rw [cfc_const_eq_smul_one (hS_pd m i) 0, zero_smul]]
      refine cfc_le_cfc_of_posDef (hS_pd m i) fun x hx ↦ ?_
      exact (rpow_sub_one_div_sub_log_bounds (div_pos ha_pos hb_pos) (hS_spec m i x hx).1
        (hS_spec m i x hx).2 (hq_mem m).1 (hq_mem m).2).1
    have hi_hi : ∀ i, cfc dq (S m i) ≤ (qSeq m * C) • (1 : Matrix n n ℂ) := fun i ↦ by
      rw [← cfc_const_eq_smul_one (hS_pd m i) (qSeq m * C)]
      refine cfc_le_cfc_of_posDef (hS_pd m i) fun x hx ↦ ?_
      exact (rpow_sub_one_div_sub_log_bounds (div_pos ha_pos hb_pos) (hS_spec m i x hx).1
        (hS_spec m i x hx).2 (hq_mem m).1 (hq_mem m).2).2
    rw [← hsum_dq]
    exact ⟨by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        real_smul_le_smul (hw_nonneg i) (hi_lo i),
      (Finset.sum_le_sum fun i _ ↦ real_smul_le_smul (hw_nonneg i) (hi_hi i)).trans_eq
        (by rw [← sum_smul, hw_sum, one_smul])⟩
  have hK_lim : Tendsto (fun m ↦ -karcherSum w A (X_seq m)) atTop (𝓝 (-karcherSum w A G)) :=
    (((continuousOn_karcherSum w).continuousWithinAt ⟨hA, hG_pd⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hG_lim)
        (Eventually.of_forall fun m ↦ ⟨hA, hX_pd m⟩))).neg
  have hrhs_lim : Tendsto (fun m ↦ (qSeq m * C) • (1 : Matrix n n ℂ)) atTop (𝓝 0) := by
    have hq_lim : Tendsto qSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hq_lim.mul_const C).smul_const (1 : Matrix n n ℂ)
  exact ⟨G, hG_pd, neg_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' hK_lim hrhs_lim fun m ↦ (hF_bounds m).2)
    (ge_of_tendsto' hK_lim fun m ↦ (hF_bounds m).1)), hG_lim⟩

/-- **Example 5**: Existence and uniqueness of the positive definite
solution to the Karcher equation $\sum_i w_i \log(X^{-1/2} A_i X^{-1/2}) = 0$. -/
theorem existsUnique_posDef_karcher_eq {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    ∃! X : Matrix n n ℂ, X.PosDef ∧
      ∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹) = 0 := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, ⟨PosDef.one, Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨G_pos, hGp_pd, hGp_K, hGp_lim⟩ := exists_upper_powerMean_limit_karcher hw hA
  obtain ⟨H_pos, hHp_pd, hHp_K, hHp_lim⟩ :=
    exists_upper_powerMean_limit_karcher hw (fun i ↦ (hA i).inv)
  set G_neg : Matrix n n ℂ := H_pos⁻¹
  have hGn_pd : G_neg.PosDef := hHp_pd.inv
  have hGn_K : karcherSum w A G_neg = 0 := karcherSum_eq_zero_of_inv hA hHp_pd hHp_K
  have hGn_lim : Tendsto (fun m : ℕ ↦ weightedPowerMean w (-(1 / (m + 1 : ℝ))) A) atTop
      (𝓝 G_neg) := by
    have heq : (fun m : ℕ ↦ weightedPowerMean w (-(1 / (m + 1 : ℝ))) A) =
        fun m : ℕ ↦ (weightedPowerMean w (1 / (m + 1 : ℝ)) (fun i ↦ (A i)⁻¹))⁻¹ :=
      funext fun m ↦ (weightedPowerMean_neg_eq_adjointMean hw (unit_inv_mem_Ioc m).1
        (unit_inv_mem_Ioc m).2 hA).trans (adjointMean_apply _ _)
    rw [heq]; exact (continuousAt_posDef_inv hHp_pd).tendsto.comp hHp_lim
  have hGn_le_Gp : G_neg ≤ G_pos := le_of_tendsto_of_tendsto' hGn_lim hGp_lim fun m ↦
    weightedPowerMean_neg_le_pos hw (unit_inv_mem_Ioc m).1 (unit_inv_mem_Ioc m).2 hA
  set P : Matrix n n ℂ := CFC.sqrt G_neg⁻¹ * G_pos * CFC.sqrt G_neg⁻¹
  have hP_pd : P.PosDef := posDef_sqrt_inv_conj hGn_pd hGp_pd
  have h1_le_P : 1 ≤ P := by
    simpa only [sqrt_inv_conj_self hGn_pd] using conj_le_conj_hermitian
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G_neg⁻¹)).isHermitian hGn_le_Gp
  have hP_det : RCLike.re P.det = 1 := by
    rw [re_det_sqrt_inv_conj hGn_pd hGp_pd,
      (re_det_of_karcherSum_eq_zero hw hA hGp_pd hGp_K).trans
        (re_det_of_karcherSum_eq_zero hw hA hGn_pd hGn_K).symm,
      inv_mul_cancel₀ (RCLike.pos_iff.mp hGn_pd.det_pos).1.ne']
  have htr_sum := congrArg RCLike.re (hP_pd.isHermitian.trace_cfc Real.log)
  rw [re_trace_cfc_log hP_pd, hP_det, Real.log_one] at htr_sum
  simp only [map_sum, RCLike.ofReal_re] at htr_sum
  have heig_ge1 : ∀ j : n, 1 ≤ hP_pd.isHermitian.eigenvalues j := fun j ↦
    ((le_eigMin_iff hP_pd.isHermitian 1).mpr (by simpa using h1_le_P)).trans
      (eigMin_le_eigenvalues hP_pd.isHermitian j)
  have heig_eq1 : ∀ j : n, hP_pd.isHermitian.eigenvalues j = 1 := fun j ↦ by
    have hlog0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.log_nonneg (heig_ge1 i)).mp htr_sum.symm j (Finset.mem_univ j)
    have hexp := congrArg Real.exp hlog0
    rwa [Real.exp_log (hP_pd.eigenvalues_pos j), Real.exp_zero] at hexp
  obtain ⟨j₁, hj₁⟩ := exists_eigenvalues_eq_eigMax hP_pd.isHermitian
  have hP_eq_1 : P = 1 := le_antisymm
    (by simpa [hj₁.symm.trans (heig_eq1 j₁)] using le_eigMax_smul_one hP_pd.isHermitian) h1_le_P
  have hGp_eq_Gn : G_pos = G_neg := by
    have hc := congrArg (fun M ↦ CFC.sqrt G_neg * M * CFC.sqrt G_neg) hP_eq_1
    simpa [P, sqrt_conj_sqrt_inv_conj hGn_pd,
      CFC.sqrt_mul_sqrt_self G_neg hGn_pd.posSemidef.nonneg] using hc
  refine ⟨G_pos, ⟨hGp_pd, hGp_K⟩, fun X ⟨hX_pd, hX_K⟩ ↦ ?_⟩
  have hX_lo : G_neg ≤ X := le_of_tendsto' hGn_lim fun m ↦
    weightedPowerMean_neg_le_karcher_of_eq hw hA hX_pd hX_K
      (unit_inv_mem_Ioc m).1 (unit_inv_mem_Ioc m).2
  have hX_hi : X ≤ G_pos := ge_of_tendsto' hGp_lim fun m ↦
    karcher_le_weightedPowerMean_pos_of_eq hw hA hX_pd hX_K
      (unit_inv_mem_Ioc m).1 (unit_inv_mem_Ioc m).2
  exact le_antisymm hX_hi (hGp_eq_Gn ▸ hX_lo)
/-- Positive definiteness of `karcherMean w A`. -/
theorem karcherMean_posDef {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (karcherMean w A).PosDef := by
  classical
  have hex := existsUnique_posDef_karcher_eq hw hA
  have hdef : karcherMean w A = Classical.choose hex.exists := by
    rw [karcherMean_def]; split_ifs; rfl
  rw [hdef]; exact (Classical.choose_spec hex.exists).1
/-- **Example 5**: `karcherMean w A` satisfies
$\sum_i w_i \log(X^{-1/2} A_i X^{-1/2}) = 0$. -/
theorem karcherMean_eq_zero {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    ∑ i, w i • cfc Real.log
      (CFC.sqrt (karcherMean w A)⁻¹ * A i * CFC.sqrt (karcherMean w A)⁻¹) = 0 := by
  classical
  have hex := existsUnique_posDef_karcher_eq hw hA
  have hdef : karcherMean w A = Classical.choose hex.exists := by
    rw [karcherMean_def]; split_ifs; rfl
  rw [hdef]; exact (Classical.choose_spec hex.exists).2
/-- Uniqueness characterization of `karcherMean w A` among positive definite solutions. -/
theorem eq_karcherMean_of_posDef_eq {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) {X : Matrix n n ℂ} (hX : X.PosDef)
    (hK : ∑ i, w i • cfc Real.log (CFC.sqrt X⁻¹ * A i * CFC.sqrt X⁻¹) = 0) :
    X = karcherMean w A :=
  (existsUnique_posDef_karcher_eq hw hA).unique ⟨hX, hK⟩
    ⟨karcherMean_posDef hw hA, karcherMean_eq_zero hw hA⟩
/-- Determinant identity $\det(\mathfrak{G}_w(A_1, \ldots, A_k)) = \prod_i \det(A_i)^{w_i}$. -/
theorem re_det_karcherMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    RCLike.re (karcherMean w A).det = ∏ i, RCLike.re (A i).det ^ w i :=
  re_det_of_karcherSum_eq_zero hw hA (karcherMean_posDef hw hA) (karcherMean_eq_zero hw hA)
/-- **Example 5**: $\mathfrak{P}_{w,-q}(A) \preceq \mathfrak{G}_w(A)$
for `0 < q ≤ 1`. -/
theorem weightedPowerMean_neg_le_karcherMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-q) A ≤ karcherMean w A :=
  weightedPowerMean_neg_le_karcher_of_eq hw hA (karcherMean_posDef hw hA)
    (karcherMean_eq_zero hw hA) hq0 hq1
/-- **Example 5**: $\mathfrak{G}_w(A) \preceq \mathfrak{P}_{w,q}(A)$
for `0 < q ≤ 1`. -/
theorem karcherMean_le_weightedPowerMean_pos {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    karcherMean w A ≤ weightedPowerMean w q A :=
  karcher_le_weightedPowerMean_pos_of_eq hw hA (karcherMean_posDef hw hA)
    (karcherMean_eq_zero hw hA) hq0 hq1
/-- Self-adjointness $\mathfrak{G}_w^*(A) = \mathfrak{G}_w(A)$ of the Karcher mean. -/
theorem adjointMean_karcherMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    adjointMean (karcherMean w) A = karcherMean w A := by
  have hY_pd := karcherMean_posDef hw (fun i ↦ (hA i).inv)
  rw [adjointMean_apply]
  exact eq_karcherMean_of_posDef_eq hw hA hY_pd.inv
    (karcherSum_eq_zero_of_inv hA hY_pd (karcherMean_eq_zero hw (fun i ↦ (hA i).inv)))
/-- Unified exponent monotonicity: for `-1 ≤ r ≤ q ≤ 1`,
`weightedPowerMean w r A ≤ weightedPowerMean w q A`. -/
theorem weightedPowerMean_mono {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {r q : ℝ} (hr : -1 ≤ r) (hrq : r ≤ q) (hq : q ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w r A ≤ weightedPowerMean w q A := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · have hinv := weightedPowerMean_mono_pos hw (neg_pos.mpr hq_neg) (neg_le_neg hrq)
        (neg_le.mp hr) (fun i ↦ (hA i).inv)
      have hstep := (weightedPowerMean_posDef_of_mem_Ioc hw ⟨neg_pos.mpr hq_neg, by linarith⟩
        (fun i ↦ (hA i).inv)).inv_le_inv hinv
      have hr_eq := weightedPowerMean_neg_eq_adjointMean hw (neg_pos.mpr hr_neg) (neg_le.mp hr) hA
      have hq_eq := weightedPowerMean_neg_eq_adjointMean hw (neg_pos.mpr hq_neg) (by linarith) hA
      rw [neg_neg, adjointMean_apply] at hr_eq hq_eq; rwa [← hr_eq, ← hq_eq] at hstep
    · rw [weightedPowerMean_zero, ← neg_neg r]
      exact weightedPowerMean_neg_le_karcherMean hw (neg_pos.mpr hr_neg) (neg_le.mp hr) hA
    · have hle_G : weightedPowerMean w r A ≤ karcherMean w A := by
        rw [← neg_neg r]
        exact weightedPowerMean_neg_le_karcherMean hw (neg_pos.mpr hr_neg) (neg_le.mp hr) hA
      exact hle_G.trans (karcherMean_le_weightedPowerMean_pos hw hq_pos hq hA)
  · rcases eq_or_lt_of_le hrq with rfl | hq_pos
    · exact le_rfl
    · rw [weightedPowerMean_zero]; exact karcherMean_le_weightedPowerMean_pos hw hq_pos hq hA
  · exact weightedPowerMean_mono_pos hw hr_pos hrq hq hA
/-- Unified positive definiteness of `weightedPowerMean w q A` for `q ∈ Icc (-1 : ℝ) 1`. -/
theorem weightedPowerMean_posDef {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    (weightedPowerMean w q A).PosDef := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · exact weightedPowerMean_posDef_of_mem_Ico hw ⟨hq.1, hq_neg⟩ hA
  · rw [weightedPowerMean_zero]; exact karcherMean_posDef hw hA
  · exact weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq_pos, hq.2⟩ hA
/-- Unified adjoint duality `weightedPowerMean w (-q) A = adjointMean (weightedPowerMean w q) A`
for all `q ∈ Icc (-1 : ℝ) 1`. -/
theorem weightedPowerMean_neg_eq_adjointMean_of_mem_Icc {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedPowerMean w (-q) A = adjointMean (weightedPowerMean w q) A := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hstep := weightedPowerMean_neg_eq_adjointMean hw (neg_pos.mpr hq_neg)
      (neg_le.mp hq.1) (fun i ↦ (hA i).inv)
    have hAii : (fun i ↦ ((A i)⁻¹)⁻¹) = A := funext fun i ↦
      Matrix.nonsing_inv_nonsing_inv (A i) ((Matrix.isUnit_iff_isUnit_det (A i)).mp (hA i).isUnit)
    rw [neg_neg, adjointMean_apply, hAii] at hstep
    have hpd := weightedPowerMean_posDef_of_mem_Ioc hw ⟨neg_pos.mpr hq_neg, neg_le.mp hq.1⟩ hA
    rw [adjointMean_apply, hstep]
    exact (Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)).symm
  · rw [neg_zero, weightedPowerMean_zero, ← adjointMean_karcherMean hw hA]
    simp only [adjointMean_apply, weightedPowerMean_zero]
  · exact weightedPowerMean_neg_eq_adjointMean hw hq_pos hq.2 hA

private lemma tendsto_weightedPowerMean_seq {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun m : ℕ ↦ weightedPowerMean w (1 / (m + 1 : ℝ)) A) atTop (𝓝 (karcherMean w A)) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨G, hG_pd, hG_K, hG_lim⟩ := exists_upper_powerMean_limit_karcher hw hA
  exact eq_karcherMean_of_posDef_eq hw hA hG_pd hG_K ▸ hG_lim
/-- Right-hand power-mean limit $\lim_{q \to 0^+} \mathfrak{P}_{w,q}(A) = \mathfrak{G}_w(A)$. -/
theorem tendsto_weightedPowerMean_nhdsWithin_zero_right {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun q : ℝ ↦ weightedPowerMean w q A) (𝓝[>] 0) (𝓝 (karcherMean w A)) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_weightedPowerMean_seq hw hA) ε hε
  have hm_lt : ‖weightedPowerMean w (1 / (m + 1 : ℝ)) A - karcherMean w A‖ < ε := by
    simpa only [dist_eq_norm] using hm m le_rfl
  filter_upwards [Ioo_mem_nhdsGT (unit_inv_mem_Ioc m).1] with q hq
  rw [dist_eq_norm]
  have hle1 := (unit_inv_mem_Ioc m).2
  exact (l2_opNorm_le_of_nonneg_of_le
    (sub_nonneg.mpr (karcherMean_le_weightedPowerMean_pos hw hq.1 (hq.2.le.trans hle1) hA))
    (sub_le_sub_right (weightedPowerMean_mono_pos hw hq.1 hq.2.le hle1 hA) _)).trans_lt hm_lt
/-- Left-hand power-mean limit $\lim_{q \to 0^+} \mathfrak{P}_{w,-q}(A) = \mathfrak{G}_w(A)$. -/
theorem tendsto_weightedPowerMean_neg_nhdsWithin_zero_right {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun q : ℝ ↦ weightedPowerMean w (-q) A) (𝓝[>] 0) (𝓝 (karcherMean w A)) := by
  have hcomp := (continuousAt_posDef_inv (karcherMean_posDef hw (fun i ↦ (hA i).inv))).tendsto.comp
    (tendsto_weightedPowerMean_nhdsWithin_zero_right hw (fun i ↦ (hA i).inv))
  rw [← adjointMean_apply, adjointMean_karcherMean hw hA] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  simp only [Function.comp_apply, ← adjointMean_apply,
    weightedPowerMean_neg_eq_adjointMean hw hq.1 hq.2.le hA]
/-- Two-sided continuity at `q = 0`: $\lim_{q \to 0} \mathfrak{P}_{w,q}(A) = \mathfrak{G}_w(A)$. -/
theorem tendsto_weightedPowerMean_nhds_zero {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun q : ℝ ↦ weightedPowerMean w q A) (𝓝 0) (𝓝 (karcherMean w A)) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_weightedPowerMean_nhdsWithin_zero_right hw hA) ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw hA) ε hε
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ₁_pos hδ₂_pos)] with q hq
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hd : dist (-q) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_neg]; exact hq.trans_le (min_le_right _ _)
    simpa only [neg_neg] using hδ₂ (neg_pos.mpr hq_neg) hd
  · rw [weightedPowerMean_zero, dist_self]; exact hε
  · have hd : dist q 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]; exact hq.trans_le (min_le_left _ _)
    exact hδ₁ hq_pos hd
/-- **Corollary 1 limit**: $\lambda_{\min}(\mathfrak{P}_{w,q}(A)) \to
\lambda_{\min}(\mathfrak{G}_w(A))$ as $q \to 0^+$. -/
theorem tendsto_eigMin_weightedPowerMean_nhdsWithin_zero_right {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun q : ℝ ↦ eigMin (weightedPowerMean w q A))
      (𝓝[>] 0) (𝓝 (eigMin (karcherMean w A))) :=
  (continuousOn_eigMin_isHermitian (karcherMean w A)
    (karcherMean_posDef hw hA).isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_weightedPowerMean_nhdsWithin_zero_right hw hA)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq using
        (weightedPowerMean_posDef_of_mem_Ioc hw ⟨hq.1, hq.2.le⟩ hA).isHermitian))
/-- **Corollary 1 limit**: $\lambda_{\max}(\mathfrak{P}_{w,-q}(A)) \to
\lambda_{\max}(\mathfrak{G}_w(A))$ as $q \to 0^+$. -/
theorem tendsto_eigMax_weightedPowerMean_neg_nhdsWithin_zero_right {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    Tendsto (fun q : ℝ ↦ eigMax (weightedPowerMean w (-q) A))
      (𝓝[>] 0) (𝓝 (eigMax (karcherMean w A))) :=
  (continuousOn_eigMax_isHermitian (karcherMean w A)
    (karcherMean_posDef hw hA).isHermitian).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_weightedPowerMean_neg_nhdsWithin_zero_right hw hA)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq using
        (weightedPowerMean_posDef_of_mem_Ico hw
          ⟨by linarith [hq.2], neg_lt_zero.mpr hq.1⟩ hA).isHermitian))
/-- **Corollary 1 monotonicity**: `q ↦ eigMin (weightedPowerMean w q A)`
is monotone on `[-1, 1]`. -/
theorem monotoneOn_eigMin_weightedPowerMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    MonotoneOn (fun q : ℝ ↦ eigMin (weightedPowerMean w q A)) (Icc (-1 : ℝ) 1) :=
  fun _ hr _ hq hrq ↦
    eigMin_mono (weightedPowerMean_posDef hw hr hA).isHermitian
      (weightedPowerMean_mono hw hr.1 hrq hq.2 hA)
/-- **Corollary 1 monotonicity**:
`q ↦ eigMax (weightedPowerMean w (-q) A)` is antitone on `[0, 1]`. -/
theorem antitoneOn_eigMax_weightedPowerMean_neg {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    AntitoneOn (fun q : ℝ ↦ eigMax (weightedPowerMean w (-q) A)) (Icc (0 : ℝ) 1) :=
  fun r hr q hq hrq ↦ by
    have hpd := weightedPowerMean_posDef hw (q := -q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ hA
    exact eigMax_mono hpd.isHermitian
      (weightedPowerMean_mono hw (by linarith [hq.2]) (neg_le_neg hrq) (by linarith [hr.1]) hA)

private lemma karcherMean_mono {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {A B : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    (hAB : ∀ i, A i ≤ B i) : karcherMean w A ≤ karcherMean w B :=
  le_of_tendsto_of_tendsto' (tendsto_weightedPowerMean_seq hw hA)
    (tendsto_weightedPowerMean_seq hw hB) fun m ↦
    (isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw (unit_inv_mem_Ioc m)).mono hA hB hAB
/-- **Example 5**: `karcherMean w` satisfies `IsMultivarKuboAndoMean`.
-/
theorem isMultivarKuboAndoMean_karcherMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    IsMultivarKuboAndoMean (karcherMean w : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  rw [isMultivarKuboAndoMean_iff]
  refine ⟨fun A hA ↦ karcherMean_posDef hw hA,
    fun A B hA hB hAB ↦ karcherMean_mono hw hA hB hAB, fun A hA Z hZ ↦ ?_,
    fun A_seq A hseq hA hmono htend ↦ ?_, ?_⟩
  · have hZA : ∀ i, (Zᴴ * A i * Z).PosDef := fun i ↦
      (hA i).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hZ)
    have hconj_cont : Continuous (fun M : Matrix n n ℂ ↦ Zᴴ * M * Z) := by fun_prop
    have hlhs := (hconj_cont.tendsto (karcherMean w A)).comp (tendsto_weightedPowerMean_seq hw hA)
    have hrhs := (tendsto_weightedPowerMean_seq hw hZA).congr' <| Eventually.of_forall fun m ↦
      ((isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw (unit_inv_mem_Ioc m)).conj_isUnit
        hA hZ).symm
    exact tendsto_nhds_unique hlhs hrhs
  · rcases isEmpty_or_nonempty n with hE | hNE
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    let G_seq : ℕ → Matrix n n ℂ := fun r ↦ karcherMean w (A_seq r)
    have hG_pd : ∀ r, (G_seq r).PosDef := fun r ↦ karcherMean_posDef hw (hseq r)
    have hlim_ex : ∃ G₀ : Matrix n n ℂ, G₀.PosDef ∧ Tendsto G_seq atTop (𝓝 G₀) := by
      rcases hmono with hanti | hinc
      · have hbdd : ∀ r, karcherMean w A ≤ G_seq r := fun r ↦
          karcherMean_mono hw hA (hseq r) fun i ↦ le_of_tendsto (htend i)
            (by filter_upwards [eventually_ge_atTop r] with s hs using hanti i hs)
        obtain ⟨G₀, hG₀_lim, hG₀_bounds⟩ :=
          tendsto_of_antitone_loewner (fun c d hcd ↦ karcherMean_mono hw (hseq d) (hseq c)
            fun i ↦ hanti i hcd) hbdd
        have hG₀_pd : G₀.PosDef := by
          simpa only [add_sub_cancel] using (karcherMean_posDef hw hA).add_posSemidef
            (Matrix.le_iff.mp (hG₀_bounds 0).1)
        exact ⟨G₀, hG₀_pd, hG₀_lim⟩
      · have hbdd : ∀ r, G_seq r ≤ karcherMean w A := fun r ↦
          karcherMean_mono hw (hseq r) hA fun i ↦ ge_of_tendsto (htend i)
            (by filter_upwards [eventually_ge_atTop r] with s hs using hinc i hs)
        obtain ⟨G₀, hG₀_lim, hG₀_bounds⟩ :=
          tendsto_of_monotone_loewner (fun c d hcd ↦ karcherMean_mono hw (hseq c) (hseq d)
            fun i ↦ hinc i hcd) hbdd
        have hG₀_pd : G₀.PosDef := by
          simpa only [G_seq, add_sub_cancel] using (hG_pd 0).add_posSemidef
            (Matrix.le_iff.mp (hG₀_bounds 0).1)
        exact ⟨G₀, hG₀_pd, hG₀_lim⟩
    obtain ⟨G₀, hG₀_pd, hG₀_lim⟩ := hlim_ex
    have hK_lim := ((continuousOn_karcherSum w).continuousWithinAt ⟨hA, hG₀_pd⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pi_nhds.mpr htend).prodMk_nhds hG₀_lim)
        (Eventually.of_forall fun r ↦ ⟨hseq r, hG_pd r⟩))
    have hzero : (fun r ↦ karcherSum w (A_seq r) (G_seq r)) = fun _ ↦ 0 :=
      funext fun r ↦ karcherMean_eq_zero hw (hseq r)
    rw [Function.comp_def] at hK_lim; rw [hzero] at hK_lim
    exact eq_karcherMean_of_posDef_eq hw hA hG₀_pd
      (tendsto_nhds_unique hK_lim tendsto_const_nhds) ▸ hG₀_lim
  · symm; refine eq_karcherMean_of_posDef_eq hw (fun _ ↦ PosDef.one) PosDef.one ?_
    rw [sqrt_inv_conj_self PosDef.one, show (1 : Matrix n n ℂ) = (1 : ℝ) • 1 by rw [one_smul],
      cfc_smul_one Real.log 1, Real.log_one, zero_smul, Finset.sum_eq_zero fun _ _ ↦ smul_zero _]
/-- Unified multivariate Kubo–Ando theorem for `weightedPowerMean w q` across `q ∈ Icc (-1 : ℝ) 1`.
-/
theorem isMultivarKuboAndoMean_weightedPowerMean {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) :
    IsMultivarKuboAndoMean (weightedPowerMean w q : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · exact isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ico hw ⟨hq.1, hq_neg⟩
  · rw [show (weightedPowerMean w 0 : (Fin k → Matrix n n ℂ) → Matrix n n ℂ) = karcherMean w from
      funext (weightedPowerMean_zero w)]
    exact isMultivarKuboAndoMean_karcherMean hw
  · exact isMultivarKuboAndoMean_weightedPowerMean_of_mem_Ioc hw ⟨hq_pos, hq.2⟩

end Example5KarcherMean

section MeasurableKarcher
private lemma ite_forall_posDef_congr {m : Type*} {k : ℕ}
    (d₁ d₂ : DecidablePred fun A : Fin k → Matrix m m ℂ ↦ ∀ i, (A i).PosDef)
    {F G : (Fin k → Matrix m m ℂ) → Matrix m m ℂ} {Z : Matrix m m ℂ}
    (hFG : ∀ A, (∀ i, (A i).PosDef) → F A = G A) :
    (fun A ↦ @ite _ (∀ i, (A i).PosDef) (d₁ A) (F A) Z) =
      fun A ↦ @ite _ (∀ i, (A i).PosDef) (d₂ A) (G A) Z := by
  ext1 A
  cases d₁ A with
  | isTrue hA =>
    cases d₂ A with
    | isTrue _ => exact hFG A hA
    | isFalse hn => exact absurd hA hn
  | isFalse hn =>
    cases d₂ A with
    | isTrue hA => exact absurd hA hn
    | isFalse _ => rfl

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]
private lemma measurable_weightedPowerMean_ite_of_mem_Ioc {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (weightedPowerMean w q A) 1) := by
  rw [ite_forall_posDef_congr (fun _ ↦ Classical.propDecidable _)
    (fun _ ↦ Classical.propDecidable _) (fun A _ ↦ weightedPowerMean_of_pos w hq.1 A)]
  exact measurable_deformedMean_ite (isMultivarKuboAndoMean_weightedArithMean (n := n) hw)
    (isKuboAndoRepFun_rpow ⟨hq.1.le, hq.2⟩) (isNonConstantRepFun_rpow hq.1.ne')
private lemma measurable_weightedPowerMean_ite_of_mem_Ico {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {q : ℝ} (hq : q ∈ Ico (-1 : ℝ) 0) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (weightedPowerMean w q A) 1) := by
  rw [ite_forall_posDef_congr (fun _ ↦ Classical.propDecidable _)
    (fun _ ↦ Classical.propDecidable _) (fun A _ ↦ weightedPowerMean_of_neg w hq.2 A)]
  exact measurable_deformedMean_ite (isMultivarKuboAndoMean_weightedHarmMean (n := n) hw)
    (isKuboAndoRepFun_rpow ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    (isNonConstantRepFun_rpow (neg_ne_zero.mpr hq.2.ne))
/-- Borel measurability of the positive-definite-guarded `karcherMean w`. -/
theorem measurable_karcherMean_ite {w : Fin k → ℝ} (hw : IsProbabilityWeights w) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (karcherMean w A) 1) := by
  refine measurable_of_tendsto_metrizable
    (f := fun m (A : Fin k → Matrix n n ℂ) ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _)
        (weightedPowerMean w (1 / (m + 1 : ℝ)) A) 1)
    (fun m ↦ measurable_weightedPowerMean_ite_of_mem_Ioc hw (unit_inv_mem_Ioc m))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  cases Classical.propDecidable (∀ i, (A i).PosDef) with
  | isTrue hA => exact tendsto_weightedPowerMean_seq hw hA
  | isFalse _ => exact tendsto_const_nhds
/-- Borel measurability of the positive-definite-guarded `weightedPowerMean w q` for all
`q ∈ Icc (-1 : ℝ) 1`. -/
theorem measurable_weightedPowerMean_ite {w : Fin k → ℝ} (hw : IsProbabilityWeights w)
    {q : ℝ} (hq : q ∈ Icc (-1 : ℝ) 1) :
    Measurable (fun A : Fin k → Matrix n n ℂ ↦
      @ite _ (∀ i, (A i).PosDef) (Classical.propDecidable _) (weightedPowerMean w q A) 1) := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · exact measurable_weightedPowerMean_ite_of_mem_Ico hw ⟨hq.1, hq_neg⟩
  · rw [ite_forall_posDef_congr (fun _ ↦ Classical.propDecidable _)
      (fun _ ↦ Classical.propDecidable _) (fun A _ ↦ weightedPowerMean_zero w A)]
    exact measurable_karcherMean_ite hw
  · exact measurable_weightedPowerMean_ite_of_mem_Ioc hw ⟨hq_pos, hq.2⟩
end MeasurableKarcher
end Papers.arxiv_2308_06478
