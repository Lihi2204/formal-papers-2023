module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swati Patel, Patrick De Leenheer, "On the
   spectral radius properties of a key matrix in periodic impulse control", arXiv:2310.07616,
   https://arxiv.org/abs/2310.07616. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2310_07616.SpectralRadius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Instances.Matrix

/-!
# Near-Zero Spectral Radius Perturbation and Biological Applications

Formalization of the small-period spectral radius perturbation lemma, the one-dimensional
unstructured population model, and the two-class soil-transmitted helminth (STH) models and
parameterizations from Swati Patel and Patrick De Leenheer, *"On the spectral radius properties
of a key matrix in periodic impulse control"* (`arXiv:2310.07616`).

## Main declarations

* Near-zero perturbation of `r(D e^{τ A})`:
  `Papers.arxiv_2310_07616.existsUnique_strictMax_of_forall_ne`,
  `Papers.arxiv_2310_07616.matSpectralRadius_of_isDiag_strictMax`,
  `Papers.arxiv_2310_07616.contDiffOn_matSpectralRadius_near_zero`,
  `Papers.arxiv_2310_07616.contDiffOn_matSpectralRadius_near_zero_of_existsUnique`,
  `Papers.arxiv_2310_07616.hasDerivAt_matSpectralRadius_zero`,
  `Papers.arxiv_2310_07616.deriv_matSpectralRadius_zero`,
  `Papers.arxiv_2310_07616.strictAntiOn_matSpectralRadius_near_zero`,
  `Papers.arxiv_2310_07616.exists_Ioo_matSpectralRadius_lt_diag`,
  `Papers.arxiv_2310_07616.eventually_nhdsGT_matSpectralRadius_lt`,
  `Papers.arxiv_2310_07616.strictMonoOn_matSpectralRadius_near_zero`,
  `Papers.arxiv_2310_07616.exists_Ioo_diag_lt_matSpectralRadius`,
  `Papers.arxiv_2310_07616.eventually_nhdsGT_diag_lt_matSpectralRadius`.
* Unstructured 1D populations:
  `Papers.arxiv_2310_07616.matSpectralRadius_fin_one_mul_exp_abs`,
  `Papers.arxiv_2310_07616.matSpectralRadius_fin_one_mul_exp`,
  `Papers.arxiv_2310_07616.strictMono_matSpectralRadius_fin_one`,
  `Papers.arxiv_2310_07616.strictMonoOn_matSpectralRadius_fin_one_Ici`,
  `Papers.arxiv_2310_07616.isMinOn_matSpectralRadius_fin_one_zero`,
  `Papers.arxiv_2310_07616.eq_zero_of_isMinOn_matSpectralRadius_fin_one`,
  `Papers.arxiv_2310_07616.strictAnti_matSpectralRadius_fin_one`,
  `Papers.arxiv_2310_07616.strictAntiOn_matSpectralRadius_fin_one_Ici`,
  `Papers.arxiv_2310_07616.tendsto_matSpectralRadius_fin_one_atTop`,
  `Papers.arxiv_2310_07616.tendsto_impulsiveTrajectory_zero_fin_one`.
* Spatially-structured STH models and parameterizations:
  `Papers.arxiv_2310_07616.sthModelMatrix`,
  `Papers.arxiv_2310_07616.sthControlMatrix`,
  `Papers.arxiv_2310_07616.isStrictlyCooperative_sthModelMatrix`,
  `Papers.arxiv_2310_07616.isDiagonallySymmetrizable_sthModelMatrix`,
  `Papers.arxiv_2310_07616.sthModelMatrix_one_one_neg`,
  `Papers.arxiv_2310_07616.isDiag_sthControlMatrix`,
  `Papers.arxiv_2310_07616.sthControlMatrix_diag_mem_Ioc`,
  `Papers.arxiv_2310_07616.sthControlMatrix_strictMax_one`,
  `Papers.arxiv_2310_07616.largestEigenvalue_pos_of_strictlyCooperative_det_neg`,
  `Papers.arxiv_2310_07616.exists_Ioo_matSpectralRadius_lt_one_sthModel`,
  `Papers.arxiv_2310_07616.sthRoundwormA`, `Papers.arxiv_2310_07616.sthRoundwormD`,
  `Papers.arxiv_2310_07616.sthWhipwormA`, `Papers.arxiv_2310_07616.sthWhipwormD`,
  `Papers.arxiv_2310_07616.sthHookwormA`, `Papers.arxiv_2310_07616.sthHookwormD`,
  `Papers.arxiv_2310_07616.sthRoundworm_hypotheses`,
  `Papers.arxiv_2310_07616.sthWhipworm_hypotheses`,
  `Papers.arxiv_2310_07616.sthHookworm_hypotheses`,
  `Papers.arxiv_2310_07616.sthSpecies_satisfy_hypotheses`,
  `Papers.arxiv_2310_07616.sthSpecies_stabilizable_near_zero`.

## Source correspondence

* `Manuscript_arXiv.tex`:
  - Section 4 (small-period boundary lemma): `contDiffOn_matSpectralRadius_near_zero`,
    `hasDerivAt_matSpectralRadius_zero`, `strictAntiOn_matSpectralRadius_near_zero`,
    `strictMonoOn_matSpectralRadius_near_zero`.
  - Section 5.1 (Unstructured populations): `matSpectralRadius_fin_one_mul_exp`,
    `strictMonoOn_matSpectralRadius_fin_one_Ici`, `isMinOn_matSpectralRadius_fin_one_zero`,
    `strictAntiOn_matSpectralRadius_fin_one_Ici`, `tendsto_matSpectralRadius_fin_one_atTop`,
    `tendsto_impulsiveTrajectory_zero_fin_one`.
  - Section 5.2 (Spatially-structured STH model and parameterizations): `sthModelMatrix`,
    `sthControlMatrix`, `sthRoundwormA`, `sthRoundwormD`, `sthWhipwormA`, `sthWhipwormD`,
    `sthHookwormA`, `sthHookwormD`, `sthSpecies_satisfy_hypotheses`, and
    `sthSpecies_stabilizable_near_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_07616

open Filter Matrix Polynomial Set Topology
open scoped Matrix

/-! ### 1. Near-Zero Perturbation of `r(D e^{τ A})` -/

section NearZeroPerturbation

/-- A strict maximizer `k` of the diagonal entries of `D` is automatically the unique strict
maximizer. -/
theorem existsUnique_strictMax_of_forall_ne {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    {k : Fin N} (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    ∃! k' : Fin N, ∀ i : Fin N, i ≠ k' → D i i < D k' k' := by
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  by_contra hne
  exact (hk k' hne).not_gt (hk' k (Ne.symm hne))

/-- For a diagonal matrix `D` with positive diagonal entries and strict maximum at index `k`,
`matSpectralRadius D = D k k`. -/
theorem matSpectralRadius_of_isDiag_strictMax {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    matSpectralRadius D = D k k := by
  have hN : 0 < N := k.pos
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨k, Finset.mem_univ k⟩
  conv_lhs => rw [← hDdiag.diagonal_diag]
  rw [matSpectralRadius_diagonal_nonneg hN (d := D.diag) (fun i ↦ (hDpos i).le)]
  refine le_antisymm ?_ (Finset.le_sup' (Matrix.diag D) (Finset.mem_univ k))
  refine Finset.sup'_le hne (Matrix.diag D) fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik; exact le_rfl
  · exact (hk i hik).le

section OperatorSmoothness

open scoped Matrix.Norms.Operator

private noncomputable def entryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j)

private lemma contDiff_entry_mul_exp {N : ℕ} (D A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    ContDiff ℝ ⊤ (fun τ : ℝ ↦ (D * NormedSpace.exp (τ • A)) i j) := by
  rw [contDiff_iff_contDiffAt]
  intro τ₀
  have h_exp : ContDiffAt ℝ ⊤ (NormedSpace.exp : Matrix (Fin N) (Fin N) ℝ → _) (τ₀ • A) :=
    (NormedSpace.exp_analytic (τ₀ • A)).contDiffAt
  have h_smul : ContDiffAt ℝ ⊤ (fun τ : ℝ ↦ τ • A) τ₀ :=
    contDiffAt_id.smul contDiffAt_const
  have h_prod : ContDiffAt ℝ ⊤ (fun τ : ℝ ↦ D * NormedSpace.exp (τ • A)) τ₀ :=
    contDiffAt_const.mul (h_exp.comp τ₀ h_smul)
  exact (entryCLM (N := N) i j).contDiff.contDiffAt.comp τ₀ h_prod

private lemma hasDerivAt_entry_mul_exp_zero {N : ℕ} (D A : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    HasDerivAt (fun τ : ℝ ↦ (D * NormedSpace.exp (τ • A)) i j) ((D * A) i j) 0 := by
  let _ : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  have h_exp := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A 0
  rw [zero_smul, NormedSpace.exp_zero, mul_one] at h_exp
  exact (entryCLM (N := N) i j).hasFDerivAt.comp_hasDerivAt 0 (h_exp.const_mul D)

end OperatorSmoothness

private noncomputable def hornerQuotient (P : ℝ[X]) (N : ℕ) (r : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N,
    Polynomial.C (∑ m ∈ Finset.Ico (j + 1) (N + 1), P.coeff m * r ^ (m - 1 - j)) *
      Polynomial.X ^ j

private lemma hornerQuotient_coeff (P : ℝ[X]) (N : ℕ) (r : ℝ) (j : ℕ) :
    (hornerQuotient P N r).coeff j =
      if j < N then ∑ m ∈ Finset.Ico (j + 1) (N + 1), P.coeff m * r ^ (m - 1 - j) else 0 := by
  rw [hornerQuotient, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      split_ifs with h
      · exact absurd h.symm hbj
      · rfl
    · intro hmem
      exact absurd (Finset.mem_range.mpr hj) hmem
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : b ≠ j := fun h ↦ hj (h ▸ Finset.mem_range.mp hb)
    split_ifs with h
    · exact absurd h.symm hbj
    · rfl

private lemma mul_hornerQuotient_eq {P : ℝ[X]} {N : ℕ} {r : ℝ}
    (hdeg : P.natDegree ≤ N) (hroot : P.eval r = 0) :
    (Polynomial.X - Polynomial.C r) * hornerQuotient P N r = P := by
  ext d
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, zero_sub, hornerQuotient_coeff]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hp : P = Polynomial.C (P.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero hdeg
      have hev : P.coeff 0 = 0 := by
        simpa using (congrArg (Polynomial.eval r) hp).symm.trans hroot
      simp [hev]
    · simp only [hN, ↓reduceIte]
      have hsum_eval : P.eval r = ∑ m ∈ Finset.range (N + 1), P.coeff m * r ^ m := by
        simpa using Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) r
      rw [hroot, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)] at hsum_eval
      have hmul : r * ∑ m ∈ Finset.Ico 1 (N + 1), P.coeff m * r ^ (m - 1 - 0) =
          ∑ m ∈ Finset.Ico 1 (N + 1), P.coeff m * r ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [Nat.sub_zero, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm1]
      rw [hmul]
      linarith
  | succ j =>
    rw [Polynomial.coeff_X_mul, hornerQuotient_coeff, hornerQuotient_coeff]
    by_cases hj : j < N
    · simp only [hj, ↓reduceIte]
      by_cases hj1 : j + 1 < N
      · simp only [hj1, ↓reduceIte]
        have hsplit :
            (∑ m ∈ Finset.Ico (j + 1) (N + 1), P.coeff m * r ^ (m - 1 - j)) =
              P.coeff (j + 1) +
                ∑ m ∈ Finset.Ico (j + 2) (N + 1), P.coeff m * r ^ (m - 1 - j) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_lt hj1)]
          simp [Nat.succ_eq_add_one]
        have hmul : r * ∑ m ∈ Finset.Ico (j + 2) (N + 1), P.coeff m * r ^ (m - 1 - (j + 1)) =
            ∑ m ∈ Finset.Ico (j + 2) (N + 1), P.coeff m * r ^ (m - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm2 : j + 2 ≤ m := (Finset.mem_Ico.mp hm).1
          have hexp : m - 1 - (j + 1) + 1 = m - 1 - j := by omega
          rw [mul_left_comm, ← pow_succ', hexp]
        rw [hsplit, hmul]
        ring
      · have hjN : j + 1 = N := by omega
        have hnot : ¬ j + 1 < N := by omega
        simp only [hnot, ↓reduceIte, mul_zero, sub_zero]
        rw [hjN]
        have hIco : Finset.Ico N (N + 1) = {N} := by
          ext m
          simp only [Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hIco, Finset.sum_singleton]
        have hexp : N - 1 - j = 0 := by omega
        rw [hexp, pow_zero, mul_one]
    · have hnot : ¬ j + 1 < N := by omega
      simp only [hj, hnot, ↓reduceIte, mul_zero, sub_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma cauchy_root_bound_of_monic {P : ℝ[X]} {N : ℕ} (hN : 0 < N)
    (hmon : P.Monic) (hdeg : P.natDegree = N) {z : ℂ}
    (hroot : (P.map (Complex.ofRealHom : ℝ →+* ℂ)).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ m ∈ Finset.range N, |P.coeff m| := by
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hz1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · push Not at hz1
    have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz1
    let Pc := P.map (Complex.ofRealHom : ℝ →+* ℂ)
    have hPc_deg : Pc.natDegree = N := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, hdeg]
    have hPc_eval : Pc.eval z = 0 := hroot
    rw [Polynomial.eval_eq_sum_range' (hPc_deg ▸ Nat.lt_succ_self N),
      hPc_deg, Finset.sum_range_succ] at hPc_eval
    have hlead : Pc.coeff N = 1 := by
      rw [Polynomial.coeff_map, ← hdeg]
      change Complex.ofRealHom P.leadingCoeff = 1
      rw [hmon.leadingCoeff, map_one]
    rw [hlead, one_mul] at hPc_eval
    have hzpow : z ^ N = - ∑ m ∈ Finset.range N, Pc.coeff m * z ^ m :=
      eq_neg_of_add_eq_zero_right hPc_eval
    have hnorm_pow : ‖z‖ ^ N ≤ ∑ m ∈ Finset.range N, |P.coeff m| * ‖z‖ ^ m := by
      calc
        ‖z‖ ^ N = ‖z ^ N‖ := (norm_pow z N).symm
        _ = ‖∑ m ∈ Finset.range N, Pc.coeff m * z ^ m‖ := by rw [hzpow, norm_neg]
        _ ≤ ∑ m ∈ Finset.range N, ‖Pc.coeff m * z ^ m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.range N, |P.coeff m| * ‖z‖ ^ m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [norm_mul, norm_pow, Polynomial.coeff_map, Complex.ofRealHom_eq_coe,
              Complex.norm_real, Real.norm_eq_abs]
    have hnorm_le : ‖z‖ ^ N ≤ (∑ m ∈ Finset.range N, |P.coeff m|) * ‖z‖ ^ (N - 1) := by
      calc
        ‖z‖ ^ N ≤ ∑ m ∈ Finset.range N, |P.coeff m| * ‖z‖ ^ m := hnorm_pow
        _ ≤ ∑ m ∈ Finset.range N, |P.coeff m| * ‖z‖ ^ (N - 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact pow_le_pow_right₀ hz1.le (Nat.le_pred_of_lt (Finset.mem_range.mp hm))
        _ = (∑ m ∈ Finset.range N, |P.coeff m|) * ‖z‖ ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    have hzpow_pos : 0 < ‖z‖ ^ (N - 1) := pow_pos hzpos (N - 1)
    have hz_split : ‖z‖ ^ N = ‖z‖ * ‖z‖ ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    rw [hz_split] at hnorm_le
    exact (le_of_mul_le_mul_right hnorm_le hzpow_pos).trans
      (le_add_of_nonneg_left zero_le_one)

private noncomputable def nearZeroF {N : ℕ} (D A : Matrix (Fin N) (Fin N) ℝ) (k : Fin N)
    (x : ℝ × (ℝ × (Fin N → ℝ))) : (Fin N → ℝ) × ℝ :=
  (fun i ↦ (∑ j, (D * NormedSpace.exp (x.1 • A)) i j * x.2.2 j) - x.2.1 * x.2.2 i, x.2.2 k - 1)

private noncomputable def nearZeroSliceEquiv {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    (ℝ × (Fin N → ℝ)) ≃L[ℝ] ((Fin N → ℝ) × ℝ) :=
  { toFun := fun p ↦ (fun i ↦ if i = k then -p.1 else (D i i - D k k) * p.2 i, p.2 k)
    invFun := fun q ↦ (-q.1 k, fun i ↦ if i = k then q.2 else q.1 i / (D i i - D k k))
    map_add' := fun p₁ p₂ ↦ by
      ext i
      · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
      · rfl
    map_smul' := fun c p ↦ by
      ext i
      · dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      · simp
    left_inv := fun p ↦ by
      ext i
      · simp
      · dsimp only
        split_ifs with hik
        · subst hik; rfl
        · have hne : D i i - D k k ≠ 0 := sub_ne_zero.mpr (hk i hik).ne
          field_simp [hne]
    right_inv := fun q ↦ by
      ext i
      · dsimp only
        split_ifs with hik
        · subst hik; simp
        · have hne : D i i - D k k ≠ 0 := sub_ne_zero.mpr (hk i hik).ne
          field_simp [hne]
      · simp
    continuous_toFun := by
      refine Continuous.prodMk ?_ ((continuous_apply k).comp continuous_snd)
      rw [continuous_pi_iff]
      intro i
      by_cases hik : i = k <;> simp only [hik, ↓reduceIte]
      · exact continuous_fst.neg
      · exact continuous_const.mul ((continuous_apply i).comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk (((continuous_apply k).comp continuous_fst).neg) ?_
      rw [continuous_pi_iff]
      intro i
      by_cases hik : i = k <;> simp only [hik, ↓reduceIte]
      · exact continuous_snd
      · exact ((continuous_apply i).comp continuous_fst).div_const _ }

private lemma hasFDerivAt_nearZeroF_slice {N : ℕ} (D A : Matrix (Fin N) (Fin N) ℝ)
    (hDdiag : D.IsDiag) {k : Fin N} (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    HasFDerivAt (fun p : ℝ × (Fin N → ℝ) ↦ nearZeroF D A k (0, p))
      (nearZeroSliceEquiv D hk : (ℝ × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × ℝ))
      (D k k, Pi.single k 1) := by
  let p₀ : ℝ × (Fin N → ℝ) := (D k k, Pi.single k 1)
  have hslice : (fun p : ℝ × (Fin N → ℝ) ↦ nearZeroF D A k (0, p)) =
      fun p ↦ (fun i ↦ D i i * p.2 i - p.1 * p.2 i, p.2 k - 1) := by
    funext p; ext i
    · simp only [nearZeroF, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [hDdiag hji.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · rfl
  rw [hslice]
  have hd_snd : HasFDerivAt (fun p : ℝ × (Fin N → ℝ) ↦ p.2 k - 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) p₀ := by
    simpa using (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))).hasFDerivAt (x := p₀)).sub_const 1
  have hd_fst : HasFDerivAt
      (fun p : ℝ × (Fin N → ℝ) ↦ fun i : Fin N ↦ D i i * p.2 i - p.1 * p.2 i)
      (ContinuousLinearMap.pi fun i : Fin N ↦
        D i i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) -
        (p₀.1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) +
        p₀.2 i • ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ))) p₀ := by
    rw [hasFDerivAt_pi]
    intro i
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))).hasFDerivAt (x := p₀) |>.const_mul (D i i)
    have h2 := (ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ)).hasFDerivAt (x := p₀) |>.mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))).hasFDerivAt (x := p₀))
    exact h1.sub h2
  have hL : (nearZeroSliceEquiv D hk : (ℝ × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × ℝ)) =
      (ContinuousLinearMap.pi fun i : Fin N ↦
        D i i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) -
        (p₀.1 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) +
        p₀.2 i • ContinuousLinearMap.fst ℝ ℝ (Fin N → ℝ))).prod
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin N → ℝ))) := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext (funext fun i ↦ ?_) rfl
    by_cases hik : i = k
    · subst hik; simp [nearZeroSliceEquiv, p₀]
    · simp [nearZeroSliceEquiv, p₀, hik]; ring
  rw [hL]
  exact hd_fst.prodMk hd_snd

private lemma nearZero_implicit_branch {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) {k : Fin N} (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    ∃ (r₀ : ℝ → ℝ) (u : ℝ → Fin N → ℝ),
      r₀ 0 = D k k ∧ u 0 = Pi.single k 1 ∧ ContDiffAt ℝ 1 r₀ 0 ∧ ContDiffAt ℝ 1 u 0 ∧
      ∀ᶠ τ in 𝓝 0, (D * NormedSpace.exp (τ • A)) *ᵥ u τ = r₀ τ • u τ ∧ u τ k = 1 := by
  let F := nearZeroF D A k
  let e_k : Fin N → ℝ := Pi.single k 1
  let p₀ : ℝ × (Fin N → ℝ) := (D k k, e_k)
  let x₀ : ℝ × (ℝ × (Fin N → ℝ)) := (0, p₀)
  have hF_cd : ContDiffAt ℝ 1 F x₀ := by
    have h_tau : ContDiff ℝ ⊤ (fun x : ℝ × (ℝ × (Fin N → ℝ)) ↦ x.1) := contDiff_fst
    have h_lam : ContDiff ℝ ⊤ (fun x : ℝ × (ℝ × (Fin N → ℝ)) ↦ x.2.1) :=
      contDiff_fst.comp contDiff_snd
    have h_u : ContDiff ℝ ⊤ (fun x : ℝ × (ℝ × (Fin N → ℝ)) ↦ x.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hF_top : ContDiff ℝ ⊤ F := by
      refine ContDiff.prodMk ?_
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).contDiff.comp
          h_u).sub contDiff_const)
      rw [contDiff_pi]
      intro i
      refine ContDiff.sub (ContDiff.sum fun j _ ↦ ?_) ?_
      · exact ((contDiff_entry_mul_exp D A i j).comp h_tau).mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff.comp h_u)
      · exact h_lam.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff.comp h_u)
    exact hF_top.contDiffAt.of_le le_top
  have hF_diff : HasFDerivAt F (fderiv ℝ F x₀) x₀ :=
    (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hinr : HasFDerivAt (fun p : ℝ × (Fin N → ℝ) ↦ ((0 : ℝ), p))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin N → ℝ))) p₀ :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin N → ℝ))).hasFDerivAt
  have hcomp_eq : fderiv ℝ F x₀ ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin N → ℝ)) =
      (nearZeroSliceEquiv D hk : (ℝ × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × ℝ)) :=
    (hF_diff.comp p₀ hinr).unique (hasFDerivAt_nearZeroF_slice D A hDdiag hk)
  have hinv : (fderiv ℝ F x₀ ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin N → ℝ))).IsInvertible := by
    rw [hcomp_eq]
    exact ContinuousLinearMap.isInvertible_equiv
  let ψ : ℝ → ℝ × (Fin N → ℝ) := hF_cd.implicitFunction (by simp) hinv
  have hψ0 : ψ 0 = p₀ := hF_cd.implicitFunction_apply_self (by simp) hinv
  have hψ_cd : ContDiffAt ℝ 1 ψ 0 := hF_cd.contDiffAt_implicitFunction (by simp) hinv
  have hFx₀ : F x₀ = (0, 0) := by
    ext i
    · simp only [F, nearZeroF, x₀, p₀, e_k, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
      rw [Finset.sum_eq_single k]
      · by_cases hik : i = k
        · subst hik; simp
        · simp [hik, hDdiag hik]
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    · simp [F, nearZeroF, x₀, p₀, e_k]
  have hev_F : ∀ᶠ τ in 𝓝 (0 : ℝ), F (τ, ψ τ) = (0, 0) := by
    filter_upwards [hF_cd.eventually_apply_implicitFunction (by simp) hinv] with τ hτ
    exact hτ.trans hFx₀
  refine ⟨fun τ ↦ (ψ τ).1, fun τ ↦ (ψ τ).2, congrArg Prod.fst hψ0, congrArg Prod.snd hψ0,
    contDiffAt_fst.comp 0 hψ_cd, contDiffAt_snd.comp 0 hψ_cd, ?_⟩
  filter_upwards [hev_F] with τ hτ
  refine ⟨?_, sub_eq_zero.mp (congrArg Prod.snd hτ)⟩
  ext i
  exact sub_eq_zero.mp (congrFun (congrArg Prod.fst hτ) i)

private lemma nearZero_branch_hasDerivAt {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) {k : Fin N} {r₀ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    (hu0 : u 0 = Pi.single k 1) (hu_cd : ContDiffAt ℝ 1 u 0)
    (hev_eig : ∀ᶠ τ in 𝓝 0, (D * NormedSpace.exp (τ • A)) *ᵥ u τ = r₀ τ • u τ ∧ u τ k = 1) :
    HasDerivAt r₀ (D k k * A k k) 0 := by
  let B : ℝ → Matrix (Fin N) (Fin N) ℝ := fun τ ↦ D * NormedSpace.exp (τ • A)
  have hB0 : B 0 = D := by simp [B]
  have hev_r₀ : r₀ =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ ∑ j : Fin N, B τ k j * u τ j := by
    filter_upwards [hev_eig] with τ ⟨hmul, huk⟩
    have hmulk := congrFun hmul k
    dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmulk
    rw [huk, mul_one] at hmulk
    exact hmulk.symm
  have hu_diff : DifferentiableAt ℝ u 0 := hu_cd.differentiableAt one_ne_zero
  have hu_comp_diff : ∀ j : Fin N, DifferentiableAt ℝ (fun τ ↦ u τ j) 0 := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).differentiableAt).comp 0
      hu_diff
  have huk_ev : (fun τ ↦ u τ k) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    hev_eig.mono fun τ hτ ↦ hτ.2
  have huk_deriv : HasDerivAt (fun τ ↦ u τ k) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq huk_ev
  have hterm : ∀ j : Fin N,
      HasDerivAt (fun τ ↦ B τ k j * u τ j)
        ((D * A) k j * u 0 j + B 0 k j * deriv (fun τ ↦ u τ j) 0) 0 := fun j ↦
    (hasDerivAt_entry_mul_exp_zero D A k j).mul (hu_comp_diff j).hasDerivAt
  have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin N, B τ k j * u τ j)
      (∑ j : Fin N, ((D * A) k j * u 0 j + B 0 k j * deriv (fun τ ↦ u τ j) 0)) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hsum_val :
      (∑ j : Fin N, ((D * A) k j * u 0 j + B 0 k j * deriv (fun τ ↦ u τ j) 0)) =
        D k k * A k k := by
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin N, (D * A) k j * u 0 j) = D k k * A k k := by
      rw [hu0, Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one, Matrix.mul_apply]
        rw [Finset.sum_eq_single k]
        · intro m _ hmk
          rw [hDdiag hmk.symm, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ k) hmem
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    have hs2 : (∑ j : Fin N, B 0 k j * deriv (fun τ ↦ u τ j) 0) = 0 := by
      rw [Finset.sum_eq_single k]
      · rw [huk_deriv.deriv, mul_zero]
      · intro j _ hjk
        rw [hB0, hDdiag hjk.symm, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ k) hmem
    rw [hs1, hs2, add_zero]
  rw [hsum_val] at hsum
  exact hsum.congr_of_eventuallyEq hev_r₀

private lemma hornerQuotient_diag_eq {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (k : Fin N) :
    hornerQuotient D.charpoly N (D k k) =
      ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (D i i)) := by
  have hdeg : D.charpoly.natDegree ≤ N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hchar : D.charpoly =
      (Polynomial.X - Polynomial.C (D k k)) *
        ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (D i i)) := by
    conv_lhs => rw [← hDdiag.diagonal_diag, Matrix.charpoly_diagonal]
    simpa [Matrix.diag] using (Finset.mul_prod_erase Finset.univ
      (fun i ↦ Polynomial.X - Polynomial.C (D.diag i)) (Finset.mem_univ k)).symm
  have hroot : D.charpoly.eval (D k k) = 0 := by rw [hchar]; simp
  have hmul := mul_hornerQuotient_eq hdeg hroot
  conv_rhs at hmul => rw [hchar]
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (D k k)) hmul

private lemma nearZero_branch_eq_dim_one {D A : Matrix (Fin 1) (Fin 1) ℝ}
    (hDpos : ∀ i, 0 < D i i) {k : Fin 1} {r₀ : ℝ → ℝ}
    (hr₀0 : r₀ 0 = D k k) (hr₀_cont : ContinuousAt r₀ 0)
    (hev_root : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (D * NormedSpace.exp (τ • A)).charpoly.eval (r₀ τ) = 0) :
    ∀ᶠ τ in 𝓝 0, matSpectralRadius (D * NormedSpace.exp (τ • A)) = r₀ τ := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦ D * NormedSpace.exp (τ • A)
  have hr₀_pos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < r₀ τ :=
    hr₀_cont.eventually (Ioi_mem_nhds (hr₀0.symm ▸ hDpos k))
  filter_upwards [hev_root, hr₀_pos] with τ hroot hpos
  have hdegτ : (B τ).charpoly.natDegree ≤ 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmulτ := mul_hornerQuotient_eq hdegτ hroot
  have hQ1 : hornerQuotient (B τ).charpoly 1 (r₀ τ) = 1 := by
    simp only [hornerQuotient, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    have hIco : Finset.Ico 1 2 = {1} := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    have hd : (B τ).charpoly.natDegree = 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlead : (B τ).charpoly.coeff 1 = 1 := by
      have hlc := (B τ).charpoly_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hd] at hlc
    rw [hIco, Finset.sum_singleton]
    simp [hlead]
  rw [hQ1, mul_one] at hmulτ
  have hmem : (r₀ τ : ℂ) ∈ spectrum ℂ ((B τ).map Complex.ofReal) := by
    change Complex.ofRealHom (r₀ τ) ∈ spectrum ℂ ((B τ).map (Complex.ofRealHom : ℝ →+* ℂ))
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
      Polynomial.isRoot_map_iff Complex.ofRealHom.injective]
    exact hroot
  refine le_antisymm ?_ ?_
  · rw [matSpectralRadius_le_iff_forall_mem_spectrum hpos.le]
    intro μ hμ
    change μ ∈ spectrum ℂ ((B τ).map (Complex.ofRealHom : ℝ →+* ℂ)) at hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, ← hmulτ] at hμ
    have hμ_eq : μ = (r₀ τ : ℂ) := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hμ
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] using
      norm_le_matSpectralRadius_of_mem_spectrum hmem

private lemma hornerQuotient_diag_lower_bound {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) (k : Fin N) {dMax R₀ : ℝ}
    (hdMax : ∀ i ∈ Finset.univ.erase k, D i i ≤ dMax) (hR₀_gt : dMax < R₀)
    {μ : ℂ} (hR₀_le : R₀ ≤ ‖μ‖) :
    (R₀ - dMax) ^ (N - 1) ≤
      ‖((hornerQuotient D.charpoly N (D k k)).map (Complex.ofRealHom : ℝ →+* ℂ)).eval μ‖ := by
  let s : Finset (Fin N) := Finset.univ.erase k
  rw [hornerQuotient_diag_eq hDdiag k, Polynomial.map_prod, Polynomial.eval_prod]
  have hnorm_prod : ‖∏ i ∈ s, ((Polynomial.X - Polynomial.C (D i i)).map
      (Complex.ofRealHom : ℝ →+* ℂ)).eval μ‖ = ∏ i ∈ s, ‖μ - (D i i : ℂ)‖ := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_sub]
  rw [hnorm_prod]
  have hcard : s.card = N - 1 := by simp [s, Finset.card_erase_of_mem (Finset.mem_univ k)]
  calc
    (R₀ - dMax) ^ (N - 1) = ∏ _i ∈ s, (R₀ - dMax) := by simp [Finset.prod_const, hcard]
    _ ≤ ∏ i ∈ s, ‖μ - (D i i : ℂ)‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (sub_pos.mpr hR₀_gt).le) fun i hi ↦ ?_
        have hi_le : D i i ≤ dMax := hdMax i hi
        have hsub : ‖μ‖ - ‖(D i i : ℂ)‖ ≤ ‖μ - (D i i : ℂ)‖ := norm_sub_norm_le _ _
        have hdi : ‖(D i i : ℂ)‖ = D i i := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hDpos i)]
        linarith

private lemma hornerQuotient_eval_diff_le {N : ℕ} (P₀ P₁ : ℝ[X]) (r₀ r₁ M : ℝ) {μ : ℂ}
    (hμ_bound : ‖μ‖ ≤ M)
    (hQμ : ((hornerQuotient P₁ N r₁).map (Complex.ofRealHom : ℝ →+* ℂ)).eval μ = 0) :
    ‖((hornerQuotient P₀ N r₀).map (Complex.ofRealHom : ℝ →+* ℂ)).eval μ‖ ≤
      ∑ j ∈ Finset.range N,
        |(hornerQuotient P₁ N r₁).coeff j - (hornerQuotient P₀ N r₀).coeff j| * M ^ j := by
  have hdiff_eval :
      ((hornerQuotient P₀ N r₀).map (Complex.ofRealHom : ℝ →+* ℂ)).eval μ =
      (((hornerQuotient P₀ N r₀ - hornerQuotient P₁ N r₁).map
        (Complex.ofRealHom : ℝ →+* ℂ)).eval μ) := by
    simp [Polynomial.map_sub, hQμ]
  have hsub_sum :
      hornerQuotient P₀ N r₀ - hornerQuotient P₁ N r₁ =
      ∑ j ∈ Finset.range N, Polynomial.C
        ((hornerQuotient P₀ N r₀).coeff j - (hornerQuotient P₁ N r₁).coeff j) *
        Polynomial.X ^ j := by
    ext d
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < N
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd
        split_ifs with h
        · exact absurd h.symm hbd
        · rfl
      · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
    · rw [hornerQuotient_coeff, hornerQuotient_coeff]
      simp only [hd, ↓reduceIte, sub_self]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbd : b ≠ d := fun h ↦ hd (h ▸ Finset.mem_range.mp hb)
      split_ifs with h
      · exact absurd h.symm hbd
      · rfl
  rw [hdiff_eval, hsub_sum, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    norm_mul, norm_pow, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg μ) hμ_bound j) (abs_nonneg _)

private lemma nearZero_branch_eq_matSpectralRadius {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {r₀ : ℝ → ℝ} {u : ℝ → Fin N → ℝ}
    (hr₀0 : r₀ 0 = D k k) (hr₀_cont : ContinuousAt r₀ 0)
    (hev_eig : ∀ᶠ τ in 𝓝 0, (D * NormedSpace.exp (τ • A)) *ᵥ u τ = r₀ τ • u τ ∧ u τ k = 1) :
    ∀ᶠ τ in 𝓝 0, matSpectralRadius (D * NormedSpace.exp (τ • A)) = r₀ τ := by
  let B : ℝ → Matrix (Fin N) (Fin N) ℝ := fun τ ↦ D * NormedSpace.exp (τ • A)
  have hB0 : B 0 = D := by simp [B]
  have hN : 0 < N := k.pos
  have hB_cont : Continuous B :=
    continuous_matrix fun i j ↦ (contDiff_entry_mul_exp D A i j).continuous
  have hbound_cont : Continuous fun τ : ℝ ↦
      1 + ∑ m ∈ Finset.range N, |(B τ).charpoly.coeff m| :=
    continuous_const.add (continuous_finsetSum _ fun m _ ↦
      ((Matrix.continuous_charpoly_coeff m).comp hB_cont).abs)
  have hIcc_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨τₘ, _, hτₘ⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hbound_cont.continuousOn
  let M : ℝ := 1 + ∑ m ∈ Finset.range N, |(B τₘ).charpoly.coeff m|
  have hev_root : ∀ᶠ τ in 𝓝 (0 : ℝ), (B τ).charpoly.eval (r₀ τ) = 0 := by
    filter_upwards [hev_eig] with τ ⟨hmul, huk⟩
    have hu_ne : u τ ≠ 0 := fun h ↦ by simp [h] at huk
    have hker : (Matrix.scalar (Fin N) (r₀ τ) - B τ) *ᵥ u τ = 0 := by
      ext i
      have hmi := congrFun hmul i
      simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
        Pi.zero_apply]
      rw [hmi, Pi.smul_apply, smul_eq_mul, sub_self]
    rw [Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨u τ, hu_ne, hker⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | _
  · have hN_eq : N = 1 := hN1.symm
    subst hN_eq
    exact nearZero_branch_eq_dim_one hDpos hr₀0 hr₀_cont hev_root
  · let s : Finset (Fin N) := Finset.univ.erase k
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ k := by
        by_contra hall
        push Not at hall
        have hcard : Fintype.card (Fin N) ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
        rw [Fintype.card_fin] at hcard; omega
      exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
    let dMax : ℝ := s.sup' hs fun i ↦ D i i
    have hdMax_lt : dMax < D k k := by
      rw [Finset.sup'_lt_iff]; exact fun i hi ↦ hk i (Finset.mem_erase.mp hi).1
    let R₀ : ℝ := (dMax + D k k) / 2
    have hR₀_gt : dMax < R₀ := by dsimp only [R₀]; linarith
    have hR₀_lt : R₀ < D k k := by dsimp only [R₀]; linarith
    have hdMax_pos : 0 < dMax := by
      obtain ⟨j, hj⟩ := hs
      exact (hDpos j).trans_le (Finset.le_sup' (fun i ↦ D i i) hj)
    have hR₀_pos : 0 < R₀ := hdMax_pos.trans hR₀_gt
    let c₀ : ℝ := (R₀ - dMax) ^ (N - 1)
    have hc₀_pos : 0 < c₀ := pow_pos (sub_pos.mpr hR₀_gt) (N - 1)
    have hcoeff_cont : ∀ j : ℕ, ContinuousAt (fun τ ↦
        (hornerQuotient (B τ).charpoly N (r₀ τ)).coeff j) 0 := fun j ↦ by
      simp_rw [hornerQuotient_coeff]
      by_cases hj : j < N
      · simp only [hj, ↓reduceIte]
        exact tendsto_finsetSum _ fun m _ ↦
          ((Matrix.continuous_charpoly_coeff m).comp hB_cont).continuousAt.mul (hr₀_cont.pow _)
      · simp only [hj, ↓reduceIte]; exact continuousAt_const
    have herr_cont : ContinuousAt (fun τ ↦ ∑ j ∈ Finset.range N,
        |(hornerQuotient (B τ).charpoly N (r₀ τ)).coeff j -
          (hornerQuotient (B 0).charpoly N (r₀ 0)).coeff j| * M ^ j) 0 :=
      tendsto_finsetSum _ fun j _ ↦
        ((hcoeff_cont j).sub continuousAt_const).abs.mul continuousAt_const
    have hev_err : ∀ᶠ τ in 𝓝 (0 : ℝ), (∑ j ∈ Finset.range N,
        |(hornerQuotient (B τ).charpoly N (r₀ τ)).coeff j -
          (hornerQuotient (B 0).charpoly N (r₀ 0)).coeff j| * M ^ j) < c₀ :=
      herr_cont.eventually (Iio_mem_nhds (by simpa using hc₀_pos))
    filter_upwards [hev_root, Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1),
      hr₀_cont.eventually (Ioi_mem_nhds (hr₀0.symm ▸ hR₀_lt)), hev_err]
      with τ hroot hIcc hr₀_gt herr
    have hpos : 0 < r₀ τ := hR₀_pos.trans hr₀_gt
    have hmem : (r₀ τ : ℂ) ∈ spectrum ℂ ((B τ).map Complex.ofReal) := by
      change Complex.ofRealHom (r₀ τ) ∈ spectrum ℂ ((B τ).map (Complex.ofRealHom : ℝ →+* ℂ))
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
        Polynomial.isRoot_map_iff Complex.ofRealHom.injective]
      exact hroot
    refine le_antisymm ?_ ?_
    · rw [matSpectralRadius_le_iff_forall_mem_spectrum hpos.le]
      intro μ hμ
      have hμ_bound : ‖μ‖ ≤ M := by
        have hμroot : ((B τ).charpoly.map (Complex.ofRealHom : ℝ →+* ℂ)).IsRoot μ := by
          change μ ∈ spectrum ℂ ((B τ).map (Complex.ofRealHom : ℝ →+* ℂ)) at hμ
          rwa [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hμ
        have hdeg : (B τ).charpoly.natDegree = N := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact (cauchy_root_bound_of_monic hN (B τ).charpoly_monic hdeg hμroot).trans (hτₘ hIcc)
      have hdegτ : (B τ).charpoly.natDegree ≤ N := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hmulτ := mul_hornerQuotient_eq hdegτ hroot
      change μ ∈ spectrum ℂ ((B τ).map (Complex.ofRealHom : ℝ →+* ℂ)) at hμ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, ← hmulτ,
        Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.eval_mul] at hμ
      rcases mul_eq_zero.mp hμ with hlin | hQμ
      · have hμ_eq : μ = (r₀ τ : ℂ) := by simpa [sub_eq_zero] using hlin
        rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      · by_contra hgt
        push Not at hgt
        have hQ0_lower : c₀ ≤ ‖((hornerQuotient (B 0).charpoly N (r₀ 0)).map
            (Complex.ofRealHom : ℝ →+* ℂ)).eval μ‖ := by
          simpa [hB0, hr₀0, c₀] using hornerQuotient_diag_lower_bound hDdiag hDpos k
            (fun i hi ↦ Finset.le_sup' (fun j ↦ D j j) hi) hR₀_gt (hr₀_gt.trans hgt).le
        have hQ_diff := hornerQuotient_eval_diff_le (B 0).charpoly (B τ).charpoly (r₀ 0) (r₀ τ)
          M hμ_bound hQμ
        linarith
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] using
        norm_le_matSpectralRadius_of_mem_spectrum hmem

private lemma nearZero_branch {N : ℕ} {D A : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) :
    ∃ r₀ : ℝ → ℝ,
      r₀ 0 = D k k ∧
      ContDiffAt ℝ 1 r₀ 0 ∧
      HasDerivAt r₀ (D k k * A k k) 0 ∧
      ∀ᶠ τ in 𝓝 0, matSpectralRadius (D * NormedSpace.exp (τ • A)) = r₀ τ := by
  obtain ⟨r₀, u, hr₀0, hu0, hr₀_cd, hu_cd, hev_eig⟩ :=
    nearZero_implicit_branch (A := A) hDdiag hk
  exact ⟨r₀, hr₀0, hr₀_cd, nearZero_branch_hasDerivAt hDdiag hu0 hu_cd hev_eig,
    nearZero_branch_eq_matSpectralRadius hDdiag hDpos hk hr₀0 hr₀_cd.continuousAt hev_eig⟩

/-- **Near-zero continuous differentiability**: if `D` is diagonal with positive diagonal entries
and has a strict maximum at index `k`, then `τ ↦ matSpectralRadius (D * exp (τ • A))` is `C¹` on
some open interval `(-ε, ε)` around `0`. -/
theorem contDiffOn_matSpectralRadius_near_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ ε > 0, ContDiffOn ℝ 1
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ioo (-ε) ε) := by
  obtain ⟨r₀, _, hr₀_cd, _, hev⟩ := nearZero_branch (A := A) hDdiag hDpos hk
  have hcd_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 r₀ τ :=
    hr₀_cd.eventually (by simp)
  have hmem : {τ : ℝ | ContDiffAt ℝ 1 r₀ τ ∧
      matSpectralRadius (D * NormedSpace.exp (τ • A)) = r₀ τ} ∈ 𝓝 (0 : ℝ) :=
    hcd_ev.and hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε, hε, ?_⟩
  rw [isOpen_Ioo.contDiffOn_iff]
  intro τ hτ
  have hτball : τ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hτ
  have hτ_cd : ContDiffAt ℝ 1 r₀ τ := (hball hτball).1
  have heq_nhds : (fun t : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (t • A))) =ᶠ[𝓝 τ] r₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hτball] with t ht
    exact (hball ht).2
  exact hτ_cd.congr_of_eventuallyEq heq_nhds

/-- Existence-and-uniqueness formulation of near-zero continuous differentiability of
`τ ↦ matSpectralRadius (D * exp (τ • A))`. -/
theorem contDiffOn_matSpectralRadius_near_zero_of_existsUnique {N : ℕ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i)
    (hk : ∃! k : Fin N, ∀ i : Fin N, i ≠ k → D i i < D k k) (A : Matrix (Fin N) (Fin N) ℝ) :
    ∃ ε > 0, ContDiffOn ℝ 1
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ioo (-ε) ε) := by
  obtain ⟨k, hkk, _⟩ := hk
  exact contDiffOn_matSpectralRadius_near_zero hDdiag hDpos hkk A

/-- **Near-zero derivative formula**: if `D` is diagonal with positive diagonal entries and strict
maximum at `k`, then `τ ↦ matSpectralRadius (D * exp (τ • A))` has derivative `D k k * A k k` at
`τ = 0`. -/
theorem hasDerivAt_matSpectralRadius_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (A : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A)))
      (D k k * A k k) 0 := by
  obtain ⟨r₀, _, _, hr₀_deriv, hev⟩ := nearZero_branch (A := A) hDdiag hDpos hk
  exact hr₀_deriv.congr_of_eventuallyEq hev

/-- Value of `deriv (fun τ ↦ matSpectralRadius (D * exp (τ • A))) 0` under a strict maximum at
diagonal entry `k`. -/
theorem deriv_matSpectralRadius_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) (A : Matrix (Fin N) (Fin N) ℝ) :
    deriv (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) 0 = D k k * A k k :=
  (hasDerivAt_matSpectralRadius_zero hDdiag hDpos hk A).deriv

/-- **Near-zero strict decrease**: if `D` is diagonal with positive diagonal entries, has a strict
maximum at `k`, and `A k k < 0`, then `τ ↦ matSpectralRadius (D * exp (τ • A))` is strictly
antitone on `(-ε, ε)` for some `ε > 0`. -/
theorem strictAntiOn_matSpectralRadius_near_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : A k k < 0) :
    ∃ ε > 0, StrictAntiOn
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ioo (-ε) ε) := by
  let f : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  obtain ⟨ε₁, hε₁, hcd⟩ := contDiffOn_matSpectralRadius_near_zero hDdiag hDpos hk A
  have hfderiv : ContinuousOn (fderiv ℝ f) (Ioo (-ε₁) ε₁) := by
    have h0 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_Ioo).mp hcd
    exact contDiffOn_zero.mp h0.2.2
  have hderiv_cont : ContinuousOn (deriv f) (Ioo (-ε₁) ε₁) := by
    have hEq : deriv f = fun τ ↦ fderiv ℝ f τ (1 : ℝ) := funext fun τ ↦ by simp
    rw [hEq]
    exact hfderiv.clm_apply continuousOn_const
  have hderiv0 : deriv f 0 < 0 := by
    rw [deriv_matSpectralRadius_zero hDdiag hDpos hk A]
    exact mul_neg_of_pos_of_neg (hDpos k) hAkk
  have hcont_at : ContinuousAt (deriv f) 0 :=
    hderiv_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₁, hε₁⟩)
  have hev_neg : ∀ᶠ τ in 𝓝 (0 : ℝ), deriv f τ < 0 := hcont_at.eventually (Iio_mem_nhds hderiv0)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhds_iff.mp hev_neg
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨ε, hε, strictAntiOn_of_deriv_neg (convex_Ioo (-ε) ε) ?_ ?_⟩
  · refine hcd.continuousOn.mono fun τ hτ ↦ ?_
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ ε₂)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_left ε₁ ε₂)⟩
  · intro τ hτ
    rw [interior_Ioo] at hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε₁ ε₂)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_right ε₁ ε₂)⟩

/-- If `D` is diagonal with positive entries and strict maximum at `k`, and `A k k < 0`, then
`matSpectralRadius (D * exp (τ • A)) < D k k` for all `τ ∈ (0, ε)` for some `ε > 0`. -/
theorem exists_Ioo_matSpectralRadius_lt_diag {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : A k k < 0) :
    ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      matSpectralRadius (D * NormedSpace.exp (τ • A)) < D k k := by
  obtain ⟨ε, hε, hanti⟩ := strictAntiOn_matSpectralRadius_near_zero hDdiag hDpos hk hAkk
  refine ⟨ε, hε, fun τ hτ ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hτ_mem : τ ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε).trans hτ.1, hτ.2⟩
  have hlt := hanti h0_mem hτ_mem hτ.1
  dsimp only at hlt
  rwa [zero_smul, NormedSpace.exp_zero, mul_one,
    matSpectralRadius_of_isDiag_strictMax hDdiag hDpos hk] at hlt

/-- Filter-within-`𝓝[>] 0` form of strict spectral-radius decrease near zero when `A k k < 0`. -/
theorem eventually_nhdsGT_matSpectralRadius_lt {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : A k k < 0) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), matSpectralRadius (D * NormedSpace.exp (τ • A)) < D k k := by
  obtain ⟨ε, hε, hlt⟩ := exists_Ioo_matSpectralRadius_lt_diag hDdiag hDpos hk hAkk
  exact eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem (Iio_mem_nhds hε)
    fun τ hτ hτpos ↦ hlt τ ⟨hτpos, hτ⟩)

/-- **Near-zero strict increase**: if `D` is diagonal with positive diagonal entries, has a strict
maximum at `k`, and `0 < A k k`, then `τ ↦ matSpectralRadius (D * exp (τ • A))` is strictly
monotone on `(-ε, ε)` for some `ε > 0`. -/
theorem strictMonoOn_matSpectralRadius_near_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : 0 < A k k) :
    ∃ ε > 0, StrictMonoOn
      (fun τ : ℝ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))) (Ioo (-ε) ε) := by
  let f : ℝ → ℝ := fun τ ↦ matSpectralRadius (D * NormedSpace.exp (τ • A))
  obtain ⟨ε₁, hε₁, hcd⟩ := contDiffOn_matSpectralRadius_near_zero hDdiag hDpos hk A
  have hfderiv : ContinuousOn (fderiv ℝ f) (Ioo (-ε₁) ε₁) := by
    have h0 := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_Ioo).mp hcd
    exact contDiffOn_zero.mp h0.2.2
  have hderiv_cont : ContinuousOn (deriv f) (Ioo (-ε₁) ε₁) := by
    have hEq : deriv f = fun τ ↦ fderiv ℝ f τ (1 : ℝ) := funext fun τ ↦ by simp
    rw [hEq]
    exact hfderiv.clm_apply continuousOn_const
  have hderiv0 : 0 < deriv f 0 := by
    rw [deriv_matSpectralRadius_zero hDdiag hDpos hk A]
    exact mul_pos (hDpos k) hAkk
  have hcont_at : ContinuousAt (deriv f) 0 :=
    hderiv_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₁, hε₁⟩)
  have hev_pos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < deriv f τ := hcont_at.eventually (Ioi_mem_nhds hderiv0)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhds_iff.mp hev_pos
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨ε, hε, strictMonoOn_of_deriv_pos (convex_Ioo (-ε) ε) ?_ ?_⟩
  · refine hcd.continuousOn.mono fun τ hτ ↦ ?_
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ ε₂)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_left ε₁ ε₂)⟩
  · intro τ hτ
    rw [interior_Ioo] at hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε₁ ε₂)) hτ.1,
      lt_of_lt_of_le hτ.2 (min_le_right ε₁ ε₂)⟩

/-- If `D` is diagonal with positive entries and strict maximum at `k`, and `0 < A k k`, then
`D k k < matSpectralRadius (D * exp (τ • A))` for all `τ ∈ (0, ε)` for some `ε > 0`. -/
theorem exists_Ioo_diag_lt_matSpectralRadius {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : 0 < A k k) :
    ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      D k k < matSpectralRadius (D * NormedSpace.exp (τ • A)) := by
  obtain ⟨ε, hε, hmono⟩ := strictMonoOn_matSpectralRadius_near_zero hDdiag hDpos hk hAkk
  refine ⟨ε, hε, fun τ hτ ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hτ_mem : τ ∈ Ioo (-ε) ε := ⟨(neg_lt_zero.mpr hε).trans hτ.1, hτ.2⟩
  have hlt := hmono h0_mem hτ_mem hτ.1
  dsimp only at hlt
  rwa [zero_smul, NormedSpace.exp_zero, mul_one,
    matSpectralRadius_of_isDiag_strictMax hDdiag hDpos hk] at hlt

/-- Filter-within-`𝓝[>] 0` form of strict spectral-radius increase near zero when `0 < A k k`. -/
theorem eventually_nhdsGT_diag_lt_matSpectralRadius {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hDdiag : D.IsDiag) (hDpos : ∀ i, 0 < D i i) {k : Fin N}
    (hk : ∀ i : Fin N, i ≠ k → D i i < D k k) {A : Matrix (Fin N) (Fin N) ℝ}
    (hAkk : 0 < A k k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), D k k < matSpectralRadius (D * NormedSpace.exp (τ • A)) := by
  obtain ⟨ε, hε, hlt⟩ := exists_Ioo_diag_lt_matSpectralRadius hDdiag hDpos hk hAkk
  exact eventually_nhdsWithin_iff.mpr (Filter.eventually_of_mem (Iio_mem_nhds hε)
    fun τ hτ hτpos ↦ hlt τ ⟨hτpos, hτ⟩)

end NearZeroPerturbation

/-! ### 2. Unstructured 1D Populations -/

section Unstructured1D

/-- General `1 × 1` spectral radius formula: for any `d a τ : ℝ`,
`matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])) = |d| * Real.exp (a * τ)`. -/
theorem matSpectralRadius_fin_one_mul_exp_abs (d a τ : ℝ) :
    matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])) = |d| * Real.exp (a * τ) := by
  have hd_diag : !![d] = Matrix.diagonal (fun _ : Fin 1 ↦ d) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have ha_diag : τ • !![a] = Matrix.diagonal (fun _ : Fin 1 ↦ a * τ) := by
    ext i j; fin_cases i; fin_cases j; simp [smul_eq_mul, mul_comm]
  rw [hd_diag, ha_diag, Matrix.exp_diagonal]
  have hexp_fn : NormedSpace.exp (fun _ : Fin 1 ↦ a * τ) = fun _ : Fin 1 ↦ Real.exp (a * τ) := by
    ext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [hexp_fn, Matrix.diagonal_mul_diagonal, matSpectralRadius_diagonal one_pos]
  have hsup : (Finset.univ.sup' ⟨(0 : Fin 1), Finset.mem_univ _⟩
      fun _ : Fin 1 ↦ |d * Real.exp (a * τ)|) = |d * Real.exp (a * τ)| :=
    Finset.sup'_const _ _
  rw [hsup, abs_mul, abs_of_pos (Real.exp_pos (a * τ))]

/-- Positive-control `1 × 1` spectral radius formula: when `0 < d`,
`matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])) = d * Real.exp (a * τ)`. -/
theorem matSpectralRadius_fin_one_mul_exp {d : ℝ} (hd : 0 < d) (a τ : ℝ) :
    matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])) = d * Real.exp (a * τ) := by
  rw [matSpectralRadius_fin_one_mul_exp_abs, abs_of_pos hd]

/-- When `0 < d` and `0 < a`, the `1 × 1` spectral radius map `τ ↦ r(!![d] * exp (τ • !![a]))`
is strictly increasing on `ℝ`. -/
theorem strictMono_matSpectralRadius_fin_one {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    StrictMono (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a]))) := by
  intro τ₁ τ₂ hτ
  simp only [matSpectralRadius_fin_one_mul_exp hd]
  exact mul_lt_mul_of_pos_left (Real.exp_strictMono (mul_lt_mul_of_pos_left hτ ha)) hd

/-- When `0 < d` and `0 < a`, the `1 × 1` spectral radius map is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_matSpectralRadius_fin_one_Ici {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    StrictMonoOn (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])))
      (Ici 0) :=
  (strictMono_matSpectralRadius_fin_one hd ha).strictMonoOn (Ici 0)

/-- When `0 < d` and `0 < a`, the `1 × 1` spectral radius map on `[0, ∞)` attains its global
minimum at `τ = 0`. -/
theorem isMinOn_matSpectralRadius_fin_one_zero {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    IsMinOn (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a]))) (Ici 0) 0 := by
  intro τ hτ
  rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hpos
  · exact le_rfl
  · exact (strictMono_matSpectralRadius_fin_one hd ha hpos).le

/-- When `0 < d` and `0 < a`, `τ = 0` is the unique minimizer of the `1 × 1` spectral radius map
on `[0, ∞)`. -/
theorem eq_zero_of_isMinOn_matSpectralRadius_fin_one {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ))
    (hmin : IsMinOn (fun t : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (t • !![a])))
      (Ici 0) τ) :
    τ = 0 := by
  by_contra hne
  have hpos : 0 < τ := lt_of_le_of_ne (mem_Ici.mp hτ) (Ne.symm hne)
  have hlt := strictMono_matSpectralRadius_fin_one hd ha hpos
  exact hlt.not_ge (hmin (mem_Ici.mpr le_rfl))

/-- When `0 < d` and `a < 0`, the `1 × 1` spectral radius map `τ ↦ r(!![d] * exp (τ • !![a]))`
is strictly decreasing on `ℝ`. -/
theorem strictAnti_matSpectralRadius_fin_one {d a : ℝ} (hd : 0 < d) (ha : a < 0) :
    StrictAnti (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a]))) := by
  intro τ₁ τ₂ hτ
  simp only [matSpectralRadius_fin_one_mul_exp hd]
  exact mul_lt_mul_of_pos_left
    (Real.exp_strictMono (mul_lt_mul_of_neg_left hτ ha)) hd

/-- When `0 < d` and `a < 0`, the `1 × 1` spectral radius map is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_matSpectralRadius_fin_one_Ici {d a : ℝ} (hd : 0 < d) (ha : a < 0) :
    StrictAntiOn (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])))
      (Ici 0) :=
  (strictAnti_matSpectralRadius_fin_one hd ha).strictAntiOn (Ici 0)

/-- When `0 < d` and `a < 0`, the `1 × 1` spectral radius map tends to `0` as `τ → +∞`. -/
theorem tendsto_matSpectralRadius_fin_one_atTop {d a : ℝ} (hd : 0 < d) (ha : a < 0) :
    Tendsto (fun τ : ℝ ↦ matSpectralRadius (!![d] * NormedSpace.exp (τ • !![a])))
      atTop (𝓝 0) := by
  simp_rw [matSpectralRadius_fin_one_mul_exp hd]
  have hlin : Tendsto (fun τ : ℝ ↦ a * τ) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg ha tendsto_id
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

/-- Asymptotic stability criterion for the 1D impulsive system `dx/dt = a x`,
`x(n τ^+) = d x(n τ^-)`: when `0 < d`, `0 < τ`, and `d * Real.exp (a * τ) < 1`, every
impulsive trajectory converges to `0` as `t → +∞`. -/
theorem tendsto_impulsiveTrajectory_zero_fin_one {d a τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hlt : d * Real.exp (a * τ) < 1) (x₀ : Fin 1 → ℝ) :
    Tendsto (impulsiveTrajectory !![a] !![d] τ x₀) atTop (𝓝 0) :=
  tendsto_impulsiveTrajectory_zero_of_matSpectralRadius_lt_one hτ
    (by rwa [matSpectralRadius_fin_one_mul_exp hd]) x₀

end Unstructured1D

/-! ### 3. Spatially-Structured Soil-Transmitted Helminth (STH) Model and Parameterizations -/

section STHModel

/-- Two-class host–larvae linear ODE system matrix `A` for soil-transmitted helminth dynamics:
`!![-μ₁, β * N; lam, -(μ₂ + β * N)]`. -/
def sthModelMatrix (μ₁ μ₂ β N lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-μ₁, β * N; lam, -(μ₂ + β * N)]

/-- Definitional unfolding of `sthModelMatrix`. -/
theorem sthModelMatrix_def (μ₁ μ₂ β N lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam = !![-μ₁, β * N; lam, -(μ₂ + β * N)] := rfl

/-- Entrywise evaluation of `sthModelMatrix`. -/
@[simp, grind =]
theorem sthModelMatrix_00 (μ₁ μ₂ β N lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam 0 0 = -μ₁ := rfl

@[simp, grind =]
theorem sthModelMatrix_01 (μ₁ μ₂ β N lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam 0 1 = β * N := rfl

@[simp, grind =]
theorem sthModelMatrix_10 (μ₁ μ₂ β N lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam 1 0 = lam := rfl

@[simp, grind =]
theorem sthModelMatrix_11 (μ₁ μ₂ β N lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam 1 1 = -(μ₂ + β * N) := rfl

/-- Impulsive MDA control matrix `D = !![1 - c * δ, 0; 0, 1]` targeting adult worms in hosts
while leaving external larvae untouched. -/
def sthControlMatrix (c δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - c * δ, 0; 0, 1]

/-- Definitional unfolding of `sthControlMatrix`. -/
theorem sthControlMatrix_def (c δ : ℝ) :
    sthControlMatrix c δ = !![1 - c * δ, 0; 0, 1] := rfl

/-- Entrywise evaluation of `sthControlMatrix`. -/
@[simp, grind =]
theorem sthControlMatrix_00 (c δ : ℝ) : sthControlMatrix c δ 0 0 = 1 - c * δ := rfl

@[simp, grind =]
theorem sthControlMatrix_01 (c δ : ℝ) : sthControlMatrix c δ 0 1 = 0 := rfl

@[simp, grind =]
theorem sthControlMatrix_10 (c δ : ℝ) : sthControlMatrix c δ 1 0 = 0 := rfl

@[simp, grind =]
theorem sthControlMatrix_11 (c δ : ℝ) : sthControlMatrix c δ 1 1 = 1 := rfl

/-- When `0 < β`, `0 < N`, and `0 < lam`, the STH model matrix is strictly cooperative. -/
theorem isStrictlyCooperative_sthModelMatrix (μ₁ μ₂ : ℝ) {β N lam : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hlam : 0 < lam) :
    IsStrictlyCooperative (sthModelMatrix μ₁ μ₂ β N lam) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact mul_pos hβ hN
  · exact hlam
  · exact absurd rfl hij

/-- When `0 < β`, `0 < N`, and `0 < lam`, the STH model matrix is diagonally symmetrizable. -/
theorem isDiagonallySymmetrizable_sthModelMatrix (μ₁ μ₂ : ℝ) {β N lam : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hlam : 0 < lam) :
    IsDiagonallySymmetrizable (sthModelMatrix μ₁ μ₂ β N lam) :=
  isDiagonallySymmetrizable_fin_two_of_isStrictlyCooperative
    (isStrictlyCooperative_sthModelMatrix μ₁ μ₂ hβ hN hlam)

/-- When `0 ≤ μ₂`, `0 < β`, and `0 < N`, the larvae diagonal entry `(1, 1)` of `sthModelMatrix`
is strictly negative. -/
theorem sthModelMatrix_one_one_neg (μ₁ : ℝ) {μ₂ β N : ℝ} (hμ₂ : 0 ≤ μ₂)
    (hβ : 0 < β) (hN : 0 < N) (lam : ℝ) :
    sthModelMatrix μ₁ μ₂ β N lam 1 1 < 0 := by
  simp only [sthModelMatrix_11]
  linarith [mul_pos hβ hN]

/-- The STH control matrix `sthControlMatrix c δ` is diagonal. -/
theorem isDiag_sthControlMatrix (c δ : ℝ) : (sthControlMatrix c δ).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- When `0 < c * δ` and `c * δ < 1`, both diagonal entries of `sthControlMatrix c δ` lie in
`(0, 1]`. -/
theorem sthControlMatrix_diag_mem_Ioc {c δ : ℝ} (hcδ0 : 0 < c * δ) (hcδ1 : c * δ < 1) :
    ∀ i : Fin 2, sthControlMatrix c δ i i ∈ Ioc (0 : ℝ) 1 := by
  intro i
  fin_cases i
  · exact ⟨sub_pos.mpr hcδ1, by simp [sthControlMatrix, hcδ0.le]⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- When `0 < c * δ`, index `1` (the external larvae class) is the strict maximizer among the
diagonal entries of `sthControlMatrix c δ`. -/
theorem sthControlMatrix_strictMax_one {c δ : ℝ} (hcδ0 : 0 < c * δ) :
    ∀ i : Fin 2, i ≠ 1 → sthControlMatrix c δ i i < sthControlMatrix c δ 1 1 := by
  intro i hi
  fin_cases i
  · simp [sthControlMatrix, hcδ0]
  · exact absurd rfl hi

/-- When `0 < c * δ`, there is a unique index `k : Fin 2` maximizing the diagonal entries of
`sthControlMatrix c δ` (namely `k = 1`). -/
theorem existsUnique_strictMax_sthControlMatrix {c δ : ℝ} (hcδ0 : 0 < c * δ) :
    ∃! k : Fin 2, ∀ i : Fin 2, i ≠ k → sthControlMatrix c δ i i < sthControlMatrix c δ k k :=
  existsUnique_strictMax_of_forall_ne (sthControlMatrix_strictMax_one hcδ0)

/-- Reusable `2 × 2` spectral criterion: any `2 × 2` real matrix with strictly positive
off-diagonal entries and strictly negative determinant is diagonally symmetrizable, invertible,
and has strictly positive `largestEigenvalue`. -/
theorem largestEigenvalue_pos_of_strictlyCooperative_det_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < A 0 1) (h10 : 0 < A 1 0) (hdet : A.det < 0) :
    IsDiagonallySymmetrizable A ∧ IsUnit A ∧ 0 < largestEigenvalue A := by
  have hcoop : IsStrictlyCooperative A := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h10
    · exact absurd rfl hij
  have hds : IsDiagonallySymmetrizable A :=
    isDiagonallySymmetrizable_fin_two_of_isStrictlyCooperative hcoop
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hdet.ne)
  obtain ⟨t, ht, hS, hchar⟩ := hds.exists_pos_diag_symm
  set S : Matrix (Fin 2) (Fin 2) ℝ := (diagonal t)⁻¹ * A * diagonal t
  have hdetS : S.det = A.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hchar, ← Matrix.det_eq_sign_charpoly_coeff]
  have hprod : hS.eigenvalues 0 * hS.eigenvalues 1 < 0 := by
    have hdet_eq := hS.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at hdet_eq
    rw [← hdetS, hdet_eq] at hdet
    simpa using hdet
  have hex_pos : 0 < hS.eigenvalues 0 ∨ 0 < hS.eigenvalues 1 := by
    by_contra hle
    push Not at hle
    exact hprod.not_ge (mul_nonneg_of_nonpos_of_nonpos hle.1 hle.2)
  have hlam : 0 < largestEigenvalue A := by
    rcases hex_pos with h0 | h1
    · refine h0.trans_le (hds.le_largestEigenvalue_of_mem_spectrum_real ?_)
      rw [IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun i ↦ (ht i).ne')]
      exact hS.eigenvalues_mem_spectrum_real 0
    · refine h1.trans_le (hds.le_largestEigenvalue_of_mem_spectrum_real ?_)
      rw [IsDiagonallySymmetrizable.mem_spectrum_real_iff (fun i ↦ (ht i).ne')]
      exact hS.eigenvalues_mem_spectrum_real 1
  exact ⟨hds, hunit, hlam⟩

/-- Roundworm (*Ascaris lumbricoides*) uncontrolled linear ODE matrix `A₁`. -/
def sthRoundwormA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(28 / 10000), 13 / 10 ^ 9; 5000, -(16 / 1000)]

/-- Definitional unfolding of `sthRoundwormA`. -/
theorem sthRoundwormA_def :
    sthRoundwormA = !![-(28 / 10000), 13 / 10 ^ 9; 5000, -(16 / 1000)] := rfl

/-- Roundworm (*Ascaris lumbricoides*) MDA control matrix `D₁`. -/
def sthRoundwormD : Matrix (Fin 2) (Fin 2) ℝ :=
  !![62875 / 100000, 0; 0, 1]

/-- Definitional unfolding of `sthRoundwormD`. -/
theorem sthRoundwormD_def :
    sthRoundwormD = !![62875 / 100000, 0; 0, 1] := rfl

/-- Whipworm (*Trichuris trichiura*) uncontrolled linear ODE matrix `A₂`. -/
def sthWhipwormA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(28 / 10000), 2089 / 10 ^ 10; 1000, -(5 / 100)]

/-- Definitional unfolding of `sthWhipwormA`. -/
theorem sthWhipwormA_def :
    sthWhipwormA = !![-(28 / 10000), 2089 / 10 ^ 10; 1000, -(5 / 100)] := rfl

/-- Whipworm (*Trichuris trichiura*) MDA control matrix `D₂`. -/
def sthWhipwormD : Matrix (Fin 2) (Fin 2) ℝ :=
  !![8125 / 10000, 0; 0, 1]

/-- Definitional unfolding of `sthWhipwormD`. -/
theorem sthWhipwormD_def :
    sthWhipwormD = !![8125 / 10000, 0; 0, 1] := rfl

/-- Hookworm (*Ancylostoma duodenale*) uncontrolled linear ODE matrix `A₃`. -/
def sthHookwormA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(14 / 10000), 118 / 10 ^ 9; 1500, -(82 / 1000)]

/-- Definitional unfolding of `sthHookwormA`. -/
theorem sthHookwormA_def :
    sthHookwormA = !![-(14 / 10000), 118 / 10 ^ 9; 1500, -(82 / 1000)] := rfl

/-- Hookworm (*Ancylostoma duodenale*) MDA control matrix `D₃`. -/
def sthHookwormD : Matrix (Fin 2) (Fin 2) ℝ :=
  !![64375 / 100000, 0; 0, 1]

/-- Definitional unfolding of `sthHookwormD`. -/
theorem sthHookwormD_def :
    sthHookwormD = !![64375 / 100000, 0; 0, 1] := rfl

private lemma sth_pair_hypotheses {A D : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < A 0 1) (h10 : 0 < A 1 0) (hdet : A.det < 0) (hA11 : A 1 1 < 0)
    (hD01 : D 0 1 = 0) (hD10 : D 1 0 = 0)
    (hD00_pos : 0 < D 0 0) (hD00_lt : D 0 0 < D 1 1) (hD11_le : D 1 1 ≤ 1) :
    IsStrictlyCooperative A ∧
      IsDiagonallySymmetrizable A ∧
      IsUnit A ∧
      0 < largestEigenvalue A ∧
      A 1 1 < 0 ∧
      D.IsDiag ∧
      (∀ j : Fin 2, D j j ∈ Ioc (0 : ℝ) 1) ∧
      D 0 0 < D 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → D j j < D k k := by
  have hcoop : IsStrictlyCooperative A := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h10
    · exact absurd rfl hij
  obtain ⟨hds, hunit, hlam⟩ :=
    largestEigenvalue_pos_of_strictlyCooperative_det_neg h01 h10 hdet
  have hdiag : D.IsDiag := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hD01
    · exact hD10
    · exact absurd rfl hij
  have hIoc : ∀ j : Fin 2, D j j ∈ Ioc (0 : ℝ) 1 := by
    intro j
    fin_cases j
    · exact ⟨hD00_pos, hD00_lt.le.trans hD11_le⟩
    · exact ⟨hD00_pos.trans hD00_lt, hD11_le⟩
  have huniq : ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → D j j < D k k := by
    refine existsUnique_strictMax_of_forall_ne (k := 1) fun j hj ↦ ?_
    fin_cases j
    · exact hD00_lt
    · exact absurd rfl hj
  exact ⟨hcoop, hds, hunit, hlam, hA11, hdiag, hIoc, hD00_lt, huniq⟩

/-- The roundworm parameterization `(sthRoundwormA, sthRoundwormD)` satisfies all stability
hypotheses: strict cooperativity, diagonal symmetrizability, nonsingularity, positive dominant
eigenvalue, negative `(1, 1)` entry, diagonal control in `(0, 1]`, and unique strict maximum at
`k = 1`. -/
theorem sthRoundworm_hypotheses :
    IsStrictlyCooperative sthRoundwormA ∧
      IsDiagonallySymmetrizable sthRoundwormA ∧
      IsUnit sthRoundwormA ∧
      0 < largestEigenvalue sthRoundwormA ∧
      sthRoundwormA 1 1 < 0 ∧
      sthRoundwormD.IsDiag ∧
      (∀ j : Fin 2, sthRoundwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthRoundwormD 0 0 < sthRoundwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthRoundwormD j j < sthRoundwormD k k :=
  sth_pair_hypotheses
    (by simp [sthRoundwormA])
    (by simp [sthRoundwormA])
    (by rw [Matrix.det_fin_two]; simp [sthRoundwormA]; norm_num)
    (by simp [sthRoundwormA])
    (by simp [sthRoundwormD])
    (by simp [sthRoundwormD])
    (by simp [sthRoundwormD])
    (by norm_num [sthRoundwormD])
    (by simp [sthRoundwormD])

/-- The whipworm parameterization `(sthWhipwormA, sthWhipwormD)` satisfies all stability
hypotheses: strict cooperativity, diagonal symmetrizability, nonsingularity, positive dominant
eigenvalue, negative `(1, 1)` entry, diagonal control in `(0, 1]`, and unique strict maximum at
`k = 1`. -/
theorem sthWhipworm_hypotheses :
    IsStrictlyCooperative sthWhipwormA ∧
      IsDiagonallySymmetrizable sthWhipwormA ∧
      IsUnit sthWhipwormA ∧
      0 < largestEigenvalue sthWhipwormA ∧
      sthWhipwormA 1 1 < 0 ∧
      sthWhipwormD.IsDiag ∧
      (∀ j : Fin 2, sthWhipwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthWhipwormD 0 0 < sthWhipwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthWhipwormD j j < sthWhipwormD k k :=
  sth_pair_hypotheses
    (by simp [sthWhipwormA])
    (by simp [sthWhipwormA])
    (by rw [Matrix.det_fin_two]; simp [sthWhipwormA]; norm_num)
    (by simp [sthWhipwormA])
    (by simp [sthWhipwormD])
    (by simp [sthWhipwormD])
    (by simp [sthWhipwormD])
    (by norm_num [sthWhipwormD])
    (by simp [sthWhipwormD])

/-- The hookworm parameterization `(sthHookwormA, sthHookwormD)` satisfies all stability
hypotheses: strict cooperativity, diagonal symmetrizability, nonsingularity, positive dominant
eigenvalue, negative `(1, 1)` entry, diagonal control in `(0, 1]`, and unique strict maximum at
`k = 1`. -/
theorem sthHookworm_hypotheses :
    IsStrictlyCooperative sthHookwormA ∧
      IsDiagonallySymmetrizable sthHookwormA ∧
      IsUnit sthHookwormA ∧
      0 < largestEigenvalue sthHookwormA ∧
      sthHookwormA 1 1 < 0 ∧
      sthHookwormD.IsDiag ∧
      (∀ j : Fin 2, sthHookwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthHookwormD 0 0 < sthHookwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthHookwormD j j < sthHookwormD k k :=
  sth_pair_hypotheses
    (by simp [sthHookwormA])
    (by simp [sthHookwormA])
    (by rw [Matrix.det_fin_two]; simp [sthHookwormA]; norm_num)
    (by simp [sthHookwormA])
    (by simp [sthHookwormD])
    (by simp [sthHookwormD])
    (by simp [sthHookwormD])
    (by norm_num [sthHookwormD])
    (by simp [sthHookwormD])

/-- All three STH species parameterizations (roundworm, whipworm, and hookworm) simultaneously
satisfy every stability hypothesis of the main control theorem. -/
theorem sthSpecies_satisfy_hypotheses :
    (IsStrictlyCooperative sthRoundwormA ∧
      IsDiagonallySymmetrizable sthRoundwormA ∧
      IsUnit sthRoundwormA ∧
      0 < largestEigenvalue sthRoundwormA ∧
      sthRoundwormA 1 1 < 0 ∧
      sthRoundwormD.IsDiag ∧
      (∀ j : Fin 2, sthRoundwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthRoundwormD 0 0 < sthRoundwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthRoundwormD j j < sthRoundwormD k k) ∧
    (IsStrictlyCooperative sthWhipwormA ∧
      IsDiagonallySymmetrizable sthWhipwormA ∧
      IsUnit sthWhipwormA ∧
      0 < largestEigenvalue sthWhipwormA ∧
      sthWhipwormA 1 1 < 0 ∧
      sthWhipwormD.IsDiag ∧
      (∀ j : Fin 2, sthWhipwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthWhipwormD 0 0 < sthWhipwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthWhipwormD j j < sthWhipwormD k k) ∧
    (IsStrictlyCooperative sthHookwormA ∧
      IsDiagonallySymmetrizable sthHookwormA ∧
      IsUnit sthHookwormA ∧
      0 < largestEigenvalue sthHookwormA ∧
      sthHookwormA 1 1 < 0 ∧
      sthHookwormD.IsDiag ∧
      (∀ j : Fin 2, sthHookwormD j j ∈ Ioc (0 : ℝ) 1) ∧
      sthHookwormD 0 0 < sthHookwormD 1 1 ∧
      ∃! k : Fin 2, ∀ j : Fin 2, j ≠ k → sthHookwormD j j < sthHookwormD k k) :=
  ⟨sthRoundworm_hypotheses, sthWhipworm_hypotheses, sthHookworm_hypotheses⟩

/-- For the parametric two-class STH model `(sthModelMatrix μ₁ μ₂ β N lam, sthControlMatrix c δ)`
with `0 < β`, `0 < N`, `0 ≤ μ₂`, `0 < c * δ`, and `c * δ < 1`, there exists `ε > 0`
such that `matSpectralRadius (D * exp (τ • A)) < 1` for every `τ ∈ (0, ε)`. -/
theorem exists_Ioo_matSpectralRadius_lt_one_sthModel (μ₁ : ℝ) {μ₂ β N : ℝ} (lam : ℝ) {c δ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hβ : 0 < β) (hN : 0 < N)
    (hcδ0 : 0 < c * δ) (hcδ1 : c * δ < 1) :
    ∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      matSpectralRadius (sthControlMatrix c δ *
        NormedSpace.exp (τ • sthModelMatrix μ₁ μ₂ β N lam)) < 1 := by
  have hDpos : ∀ i : Fin 2, 0 < sthControlMatrix c δ i i := fun i ↦
    (sthControlMatrix_diag_mem_Ioc hcδ0 hcδ1 i).1
  simpa only [sthControlMatrix_11] using exists_Ioo_matSpectralRadius_lt_diag
    (isDiag_sthControlMatrix c δ) hDpos (sthControlMatrix_strictMax_one hcδ0)
    (sthModelMatrix_one_one_neg μ₁ hμ₂ hβ hN lam)

/-- Small-period stabilization holds simultaneously for all three concrete STH species
parameterizations (roundworm, whipworm, and hookworm): each admits an interval `(0, ε)` on which
`matSpectralRadius (Dᵢ * exp (τ • Aᵢ)) < 1`. -/
theorem sthSpecies_stabilizable_near_zero :
    (∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      matSpectralRadius (sthRoundwormD * NormedSpace.exp (τ • sthRoundwormA)) < 1) ∧
    (∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      matSpectralRadius (sthWhipwormD * NormedSpace.exp (τ • sthWhipwormA)) < 1) ∧
    (∃ ε > 0, ∀ τ ∈ Ioo (0 : ℝ) ε,
      matSpectralRadius (sthHookwormD * NormedSpace.exp (τ • sthHookwormA)) < 1) := by
  have h1 := sthRoundworm_hypotheses
  have h2 := sthWhipworm_hypotheses
  have h3 := sthHookworm_hypotheses
  refine ⟨?_, ?_, ?_⟩
  · simpa [sthRoundwormD] using exists_Ioo_matSpectralRadius_lt_diag h1.2.2.2.2.2.1
      (fun j ↦ (h1.2.2.2.2.2.2.1 j).1) (k := 1)
      (fun j hj ↦ by fin_cases j <;> [exact h1.2.2.2.2.2.2.2.1; exact absurd rfl hj]) h1.2.2.2.2.1
  · simpa [sthWhipwormD] using exists_Ioo_matSpectralRadius_lt_diag h2.2.2.2.2.2.1
      (fun j ↦ (h2.2.2.2.2.2.2.1 j).1) (k := 1)
      (fun j hj ↦ by fin_cases j <;> [exact h2.2.2.2.2.2.2.2.1; exact absurd rfl hj]) h2.2.2.2.2.1
  · simpa [sthHookwormD] using exists_Ioo_matSpectralRadius_lt_diag h3.2.2.2.2.2.1
      (fun j ↦ (h3.2.2.2.2.2.2.1 j).1) (k := 1)
      (fun j hj ↦ by fin_cases j <;> [exact h3.2.2.2.2.2.2.2.1; exact absurd rfl hj]) h3.2.2.2.2.1

end STHModel

end Papers.arxiv_2310_07616
