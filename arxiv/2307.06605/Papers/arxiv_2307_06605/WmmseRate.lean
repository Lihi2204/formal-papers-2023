module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wen Chen, Qingqing Wu,
   Zhendong Li, Xusheng Zhu, Jinhong Yuan, "Intelligent Omni Surfaces assisted Integrated Multi
   Target Sensing and Multi User MIMO Communications", arXiv:2307.06605 (v1),
   https://arxiv.org/abs/2307.06605v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_06605/README.md.
-/

public import Papers.arxiv_2307_06605.SystemModel
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Analysis.Matrix.Spectrum

/-!
# WMMSE Rate Equivalence and MMSE Receiver Design

Formalization of Section III.C.1–2 ("MSE Matrix, Bochner Expectation, and Optimal MMSE Receiver",
`bare_jrnl.tex:758-790`) and Appendix B ("Proof of Proposition 3", `bare_jrnl.tex:1049-1062`) of
Zhang et al., *Intelligent Omni Surfaces assisted Integrated Multi Target Sensing and Multi User
MIMO Communications* (`arXiv:2307.06605v1`), under standard Lean axioms.

## Main declarations

* **MSE matrix, Bochner expectation & MMSE receiver**: `mseMatrix`, `rxSignalUser`, `mseMatrixExp`,
  `mseMatrixExp_eq_mseMatrix`, `optMmseEqualizer`, `mseMatrix_eq_opt_add_quad`,
  `mseMatrix_optMmseEqualizer_eq`, `mseMatrix_optMmseEqualizer_posDef`,
  `inv_mseMatrix_optMmseEqualizer_eq`, `log_re_det_inv_mseMatrix_optMmseEqualizer`.
* **Proposition 3 (WMMSE rate equivalence)**: `wmmseRateObj`, `wmmseRateObj_at_opt`,
  `wmmseRateObj_ge_sub_rate`, `prop3_rate_ge_iff_wmmse`, `prop3_rate_ge_iff_wmmse_at_opt`.

## Source correspondence

Corresponds to `bare_jrnl.tex:758-790` and `1049-1062`:
* Eqs. (778)-(790), (1056)-(1060): `mseMatrix`, `mseMatrixExp_eq_mseMatrix`, `optMmseEqualizer`,
  `mseMatrix_eq_opt_add_quad`, `mseMatrix_optMmseEqualizer_eq`,
  `log_re_det_inv_mseMatrix_optMmseEqualizer`.
* Proposition 3 (lines 771-775, 1062): `wmmseRateObj`, `wmmseRateObj_ge_sub_rate`,
  `prop3_rate_ge_iff_wmmse`, `prop3_rate_ge_iff_wmmse_at_opt`.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped ComplexOrder Matrix

/-! ### 1. MSE Matrix, Bochner Expectation, and Optimal MMSE Receiver -/

/-- Communication MSE covariance matrix `E_k` of user `k` for equalizer `G` (Eqs. 778-782):
`E_k(G) = (I - G H_k W_k)(I - G H_k W_k)^H + G J_k G^H`. -/
def mseMatrix (net : IsacNetwork) (ios : IosAllocation net.numIos) (W : TxBeamformer net)
    (k : Fin net.numUsers) (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ :=
  let H := commChannel net ios k
  let J := interferenceNoiseCov net ios W.toSdr k
  (1 - G * H * W.comm k) * (1 - G * H * W.comm k)ᴴ + G * J * Gᴴ

theorem mseMatrix_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    mseMatrix net ios W k G =
      (1 - G * commChannel net ios k * W.comm k) *
          (1 - G * commChannel net ios k * W.comm k)ᴴ +
        G * interferenceNoiseCov net ios W.toSdr k * Gᴴ := by rfl

/-- For any linear equalizer `G`, the MSE matrix `mseMatrix net ios W k G` is PSD. -/
theorem mseMatrix_posSemidef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    (mseMatrix net ios W k G).PosSemidef := by
  rw [mseMatrix_def]
  have h1 := Matrix.PosSemidef.one.mul_mul_conjTranspose_same
    (1 - G * commChannel net ios k * W.comm k)
  rw [Matrix.mul_one] at h1
  exact h1.add
    ((interferenceNoiseCov_posDef net ios W.toSdr k).posSemidef.mul_mul_conjTranspose_same G)

/-- Received baseband communication signal `y_k(ω) = H_k x(ω) + n_k(ω)` at user `k` (Eq. 585). -/
def rxSignalUser {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (ω : Ω) : Fin (net.rxUsers k) → ℂ :=
  commChannel net ios k *ᵥ txSignal sig W ω + sig.commNoise k ω

theorem rxSignalUser_def {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers) :
    rxSignalUser sig ios W k =
      fun ω ↦ commChannel net ios k *ᵥ txSignal sig W ω + sig.commNoise k ω := by rfl

@[simp, grind =]
theorem rxSignalUser_apply {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (ω : Ω) (m : Fin (net.rxUsers k)) :
    rxSignalUser sig ios W k ω m =
      (commChannel net ios k *ᵥ txSignal sig W ω) m + sig.commNoise k ω m := by rfl

/-- Sample-expectation MSE matrix `E[(d_k - G y_k)(d_k - G y_k)^H]` as entrywise Bochner
expectation over `SignalEnsemble` (Eq. 778). -/
def mseMatrixExp {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ :=
  Matrix.of fun a b ↦
    ∫ ω, (sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) a *
      star ((sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) b)

theorem mseMatrixExp_def {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    mseMatrixExp sig ios W k G =
      Matrix.of fun a b ↦
        ∫ ω, (sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) a *
          star ((sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) b) := by rfl

@[simp, grind =]
theorem mseMatrixExp_apply {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ)
    (a b : Fin (net.streams k)) :
    mseMatrixExp sig ios W k G a b =
      ∫ ω, (sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) a *
        star ((sig.dataVec k ω - G *ᵥ rxSignalUser sig ios W k ω) b) := by rfl

section CovCalculus

variable {Ω : Type*} [MeasureSpace Ω]

private abbrev CovEq {ι κ : Type*} (X : Ω → ι → ℂ) (Y : Ω → κ → ℂ)
    (C : Matrix ι κ ℂ) : Prop :=
  ∀ i j, Integrable (fun ω ↦ X ω i * star (Y ω j)) volume ∧
    ∫ ω, X ω i * star (Y ω j) = C i j

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Ω → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) volume ∧
      ∫ ω, (∑ i ∈ s, f i ω) = ∑ i ∈ s, ∫ ω, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma covEq_symm {ι κ : Type*} {X : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    {C : Matrix ι κ ℂ} (h : CovEq X Y C) : CovEq Y X Cᴴ := fun j i ↦ by
  have hint : Integrable (fun ω ↦ Y ω j * star (X ω i)) volume := by
    simpa [Complex.star_def, mul_comm] using
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (h i j).1
  refine ⟨hint, ?_⟩
  have hconj : ∫ ω, starRingEnd ℂ (X ω i * star (Y ω j)) = starRingEnd ℂ (C i j) := by
    rw [integral_conj, (h i j).2]
  simpa [Complex.star_def, mul_comm, Matrix.conjTranspose_apply] using hconj

private lemma covEq_add_left {ι κ : Type*} {X₁ X₂ : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    {C₁ C₂ : Matrix ι κ ℂ} (h₁ : CovEq X₁ Y C₁) (h₂ : CovEq X₂ Y C₂) :
    CovEq (fun ω ↦ X₁ ω + X₂ ω) Y (C₁ + C₂) := fun i j ↦ by
  have heq : (fun ω ↦ (X₁ ω + X₂ ω) i * star (Y ω j)) =
      (fun ω ↦ X₁ ω i * star (Y ω j)) + (fun ω ↦ X₂ ω i * star (Y ω j)) := by ext ω; simp [add_mul]
  rw [heq]
  exact ⟨(h₁ i j).1.add (h₂ i j).1, by
    change ∫ ω, (X₁ ω i * star (Y ω j) + X₂ ω i * star (Y ω j)) = C₁ i j + C₂ i j
    rw [integral_add (h₁ i j).1 (h₂ i j).1, (h₁ i j).2, (h₂ i j).2]⟩

private lemma covEq_sub_left {ι κ : Type*} {X₁ X₂ : Ω → ι → ℂ} {Y : Ω → κ → ℂ}
    {C₁ C₂ : Matrix ι κ ℂ} (h₁ : CovEq X₁ Y C₁) (h₂ : CovEq X₂ Y C₂) :
    CovEq (fun ω ↦ X₁ ω - X₂ ω) Y (C₁ - C₂) := fun i j ↦ by
  have heq : (fun ω ↦ (X₁ ω - X₂ ω) i * star (Y ω j)) =
      (fun ω ↦ X₁ ω i * star (Y ω j)) - (fun ω ↦ X₂ ω i * star (Y ω j)) := by ext ω; simp [sub_mul]
  rw [heq]
  exact ⟨(h₁ i j).1.sub (h₂ i j).1, by
    change ∫ ω, (X₁ ω i * star (Y ω j) - X₂ ω i * star (Y ω j)) = C₁ i j - C₂ i j
    rw [integral_sub (h₁ i j).1 (h₂ i j).1, (h₁ i j).2, (h₂ i j).2]⟩

private lemma covEq_add_right {ι κ : Type*} {X : Ω → ι → ℂ} {Y₁ Y₂ : Ω → κ → ℂ}
    {C₁ C₂ : Matrix ι κ ℂ} (h₁ : CovEq X Y₁ C₁) (h₂ : CovEq X Y₂ C₂) :
    CovEq X (fun ω ↦ Y₁ ω + Y₂ ω) (C₁ + C₂) := by
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose] using
    covEq_symm (covEq_add_left (covEq_symm h₁) (covEq_symm h₂))

private lemma covEq_sub_right {ι κ : Type*} {X : Ω → ι → ℂ} {Y₁ Y₂ : Ω → κ → ℂ}
    {C₁ C₂ : Matrix ι κ ℂ} (h₁ : CovEq X Y₁ C₁) (h₂ : CovEq X Y₂ C₂) :
    CovEq X (fun ω ↦ Y₁ ω - Y₂ ω) (C₁ - C₂) := by
  simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose] using
    covEq_symm (covEq_sub_left (covEq_symm h₁) (covEq_symm h₂))

private lemma covEq_sum_left {α ι κ : Type*} (s : Finset α) (X : α → Ω → ι → ℂ)
    (Y : Ω → κ → ℂ) (C : α → Matrix ι κ ℂ) (h : ∀ a ∈ s, CovEq (X a) Y (C a)) :
    CovEq (fun ω ↦ ∑ a ∈ s, X a ω) Y (∑ a ∈ s, C a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i j
    simp only [Finset.sum_empty, Pi.zero_apply, zero_mul, Matrix.zero_apply]
    exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact covEq_add_left (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma covEq_mulVec_left {α ι κ : Type*} [Fintype ι] {X : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} {C : Matrix ι κ ℂ} (A : Matrix α ι ℂ) (h : CovEq X Y C) :
    CovEq (fun ω ↦ A *ᵥ X ω) Y (A * C) := fun a j ↦ by
  have heq : (fun ω ↦ (A *ᵥ X ω) a * star (Y ω j)) =
      fun ω ↦ ∑ i : ι, A a i * (X ω i * star (Y ω j)) := by
    ext ω; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  obtain ⟨hint, heq_int⟩ := integral_sum_finset Finset.univ
    (fun i ω ↦ A a i * (X ω i * star (Y ω j))) fun i _ ↦ (h i j).1.const_mul _
  rw [heq]
  refine ⟨hint, ?_⟩
  rw [heq_int, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, (h i j).2]

private lemma covEq_mulVec_right {β ι κ : Type*} [Fintype κ] {X : Ω → ι → ℂ}
    {Y : Ω → κ → ℂ} {C : Matrix ι κ ℂ} (B : Matrix β κ ℂ) (h : CovEq X Y C) :
    CovEq X (fun ω ↦ B *ᵥ Y ω) (C * Bᴴ) := by
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    covEq_symm (covEq_mulVec_left B (covEq_symm h))

end CovCalculus

/-- Exact derivation of Eq. (778)-(782): under `SignalEnsemble`, the Bochner expectation
`mseMatrixExp sig ios W k G` equals the deterministic matrix `mseMatrix net ios W k G`. -/
theorem mseMatrixExp_eq_mseMatrix {net : IsacNetwork} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (sig : SignalEnsemble net Ω)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    mseMatrixExp sig ios W k G = mseMatrix net ios W k G := by
  have hdd_same (l : Fin net.numUsers) : CovEq (sig.dataVec l) (sig.dataVec l) 1 := fun d d' ↦
    ⟨sig.integrable_dataVec_mul_conj l l d d', by
      rw [sig.integral_dataVec_mul_conj]; simp [Matrix.one_apply, Fin.ext_iff]⟩
  have hdd_diff {l l' : Fin net.numUsers} (hll : l ≠ l') :
      CovEq (sig.dataVec l) (sig.dataVec l') 0 := fun d d' ↦
    ⟨sig.integrable_dataVec_mul_conj l l' d d', by rw [sig.integral_dataVec_mul_conj]; simp [hll]⟩
  have hss : CovEq (fun ω t ↦ sig.sensingSig t ω) (fun ω t ↦ sig.sensingSig t ω)
      (1 : Matrix (Fin net.numTx) (Fin net.numTx) ℂ) := fun t t' ↦
    ⟨sig.sensingSig_integrable t t', by rw [sig.sensingSig_cov, Matrix.one_apply]⟩
  have hds (l : Fin net.numUsers) :
      CovEq (sig.dataVec l) (fun ω t ↦ sig.sensingSig t ω) 0 := fun d t ↦
    ⟨sig.dataVec_sensingSig_integrable l d t, sig.dataVec_sensingSig_cov l d t⟩
  have hdn (l : Fin net.numUsers) : CovEq (sig.dataVec l) (sig.commNoise k) 0 := fun d m ↦
    ⟨sig.dataVec_commNoise_integrable l d k m, sig.dataVec_commNoise_cov l d k m⟩
  have hsn : CovEq (fun ω t ↦ sig.sensingSig t ω) (sig.commNoise k) 0 := fun t m ↦
    ⟨sig.sensingSig_commNoise_integrable t k m, sig.sensingSig_commNoise_cov t k m⟩
  have hnn : CovEq (sig.commNoise k) (sig.commNoise k)
      ((net.userNoiseVar k : ℝ) •
        (1 : Matrix (Fin (net.rxUsers k)) (Fin (net.rxUsers k)) ℂ)) := fun m m' ↦
    ⟨sig.integrable_commNoise_mul_conj k m m', by
      rw [sig.integral_commNoise_mul_conj]; simp [Matrix.one_apply, Algebra.smul_def]⟩
  have hWc (l m : Fin net.numUsers) :
      CovEq (fun ω ↦ W.comm l *ᵥ sig.dataVec l ω) (sig.dataVec m)
        (if h : l = m then h ▸ W.comm l else 0) := by
    by_cases h : l = m
    · subst h; simpa using covEq_mulVec_left (W.comm l) (hdd_same l)
    · simpa [h] using covEq_mulVec_left (W.comm l) (hdd_diff h)
  let Smat : Matrix (Fin net.numTx) (Fin net.numTx) ℂ := Matrix.of fun a t ↦ W.sensing t a
  have htx_eq : txSignal sig W = fun ω ↦
      (∑ l : Fin net.numUsers, W.comm l *ᵥ sig.dataVec l ω) +
        Smat *ᵥ (fun t ↦ sig.sensingSig t ω) := by
    ext ω a; rw [txSignal_apply]; simp [Smat, Matrix.mulVec, dotProduct, mul_comm]
  have hSmat_cov : Smat * Smatᴴ = ∑ t : Fin net.numTx, W.toSdr.sensingCov t := by
    ext a b
    simp [Smat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply]
  have htx_d : CovEq (txSignal sig W) (sig.dataVec k) (W.comm k) := by
    rw [htx_eq]
    have hc := covEq_sum_left Finset.univ (fun l ω ↦ W.comm l *ᵥ sig.dataVec l ω)
      (sig.dataVec k) _ fun l _ ↦ hWc l k
    simpa using covEq_add_left hc (covEq_mulVec_left Smat (covEq_symm (hds k)))
  have htx_n : CovEq (txSignal sig W) (sig.commNoise k) 0 := by
    rw [htx_eq]
    have hc := covEq_sum_left Finset.univ (fun l ω ↦ W.comm l *ᵥ sig.dataVec l ω)
      (sig.commNoise k) (fun l ↦ W.comm l * 0) fun l _ ↦ covEq_mulVec_left (W.comm l) (hdn l)
    simpa using covEq_add_left hc (covEq_mulVec_left Smat hsn)
  have htx_tx : CovEq (txSignal sig W) (txSignal sig W) W.toSdr.totalCov := by
    rw [htx_eq]
    have hpart (l : Fin net.numUsers) : CovEq (fun ω ↦ W.comm l *ᵥ sig.dataVec l ω)
        (fun ω ↦ (∑ l', W.comm l' *ᵥ sig.dataVec l' ω) +
          Smat *ᵥ (fun t ↦ sig.sensingSig t ω))
        (W.toSdr.commCov l) := by
      have hc0 := covEq_sum_left Finset.univ
        (fun l' ω ↦ W.comm l' *ᵥ sig.dataVec l' ω) (sig.dataVec l) _ fun l' _ ↦ hWc l' l
      have h1 : CovEq (fun ω ↦ W.comm l *ᵥ sig.dataVec l ω)
          (fun ω ↦ ∑ l', W.comm l' *ᵥ sig.dataVec l' ω) (W.toSdr.commCov l) := by
        simpa [TxBeamformer.toSdr_commCov] using covEq_mulVec_left (W.comm l) (covEq_symm hc0)
      simpa using covEq_add_right h1
        (covEq_mulVec_left (W.comm l) (covEq_mulVec_right Smat (hds l)))
    have hc_all := covEq_sum_left Finset.univ (fun l ω ↦ W.comm l *ᵥ sig.dataVec l ω) _
      (fun l ↦ W.toSdr.commCov l) fun l _ ↦ hpart l
    have hs_1 := covEq_symm (covEq_sum_left Finset.univ
      (fun l ω ↦ W.comm l *ᵥ sig.dataVec l ω) (fun ω t ↦ sig.sensingSig t ω)
      (fun l ↦ W.comm l * 0) fun l _ ↦ covEq_mulVec_left (W.comm l) (hds l))
    have hres := covEq_add_left hc_all
      (covEq_add_right (covEq_mulVec_left Smat hs_1)
        (covEq_mulVec_left Smat (covEq_mulVec_right Smat hss)))
    simp only [Matrix.mul_zero, Finset.sum_const_zero, Matrix.conjTranspose_zero, zero_add,
      Matrix.one_mul, hSmat_cov] at hres
    rwa [← SdrTxBeamformer.totalCov_def] at hres
  have hy_d :
      CovEq (rxSignalUser sig ios W k) (sig.dataVec k) (commChannel net ios k * W.comm k) := by
    simpa [rxSignalUser_def] using
      covEq_add_left (covEq_mulVec_left (commChannel net ios k) htx_d) (covEq_symm (hdn k))
  have hy_y : CovEq (rxSignalUser sig ios W k) (rxSignalUser sig ios W k)
      (totalRxCov net ios W.toSdr k) := by
    have h1 := covEq_add_right
      (covEq_mulVec_left (commChannel net ios k)
        (covEq_mulVec_right (commChannel net ios k) htx_tx))
      (covEq_mulVec_left (commChannel net ios k) htx_n)
    have h2 := covEq_add_right (covEq_mulVec_right (commChannel net ios k) (covEq_symm htx_n)) hnn
    have hsum := covEq_add_left h1 h2
    rw [Matrix.mul_zero, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero, zero_add, add_comm,
      ← Matrix.mul_assoc (commChannel net ios k), ← totalRxCov_eq_add_totalCov] at hsum
    exact hsum
  have herr := covEq_sub_left
    (covEq_sub_right (hdd_same k) (covEq_mulVec_right G (covEq_symm hy_d)))
    (covEq_sub_right (covEq_mulVec_left G hy_d) (covEq_mulVec_left G (covEq_mulVec_right G hy_y)))
  ext a b
  rw [mseMatrixExp_apply, (herr a b).2, mseMatrix_def, totalRxCov_def]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, TxBeamformer.toSdr_commCov,
    Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_assoc]
  ring

/-- Optimal MMSE receiving equalizer `G_k^* = W_k^H H_k^H Σ_k^{-1}` for user `k` (Eq. 789). -/
def optMmseEqualizer (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ :=
  (W.comm k)ᴴ * (commChannel net ios k)ᴴ * (totalRxCov net ios W.toSdr k)⁻¹

theorem optMmseEqualizer_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    optMmseEqualizer net ios W k =
      (W.comm k)ᴴ * (commChannel net ios k)ᴴ * (totalRxCov net ios W.toSdr k)⁻¹ := by rfl

/-- Completing the square for the MSE matrix around `optMmseEqualizer`:
`E_k(G) = E_k(G_k^*) + (G - G_k^*) Σ_k (G - G_k^*)ᴴ`. -/
theorem mseMatrix_eq_opt_add_quad (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    mseMatrix net ios W k G =
      mseMatrix net ios W k (optMmseEqualizer net ios W k) +
        (G - optMmseEqualizer net ios W k) * totalRxCov net ios W.toSdr k *
          (G - optMmseEqualizer net ios W k)ᴴ := by
  let H := commChannel net ios k
  let Wk := W.comm k
  let S := totalRxCov net ios W.toSdr k
  let G0 := optMmseEqualizer net ios W k
  have hS : S.PosDef := totalRxCov_posDef net ios W.toSdr k
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinvH : S⁻¹ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  have hG0S : G0 * S = Wkᴴ * Hᴴ := by
    change (Wkᴴ * Hᴴ * S⁻¹) * S = Wkᴴ * Hᴴ
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]
  have hSG0H : S * G0ᴴ = H * Wk := by
    change S * (Wkᴴ * Hᴴ * S⁻¹)ᴴ = H * Wk
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hSinvH,
      ← Matrix.mul_assoc S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul]
  have hm (M : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
      mseMatrix net ios W k M = 1 - M * H * Wk - Wkᴴ * Hᴴ * Mᴴ + M * S * Mᴴ := by
    rw [mseMatrix_def]
    have hSJ : S = interferenceNoiseCov net ios W.toSdr k + H * Wk * Wkᴴ * Hᴴ := by
      simp only [S, totalRxCov_def, TxBeamformer.toSdr_commCov, H, Wk, Matrix.mul_assoc]
    rw [hSJ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hm G, hm G0]
  have hq : (G - G0) * S * (G - G0)ᴴ =
      G * S * Gᴴ - G * (H * Wk) - (Wkᴴ * Hᴴ) * Gᴴ + G0 * S * G0ᴴ := by
    simp only [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    rw [Matrix.mul_assoc G S G0ᴴ, hSG0H, hG0S]; abel
  have h01 : G0 * (H * Wk) = G0 * S * G0ᴴ := by rw [← hSG0H, Matrix.mul_assoc]
  have h02 : Wkᴴ * Hᴴ * G0ᴴ = G0 * S * G0ᴴ := by rw [← hG0S]
  rw [hq]; simp only [Matrix.mul_assoc] at h01 h02 ⊢; rw [h01, h02]; abel

/-- Closed form for the MSE matrix at the optimal MMSE receiver (Eq. 1056):
`E_k(G_k^*) = I - W_k^H H_k^H Σ_k^{-1} H_k W_k`. -/
theorem mseMatrix_optMmseEqualizer_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    mseMatrix net ios W k (optMmseEqualizer net ios W k) =
      1 - (W.comm k)ᴴ * (commChannel net ios k)ᴴ * (totalRxCov net ios W.toSdr k)⁻¹ *
        commChannel net ios k * W.comm k := by
  let S := totalRxCov net ios W.toSdr k
  have hS : S.PosDef := totalRxCov_posDef net ios W.toSdr k
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinvH : S⁻¹ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  have h0 := mseMatrix_eq_opt_add_quad net ios W k 0
  have hquad : mseMatrix net ios W k 0 = 1 := by rw [mseMatrix_def]; simp
  rw [hquad] at h0
  have hprod : (0 - optMmseEqualizer net ios W k) * S * (0 - optMmseEqualizer net ios W k)ᴴ =
      (W.comm k)ᴴ * (commChannel net ios k)ᴴ * S⁻¹ * commChannel net ios k * W.comm k := by
    simp only [zero_sub, Matrix.neg_mul, Matrix.conjTranspose_neg, Matrix.mul_neg, neg_neg]
    rw [optMmseEqualizer_def, Matrix.mul_assoc ((W.comm k)ᴴ * (commChannel net ios k)ᴴ) S⁻¹ S,
      Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hSinvH]
    simp only [Matrix.mul_assoc]
  rw [hprod] at h0
  exact eq_sub_of_add_eq h0.symm

private lemma woodbury_mmse_aux {D M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ} (hJ : J.PosDef)
    (A : Matrix (Fin M) (Fin D) ℂ) :
    (1 + Aᴴ * J⁻¹ * A)⁻¹ = 1 - Aᴴ * (J + A * Aᴴ)⁻¹ * A := by
  have hW := (Matrix.PosDef.one (n := Fin D) (R := ℂ)).woodbury_inv_eq_sub' hJ.inv Aᴴ
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit
  rw [Matrix.conjTranspose_conjTranspose, Matrix.nonsing_inv_nonsing_inv J hJdet, inv_one] at hW
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc] using hW

/-- Woodbury equivalence (Eq. 1056 -> Eq. 1060):
`(I + W_k^H H_k^H J_k^{-1} H_k W_k)^{-1} = E_k(G_k^*)`. -/
theorem inv_one_add_eq_mseMatrix_optMmseEqualizer (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers) :
    (1 + (W.comm k)ᴴ * (commChannel net ios k)ᴴ *
        (interferenceNoiseCov net ios W.toSdr k)⁻¹ *
        commChannel net ios k * W.comm k)⁻¹ =
      mseMatrix net ios W k (optMmseEqualizer net ios W k) := by
  have h := woodbury_mmse_aux (interferenceNoiseCov_posDef net ios W.toSdr k)
    (commChannel net ios k * W.comm k)
  have hS : interferenceNoiseCov net ios W.toSdr k +
      (commChannel net ios k * W.comm k) * (commChannel net ios k * W.comm k)ᴴ =
      totalRxCov net ios W.toSdr k := by
    rw [totalRxCov_def, TxBeamformer.toSdr_commCov, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hS, Matrix.conjTranspose_mul] at h
  simpa only [mseMatrix_optMmseEqualizer_eq, Matrix.mul_assoc] using h

private theorem one_add_sn_posDef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    (1 + (W.comm k)ᴴ * (commChannel net ios k)ᴴ *
      (interferenceNoiseCov net ios W.toSdr k)⁻¹ *
      commChannel net ios k * W.comm k).PosDef := by
  have h := (Matrix.PosDef.one (n := Fin (net.streams k)) (R := ℂ)).woodbury_posDef
    (interferenceNoiseCov_posDef net ios W.toSdr k).inv (commChannel net ios k * W.comm k)
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

/-- The MSE matrix at the optimal MMSE receiver `G_k^*` is Hermitian positive definite. -/
theorem mseMatrix_optMmseEqualizer_posDef (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    (mseMatrix net ios W k (optMmseEqualizer net ios W k)).PosDef := by
  rw [← inv_one_add_eq_mseMatrix_optMmseEqualizer]
  exact (one_add_sn_posDef net ios W k).inv

/-- Inverse of the optimal MSE matrix equals `I + W_k^H H_k^H J_k^{-1} H_k W_k` (Eq. 1060). -/
theorem inv_mseMatrix_optMmseEqualizer_eq (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    (mseMatrix net ios W k (optMmseEqualizer net ios W k))⁻¹ =
      1 + (W.comm k)ᴴ * (commChannel net ios k)ᴴ *
        (interferenceNoiseCov net ios W.toSdr k)⁻¹ * commChannel net ios k * W.comm k := by
  have hA := one_add_sn_posDef net ios W k
  rw [← inv_one_add_eq_mseMatrix_optMmseEqualizer]
  exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)

/-- Log-determinant rate identity at the optimal MMSE receiver (Eq. 1060):
`log Re det(E_k(G_k^*)^{-1}) = R_k`. -/
theorem log_re_det_inv_mseMatrix_optMmseEqualizer (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : TxBeamformer net) (k : Fin net.numUsers) :
    Real.log (Complex.re (mseMatrix net ios W k (optMmseEqualizer net ios W k))⁻¹.det) =
      achievableRate net ios W k := by
  rw [inv_mseMatrix_optMmseEqualizer_eq, achievableRate_def,
    InformationTheory.mimoInstCapacityNats_def]

/-! ### 2. Proposition 3: WMMSE Rate Equivalence (Appendix B) -/

/-- WMMSE rate surrogate objective `tr(V E) - log Re det(V)` (Eq. 773). -/
def wmmseRateObj {d : ℕ} (V E : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Complex.re (V * E).trace - Real.log (Complex.re V.det)

theorem wmmseRateObj_def {d : ℕ} (V E : Matrix (Fin d) (Fin d) ℂ) :
    wmmseRateObj V E = Complex.re (V * E).trace - Real.log (Complex.re V.det) := by rfl

private lemma posSemidef_re_trace_mul_nonneg {d : ℕ} {V Q : Matrix (Fin d) (Fin d) ℂ}
    (hV : V.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ Complex.re (V * Q).trace := by
  let U := (hV.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hspec : V = U * Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hV.isHermitian.spectral_theorem
  have htr : (V * Q).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hV.isHermitian.eigenvalues) * (Uᴴ * Q * U)).trace := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hV.eigenvalues_nonneg i) ?_
  have hM : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hdiag : (star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * Q * U) *ᵥ Pi.single i (1 : ℂ))) =
      (Uᴴ * Q * U) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simpa [RCLike.re_eq_complex_re, hdiag] using hM.re_dotProduct_nonneg (Pi.single i 1)

/-- Equality value of `wmmseRateObj` at the optimal MMSE pair `(V_k^*, G_k^*)`:
`wmmseRateObj (E_k(G_k^*)^{-1}) (E_k(G_k^*)) = D_k - R_k`. -/
theorem wmmseRateObj_at_opt (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    let G := optMmseEqualizer net ios W k
    let V := (mseMatrix net ios W k G)⁻¹
    wmmseRateObj V (mseMatrix net ios W k G) =
      (net.streams k : ℝ) - achievableRate net ios W k := by
  dsimp only
  set G := optMmseEqualizer net ios W k
  set E := mseMatrix net ios W k G
  have hE : E.PosDef := mseMatrix_optMmseEqualizer_posDef net ios W k
  rw [wmmseRateObj_def, Matrix.nonsing_inv_mul E ((Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit),
    Matrix.trace_one, Complex.natCast_re, log_re_det_inv_mseMatrix_optMmseEqualizer]
  simp

/-- Fundamental WMMSE lower bound (Appendix B): for ANY `V ≻ 0` and ANY `G`,
`D_k - R_k ≤ tr(V E_k(G)) - log Re det(V)`. -/
theorem wmmseRateObj_ge_sub_rate (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers)
    {V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ} (hV : V.PosDef)
    (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ) :
    (net.streams k : ℝ) - achievableRate net ios W k ≤
      wmmseRateObj V (mseMatrix net ios W k G) := by
  set G0 := optMmseEqualizer net ios W k
  set E0 := mseMatrix net ios W k G0
  have hE0 : E0.PosDef := mseMatrix_optMmseEqualizer_posDef net ios W k
  have hdiv := hV.logDetDiv_eq_sub_log_det hE0.inv
  have hdiv_nn : 0 ≤ Matrix.logDetDiv V E0⁻¹ := hV.logDetDiv_nonneg hE0.inv
  rw [Matrix.nonsing_inv_nonsing_inv E0 ((Matrix.isUnit_iff_isUnit_det E0).mp hE0.isUnit)] at hdiv
  simp only [RCLike.re_eq_complex_re, Fintype.card_fin] at hdiv
  rw [log_re_det_inv_mseMatrix_optMmseEqualizer] at hdiv
  have hopt_le : (net.streams k : ℝ) - achievableRate net ios W k ≤ wmmseRateObj V E0 := by
    rw [wmmseRateObj_def]; linarith
  have htr_nn := posSemidef_re_trace_mul_nonneg hV.posSemidef
    ((totalRxCov_posDef net ios W.toSdr k).posSemidef.mul_mul_conjTranspose_same (G - G0))
  have hwmmse_mono : wmmseRateObj V E0 ≤ wmmseRateObj V (mseMatrix net ios W k G) := by
    rw [mseMatrix_eq_opt_add_quad net ios W k G, wmmseRateObj_def, wmmseRateObj_def,
      Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    linarith
  exact hopt_le.trans hwmmse_mono

/-- **Proposition 3** (`bare_jrnl.tex:771-775`, Appendix B): user `k`'s rate constraint
`R_k ≥ R_th` holds if and only if there exist `V ≻ 0` and `G` achieving
`tr(V E_k(G)) - log det(V) ≤ D_k - R_th`. -/
theorem prop3_rate_ge_iff_wmmse (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    net.rateThreshold ≤ achievableRate net ios W k ↔
      ∃ (V : Matrix (Fin (net.streams k)) (Fin (net.streams k)) ℂ)
        (G : Matrix (Fin (net.streams k)) (Fin (net.rxUsers k)) ℂ),
        V.PosDef ∧
          wmmseRateObj V (mseMatrix net ios W k G) ≤
            (net.streams k : ℝ) - net.rateThreshold := by
  constructor
  · intro hr
    refine ⟨(mseMatrix net ios W k (optMmseEqualizer net ios W k))⁻¹,
      optMmseEqualizer net ios W k, (mseMatrix_optMmseEqualizer_posDef net ios W k).inv, ?_⟩
    rw [wmmseRateObj_at_opt]; linarith
  · rintro ⟨V, G, hV, hw⟩
    have hge := wmmseRateObj_ge_sub_rate net ios W k hV G
    linarith

/-- **Proposition 3 at the optimal MMSE pair** `(V_k^*, G_k^*)` (Eq. 773 & Eq. 1062). -/
theorem prop3_rate_ge_iff_wmmse_at_opt (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) (k : Fin net.numUsers) :
    let G := optMmseEqualizer net ios W k
    let V := (mseMatrix net ios W k G)⁻¹
    net.rateThreshold ≤ achievableRate net ios W k ↔
      wmmseRateObj V (mseMatrix net ios W k G) ≤
        (net.streams k : ℝ) - net.rateThreshold := by
  dsimp only; rw [wmmseRateObj_at_opt]; constructor <;> intro h <;> linarith

end

end Papers.arxiv_2307_06605
