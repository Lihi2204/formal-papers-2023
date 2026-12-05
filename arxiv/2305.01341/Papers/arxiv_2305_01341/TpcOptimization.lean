module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.Wmmse

/-!
# Transmit Precoding Matrices Optimization

Decoupled convex transmit precoding (TPC) subproblem for the multi-cell full-duplex RIS-empowered
WMMSE reformulation, closed-form regularized Lagrangian minimizers, and Karush-Kuhn-Tucker (KKT)
global optimality conditions.

## Main declarations

* `Papers.arxiv_2305_01341.quad_trace_eq_add_remainder_of_mul_eq`,
  `Papers.arxiv_2305_01341.quad_trace_opt_le_of_mul_eq`,
  `Papers.arxiv_2305_01341.quad_trace_eq_opt_add_remainder`,
  `Papers.arxiv_2305_01341.quad_trace_opt_le`: complex matrix quadratic trace completion of
  the square and unconstrained global minimizer.
* `Papers.arxiv_2305_01341.dlQuadMatrix`, `Papers.arxiv_2305_01341.ulQuadMatrix`,
  `Papers.arxiv_2305_01341.dlQuadMatrix_posSemidef`,
  `Papers.arxiv_2305_01341.dlQuadMatrix_isHermitian`,
  `Papers.arxiv_2305_01341.ulQuadMatrix_posSemidef`,
  `Papers.arxiv_2305_01341.ulQuadMatrix_isHermitian`,
  `Papers.arxiv_2305_01341.dlQuadMatrix_add_smul_posDef`,
  `Papers.arxiv_2305_01341.ulQuadMatrix_add_smul_posDef`,
  `Papers.arxiv_2305_01341.dlQuadMatrix_add_smul_posDef_of_posDef`,
  `Papers.arxiv_2305_01341.ulQuadMatrix_add_smul_posDef_of_posDef`: Hermitian
  positive-semidefinite downlink and uplink quadratic TPC matrices $\mathbf{A}_l$ and
  $\mathbf{A}_{k_l^u}$ and strict positive-definiteness under regularization.
* `Papers.arxiv_2305_01341.tpcSubproblemObj`, `Papers.arxiv_2305_01341.tpcConstTerm`,
  `Papers.arxiv_2305_01341.wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj`,
  `Papers.arxiv_2305_01341.IsOptimalTpc`, `Papers.arxiv_2305_01341.exists_isOptimalTpc`:
  decoupled TPC objective, exact WMMSE decoupling identity, equivalence of maximizing WMMSE and
  minimizing `tpcSubproblemObj`, and attainment over feasible precoders.
* `Papers.arxiv_2305_01341.tpcLagrangian`, `Papers.arxiv_2305_01341.optDlTpc`,
  `Papers.arxiv_2305_01341.optUlTpc`, `Papers.arxiv_2305_01341.optPrecoderOfDual`,
  `Papers.arxiv_2305_01341.tpcLagrangian_le_of_stationarity`,
  `Papers.arxiv_2305_01341.tpcLagrangian_opt_le`,
  `Papers.arxiv_2305_01341.isOptimalTpc_of_kkt_stationarity`,
  `Papers.arxiv_2305_01341.isOptimalTpc_of_kkt`,
  `Papers.arxiv_2305_01341.isOptimalTpc_of_kkt_of_pos`,
  `Papers.arxiv_2305_01341.isOptimalTpc_of_kkt_of_posDef`,
  `Papers.arxiv_2305_01341.tpcSubproblemObj_unconstrained_opt_le`,
  `Papers.arxiv_2305_01341.isOptimalTpc_of_unconstrained_opt`: Lagrangian function, closed-form
  regularized precoders, global Lagrangian minimization, unconstrained optimality, and KKT global
  optimality.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section III (`TWC.tex`, lines 417–461, equations (23)–(28)): `dlQuadMatrix`, `ulQuadMatrix`,
  `tpcSubproblemObj`, `tpcLagrangian`,
  `optDlTpc`, `optUlTpc`, `optPrecoderOfDual`, `isOptimalTpc_of_kkt`,
  `isOptimalTpc_of_kkt_of_pos`, `isOptimalTpc_of_kkt_of_posDef`,
  `isOptimalTpc_of_unconstrained_opt`, `isOptimalTpc_of_kkt_stationarity`.
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Matrix Quadratic Minimization Preliminaries -/

section MatrixTpcCore

private lemma posSemidef_sum_univ' {α m : Type*} [Fintype α]
    (f : α → Matrix m m ℂ) (hf : ∀ a, (f a).PosSemidef) : (∑ a : α, f a).PosSemidef :=
  Finset.sum_induction f (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun a _ ↦ hf a

private lemma posSemidef_smul_real {m : Type*} {A : Matrix m m ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hc)

private lemma posSemidef_quad_sandwich {a b c : Type*} [Finite a] [Fintype b] [Fintype c]
    {W : Matrix c c ℂ} (hW : W.PosSemidef) (U : Matrix c b ℂ) (H : Matrix b a ℂ) :
    (Hᴴ * Uᴴ * W * U * H).PosSemidef := by
  have heq : Hᴴ * Uᴴ * W * U * H = (U * H)ᴴ * W * (U * H) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact hW.conjTranspose_mul_mul_same (U * H)

private lemma posSemidef_add_smul_one_posDef {m : Type*} [Finite m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosDef := by
  cases nonempty_fintype m
  rw [add_comm]
  exact (Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hlam, rfl⟩)).add_posSemidef hA

private lemma posSemidef_add_smul_one_posSemidef {m : Type*} [Finite m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  cases nonempty_fintype m
  exact hA.add (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam))

private lemma posDef_add_smul_one_posDef' {m : Type*} [Finite m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosDef := by
  cases nonempty_fintype m
  exact hA.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam))

private lemma re_diag_nonneg_of_posSemidef {m : Type*} [Finite m]
    {P : Matrix m m ℂ} (hP : P.PosSemidef) (i : m) : 0 ≤ Complex.re (P i i) := by
  classical
  cases nonempty_fintype m
  have hq := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ P *ᵥ Pi.single i (1 : ℂ) = P i i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq] at hq
  exact (Complex.nonneg_iff.mp hq).1

private lemma re_trace_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {P : Matrix m m ℂ} (hP : P.PosSemidef) : 0 ≤ Complex.re P.trace := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ re_diag_nonneg_of_posSemidef hP i

private lemma re_trace_conjTranspose {m : Type*} [Fintype m] (X : Matrix m m ℂ) :
    Complex.re Xᴴ.trace = Complex.re X.trace := by
  rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]

private lemma re_trace_hermitian_mul_conjTranspose {m : Type*} [Fintype m]
    {W : Matrix m m ℂ} (hW : W.IsHermitian) (X : Matrix m m ℂ) :
    Complex.re (W * Xᴴ).trace = Complex.re (W * X).trace := by
  calc
    Complex.re (W * Xᴴ).trace = Complex.re (Xᴴ * W).trace := by rw [Matrix.trace_mul_comm]
    _ = Complex.re (Xᴴ * Wᴴ).trace := by rw [hW.eq]
    _ = Complex.re (W * X)ᴴ.trace := by rw [Matrix.conjTranspose_mul]
    _ = Complex.re (W * X).trace := re_trace_conjTranspose (W * X)

private lemma trace_quad_sandwich {b c m s : Type*} [Fintype b] [Fintype c] [Fintype m] [Fintype s]
    (W : Matrix c c ℂ) (U : Matrix c b ℂ) (H : Matrix b m ℂ) (F : Matrix m s ℂ) :
    (W * ((U * H * F) * (U * H * F)ᴴ)).trace = (Fᴴ * (Hᴴ * Uᴴ * W * U * H) * F).trace := by
  calc
    (W * ((U * H * F) * (U * H * F)ᴴ)).trace
        = ((W * U * H * F) * (Fᴴ * Hᴴ * Uᴴ)).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Fᴴ * (Hᴴ * Uᴴ * W * U * H) * F).trace := by
          rw [Matrix.trace_mul_comm (W * U * H * F) (Fᴴ * Hᴴ * Uᴴ)]
          simp only [Matrix.mul_assoc]

private lemma re_trace_add_smul_one {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    (A : Matrix m m ℂ) (X : Matrix m b ℂ) (lam : ℝ) :
    Complex.re (Xᴴ * (A + (lam : ℂ) • 1) * X).trace =
      Complex.re (Xᴴ * A * X).trace + lam * Complex.re (Xᴴ * X).trace := by
  have hm : Xᴴ * (A + (lam : ℂ) • 1) * X = Xᴴ * A * X + (lam : ℂ) • (Xᴴ * X) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hm, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Completing-the-square identity for complex matrix quadratic trace forms around any stationary
solution `Fstar` satisfying `M * Fstar = B` for a Hermitian matrix `M`. -/
theorem quad_trace_eq_add_remainder_of_mul_eq {m b : Type*} [Fintype m] [Fintype b]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) {B Fstar : Matrix m b ℂ} (hsol : M * Fstar = B)
    (X : Matrix m b ℂ) :
    Complex.re (Xᴴ * M * X).trace - 2 * Complex.re (Bᴴ * X).trace =
      (Complex.re (Fstarᴴ * M * Fstar).trace - 2 * Complex.re (Bᴴ * Fstar).trace) +
        Complex.re ((X - Fstar)ᴴ * M * (X - Fstar)).trace := by
  have hFstarH_M : Fstarᴴ * M = Bᴴ := by
    calc
      Fstarᴴ * M = Fstarᴴ * Mᴴ := by rw [hM.eq]
      _ = (M * Fstar)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = Bᴴ := by rw [hsol]
  have hrem : (X - Fstar)ᴴ * M * (X - Fstar) =
      Xᴴ * M * X - Xᴴ * B - Bᴴ * X + Fstarᴴ * M * Fstar := by
    calc
      (X - Fstar)ᴴ * M * (X - Fstar)
          = Xᴴ * M * X - Xᴴ * (M * Fstar) - (Fstarᴴ * M) * X + Fstarᴴ * M * Fstar := by
            simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = Xᴴ * M * X - Xᴴ * B - Bᴴ * X + Fstarᴴ * M * Fstar := by rw [hsol, hFstarH_M]
  have hXB : Complex.re (Xᴴ * B).trace = Complex.re (Bᴴ * X).trace := by
    have h1 : Xᴴ * B = (Bᴴ * X)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, re_trace_conjTranspose]
  have htr : Complex.re ((X - Fstar)ᴴ * M * (X - Fstar)).trace =
      Complex.re (Xᴴ * M * X).trace - 2 * Complex.re (Bᴴ * X).trace +
        Complex.re (Fstarᴴ * M * Fstar).trace := by
    rw [hrem, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Complex.add_re,
      Complex.sub_re, Complex.sub_re, hXB]
    ring
  have hopt : Complex.re (Fstarᴴ * M * Fstar).trace = Complex.re (Bᴴ * Fstar).trace := by
    rw [hFstarH_M]
  linarith

/-- Global minimization of `Re Tr(Xᴴ M X) - 2 Re Tr(Bᴴ X)` at any stationary solution `Fstar`
satisfying `M * Fstar = B` for positive-semidefinite `M ≽ 0`. -/
theorem quad_trace_opt_le_of_mul_eq {m b : Type*} [Fintype m] [Fintype b]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) {B Fstar : Matrix m b ℂ} (hsol : M * Fstar = B)
    (X : Matrix m b ℂ) :
    Complex.re (Fstarᴴ * M * Fstar).trace - 2 * Complex.re (Bᴴ * Fstar).trace ≤
      Complex.re (Xᴴ * M * X).trace - 2 * Complex.re (Bᴴ * X).trace := by
  have h := quad_trace_eq_add_remainder_of_mul_eq hM.isHermitian hsol X
  linarith [re_trace_nonneg_of_posSemidef (hM.conjTranspose_mul_mul_same (X - Fstar))]

/-- Exact completing-the-square identity for complex matrix quadratic trace forms: for any
positive-definite matrix `M : Matrix m m ℂ` and matrices `B X : Matrix m b ℂ`, setting
`Fstar = M⁻¹ * B` gives `Re Tr(Xᴴ M X) - 2 Re Tr(Bᴴ X) =
(Re Tr(Fstarᴴ M Fstar) - 2 Re Tr(Bᴴ Fstar)) + Re Tr((X - Fstar)ᴴ M (X - Fstar))`. -/
theorem quad_trace_eq_opt_add_remainder {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    {M : Matrix m m ℂ} (hM : M.PosDef) (B X : Matrix m b ℂ) :
    let Fstar := M⁻¹ * B
    Complex.re (Xᴴ * M * X).trace - 2 * Complex.re (Bᴴ * X).trace =
      (Complex.re (Fstarᴴ * M * Fstar).trace - 2 * Complex.re (Bᴴ * Fstar).trace) +
        Complex.re ((X - Fstar)ᴴ * M * (X - Fstar)).trace := by
  intro Fstar
  have hM_det : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hM_Fstar : M * Fstar = B := by
    simp only [Fstar, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mul]
  exact quad_trace_eq_add_remainder_of_mul_eq hM.isHermitian hM_Fstar X

/-- Global minimization of `Re Tr(Xᴴ M X) - 2 Re Tr(Bᴴ X)` at `Fstar = M⁻¹ * B` for `M ≻ 0`. -/
theorem quad_trace_opt_le {m b : Type*} [Fintype m] [DecidableEq m] [Fintype b]
    {M : Matrix m m ℂ} (hM : M.PosDef) (B X : Matrix m b ℂ) :
    Complex.re ((M⁻¹ * B)ᴴ * M * (M⁻¹ * B)).trace - 2 * Complex.re (Bᴴ * (M⁻¹ * B)).trace ≤
      Complex.re (Xᴴ * M * X).trace - 2 * Complex.re (Bᴴ * X).trace := by
  have h := quad_trace_eq_opt_add_remainder hM B X
  dsimp only at h
  linarith [re_trace_nonneg_of_posSemidef (hM.posSemidef.conjTranspose_mul_mul_same (X - M⁻¹ * B))]

private lemma tendsto_sum_finset {α X : Type*} (s : Finset α) {f : α → X → ℝ} {l : Filter X}
    {y : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (y a))) :
    Filter.Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (nhds (∑ a ∈ s, y a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

end MatrixTpcCore

/-! ### 2. Quadratic TPC Matrices and Decoupled TPC Subproblem -/

section TpcSubproblem

variable {d : NetworkDimensions}

private lemma dlWeight_posDef {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) : (W.dlWeight l k).PosDef :=
  ((isPosDefWeights_iff W).mp hW).1 l k

private lemma ulWeight_posDef {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) : (W.ulWeight l k).PosDef :=
  ((isPosDefWeights_iff W).mp hW).2 l k

/-- Downlink quadratic TPC matrix $\mathbf{A}_l \in \mathbb{C}^{M_B^t \times M_B^t}$ associated
with base station $l$. -/
noncomputable def dlQuadMatrix (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
    (effChanDlBs ch φ j i l)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
      U.dlDec j i * effChanDlBs ch φ j i l) +
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
    (sicAttenuation p l j : ℂ) •
      ((effChanBsBs ch φ j l)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
        U.ulDec j i * effChanBsBs ch φ j l))

theorem dlQuadMatrix_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) :
    dlQuadMatrix ch p φ U W l =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (effChanDlBs ch φ j i l)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
          U.dlDec j i * effChanDlBs ch φ j i l) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (sicAttenuation p l j : ℂ) •
          ((effChanBsBs ch φ j l)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
            U.ulDec j i * effChanBsBs ch φ j l)) := by rfl

/-- Uplink quadratic TPC matrix $\mathbf{A}_{k_l^u} \in \mathbb{C}^{M_U^t \times M_U^t}$
associated with uplink user $k$ in cell $l$. -/
noncomputable def ulQuadMatrix (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
    (effChanDlUl ch φ j i l k)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
      U.dlDec j i * effChanDlUl ch φ j i l k) +
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
    (effChanBsUl ch φ j l k)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
      U.ulDec j i * effChanBsUl ch φ j l k)

theorem ulQuadMatrix_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulQuadMatrix ch φ U W l k =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (effChanDlUl ch φ j i l k)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
          U.dlDec j i * effChanDlUl ch φ j i l k) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (effChanBsUl ch φ j l k)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
          U.ulDec j i * effChanBsUl ch φ j l k) := by rfl

/-- Positive-semidefiniteness of the downlink quadratic TPC matrix $\mathbf{A}_l$. -/
theorem dlQuadMatrix_posSemidef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    (dlQuadMatrix ch p φ U W l).PosSemidef := by
  rw [dlQuadMatrix_def]
  exact (posSemidef_sum_univ' _ fun j ↦ posSemidef_sum_univ' _ fun i ↦
    posSemidef_quad_sandwich (dlWeight_posDef hW j i).posSemidef (U.dlDec j i)
      (effChanDlBs ch φ j i l)).add
    (posSemidef_sum_univ' _ fun j ↦ posSemidef_sum_univ' _ fun i ↦
      posSemidef_smul_real (posSemidef_quad_sandwich (ulWeight_posDef hW j i).posSemidef
        (U.ulDec j i) (effChanBsBs ch φ j l)) (sicAttenuation_pos hp l j).le)

/-- Hermiticity of the downlink quadratic TPC matrix $\mathbf{A}_l$. -/
theorem dlQuadMatrix_isHermitian (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    (dlQuadMatrix ch p φ U W l).IsHermitian :=
  (dlQuadMatrix_posSemidef ch hp φ U hW l).isHermitian

/-- Positive-semidefiniteness of the uplink quadratic TPC matrix $\mathbf{A}_{k_l^u}$. -/
theorem ulQuadMatrix_posSemidef (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulQuadMatrix ch φ U W l k).PosSemidef := by
  rw [ulQuadMatrix_def]
  exact (posSemidef_sum_univ' _ fun j ↦ posSemidef_sum_univ' _ fun i ↦
    posSemidef_quad_sandwich (dlWeight_posDef hW j i).posSemidef (U.dlDec j i)
      (effChanDlUl ch φ j i l k)).add
    (posSemidef_sum_univ' _ fun j ↦ posSemidef_sum_univ' _ fun i ↦
      posSemidef_quad_sandwich (ulWeight_posDef hW j i).posSemidef (U.ulDec j i)
        (effChanBsUl ch φ j l k))

/-- Hermiticity of the uplink quadratic TPC matrix $\mathbf{A}_{k_l^u}$. -/
theorem ulQuadMatrix_isHermitian (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulQuadMatrix ch φ U W l k).IsHermitian :=
  (ulQuadMatrix_posSemidef ch φ U hW l k).isHermitian

/-- Strict positive-definiteness of $\mathbf{A}_l + \lambda \mathbf{I}$ for any $\lambda > 0$. -/
theorem dlQuadMatrix_add_smul_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    {lam : ℝ} (hlam : 0 < lam) :
    (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1).PosDef :=
  posSemidef_add_smul_one_posDef (dlQuadMatrix_posSemidef ch hp φ U hW l) hlam

/-- Strict positive-definiteness of $\mathbf{A}_{k_l^u} + \lambda \mathbf{I}$ for $\lambda > 0$. -/
theorem ulQuadMatrix_add_smul_posDef (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) {lam : ℝ} (hlam : 0 < lam) :
    (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1).PosDef :=
  posSemidef_add_smul_one_posDef (ulQuadMatrix_posSemidef ch φ U hW l k) hlam

/-- Strict positive-definiteness of $\mathbf{A}_l + \lambda \mathbf{I}$ for all $\lambda \ge 0$
whenever $\mathbf{A}_l \succ 0$. -/
theorem dlQuadMatrix_add_smul_posDef_of_posDef (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    (W : WeightMatrices d) (l : Fin d.numCells)
    (hDlPd : (dlQuadMatrix ch p φ U W l).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1).PosDef :=
  posDef_add_smul_one_posDef' hDlPd hlam

/-- Strict positive-definiteness of $\mathbf{A}_{k_l^u} + \lambda \mathbf{I}$ for all
$\lambda \ge 0$ whenever $\mathbf{A}_{k_l^u} \succ 0$. -/
theorem ulQuadMatrix_add_smul_posDef_of_posDef (ch : NetworkChannels d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hUlPd : (ulQuadMatrix ch φ U W l k).PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1).PosDef :=
  posDef_add_smul_one_posDef' hUlPd hlam

/-- Decoupled quadratic transmit precoding subproblem objective. -/
noncomputable def tpcSubproblemObj (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) : ℝ :=
  (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
    (Complex.re ((F.dlTpc l k)ᴴ * dlQuadMatrix ch p φ U W l * F.dlTpc l k).trace -
      2 * Complex.re (W.dlWeight l k * U.dlDec l k *
        effChanDlBs ch φ l k l * F.dlTpc l k).trace)) +
  (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
    (Complex.re ((F.ulTpc l k)ᴴ * ulQuadMatrix ch φ U W l k * F.ulTpc l k).trace -
      2 * Complex.re (W.ulWeight l k * U.ulDec l k *
        effChanBsUl ch φ l l k * F.ulTpc l k).trace))

theorem tpcSubproblemObj_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) :
    tpcSubproblemObj ch p F φ U W =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        (Complex.re ((F.dlTpc l k)ᴴ * dlQuadMatrix ch p φ U W l * F.dlTpc l k).trace -
          2 * Complex.re (W.dlWeight l k * U.dlDec l k *
            effChanDlBs ch φ l k l * F.dlTpc l k).trace)) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        (Complex.re ((F.ulTpc l k)ᴴ * ulQuadMatrix ch φ U W l k * F.ulTpc l k).trace -
          2 * Complex.re (W.ulWeight l k * U.ulDec l k *
            effChanBsUl ch φ l l k * F.ulTpc l k).trace)) := by rfl

/-- Precoder-independent constant term remaining when decomposing `wmmseObjective` with respect to
the transmit precoding matrices. -/
noncomputable def tpcConstTerm (p : NetworkNoiseAndSic d) (U : DecoderMatrices d)
    (W : WeightMatrices d) : ℝ :=
  (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
    (Real.log (Complex.re (W.dlWeight j i).det) -
      Complex.re (W.dlWeight j i * (1 + (p.userNoiseVar : ℂ) •
        (U.dlDec j i * (U.dlDec j i)ᴴ))).trace + d.dlStreams)) +
  (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
    (Real.log (Complex.re (W.ulWeight j i).det) -
      Complex.re (W.ulWeight j i * (1 + (p.bsNoiseVar : ℂ) •
        (U.ulDec j i * (U.ulDec j i)ᴴ))).trace + d.ulStreams))

theorem tpcConstTerm_def (p : NetworkNoiseAndSic d) (U : DecoderMatrices d)
    (W : WeightMatrices d) :
    tpcConstTerm p U W =
      (∑ j : Fin d.numCells, ∑ i : Fin (d.dlUsers j),
        (Real.log (Complex.re (W.dlWeight j i).det) -
          Complex.re (W.dlWeight j i * (1 + (p.userNoiseVar : ℂ) •
            (U.dlDec j i * (U.dlDec j i)ᴴ))).trace + d.dlStreams)) +
      (∑ j : Fin d.numCells, ∑ i : Fin (d.ulUsers j),
        (Real.log (Complex.re (W.ulWeight j i).det) -
          Complex.re (W.ulWeight j i * (1 + (p.bsNoiseVar : ℂ) •
            (U.ulDec j i * (U.ulDec j i)ᴴ))).trace + d.ulStreams)) := by rfl

private lemma add_sum_sigma_ite_eq {L : ℕ} {K : Fin L → ℕ} {M : Type*} [AddCommMonoid M]
    (f : ∀ l, Fin (K l) → M) (j : Fin L) (i : Fin (K j)) :
    f j i + (∑ l : Fin L, ∑ k : Fin (K l),
      if (⟨l, k⟩ : Σ c : Fin L, Fin (K c)) = ⟨j, i⟩ then 0 else f l k) =
      ∑ l : Fin L, ∑ k : Fin (K l), f l k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← add_assoc]
  have h_same : f j i + (∑ k : Fin (K j),
      if (⟨j, k⟩ : Σ c : Fin L, Fin (K c)) = ⟨j, i⟩ then 0 else f j k) =
      ∑ k : Fin (K j), f j k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    have hrest : (∑ k ∈ Finset.univ.erase i,
        if (⟨j, k⟩ : Σ c : Fin L, Fin (K c)) = ⟨j, i⟩ then 0 else f j k) =
        ∑ k ∈ Finset.univ.erase i, f j k :=
      Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
        cases h; exact False.elim (Finset.ne_of_mem_erase hk rfl)
    rw [hrest, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h_diff : (∑ l ∈ Finset.univ.erase j, ∑ k : Fin (K l),
      if (⟨l, k⟩ : Σ c : Fin L, Fin (K c)) = ⟨j, i⟩ then 0 else f l k) =
      ∑ l ∈ Finset.univ.erase j, ∑ k : Fin (K l), f l k :=
    Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hl (congrArg Sigma.fst h))
  rw [h_same, h_diff]
  exact Finset.add_sum_erase Finset.univ (fun l ↦ ∑ k : Fin (K l), f l k) (Finset.mem_univ j)

private lemma sum_comm_dep {L₁ L₂ : ℕ} {J : Fin L₁ → ℕ} {K : Fin L₂ → ℕ}
    (g : ∀ j, Fin (J j) → ∀ l, Fin (K l) → ℝ) :
    (∑ j, ∑ i, ∑ l, ∑ k, g j i l k) = ∑ l, ∑ k, ∑ j, ∑ i, g j i l k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))

private lemma re_trace_mse_core {n_rx n_s n_t₁ n_t₂ n_s₂ L : ℕ} {K₁ K₂ : Fin L → ℕ}
    (W : Matrix (Fin n_s) (Fin n_s) ℂ) (hW : W.IsHermitian)
    (U : Matrix (Fin n_s) (Fin n_rx) ℂ)
    (H₀ : Matrix (Fin n_rx) (Fin n_t₁) ℂ) (F₀ : Matrix (Fin n_t₁) (Fin n_s) ℂ)
    (H₁ : ∀ l, Fin (K₁ l) → Matrix (Fin n_rx) (Fin n_t₁) ℂ)
    (F₁ : ∀ l, Fin (K₁ l) → Matrix (Fin n_t₁) (Fin n_s) ℂ)
    (H₂ : ∀ l, Fin (K₂ l) → Matrix (Fin n_rx) (Fin n_t₂) ℂ)
    (F₂ : ∀ l, Fin (K₂ l) → Matrix (Fin n_t₂) (Fin n_s₂) ℂ)
    (c₂ : Fin L → ℝ) (j : Fin L) (i : Fin (K₁ j)) (hH₀ : H₁ j i = H₀) (hF₀ : F₁ j i = F₀)
    (σ : ℝ) :
    Complex.re (W * ((U * H₀ * F₀ - 1) * (U * H₀ * F₀ - 1)ᴴ +
      U * ((∑ l : Fin L, ∑ k : Fin (K₁ l),
          if (Sigma.mk l k : Σ c : Fin L, Fin (K₁ c)) = Sigma.mk j i then 0 else
            (H₁ l k * F₁ l k) * (H₁ l k * F₁ l k)ᴴ) +
        (∑ l : Fin L, ∑ k : Fin (K₂ l),
          (c₂ l : ℂ) • ((H₂ l k * F₂ l k) * (H₂ l k * F₂ l k)ᴴ)) +
        (σ : ℂ) • 1) * Uᴴ)).trace =
      Complex.re (W * (1 + (σ : ℂ) • (U * Uᴴ))).trace -
      2 * Complex.re (W * U * H₀ * F₀).trace +
      (∑ l, ∑ k, Complex.re ((F₁ l k)ᴴ * ((H₁ l k)ᴴ * Uᴴ * W * U * H₁ l k) * F₁ l k).trace) +
      (∑ l, ∑ k, Complex.re ((F₂ l k)ᴴ *
        ((c₂ l : ℂ) • ((H₂ l k)ᴴ * Uᴴ * W * U * H₂ l k)) * F₂ l k).trace) := by
  let X0 := U * H₀ * F₀
  have h1 : (X0 - 1) * (X0 - 1)ᴴ = X0 * X0ᴴ - X0 - X0ᴴ + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]; abel
  have hcov : U * ((∑ l : Fin L, ∑ k : Fin (K₁ l),
        if (Sigma.mk l k : Σ c : Fin L, Fin (K₁ c)) = Sigma.mk j i then 0 else
          (H₁ l k * F₁ l k) * (H₁ l k * F₁ l k)ᴴ) +
      (∑ l : Fin L, ∑ k : Fin (K₂ l),
        (c₂ l : ℂ) • ((H₂ l k * F₂ l k) * (H₂ l k * F₂ l k)ᴴ)) + (σ : ℂ) • 1) * Uᴴ =
      (∑ l : Fin L, ∑ k : Fin (K₁ l),
        if (Sigma.mk l k : Σ c : Fin L, Fin (K₁ c)) = Sigma.mk j i then 0 else
          (U * H₁ l k * F₁ l k) * (U * H₁ l k * F₁ l k)ᴴ) +
      (∑ l : Fin L, ∑ k : Fin (K₂ l),
        (c₂ l : ℂ) • ((U * H₂ l k * F₂ l k) * (U * H₂ l k * F₂ l k)ᴴ)) +
      (σ : ℂ) • (U * Uᴴ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 2
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        congr 1; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcomb : (X0 * X0ᴴ - X0 - X0ᴴ + 1) +
      ((∑ l : Fin L, ∑ k : Fin (K₁ l),
          if (Sigma.mk l k : Σ c : Fin L, Fin (K₁ c)) = Sigma.mk j i then 0 else
            (U * H₁ l k * F₁ l k) * (U * H₁ l k * F₁ l k)ᴴ) +
        (∑ l : Fin L, ∑ k : Fin (K₂ l),
          (c₂ l : ℂ) • ((U * H₂ l k * F₂ l k) * (U * H₂ l k * F₂ l k)ᴴ)) +
        (σ : ℂ) • (U * Uᴴ)) =
      (1 + (σ : ℂ) • (U * Uᴴ)) - X0 - X0ᴴ +
      (∑ l, ∑ k, (U * H₁ l k * F₁ l k) * (U * H₁ l k * F₁ l k)ᴴ) +
      (∑ l, ∑ k, (c₂ l : ℂ) • ((U * H₂ l k * F₂ l k) * (U * H₂ l k * F₂ l k)ᴴ)) := by
    have hX0' : (U * H₁ j i * F₁ j i) * (U * H₁ j i * F₁ j i)ᴴ = X0 * X0ᴴ := by
      rw [hH₀, hF₀]
    rw [← hX0', ← add_sum_sigma_ite_eq
      (fun l k ↦ (U * H₁ l k * F₁ l k) * (U * H₁ l k * F₁ l k)ᴴ) j i]
    abel
  rw [h1, hcov, hcomb]
  have h2_eq : ∀ l k, (W * ((c₂ l : ℂ) •
      ((U * H₂ l k * F₂ l k) * (U * H₂ l k * F₂ l k)ᴴ))).trace =
      ((F₂ l k)ᴴ * ((c₂ l : ℂ) • ((H₂ l k)ᴴ * Uᴴ * W * U * H₂ l k)) * F₂ l k).trace :=
    fun l k ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul,
        trace_quad_sandwich W U (H₂ l k) (F₂ l k),
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
    trace_quad_sandwich, h2_eq]
  have hlin : Complex.re (W * X0ᴴ).trace = Complex.re (W * X0).trace :=
    re_trace_hermitian_mul_conjTranspose hW X0
  have hX0_mul : W * X0 = W * U * H₀ * F₀ := by simp only [X0, Matrix.mul_assoc]
  rw [hlin, hX0_mul]; ring

/-- Exact decoupling identity relating the total WMMSE objective to the decoupled quadratic TPC
subproblem objective: `wmmseObjective = tpcConstTerm - tpcSubproblemObj`. -/
theorem wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj
    (ch : NetworkChannels d) (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W = tpcConstTerm p U W - tpcSubproblemObj ch p F φ U W := by
  rw [wmmseObjective_def, tpcConstTerm_def, tpcSubproblemObj_def]
  have hdl_pt : ∀ j i, dlAuxRate ch p F φ U W j i =
      (Real.log (Complex.re (W.dlWeight j i).det) -
        Complex.re (W.dlWeight j i * (1 + (p.userNoiseVar : ℂ) •
          (U.dlDec j i * (U.dlDec j i)ᴴ))).trace + d.dlStreams) +
      (2 * Complex.re (W.dlWeight j i * U.dlDec j i *
        effChanDlBs ch φ j i j * F.dlTpc j i).trace) -
      (∑ l, ∑ k, Complex.re ((F.dlTpc l k)ᴴ *
        ((effChanDlBs ch φ j i l)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
          U.dlDec j i * effChanDlBs ch φ j i l) * F.dlTpc l k).trace) -
      (∑ l, ∑ k, Complex.re ((F.ulTpc l k)ᴴ *
        ((effChanDlUl ch φ j i l k)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
          U.dlDec j i * effChanDlUl ch φ j i l k) * F.ulTpc l k).trace) := by
    intro j i
    rw [dlAuxRate_def, dlMseMatrix_def, dlInterferenceCov_def]
    have hc := re_trace_mse_core (K₁ := d.dlUsers) (K₂ := d.ulUsers)
      (W.dlWeight j i) (dlWeight_posDef hW j i).isHermitian (U.dlDec j i)
      (effChanDlBs ch φ j i j) (F.dlTpc j i) (fun l _ ↦ effChanDlBs ch φ j i l) F.dlTpc
      (effChanDlUl ch φ j i) F.ulTpc (fun _ ↦ 1) j i rfl rfl p.userNoiseVar
    simp only [Complex.ofReal_one, one_smul] at hc
    rw [hc]; ring
  have hul_pt : ∀ j i, ulAuxRate ch p F φ U W j i =
      (Real.log (Complex.re (W.ulWeight j i).det) -
        Complex.re (W.ulWeight j i * (1 + (p.bsNoiseVar : ℂ) •
          (U.ulDec j i * (U.ulDec j i)ᴴ))).trace + d.ulStreams) +
      (2 * Complex.re (W.ulWeight j i * U.ulDec j i *
        effChanBsUl ch φ j j i * F.ulTpc j i).trace) -
      (∑ l, ∑ k, Complex.re ((F.ulTpc l k)ᴴ *
        ((effChanBsUl ch φ j l k)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
          U.ulDec j i * effChanBsUl ch φ j l k) * F.ulTpc l k).trace) -
      (∑ l, ∑ k, Complex.re ((F.dlTpc l k)ᴴ *
        ((sicAttenuation p l j : ℂ) • ((effChanBsBs ch φ j l)ᴴ * (U.ulDec j i)ᴴ *
          W.ulWeight j i * U.ulDec j i * effChanBsBs ch φ j l)) * F.dlTpc l k).trace) := by
    intro j i
    rw [ulAuxRate_def, ulMseMatrix_def, ulInterferenceCov_def]
    have hsymm : (fun l ↦ sicAttenuation p j l) = fun l ↦ sicAttenuation p l j :=
      funext fun l ↦ sicAttenuation_symm p j l
    simp only [hsymm]
    have hc := re_trace_mse_core (K₁ := d.ulUsers) (K₂ := d.dlUsers)
      (W.ulWeight j i) (ulWeight_posDef hW j i).isHermitian (U.ulDec j i)
      (effChanBsUl ch φ j j i) (F.ulTpc j i) (effChanBsUl ch φ j) F.ulTpc
      (fun l _ ↦ effChanBsBs ch φ j l) F.dlTpc (fun l ↦ sicAttenuation p l j) j i rfl rfl
      p.bsNoiseVar
    rw [hc]; ring
  simp only [hdl_pt, hul_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_comm_dep (fun j i l k ↦ Complex.re ((F.dlTpc l k)ᴴ *
      ((effChanDlBs ch φ j i l)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
        U.dlDec j i * effChanDlBs ch φ j i l) * F.dlTpc l k).trace),
    sum_comm_dep (fun j i l k ↦ Complex.re ((F.ulTpc l k)ᴴ *
      ((effChanDlUl ch φ j i l k)ᴴ * (U.dlDec j i)ᴴ * W.dlWeight j i *
        U.dlDec j i * effChanDlUl ch φ j i l k) * F.ulTpc l k).trace),
    sum_comm_dep (fun j i l k ↦ Complex.re ((F.ulTpc l k)ᴴ *
      ((effChanBsUl ch φ j l k)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
        U.ulDec j i * effChanBsUl ch φ j l k) * F.ulTpc l k).trace),
    sum_comm_dep (fun j i l k ↦ Complex.re ((F.dlTpc l k)ᴴ *
      ((sicAttenuation p l j : ℂ) • ((effChanBsBs ch φ j l)ᴴ * (U.ulDec j i)ᴴ *
        W.ulWeight j i * U.ulDec j i * effChanBsBs ch φ j l)) * F.dlTpc l k).trace)]
  have hdl_quad : ∀ l k,
      Complex.re ((F.dlTpc l k)ᴴ * dlQuadMatrix ch p φ U W l * F.dlTpc l k).trace =
      (∑ j, ∑ i, Complex.re ((F.dlTpc l k)ᴴ * ((effChanDlBs ch φ j i l)ᴴ * (U.dlDec j i)ᴴ *
        W.dlWeight j i * U.dlDec j i * effChanDlBs ch φ j i l) * F.dlTpc l k).trace) +
      (∑ j, ∑ i, Complex.re ((F.dlTpc l k)ᴴ * ((sicAttenuation p l j : ℂ) •
        ((effChanBsBs ch φ j l)ᴴ * (U.ulDec j i)ᴴ * W.ulWeight j i *
          U.ulDec j i * effChanBsBs ch φ j l)) * F.dlTpc l k).trace) := fun l k ↦ by
    rw [dlQuadMatrix_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]
  have hul_quad : ∀ l k,
      Complex.re ((F.ulTpc l k)ᴴ * ulQuadMatrix ch φ U W l k * F.ulTpc l k).trace =
      (∑ j, ∑ i, Complex.re ((F.ulTpc l k)ᴴ * ((effChanDlUl ch φ j i l k)ᴴ * (U.dlDec j i)ᴴ *
        W.dlWeight j i * U.dlDec j i * effChanDlUl ch φ j i l k) * F.ulTpc l k).trace) +
      (∑ j, ∑ i, Complex.re ((F.ulTpc l k)ᴴ * ((effChanBsUl ch φ j l k)ᴴ * (U.ulDec j i)ᴴ *
        W.ulWeight j i * U.ulDec j i * effChanBsUl ch φ j l k) * F.ulTpc l k).trace) := fun l k ↦ by
    rw [ulQuadMatrix_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]
  simp only [hdl_quad, hul_quad, Finset.sum_add_distrib]
  ring

/-- Equivalence between minimizing `tpcSubproblemObj` and maximizing `wmmseObjective` over `F`. -/
theorem tpcSubproblemObj_le_iff_wmmseObjective_ge
    (ch : NetworkChannels d) (p : NetworkNoiseAndSic d) (F F' : PrecoderMatrices d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) :
    tpcSubproblemObj ch p F φ U W ≤ tpcSubproblemObj ch p F' φ U W ↔
      wmmseObjective ch p F' φ U W ≤ wmmseObjective ch p F φ U W := by
  rw [wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj ch p F φ U hW,
    wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj ch p F' φ U hW]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Global optimality predicate for the transmit precoding optimization subproblem. -/
def IsOptimalTpc (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) : Prop :=
  IsFeasiblePrecoder p F ∧
    ∀ F', IsFeasiblePrecoder p F' →
      tpcSubproblemObj ch p F φ U W ≤ tpcSubproblemObj ch p F' φ U W

theorem isOptimalTpc_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) :
    IsOptimalTpc ch p F φ U W = (IsFeasiblePrecoder p F ∧
      ∀ F', IsFeasiblePrecoder p F' →
        tpcSubproblemObj ch p F φ U W ≤ tpcSubproblemObj ch p F' φ U W) := by rfl

@[simp, grind =]
theorem isOptimalTpc_iff (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) :
    IsOptimalTpc ch p F φ U W ↔ IsFeasiblePrecoder p F ∧
      ∀ F', IsFeasiblePrecoder p F' →
        tpcSubproblemObj ch p F φ U W ≤ tpcSubproblemObj ch p F' φ U W := by rfl

/-- Exact equivalence between `IsOptimalTpc` and maximizing `wmmseObjective` over all feasible
precoders for fixed `φ`, `U`, and positive-definite `W`. -/
theorem isOptimalTpc_iff_wmmse_max (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    IsOptimalTpc ch p F φ U W ↔ IsFeasiblePrecoder p F ∧
      ∀ F', IsFeasiblePrecoder p F' →
        wmmseObjective ch p F' φ U W ≤ wmmseObjective ch p F φ U W := by
  rw [isOptimalTpc_iff]
  exact and_congr_right' (forall_congr' fun F' ↦ imp_congr_right fun _ ↦
    tpcSubproblemObj_le_iff_wmmseObjective_ge ch p F F' φ U hW)

private abbrev TpcTuple (d : NetworkDimensions) : Type :=
  (∀ l, Fin (d.dlUsers l) → Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ) ×
    (∀ l, Fin (d.ulUsers l) → Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ)

private def precoderOfTpcTuple (x : TpcTuple d) : PrecoderMatrices d := ⟨x.1, x.2⟩

private lemma norm_entry_sq_le_re_trace' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (r : m) (c : n) : ‖A r c‖ ^ 2 ≤ Complex.re (A * Aᴴ).trace := by
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq]
  exact (Finset.single_le_sum (f := fun j : n ↦ ‖A r j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun i : m ↦ ∑ j : n, ‖A i j‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))

/-- Unconditional existence of a globally optimal feasible transmit precoder minimizing
`tpcSubproblemObj` under any physical power budgets. -/
theorem exists_isOptimalTpc (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) :
    ∃ F, IsOptimalTpc ch p F φ U W := by
  let R : ℝ := max (Real.sqrt p.bsPowerBudget) (Real.sqrt p.userPowerBudget)
  let boxDl : Set (∀ l, Fin (d.dlUsers l) → Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) R
  let boxUl : Set (∀ l, Fin (d.ulUsers l) → Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) R
  have hbox : IsCompact (boxDl ×ˢ boxUl) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R)
  let S : Set (TpcTuple d) := {x | IsFeasiblePrecoder p (precoderOfTpcTuple x)}
  have hsub : S ⊆ boxDl ×ˢ boxUl := by
    rintro ⟨fd, fu⟩ hfeas
    obtain ⟨hfu, hfd⟩ := (isFeasiblePrecoder_iff p (precoderOfTpcTuple (fd, fu))).mp hfeas
    refine ⟨fun l _ k _ r _ c _ ↦ ?_, fun l _ k _ r _ c _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hfd' : (∑ j, Complex.re (fd l j * (fd l j)ᴴ).trace) ≤ p.bsPowerBudget := hfd l
      have h2 := (Finset.single_le_sum (fun j _ ↦ re_trace_mul_conjTranspose_nonneg (fd l j))
        (Finset.mem_univ k)).trans hfd'
      exact (Real.le_sqrt_of_sq_le ((norm_entry_sq_le_re_trace' (fd l k) r c).trans h2)).trans
        (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt_of_sq_le
        ((norm_entry_sq_le_re_trace' (fu l k) r c).trans (hfu l k))).trans (le_max_right _ _)
  have hclosed : IsClosed S := by
    have hset : S =
        (⋂ l, ⋂ k, {x : TpcTuple d |
          Complex.re (x.2 l k * (x.2 l k)ᴴ).trace ≤ p.userPowerBudget}) ∩
        (⋂ l, {x : TpcTuple d |
          ∑ k, Complex.re (x.1 l k * (x.1 l k)ᴴ).trace ≤ p.bsPowerBudget}) := by
      ext x; simp [S, precoderOfTpcTuple, isFeasiblePrecoder_iff]
    rw [hset]
    refine (isClosed_iInter fun l ↦ isClosed_iInter fun k ↦ ?_).inter
      (isClosed_iInter fun l ↦ ?_)
    · have hF : Continuous (fun x : TpcTuple d ↦ x.2 l k) :=
        (continuous_apply k).comp ((continuous_apply l).comp continuous_snd)
      exact isClosed_le (Complex.continuous_re.comp
        (hF.matrix_mul hF.matrix_conjTranspose).matrix_trace) continuous_const
    · refine isClosed_le (continuous_iff_continuousAt.mpr fun _ ↦
        tendsto_sum_finset _ fun k _ ↦ ?_) continuous_const
      have hF : Continuous (fun x : TpcTuple d ↦ x.1 l k) :=
        (continuous_apply k).comp ((continuous_apply l).comp continuous_fst)
      exact (Complex.continuous_re.comp
        (hF.matrix_mul hF.matrix_conjTranspose).matrix_trace).continuousAt
  have hcomp : IsCompact S := hbox.of_isClosed_subset hclosed hsub
  have heta : ∀ F : PrecoderMatrices d, precoderOfTpcTuple (F.dlTpc, F.ulTpc) = F := fun F ↦ by
    cases F; rfl
  have hne : S.Nonempty := by
    refine ⟨((PrecoderMatrices.zero d).dlTpc, (PrecoderMatrices.zero d).ulTpc), ?_⟩
    change IsFeasiblePrecoder p _
    rw [heta]; exact isFeasiblePrecoder_zero hp
  have hcont : Continuous (fun x : TpcTuple d ↦
      tpcSubproblemObj ch p (precoderOfTpcTuple x) φ U W) := by
    refine continuous_iff_continuousAt.mpr fun _ ↦ ?_
    have heq : (fun z : TpcTuple d ↦ tpcSubproblemObj ch p (precoderOfTpcTuple z) φ U W) =
        fun z ↦ (∑ l, ∑ k, (Complex.re ((z.1 l k)ᴴ * dlQuadMatrix ch p φ U W l * z.1 l k).trace -
          2 * Complex.re (W.dlWeight l k * U.dlDec l k * effChanDlBs ch φ l k l * z.1 l k).trace)) +
        (∑ l, ∑ k, (Complex.re ((z.2 l k)ᴴ * ulQuadMatrix ch φ U W l k * z.2 l k).trace -
          2 * Complex.re (W.ulWeight l k * U.ulDec l k *
            effChanBsUl ch φ l l k * z.2 l k).trace)) :=
      funext fun z ↦ tpcSubproblemObj_def ch p (precoderOfTpcTuple z) φ U W
    rw [heq]
    refine (tendsto_sum_finset _ fun l _ ↦ tendsto_sum_finset _ fun k _ ↦ ?_).add
      (tendsto_sum_finset _ fun l _ ↦ tendsto_sum_finset _ fun k _ ↦ ?_)
    · have hF : Continuous (fun z : TpcTuple d ↦ z.1 l k) :=
        (continuous_apply k).comp ((continuous_apply l).comp continuous_fst)
      exact ((Complex.continuous_re.comp
          ((hF.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hF).matrix_trace).sub
        (continuous_const.mul (Complex.continuous_re.comp
          (continuous_const.matrix_mul hF).matrix_trace))).continuousAt
    · have hF : Continuous (fun z : TpcTuple d ↦ z.2 l k) :=
        (continuous_apply k).comp ((continuous_apply l).comp continuous_snd)
      exact ((Complex.continuous_re.comp
          ((hF.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hF).matrix_trace).sub
        (continuous_const.mul (Complex.continuous_re.comp
          (continuous_const.matrix_mul hF).matrix_trace))).continuousAt
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨precoderOfTpcTuple x, (isOptimalTpc_iff _ _ _ _ _ _).mpr ⟨hx, fun F' hF' ↦ ?_⟩⟩
  have hx' : (F'.dlTpc, F'.ulTpc) ∈ S := by change IsFeasiblePrecoder p _; rwa [heta]
  have hle : tpcSubproblemObj ch p (precoderOfTpcTuple x) φ U W ≤
      tpcSubproblemObj ch p (precoderOfTpcTuple (F'.dlTpc, F'.ulTpc)) φ U W := hmin hx'
  rwa [heta] at hle

end TpcSubproblem

/-! ### 3. Lagrangian Function, Closed-Form Precoders, and KKT Global Optimality -/

section TpcLagrangianAndKkt

variable {d : NetworkDimensions}

/-- Lagrangian function $\mathcal{L}(\mathbf{F}, \{\lambda_l, \lambda_{k_l^u}\})$ associated with
the transmit power constraints of the TPC subproblem. -/
noncomputable def tpcLagrangian (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) : ℝ :=
  tpcSubproblemObj ch p F φ U W +
    (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
      lamUl l k * (Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace - p.userPowerBudget)) +
    (∑ l : Fin d.numCells,
      lamDl l * ((∑ k : Fin (d.dlUsers l),
        Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace) - p.bsPowerBudget))

theorem tpcLagrangian_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) :
    tpcLagrangian ch p F φ U W lamDl lamUl =
      tpcSubproblemObj ch p F φ U W +
        (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
          lamUl l k * (Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace - p.userPowerBudget)) +
        (∑ l : Fin d.numCells,
          lamDl l * ((∑ k : Fin (d.dlUsers l),
            Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace) - p.bsPowerBudget)) := by rfl

/-- Closed-form optimal downlink TPC matrix $\mathbf{F}_{k_l^d}(\lambda_l) =
(\mathbf{A}_l + \lambda_l \mathbf{I}_{M_B^t})^{-1} \overline{\mathbf{H}}_{k_l^d, l}^H
\mathbf{U}_{k_l^d}^H \mathbf{W}_{k_l^d}$. -/
noncomputable def optDlTpc (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (lam : ℝ) :
    Matrix (Fin d.bsTxAntennas) (Fin d.dlStreams) ℂ :=
  (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1)⁻¹ *
    (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k

theorem optDlTpc_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) (lam : ℝ) :
    optDlTpc ch p φ U W l k lam =
      (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1)⁻¹ *
        (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k := by rfl

/-- Closed-form optimal uplink TPC matrix $\mathbf{F}_{k_l^u}(\lambda_{k_l^u}) =
(\mathbf{A}_{k_l^u} + \lambda_{k_l^u} \mathbf{I}_{M_U^t})^{-1}
\overline{\mathbf{H}}_{l, k_l^u}^H \mathbf{U}_{k_l^u}^H \mathbf{W}_{k_l^u}$. -/
noncomputable def optUlTpc (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) :
    Matrix (Fin d.userTxAntennas) (Fin d.ulStreams) ℂ :=
  (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1)⁻¹ *
    (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k

theorem optUlTpc_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) :
    optUlTpc ch φ U W l k lam =
      (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1)⁻¹ *
        (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k := by rfl

/-- Bundled closed-form transmit precoding matrices parameterized by the dual multipliers. -/
noncomputable def optPrecoderOfDual (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) :
    PrecoderMatrices d where
  dlTpc := fun l k ↦ optDlTpc ch p φ U W l k (lamDl l)
  ulTpc := fun l k ↦ optUlTpc ch φ U W l k (lamUl l k)

theorem optPrecoderOfDual_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) :
    optPrecoderOfDual ch p φ U W lamDl lamUl =
      ⟨fun l k ↦ optDlTpc ch p φ U W l k (lamDl l),
        fun l k ↦ optUlTpc ch φ U W l k (lamUl l k)⟩ := by rfl

@[simp, grind =]
theorem optPrecoderOfDual_dlTpc (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ)
    (l : Fin d.numCells) (k : Fin (d.dlUsers l)) :
    (optPrecoderOfDual ch p φ U W lamDl lamUl).dlTpc l k = optDlTpc ch p φ U W l k (lamDl l) := by
  rfl

@[simp, grind =]
theorem optPrecoderOfDual_ulTpc (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (optPrecoderOfDual ch p φ U W lamDl lamUl).ulTpc l k =
      optUlTpc ch φ U W l k (lamUl l k) := by rfl

private lemma tpcLagrangian_eq_decoupled (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) :
    tpcLagrangian ch p F φ U W lamDl lamUl =
      (∑ l : Fin d.numCells, ∑ k : Fin (d.dlUsers l),
        (Complex.re ((F.dlTpc l k)ᴴ *
            (dlQuadMatrix ch p φ U W l + (lamDl l : ℂ) • 1) * F.dlTpc l k).trace -
          2 * Complex.re (((effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k)ᴴ *
            F.dlTpc l k).trace)) +
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l),
        (Complex.re ((F.ulTpc l k)ᴴ *
            (ulQuadMatrix ch φ U W l k + (lamUl l k : ℂ) • 1) * F.ulTpc l k).trace -
          2 * Complex.re (((effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k)ᴴ *
            F.ulTpc l k).trace)) -
      (∑ l : Fin d.numCells, ∑ k : Fin (d.ulUsers l), lamUl l k * p.userPowerBudget) -
      (∑ l : Fin d.numCells, lamDl l * p.bsPowerBudget) := by
  rw [tpcLagrangian_def, tpcSubproblemObj_def]
  have hdl_pen : ∀ l : Fin d.numCells,
      lamDl l * ((∑ k : Fin (d.dlUsers l),
        Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace) - p.bsPowerBudget) =
      (∑ k : Fin (d.dlUsers l),
        lamDl l * Complex.re ((F.dlTpc l k)ᴴ * F.dlTpc l k).trace) -
      lamDl l * p.bsPowerBudget := by
    intro l; rw [mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.trace_mul_comm (F.dlTpc l k) (F.dlTpc l k)ᴴ]
  have hul_pen : ∀ l k,
      lamUl l k * (Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace - p.userPowerBudget) =
      lamUl l k * Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace -
        lamUl l k * p.userPowerBudget := fun _ _ ↦ mul_sub _ _ _
  have hB_dl : ∀ l k,
      ((effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k)ᴴ =
      W.dlWeight l k * U.dlDec l k * effChanDlBs ch φ l k l := fun l k ↦ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (dlWeight_posDef hW l k).isHermitian.eq, Matrix.mul_assoc]
  have hB_ul : ∀ l k,
      ((effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k)ᴴ =
      W.ulWeight l k * U.ulDec l k * effChanBsUl ch φ l l k := fun l k ↦ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (ulWeight_posDef hW l k).isHermitian.eq, Matrix.mul_assoc]
  simp only [hdl_pen, hul_pen, hB_dl, hB_ul, re_trace_add_smul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- Global minimization of `tpcLagrangian` over all precoders at any stationary precoder `Fstar`
solving the regularized normal equations for positive-semidefinite quadratic TPC matrices. -/
theorem tpcLagrangian_le_of_stationarity (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (Fstar F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 ≤ lamDl l) (hlamUl : ∀ l k, 0 ≤ lamUl l k)
    (hStatDl : ∀ l k, (dlQuadMatrix ch p φ U W l + (lamDl l : ℂ) • 1) * Fstar.dlTpc l k =
      (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k)
    (hStatUl : ∀ l k, (ulQuadMatrix ch φ U W l k + (lamUl l k : ℂ) • 1) * Fstar.ulTpc l k =
      (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k) :
    tpcLagrangian ch p Fstar φ U W lamDl lamUl ≤
      tpcLagrangian ch p F φ U W lamDl lamUl := by
  rw [tpcLagrangian_eq_decoupled ch p Fstar φ U hW lamDl lamUl,
    tpcLagrangian_eq_decoupled ch p F φ U hW lamDl lamUl]
  refine sub_le_sub_right (sub_le_sub_right (add_le_add ?_ ?_) _) _
  · refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hM := posSemidef_add_smul_one_posSemidef (dlQuadMatrix_posSemidef ch hp φ U hW l)
      (hlamDl l)
    simpa only [Matrix.mul_assoc] using quad_trace_opt_le_of_mul_eq hM (hStatDl l k) (F.dlTpc l k)
  · refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have hM := posSemidef_add_smul_one_posSemidef (ulQuadMatrix_posSemidef ch φ U hW l k)
      (hlamUl l k)
    simpa only [Matrix.mul_assoc] using quad_trace_opt_le_of_mul_eq hM (hStatUl l k) (F.ulTpc l k)

/-- Global minimization of `tpcLagrangian` over all precoders at `optPrecoderOfDual` whenever the
regularized quadratic TPC matrices are strictly positive definite. -/
theorem tpcLagrangian_opt_le (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l + (lamDl l : ℂ) • 1).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k + (lamUl l k : ℂ) • 1).PosDef) :
    tpcLagrangian ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W lamDl lamUl ≤
      tpcLagrangian ch p F φ U W lamDl lamUl := by
  rw [tpcLagrangian_eq_decoupled ch p _ φ U hW lamDl lamUl,
    tpcLagrangian_eq_decoupled ch p F φ U hW lamDl lamUl]
  refine sub_le_sub_right (sub_le_sub_right (add_le_add ?_ ?_) _) _
  · refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [optPrecoderOfDual_dlTpc, optDlTpc_def]
    simpa only [Matrix.mul_assoc] using quad_trace_opt_le (hDlPd l)
      ((effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k) (F.dlTpc l k)
  · refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    rw [optPrecoderOfDual_ulTpc, optUlTpc_def]
    simpa only [Matrix.mul_assoc] using quad_trace_opt_le (hUlPd l k)
      ((effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k) (F.ulTpc l k)

private lemma isOptimalTpc_of_lagrangian_le (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (Fstar : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 ≤ lamDl l) (hlamUl : ∀ l k, 0 ≤ lamUl l k)
    (hFeas : IsFeasiblePrecoder p Fstar)
    (hCsDl : ∀ l, lamDl l * ((∑ k : Fin (d.dlUsers l),
      Complex.re (Fstar.dlTpc l k * (Fstar.dlTpc l k)ᴴ).trace) - p.bsPowerBudget) = 0)
    (hCsUl : ∀ l k, lamUl l k *
      (Complex.re ((Fstar.ulTpc l k)ᴴ * Fstar.ulTpc l k).trace - p.userPowerBudget) = 0)
    (hLag : ∀ F, tpcLagrangian ch p Fstar φ U W lamDl lamUl ≤
      tpcLagrangian ch p F φ U W lamDl lamUl) :
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W := by
  have hopt : IsOptimalTpc ch p Fstar φ U W := by
    refine (isOptimalTpc_iff _ _ _ _ _ _).mpr ⟨hFeas, fun F hF ↦ ?_⟩
    obtain ⟨hF_ul, hF_dl⟩ := (isFeasiblePrecoder_iff p F).mp hF
    have hL_eq : tpcLagrangian ch p Fstar φ U W lamDl lamUl =
        tpcSubproblemObj ch p Fstar φ U W := by
      rw [tpcLagrangian_def]
      have h1 : (∑ l, ∑ k, lamUl l k *
          (Complex.re ((Fstar.ulTpc l k)ᴴ * Fstar.ulTpc l k).trace - p.userPowerBudget)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ hCsUl l k
      have h2 : (∑ l, lamDl l *
          ((∑ k, Complex.re (Fstar.dlTpc l k * (Fstar.dlTpc l k)ᴴ).trace) -
            p.bsPowerBudget)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ hCsDl l
      rw [h1, h2, add_zero, add_zero]
    have hL_le : tpcLagrangian ch p F φ U W lamDl lamUl ≤ tpcSubproblemObj ch p F φ U W := by
      rw [tpcLagrangian_def]
      have h1 : (∑ l, ∑ k, lamUl l k *
          (Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace - p.userPowerBudget)) ≤ 0 :=
        Finset.sum_nonpos fun l _ ↦ Finset.sum_nonpos fun k _ ↦ by
          rw [Matrix.trace_mul_comm (F.ulTpc l k)ᴴ (F.ulTpc l k)]
          exact mul_nonpos_of_nonneg_of_nonpos (hlamUl l k) (sub_nonpos.mpr (hF_ul l k))
      have h2 : (∑ l, lamDl l *
          ((∑ k, Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace) - p.bsPowerBudget)) ≤ 0 :=
        Finset.sum_nonpos fun l _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hlamDl l) (sub_nonpos.mpr (hF_dl l))
      linarith
    exact hL_eq.symm.trans_le ((hLag F).trans hL_le)
  exact ⟨hopt, ((isOptimalTpc_iff_wmmse_max ch p Fstar φ U hW).mp hopt).2⟩

/-- Generalized KKT global optimality via first-order stationarity normal equations for arbitrary
positive-semidefinite quadratic TPC matrices (without requiring invertibility even when
$\lambda = 0$). -/
theorem isOptimalTpc_of_kkt_stationarity (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (Fstar : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 ≤ lamDl l) (hlamUl : ∀ l k, 0 ≤ lamUl l k)
    (hStatDl : ∀ l k, (dlQuadMatrix ch p φ U W l + (lamDl l : ℂ) • 1) * Fstar.dlTpc l k =
      (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k)
    (hStatUl : ∀ l k, (ulQuadMatrix ch φ U W l k + (lamUl l k : ℂ) • 1) * Fstar.ulTpc l k =
      (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k)
    (hFeas : IsFeasiblePrecoder p Fstar)
    (hCsDl : ∀ l, lamDl l * ((∑ k : Fin (d.dlUsers l),
      Complex.re (Fstar.dlTpc l k * (Fstar.dlTpc l k)ᴴ).trace) - p.bsPowerBudget) = 0)
    (hCsUl : ∀ l k, lamUl l k *
      (Complex.re ((Fstar.ulTpc l k)ᴴ * Fstar.ulTpc l k).trace - p.userPowerBudget) = 0) :
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W :=
  isOptimalTpc_of_lagrangian_le ch p Fstar φ U hW hlamDl hlamUl hFeas hCsDl hCsUl fun F ↦
    tpcLagrangian_le_of_stationarity ch hp Fstar F φ U hW hlamDl hlamUl hStatDl hStatUl

/-- Karush-Kuhn-Tucker (KKT) global optimality theorem for the TPC subproblem. -/
theorem isOptimalTpc_of_kkt (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 ≤ lamDl l) (hlamUl : ∀ l k, 0 ≤ lamUl l k)
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l + (lamDl l : ℂ) • 1).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k + (lamUl l k : ℂ) • 1).PosDef)
    (hFeas : IsFeasiblePrecoder p (optPrecoderOfDual ch p φ U W lamDl lamUl))
    (hCsDl : ∀ l, lamDl l * ((∑ k : Fin (d.dlUsers l),
      Complex.re (optDlTpc ch p φ U W l k (lamDl l) *
        (optDlTpc ch p φ U W l k (lamDl l))ᴴ).trace) - p.bsPowerBudget) = 0)
    (hCsUl : ∀ l k, lamUl l k *
      (Complex.re ((optUlTpc ch φ U W l k (lamUl l k))ᴴ *
        optUlTpc ch φ U W l k (lamUl l k)).trace - p.userPowerBudget) = 0) :
    let Fstar := optPrecoderOfDual ch p φ U W lamDl lamUl
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W := by
  intro Fstar
  exact isOptimalTpc_of_lagrangian_le ch p Fstar φ U hW hlamDl hlamUl hFeas
    (fun l ↦ by simpa only [Fstar, optPrecoderOfDual_dlTpc] using hCsDl l)
    (fun l k ↦ by simpa only [Fstar, optPrecoderOfDual_ulTpc] using hCsUl l k)
    (fun F ↦ tpcLagrangian_opt_le ch p F φ U hW hDlPd hUlPd)

/-- KKT global optimality specialized to strictly positive dual multipliers $\lambda_l > 0$ and
$\lambda_{k_l^u} > 0$, where regularization guarantees strict positive-definiteness of the
quadratic matrices via `dlQuadMatrix_add_smul_posDef` and `ulQuadMatrix_add_smul_posDef` and active
power equality yields feasibility and complementary slackness. -/
theorem isOptimalTpc_of_kkt_of_pos (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 < lamDl l) (hlamUl : ∀ l k, 0 < lamUl l k)
    (hEqDl : ∀ l, (∑ k : Fin (d.dlUsers l),
      Complex.re (optDlTpc ch p φ U W l k (lamDl l) *
        (optDlTpc ch p φ U W l k (lamDl l))ᴴ).trace) = p.bsPowerBudget)
    (hEqUl : ∀ l k,
      Complex.re ((optUlTpc ch φ U W l k (lamUl l k))ᴴ *
        optUlTpc ch φ U W l k (lamUl l k)).trace = p.userPowerBudget) :
    let Fstar := optPrecoderOfDual ch p φ U W lamDl lamUl
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W := by
  refine isOptimalTpc_of_kkt ch p φ U hW
    (fun l ↦ (hlamDl l).le) (fun l k ↦ (hlamUl l k).le)
    (fun l ↦ dlQuadMatrix_add_smul_posDef ch hp φ U hW l (hlamDl l))
    (fun l k ↦ ulQuadMatrix_add_smul_posDef ch φ U hW l k (hlamUl l k))
    ((isFeasiblePrecoder_iff p _).mpr ⟨fun l k ↦ ?_, fun l ↦ ?_⟩)
    (fun l ↦ by rw [hEqDl l, sub_self, mul_zero])
    (fun l k ↦ by rw [hEqUl l k, sub_self, mul_zero])
  · rw [optPrecoderOfDual_ulTpc, Matrix.trace_mul_comm]
    exact (hEqUl l k).le
  · simp only [optPrecoderOfDual_dlTpc]
    exact (hEqDl l).le

/-- KKT global optimality whenever the quadratic TPC matrices $\mathbf{A}_l$ and
$\mathbf{A}_{k_l^u}$ are strictly positive definite, covering all nonnegative dual multipliers
$\lambda_l, \lambda_{k_l^u} \ge 0$ (including $\lambda = 0$ and mixed zero/positive duals). -/
theorem isOptimalTpc_of_kkt_of_posDef (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef)
    {lamDl : Fin d.numCells → ℝ} {lamUl : ∀ l, Fin (d.ulUsers l) → ℝ}
    (hlamDl : ∀ l, 0 ≤ lamDl l) (hlamUl : ∀ l k, 0 ≤ lamUl l k)
    (hFeas : IsFeasiblePrecoder p (optPrecoderOfDual ch p φ U W lamDl lamUl))
    (hCsDl : ∀ l, lamDl l * ((∑ k : Fin (d.dlUsers l),
      Complex.re (optDlTpc ch p φ U W l k (lamDl l) *
        (optDlTpc ch p φ U W l k (lamDl l))ᴴ).trace) - p.bsPowerBudget) = 0)
    (hCsUl : ∀ l k, lamUl l k *
      (Complex.re ((optUlTpc ch φ U W l k (lamUl l k))ᴴ *
        optUlTpc ch φ U W l k (lamUl l k)).trace - p.userPowerBudget) = 0) :
    let Fstar := optPrecoderOfDual ch p φ U W lamDl lamUl
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W :=
  isOptimalTpc_of_kkt ch p φ U hW hlamDl hlamUl
    (fun l ↦ dlQuadMatrix_add_smul_posDef_of_posDef ch p φ U W l (hDlPd l) (hlamDl l))
    (fun l k ↦ ulQuadMatrix_add_smul_posDef_of_posDef ch φ U W l k (hUlPd l k) (hlamUl l k))
    hFeas hCsDl hCsUl

/-- Unconstrained global minimization of `tpcSubproblemObj` at the zero-dual precoder
`optPrecoderOfDual ch p φ U W 0 0` whenever all quadratic TPC matrices are positive definite. -/
theorem tpcSubproblemObj_unconstrained_opt_le (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef) :
    tpcSubproblemObj ch p (optPrecoderOfDual ch p φ U W 0 0) φ U W ≤
      tpcSubproblemObj ch p F φ U W := by
  have hL := tpcLagrangian_opt_le ch p F φ U hW (lamDl := 0) (lamUl := 0)
    (fun l ↦ by simpa using hDlPd l) (fun l k ↦ by simpa using hUlPd l k)
  simpa [tpcLagrangian_def] using hL

/-- Global optimality when all quadratic TPC matrices are positive definite and the unconstrained
zero-dual minimizer `optPrecoderOfDual ch p φ U W 0 0` satisfies the transmit power constraints. -/
theorem isOptimalTpc_of_unconstrained_opt (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef)
    (hFeas : IsFeasiblePrecoder p (optPrecoderOfDual ch p φ U W 0 0)) :
    let Fstar := optPrecoderOfDual ch p φ U W 0 0
    IsOptimalTpc ch p Fstar φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤ wmmseObjective ch p Fstar φ U W := by
  intro Fstar
  have hopt : IsOptimalTpc ch p Fstar φ U W :=
    (isOptimalTpc_iff _ _ _ _ _ _).mpr ⟨hFeas, fun F _ ↦
      tpcSubproblemObj_unconstrained_opt_le ch p F φ U hW hDlPd hUlPd⟩
  exact ⟨hopt, ((isOptimalTpc_iff_wmmse_max ch p Fstar φ U hW).mp hopt).2⟩

end TpcLagrangianAndKkt

end Papers.arxiv_2305_01341
