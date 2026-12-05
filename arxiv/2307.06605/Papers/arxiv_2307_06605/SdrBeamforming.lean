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
public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Semidefinite Relaxation and Rank Recovery for Transmit Beamforming

Formalization of Section III-B.1 ("SDR rank equivalence and beamforming recovery",
`bare_jrnl.tex:683-705, 754-757`) of Zhang et al., *Intelligent Omni Surfaces assisted Integrated
Multi Target Sensing and Multi User MIMO Communications* (`arXiv:2307.06605v1`), under standard Lean
axioms.

## Main declarations

* `rank_toSdr_commCov_le`, `rank_toSdr_sensingCov_le`: rank bounds on lifted SDR covariance
  matrices `W.toSdr.commCov` and `W.toSdr.sensingCov`.
* `exists_factor_of_posSemidef_rank_le`, `exists_vec_of_posSemidef_rank_le_one`,
  `exists_thin_spectral_factor`: spectral square-root, outer-product, and thin spectral
  factorizations for PSD matrices (Eq. 755).
* `splitFactor`, `splitFactor_mul_conjTranspose_self`, `exists_split_factor_eq`,
  `exists_split_factor_of_posSemidef`: explicit column amplitude-splitting factorization
  preserving Gram outer products (Eq. 757).
* `exists_txBeamformer_of_sdr_rank`: exact lifting of rank-feasible SDR beamformers.
* `ProblemP2Feasible`, `ProblemP21Feasible`, `ProblemP2Feasible_iff_toSdr`,
  `problemP21Feasible_of_rank_eq_one`, `exists_txBeamformer_of_problemP21Feasible`: feasibility
  predicates for Problems (P2) and (P2.1) and exact rank-recovery equivalence.
-/

public section

namespace Papers.arxiv_2307_06605

noncomputable section

open scoped ComplexOrder Matrix

/-- Each SDR communication covariance `W.toSdr.commCov k = W_k W_kᴴ` has rank at most `D_k`
(Eq. 703). -/
theorem rank_toSdr_commCov_le {net : IsacNetwork} (W : TxBeamformer net)
    (k : Fin net.numUsers) : (W.toSdr.commCov k).rank ≤ net.streams k := by
  rw [TxBeamformer.toSdr_commCov]
  exact (Matrix.rank_mul_le_left (W.comm k) (W.comm k)ᴴ).trans (Matrix.rank_le_width (W.comm k))

/-- Each SDR sensing covariance `W.toSdr.sensingCov t = m_t m_tᴴ` has rank at most `1`
(Eq. 704). -/
theorem rank_toSdr_sensingCov_le {net : IsacNetwork} (W : TxBeamformer net)
    (t : Fin net.numTx) : (W.toSdr.sensingCov t).rank ≤ 1 := by
  rw [TxBeamformer.toSdr_sensingCov]
  exact Matrix.rank_vecMulVec_le (W.sensing t) (star (W.sensing t))

/-- Every positive semidefinite `n × n` complex matrix `M` of rank at most `D` admits a factor
`F ∈ ℂ^{n × D}` with `F * Fᴴ = M` (spectral square-root factorization). -/
theorem exists_factor_of_posSemidef_rank_le {n D : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hrank : M.rank ≤ D) :
    ∃ F : Matrix (Fin n) (Fin D) ℂ, F * Fᴴ = M := by
  let hH := hM.isHermitian
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let F : Matrix (Fin n) (Fin D) ℂ := Matrix.of fun a j ↦
    if hj : (j : ℕ) < n then
      U a (e ⟨j.1, by rw [Fintype.card_fin]; exact hj⟩) *
        (Real.sqrt (hH.eigenvalues₀ ⟨j.1, by rw [Fintype.card_fin]; exact hj⟩) : ℂ)
    else 0
  refine ⟨F, ?_⟩
  have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    have hs := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  ext a b
  rw [Matrix.mul_apply]
  let G : ℕ → ℂ := fun m ↦
    if hm : m < n then
      U a (e ⟨m, by rw [Fintype.card_fin]; exact hm⟩) *
        (hH.eigenvalues₀ ⟨m, by rw [Fintype.card_fin]; exact hm⟩ : ℂ) *
        star (U b (e ⟨m, by rw [Fintype.card_fin]; exact hm⟩))
    else 0
  have hterm : ∀ j : Fin D, F a j * (Fᴴ) j b = G j.1 := fun j ↦ by
    by_cases hj : (j : ℕ) < n
    · have hnn := hM.eigenvalues₀_nonneg ⟨j.1, by rw [Fintype.card_fin]; exact hj⟩
      simp only [F, Matrix.conjTranspose_apply, Matrix.of_apply, hj, ↓reduceDIte, star_mul,
        Complex.star_def, Complex.conj_ofReal, G]
      calc U a (e ⟨j.1, _⟩) * (Real.sqrt (hH.eigenvalues₀ ⟨j.1, _⟩) : ℂ) *
            ((Real.sqrt (hH.eigenvalues₀ ⟨j.1, _⟩) : ℂ) * (starRingEnd ℂ) (U b (e ⟨j.1, _⟩)))
          = U a (e ⟨j.1, _⟩) * ((Real.sqrt (hH.eigenvalues₀ ⟨j.1, _⟩) *
              Real.sqrt (hH.eigenvalues₀ ⟨j.1, _⟩) : ℝ) : ℂ) *
              (starRingEnd ℂ) (U b (e ⟨j.1, _⟩)) := by push_cast; ring
        _ = U a (e ⟨j.1, _⟩) * (hH.eigenvalues₀ ⟨j.1, _⟩ : ℂ) *
              (starRingEnd ℂ) (U b (e ⟨j.1, _⟩)) := by rw [Real.mul_self_sqrt hnn]
    · simp [F, hj, G]
  have hLHS : (∑ j : Fin D, F a j * (Fᴴ) j b) = ∑ m ∈ Finset.range (min D n), G m := by
    simp_rw [hterm, Fin.sum_univ_eq_sum_range G D]
    exact (Finset.sum_subset (Finset.range_mono (min_le_left D n)) fun m hm hnot ↦ by
      simp only [Finset.mem_range, not_lt] at hm hnot
      have hn : ¬ m < n := fun h ↦ by
        have := min_le_right D n
        have hlt : m < min D n := lt_min (by omega) h
        exact absurd hlt (not_lt.mpr hnot)
      simp [G, hn]).symm
  have hRHS : ∑ m ∈ Finset.range (min D n), G m =
      ∑ i : Fin n, U a i * (hH.eigenvalues i : ℂ) * star (U b i) := by
    have hsub : ∑ m ∈ Finset.range (min D n), G m = ∑ m ∈ Finset.range n, G m :=
      Finset.sum_subset (Finset.range_mono (min_le_right D n)) fun m hm hnot ↦ by
        simp only [Finset.mem_range, not_lt, min_le_iff] at hm hnot
        have hD : D ≤ m := by rcases hnot with h1 | h2 <;> [exact h1; omega]
        have hz := hM.eigenvalues₀_eq_zero_of_rank_le hrank
          ⟨m, by rw [Fintype.card_fin]; exact hm⟩ hD
        simp [G, hm, hz]
    rw [hsub]
    conv_lhs => rw [show n = Fintype.card (Fin n) from (Fintype.card_fin n).symm,
      ← Fin.sum_univ_eq_sum_range G (Fintype.card (Fin n))]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) < n := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin n)
    simp only [G, hk, ↓reduceDIte, Fin.eta]
    dsimp only [e]
    rw [hH.eigenvalues_apply_equivOfCardEq k]
  rw [hLHS, hRHS]
  conv_rhs => rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : (RCLike.ofReal (hH.eigenvalues i) : ℂ) = (hH.eigenvalues i : ℂ) := by simp
  rw [hcoe]

/-- Rank-at-most-one outer-product factorization: every positive semidefinite `n × n` complex
matrix `M` with `M.rank ≤ 1` equals `Matrix.vecMulVec v (star v)` for some `v : Fin n → ℂ`. -/
theorem exists_vec_of_posSemidef_rank_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hrank : M.rank ≤ 1) :
    ∃ v : Fin n → ℂ, Matrix.vecMulVec v (star v) = M := by
  obtain ⟨F, hF⟩ := exists_factor_of_posSemidef_rank_le hM hrank
  refine ⟨fun a ↦ F a 0, ?_⟩
  ext a b
  rw [← hF, Matrix.mul_apply, Fin.sum_univ_one, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.conjTranspose_apply]

/-- Explicit column-splitting matrix `splitFactor D F hr ∈ ℂ^{n × D}` keeping the first `r - 1`
columns of `F ∈ ℂ^{n × r}` and splitting the `r`-th column equally in amplitude across the
remaining `D - r + 1` columns (Eq. 757). -/
def splitFactor {n r : ℕ} (D : ℕ) (F : Matrix (Fin n) (Fin r) ℂ) (hr : 0 < r) :
    Matrix (Fin n) (Fin D) ℂ :=
  Matrix.of fun (a : Fin n) (j : Fin D) ↦
    if hj : (j : ℕ) < r - 1 then F a ⟨j.1, by omega⟩
    else ((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * F a ⟨r - 1, by omega⟩

theorem splitFactor_def {n r : ℕ} (D : ℕ) (F : Matrix (Fin n) (Fin r) ℂ) (hr : 0 < r) :
    splitFactor D F hr = Matrix.of fun (a : Fin n) (j : Fin D) ↦
      if hj : (j : ℕ) < r - 1 then F a ⟨j.1, by omega⟩
      else ((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * F a ⟨r - 1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem splitFactor_apply {n r : ℕ} (D : ℕ) (F : Matrix (Fin n) (Fin r) ℂ) (hr : 0 < r)
    (a : Fin n) (j : Fin D) :
    splitFactor D F hr a j =
      if hj : (j : ℕ) < r - 1 then F a ⟨j.1, by omega⟩
      else ((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * F a ⟨r - 1, by omega⟩ := by
  rfl

/-- Column amplitude splitting preserves the Gram outer product:
`(splitFactor D F hr) * (splitFactor D F hr)ᴴ = F * Fᴴ`. -/
theorem splitFactor_mul_conjTranspose_self {n r D : ℕ} (F : Matrix (Fin n) (Fin r) ℂ)
    (hr : 0 < r) (hD : r ≤ D) :
    splitFactor D F hr * (splitFactor D F hr)ᴴ = F * Fᴴ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let tD : ℕ → ℂ := fun m ↦
    if hm : m < D then splitFactor D F hr a ⟨m, hm⟩ * (splitFactor D F hr)ᴴ ⟨m, hm⟩ b else 0
  let tR : ℕ → ℂ := fun m ↦ if hm : m < r then F a ⟨m, hm⟩ * Fᴴ ⟨m, hm⟩ b else 0
  have hL : (∑ j : Fin D, splitFactor D F hr a j * (splitFactor D F hr)ᴴ j b) =
      ∑ m ∈ Finset.range D, tD m := by
    rw [← Fin.sum_univ_eq_sum_range tD D]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [tD, j.isLt]
  have hR : (∑ i : Fin r, F a i * Fᴴ i b) = ∑ m ∈ Finset.range r, tR m := by
    rw [← Fin.sum_univ_eq_sum_range tR r]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [tR, i.isLt]
  rw [hL, hR]
  conv_lhs => rw [show D = (r - 1) + (D - r + 1) by omega, Finset.sum_range_add]
  conv_rhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ]
  have hhead : ∑ m ∈ Finset.range (r - 1), tD m = ∑ m ∈ Finset.range (r - 1), tR m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_range] at hm
    simp [tD, tR, show m < D by omega, show m < r by omega, hm, Matrix.conjTranspose_apply]
  have htail_eq : ∀ k ∈ Finset.range (D - r + 1),
      tD ((r - 1) + k) = ((1 / ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * tR (r - 1) := fun k hk ↦ by
    simp only [Finset.mem_range] at hk
    have hm_pos : (0 : ℝ) < ((D - r + 1 : ℕ) : ℝ) := by positivity
    simp only [tD, tR, show (r - 1) + k < D by omega, show r - 1 < r by omega, ↓reduceDIte,
      splitFactor_apply, Matrix.conjTranspose_apply, show ¬ (r - 1) + k < r - 1 by omega,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    calc ((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) * F a ⟨r - 1, by omega⟩ *
          (((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            (starRingEnd ℂ) (F b ⟨r - 1, by omega⟩))
        = (((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((1 / Real.sqrt ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          (F a ⟨r - 1, by omega⟩ * (starRingEnd ℂ) (F b ⟨r - 1, by omega⟩)) := by ring
      _ = ((1 / ((D - r + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (F a ⟨r - 1, by omega⟩ * (starRingEnd ℂ) (F b ⟨r - 1, by omega⟩)) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hm_pos.le, one_div]
  have htail : ∑ k ∈ Finset.range (D - r + 1), tD ((r - 1) + k) = tR (r - 1) := by
    rw [Finset.sum_congr rfl htail_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Complex.ofReal_one, one_mul]
  rw [hhead, htail]

/-- Explicit amplitude-splitting recovery (Eq. 757): any rank-`r` factorization `F * Fᴴ = M` with
`0 < r ≤ D` expands to a `D`-column factor `F' * F'ᴴ = M`. -/
theorem exists_split_factor_eq {n r D : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (F : Matrix (Fin n) (Fin r) ℂ) (hr : 0 < r) (hD : r ≤ D) (hF : F * Fᴴ = M) :
    ∃ F' : Matrix (Fin n) (Fin D) ℂ, F' * F'ᴴ = M :=
  ⟨splitFactor D F hr, (splitFactor_mul_conjTranspose_self F hr hD).trans hF⟩

/-- Thin spectral factorization (Eq. 755, `bare_jrnl.tex:754-757`): for any positive semidefinite
`M : Matrix (Fin n) (Fin n) ℂ` with `r := M.rank`, there exist a semi-unitary column matrix
`U : Matrix (Fin n) (Fin r) ℂ` (`Uᴴ * U = 1`) and strictly positive eigenvalues `d : Fin r → ℝ`
such that `U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ = M`. -/
theorem exists_thin_spectral_factor {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    let r := M.rank
    ∃ (U : Matrix (Fin n) (Fin r) ℂ) (d : Fin r → ℝ),
      (∀ i, 0 < d i) ∧ Uᴴ * U = 1 ∧ U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ = M := by
  classical
  let r := M.rank
  have hr_le : r ≤ n := by simpa [r] using Matrix.rank_le_width M
  let hH := hM.isHermitian
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let Ufull : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin r) ℂ :=
    Matrix.of fun a i ↦ Ufull a (e ⟨i.1,
      by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩)
  let d : Fin r → ℝ :=
    fun i ↦ hH.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩
  refine ⟨U, d, ?_, ?_, ?_⟩
  · intro i
    have hnn : 0 ≤ d i :=
      hM.eigenvalues₀_nonneg ⟨i.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    have hvanish : ∀ k : Fin (Fintype.card (Fin n)), i.1 ≤ (k : ℕ) → hH.eigenvalues₀ k = 0 := by
      intro k hk
      have hle : hH.eigenvalues₀ k ≤
        hH.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩ :=
        hH.eigenvalues₀_antitone hk
      have hnnk : 0 ≤ hH.eigenvalues₀ k := hM.eigenvalues₀_nonneg k
      have hd0 : hH.eigenvalues₀ ⟨i.1,
        by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩ = 0 := hzero
      linarith
    have hrank_le : M.rank ≤ i.1 :=
      (hM.rank_le_iff_eigenvalues₀_eq_zero i.1).mpr hvanish
    exact absurd hrank_le (not_le.mpr i.isLt)
  · have hUU : Ufullᴴ * Ufull = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    ext i j
    have hij := congrFun (congrFun hUU (e ⟨i.1,
      by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩))
      (e ⟨j.1, by rw [Fintype.card_fin]; exact lt_of_lt_of_le j.isLt hr_le⟩)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq, Fin.ext_iff] at hij ⊢
    convert hij using 2 with a
    simp [U]
  · have hspec : M = Ufull * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Ufullᴴ := by
      have hs := hH.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    ext a b
    have hRHS : (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) a b =
        ∑ i : Fin r, Ufull a (e ⟨i.1,
          by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩) *
          (d i : ℂ) * star (Ufull b (e ⟨i.1,
            by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩)) := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, U, Matrix.of_apply]
    have hLHS : M a b = ∑ k : Fin (Fintype.card (Fin n)),
        Ufull a (e k) * (hH.eigenvalues₀ k : ℂ) * star (Ufull b (e k)) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [e]
      rw [hH.eigenvalues_apply_equivOfCardEq k]
      simp
    rw [hRHS, hLHS]
    let G : ℕ → ℂ := fun m ↦
      if hm : m < n then
        Ufull a (e ⟨m, by rw [Fintype.card_fin]; exact hm⟩) *
          (hH.eigenvalues₀ ⟨m, by rw [Fintype.card_fin]; exact hm⟩ : ℂ) *
          star (Ufull b (e ⟨m, by rw [Fintype.card_fin]; exact hm⟩))
      else 0
    have hL' : (∑ i : Fin r, Ufull a (e ⟨i.1,
      by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩) *
          (d i : ℂ) * star (Ufull b (e ⟨i.1,
            by rw [Fintype.card_fin]; exact lt_of_lt_of_le i.isLt hr_le⟩))) =
        ∑ m ∈ Finset.range r, G m := by
      rw [← Fin.sum_univ_eq_sum_range G r]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt hr_le
      simp only [G, hi, ↓reduceDIte, d]
    have hR' : (∑ k : Fin (Fintype.card (Fin n)),
          Ufull a (e k) * (hH.eigenvalues₀ k : ℂ) * star (Ufull b (e k))) =
        ∑ m ∈ Finset.range n, G m := by
      conv_rhs =>
        rw [show n = Fintype.card (Fin n) from (Fintype.card_fin n).symm,
          ← Fin.sum_univ_eq_sum_range G (Fintype.card (Fin n))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (k : ℕ) < n := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin n)
      simp only [G, hk, ↓reduceDIte, Fin.eta]
    rw [hL', hR']
    exact Finset.sum_subset (Finset.range_mono hr_le) fun m hm hnot ↦ by
      simp only [Finset.mem_range, not_lt] at hm hnot
      have hz := hM.eigenvalues₀_eq_zero_of_rank_le (le_refl r)
        ⟨m, by rw [Fintype.card_fin]; exact hm⟩ hnot
      simp [G, hm, hz]

/-- Column-splitting beamforming recovery from thin spectral factorization (Eq. 757 via Eq. 755):
for `M.PosSemidef` with `0 < M.rank` and `M.rank ≤ D`, taking the square-root thin factor
`F := U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))` yields
`splitFactor D F hr * (splitFactor D F hr)ᴴ = M`. -/
theorem exists_split_factor_of_posSemidef {n D : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hr : 0 < M.rank) (hD : M.rank ≤ D) :
    ∃ (U : Matrix (Fin n) (Fin M.rank) ℂ) (d : Fin M.rank → ℝ),
      (∀ i, 0 < d i) ∧ Uᴴ * U = 1 ∧
      let F := U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))
      splitFactor D F hr * (splitFactor D F hr)ᴴ = M := by
  obtain ⟨U, d, hd_pos, hU, hspec⟩ := exists_thin_spectral_factor hM
  refine ⟨U, d, hd_pos, hU, ?_⟩
  dsimp only
  rw [splitFactor_mul_conjTranspose_self _ hr hD]
  have hF : (U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))) *
      (U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)))ᴴ = M := by
    have hdiag_herm : (Matrix.diagonal (fun i : Fin M.rank ↦ (Real.sqrt (d i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hdiag_sq : Matrix.diagonal (fun i : Fin M.rank ↦ (Real.sqrt (d i) : ℂ)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) =
        Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd_pos i).le]
    calc (U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)))ᴴ
        = U * Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
            ((Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)))ᴴ * Uᴴ) := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ)) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (d i) : ℂ))) * Uᴴ := by
          rw [hdiag_herm]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by rw [hdiag_sq]
      _ = M := hspec
  exact hF

/-- SDR rank recovery: every SDR beamformer `W` satisfying `rank(W̃_k) ≤ D_k` and `rank(M̃_t) ≤ 1`
lifts to an exact active beamformer `W0 : TxBeamformer net` with `W0.toSdr = W`. -/
theorem exists_txBeamformer_of_sdr_rank {net : IsacNetwork} (W : SdrTxBeamformer net)
    (hcomm : ∀ k : Fin net.numUsers, (W.commCov k).rank ≤ net.streams k)
    (hsens : ∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1) :
    ∃ W0 : TxBeamformer net, W0.toSdr = W := by
  classical
  choose wk hwk using fun k ↦ exists_factor_of_posSemidef_rank_le (W.commCov_psd k) (hcomm k)
  choose mt hmt using fun t ↦ exists_vec_of_posSemidef_rank_le_one (W.sensingCov_psd t) (hsens t)
  refine ⟨⟨wk, mt⟩, SdrTxBeamformer.ext (funext fun k ↦ ?_) (funext fun t ↦ ?_)⟩
  · rw [TxBeamformer.toSdr_commCov]; exact hwk k
  · rw [TxBeamformer.toSdr_sensingCov]; exact hmt t

/-- Feasibility predicate for Problem (P2) in active variables `(W_k, m_t)` (Eqs. 690-691). -/
def ProblemP2Feasible (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) : Prop :=
  txPowerMat W ≤ net.maxPower ∧
    ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k

theorem ProblemP2Feasible_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) :
    ProblemP2Feasible net ios W = (txPowerMat W ≤ net.maxPower ∧
      ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k) := by rfl

@[simp, grind =]
theorem ProblemP2Feasible_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) :
    ProblemP2Feasible net ios W ↔ txPowerMat W ≤ net.maxPower ∧
      ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRate net ios W k := by rfl

/-- Feasibility predicate for rank-constrained SDR Problem (P2.1) (Eqs. 700-704). -/
def ProblemP21Feasible (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) : Prop :=
  Complex.re W.totalCov.trace ≤ net.maxPower ∧
    (∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRateSdr net ios W k) ∧
    (∀ k : Fin net.numUsers, (W.commCov k).rank ≤ net.streams k) ∧
    (∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1)

theorem ProblemP21Feasible_def (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) :
    ProblemP21Feasible net ios W = (Complex.re W.totalCov.trace ≤ net.maxPower ∧
      (∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRateSdr net ios W k) ∧
      (∀ k : Fin net.numUsers, (W.commCov k).rank ≤ net.streams k) ∧
      (∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1)) := by rfl

@[simp, grind =]
theorem ProblemP21Feasible_iff (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) :
    ProblemP21Feasible net ios W ↔ Complex.re W.totalCov.trace ≤ net.maxPower ∧
      (∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRateSdr net ios W k) ∧
      (∀ k : Fin net.numUsers, (W.commCov k).rank ≤ net.streams k) ∧
      (∀ t : Fin net.numTx, (W.sensingCov t).rank ≤ 1) := by rfl

/-- Equivalence between Problem (P2) feasibility of `W` and Problem (P2.1) feasibility of
`W.toSdr`. -/
theorem ProblemP2Feasible_iff_toSdr (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : TxBeamformer net) :
    ProblemP2Feasible net ios W ↔ ProblemP21Feasible net ios W.toSdr := by
  simp only [ProblemP2Feasible_iff, ProblemP21Feasible_iff, txPowerMat_def,
    achievableRate_eq_achievableRateSdr]
  exact ⟨fun ⟨hp, hr⟩ ↦ ⟨hp, hr, rank_toSdr_commCov_le W, rank_toSdr_sensingCov_le W⟩,
    fun ⟨hp, hr, _, _⟩ ↦ ⟨hp, hr⟩⟩

/-- Problem (P2.1) feasibility from exact rank-1 sensing covariances `rank(M̃_t) = 1`
(Eq. 704). -/
theorem problemP21Feasible_of_rank_eq_one (net : IsacNetwork) (ios : IosAllocation net.numIos)
    (W : SdrTxBeamformer net) (hp : Complex.re W.totalCov.trace ≤ net.maxPower)
    (hrate : ∀ k : Fin net.numUsers, net.rateThreshold ≤ achievableRateSdr net ios W k)
    (hcomm : ∀ k : Fin net.numUsers, (W.commCov k).rank ≤ net.streams k)
    (hsens : ∀ t : Fin net.numTx, (W.sensingCov t).rank = 1) :
    ProblemP21Feasible net ios W :=
  (ProblemP21Feasible_iff net ios W).mpr ⟨hp, hrate, hcomm, fun t ↦ (hsens t).le⟩

/-- Exact objective and feasibility recovery from Problem (P2.1) to Problem (P2). -/
theorem exists_txBeamformer_of_problemP21Feasible (net : IsacNetwork)
    (ios : IosAllocation net.numIos) (W : SdrTxBeamformer net)
    (g : Fin net.numTargets → (Fin net.numRx → ℂ)) (hW : ProblemP21Feasible net ios W) :
    ∃ W0 : TxBeamformer net, ProblemP2Feasible net ios W0 ∧ W0.toSdr = W ∧
      minTargetSINR net ios W0 g = minTargetSINRSdr net ios W g := by
  obtain ⟨_, _, hcomm, hsens⟩ := (ProblemP21Feasible_iff net ios W).mp hW
  obtain ⟨W0, hto⟩ := exists_txBeamformer_of_sdr_rank W hcomm hsens
  refine ⟨W0, (ProblemP2Feasible_iff_toSdr net ios W0).mpr (hto ▸ hW), hto, ?_⟩
  rw [minTargetSINR_eq_sdr, hto]

end

end Papers.arxiv_2307_06605
