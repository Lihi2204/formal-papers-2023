module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Akihiro Narimatsu, "A Spectral
   Analysis of The Correlated Random Walk", arXiv:2310.20220, https://arxiv.org/abs/2310.20220.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20220.SpectralMain
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization Counterexamples

This module provides (`arXiv:2310.20220v1`):
1. Concrete spatially inhomogeneous `CRWPath` instances in both the `ν_2 > 0` (`nonHomogPosNu2Path`
   on `P_3`) and `ν_2 < 0` (`nonHomogNegNu2Path` on `P_2`) regimes, proving that all hypotheses
   of `Theorem 4.4` (`IsIsospectralCoin` and `SatisfiesDiscBounds`) are jointly satisfiable on
   genuine non-homogeneous correlated random walks.
2. Compiling counterexamples on genuine carriers for the source discrepancies documented in
   `README.md#formalization-notes`:
   - `reducibleBoundary_two_stationary_dists`: a 2-vertex walk with `p_{0,L} = 1, p_{0,R} = 1/2,
     p_{1,L} = 1/2, p_{1,R} = 0` satisfying `0 ≤ p_{x,J} ≤ 1` and `0 < |p_{x,L} - p_{x,R}| < 1`
     (`main.tex` line 97) where `U` has two distinct stationary probability distributions (`|0, L⟩`
     and `|1, R⟩`), refuting simplicity of eigenvalue `1` (`main.tex` line 494) and
     initial-state independence of the limiting distribution (`Corollary 4.5`, `main.tex` lines
     535–541).
   - `inner_leftEig2_evolOp_rightEig2_ne_pos`: explicit disproof of the `+ν_{2,0} (B)_{0,0}` sign
     printed in `main.tex` line 157.
   - `modeVecA_modeVecB_linearIndependent_zero`: explicit counterexample showing `a_0` and `b_0`
     are linearly independent even though `λ_n = -1` (the index typo in `Lemma 4.2`, `main.tex`
     line 233).

## Main declarations

- `Papers.arxiv_2310_20220.nonHomogPosNu2Path`, `nonHomogPosNu2Path_joint_hypotheses`:
  Spatially inhomogeneous `3`-vertex CRW with `ν_2 = 1/4 > 0`.
- `Papers.arxiv_2310_20220.nonHomogNegNu2Path`, `nonHomogNegNu2Path_joint_hypotheses`:
  Spatially inhomogeneous `2`-vertex CRW with `ν_2 = -1/10 < 0` satisfying `Assumption 4.3`.
- `Papers.arxiv_2310_20220.reducibleBoundary_two_stationary_dists`: Counterexample to
  irreducibility and unique limit distribution when boundary absorption `p_{x,L} = 1` or
  `p_{x,R} = 0` is permitted.
- `Papers.arxiv_2310_20220.inner_leftEig2_evolOp_rightEig2_ne_pos`: Counterexample to the
  un-negated sign in `main.tex` line 157.

## Source correspondence

Corresponds to `main.tex` lines 97, 155–158, 232–234, 439–441,
494, and 535–541; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_20220

noncomputable section

/-! ### 1. Spatially Inhomogeneous Intended-Domain Witnesses -/

/-- Spatially inhomogeneous correlated random walk on `P_3` (`n = 2`) with
`(p_{0,L}, p_{0,R}) = (1/2, 1/4)`, `(p_{1,L}, p_{1,R}) = (3/4, 1/2)`, and
`(p_{2,L}, p_{2,R}) = (1/2, 1/4)`, so `ν_2 = 1/4 > 0` at every vertex. -/
def nonHomogPosNu2Path : CRWPath 2 where
  hn := by norm_num
  pL := ![1 / 2, 3 / 4, 1 / 2]
  pR := ![1 / 4, 1 / 2, 1 / 4]
  pL_nonneg x := by fin_cases x <;> norm_num
  pL_lt_one x := by fin_cases x <;> norm_num
  pR_pos x := by fin_cases x <;> norm_num
  pR_le_one x := by fin_cases x <;> norm_num
  abs_diff_pos x := by fin_cases x <;> norm_num
  abs_diff_lt_one x := by fin_cases x <;> norm_num

/-- Definitional values of `nonHomogPosNu2Path.pL` and `nonHomogPosNu2Path.pR`. -/
theorem nonHomogPosNu2Path_def :
    nonHomogPosNu2Path.pL = ![1 / 2, 3 / 4, 1 / 2] ∧
      nonHomogPosNu2Path.pR = ![1 / 4, 1 / 2, 1 / 4] :=
  ⟨rfl, rfl⟩

theorem nonHomogPosNu2Path_joint_hypotheses :
    nonHomogPosNu2Path.IsIsospectralCoin ∧
      nonHomogPosNu2Path.SatisfiesDiscBounds ∧
      nonHomogPosNu2Path.pL 0 ≠ nonHomogPosNu2Path.pL 1 := by
  rw [CRWPath.isIsospectralCoin_def, CRWPath.satisfiesDiscBounds_def]
  refine ⟨fun x ↦ ?_, Or.inl ?_, ?_⟩
  · fin_cases x
    · simp [nonHomogPosNu2Path, CRWPath.nu2_def]
    · simp [nonHomogPosNu2Path, CRWPath.nu2_def]; norm_num
    · simp [nonHomogPosNu2Path, CRWPath.nu2_def]
  · simp [nonHomogPosNu2Path, CRWPath.nu2Const_def, CRWPath.nu2_def]; norm_num
  · simp [nonHomogPosNu2Path]; norm_num

/-- Spatially inhomogeneous correlated random walk on `P_2` (`n = 1`) with
`(p_{0,L}, p_{0,R}) = (1/10, 2/10)` and `(p_{1,L}, p_{1,R}) = (8/10, 9/10)`, so
`ν_2 = -1/10 < 0` at every vertex and `λ_0 = -7/11`, `λ_1 = -1` both satisfy
`√(-4 ν_2) / (1 - ν_2) = 2 √10 / 11 < |λ_m| ≤ 1` (`Assumption 4.3`). -/
def nonHomogNegNu2Path : CRWPath 1 where
  hn := le_rfl
  pL := ![1 / 10, 8 / 10]
  pR := ![2 / 10, 9 / 10]
  pL_nonneg x := by fin_cases x <;> norm_num
  pL_lt_one x := by fin_cases x <;> norm_num
  pR_pos x := by fin_cases x <;> norm_num
  pR_le_one x := by fin_cases x <;> norm_num
  abs_diff_pos x := by fin_cases x <;> norm_num
  abs_diff_lt_one x := by fin_cases x <;> norm_num

/-- Definitional values of `nonHomogNegNu2Path.pL` and `nonHomogNegNu2Path.pR`. -/
theorem nonHomogNegNu2Path_def :
    nonHomogNegNu2Path.pL = ![1 / 10, 8 / 10] ∧
      nonHomogNegNu2Path.pR = ![2 / 10, 9 / 10] :=
  ⟨rfl, rfl⟩

private lemma exists_jacobiEigVal_of_hasEigenvalue_fin2 (w : CRWPath 1) (μ : ℝ)
    (v : Fin 2 → ℝ) (hv0 : v ≠ 0) (hv : w.jacobiMat *ᵥ v = μ • v) :
    ∃ m : Fin 2, w.jacobiEigVal m = μ := by
  by_contra hnone
  push Not at hnone
  have hv0' : w.jacobiEigVec 0 ≠ 0 := by
    intro h0; have h1 := w.sum_sq_jacobiEigVec 0; simp [h0] at h1
  have hv1' : w.jacobiEigVec 1 ≠ 0 := by
    intro h0; have h1 := w.sum_sq_jacobiEigVec 1; simp [h0] at h1
  let vecs : Fin 3 → (Fin 2 → ℝ) := ![v, w.jacobiEigVec 0, w.jacobiEigVec 1]
  let vals : Fin 3 → ℝ := ![μ, w.jacobiEigVal 0, w.jacobiEigVal 1]
  have hmul : ∀ i : Fin 3, w.jacobiMat *ᵥ vecs i = vals i • vecs i := by
    intro i; fin_cases i
    · exact hv
    · exact w.jacobiMat_mulVec_jacobiEigVec 0
    · exact w.jacobiMat_mulVec_jacobiEigVec 1
  have hinj : Function.Injective vals := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [vals] at hij
    · rfl
    · exact absurd hij.symm (hnone 0)
    · exact absurd hij.symm (hnone 1)
    · exact absurd hij (hnone 0)
    · rfl
    · exact absurd (w.jacobiEigVal_injective hij) (by decide)
    · exact absurd hij (hnone 1)
    · exact absurd (w.jacobiEigVal_injective hij) (by decide)
    · rfl
  have hne0 : ∀ i : Fin 3, vecs i ≠ 0 := by
    intro i; fin_cases i <;> simp [vecs, hv0, hv0', hv1']
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' w.jacobiMat
    let annih (l : List (Fin 3)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      l.foldr (fun i acc ↦ (f - vals i • LinearMap.id).comp acc) LinearMap.id
    have hf_sub : ∀ (c : ℝ) (idx : Fin 3),
        (f - c • LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (vecs idx) =
          (vals idx - c) • vecs idx := fun c idx ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, f,
        Matrix.toLin'_apply, hmul idx, sub_smul]
    have hannih : ∀ (l : List (Fin 3)) (idx : Fin 3),
        annih l (vecs idx) = (l.map fun i ↦ vals idx - vals i).prod • vecs idx := by
      intro l; induction l with
      | nil => intro idx; simp [annih]
      | cons i t ih =>
        intro idx; dsimp only [annih, List.foldr_cons]
        rw [LinearMap.comp_apply, ih, map_smul, hf_sub, smul_smul, List.map_cons,
          List.prod_cons, mul_comm]
    let l : List (Fin 3) := (Finset.univ.erase i₀).toList
    have h0 : annih l (∑ idx : Fin 3, g idx • vecs idx) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h0
    simp_rw [map_smul, hannih, smul_smul] at h0
    rw [Finset.sum_eq_single i₀] at h0
    · rcases smul_eq_zero.mp h0 with hscal | hvec
      · refine (mul_eq_zero.mp hscal).resolve_right (List.prod_ne_zero fun hmem0 ↦ ?_)
        obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_map.mp hmem0
        exact (Finset.mem_erase.mp (Finset.mem_toList.mp hi_mem)).1
          (hinj (sub_eq_zero.mp hi_eq).symm)
      · exact absurd hvec (hne0 i₀)
    · intro idx _ hne
      have hzero : (0 : ℝ) ∈ l.map (fun i ↦ vals idx - vals i) :=
        List.mem_map.mpr
          ⟨idx, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ idx⟩),
            sub_self _⟩
      rw [List.prod_eq_zero hzero, mul_zero, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hcard
  omega

theorem nonHomogNegNu2Path_joint_hypotheses :
    nonHomogNegNu2Path.IsIsospectralCoin ∧
      nonHomogNegNu2Path.SatisfiesDiscBounds ∧
      nonHomogNegNu2Path.pL 0 ≠ nonHomogNegNu2Path.pL 1 := by
  have hiso : nonHomogNegNu2Path.IsIsospectralCoin := by
    rw [CRWPath.isIsospectralCoin_def]
    intro x
    fin_cases x <;> simp [nonHomogNegNu2Path, CRWPath.nu2_def]; norm_num
  have hnu : nonHomogNegNu2Path.nu2Const = -(1 / 10 : ℝ) := by
    simp [nonHomogNegNu2Path, CRWPath.nu2Const_def, CRWPath.nu2_def]; norm_num
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h00 : nonHomogNegNu2Path.jacobiMat 0 0 = -(9 / 11 : ℝ) := by
    refine nonHomogNegNu2Path.jacobiMat_apply_zero.trans ?_
    simp [nonHomogNegNu2Path, CRWPath.qL_def, CRWPath.nu2_def]; field_simp [hs2]; norm_num
  have h01 : nonHomogNegNu2Path.jacobiMat 0 1 = (2 / 11 : ℝ) := by
    refine (nonHomogNegNu2Path.jacobiMat_apply_add_one (x := (0 : Fin 2)) (by decide)).trans ?_
    simp [nonHomogNegNu2Path, CRWPath.qR_def, CRWPath.nu2_def]; field_simp [hs2]; norm_num
  have h10 : nonHomogNegNu2Path.jacobiMat 1 0 = (2 / 11 : ℝ) := by
    refine (nonHomogNegNu2Path.jacobiMat_apply_sub_one (x := (1 : Fin 2)) (by decide)).trans ?_
    simp [nonHomogNegNu2Path, CRWPath.qL_def, CRWPath.nu2_def]; field_simp [hs2]; norm_num
  have h11 : nonHomogNegNu2Path.jacobiMat 1 1 = -(9 / 11 : ℝ) := by
    refine nonHomogNegNu2Path.jacobiMat_apply_last.trans ?_
    simp [nonHomogNegNu2Path, CRWPath.qR_def, CRWPath.nu2_def]; field_simp [hs2]; norm_num
  have hv0 : nonHomogNegNu2Path.jacobiMat *ᵥ (![1, 1] : Fin 2 → ℝ) =
      (-(7 / 11 : ℝ)) • (![1, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i
    · dsimp
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]; norm_num
    · dsimp
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]; norm_num
  have hlam0 : nonHomogNegNu2Path.jacobiEigVal 0 = -(7 / 11 : ℝ) := by
    have hex : ∃ m : Fin 2, nonHomogNegNu2Path.jacobiEigVal m = -(7 / 11 : ℝ) :=
      exists_jacobiEigVal_of_hasEigenvalue_fin2 nonHomogNegNu2Path (-(7 / 11)) ![1, 1]
        (fun h ↦ by have h0 := congrFun h 0; simp at h0) hv0
    obtain ⟨m, hm⟩ := hex
    rcases m with ⟨_ | _ | m, hlt⟩
    · exact hm
    · exfalso
      have hlast : nonHomogNegNu2Path.jacobiEigVal ⟨1, hlt⟩ = -1 :=
        nonHomogNegNu2Path.jacobiEigVal_last_eq_neg_one
      linarith
    · omega
  rw [CRWPath.satisfiesDiscBounds_def]
  refine ⟨hiso, Or.inr ⟨by linarith, fun m ↦ ?_⟩, ?_⟩
  · rcases m with ⟨_ | _ | m, hlt⟩
    · have hm0 : (⟨0, hlt⟩ : Fin 2) = 0 := by rfl
      rw [hm0, hlam0, hnu]
      refine ⟨?_, by norm_num⟩
      have hsq :
          (Real.sqrt (-4 * -(1 / 10 : ℝ))) ^ 2 < ((7 / 11 : ℝ) * (1 - -(1 / 10 : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hlt' : Real.sqrt (-4 * -(1 / 10 : ℝ)) < (7 / 11 : ℝ) * (1 - -(1 / 10 : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (-4 * -(1 / 10 : ℝ))]
      rw [div_lt_iff₀ (by norm_num)]
      simpa [abs_of_neg (show -(7 / 11 : ℝ) < 0 by norm_num)] using hlt'
    · have hlast : nonHomogNegNu2Path.jacobiEigVal ⟨1, hlt⟩ = -1 :=
        nonHomogNegNu2Path.jacobiEigVal_last_eq_neg_one
      rw [hlast, hnu]
      refine ⟨?_, by norm_num⟩
      have hsq : (Real.sqrt (-4 * -(1 / 10 : ℝ))) ^ 2 < (1 * (1 - -(1 / 10 : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      have hlt' : Real.sqrt (-4 * -(1 / 10 : ℝ)) < 1 * (1 - -(1 / 10 : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (-4 * -(1 / 10 : ℝ))]
      rw [div_lt_iff₀ (by norm_num)]
      simpa using hlt'
    · omega
  · simp [nonHomogNegNu2Path]; norm_num

/-! ### 2. Compiling Counterexamples for `README.md#formalization-notes` -/

/-- Raw evolution operator `U = S * C` for arbitrary `pL, pR : Fin (n + 1) → ℝ` without the strict
interior bounds `pL x < 1` and `0 < pR x` (to test `main.tex` line 97). -/
def rawEvolOp {n : ℕ} (pL pR : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℝ :=
  shiftOp n * Matrix.of fun s t ↦
    if s.1 = t.1 then
      match s.2, t.2 with
      | .L, .L => pL s.1
      | .L, .R => pR s.1
      | .R, .L => 1 - pL s.1
      | .R, .R => 1 - pR s.1
    else 0

/-- Definitional expansion of `rawEvolOp`. -/
theorem rawEvolOp_def {n : ℕ} (pL pR : Fin (n + 1) → ℝ) :
    rawEvolOp pL pR = shiftOp n * Matrix.of fun s t ↦
      if s.1 = t.1 then
        match s.2, t.2 with
        | .L, .L => pL s.1
        | .L, .R => pR s.1
        | .R, .L => 1 - pL s.1
        | .R, .R => 1 - pR s.1
      else 0 := by rfl

/-- **Note 1 counterexample (`main.tex` lines 97, 468, 494, 535–541)**:
On `P_2` (`n = 1`), the coin parameters `(p_{0,L}, p_{0,R}) = (1, 1/2)` and
`(p_{1,L}, p_{1,R}) = (1/2, 0)` satisfy `0 ≤ p_{x,J} ≤ 1`, `0 < |p_{x,L} - p_{x,R}| = 1/2 < 1`,
and isospectrality `p_{x,L} - p_{x,R} = 1/2 > 0`, yet `U` is reducible: both `|0, L⟩` and
`|1, R⟩` are stationary probability distributions, so `1` is not a simple eigenvalue of `U` and
`lim_{t → ∞} ℙ_{|φ⟩}(X_t = 0)` depends on `|φ⟩` (`1` vs `0`). -/
theorem reducibleBoundary_two_stationary_dists :
    let pL : Fin 2 → ℝ := ![1, 1 / 2]
    let pR : Fin 2 → ℝ := ![1 / 2, 0]
    let U := rawEvolOp pL pR
    (∀ x, 0 ≤ pL x ∧ pL x ≤ 1 ∧ 0 ≤ pR x ∧ pR x ≤ 1 ∧
      0 < |pL x - pR x| ∧ |pL x - pR x| < 1) ∧
    IsProbDist (basisState (0 : Fin 2) .L) ∧
    IsProbDist (basisState (1 : Fin 2) .R) ∧
    (∀ t : ℕ, (U ^ t) *ᵥ basisState (0 : Fin 2) .L = basisState (0 : Fin 2) .L) ∧
    (∀ t : ℕ, (U ^ t) *ᵥ basisState (1 : Fin 2) .R = basisState (1 : Fin 2) .R) ∧
    posProb (basisState (0 : Fin 2) .L) 0 ≠ posProb (basisState (1 : Fin 2) .R) 0 := by
  intro pL pR U
  have hstepL : U *ᵥ basisState (0 : Fin 2) .L = basisState (0 : Fin 2) .L := by
    ext ⟨x, j⟩
    fin_cases x <;> cases j <;>
      simp [U, rawEvolOp, basisState_def, shiftOp_def, shiftStep_def, Matrix.mulVec,
        Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sum_coinDir,
        pL, pR]
  have hstepR : U *ᵥ basisState (1 : Fin 2) .R = basisState (1 : Fin 2) .R := by
    ext ⟨x, j⟩
    fin_cases x <;> cases j <;>
      simp [U, rawEvolOp, basisState_def, shiftOp_def, shiftStep_def, Matrix.mulVec,
        Matrix.mul_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sum_coinDir,
        pL, pR]
  simp only [isProbDist_def]
  refine ⟨fun x ↦ ?_, ?_, ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · fin_cases x <;> simp [pL, pR] <;> norm_num
  · refine ⟨fun s ↦ ?_, ?_⟩
    · rcases s with ⟨x, j⟩
      fin_cases x <;> cases j <;> simp
    · rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, sum_coinDir]
  · refine ⟨fun s ↦ ?_, ?_⟩
    · rcases s with ⟨x, j⟩
      fin_cases x <;> cases j <;> simp
    · rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, sum_coinDir]
  · induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstepL]
  · induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hstepR]
  · simp [posProb_def, basisState_def]

/-- **Note 2 counterexample (`main.tex` lines 155–158)**:
On `nonHomogPosNu2Path`, `(⟨q_{2,0}| ⊗ ⟨0|) U (|0⟩ ⊗ |w_{2,0}⟩) ≠ ν_{2,0} (B)_{0,0}` (the true
value is `-ν_{2,0} (B)_{0,0}`). -/
theorem inner_leftEig2_evolOp_rightEig2_ne_pos :
    (tensorState (Pi.single (0 : Fin 3) 1) nonHomogPosNu2Path.leftEig2) ⬝ᵥ
      (nonHomogPosNu2Path.evolOp *ᵥ
        tensorState (Pi.single (0 : Fin 3) 1) (fun _ ↦ rightEig2)) ≠
    nonHomogPosNu2Path.nu2 0 * nonHomogPosNu2Path.jacobiMat 0 0 := by
  rw [nonHomogPosNu2Path.inner_leftEig2_evolOp_rightEig2 0 0,
    nonHomogPosNu2Path.jacobiMat_apply_zero]
  intro heq
  have hnu : nonHomogPosNu2Path.nu2 0 ≠ 0 := nonHomogPosNu2Path.nu2_ne_zero 0
  have hqL : nonHomogPosNu2Path.qL 0 ≠ 0 := (nonHomogPosNu2Path.qL_pos 0).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hprod : nonHomogPosNu2Path.nu2 0 * nonHomogPosNu2Path.qL 0 = 0 := by
    field_simp [hs2] at heq
    linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hnu h1
  · exact hqL h2

/-- **Note 3 counterexample (`main.tex` line 233, `Lemma 4.2`)**:
On `nonHomogPosNu2Path`, the minimum eigenvalue `λ_2 = -1` holds unconditionally, while for
`m = 0` (`λ_0 > -1`) the vectors `a_0` and `b_0` are linearly independent. -/
theorem modeVecA_modeVecB_linearIndependent_zero :
    nonHomogPosNu2Path.jacobiEigVal ⟨2, by omega⟩ = -1 ∧
      LinearIndependent ℝ ![nonHomogPosNu2Path.modeVecA 0, nonHomogPosNu2Path.modeVecB 0] := by
  refine ⟨nonHomogPosNu2Path.jacobiEigVal_last_eq_neg_one, ?_⟩
  by_contra hdep
  have hlam := (nonHomogPosNu2Path.not_linearIndependent_modeVecA_modeVecB_iff 0).mp hdep
  have hlt := nonHomogPosNu2Path.neg_one_lt_jacobiEigVal_of_lt_last (m := 0) (by decide)
  linarith

end

end Papers.arxiv_2310_20220
