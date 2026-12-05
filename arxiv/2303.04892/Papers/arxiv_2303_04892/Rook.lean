module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Papers.arxiv_2303_04892.RookCert

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rook Pivoting Stability, Extrapolation, and Superlinear Growth Bounds

Lean 4 formalization of the rook pivoting results from Edelman and Urschel, *Some New Results on
the Maximum Growth Factor in Gaussian Elimination* (`arXiv:2303.04892`), in Lean with standard
axioms:

1. **Threshold rook pivoting stability**: every matrix `A ∈ thresholdRookPivotedSet Set.univ ε`
   (`0 ≤ ε`) admits an exact rook-pivoted matrix `B ∈ rookPivotedSet n Set.univ` preserving the
   final-entry iterates `geIter B k (n - 1) (n - 1) = geIter A k (n - 1) (n - 1)` and satisfying
   the additive entrywise error bound `(2 + ε ℓ) * ε ℓ * ‖geIter A ℓ ℓ ℓ‖` where
   `ℓ = min i j`.
2. **Dimension monotonicity and Kronecker product extrapolation**:
   `n ↦ growthFactorSup (rookPivotedSet n Set.univ)` is monotone and supermultiplicative
   (`g[RP_m] * g[RP_n] ≤ g[RP_{m * n}]`), proved via off-diagonal-to-last-pivot permutation
   reduction and exact block elimination of the Kronecker product `A' ⊗ B'`.
3. **Power extrapolation and superlinear lower bound**: repaired power extrapolation (`2 ≤ k`,
   `0 ≤ α`, `1 ≤ n`) and unconditional asymptotic superlinear lower bound
   `(1 / 641) * n ^ 1.669 < g[RP_n(ℝ)]` for all `n ≥ 1`, proved via the exact `48 × 48`
   integer LU certificate `prop_rook_lowerbound` (`640.4861 < g[RP_48(ℝ)]`).

## Main declarations

* `Papers.arxiv_2303_04892.rp_stab`: stability of threshold rook pivoting under backward Schur
  lifting.
* `Papers.arxiv_2303_04892.rp_extrap_mono`: monotonicity of `g[RP_n(K)]` in `n`.
* `Papers.arxiv_2303_04892.rp_extrap_mul`: Kronecker supermultiplicativity
  `g[RP_m(K)] * g[RP_n(K)] ≤ g[RP_{m * n}(K)]`.
* `Papers.arxiv_2303_04892.rp_extrap_pow`: power extrapolation `k ^ (-α) * n ^ α ≤ g[RP_n(K)]`
  under repaired hypotheses `2 ≤ k`, `0 ≤ α`, `1 ≤ n`.
* `Papers.arxiv_2303_04892.rp_growth`: unconditional superlinear lower bound
  `(1 / 641) * n ^ 1.669 < g[RP_n(ℝ)]` for all `1 ≤ n`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{lm:rp_stab}` (Section 6): `Papers.arxiv_2303_04892.rp_stab`.
* `\label{prop:extrap_rp}` (i)–(iii) (Section 6):
  `Papers.arxiv_2303_04892.rp_extrap_mono`, `Papers.arxiv_2303_04892.rp_extrap_mul`,
  `Papers.arxiv_2303_04892.rp_extrap_pow`.
* `\label{prop:rook_lowerbound}` (Section 6):
  `Papers.arxiv_2303_04892.prop_rook_lowerbound` (in `RookCert.lean`).
* `\label{thm:rp_growth}` (Section 1 / Section 6): `Papers.arxiv_2303_04892.rp_growth`.

## Formalization Notes

* `\label{prop:extrap_rp}` (iii) in `main.tex` omits the
  hypotheses `k ≥ 2` and `α ≥ 0` (as well as the paper's standing `n ≥ 1` convention for `ℕ`):
  for `k = 1`, `g[RP_1(S)] = 1 ≥ 1 ^ α` holds for every `α`, so `α = 2` and `n = 2` would yield
  `g[RP_2(S)] ≥ 4` whereas `g[RP_2(S)] ≤ 2`; similarly for `α < 0` and `1 ≤ n < k`,
  `k ^ (-α) * n ^ α > 1 = g[RP_1(S)]`. Here `rp_extrap_pow` assumes the repaired hypotheses
  `2 ≤ k`, `0 ≤ α`, and `1 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Stability of Threshold Rook Pivoting -/

section Stability

private lemma min_succ_succ (a b : ℕ) : min (a + 1) (b + 1) = min a b + 1 := by omega

private lemma rp_stab_shift_eq {m : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (ε : Fin (m + 1) → ℝ)
    (i' j' : Fin (m + 1)) (h : min i'.val j'.val < m) :
    let ℓ : Fin (m + 1) := ⟨min i'.succ.val j'.succ.val, by simp [min_succ_succ, h]⟩
    let ℓ' : Fin (m + 2) := Fin.castLE (Nat.sub_le (m + 2) 1) ℓ
    let ℓ₀ : Fin m := ⟨min i'.val j'.val, h⟩
    let ℓ₀' : Fin (m + 1) := Fin.castLE (Nat.sub_le (m + 1) 1) ℓ₀
    (2 + ε ℓ) * ε ℓ * ‖Matrix.geIter A ℓ.val ℓ' ℓ'‖ =
      (2 + Fin.tail ε ℓ₀) * Fin.tail ε ℓ₀ *
        ‖Matrix.geIter (Matrix.schurComplement0 A) ℓ₀.val ℓ₀' ℓ₀'‖ := by
  intro ℓ ℓ' ℓ₀ ℓ₀'
  have hℓ : ℓ = ℓ₀.succ := by ext; simp [ℓ, ℓ₀, min_succ_succ]
  have hℓ' : ℓ' = ℓ₀'.succ := by ext; simp [ℓ', ℓ₀', ℓ, ℓ₀, min_succ_succ]
  rw [hℓ, hℓ', Fin.val_succ, Matrix.geIter_submatrix_succ]
  rfl

private lemma rp_stab_aux :
    ∀ (n : ℕ) {K : Type*} [RCLike K] {ε : Fin (n - 1) → ℝ}, (∀ k, 0 ≤ ε k) →
      ∀ {A : Matrix (Fin n) (Fin n) K},
        A ∈ Matrix.thresholdRookPivotedSet (Set.univ : Set K) ε →
        ∃ B ∈ Matrix.rookPivotedSet n (Set.univ : Set K),
          (∀ (hn : 0 < n) (k : Fin n),
            Matrix.geIter B k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
                ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
              Matrix.geIter A k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
                ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
          ∀ (k i j : Fin n), k ≤ i → k ≤ j →
            ‖Matrix.geIter A k.val i j - Matrix.geIter B k.val i j‖ ≤
              if h : min i.val j.val < n - 1 then
                let ℓ : Fin (n - 1) := ⟨min i.val j.val, h⟩
                let ℓ' : Fin n := Fin.castLE (Nat.sub_le n 1) ℓ
                (2 + ε ℓ) * ε ℓ * ‖Matrix.geIter A ℓ.val ℓ' ℓ'‖
              else 0
  | 0, _, _, _, _, A, hA =>
      ⟨A, ⟨hA.1, fun _ _ ↦ Set.mem_univ _, fun k ↦ k.elim0⟩,
        fun hn ↦ (Nat.not_lt_zero 0 hn).elim, fun k ↦ k.elim0⟩
  | 1, _, _, _, _, A, hA =>
      ⟨A, ⟨hA.1, fun _ _ ↦ Set.mem_univ _, fun k ↦ by
          fin_cases k
          exact ⟨fun i _ ↦ by fin_cases i; exact le_rfl,
            fun j _ ↦ by fin_cases j; exact le_rfl⟩⟩,
        fun _ k ↦ by fin_cases k; rfl,
        fun k i j _ _ ↦ by fin_cases k; fin_cases i; fin_cases j; simp⟩
  | m + 2, K, _, ε, hε, A, hA => by
      have hS_mem : Matrix.schurComplement0 A ∈
          Matrix.thresholdRookPivotedSet (n := m + 1) (Set.univ : Set K) (Fin.tail ε) :=
        Matrix.schurComplement0_mem_thresholdRookPivotedSet hA
      have htail_ε : ∀ k : Fin m, 0 ≤ Fin.tail ε k := fun k ↦ hε k.succ
      obtain ⟨B', hB'_mem, hB'_last, hB'_err⟩ := rp_stab_aux m.succ htail_ε hS_mem
      let e0 : Fin (m + 2 - 1) := ⟨0, Nat.zero_lt_succ m⟩
      have he0 : 0 ≤ ε e0 := hε e0
      let s : ℝ := 1 + ε e0
      have hs_ge1 : 1 ≤ s := by linarith
      have hs_nonneg : 0 ≤ s := le_trans zero_le_one hs_ge1
      let sK : K := ((s : ℝ) : K)
      have hsK_norm : ‖sK‖ = s := by
        simpa [sK, RCLike.norm_ofReal] using abs_of_nonneg hs_nonneg
      have hsK_ne : sK ≠ 0 := fun h ↦ by
        have h0 : ‖sK‖ = 0 := by simp [h]
        linarith [hsK_norm, hs_ge1]
      have hA00_ne : A 0 0 ≠ 0 :=
        Matrix.hasNonzeroPivots_of_mem_thresholdRookPivotedSet hA 0
      let B : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
        Matrix.geLift (sK ^ 2 * A 0 0) (fun i ↦ sK * A i.succ 0)
          (fun j ↦ sK * A 0 j.succ) B'
      have hB_det : B.det ≠ 0 := by
        dsimp [B]
        rw [Matrix.det_geLift (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00_ne)]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00_ne) hB'_mem.1
      have hB_rook : ∀ k : Fin (m + 2),
          (∀ i : Fin (m + 2), k ≤ i →
            ‖Matrix.geIter B k.val i k‖ ≤ ‖Matrix.geIter B k.val k k‖) ∧
          (∀ j : Fin (m + 2), k ≤ j →
            ‖Matrix.geIter B k.val k j‖ ≤ ‖Matrix.geIter B k.val k k‖) := by
        intro k
        cases k using Fin.cases with
        | zero =>
            refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
            · cases i using Fin.cases with
              | zero => exact le_rfl
              | succ i' =>
                  have hcol := (hA.2.2 e0).1 i'.succ (Fin.succ_pos i')
                  change ‖sK * A i'.succ 0‖ ≤ ‖sK ^ 2 * A 0 0‖
                  rw [norm_mul, norm_mul, norm_pow, hsK_norm, sq, mul_assoc]
                  exact mul_le_mul_of_nonneg_left (by simpa [s, e0] using hcol) hs_nonneg
            · cases j using Fin.cases with
              | zero => exact le_rfl
              | succ j' =>
                  have hrow := (hA.2.2 e0).2 j'.succ (Fin.succ_pos j')
                  change ‖sK * A 0 j'.succ‖ ≤ ‖sK ^ 2 * A 0 0‖
                  rw [norm_mul, norm_mul, norm_pow, hsK_norm, sq, mul_assoc]
                  exact mul_le_mul_of_nonneg_left (by simpa [s, e0] using hrow) hs_nonneg
        | succ k' =>
            refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
            · cases i using Fin.cases with
              | zero => exact (Fin.not_le.mpr (Fin.succ_pos k') hik).elim
              | succ i' =>
                  have h1 := Matrix.geIter_geLift_succ_submatrix (sK ^ 2 * A 0 0)
                    (fun r ↦ sK * A r.succ 0) (fun c ↦ sK * A 0 c.succ) B' k'.val
                  have heq1 : Matrix.geIter B (k'.val + 1) i'.succ k'.succ =
                      Matrix.geIter B' k'.val i' k' := by
                    simpa [B] using congrFun (congrFun h1 i') k'
                  have heq2 : Matrix.geIter B (k'.val + 1) k'.succ k'.succ =
                      Matrix.geIter B' k'.val k' k' := by
                    simpa [B] using congrFun (congrFun h1 k') k'
                  change ‖Matrix.geIter B (k'.val + 1) i'.succ k'.succ‖ ≤
                    ‖Matrix.geIter B (k'.val + 1) k'.succ k'.succ‖
                  rw [heq1, heq2]
                  exact (hB'_mem.2.2 k').1 i' (Fin.succ_le_succ_iff.mp hik)
            · cases j using Fin.cases with
              | zero => exact (Fin.not_le.mpr (Fin.succ_pos k') hkj).elim
              | succ j' =>
                  have h1 := Matrix.geIter_geLift_succ_submatrix (sK ^ 2 * A 0 0)
                    (fun r ↦ sK * A r.succ 0) (fun c ↦ sK * A 0 c.succ) B' k'.val
                  have heq1 : Matrix.geIter B (k'.val + 1) k'.succ j'.succ =
                      Matrix.geIter B' k'.val k' j' := by
                    simpa [B] using congrFun (congrFun h1 k') j'
                  have heq2 : Matrix.geIter B (k'.val + 1) k'.succ k'.succ =
                      Matrix.geIter B' k'.val k' k' := by
                    simpa [B] using congrFun (congrFun h1 k') k'
                  change ‖Matrix.geIter B (k'.val + 1) k'.succ j'.succ‖ ≤
                    ‖Matrix.geIter B (k'.val + 1) k'.succ k'.succ‖
                  rw [heq1, heq2]
                  exact (hB'_mem.2.2 k').2 j' (Fin.succ_le_succ_iff.mp hkj)
      have hB_succ_eq : ∀ (i' j' : Fin (m + 1)),
          A i'.succ j'.succ - B i'.succ j'.succ =
            Matrix.schurComplement0 A i' j' - B' i' j' := by
        intro i' j'
        dsimp [B]
        rw [Matrix.schurComplement0_apply]
        have hdiv : (sK * A i'.succ 0) * (sK * A 0 j'.succ) / (sK ^ 2 * A 0 0) =
            A i'.succ 0 * A 0 j'.succ / A 0 0 := by
          by_cases hA0 : A 0 0 = 0
          · simp [hA0]
          · field_simp [hsK_ne, hA0]
        rw [hdiv]
        ring
      refine ⟨B, ⟨hB_det, fun _ _ ↦ Set.mem_univ _, hB_rook⟩, ?_, ?_⟩
      · intro _ k
        let last' : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hlast : (⟨m + 2 - 1, Nat.sub_lt (Nat.zero_lt_succ _) zero_lt_one⟩ : Fin (m + 2)) =
            last'.succ := rfl
        rw [hlast]
        cases k using Fin.cases with
        | zero =>
            have h0 := hB'_last (Nat.zero_lt_succ m) 0
            have hs0 := hB_succ_eq last' last'
            have hsub0 : Matrix.schurComplement0 A last' last' - B' last' last' = 0 :=
              sub_eq_zero.mpr h0.symm
            rw [hsub0] at hs0
            exact (sub_eq_zero.mp hs0).symm
        | succ k' =>
            have h1 := Matrix.geIter_geLift_succ_submatrix (sK ^ 2 * A 0 0)
              (fun r ↦ sK * A r.succ 0) (fun c ↦ sK * A 0 c.succ) B' k'.val
            have heqB : Matrix.geIter B (k'.val + 1) last'.succ last'.succ =
                Matrix.geIter B' k'.val last' last' := by
              simpa [B] using congrFun (congrFun h1 last') last'
            have heqA : Matrix.geIter A (k'.val + 1) last'.succ last'.succ =
                Matrix.geIter (Matrix.schurComplement0 A) k'.val last' last' := by
              rw [Matrix.geIter_submatrix_succ]; rfl
            rw [Fin.val_succ, heqB, heqA]
            exact hB'_last (Nat.zero_lt_succ m) k'
      · intro k i j hik hkj
        have h1ε_le : (1 + ε e0) * ε e0 ≤ (2 + ε e0) * ε e0 :=
          mul_le_mul_of_nonneg_right (by linarith) he0
        cases k using Fin.cases with
        | zero =>
            cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero =>
                    have hlt : min (0 : Fin (m + 2)).val (0 : Fin (m + 2)).val < m + 2 - 1 := by
                      simp
                    split_ifs with hlt'
                    · change ‖A 0 0 - (sK ^ 2 * A 0 0)‖ ≤ (2 + ε e0) * ε e0 * ‖A 0 0‖
                      have hcoef : (1 : K) - sK ^ 2 = -(((2 + ε e0) * ε e0 : ℝ) : K) := by
                        dsimp [sK, s]; push_cast; ring
                      rw [show A 0 0 - sK ^ 2 * A 0 0 = (1 - sK ^ 2) * A 0 0 by ring, hcoef,
                        norm_mul, norm_neg, RCLike.norm_ofReal,
                        abs_of_nonneg (mul_nonneg (by linarith) he0)]
                    · exact absurd hlt hlt'
                | succ j' =>
                    have hlt : min (0 : Fin (m + 2)).val j'.succ.val < m + 2 - 1 := by simp
                    split_ifs with hlt'
                    · change ‖A 0 j'.succ - sK * A 0 j'.succ‖ ≤ (2 + ε e0) * ε e0 * ‖A 0 0‖
                      have hcoef : (1 : K) - sK = -((ε e0 : ℝ) : K) := by
                        dsimp [sK, s]; push_cast; ring
                      rw [show A 0 j'.succ - sK * A 0 j'.succ = (1 - sK) * A 0 j'.succ by ring,
                        hcoef, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_nonneg he0]
                      have hrow := (hA.2.2 e0).2 j'.succ (Fin.succ_pos j')
                      calc ε e0 * ‖A 0 j'.succ‖ ≤ ε e0 * ((1 + ε e0) * ‖A 0 0‖) :=
                            mul_le_mul_of_nonneg_left (by simpa [e0] using hrow) he0
                        _ = (1 + ε e0) * ε e0 * ‖A 0 0‖ := by ring
                        _ ≤ (2 + ε e0) * ε e0 * ‖A 0 0‖ :=
                            mul_le_mul_of_nonneg_right h1ε_le (norm_nonneg _)
                    · exact absurd hlt hlt'
            | succ i' =>
                cases j using Fin.cases with
                | zero =>
                    have hlt : min i'.succ.val (0 : Fin (m + 2)).val < m + 2 - 1 := by simp
                    split_ifs with hlt'
                    · change ‖A i'.succ 0 - sK * A i'.succ 0‖ ≤ (2 + ε e0) * ε e0 * ‖A 0 0‖
                      have hcoef : (1 : K) - sK = -((ε e0 : ℝ) : K) := by
                        dsimp [sK, s]; push_cast; ring
                      rw [show A i'.succ 0 - sK * A i'.succ 0 = (1 - sK) * A i'.succ 0 by ring,
                        hcoef, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_nonneg he0]
                      have hcol := (hA.2.2 e0).1 i'.succ (Fin.succ_pos i')
                      calc ε e0 * ‖A i'.succ 0‖ ≤ ε e0 * ((1 + ε e0) * ‖A 0 0‖) :=
                            mul_le_mul_of_nonneg_left (by simpa [e0] using hcol) he0
                        _ = (1 + ε e0) * ε e0 * ‖A 0 0‖ := by ring
                        _ ≤ (2 + ε e0) * ε e0 * ‖A 0 0‖ :=
                            mul_le_mul_of_nonneg_right h1ε_le (norm_nonneg _)
                    · exact absurd hlt hlt'
                | succ j' =>
                    have hsub : ‖A i'.succ j'.succ - B i'.succ j'.succ‖ =
                        ‖Matrix.schurComplement0 A i' j' - B' i' j'‖ := by
                      rw [hB_succ_eq]
                    have herr := hB'_err 0 i' j' (Fin.zero_le i') (Fin.zero_le j')
                    rw [Fin.val_zero, Matrix.geIter_zero, Matrix.geIter_zero] at herr
                    change ‖A i'.succ j'.succ - B i'.succ j'.succ‖ ≤ _
                    rw [hsub]
                    split_ifs with h' <;> split_ifs at herr with hh
                    · have h : min i'.val j'.val < m := by
                        simpa [Fin.val_succ, min_succ_succ] using h'
                      rwa [rp_stab_shift_eq A ε i' j' h]
                    · exfalso; simp only [Fin.val_succ, min_succ_succ] at h'; omega
                    · exfalso; simp only [Fin.val_succ, min_succ_succ] at h'; omega
                    · exact herr
        | succ k' =>
            cases i using Fin.cases with
            | zero => exact (Fin.not_le.mpr (Fin.succ_pos k') hik).elim
            | succ i' =>
                cases j using Fin.cases with
                | zero => exact (Fin.not_le.mpr (Fin.succ_pos k') hkj).elim
                | succ j' =>
                    have h1 := Matrix.geIter_geLift_succ_submatrix (sK ^ 2 * A 0 0)
                      (fun r ↦ sK * A r.succ 0) (fun c ↦ sK * A 0 c.succ) B' k'.val
                    have heqB : Matrix.geIter B (k'.val + 1) i'.succ j'.succ =
                        Matrix.geIter B' k'.val i' j' := by
                      simpa [B] using congrFun (congrFun h1 i') j'
                    have heqA : Matrix.geIter A (k'.val + 1) i'.succ j'.succ =
                        Matrix.geIter (Matrix.schurComplement0 A) k'.val i' j' := by
                      rw [Matrix.geIter_submatrix_succ]; rfl
                    have herr := hB'_err k' i' j' (Fin.succ_le_succ_iff.mp hik)
                      (Fin.succ_le_succ_iff.mp hkj)
                    rw [Fin.val_succ, heqA, heqB]
                    split_ifs with h' <;> split_ifs at herr with hh
                    · have h : min i'.val j'.val < m := by
                        simpa [Fin.val_succ, min_succ_succ] using h'
                      rwa [rp_stab_shift_eq A ε i' j' h]
                    · exfalso; simp only [Fin.val_succ, min_succ_succ] at h'; omega
                    · exfalso; simp only [Fin.val_succ, min_succ_succ] at h'; omega
                    · exact herr

/-- Stability of threshold rook pivoting under backward Schur lifting: every matrix `A` in
`thresholdRookPivotedSet Set.univ ε` (`0 ≤ ε`) has an associated exact rook-pivoted matrix `B`
preserving all final-entry iterates `geIter B k (n - 1) (n - 1) = geIter A k (n - 1) (n - 1)` and
satisfying `‖geIter A k i j - geIter B k i j‖ ≤ (2 + ε ℓ) * ε ℓ * ‖geIter A ℓ ℓ ℓ‖` for
`ℓ = min i j < n - 1` (and `0` when `i = j = n - 1`). -/
theorem rp_stab {K : Type*} [RCLike K] {n : ℕ} {ε : Fin (n - 1) → ℝ} (hε : ∀ k, 0 ≤ ε k)
    {A : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ Matrix.thresholdRookPivotedSet (Set.univ : Set K) ε) :
    ∃ B ∈ Matrix.rookPivotedSet n (Set.univ : Set K),
      (∀ (hn : 0 < n) (k : Fin n),
        Matrix.geIter B k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
          Matrix.geIter A k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      ∀ (k i j : Fin n), k ≤ i → k ≤ j →
        ‖Matrix.geIter A k.val i j - Matrix.geIter B k.val i j‖ ≤
          if h : min i.val j.val < n - 1 then
            let ℓ : Fin (n - 1) := ⟨min i.val j.val, h⟩
            let ℓ' : Fin n := Fin.castLE (Nat.sub_le n 1) ℓ
            (2 + ε ℓ) * ε ℓ * ‖Matrix.geIter A ℓ.val ℓ' ℓ'‖
          else 0 :=
  rp_stab_aux n hε hA

end Stability

/-! ### Section 2: Dimension Monotonicity and Kronecker Extrapolation -/

section ExtrapolationMonoAndMul

private lemma bddAbove_growthFactor_rookPivotedSet {K : Type*} [NormedField K]
    (n : ℕ) (S : Set K) : BddAbove (Matrix.growthFactor '' Matrix.rookPivotedSet n S) :=
  ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦
    hgf ▸ Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
      (Matrix.rookPivotedSet_subset_partialPivotedSet n S hA)⟩

private lemma one_le_growthFactorSup_rookPivotedSet {K : Type*} [NormedField K]
    {n : ℕ} (hn : 0 < n) :
    1 ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) := by
  simpa [Matrix.growthFactor_one hn] using
    Matrix.le_growthFactorSup (bddAbove_growthFactor_rookPivotedSet (K := K) n Set.univ)
      (Matrix.one_mem_rookPivotedSet (Set.mem_univ _) (Set.mem_univ _))

/-- Monotonicity of the worst-case rook-pivoting growth factor in dimension `n`:
`g[RP_m(K)] ≤ g[RP_n(K)]` whenever `m ≤ n`. -/
theorem rp_extrap_mono {K : Type*} [RCLike K] :
    Monotone (fun n : ℕ ↦ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K))) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  refine Matrix.growthFactorSup_le (Matrix.growthFactorSup_nonneg _) fun A hA ↦ ?_
  by_cases hA0 : A = 0
  · subst hA0; simp [Matrix.growthFactorSup_nonneg]
  · obtain ⟨c, hc, hgf⟩ := Matrix.exists_smul_growthFactor_geBlockDiagOne hA0
    have hmem : Matrix.geBlockDiagOne (c • A) ∈
        Matrix.rookPivotedSet (n + 1) (Set.univ : Set K) :=
      Matrix.geBlockDiagOne_mem_rookPivotedSet (Set.mem_univ _) (Set.mem_univ _)
        (Matrix.smul_mem_rookPivotedSet hc (fun _ _ ↦ Set.mem_univ _) hA)
    rw [← hgf]
    exact Matrix.le_growthFactorSup (bddAbove_growthFactor_rookPivotedSet _ _) hmem

private lemma geIter_submatrix_equiv_of_lt {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) (σ τ : Fin m ≃ Fin m) {t₀ : ℕ} (ht₀ : t₀ ≤ m)
    (hfix : ∀ x : Fin m, x.val < t₀ → σ x = x ∧ τ x = x) :
    ∀ t ≤ t₀, Matrix.geIter (M.submatrix σ τ) t = (Matrix.geIter M t).submatrix σ τ
  | 0, _ => rfl
  | t + 1, ht1 => by
      have ht : t < t₀ := ht1
      have htm : t < m := lt_of_lt_of_le ht ht₀
      have ih := geIter_submatrix_equiv_of_lt M σ τ ht₀ hfix t ht.le
      rw [Matrix.geIter_succ, ih, Matrix.geIter_succ]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.geStep_apply, htm, ↓reduceDIte]
      have hσ_t : σ ⟨t, htm⟩ = ⟨t, htm⟩ := (hfix ⟨t, htm⟩ ht).1
      have hτ_t : τ ⟨t, htm⟩ = ⟨t, htm⟩ := (hfix ⟨t, htm⟩ ht).2
      have hiffσ : t < (σ a).val ↔ t < a.val := by
        constructor
        · intro ha
          by_contra! hle
          have ha' : a.val < t₀ := lt_of_le_of_lt hle ht
          have hfix_a := (hfix a ha').1
          rw [hfix_a] at ha
          omega
        · intro ha
          by_contra! hle
          have hσa' : (σ a).val < t₀ := lt_of_le_of_lt hle ht
          have hfix_σa := (hfix (σ a) hσa').1
          have hinj : σ a = a := σ.injective hfix_σa
          rw [hinj] at hle
          omega
      have hiffτ : t < (τ b).val ↔ t < b.val := by
        constructor
        · intro hb
          by_contra! hle
          have hb' : b.val < t₀ := lt_of_le_of_lt hle ht
          have hfix_b := (hfix b hb').2
          rw [hfix_b] at hb
          omega
        · intro hb
          by_contra! hle
          have hτb' : (τ b).val < t₀ := lt_of_le_of_lt hle ht
          have hfix_τb := (hfix (τ b) hτb').2
          have hinj : τ b = b := τ.injective hfix_τb
          rw [hinj] at hle
          omega
      split_ifs with h1 h2 h2
      · rw [hσ_t, hτ_t]
      · exact (h2 ⟨hiffσ.mpr h1.1, hiffτ.mpr h1.2⟩).elim
      · exact (h1 ⟨hiffσ.mp h2.1, hiffτ.mp h2.2⟩).elim
      · rfl

private lemma exists_lastPivot_reduction_rookPivotedSet {K : Type*} [NormedField K]
    {m : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin m) K}
    (hA : A ∈ Matrix.rookPivotedSet m (Set.univ : Set K)) :
    ∃ m' : ℕ, ∃ hm' : 0 < m', m' ≤ m ∧
      ∃ A' ∈ Matrix.rookPivotedSet m' (Set.univ : Set K),
        Matrix.geMaxNorm A' ≤ Matrix.geMaxNorm A ∧
        Matrix.growthFactor A ≤
          ‖Matrix.geIter A' (m' - 1) ⟨m' - 1, Nat.sub_lt hm' zero_lt_one⟩
              ⟨m' - 1, Nat.sub_lt hm' zero_lt_one⟩‖ / Matrix.geMaxNorm A' := by
  let T : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun p ↦ p.1 ≤ p.2.1 ∧ p.1 ≤ p.2.2
  have hT : T.Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_rfl⟩⟩
  obtain ⟨⟨k, i, j⟩, hp_mem, hp_sup⟩ :=
    Finset.exists_mem_eq_sup' hT fun p ↦ ‖Matrix.geIter A p.1.val p.2.1 p.2.2‖
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
  rcases hp_mem with ⟨hki, hkj⟩
  have htrace : Matrix.geTraceMaxNorm A = ‖Matrix.geIter A k.val i j‖ := by
    refine le_antisymm ?_ (Matrix.norm_geIter_le_geTraceMaxNorm A k i j)
    rw [Matrix.geTraceMaxNorm_def, Matrix.growthFactor_num_eq_sup_ge]
    refine Real.iSup_le (fun k₀ ↦ Real.iSup_le (fun i₀ ↦ Real.iSup_le (fun hik₀ ↦
      Real.iSup_le (fun j₀ ↦ Real.iSup_le (fun hjk₀ ↦ by
        rw [← hp_sup]
        have hmem : (k₀, i₀, j₀) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik₀, hjk₀⟩
        exact Finset.le_sup' (fun p ↦ ‖Matrix.geIter A p.1.val p.2.1 p.2.2‖) hmem)
        (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  let m' : ℕ := k.val + 1
  have hm'_pos : 0 < m' := Nat.succ_pos k.val
  have hm'_le : m' ≤ m := k.isLt
  let σ : Fin m ≃ Fin m := Equiv.swap k i
  let τ : Fin m ≃ Fin m := Equiv.swap k j
  let A' : Matrix (Fin m') (Fin m') K :=
    (A.submatrix σ τ).submatrix (Fin.castLE hm'_le) (Fin.castLE hm'_le)
  have hfix : ∀ x : Fin m, x.val < k.val → σ x = x ∧ τ x = x := fun x hx ↦
    ⟨Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt hx)
        (Fin.ne_of_lt (lt_of_lt_of_le hx hki)),
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_lt hx)
        (Fin.ne_of_lt (lt_of_lt_of_le hx hkj))⟩
  have hiter_A' : ∀ (r : Fin m') (x y : Fin m'),
      Matrix.geIter A' r.val x y =
        Matrix.geIter A r.val (σ (Fin.castLE hm'_le x)) (τ (Fin.castLE hm'_le y)) := by
    intro r x y
    dsimp [A']
    rw [Matrix.geIter_submatrix_castLE hm'_le,
      geIter_submatrix_equiv_of_lt A σ τ k.isLt.le hfix r.val (Nat.lt_succ_iff.mp r.isLt)]
    rfl
  have hAne : A ≠ 0 := fun h0 ↦
    hA.1 (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm⟩ fun _ ↦ rfl)
  have hmax_A_pos : 0 < Matrix.geMaxNorm A := (Matrix.geMaxNorm_pos_iff A).mpr hAne
  have hlast_ne : Matrix.geIter A k.val i j ≠ 0 := by
    intro h0
    have htr0 : Matrix.geTraceMaxNorm A = 0 := by simp [htrace, h0]
    linarith [Matrix.geMaxNorm_le_geTraceMaxNorm hm A, hmax_A_pos]
  have hpiv_A' : Matrix.HasNonzeroPivots A' := by
    intro r
    rw [hiter_A' r r r]
    by_cases hr : r.val < k.val
    · have hfix_r := hfix (Fin.castLE hm'_le r) hr
      rw [hfix_r.1, hfix_r.2]
      exact Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hA (Fin.castLE hm'_le r)
    · have hrk : r.val = k.val := by have := r.isLt; omega
      have hcast : Fin.castLE hm'_le r = k := Fin.ext hrk
      rw [hrk, hcast]
      simpa [σ, τ] using hlast_ne
  have hdet_A' : A'.det ≠ 0 := (Matrix.isUnit_det_of_hasNonzeroPivots hpiv_A').ne_zero
  have hrook_A' : A' ∈ Matrix.rookPivotedSet m' (Set.univ : Set K) := by
    refine ⟨hdet_A', fun _ _ ↦ Set.mem_univ _, fun r ↦ ?_⟩
    by_cases hr : r.val < k.val
    · have hfix_r := hfix (Fin.castLE hm'_le r) hr
      refine ⟨fun x hrx ↦ ?_, fun y hry ↦ ?_⟩
      · rw [hiter_A' r x r, hiter_A' r r r, hfix_r.1, hfix_r.2]
        have hle_x : Fin.castLE hm'_le r ≤ σ (Fin.castLE hm'_le x) := by
          by_cases hxk : x.val < k.val
          · rw [(hfix (Fin.castLE hm'_le x) hxk).1]; exact hrx
          · have hxk' : x.val = k.val := by have := x.isLt; omega
            have hcast : Fin.castLE hm'_le x = k := Fin.ext hxk'
            rw [hcast]; simp only [σ, Equiv.swap_apply_left]
            exact le_trans hr.le hki
        exact (hA.2.2 (Fin.castLE hm'_le r)).1 _ hle_x
      · rw [hiter_A' r r y, hiter_A' r r r, hfix_r.1, hfix_r.2]
        have hle_y : Fin.castLE hm'_le r ≤ τ (Fin.castLE hm'_le y) := by
          by_cases hyk : y.val < k.val
          · rw [(hfix (Fin.castLE hm'_le y) hyk).2]; exact hry
          · have hyk' : y.val = k.val := by have := y.isLt; omega
            have hcast : Fin.castLE hm'_le y = k := Fin.ext hyk'
            rw [hcast]; simp only [τ, Equiv.swap_apply_left]
            exact le_trans hr.le hkj
        exact (hA.2.2 (Fin.castLE hm'_le r)).2 _ hle_y
    · have hrk : r.val = k.val := by have := r.isLt; omega
      refine ⟨fun x hrx ↦ ?_, fun y hry ↦ ?_⟩
      · have hxr : x = r := Fin.ext (by have := x.isLt; have : r.val ≤ x.val := hrx; omega)
        subst hxr; exact le_rfl
      · have hyr : y = r := Fin.ext (by have := y.isLt; have : r.val ≤ y.val := hry; omega)
        subst hyr; exact le_rfl
  have hmax_le : Matrix.geMaxNorm A' ≤ Matrix.geMaxNorm A :=
    (Matrix.geMaxNorm_le_iff (Matrix.geMaxNorm_nonneg A)).mpr fun x y ↦
      Matrix.norm_apply_le_geMaxNorm A (σ (Fin.castLE hm'_le x)) (τ (Fin.castLE hm'_le y))
  have hA'ne : A' ≠ 0 := fun h0 ↦
    hdet_A' (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm'_pos⟩ fun _ ↦ rfl)
  have hmax_A'_pos : 0 < Matrix.geMaxNorm A' := (Matrix.geMaxNorm_pos_iff A').mpr hA'ne
  let last' : Fin m' := ⟨m' - 1, Nat.sub_lt hm'_pos zero_lt_one⟩
  have hlast_eq : Matrix.geIter A' (m' - 1) last' last' = Matrix.geIter A k.val i j := by
    have hcast : Fin.castLE hm'_le last' = k := Fin.ext (by simp [last', m'])
    rw [show (m' - 1 : ℕ) = last'.val from rfl, hiter_A' last' last' last', hcast]
    simp [last', m', σ, τ]
  refine ⟨m', hm'_pos, hm'_le, A', hrook_A', hmax_le, ?_⟩
  rw [Matrix.growthFactor_eq_div, htrace, hlast_eq]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hmax_A'_pos hmax_le

private def kronMat {m n : ℕ} {K : Type*} [Mul K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m * n)) (Fin (m * n)) K :=
  (Matrix.kroneckerMap (· * ·) A B).reindex finProdFinEquiv finProdFinEquiv

private lemma kronMat_apply {m n : ℕ} {K : Type*} [Mul K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (i₁ j₁ : Fin m) (i₂ j₂ : Fin n) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ := by
  simp [kronMat]

private lemma finProdFinEquiv_val {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).val = p.2.val + n * p.1.val := rfl

private lemma finProdFinEquiv_le_iff {m n : ℕ} (a b : Fin m × Fin n) :
    finProdFinEquiv a ≤ finProdFinEquiv b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp only [Fin.le_def, finProdFinEquiv_val, Fin.lt_def, Fin.ext_iff]
  rcases lt_trichotomy a.1.val b.1.val with h | h | h
  · constructor
    · intro _; exact Or.inl h
    · intro _
      exact (calc a.2.val + n * a.1.val < n + n * a.1.val := Nat.add_lt_add_right a.2.isLt _
        _ = n * (a.1.val + 1) := by ring
        _ ≤ n * b.1.val := Nat.mul_le_mul_left n h
        _ ≤ b.2.val + n * b.1.val := Nat.le_add_left _ _).le
  · simp [h]
  · constructor
    · intro hle
      have hlt : b.2.val + n * b.1.val < a.2.val + n * a.1.val :=
        calc b.2.val + n * b.1.val < n + n * b.1.val := Nat.add_lt_add_right b.2.isLt _
          _ = n * (b.1.val + 1) := by ring
          _ ≤ n * a.1.val := Nat.mul_le_mul_left n h
          _ ≤ a.2.val + n * a.1.val := Nat.le_add_left _ _
      exact absurd hle (not_le_of_gt hlt)
    · rintro (h' | ⟨h', _⟩) <;> omega

private lemma geIter_submatrix_add_right {n' N M : ℕ} {K : Type*} [Field K] (hM : n' + N = M)
    (C : Matrix (Fin M) (Fin M) K) :
    ∀ s : ℕ,
      Matrix.geIter ((Matrix.geIter C n').submatrix (fun i : Fin N ↦ Fin.cast hM (Fin.natAdd n' i))
        (fun j : Fin N ↦ Fin.cast hM (Fin.natAdd n' j))) s =
      (Matrix.geIter C (n' + s)).submatrix (fun i : Fin N ↦ Fin.cast hM (Fin.natAdd n' i))
        (fun j : Fin N ↦ Fin.cast hM (Fin.natAdd n' j))
  | 0 => rfl
  | s + 1 => by
      have ih := geIter_submatrix_add_right hM C s
      rw [Matrix.geIter_succ, ih, ← add_assoc, Matrix.geIter_succ]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.geStep_apply]
      by_cases hs : s < N
      · have hns : n' + s < M := by omega
        have hpt : Fin.cast hM (Fin.natAdd n' ⟨s, hs⟩) = ⟨n' + s, hns⟩ := by
          ext; simp [Fin.natAdd]
        simp only [hs, hns, ↓reduceDIte, Fin.val_cast, Fin.val_natAdd,
          Nat.add_lt_add_iff_left]
        split_ifs
        · rw [hpt]
        · rfl
      · have hns : ¬ n' + s < M := by omega
        simp [hs, hns]

private lemma geIter_kronMat_of_le {m₀ n' : ℕ} {K : Type*} [Field K]
    (hn' : 0 < n') {A : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) K} {B : Matrix (Fin n') (Fin n') K}
    (hA00 : A 0 0 ≠ 0) (hpivB : Matrix.HasNonzeroPivots B) :
    ∀ t ≤ n',
      (∀ i₂ j₂ : Fin n',
        Matrix.geIter (kronMat A B) t (finProdFinEquiv (0, i₂)) (finProdFinEquiv (0, j₂)) =
          A 0 0 * Matrix.geIter B t i₂ j₂) ∧
      (∀ (j₁ : Fin (m₀ + 1)), 0 < j₁ → ∀ i₂ j₂ : Fin n', t ≤ i₂.val →
        Matrix.geIter (kronMat A B) t (finProdFinEquiv (0, i₂)) (finProdFinEquiv (j₁, j₂)) =
          if t ≤ j₂.val then A 0 j₁ * Matrix.geIter B t i₂ j₂ else 0) ∧
      (∀ (i₁ : Fin (m₀ + 1)), 0 < i₁ → ∀ i₂ j₂ : Fin n', t ≤ j₂.val →
        Matrix.geIter (kronMat A B) t (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (0, j₂)) =
          if t ≤ i₂.val then A i₁ 0 * Matrix.geIter B t i₂ j₂ else 0) ∧
      (∀ (i₁ j₁ : Fin (m₀ + 1)), 0 < i₁ → 0 < j₁ → ∀ i₂ j₂ : Fin n',
        Matrix.geIter (kronMat A B) t (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
          (A i₁ j₁ - A i₁ 0 * A 0 j₁ / A 0 0) * B i₂ j₂ +
            (A i₁ 0 * A 0 j₁ / A 0 0) *
              (if t ≤ i₂.val ∧ t ≤ j₂.val then Matrix.geIter B t i₂ j₂ else 0))
  | 0, _ =>
      ⟨fun i₂ j₂ ↦ kronMat_apply A B 0 0 i₂ j₂,
       fun j₁ _ i₂ j₂ _ ↦ by simp [kronMat_apply],
       fun i₁ _ i₂ j₂ _ ↦ by simp [kronMat_apply],
       fun i₁ j₁ _ _ i₂ j₂ ↦ by
         rw [Matrix.geIter_zero, kronMat_apply]
         simp only [Nat.zero_le, and_self, ↓reduceIte, Matrix.geIter_zero]
         ring⟩
  | t + 1, ht1 => by
      have ht : t < n' := ht1
      obtain ⟨ih1, ih2, ih3, ih4⟩ := geIter_kronMat_of_le hn' hA00 hpivB t ht.le
      have htn : t < (m₀ + 1) * n' :=
        lt_of_lt_of_le ht (Nat.le_mul_of_pos_left n' (Nat.succ_pos m₀))
      let tfin : Fin n' := ⟨t, ht⟩
      have hpt : (⟨t, htn⟩ : Fin ((m₀ + 1) * n')) = finProdFinEquiv ((0 : Fin (m₀ + 1)), tfin) := by
        ext; simp [tfin]
      have hlt_zero : ∀ r : Fin n',
          (t < (finProdFinEquiv ((0 : Fin (m₀ + 1)), r)).val) ↔ t < r.val := by
        intro r; simp
      have hlt_pos : ∀ (r : Fin (m₀ + 1)) (s : Fin n'),
          0 < r → t < (finProdFinEquiv (r, s)).val := by
        intro r s hr
        simp only [finProdFinEquiv_val]
        have hr1 : 1 ≤ r.val := Fin.lt_def.mp hr
        calc t < n' := ht
          _ = n' * 1 := (mul_one n').symm
          _ ≤ n' * r.val := Nat.mul_le_mul_left n' hr1
          _ ≤ s.val + n' * r.val := Nat.le_add_left _ _
      have hpB : Matrix.geIter B t tfin tfin ≠ 0 := hpivB tfin
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i₂ j₂
        rw [Matrix.geIter_succ, Matrix.geStep_apply, Matrix.geIter_succ, Matrix.geStep_apply]
        simp only [htn, ht, ↓reduceDIte, hlt_zero]
        split_ifs with hlt
        · rw [hpt, ih1 i₂ j₂, ih1 i₂ tfin, ih1 tfin j₂, ih1 tfin tfin]
          dsimp only [tfin] at hpB ⊢
          field_simp [hA00, hpB]
        · exact ih1 i₂ j₂
      · intro j₁ hj₁ i₂ j₂ hi₂
        rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := htn) _
          ((hlt_zero i₂).mpr hi₂) (hlt_pos j₁ j₂ hj₁)]
        rw [hpt, ih2 j₁ hj₁ i₂ j₂ (by omega), ih1 i₂ tfin, ih2 j₁ hj₁ tfin j₂ le_rfl, ih1 tfin tfin]
        rcases lt_trichotomy j₂.val t with hj₂ | hj₂ | hj₂
        · have hn1 : ¬ t ≤ j₂.val := not_le.mpr hj₂
          have hn2 : ¬ t + 1 ≤ j₂.val := by omega
          simp [hn1, hn2]
        · have h1 : t ≤ j₂.val := hj₂.ge
          have hn2 : ¬ t + 1 ≤ j₂.val := by omega
          have hj₂_fin : j₂ = tfin := Fin.ext hj₂
          simp only [h1, ↓reduceIte, hn2]
          rw [hj₂_fin]
          field_simp [hA00, hpB]
          ring
        · have h1 : t ≤ j₂.val := hj₂.le
          have h2 : t + 1 ≤ j₂.val := hj₂
          simp only [h1, h2, ↓reduceIte]
          rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt _ (by omega) hj₂]
          change _ = A 0 j₁ * (Matrix.geIter B t i₂ j₂ -
            Matrix.geIter B t i₂ tfin * Matrix.geIter B t tfin j₂ / Matrix.geIter B t tfin tfin)
          field_simp [hA00, hpB]
      · intro i₁ hi₁ i₂ j₂ hj₂
        rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := htn) _
          (hlt_pos i₁ i₂ hi₁) ((hlt_zero j₂).mpr hj₂)]
        rw [hpt, ih3 i₁ hi₁ i₂ j₂ (by omega), ih3 i₁ hi₁ i₂ tfin le_rfl, ih1 tfin j₂, ih1 tfin tfin]
        rcases lt_trichotomy i₂.val t with hi₂ | hi₂ | hi₂
        · have hn1 : ¬ t ≤ i₂.val := not_le.mpr hi₂
          have hn2 : ¬ t + 1 ≤ i₂.val := by omega
          simp [hn1, hn2]
        · have h1 : t ≤ i₂.val := hi₂.ge
          have hn2 : ¬ t + 1 ≤ i₂.val := by omega
          have hi₂_fin : i₂ = tfin := Fin.ext hi₂
          simp only [h1, ↓reduceIte, hn2]
          rw [hi₂_fin]
          field_simp [hA00, hpB]
          ring
        · have h1 : t ≤ i₂.val := hi₂.le
          have h2 : t + 1 ≤ i₂.val := hi₂
          simp only [h1, h2, ↓reduceIte]
          rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt _ hi₂ (by omega)]
          change _ = A i₁ 0 * (Matrix.geIter B t i₂ j₂ -
            Matrix.geIter B t i₂ tfin * Matrix.geIter B t tfin j₂ / Matrix.geIter B t tfin tfin)
          field_simp [hA00, hpB]
      · intro i₁ j₁ hi₁ hj₁ i₂ j₂
        rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := htn) _
          (hlt_pos i₁ i₂ hi₁) (hlt_pos j₁ j₂ hj₁)]
        rw [hpt, ih4 i₁ j₁ hi₁ hj₁ i₂ j₂, ih3 i₁ hi₁ i₂ tfin le_rfl, ih2 j₁ hj₁ tfin j₂ le_rfl,
          ih1 tfin tfin]
        by_cases hi₂ : t ≤ i₂.val <;> by_cases hj₂ : t ≤ j₂.val
        · rcases eq_or_lt_of_le hi₂ with hi₂_eq | hi₂_lt
          · have hnot : ¬ (t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val) := by omega
            simp only [hi₂, hj₂, and_self, ↓reduceIte, hnot]
            have hi₂_fin : i₂ = tfin := Fin.ext hi₂_eq.symm
            rw [hi₂_fin]
            field_simp [hA00, hpB]
            ring
          · rcases eq_or_lt_of_le hj₂ with hj₂_eq | hj₂_lt
            · have hnot : ¬ (t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val) := by omega
              simp only [hi₂, hj₂, and_self, ↓reduceIte, hnot]
              have hj₂_fin : j₂ = tfin := Fin.ext hj₂_eq.symm
              rw [hj₂_fin]
              field_simp [hA00, hpB]
              ring
            · have hboth : t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val := ⟨hi₂_lt, hj₂_lt⟩
              simp only [hi₂, hj₂, and_self, ↓reduceIte, hboth]
              rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt _ hi₂_lt hj₂_lt]
              change _ = _ + (A i₁ 0 * A 0 j₁ / A 0 0) * (Matrix.geIter B t i₂ j₂ -
                Matrix.geIter B t i₂ tfin * Matrix.geIter B t tfin j₂ / Matrix.geIter B t tfin tfin)
              field_simp [hA00, hpB]
              ring
        · have hnot1 : ¬ (t ≤ i₂.val ∧ t ≤ j₂.val) := by omega
          have hnot2 : ¬ (t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val) := by omega
          simp only [hnot1, hnot2, ↓reduceIte]
          simp only [hi₂, hj₂, ↓reduceIte]; ring
        · have hnot1 : ¬ (t ≤ i₂.val ∧ t ≤ j₂.val) := by omega
          have hnot2 : ¬ (t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val) := by omega
          simp only [hnot1, hnot2, ↓reduceIte]
          simp only [hi₂, hj₂, ↓reduceIte]; ring
        · have hnot1 : ¬ (t ≤ i₂.val ∧ t ≤ j₂.val) := by omega
          have hnot2 : ¬ (t + 1 ≤ i₂.val ∧ t + 1 ≤ j₂.val) := by omega
          simp only [hnot1, hnot2, ↓reduceIte]
          simp only [hi₂, hj₂, ↓reduceIte]; ring

private lemma kronMat_mem_rookPivotedSet {K : Type*} [NormedField K] :
    ∀ {m' n' : ℕ} (hm' : 0 < m') (hn' : 0 < n')
      {A : Matrix (Fin m') (Fin m') K} {B : Matrix (Fin n') (Fin n') K},
      A ∈ Matrix.rookPivotedSet m' (Set.univ : Set K) →
      B ∈ Matrix.rookPivotedSet n' (Set.univ : Set K) →
      kronMat A B ∈ Matrix.rookPivotedSet (m' * n') (Set.univ : Set K) ∧
        Matrix.geIter (kronMat A B) (m' * n' - 1)
            ⟨m' * n' - 1, Nat.sub_lt (Nat.mul_pos hm' hn') zero_lt_one⟩
            ⟨m' * n' - 1, Nat.sub_lt (Nat.mul_pos hm' hn') zero_lt_one⟩ =
          Matrix.geIter A (m' - 1) ⟨m' - 1, Nat.sub_lt hm' zero_lt_one⟩
              ⟨m' - 1, Nat.sub_lt hm' zero_lt_one⟩ *
            Matrix.geIter B (n' - 1) ⟨n' - 1, Nat.sub_lt hn' zero_lt_one⟩
              ⟨n' - 1, Nat.sub_lt hn' zero_lt_one⟩
  | 0, _, hm', _, _, _, _, _ => (Nat.not_lt_zero 0 hm').elim
  | 1, n', _, hn', A, B, hA, hB => by
      have hA00 : A 0 0 ≠ 0 := Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hA 0
      have hpivB := Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hB
      have hge := geIter_kronMat_of_le (m₀ := 0) hn' hA00 hpivB
      have hpivC : Matrix.HasNonzeroPivots (kronMat A B) := by
        intro k
        obtain ⟨⟨r, t⟩, rfl⟩ := finProdFinEquiv.surjective k
        have hr0 : r = 0 := Subsingleton.elim r 0
        subst hr0
        have hval : (finProdFinEquiv ((0 : Fin 1), t)).val = t.val := by simp
        rw [hval, (hge t.val t.isLt.le).1 t t]
        exact mul_ne_zero hA00 (hpivB t)
      have hrook : kronMat A B ∈ Matrix.rookPivotedSet (1 * n') (Set.univ : Set K) := by
        refine ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpivC).ne_zero, fun _ _ ↦ Set.mem_univ _,
          fun k ↦ ?_⟩
        obtain ⟨⟨rk, tk⟩, rfl⟩ := finProdFinEquiv.surjective k
        have hrk : rk = 0 := Subsingleton.elim rk 0
        subst hrk
        have hval : (finProdFinEquiv ((0 : Fin 1), tk)).val = tk.val := by simp
        refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
        · obtain ⟨⟨ri, ti⟩, rfl⟩ := finProdFinEquiv.surjective i
          have hri : ri = 0 := Subsingleton.elim ri 0
          subst hri
          rw [hval, (hge tk.val tk.isLt.le).1 ti tk, (hge tk.val tk.isLt.le).1 tk tk,
            norm_mul, norm_mul]
          have htik : tk ≤ ti := by
            rcases (finProdFinEquiv_le_iff (0, tk) (0, ti)).mp hik with h | ⟨_, h⟩
            · exact absurd h (lt_irrefl 0)
            · exact h
          exact mul_le_mul_of_nonneg_left ((hB.2.2 tk).1 ti htik) (norm_nonneg _)
        · obtain ⟨⟨rj, tj⟩, rfl⟩ := finProdFinEquiv.surjective j
          have hrj : rj = 0 := Subsingleton.elim rj 0
          subst hrj
          rw [hval, (hge tk.val tk.isLt.le).1 tk tj, (hge tk.val tk.isLt.le).1 tk tk,
            norm_mul, norm_mul]
          have htkj : tk ≤ tj := by
            rcases (finProdFinEquiv_le_iff (0, tk) (0, tj)).mp hkj with h | ⟨_, h⟩
            · exact absurd h (lt_irrefl 0)
            · exact h
          exact mul_le_mul_of_nonneg_left ((hB.2.2 tk).2 tj htkj) (norm_nonneg _)
      refine ⟨hrook, ?_⟩
      let lastB : Fin n' := ⟨n' - 1, Nat.sub_lt hn' zero_lt_one⟩
      have hlast : (⟨1 * n' - 1, Nat.sub_lt (Nat.mul_pos Nat.one_pos hn') zero_lt_one⟩ :
          Fin (1 * n')) = finProdFinEquiv (0, lastB) := by
        ext; simp [lastB]
      rw [hlast, show 1 * n' - 1 = n' - 1 by simp, (hge (n' - 1) (Nat.sub_le n' 1)).1 lastB lastB]
      rfl
  | m₀ + 2, n', _, hn', A, B, hA, hB => by
      have hA00 : A 0 0 ≠ 0 := Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hA 0
      have hpivB := Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hB
      have hge := geIter_kronMat_of_le (m₀ := m₀ + 1) hn' hA00 hpivB
      let S := Matrix.schurComplement0 A
      have hS_mem : S ∈ Matrix.rookPivotedSet (m₀ + 1) (Set.univ : Set K) :=
        Matrix.schurComplement0_mem_rookPivotedSet hA
      obtain ⟨hT_mem, hT_last⟩ := kronMat_mem_rookPivotedSet (Nat.succ_pos m₀) hn' hS_mem hB
      have hpivT := Matrix.hasNonzeroPivots_of_mem_rookPivotedSet hT_mem
      have hM : n' + (m₀ + 1) * n' = (m₀ + 2) * n' := by ring
      let emb : Fin ((m₀ + 1) * n') → Fin ((m₀ + 2) * n') := fun x ↦ Fin.cast hM (Fin.natAdd n' x)
      have hemb_apply : ∀ (i₁' : Fin (m₀ + 1)) (i₂ : Fin n'),
          emb (finProdFinEquiv (i₁', i₂)) = finProdFinEquiv (i₁'.succ, i₂) := by
        intro i₁' i₂
        ext
        simp only [emb, Fin.val_cast, Fin.val_natAdd, finProdFinEquiv_val, Fin.val_succ]
        ring
      have hT_eq : (Matrix.geIter (kronMat A B) n').submatrix emb emb = kronMat S B := by
        ext p q
        obtain ⟨⟨i₁', i₂⟩, rfl⟩ := finProdFinEquiv.surjective p
        obtain ⟨⟨j₁', j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
        dsimp [S]
        rw [hemb_apply, hemb_apply,
          (hge n' le_rfl).2.2.2 i₁'.succ j₁'.succ (Fin.succ_pos i₁') (Fin.succ_pos j₁') i₂ j₂,
          kronMat_apply, Matrix.schurComplement0_apply]
        have hnot : ¬ (n' ≤ i₂.val ∧ n' ≤ j₂.val) := fun h ↦ absurd h.1 (not_le.mpr i₂.isLt)
        simp [hnot]
      have hiter_T : ∀ (s : ℕ) (x y : Fin ((m₀ + 1) * n')),
          Matrix.geIter (kronMat S B) s x y =
            Matrix.geIter (kronMat A B) (n' + s) (emb x) (emb y) :=
        fun s x y ↦ by
          have h := congrFun (congrFun (by rw [← hT_eq, geIter_submatrix_add_right hM] :
            Matrix.geIter (kronMat S B) s =
              (Matrix.geIter (kronMat A B) (n' + s)).submatrix emb emb) x) y
          simpa using h
      have hpivC : Matrix.HasNonzeroPivots (kronMat A B) := by
        intro k
        obtain ⟨⟨rk, tk⟩, rfl⟩ := finProdFinEquiv.surjective k
        cases rk using Fin.cases with
        | zero =>
            have hval : (finProdFinEquiv ((0 : Fin (m₀ + 2)), tk)).val = tk.val := by simp
            rw [hval, (hge tk.val tk.isLt.le).1 tk tk]
            exact mul_ne_zero hA00 (hpivB tk)
        | succ rk' =>
            let k' : Fin ((m₀ + 1) * n') := finProdFinEquiv (rk', tk)
            have hk_emb : finProdFinEquiv (rk'.succ, tk) = emb k' := (hemb_apply rk' tk).symm
            have hval : (finProdFinEquiv (rk'.succ, tk)).val = n' + k'.val := by
              rw [hk_emb]; simp [emb]
            rw [hval, hk_emb, ← hiter_T k'.val k' k']
            exact hpivT k'
      have hrookC : kronMat A B ∈ Matrix.rookPivotedSet ((m₀ + 2) * n') (Set.univ : Set K) := by
        refine ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpivC).ne_zero, fun _ _ ↦ Set.mem_univ _,
          fun k ↦ ?_⟩
        obtain ⟨⟨rk, tk⟩, rfl⟩ := finProdFinEquiv.surjective k
        cases rk using Fin.cases with
        | zero =>
            have hval : (finProdFinEquiv ((0 : Fin (m₀ + 2)), tk)).val = tk.val := by simp
            refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
            · obtain ⟨⟨ri, ti⟩, rfl⟩ := finProdFinEquiv.surjective i
              rw [hval, (hge tk.val tk.isLt.le).1 tk tk]
              cases ri using Fin.cases with
              | zero =>
                  have htik : tk ≤ ti := by
                    rcases (finProdFinEquiv_le_iff (0, tk) (0, ti)).mp hik with h | ⟨_, h⟩
                    · exact absurd h (lt_irrefl 0)
                    · exact h
                  rw [(hge tk.val tk.isLt.le).1 ti tk, norm_mul, norm_mul]
                  exact mul_le_mul_of_nonneg_left ((hB.2.2 tk).1 ti htik) (norm_nonneg _)
              | succ ri' =>
                  rw [(hge tk.val tk.isLt.le).2.2.1 ri'.succ (Fin.succ_pos ri') ti tk le_rfl]
                  split_ifs with hle
                  · rw [norm_mul, norm_mul]
                    exact mul_le_mul ((hA.2.2 0).1 ri'.succ (Fin.zero_le _))
                      ((hB.2.2 tk).1 ti (Fin.le_def.mpr hle)) (norm_nonneg _) (norm_nonneg _)
                  · simp only [norm_zero]; positivity
            · obtain ⟨⟨rj, tj⟩, rfl⟩ := finProdFinEquiv.surjective j
              rw [hval, (hge tk.val tk.isLt.le).1 tk tk]
              cases rj using Fin.cases with
              | zero =>
                  have htkj : tk ≤ tj := by
                    rcases (finProdFinEquiv_le_iff (0, tk) (0, tj)).mp hkj with h | ⟨_, h⟩
                    · exact absurd h (lt_irrefl 0)
                    · exact h
                  rw [(hge tk.val tk.isLt.le).1 tk tj, norm_mul, norm_mul]
                  exact mul_le_mul_of_nonneg_left ((hB.2.2 tk).2 tj htkj) (norm_nonneg _)
              | succ rj' =>
                  rw [(hge tk.val tk.isLt.le).2.1 rj'.succ (Fin.succ_pos rj') tk tj le_rfl]
                  split_ifs with hle
                  · rw [norm_mul, norm_mul]
                    exact mul_le_mul ((hA.2.2 0).2 rj'.succ (Fin.zero_le _))
                      ((hB.2.2 tk).2 tj (Fin.le_def.mpr hle)) (norm_nonneg _) (norm_nonneg _)
                  · simp only [norm_zero]; positivity
        | succ rk' =>
            let k' : Fin ((m₀ + 1) * n') := finProdFinEquiv (rk', tk)
            have hk_emb : finProdFinEquiv (rk'.succ, tk) = emb k' := (hemb_apply rk' tk).symm
            have hval : (finProdFinEquiv (rk'.succ, tk)).val = n' + k'.val := by
              rw [hk_emb]; simp [emb]
            refine ⟨fun i hik ↦ ?_, fun j hkj ↦ ?_⟩
            · obtain ⟨⟨ri, ti⟩, rfl⟩ := finProdFinEquiv.surjective i
              rcases (finProdFinEquiv_le_iff (rk'.succ, tk) (ri, ti)).mp hik with hlt | ⟨heq, hle⟩
              · cases ri using Fin.cases with
                | zero => exact (Fin.not_lt_zero _ hlt).elim
                | succ ri' =>
                    let i' : Fin ((m₀ + 1) * n') := finProdFinEquiv (ri', ti)
                    have hi_emb : finProdFinEquiv (ri'.succ, ti) = emb i' :=
                      (hemb_apply ri' ti).symm
                    have hki' : k' ≤ i' := (finProdFinEquiv_le_iff (rk', tk) (ri', ti)).mpr
                      (Or.inl (Fin.succ_lt_succ_iff.mp hlt))
                    rw [hval, hk_emb, hi_emb, ← hiter_T k'.val i' k', ← hiter_T k'.val k' k']
                    exact (hT_mem.2.2 k').1 i' hki'
              · dsimp only at heq hle
                rw [← heq]
                let i' : Fin ((m₀ + 1) * n') := finProdFinEquiv (rk', ti)
                have hi_emb : finProdFinEquiv (rk'.succ, ti) = emb i' :=
                  (hemb_apply rk' ti).symm
                have hki' : k' ≤ i' := (finProdFinEquiv_le_iff (rk', tk) (rk', ti)).mpr
                  (Or.inr ⟨rfl, hle⟩)
                rw [hval, hk_emb, hi_emb, ← hiter_T k'.val i' k', ← hiter_T k'.val k' k']
                exact (hT_mem.2.2 k').1 i' hki'
            · obtain ⟨⟨rj, tj⟩, rfl⟩ := finProdFinEquiv.surjective j
              rcases (finProdFinEquiv_le_iff (rk'.succ, tk) (rj, tj)).mp hkj with hlt | ⟨heq, hle⟩
              · cases rj using Fin.cases with
                | zero => exact (Fin.not_lt_zero _ hlt).elim
                | succ rj' =>
                    let j' : Fin ((m₀ + 1) * n') := finProdFinEquiv (rj', tj)
                    have hj_emb : finProdFinEquiv (rj'.succ, tj) = emb j' :=
                      (hemb_apply rj' tj).symm
                    have hkj' : k' ≤ j' := (finProdFinEquiv_le_iff (rk', tk) (rj', tj)).mpr
                      (Or.inl (Fin.succ_lt_succ_iff.mp hlt))
                    rw [hval, hk_emb, hj_emb, ← hiter_T k'.val k' j', ← hiter_T k'.val k' k']
                    exact (hT_mem.2.2 k').2 j' hkj'
              · dsimp only at heq hle
                rw [← heq]
                let j' : Fin ((m₀ + 1) * n') := finProdFinEquiv (rk', tj)
                have hj_emb : finProdFinEquiv (rk'.succ, tj) = emb j' :=
                  (hemb_apply rk' tj).symm
                have hkj' : k' ≤ j' := (finProdFinEquiv_le_iff (rk', tk) (rk', tj)).mpr
                  (Or.inr ⟨rfl, hle⟩)
                rw [hval, hk_emb, hj_emb, ← hiter_T k'.val k' j', ← hiter_T k'.val k' k']
                exact (hT_mem.2.2 k').2 j' hkj'
      refine ⟨hrookC, ?_⟩
      let lastT : Fin ((m₀ + 1) * n') :=
        ⟨(m₀ + 1) * n' - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos m₀) hn') zero_lt_one⟩
      let lastC : Fin ((m₀ + 2) * n') :=
        ⟨(m₀ + 2) * n' - 1, Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn') zero_lt_one⟩
      have hlastC : lastC = emb lastT := by
        ext
        simp only [lastC, lastT, emb, Fin.val_cast, Fin.val_natAdd]
        have hpos : 1 ≤ (m₀ + 1) * n' := Nat.mul_pos (Nat.succ_pos m₀) hn'
        omega
      have hstep_idx : (m₀ + 2) * n' - 1 = n' + ((m₀ + 1) * n' - 1) := by
        have hpos : 1 ≤ (m₀ + 1) * n' := Nat.mul_pos (Nat.succ_pos m₀) hn'
        omega
      change Matrix.geIter (kronMat A B) ((m₀ + 2) * n' - 1) lastC lastC = _
      rw [hlastC, hstep_idx, ← hiter_T ((m₀ + 1) * n' - 1) lastT lastT, hT_last]
      have hS_last : Matrix.geIter S m₀ ⟨m₀, Nat.lt_succ_self m₀⟩ ⟨m₀, Nat.lt_succ_self m₀⟩ =
          Matrix.geIter A (m₀ + 1) ⟨m₀ + 1, Nat.lt_succ_self (m₀ + 1)⟩
            ⟨m₀ + 1, Nat.lt_succ_self (m₀ + 1)⟩ := by
        rw [Matrix.geIter_submatrix_succ]; rfl
      simp [S, hS_last]

private lemma geMaxNorm_kronMat_le {m n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix.geMaxNorm (kronMat A B) ≤ Matrix.geMaxNorm A * Matrix.geMaxNorm B := by
  refine (Matrix.geMaxNorm_le_iff
    (mul_nonneg (Matrix.geMaxNorm_nonneg A) (Matrix.geMaxNorm_nonneg B))).mpr fun i j ↦ ?_
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [kronMat_apply, norm_mul]
  exact mul_le_mul (Matrix.norm_apply_le_geMaxNorm A i₁ j₁)
    (Matrix.norm_apply_le_geMaxNorm B i₂ j₂) (norm_nonneg _) (Matrix.geMaxNorm_nonneg A)

/-- Supermultiplicativity of the worst-case rook-pivoting growth factor:
`g[RP_m(K)] * g[RP_n(K)] ≤ g[RP_{m * n}(K)]` for all `m, n : ℕ`. -/
theorem rp_extrap_mul {K : Type*} [RCLike K] (m n : ℕ) :
    Matrix.growthFactorSup (Matrix.rookPivotedSet m (Set.univ : Set K)) *
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet (m * n) (Set.univ : Set K)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Matrix.growthFactorSup (Matrix.rookPivotedSet 0 (Set.univ : Set K)) = 0 := by
      refine le_antisymm (Matrix.growthFactorSup_le le_rfl fun A _ ↦ ?_)
        (Matrix.growthFactorSup_nonneg _)
      have hA0 : A = 0 := Subsingleton.elim _ _
      subst hA0; simp
    rw [h0, zero_mul]
    exact Matrix.growthFactorSup_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Matrix.growthFactorSup (Matrix.rookPivotedSet 0 (Set.univ : Set K)) = 0 := by
      refine le_antisymm (Matrix.growthFactorSup_le le_rfl fun B _ ↦ ?_)
        (Matrix.growthFactorSup_nonneg _)
      have hB0 : B = 0 := Subsingleton.elim _ _
      subst hB0; simp
    rw [h0, mul_zero]
    exact Matrix.growthFactorSup_nonneg _
  let R : ℝ := Matrix.growthFactorSup (Matrix.rookPivotedSet (m * n) (Set.univ : Set K))
  have hAB : ∀ A ∈ Matrix.rookPivotedSet m (Set.univ : Set K),
      ∀ B ∈ Matrix.rookPivotedSet n (Set.univ : Set K),
      Matrix.growthFactor A * Matrix.growthFactor B ≤ R := by
    intro A hA B hB
    obtain ⟨m', hm'_pos, hm'_le, A', hA', _, hgf_A⟩ :=
      exists_lastPivot_reduction_rookPivotedSet hm hA
    obtain ⟨n', hn'_pos, hn'_le, B', hB', _, hgf_B⟩ :=
      exists_lastPivot_reduction_rookPivotedSet hn hB
    obtain ⟨hC_mem, hC_last⟩ := kronMat_mem_rookPivotedSet hm'_pos hn'_pos hA' hB'
    let C := kronMat A' B'
    have hCne : C ≠ 0 := fun h0 ↦ hC_mem.1 (by
      dsimp [C] at h0
      rw [h0]; exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, Nat.mul_pos hm'_pos hn'_pos⟩
        fun _ ↦ rfl)
    have hC_pos : 0 < Matrix.geMaxNorm C := (Matrix.geMaxNorm_pos_iff C).mpr hCne
    let lastA : Fin m' := ⟨m' - 1, Nat.sub_lt hm'_pos zero_lt_one⟩
    let lastB : Fin n' := ⟨n' - 1, Nat.sub_lt hn'_pos zero_lt_one⟩
    let lastC : Fin (m' * n') := ⟨m' * n' - 1, Nat.sub_lt (Nat.mul_pos hm'_pos hn'_pos) zero_lt_one⟩
    have hgf_prod : Matrix.growthFactor A * Matrix.growthFactor B ≤
        ‖Matrix.geIter C (m' * n' - 1) lastC lastC‖ / Matrix.geMaxNorm C := by
      calc Matrix.growthFactor A * Matrix.growthFactor B
          ≤ (‖Matrix.geIter A' (m' - 1) lastA lastA‖ / Matrix.geMaxNorm A') *
              (‖Matrix.geIter B' (n' - 1) lastB lastB‖ / Matrix.geMaxNorm B') :=
            mul_le_mul hgf_A hgf_B (Matrix.growthFactor_nonneg B)
              (div_nonneg (norm_nonneg _) (Matrix.geMaxNorm_nonneg _))
        _ = ‖Matrix.geIter C (m' * n' - 1) lastC lastC‖ /
              (Matrix.geMaxNorm A' * Matrix.geMaxNorm B') := by
            rw [hC_last, norm_mul]; ring
        _ ≤ ‖Matrix.geIter C (m' * n' - 1) lastC lastC‖ / Matrix.geMaxNorm C :=
            div_le_div_of_nonneg_left (norm_nonneg _) hC_pos (geMaxNorm_kronMat_le A' B')
    have hgf_C : ‖Matrix.geIter C (m' * n' - 1) lastC lastC‖ / Matrix.geMaxNorm C ≤
        Matrix.growthFactor C := Matrix.le_growthFactor_of_entry C (m' * n' - 1) lastC lastC
    exact le_trans (le_trans hgf_prod hgf_C)
      (le_trans (Matrix.le_growthFactorSup (bddAbove_growthFactor_rookPivotedSet _ _) hC_mem)
        (rp_extrap_mono (Nat.mul_le_mul hm'_le hn'_le)))
  have h1n : 1 ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) :=
    one_le_growthFactorSup_rookPivotedSet hn
  have hB_bound : ∀ A ∈ Matrix.rookPivotedSet m (Set.univ : Set K),
      Matrix.growthFactor A *
        Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) ≤ R := by
    intro A hA
    have hAne : A ≠ 0 := fun h0 ↦ hA.1 (by
      rw [h0]; exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm⟩ fun _ ↦ rfl)
    have hgf_pos : 0 < Matrix.growthFactor A :=
      lt_of_lt_of_le zero_lt_one (Matrix.one_le_growthFactor hm hAne)
    refine (le_div_iff₀' hgf_pos).mp (Matrix.growthFactorSup_le
      (div_nonneg (Matrix.growthFactorSup_nonneg _) hgf_pos.le) fun B hB ↦ ?_)
    exact (le_div_iff₀' hgf_pos).mpr (hAB A hA B hB)
  have hgn_pos : 0 < Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) :=
    lt_of_lt_of_le zero_lt_one h1n
  refine (le_div_iff₀ hgn_pos).mp (Matrix.growthFactorSup_le
    (div_nonneg (Matrix.growthFactorSup_nonneg _) hgn_pos.le) fun A hA ↦ ?_)
  exact (le_div_iff₀ hgn_pos).mpr (hB_bound A hA)

end ExtrapolationMonoAndMul

/-! ### Section 3: Power Extrapolation and Conditional Superlinear Lower Bound -/

section PowerAndGrowth

private lemma growthFactorSup_rookPivotedSet_pow_le {K : Type*} [RCLike K] (k : ℕ) :
    ∀ m : ℕ,
      Matrix.growthFactorSup (Matrix.rookPivotedSet k (Set.univ : Set K)) ^ m ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet (k ^ m) (Set.univ : Set K))
  | 0 => by
      simpa using one_le_growthFactorSup_rookPivotedSet (K := K) (n := 1) zero_lt_one
  | m + 1 => by
      rw [pow_succ, pow_succ]
      exact le_trans
        (mul_le_mul_of_nonneg_right (growthFactorSup_rookPivotedSet_pow_le k m)
          (Matrix.growthFactorSup_nonneg _))
        (rp_extrap_mul (k ^ m) k)

/-- Power extrapolation for rook pivoting (repaired with `2 ≤ k`, `0 ≤ α`, `1 ≤ n`):
if `k ^ α ≤ g[RP_k(K)]`, then `k ^ (-α) * n ^ α ≤ g[RP_n(K)]`. -/
theorem rp_extrap_pow {K : Type*} [RCLike K] {k n : ℕ} {α : ℝ}
    (hk : 2 ≤ k) (hα : 0 ≤ α) (hn : 1 ≤ n)
    (hg : (k : ℝ) ^ α ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet k (Set.univ : Set K))) :
    (k : ℝ) ^ (-α) * (n : ℝ) ^ α ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hnk : n ≤ k
  · have hdiv_le : (n : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hnk)
    have hpow_le : ((n : ℝ) / k) ^ α ≤ 1 :=
      Real.rpow_le_one (div_nonneg hn_pos.le hk_pos.le) hdiv_le hα
    have heq : (k : ℝ) ^ (-α) * (n : ℝ) ^ α = ((n : ℝ) / k) ^ α := by
      rw [Real.rpow_neg hk_pos.le, mul_comm, ← div_eq_mul_inv,
        Real.div_rpow hn_pos.le hk_pos.le]
    rw [heq]
    exact le_trans hpow_le (one_le_growthFactorSup_rookPivotedSet hn)
  · let ℓ : ℕ := Nat.log k n
    have hpow_le : k ^ ℓ ≤ n := Nat.pow_log_le_self k (Nat.ne_of_gt hn)
    have hlt_pow : n < k ^ (ℓ + 1) := Nat.lt_pow_succ_log_self hk n
    have h1 : ((k : ℝ) ^ α) ^ ℓ ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) := by
      calc ((k : ℝ) ^ α) ^ ℓ
          ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet k (Set.univ : Set K)) ^ ℓ :=
            pow_le_pow_left₀ (Real.rpow_nonneg hk_pos.le α) hg ℓ
        _ ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet (k ^ ℓ) (Set.univ : Set K)) :=
            growthFactorSup_rookPivotedSet_pow_le k ℓ
        _ ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) :=
            rp_extrap_mono hpow_le
    have h2 : (n : ℝ) ^ α ≤ (k : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α) := by
      have hcast : (n : ℝ) ≤ (k : ℝ) ^ (ℓ + 1) := by exact_mod_cast hlt_pow.le
      calc (n : ℝ) ^ α ≤ ((k : ℝ) ^ (ℓ + 1)) ^ α :=
            Real.rpow_le_rpow hn_pos.le hcast hα
        _ = ((k : ℝ) ^ ((ℓ + 1 : ℕ) : ℝ)) ^ α := by rw [Real.rpow_natCast]
        _ = (k : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α) := by
            rw [← Real.rpow_mul hk_pos.le]
    have h3 : (k : ℝ) ^ (-α) * (k : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α) = ((k : ℝ) ^ α) ^ ℓ := by
      rw [← Real.rpow_add hk_pos]
      have hexp : -α + ((ℓ + 1 : ℕ) : ℝ) * α = α * (ℓ : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_mul hk_pos.le, Real.rpow_natCast]
    calc (k : ℝ) ^ (-α) * (n : ℝ) ^ α
        ≤ (k : ℝ) ^ (-α) * (k : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * α) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hk_pos.le (-α))
      _ = ((k : ℝ) ^ α) ^ ℓ := h3
      _ ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) := h1

private lemma rpow_48_lt : (48 : ℝ) ^ (1.669 : ℝ) < 640.4861 := by
  have hpart1 : (48 : ℝ) ^ (2 / 3 : ℝ) < 13.208 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    calc ((48 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)
        = (48 : ℝ) ^ ((2 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (48 : ℝ) ^ (2 : ℝ) := by norm_num
      _ = 2304 := by norm_num
      _ < (13.208 : ℝ) ^ 3 := by norm_num
  have hpart2 : (48 : ℝ) ^ (7 / 3000 : ℝ) < 1.01 := by
    have h64 : (48 : ℝ) ^ (7 / 3000 : ℝ) ≤ (64 : ℝ) ^ (7 / 3000 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : (64 : ℝ) ^ (7 / 3000 : ℝ) = (2 : ℝ) ^ (7 / 500 : ℝ) := by
      calc (64 : ℝ) ^ (7 / 3000 : ℝ)
          = ((2 : ℝ) ^ (6 : ℕ)) ^ (7 / 3000 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ ((6 : ℕ) : ℝ)) ^ (7 / 3000 : ℝ) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ (((6 : ℕ) : ℝ) * (7 / 3000 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (7 / 500 : ℝ) := by norm_num
    have hpow : (2 : ℝ) ^ (7 / 500 : ℝ) < 1.01 := by
      refine lt_of_pow_lt_pow_left₀ 500 (by norm_num) ?_
      have hb1 : (1.051 : ℝ) < (1.01 : ℝ) ^ 5 := by norm_num
      have hb2 : (1.282 : ℝ) < (1.051 : ℝ) ^ 5 := by norm_num
      have hb3 : (2.69 : ℝ) < (1.282 : ℝ) ^ 4 := by norm_num
      have hb4 : (128 : ℝ) < (2.69 : ℝ) ^ 5 := by norm_num
      have h500 : (128 : ℝ) < (1.01 : ℝ) ^ 500 := by
        calc (128 : ℝ) < (2.69 : ℝ) ^ 5 := hb4
          _ < ((1.282 : ℝ) ^ 4) ^ 5 := by gcongr
          _ = (1.282 : ℝ) ^ 20 := by rw [← pow_mul]
          _ < ((1.051 : ℝ) ^ 5) ^ 20 := by gcongr
          _ = (1.051 : ℝ) ^ 100 := by rw [← pow_mul]
          _ < ((1.01 : ℝ) ^ 5) ^ 100 := by gcongr
          _ = (1.01 : ℝ) ^ 500 := by rw [← pow_mul]
      calc ((2 : ℝ) ^ (7 / 500 : ℝ)) ^ (500 : ℕ)
          = (2 : ℝ) ^ ((7 / 500 : ℝ) * ((500 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (7 : ℝ) := by norm_num
        _ = 128 := by norm_num
        _ < (1.01 : ℝ) ^ 500 := h500
    exact lt_of_le_of_lt h64 (h2 ▸ hpow)
  have hsplit : (48 : ℝ) ^ (1.669 : ℝ) =
      (48 : ℝ) * (48 : ℝ) ^ (2 / 3 : ℝ) * (48 : ℝ) ^ (7 / 3000 : ℝ) := by
    have hexp : (1.669 : ℝ) = (1 + 2 / 3 : ℝ) + 7 / 3000 := by norm_num
    rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hsplit]
  calc (48 : ℝ) * (48 : ℝ) ^ (2 / 3 : ℝ) * (48 : ℝ) ^ (7 / 3000 : ℝ)
      < 48 * 13.208 * 1.01 := by
        have hmul1 : (48 : ℝ) * (48 : ℝ) ^ (2 / 3 : ℝ) < 48 * 13.208 := by gcongr
        exact mul_lt_mul hmul1 hpart2.le (by positivity) (by norm_num)
    _ < 640.4861 := by norm_num

/-- Superlinear lower bound on the rook-pivoting growth factor over `ℝ`:
assuming any verified bound `640.4861 < g[RP_48(ℝ)]`, every dimension `1 ≤ n` satisfies
`(1 / 641) * n ^ 1.669 < g[RP_n(ℝ)]`. -/
theorem rp_growth_of_bound (n : ℕ) (hn : 1 ≤ n)
    (h48 : (640.4861 : ℝ) < Matrix.growthFactorSup (Matrix.rookPivotedSet 48 (Set.univ : Set ℝ))) :
    (1 / 641 : ℝ) * (n : ℝ) ^ (1.669 : ℝ) <
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set ℝ)) := by
  have h48_pow : (48 : ℝ) ^ (1.669 : ℝ) < 640.4861 := rpow_48_lt
  have h48_pos : 0 < (48 : ℝ) ^ (1.669 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hn48 : n < 48
  · have hcast : (n : ℝ) ≤ 48 := by exact_mod_cast hn48.le
    have hpow_lt : (n : ℝ) ^ (1.669 : ℝ) < 641 :=
      lt_of_le_of_lt (le_trans (Real.rpow_le_rpow hn_pos.le hcast (by norm_num)) h48_pow.le)
        (by norm_num)
    calc (1 / 641 : ℝ) * (n : ℝ) ^ (1.669 : ℝ)
        < (1 / 641 : ℝ) * 641 := by gcongr
      _ = 1 := by norm_num
      _ ≤ Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set ℝ)) :=
          one_le_growthFactorSup_rookPivotedSet hn
  · have hg48 : (48 : ℝ) ^ (1.669 : ℝ) ≤
        Matrix.growthFactorSup (Matrix.rookPivotedSet 48 (Set.univ : Set ℝ)) :=
      (lt_trans h48_pow h48).le
    have hextrap := rp_extrap_pow (K := ℝ) (k := 48) (n := n) (α := 1.669)
      (by decide) (by norm_num) hn hg48
    have hinv : (1 / 641 : ℝ) < (48 : ℝ) ^ (-1.669 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_strictAnti₀ h48_pos (lt_trans h48_pow (by norm_num))
    have hnpow_pos : 0 < (n : ℝ) ^ (1.669 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hinv hnpow_pos) hextrap

/-- Unconditional superlinear lower bound on the rook-pivoting growth factor over `ℝ`:
`(1 / 641) * n ^ 1.669 < g[RP_n(ℝ)]` for every `1 ≤ n`, proved under standard Lean axioms by
combining `prop_rook_lowerbound` with `rp_extrap_pow`. -/
theorem rp_growth (n : ℕ) (hn : 1 ≤ n) :
    (1 / 641 : ℝ) * (n : ℝ) ^ (1.669 : ℝ) <
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set ℝ)) :=
  rp_growth_of_bound n hn prop_rook_lowerbound

/-- Unconditional non-vacuity witness for `rp_extrap_pow` at `k = 2` and `α = 1`. -/
theorem rp_extrap_pow_witness {K : Type*} [RCLike K] {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 : ℝ) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet n (Set.univ : Set K)) := by
  refine rp_extrap_pow (K := K) (k := 2) (n := n) (α := 1) le_rfl zero_le_one hn ?_
  have hcp : Matrix.growthFactorSup (Matrix.completePivotedSet 2 (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.rookPivotedSet 2 (Set.univ : Set K)) :=
    Matrix.growthFactorSup_le (Matrix.growthFactorSup_nonneg _) fun A hA ↦
      Matrix.le_growthFactorSup (bddAbove_growthFactor_rookPivotedSet (K := K) 2 Set.univ)
        (Matrix.completePivotedSet_subset_rookPivotedSet 2 Set.univ hA)
  have h2 : (2 : ℝ) ≤ Matrix.growthFactorSup (Matrix.completePivotedSet 2 (Set.univ : Set K)) :=
    Matrix.two_le_growthFactorSup_completePivotedSet (by decide)
  simpa using le_trans h2 hcp

end PowerAndGrowth

end Papers.arxiv_2303_04892
