module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.Defs
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Multilinear Smoothness, Joint Quantum Pinsker, and the `(3MW)` Template Inequality

This module establishes the regularity and mirror-descent foundations built on `Defs.lean` for
`arXiv:2311.02423v1`:

1. **Multilinear subset expansion, game regularity bounds, and zero-sum regret identity**
   (`Body/Prelims.tex:177-191`, `Appendix/App-BMMW.tex:80-128, 220-239`):
   exact powerset expansion `tensorProfile_add_eq_sum_powerset` and
   `QuantumGame.expectedPayoff_add_eq_sum_powerset`, hybrid tensor telescoping
   `norm_tensorProfile_sub_le`, existence of observable/payoff bound `B`, Lipschitz constant
   `Lip`, and gradient-Lipschitz constant `L` (`QuantumGame.exists_payoff_bounds`), and the
   exact zero-sum ergodic duality-gap identity
   (`QuantumGame.IsZeroSum.anchoredGap_ergodicAvg_eq`).
2. **Joint quantum relative entropy and Frobenius Quantum Pinsker** (`Appendix/App-Aux.tex`,
   Lemma A.2 `\label{lem:strong-conv}`): `jointRealRelativeEntropy`, nonnegativity, and
   `1 / 2 * ‖P - X‖ ^ 2 ≤ jointRealRelativeEntropy P X`.
3. **Normalized matrix-exponential map, `(3MW)` recursion, and Lemma 1** (`Body/MMW.tex`,
   `Body/Estimates.tex`, `Body/BMMW.tex`): `mmwMap` (`1`-Lipschitz in Frobenius norm and
   invariant under real
   identity shifts), `jointMmwMap`, `mmwDualSeq`, `mmwPrimalSeq`, `ergodicAvg`, and the
   feedback-agnostic one-step template inequality `jointRealRelativeEntropy_mmwPrimalSeq_succ_le`.

## Main declarations

- `Papers.arxiv_2311_02423.tensorProfile_add_eq_sum_powerset`,
  `Papers.arxiv_2311_02423.QuantumGame.expectedPayoff_add_eq_sum_powerset`,
  `Papers.arxiv_2311_02423.QuantumGame.exists_payoff_bounds`,
  `Papers.arxiv_2311_02423.QuantumGame.IsZeroSum.anchoredGap_eq_sum_re_trace`,
  `Papers.arxiv_2311_02423.QuantumGame.IsZeroSum.anchoredGap_ergodicAvg_eq`.
- `Papers.arxiv_2311_02423.jointRealRelativeEntropy`,
  `Papers.arxiv_2311_02423.half_norm_sub_sq_le_jointRealRelativeEntropy`.
- `Papers.arxiv_2311_02423.mmwMap`, `Papers.arxiv_2311_02423.norm_mmwMap_sub_le`,
  `Papers.arxiv_2311_02423.jointMmwMap`, `Papers.arxiv_2311_02423.norm_jointMmwMap_sub_le`,
  `Papers.arxiv_2311_02423.mmwDualSeq`, `Papers.arxiv_2311_02423.mmwPrimalSeq`,
  `Papers.arxiv_2311_02423.ergodicAvg`,
  `Papers.arxiv_2311_02423.jointRealRelativeEntropy_jointMmwMap_add_le`,
  `Papers.arxiv_2311_02423.jointRealRelativeEntropy_mmwPrimalSeq_succ_le`.

## Source correspondence

`arXiv:2311.02423v1`:
- `Body/Prelims.tex:177-191`: `QuantumGame.exists_payoff_bounds`.
- `Appendix/App-Aux.tex:125-132`:
  `half_norm_sub_sq_le_jointRealRelativeEntropy`.
- `Body/MMW.tex:10-58`,
  `Body/Estimates.tex:11-21`,
  `Body/BMMW.tex:94-115`,
  `Appendix/App-BMMW.tex:220-239`: `mmwMap`, `jointMmwMap`, `mmwDualSeq`, `mmwPrimalSeq`,
  `ergodicAvg`, `jointRealRelativeEntropy_jointMmwMap_add_le`,
  `jointRealRelativeEntropy_mmwPrimalSeq_succ_le`,
  `QuantumGame.IsZeroSum.anchoredGap_ergodicAvg_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Multilinear Expansion, Regularity Bounds, and Zero-Sum Regret Identity -/

section MultilinearRegularity

/-- Exact subset expansion of `tensorProfile (fun j ↦ X j + W j)` over `S ∈ univ.powerset`. -/
theorem tensorProfile_add_eq_sum_powerset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} (X W : ∀ j, Matrix (d j) (d j) ℂ) :
    tensorProfile (fun j ↦ X j + W j) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        tensorProfile (fun j ↦ if j ∈ S then W j else X j) := by
  ext a b
  simp only [tensorProfile_apply, Matrix.add_apply, Matrix.sum_apply]
  have hcomm : (∏ j : ι, (X j (a j) (b j) + W j (a j) (b j))) =
      ∏ j : ι, (W j (a j) (b j) + X j (a j) (b j)) :=
    Finset.prod_congr rfl fun j _ ↦ add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hpart : (∏ j : ι, (if j ∈ S then W j else X j) (a j) (b j)) =
      (∏ j ∈ S, (if j ∈ S then W j else X j) (a j) (b j)) *
        (∏ j ∈ Finset.univ \ S, (if j ∈ S then W j else X j) (a j) (b j)) := by
    have hsub : S ⊆ Finset.univ := Finset.mem_powerset.mp hS
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  rw [hpart]
  have h1 : (∏ j ∈ Finset.univ \ S, (if j ∈ S then W j else X j) (a j) (b j)) =
      ∏ j ∈ Finset.univ \ S, X j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  have h2 : (∏ j ∈ S, (if j ∈ S then W j else X j) (a j) (b j)) =
      ∏ j ∈ S, W j (a j) (b j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [hj]
  rw [h2, h1]

/-- Hybrid Frobenius-norm bound on `tensorProfile` when all coordinates satisfy `‖X j‖ ≤ 1`,
`‖X' j‖ ≤ 1`. -/
theorem norm_tensorProfile_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ j, Fintype (d j)] {X X' : JointMatrix d} (hX : X ∈ jointSpectraplex d)
    (hX' : X' ∈ jointSpectraplex d) :
    ‖tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)‖ ≤
      Real.sqrt (Fintype.card ι) * ‖X - X'‖ := by
  classical
  let hyb (s : Finset ι) : ∀ j, Matrix (d j) (d j) ℂ :=
    fun j ↦ if j ∈ s then X j else X' j
  have hhyb_step : ∀ (s : Finset ι) (k : ι), k ∉ s →
      ‖tensorProfile (hyb (insert k s)) - tensorProfile (hyb s)‖ ≤ ‖X k - X' k‖ := by
    intro s k hks
    have hdiff : tensorProfile (hyb (insert k s)) - tensorProfile (hyb s) =
        tensorProfile (Function.update (hyb s) k (X k - X' k)) := by
      ext a b
      simp only [Matrix.sub_apply, tensorProfile_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have herase1 : (∏ j ∈ Finset.univ.erase k, hyb (insert k s) j (a j) (b j)) =
          ∏ j ∈ Finset.univ.erase k, hyb s j (a j) (b j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [hyb, Finset.ne_of_mem_erase hj]
      have herase2 : (∏ j ∈ Finset.univ.erase k,
          Function.update (hyb s) k (X k - X' k) j (a j) (b j)) =
          ∏ j ∈ Finset.univ.erase k, hyb s j (a j) (b j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase1, herase2]
      simp only [hyb, Finset.mem_insert_self, ite_true, hks, ite_false, Function.update_self,
        Matrix.sub_apply]
      ring
    rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_tensorProfile,
      ← Real.sqrt_sq (norm_nonneg (X k - X' k))]
    refine Real.sqrt_le_sqrt ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    have hprod_le : (∏ j ∈ Finset.univ.erase k,
        ‖Function.update (hyb s) k (X k - X' k) j‖ ^ 2) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ sq_nonneg _) fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      dsimp [hyb]
      split_ifs
      · exact (isDensityMatrix_of_mem_jointSpectraplex hX j).frobenius_norm_sq_le_one
      · exact (isDensityMatrix_of_mem_jointSpectraplex hX' j).frobenius_norm_sq_le_one
    nlinarith [sq_nonneg ‖X k - X' k‖]
  have hsum_s : ∀ s : Finset ι,
      ‖tensorProfile (hyb s) - tensorProfile (hyb ∅)‖ ≤ ∑ k ∈ s, ‖X k - X' k‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      calc ‖tensorProfile (hyb (insert k s)) - tensorProfile (hyb ∅)‖
          = ‖(tensorProfile (hyb (insert k s)) - tensorProfile (hyb s)) +
              (tensorProfile (hyb s) - tensorProfile (hyb ∅))‖ := by abel_nf
        _ ≤ ‖tensorProfile (hyb (insert k s)) - tensorProfile (hyb s)‖ +
              ‖tensorProfile (hyb s) - tensorProfile (hyb ∅)‖ := norm_add_le _ _
        _ ≤ ‖X k - X' k‖ + ∑ j ∈ s, ‖X j - X' j‖ := add_le_add (hhyb_step s k hks) ih
        _ = ∑ j ∈ insert k s, ‖X j - X' j‖ := by rw [Finset.sum_insert hks]
  have hhyb_univ : hyb Finset.univ = fun j ↦ X j := by ext j a b; simp [hyb]
  have hhyb_empty : hyb ∅ = fun j ↦ X' j := by ext j a b; simp [hyb]
  have hcs : ∑ k : ι, ‖X k - X' k‖ ≤ Real.sqrt (Fintype.card ι) * ‖X - X'‖ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
      (fun k : ι ↦ ‖X k - X' k‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hsq
    have hsq' : (∑ k : ι, ‖X k - X' k‖) ^ 2 ≤ Fintype.card ι * ‖X - X'‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa using hsq
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ norm_nonneg (X k - X' k))]
    calc Real.sqrt ((∑ k : ι, ‖X k - X' k‖) ^ 2)
        ≤ Real.sqrt (Fintype.card ι * ‖X - X'‖ ^ 2) := Real.sqrt_le_sqrt hsq'
      _ = Real.sqrt (Fintype.card ι) * ‖X - X'‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc ‖tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)‖
      = ‖tensorProfile (hyb Finset.univ) - tensorProfile (hyb ∅)‖ := by rw [hhyb_univ, hhyb_empty]
    _ ≤ ∑ k : ι, ‖X k - X' k‖ := hsum_s Finset.univ
    _ ≤ Real.sqrt (Fintype.card ι) * ‖X - X'‖ := hcs

namespace QuantumGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes)

/-- Exact multilinear expansion of `G.expectedPayoff i (X + W)` over subsets `S ⊆ univ`
(`App-BMMW.tex:80-95`, `App-General.tex:30-45`). -/
theorem expectedPayoff_add_eq_sum_powerset (i : ι) (X W : JointMatrix d) :
    G.expectedPayoff i (X + W) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        RCLike.re (G.payoffOp i * tensorProfile (fun j ↦ if j ∈ S then W j else X j)).trace := by
  rw [expectedPayoff_eq_re_trace_payoffOp]
  have hadd : (fun j ↦ (X + W) j) = fun j ↦ X j + W j := rfl
  rw [hadd, tensorProfile_add_eq_sum_powerset, Finset.mul_sum, Matrix.trace_sum, map_sum]

/-- Every `QuantumGame` admits finite observable/payoff bound `B`, Lipschitz constant `Lip`, and
smoothness constant `L` on `jointSpectraplex d` (`Prelims.tex:177-191`). -/
theorem exists_payoff_bounds :
    ∃ B Lip L : ℝ, 0 ≤ B ∧ 0 ≤ Lip ∧ 0 ≤ L ∧
      (∀ i ω, |G.payoffObs i ω| ≤ B) ∧
      (∀ i, ∀ X ∈ jointSpectraplex d, |G.expectedPayoff i X| ≤ B) ∧
      (∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
        |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ Lip * ‖X - X'‖) ∧
      (∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
        ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖) := by
  let B : ℝ := ∑ i : ι, ∑ ω : Outcomes, |G.payoffObs i ω|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun ω _ ↦ abs_nonneg _
  have hB_obs : ∀ i ω, |G.payoffObs i ω| ≤ B := fun i ω ↦ by
    have hinner : |G.payoffObs i ω| ≤ ∑ ω' : Outcomes, |G.payoffObs i ω'| :=
      Finset.single_le_sum (f := fun ω' : Outcomes ↦ |G.payoffObs i ω'|)
        (fun ω' _ ↦ abs_nonneg _) (Finset.mem_univ ω)
    have houter : (∑ ω' : Outcomes, |G.payoffObs i ω'|) ≤ B :=
      Finset.single_le_sum (f := fun i' : ι ↦ ∑ ω' : Outcomes, |G.payoffObs i' ω'|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact hinner.trans houter
  have hB_pay : ∀ i, ∀ X ∈ jointSpectraplex d, |G.expectedPayoff i X| ≤ B := fun i X hX ↦ by
    rw [expectedPayoff_def]
    calc |∑ ω, G.bornProb ω X * G.payoffObs i ω|
        ≤ ∑ ω, |G.bornProb ω X * G.payoffObs i ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω, G.bornProb ω X * |G.payoffObs i ω| := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (G.bornProb_nonneg hX ω)]
      _ ≤ ∑ ω, G.bornProb ω X * B :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hB_obs i ω) (G.bornProb_nonneg hX ω)
      _ = B := by rw [← Finset.sum_mul, G.sum_bornProb_eq_one hX, one_mul]
  let Cw : ℝ := ∑ i : ι, ‖G.payoffOp i‖
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  let Lip : ℝ := Cw * Real.sqrt (Fintype.card ι)
  have hLip0 : 0 ≤ Lip := mul_nonneg hCw0 (Real.sqrt_nonneg _)
  have hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ Lip * ‖X - X'‖ := by
    intro i X hX X' hX'
    rw [expectedPayoff_eq_re_trace_payoffOp, expectedPayoff_eq_re_trace_payoffOp, ← map_sub,
      ← Matrix.trace_sub, ← mul_sub]
    have hinner : RCLike.re (G.payoffOp i *
        (tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j))).trace =
        RCLike.re ⟪G.payoffOp i,
          tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (G.payoffOp_isHermitian i).eq]
    rw [hinner]
    have h1 : |RCLike.re ⟪G.payoffOp i,
        tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)⟫_ℂ| ≤
        ‖G.payoffOp i‖ * ‖tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)‖ :=
      (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hWi : ‖G.payoffOp i‖ ≤ Cw :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc |RCLike.re ⟪G.payoffOp i,
            tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)⟫_ℂ|
        ≤ ‖G.payoffOp i‖ * ‖tensorProfile (fun j ↦ X j) - tensorProfile (fun j ↦ X' j)‖ := h1
      _ ≤ Cw * (Real.sqrt (Fintype.card ι) * ‖X - X'‖) :=
          mul_le_mul hWi (norm_tensorProfile_sub_le hX hX') (norm_nonneg _) hCw0
      _ = Lip * ‖X - X'‖ := (mul_assoc _ _ _).symm
  have hgrad_le : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ Lip * ‖X - X'‖ := by
    intro i X hX X' hX'
    set ΔV := G.payoffGrad i X - G.payoffGrad i X'
    by_cases h0 : ‖ΔV‖ = 0
    · rw [h0]; exact mul_nonneg hLip0 (norm_nonneg _)
    · have hpos : 0 < ‖ΔV‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hHΔ : ΔV.IsHermitian :=
        (G.payoffGrad_isHermitian i fun j ↦
            (isDensityMatrix_of_mem_jointSpectraplex hX j).isHermitian).sub
          (G.payoffGrad_isHermitian i fun j ↦
            (isDensityMatrix_of_mem_jointSpectraplex hX' j).isHermitian)
      have hsq : ‖ΔV‖ ^ 2 = RCLike.re (ΔV * ΔV).trace := by
        have h := inner_self_eq_norm_sq (𝕜 := ℂ) ΔV
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hHΔ.eq] at h
        exact h.symm
      have htrΔ : (ΔV * ΔV).trace =
          (G.payoffOp i *
            (tensorProfile (Function.update (WithLp.ofLp X) i ΔV) -
              tensorProfile (Function.update (WithLp.ofLp X') i ΔV))).trace := by
        rw [mul_sub ΔV, Matrix.trace_sub, G.trace_mul_payoffGrad, G.trace_mul_payoffGrad,
          ← Matrix.trace_sub, ← mul_sub]
      let base (s : Finset ι) : ∀ j, Matrix (d j) (d j) ℂ :=
        fun j ↦ if j ∈ s then X j else X' j
      let hyb' (s : Finset ι) : ∀ j, Matrix (d j) (d j) ℂ :=
        Function.update (base s) i ΔV
      have hstep' : ∀ (s : Finset ι) (k : ι), k ∉ s →
          ‖tensorProfile (hyb' (insert k s)) - tensorProfile (hyb' s)‖ ≤
            ‖ΔV‖ * ‖X k - X' k‖ := by
        intro s k hks
        by_cases hki : k = i
        · subst hki
          have heq : hyb' (insert k s) = hyb' s := by
            ext j a b
            by_cases hj : j = k
            · subst hj; simp [hyb']
            · simp [hyb', base, hj]
          rw [heq, sub_self, norm_zero]
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        · have hdiff : tensorProfile (hyb' (insert k s)) - tensorProfile (hyb' s) =
              tensorProfile (Function.update (hyb' s) k (X k - X' k)) := by
            ext a b
            simp only [Matrix.sub_apply, tensorProfile_apply]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            have he1 : (∏ j ∈ Finset.univ.erase k, hyb' (insert k s) j (a j) (b j)) =
                ∏ j ∈ Finset.univ.erase k, hyb' s j (a j) (b j) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hjk : j ≠ k := Finset.ne_of_mem_erase hj
              by_cases hji : j = i
              · subst hji; simp [hyb']
              · simp [hyb', base, hji, hjk]
            have he2 : (∏ j ∈ Finset.univ.erase k,
                Function.update (hyb' s) k (X k - X' k) j (a j) (b j)) =
                ∏ j ∈ Finset.univ.erase k, hyb' s j (a j) (b j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [he1, he2]
            simp only [hyb', Function.update_of_ne hki, base, Finset.mem_insert_self, ite_true,
              hks, ite_false, Function.update_self, Matrix.sub_apply]
            ring
          rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_tensorProfile,
            ← Real.sqrt_sq (mul_nonneg (norm_nonneg ΔV) (norm_nonneg (X k - X' k)))]
          refine Real.sqrt_le_sqrt ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          have hi_mem : i ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase k) _ hi_mem,
            Function.update_of_ne (Ne.symm hki)]
          have hi_eq : hyb' s i = ΔV := by simp [hyb']
          rw [hi_eq]
          have hrest : (∏ j ∈ (Finset.univ.erase k).erase i,
              ‖Function.update (hyb' s) k (X k - X' k) j‖ ^ 2) ≤ 1 := by
            refine Finset.prod_le_one₀ (fun j _ ↦ sq_nonneg _) fun j hj ↦ ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            rw [Function.update_of_ne hjk]
            simp only [hyb', Function.update_of_ne hji, base]
            split_ifs
            · exact (isDensityMatrix_of_mem_jointSpectraplex hX j).frobenius_norm_sq_le_one
            · exact (isDensityMatrix_of_mem_jointSpectraplex hX' j).frobenius_norm_sq_le_one
          have hmul_le := mul_le_mul_of_nonneg_left hrest (mul_nonneg (sq_nonneg ‖X k - X' k‖)
            (sq_nonneg ‖ΔV‖))
          linarith [show (‖X k - X' k‖ ^ 2 * ‖ΔV‖ ^ 2) * 1 = (‖ΔV‖ * ‖X k - X' k‖) ^ 2 by ring,
            show ‖X k - X' k‖ ^ 2 * (‖ΔV‖ ^ 2 *
              ∏ j ∈ (Finset.univ.erase k).erase i,
                ‖Function.update (hyb' s) k (X k - X' k) j‖ ^ 2) =
              (‖X k - X' k‖ ^ 2 * ‖ΔV‖ ^ 2) *
                ∏ j ∈ (Finset.univ.erase k).erase i,
                  ‖Function.update (hyb' s) k (X k - X' k) j‖ ^ 2 by ring]
      have hsum_s' : ∀ s : Finset ι,
          ‖tensorProfile (hyb' s) - tensorProfile (hyb' ∅)‖ ≤
            ‖ΔV‖ * ∑ k ∈ s, ‖X k - X' k‖ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hks ih =>
          calc ‖tensorProfile (hyb' (insert k s)) - tensorProfile (hyb' ∅)‖
              ≤ ‖tensorProfile (hyb' (insert k s)) - tensorProfile (hyb' s)‖ +
                  ‖tensorProfile (hyb' s) - tensorProfile (hyb' ∅)‖ := by
                simpa using norm_add_le
                  (tensorProfile (hyb' (insert k s)) - tensorProfile (hyb' s))
                  (tensorProfile (hyb' s) - tensorProfile (hyb' ∅))
            _ ≤ ‖ΔV‖ * ‖X k - X' k‖ + ‖ΔV‖ * ∑ j ∈ s, ‖X j - X' j‖ :=
                add_le_add (hstep' s k hks) ih
            _ = ‖ΔV‖ * ∑ j ∈ insert k s, ‖X j - X' j‖ := by
                rw [Finset.sum_insert hks, mul_add]
      have hu1 : hyb' Finset.univ = Function.update (WithLp.ofLp X) i ΔV := by
        ext j a b
        by_cases hji : j = i
        · subst hji; simp [hyb', base]
        · simp [hyb', base, hji]
      have hu0 : hyb' ∅ = Function.update (WithLp.ofLp X') i ΔV := by
        ext j a b
        by_cases hji : j = i
        · subst hji; simp [hyb', base]
        · simp [hyb', base, hji]
      have hcs : ∑ k : ι, ‖X k - X' k‖ ≤ Real.sqrt (Fintype.card ι) * ‖X - X'‖ := by
        have hsq' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
          (fun k : ι ↦ ‖X k - X' k‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one] at hsq'
        have hsq'' : (∑ k : ι, ‖X k - X' k‖) ^ 2 ≤ Fintype.card ι * ‖X - X'‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simpa using hsq'
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ norm_nonneg (X k - X' k))]
        calc Real.sqrt ((∑ k : ι, ‖X k - X' k‖) ^ 2)
            ≤ Real.sqrt (Fintype.card ι * ‖X - X'‖ ^ 2) := Real.sqrt_le_sqrt hsq''
          _ = Real.sqrt (Fintype.card ι) * ‖X - X'‖ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have hinner : RCLike.re (ΔV * ΔV).trace =
          RCLike.re ⟪G.payoffOp i,
            tensorProfile (Function.update (WithLp.ofLp X) i ΔV) -
              tensorProfile (Function.update (WithLp.ofLp X') i ΔV)⟫_ℂ := by
        rw [htrΔ, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          (G.payoffOp_isHermitian i).eq]
      have hWi : ‖G.payoffOp i‖ ≤ Cw :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hbound : ‖ΔV‖ ^ 2 ≤ ‖ΔV‖ * (Lip * ‖X - X'‖) := by
        rw [hsq, hinner]
        calc RCLike.re ⟪G.payoffOp i,
                tensorProfile (Function.update (WithLp.ofLp X) i ΔV) -
                  tensorProfile (Function.update (WithLp.ofLp X') i ΔV)⟫_ℂ
            ≤ ‖G.payoffOp i‖ * ‖tensorProfile (hyb' Finset.univ) - tensorProfile (hyb' ∅)‖ := by
              rw [hu1, hu0]
              exact (le_abs_self _).trans
                ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
          _ ≤ Cw * (‖ΔV‖ * (Real.sqrt (Fintype.card ι) * ‖X - X'‖)) := by
              refine mul_le_mul hWi ((hsum_s' Finset.univ).trans ?_) (norm_nonneg _) hCw0
              exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
          _ = ‖ΔV‖ * (Lip * ‖X - X'‖) := by dsimp [Lip]; ring
      nlinarith
  exact ⟨B, Lip, Lip, hB0, hLip0, hLip0, hB_obs, hB_pay, hLip, hgrad_le⟩

end QuantumGame

end MultilinearRegularity

/-! ### Section 2: Joint Relative Entropy, Quantum Pinsker (Lemma A.2), MMW/3MW & Lemma 1 -/

section MMWAndTemplate

section JointRelativeEntropy

variable {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

/-- Sum of player Umegaki real relative entropies `D(P ‖ X) = ∑ᵢ D(Pᵢ ‖ Xᵢ)`
(`App-Aux.tex:113-114`). -/
def jointRealRelativeEntropy (P X : JointMatrix d) : ℝ :=
  ∑ i, Matrix.realRelativeEntropy (P i) (X i)

theorem jointRealRelativeEntropy_def (P X : JointMatrix d) :
    jointRealRelativeEntropy P X = ∑ i, Matrix.realRelativeEntropy (P i) (X i) := by rfl

theorem jointRealRelativeEntropy_nonneg {P X : JointMatrix d} (hP : P ∈ jointSpectraplex d)
    (hX : X ∈ jointSpectraplex d) (hpos : ∀ i, (X i).PosDef) :
    0 ≤ jointRealRelativeEntropy P X := by
  rw [jointRealRelativeEntropy_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hker : LinearMap.ker (X i).mulVecLin ≤ LinearMap.ker (P i).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (hpos i).mulVec_injective]; exact bot_le
  have hPi := isDensityMatrix_of_mem_jointSpectraplex hP i
  have h := hPi.half_frobenius_norm_sub_sq_le_realRelativeEntropy
    (isDensityMatrix_of_mem_jointSpectraplex hX i) hker
  nlinarith [sq_nonneg ‖P i - X i‖]

/-- **Lemma A.2 (`\label{lem:strong-conv}`, `App-Aux.tex:125-132`)**: joint Frobenius Quantum
Pinsker inequality `1 / 2 * ‖P - X‖ ^ 2 ≤ jointRealRelativeEntropy P X`. -/
theorem half_norm_sub_sq_le_jointRealRelativeEntropy {P X : JointMatrix d}
    (hP : P ∈ jointSpectraplex d) (hX : X ∈ jointSpectraplex d) (hpos : ∀ i, (X i).PosDef) :
    (1 / 2 : ℝ) * ‖P - X‖ ^ 2 ≤ jointRealRelativeEntropy P X := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, jointRealRelativeEntropy_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hker : LinearMap.ker (X i).mulVecLin ≤ LinearMap.ker (P i).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (hpos i).mulVec_injective]; exact bot_le
  have hPi := isDensityMatrix_of_mem_jointSpectraplex hP i
  simpa using hPi.half_frobenius_norm_sub_sq_le_realRelativeEntropy
    (isDensityMatrix_of_mem_jointSpectraplex hX i) hker

end JointRelativeEntropy

/-- Normalized matrix-exponential map `mmwMap Y := exp(Y) / re Tr(exp(Y))`, realized via canonical
`Matrix.gibbsDensity (-Y) 1` (`Body/MMW.tex:18`, `Body/Estimates.tex:19`). -/
def mmwMap {m : Type*} [Fintype m] [DecidableEq m] (Y : Matrix m m ℂ) : Matrix m m ℂ :=
  Matrix.gibbsDensity (-Y) 1

theorem mmwMap_def {m : Type*} [Fintype m] [DecidableEq m] (Y : Matrix m m ℂ) :
    mmwMap Y = Matrix.gibbsDensity (-Y) 1 := by rfl

@[simp]
theorem mmwMap_zero {m : Type*} [Fintype m] [DecidableEq m] :
    mmwMap (0 : Matrix m m ℂ) = (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ) := by
  simp [mmwMap_def]

theorem posDef_mmwMap {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) : (mmwMap Y).PosDef :=
  hY.neg.posDef_gibbsDensity 1

theorem isDensityMatrix_mmwMap {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) : (mmwMap Y).IsDensityMatrix :=
  hY.neg.isDensityMatrix_gibbsDensity 1

theorem isHermitian_mmwMap {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) : (mmwMap Y).IsHermitian :=
  (isDensityMatrix_mmwMap hY).isHermitian

/-- Scalar identity shifts leave `mmwMap` invariant: `mmwMap (Y + c • 1) = mmwMap Y`. -/
theorem mmwMap_add_real_smul_one {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y : Matrix m m ℂ} (hY : Y.IsHermitian) (c : ℝ) :
    mmwMap (Y + c • (1 : Matrix m m ℂ)) = mmwMap Y := by
  have hcomm : Commute Y (c • (1 : Matrix m m ℂ)) :=
    (Commute.one_right Y).smul_right c
  have hexp_one : NormedSpace.exp (c • (1 : Matrix m m ℂ)) =
      Real.exp c • (1 : Matrix m m ℂ) := by
    have hdiag : c • (1 : Matrix m m ℂ) = Matrix.diagonal (fun _ ↦ (c : ℂ)) := by
      ext a b; simp [Matrix.diagonal, Matrix.one_apply, Complex.real_smul]
    rw [hdiag, Matrix.exp_diagonal]
    ext a b
    simp [Matrix.diagonal, Matrix.one_apply, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ,
      ← Complex.ofReal_exp, Complex.real_smul]
  have hexp : NormedSpace.exp (Y + c • (1 : Matrix m m ℂ)) =
      Real.exp c • NormedSpace.exp Y := by
    rw [Matrix.exp_add_of_commute _ _ hcomm, hexp_one, mul_smul_comm, mul_one]
  have hpos_tr : 0 < RCLike.re (NormedSpace.exp Y).trace := hY.re_trace_exp_pos
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  simp only [mmwMap_def, Matrix.gibbsDensity_def, inv_one, one_smul]
  rw [neg_neg, neg_neg, hexp, Matrix.trace_smul, RCLike.smul_re, smul_smul]
  congr 1
  field_simp [hexp_pos.ne', hpos_tr.ne']

/-- `mmwMap` is globally `1`-Lipschitz in the Frobenius norm on Hermitian matrices. -/
theorem norm_mmwMap_sub_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Y Y' : Matrix m m ℂ} (hY : Y.IsHermitian) (hY' : Y'.IsHermitian) :
    ‖mmwMap Y' - mmwMap Y‖ ≤ ‖Y' - Y‖ := by
  set X := mmwMap Y
  set X' := mmwMap Y'
  have hX_den : X.IsDensityMatrix := isDensityMatrix_mmwMap hY
  have hX'_den : X'.IsDensityMatrix := isDensityMatrix_mmwMap hY'
  have hX_pos : X.PosDef := posDef_mmwMap hY
  have hX'_pos : X'.PosDef := posDef_mmwMap hY'
  have hker1 : LinearMap.ker X.mulVecLin ≤ LinearMap.ker X'.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hX_pos.mulVec_injective]; exact bot_le
  have hker2 : LinearMap.ker X'.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hX'_pos.mulVec_injective]; exact bot_le
  have hp1 := hX'_den.half_frobenius_norm_sub_sq_le_realRelativeEntropy hX_den hker1
  have hp2 := hX_den.half_frobenius_norm_sub_sq_le_realRelativeEntropy hX'_den hker2
  rw [norm_sub_rev X X'] at hp2
  have hlogX : cfc Real.log X = Y - Real.log (RCLike.re (NormedSpace.exp Y).trace) • 1 := by
    simpa [X, mmwMap_def] using hY.neg.cfc_log_gibbsDensity 1
  have hlogX' : cfc Real.log X' = Y' - Real.log (RCLike.re (NormedSpace.exp Y').trace) • 1 := by
    simpa [X', mmwMap_def] using hY'.neg.cfc_log_gibbsDensity 1
  set c := Real.log (RCLike.re (NormedSpace.exp Y').trace) -
    Real.log (RCLike.re (NormedSpace.exp Y).trace)
  have hsum_kl : Matrix.realRelativeEntropy X' X + Matrix.realRelativeEntropy X X' =
      RCLike.re ((Y' - Y) * (X' - X)).trace := by
    simp only [Matrix.realRelativeEntropy_def]
    have halg : X' * (cfc Real.log X' - cfc Real.log X) + X * (cfc Real.log X - cfc Real.log X') =
        (X' - X) * (cfc Real.log X' - cfc Real.log X) := by noncomm_ring
    rw [← map_add, ← Matrix.trace_add, halg, Matrix.trace_mul_comm]
    have hdl : cfc Real.log X' - cfc Real.log X = (Y' - Y) - c • (1 : Matrix m m ℂ) := by
      rw [hlogX', hlogX, sub_smul]; abel
    have htr0 : (c • (1 : Matrix m m ℂ) * (X' - X)).trace = 0 := by
      rw [smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_sub, hX'_den.trace,
        hX_den.trace, sub_self, smul_zero]
    rw [hdl, sub_mul, Matrix.trace_sub, htr0, sub_zero]
  have hcs : RCLike.re ((Y' - Y) * (X' - X)).trace ≤ ‖Y' - Y‖ * ‖X' - X‖ := by
    have hinner : RCLike.re ((Y' - Y) * (X' - X)).trace = RCLike.re ⟪Y' - Y, X' - X⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hY'.sub hY).eq]
    rw [hinner]
    exact (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have hsq_le : ‖X' - X‖ ^ 2 ≤ ‖Y' - Y‖ * ‖X' - X‖ := by linarith
  by_cases h0 : ‖X' - X‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖X' - X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

section JointMmw

/-- Componentwise normalized matrix-exponential map on `JointMatrix d`. -/
def jointMmwMap {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (Y : JointMatrix d) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ mmwMap (Y i)

@[simp]
theorem jointMmwMap_apply {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (Y : JointMatrix d) (i : ι) :
    jointMmwMap Y i = mmwMap (Y i) := by rfl

theorem jointMmwMap_mem_jointSpectraplex {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Y : JointMatrix d}
    (hY : ∀ i, (Y i).IsHermitian) : jointMmwMap Y ∈ jointSpectraplex d :=
  mem_jointSpectraplex_of_forall fun i ↦ isDensityMatrix_mmwMap (hY i)

theorem posDef_jointMmwMap {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Y : JointMatrix d}
    (hY : ∀ i, (Y i).IsHermitian) (i : ι) : (jointMmwMap Y i).PosDef :=
  posDef_mmwMap (hY i)

theorem norm_jointMmwMap_sub_le {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Y Y' : JointMatrix d}
    (hY : ∀ i, (Y i).IsHermitian) (hY' : ∀ i, (Y' i).IsHermitian) :
    ‖jointMmwMap Y' - jointMmwMap Y‖ ≤ ‖Y' - Y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (jointMmwMap Y' - jointMmwMap Y)),
    ← Real.sqrt_sq (norm_nonneg (Y' - Y)), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mmwMap_sub_le (hY i) (hY' i)) 2

/-- Uniform initialization entropy bound: `D(P ‖ jointMmwMap 0) ≤ ∑ᵢ log (card (d i))`. -/
theorem jointRealRelativeEntropy_jointMmwMap_zero_le {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {P : JointMatrix d}
    (hP : P ∈ jointSpectraplex d) :
    jointRealRelativeEntropy P (jointMmwMap 0) ≤ ∑ i, Real.log (Fintype.card (d i)) := by
  rw [jointRealRelativeEntropy_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hPi := isDensityMatrix_of_mem_jointSpectraplex hP i
  simpa using hPi.realRelativeEntropy_inv_card_smul_one_le_log_card

/-- Dual iterate sequence `Y_{t+1} = Y_t + γ_t • V̂_t` of `(3MW)`. -/
def mmwDualSeq {ι : Type*} {d : ι → Type*} (Y₀ : JointMatrix d) (γ : ℕ → ℝ)
    (Vhat : ℕ → JointMatrix d) : ℕ → JointMatrix d
  | 0 => Y₀
  | t + 1 => mmwDualSeq Y₀ γ Vhat t + γ t • Vhat t

@[simp]
theorem mmwDualSeq_zero {ι : Type*} {d : ι → Type*} (Y₀ : JointMatrix d) (γ : ℕ → ℝ)
    (Vhat : ℕ → JointMatrix d) :
    mmwDualSeq Y₀ γ Vhat 0 = Y₀ := by rfl

@[simp]
theorem mmwDualSeq_succ {ι : Type*} {d : ι → Type*} (Y₀ : JointMatrix d) (γ : ℕ → ℝ)
    (Vhat : ℕ → JointMatrix d) (t : ℕ) :
    mmwDualSeq Y₀ γ Vhat (t + 1) = mmwDualSeq Y₀ γ Vhat t + γ t • Vhat t := by rfl

theorem mmwDualSeq_eq_add_sum {ι : Type*} {d : ι → Type*} (Y₀ : JointMatrix d) (γ : ℕ → ℝ)
    (Vhat : ℕ → JointMatrix d) (t : ℕ) :
    mmwDualSeq Y₀ γ Vhat t = Y₀ + ∑ s ∈ Finset.range t, γ s • Vhat s := by
  induction t with
  | zero => simp
  | succ t ih => rw [mmwDualSeq_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Primal iterate sequence `X_t = jointMmwMap Y_t` of `(3MW)`. -/
def mmwPrimalSeq {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (Y₀ : JointMatrix d) (γ : ℕ → ℝ) (Vhat : ℕ → JointMatrix d) (t : ℕ) : JointMatrix d :=
  jointMmwMap (mmwDualSeq Y₀ γ Vhat t)

@[simp]
theorem mmwPrimalSeq_apply {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (Y₀ : JointMatrix d) (γ : ℕ → ℝ) (Vhat : ℕ → JointMatrix d)
    (t : ℕ) (i : ι) :
    mmwPrimalSeq Y₀ γ Vhat t i = mmwMap (mmwDualSeq Y₀ γ Vhat t i) := by rfl

/-- Empirical / ergodic time-average `X̄_T = T⁻¹ • ∑_{t < T} X_t` (`\label{eq:ergodic}`,
`Body/MMW.tex:54-56`). -/
def ergodicAvg {ι : Type*} {d : ι → Type*} (X : ℕ → JointMatrix d) (T : ℕ) : JointMatrix d :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t

theorem ergodicAvg_def {ι : Type*} {d : ι → Type*} (X : ℕ → JointMatrix d) (T : ℕ) :
    ergodicAvg X T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t := by rfl

@[simp]
theorem ergodicAvg_apply {ι : Type*} {d : ι → Type*} (X : ℕ → JointMatrix d) (T : ℕ) (i : ι) :
    ergodicAvg X T i = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t i := by
  simp [ergodicAvg_def]

theorem ergodicAvg_mem_jointSpectraplex {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    {X : ℕ → JointMatrix d} {T : ℕ} (hT : 0 < T)
    (hX : ∀ t < T, X t ∈ jointSpectraplex d) :
    ergodicAvg X T ∈ jointSpectraplex d := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hw0 : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (T : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)
  have hw1 : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    simp [Finset.card_range, hT_ne]
  rw [ergodicAvg_def, Finset.smul_sum]
  exact (convex_jointSpectraplex d).sum_mem hw0 hw1 fun t ht ↦ hX t (Finset.mem_range.mp ht)

/-- **Lemma 1 (`\label{lem:template}`, `Body/BMMW.tex:94-115`)**: feedback-agnostic one-step
relative-entropy inequality for `jointMmwMap`. -/
theorem jointRealRelativeEntropy_jointMmwMap_add_le {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {P Y Vhat : JointMatrix d}
    (hP : P ∈ jointSpectraplex d) (hY : ∀ i, (Y i).IsHermitian)
    (hV : ∀ i, (Vhat i).IsHermitian) (γ : ℝ) :
    jointRealRelativeEntropy P (jointMmwMap (Y + γ • Vhat)) ≤
      jointRealRelativeEntropy P (jointMmwMap Y) +
        γ * (∑ i, RCLike.re (Vhat i * (jointMmwMap Y i - P i)).trace) +
        (γ ^ 2 / 2) * ‖Vhat‖ ^ 2 := by
  rw [jointRealRelativeEntropy_def, jointRealRelativeEntropy_def, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mmwMap_def] using
    (isDensityMatrix_of_mem_jointSpectraplex hP i).realRelativeEntropy_gibbsDensity_neg_one_add_le
      (hY i) (hV i) γ

/-- **Lemma 1 along `(3MW)` iterates (`\label{lem:template}`, `Body/BMMW.tex:94-115`)**. -/
theorem jointRealRelativeEntropy_mmwPrimalSeq_succ_le {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {P Y₀ : JointMatrix d}
    {γ : ℕ → ℝ} {Vhat : ℕ → JointMatrix d} (hP : P ∈ jointSpectraplex d)
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (hV : ∀ s i, (Vhat s i).IsHermitian) (t : ℕ) :
    jointRealRelativeEntropy P (mmwPrimalSeq Y₀ γ Vhat (t + 1)) ≤
      jointRealRelativeEntropy P (mmwPrimalSeq Y₀ γ Vhat t) +
        γ t * (∑ i, RCLike.re (Vhat t i * (mmwPrimalSeq Y₀ γ Vhat t i - P i)).trace) +
        (γ t ^ 2 / 2) * ‖Vhat t‖ ^ 2 := by
  have hYt : ∀ i, (mmwDualSeq Y₀ γ Vhat t i).IsHermitian := by
    intro i
    induction t with
    | zero => exact hY₀ i
    | succ s ih =>
      rw [mmwDualSeq_succ, PiLp.add_apply, PiLp.smul_apply]
      exact ih.add ((hV s i).smul (IsSelfAdjoint.all (γ s)))
  exact jointRealRelativeEntropy_jointMmwMap_add_le hP hYt (hV t) (γ t)

end JointMmw

end MMWAndTemplate

/-! ### Section 3: Zero-Sum Regret-to-Gap Identities (`App-BMMW.tex:220-239`) -/

section ZeroSumRegret

namespace QuantumGame

variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame (Fin 2) d Outcomes}

/-- In a 2-player zero-sum quantum game, `anchoredGap P X` equals the joint linearized regret
`∑ i : Fin 2, re Tr(V_i(X) * (P_i - X_i))` (`App-BMMW.tex:220-228`). -/
theorem IsZeroSum.anchoredGap_eq_sum_re_trace (hZS : G.IsZeroSum) (P X : JointMatrix d) :
    G.anchoredGap P X =
      ∑ i : Fin 2, RCLike.re (G.payoffGrad i X * (P i - X i)).trace := by
  rw [Fin.sum_univ_two]
  have h0 : RCLike.re (G.payoffGrad 0 X * (P 0 - X 0)).trace =
      G.expectedPayoff 0 (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 0 (P 0))) -
        G.expectedPayoff 0 X := by
    rw [Matrix.trace_mul_comm, sub_mul, Matrix.trace_sub, map_sub,
      ← G.expectedPayoff_update_eq_re_trace_mul_payoffGrad,
      ← G.expectedPayoff_eq_re_trace_mul_payoffGrad]
  have h1 : RCLike.re (G.payoffGrad 1 X * (P 1 - X 1)).trace =
      G.expectedPayoff 1 (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 1 (P 1))) -
        G.expectedPayoff 1 X := by
    rw [Matrix.trace_mul_comm, sub_mul, Matrix.trace_sub, map_sub,
      ← G.expectedPayoff_update_eq_re_trace_mul_payoffGrad,
      ← G.expectedPayoff_eq_re_trace_mul_payoffGrad]
  have hzX : G.expectedPayoff 0 X = -G.expectedPayoff 1 X := IsZeroSum.apply G hZS X
  have hzP1 : G.expectedPayoff 0 (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 1 (P 1))) =
      -G.expectedPayoff 1 (WithLp.toLp 2 (Function.update (WithLp.ofLp X) 1 (P 1))) :=
    IsZeroSum.apply G hZS _
  rw [h0, h1, anchoredGap_def, loss_def, loss_def, hzP1, hzX]
  ring

/-- Exact linearity of `anchoredGap P` along `ergodicAvg X T` (`App-BMMW.tex:230-236`). -/
theorem IsZeroSum.anchoredGap_ergodicAvg_eq (hZS : G.IsZeroSum) (P : JointMatrix d)
    (X : ℕ → JointMatrix d) (T : ℕ) :
    G.anchoredGap P (ergodicAvg X T) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∑ i : Fin 2, RCLike.re (G.payoffGrad i (X t) * (P i - X t i)).trace := by
  have hterm0 :
      G.expectedPayoff 0
          (WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 0 (P 0))) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          G.expectedPayoff 0 (WithLp.toLp 2 (Function.update (WithLp.ofLp (X t)) 0 (P 0))) := by
    have hup : WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 0 (P 0)) =
        WithLp.toLp 2 (Function.update (WithLp.ofLp P) 1 (ergodicAvg X T 1)) := by
      ext j; fin_cases j <;> simp
    have hup_t (t : ℕ) : WithLp.toLp 2 (Function.update (WithLp.ofLp (X t)) 0 (P 0)) =
        WithLp.toLp 2 (Function.update (WithLp.ofLp P) 1 (X t 1)) := by
      ext j; fin_cases j <;> simp
    rw [hup, IsZeroSum.apply G hZS _,
      G.expectedPayoff_update_eq_re_trace_mul_payoffGrad 1 P (ergodicAvg X T 1),
      ergodicAvg_apply, smul_mul_assoc, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      RCLike.smul_re, map_sum]
    simp_rw [hup_t, IsZeroSum.apply G hZS _,
      G.expectedPayoff_update_eq_re_trace_mul_payoffGrad 1 P, Finset.sum_neg_distrib, mul_neg]
  have hterm1 :
      G.expectedPayoff 0
          (WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 1 (P 1))) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          G.expectedPayoff 0 (WithLp.toLp 2 (Function.update (WithLp.ofLp (X t)) 1 (P 1))) := by
    have hup : WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 1 (P 1)) =
        WithLp.toLp 2 (Function.update (WithLp.ofLp P) 0 (ergodicAvg X T 0)) := by
      ext j; fin_cases j <;> simp
    have hup_t (t : ℕ) : WithLp.toLp 2 (Function.update (WithLp.ofLp (X t)) 1 (P 1)) =
        WithLp.toLp 2 (Function.update (WithLp.ofLp P) 0 (X t 0)) := by
      ext j; fin_cases j <;> simp
    rw [hup, G.expectedPayoff_update_eq_re_trace_mul_payoffGrad 0 P (ergodicAvg X T 0),
      ergodicAvg_apply, smul_mul_assoc, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      RCLike.smul_re, map_sum]
    simp_rw [hup_t, G.expectedPayoff_update_eq_re_trace_mul_payoffGrad 0 P]
  calc G.anchoredGap P (ergodicAvg X T)
      = G.expectedPayoff 0
            (WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 0 (P 0))) -
          G.expectedPayoff 0
            (WithLp.toLp 2 (Function.update (WithLp.ofLp (ergodicAvg X T)) 1 (P 1))) := by
          rw [anchoredGap_def, loss_def, loss_def]
    _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G.anchoredGap P (X t) := by
          rw [hterm0, hterm1, ← mul_sub, ← Finset.sum_sub_distrib]
          simp_rw [anchoredGap_def, loss_def]
    _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∑ i : Fin 2, RCLike.re (G.payoffGrad i (X t) * (P i - X t i)).trace := by
          simp_rw [hZS.anchoredGap_eq_sum_re_trace P]

end QuantumGame

end ZeroSumRegret

end Papers.arxiv_2311_02423
