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

public import Papers.arxiv_2311_02423.OnePointConvergence

/-!
# Concrete Nontrivial 2-Qubit Witness for Theorem 3

Provides a concrete nontrivial 2-qubit zero-sum witness (`exists_nontrivial_onePoint_thm3_witness`)
instantiating both the anchored-gap and saddle-gap forms of Theorem 3 via
`exists_onePointProcess`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Concrete Nontrivial 2-Qubit Zero-Sum Witness -/

section Witness

private def witnessCompKet (ω : Fin 2 × Fin 2) : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (Pi.single (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) (1 : ℂ))

private def witnessGame : QuantumGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2 × Fin 2) where
  povm ω := pureStateDensity (witnessCompKet ω)
  povm_posSemidef ω := posSemidef_pureStateDensity (witnessCompKet ω)
  povm_sum_eq_one := by
    ext a b
    simp only [Matrix.sum_apply, pureStateDensity_apply, witnessCompKet, Pi.single_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single (a 0, a 1)]
      · simp [show (fun j : Fin 2 ↦ if j = 0 then a 0 else a 1) = a by ext j; fin_cases j <;> rfl]
      · intro ω _ hω
        have hne : (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) ≠ a := fun h ↦
          hω <| Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
        simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ (a 0, a 1)) h
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun ω _ ↦
        if h1 : a = (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2)
        then by simp [h1, show b ≠ _ from fun h ↦ hab (h1.trans h.symm)] else by simp [h1]
  payoffObs i ω :=
    if i = 0 then (if ω.1 = ω.2 then 1 else -1) else (if ω.1 = ω.2 then -1 else 1)

private lemma witnessGame_isZeroSum : witnessGame.IsZeroSum := by
  rw [QuantumGame.isZeroSum_iff]; intro X
  rw [QuantumGame.expectedPayoff_def, QuantumGame.expectedPayoff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  change witnessGame.bornProb ω X * witnessGame.payoffObs 0 ω =
    -(witnessGame.bornProb ω X * witnessGame.payoffObs 1 ω)
  dsimp [witnessGame]; split_ifs <;> ring

private lemma witnessGame_expectedPayoff_zero {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)}
    (hX : (X 0).IsHermitian ∨ (X 1).IsHermitian) :
    witnessGame.expectedPayoff 0 X =
      ((X 0 0 0).re - (X 0 1 1).re) * ((X 1 0 0).re - (X 1 1 1).re) := by
  have hbp (a b : Fin 2) : witnessGame.bornProb (a, b) X = RCLike.re (X 0 a a * X 1 b b) := by
    let e : Fin 2 → Fin 2 := fun j ↦ if j = 0 then a else b
    have hstar : star (Pi.single e (1 : ℂ)) = (Pi.single e (1 : ℂ) : (Fin 2 → Fin 2) → ℂ) := by
      ext x; by_cases hx : x = e <;> simp [hx]
    rw [QuantumGame.bornProb_def, Matrix.trace_mul_comm]
    change RCLike.re
      (tensorProfile (fun i ↦ X i) * pureStateDensity (witnessCompKet (a, b))).trace = _
    rw [trace_mul_pureStateDensity,
      show (witnessCompKet (a, b)).ofLp = Pi.single e (1 : ℂ) from rfl,
      Matrix.mulVec_single, hstar, single_dotProduct]
    simp [e, tensorProfile_apply, Fin.prod_univ_two, Matrix.col_apply]
  have him (i) (hi : (X i).IsHermitian) (a : Fin 2) : (X i a a).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun hi.eq a) a)
  rw [QuantumGame.expectedPayoff_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, hbp 0 0, hbp 0 1, hbp 1 0, hbp 1 1]
  change _ * (1 : ℝ) + _ * (-1 : ℝ) + (_ * (-1 : ℝ) + _ * (1 : ℝ)) = _
  simp only [RCLike.re_to_complex, Complex.mul_re]
  rcases hX with h0 | h1 <;> [rw [him 0 h0 0, him 0 h0 1]; rw [him 1 h1 0, him 1 h1 1]] <;> ring

private lemma single_c_mul_trace (r s : Fin 2) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.single r s c * A).trace = c * A s r := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single r (fun _ _ hkr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hkr.symm])
    (by simp), Finset.sum_eq_single s (fun _ _ hks ↦ by simp [hks.symm]) (by simp)]; simp

private lemma witnessGame_payoffGrad_smooth :
    ∀ i, ∀ Z ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
      ∀ Z' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ‖witnessGame.payoffGrad i Z - witnessGame.payoffGrad i Z'‖ ≤ 4 * ‖Z - Z'‖ := by
  have hsingle_exp (j : Fin 2) (Z : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (hZ : Z ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      RCLike.re (M * witnessGame.payoffGrad j Z).trace =
        (if j = 0 then ((M 0 0).re - (M 1 1).re) * ((Z 1 0 0).re - (Z 1 1 1).re)
         else -(((Z 0 0 0).re - (Z 0 1 1).re) * ((M 0 0).re - (M 1 1).re))) := by
    rw [← witnessGame.expectedPayoff_update_eq_re_trace_mul_payoffGrad j Z M]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      have h1 : ((WithLp.toLp 2 (Function.update Z.ofLp 0 M)) 1).IsHermitian := by
        simpa [WithLp.ofLp_toLp] using (isDensityMatrix_of_mem_jointSpectraplex hZ 1).isHermitian
      rw [witnessGame_expectedPayoff_zero (Or.inr h1)]; simp
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [show witnessGame.expectedPayoff 1 (WithLp.toLp 2 (Function.update Z.ofLp 1 M)) =
          -witnessGame.expectedPayoff 0 (WithLp.toLp 2 (Function.update Z.ofLp 1 M)) by
        linarith [QuantumGame.IsZeroSum.apply _ witnessGame_isZeroSum
          (WithLp.toLp 2 (Function.update Z.ofLp 1 M))]]
      have h0 : ((WithLp.toLp 2 (Function.update Z.ofLp 1 M)) 0).IsHermitian := by
        simpa [WithLp.ofLp_toLp] using (isDensityMatrix_of_mem_jointSpectraplex hZ 0).isHermitian
      rw [witnessGame_expectedPayoff_zero (Or.inl h0)]; simp
  have hgrad_eq (j : Fin 2) (Z : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (hZ : Z ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2)) :
      witnessGame.payoffGrad j Z =
        Matrix.diagonal fun a : Fin 2 ↦
          (((if a = 0 then (if j = 0 then (Z 1 0 0).re - (Z 1 1 1).re else
              -((Z 0 0 0).re - (Z 0 1 1).re))
            else -(if j = 0 then (Z 1 0 0).re - (Z 1 1 1).re else
              -((Z 0 0 0).re - (Z 0 1 1).re))) : ℝ) : ℂ) := by
    ext s r
    have hre := hsingle_exp j Z hZ (Matrix.single r s (1 : ℂ))
    have him := hsingle_exp j Z hZ (Matrix.single r s (-Complex.I))
    rw [single_c_mul_trace, one_mul] at hre; rw [single_c_mul_trace] at him
    have him_eq : (witnessGame.payoffGrad j Z s r).im = 0 := by
      have him2 : RCLike.re (-Complex.I * witnessGame.payoffGrad j Z s r) =
          (witnessGame.payoffGrad j Z s r).im := by simp [RCLike.re_to_complex, Complex.mul_re]
      rw [← him2, him]; fin_cases j <;> fin_cases r <;> fin_cases s <;> simp
    have hre_eq : (witnessGame.payoffGrad j Z s r).re =
        (Matrix.diagonal (fun a : Fin 2 ↦
          (((if a = 0 then (if j = 0 then (Z 1 0 0).re - (Z 1 1 1).re else
              -((Z 0 0 0).re - (Z 0 1 1).re))
            else -(if j = 0 then (Z 1 0 0).re - (Z 1 1 1).re else
              -((Z 0 0 0).re - (Z 0 1 1).re))) : ℝ) : ℂ)) s r).re := by
      change RCLike.re (witnessGame.payoffGrad j Z s r) = _
      rw [hre]; fin_cases j <;> fin_cases r <;> fin_cases s <;> simp
    exact Complex.ext hre_eq
      (by rw [him_eq]; fin_cases j <;> fin_cases r <;> fin_cases s <;> simp)
  have hnorm_diag_sub (u v : ℝ) :
      ‖Matrix.diagonal (fun a : Fin 2 ↦ (((if a = 0 then u else -u) : ℝ) : ℂ)) -
        Matrix.diagonal (fun a : Fin 2 ↦ (((if a = 0 then v else -v) : ℝ) : ℂ))‖ ≤
        2 * |u - v| := by
    have hdiff : Matrix.diagonal (fun a : Fin 2 ↦ (((if a = 0 then u else -u) : ℝ) : ℂ)) -
        Matrix.diagonal (fun a : Fin 2 ↦ (((if a = 0 then v else -v) : ℝ) : ℂ)) =
        Matrix.diagonal (fun a : Fin 2 ↦ (((if a = 0 then u - v else -(u - v)) : ℝ) : ℂ)) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp; ring
    rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, zero_ne_one, one_ne_zero, ↓reduceIte,
      map_zero, add_zero, zero_add, Complex.normSq_ofReal]
    have hsq : (u - v) * (u - v) + -(u - v) * -(u - v) = 2 * |u - v| ^ 2 := by rw [sq_abs]; ring
    rw [hsq, ← Real.sqrt_sq (mul_nonneg zero_le_two (abs_nonneg (u - v)))]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (u - v)])
  have hdm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      |((A 0 0).re - (A 1 1).re) - ((B 0 0).re - (B 1 1).re)| ≤ 2 * ‖A - B‖ := by
    have hk (k : Fin 2) : |(A k k).re - (B k k).re| ≤ ‖A - B‖ :=
      (Complex.abs_re_le_norm ((A - B) k k)).trans (Matrix.norm_apply_le_frobenius_norm _ k k)
    rw [show ((A 0 0).re - (A 1 1).re) - ((B 0 0).re - (B 1 1).re) =
        ((A 0 0).re - (B 0 0).re) - ((A 1 1).re - (B 1 1).re) by ring]
    exact (abs_sub _ _).trans (by linarith [hk 0, hk 1])
  intro i Z hZ Z' hZ'; rw [hgrad_eq i Z hZ, hgrad_eq i Z' hZ']
  refine (hnorm_diag_sub _ _).trans ?_; fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte]
    have hp : ‖Z 1 - Z' 1‖ ≤ ‖Z - Z'‖ := PiLp.norm_apply_le (Z - Z') 1
    exact (mul_le_mul_of_nonneg_left (hdm (Z 1) (Z' 1)) zero_le_two).trans (by linarith)
  · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, neg_sub_neg]
    have hp : ‖Z' 0 - Z 0‖ ≤ ‖Z - Z'‖ := by
      rw [norm_sub_rev (Z' 0) (Z 0)]; exact PiLp.norm_apply_le (Z - Z') 0
    exact (mul_le_mul_of_nonneg_left (hdm (Z' 0) (Z 0)) zero_le_two).trans (by linarith)

/-- Concrete nontrivial 2-qubit zero-sum witness instantiating both the anchored-gap and
saddle-gap forms of Theorem 3 via `exists_onePointProcess`. -/
theorem exists_nontrivial_onePoint_thm3_witness :
    ∃ (G : QuantumGame (Fin 2) (fun _ : Fin 2 ↦ Fin 2) (Fin 2 × Fin 2))
      (Ω : Type) (mΩ : MeasurableSpace Ω)
      (P : @OnePointProcess _ _ _ _ _ _ _ _ _ G Ω mΩ)
      (Xstar : JointMatrix (fun _ : Fin 2 ↦ Fin 2)),
      G.IsZeroSum ∧ G.IsNashEquilibrium Xstar ∧
      (∃ X Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2),
        X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
        Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
        G.expectedPayoff 0 X ≠ G.expectedPayoff 0 Y) ∧
      let D : ℝ := (onePointMaxTangentDim (fun _ : Fin 2 ↦ Fin 2) : ℝ)
      let H : ℝ := Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2))
      let B : ℝ := 1
      let L : ℝ := 4
      let T : ℕ := 16
      (∀ i ω, |G.payoffObs i ω| ≤ B) ∧
      (∀ i, ∀ Z ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ Z' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖) ∧
      (∀ ω, P.Y₀ ω = 0) ∧
      (∀ t, P.γ t = (H / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹) ∧
      (∀ t, P.δ t = (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) * Real.sqrt (B / (4 * L))) ∧
      (∫ ω, G.anchoredGap Xstar (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
        2 ^ (3 / 4 : ℝ) * 8 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) / (T : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∫ ω, G.saddleGap (ergodicAvg (P.primalSeq ω) T) ∂P.μ ≤
        2 ^ (3 / 4 : ℝ) * 12 * H ^ (1 / 4 : ℝ) * D * Real.sqrt (B * L) /
          (T : ℝ) ^ (1 / 4 : ℝ)) := by
  let D : ℝ := (onePointMaxTangentDim (fun _ : Fin 2 ↦ Fin 2) : ℝ)
  let H : ℝ := Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2))
  let B : ℝ := 1; let L : ℝ := 4; let T : ℕ := 16
  let γ : ℝ := (H / (2 * (T : ℝ))) ^ (3 / 4 : ℝ) * (2 * D * Real.sqrt (B * L))⁻¹
  let δ : ℝ := (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) * Real.sqrt (B / (4 * L))
  have hH_pos : 0 < H := zero_lt_one.trans (one_lt_log_card_prod (d := fun _ : Fin 2 ↦ Fin 2))
  have hH_lt2 : H < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    calc ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hδ_pos : 0 < δ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by norm_num [B, L]))
  have hδ_safe : ∀ i : Fin 2, δ ≤ safetyRadius (Fin 2) := fun _ ↦ by
    have hrad : safetyRadius (Fin 2) = (Real.sqrt 2)⁻¹ := by
      rw [safetyRadius_eq_inv_sqrt (by decide)]; norm_num
    have hrpow_le : (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      have h32 : (2 : ℝ) * (T : ℝ) = 32 := by norm_num [T]
      rw [h32]; linarith
    have hsqrt_val : Real.sqrt (B / (4 * L)) = 1 / 4 := by
      rw [show B / (4 * L) = (1 / 4) ^ 2 by norm_num [B, L], Real.sqrt_sq (by norm_num)]
    have h4_le : (1 / 4 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num)), one_div, inv_inv]
      have : Real.sqrt 2 < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith [show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hrad]
    calc δ = (H / (2 * (T : ℝ))) ^ (1 / 4 : ℝ) * (1 / 4) := by
          dsimp only [δ]; rw [hsqrt_val]
      _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right hrpow_le (by norm_num)
      _ ≤ (Real.sqrt 2)⁻¹ := by linarith
  obtain ⟨Ω, mΩ, P, hY₀, hγ_eq, hδ_eq⟩ := exists_onePointProcess witnessGame 0
    (fun _ ↦ Matrix.isHermitian_zero) (fun _ ↦ γ) (fun _ ↦ δ) (fun _ ↦ hδ_pos)
    (fun _ i ↦ hδ_safe i)
  obtain ⟨Xstar, hNE⟩ := witnessGame.exists_isNashEquilibrium
  have hXstar_mem : Xstar ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) :=
    (witnessGame.isNashEquilibrium_iff.mp hNE).1
  have hB_obs : ∀ i ω, |witnessGame.payoffObs i ω| ≤ B := fun i ω ↦ by
    dsimp [witnessGame, B]; split_ifs <;> norm_num
  have hγ : ∀ t, P.γ t = γ := fun t ↦ by rw [hγ_eq]
  have hδ : ∀ t, P.δ t = δ := fun t ↦ by rw [hδ_eq]
  have hnontriv : ∃ X Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2),
      X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
      Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧
      witnessGame.expectedPayoff 0 X ≠ witnessGame.expectedPayoff 0 Y := by
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℂ))
    let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℂ))
    have he0 : ‖e0‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e0), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
    have he1 : ‖e1‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e1), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e1]
    let d0 := pureStateDensity e0; let d1 := pureStateDensity e1
    let X : JointMatrix (fun _ : Fin 2 ↦ Fin 2) := WithLp.toLp 2 fun _ ↦ d0
    let Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => d0 | 1 => d1)
    refine ⟨X, Y,
      mem_jointSpectraplex_of_forall fun _ ↦ isDensityMatrix_pureStateDensity_iff.mpr he0,
      mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr
        ⟨isDensityMatrix_pureStateDensity_iff.mpr he0,
          isDensityMatrix_pureStateDensity_iff.mpr he1⟩), ?_⟩
    rw [witnessGame_expectedPayoff_zero (Or.inl (isHermitian_pureStateDensity e0)),
      witnessGame_expectedPayoff_zero (Or.inl (isHermitian_pureStateDensity e0))]
    simp [X, Y, d0, d1, e0, e1, pureStateDensity_apply]; norm_num
  refine ⟨witnessGame, Ω, mΩ, P, Xstar, witnessGame_isZeroSum, hNE, hnontriv,
    hB_obs, witnessGame_payoffGrad_smooth, hY₀, hγ, hδ,
    onePoint_expected_anchoredGap_tuned_le witnessGame_isZeroSum P
      (by norm_num [B]) (by norm_num [L]) hB_obs witnessGame_payoffGrad_smooth
      hY₀ (by norm_num [T]) hγ hδ hXstar_mem,
    onePoint_expected_saddleGap_tuned_le witnessGame_isZeroSum P
      (by norm_num [B]) (by norm_num [L]) hB_obs witnessGame_payoffGrad_smooth
      hY₀ (by norm_num [T]) hγ hδ⟩

end Witness

end Papers.arxiv_2311_02423
