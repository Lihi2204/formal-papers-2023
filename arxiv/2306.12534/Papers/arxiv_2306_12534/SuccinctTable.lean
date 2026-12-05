module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12534.Defs

import Papers.arxiv_2306_12534.Concentration

/-!
# Existence of a Succinct Representative Answer Table (Section 4.1)

This module formalizes Section 4.1 (`main.tex:1034-1171`) of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`):

- `exists_unit_norm_protocol` (Lemma Unit norm, `main.tex:1034-1045`): reducing any `(k, n)`-COVG
  protocol for the `(s, ξ)`-game to a unit-output protocol for the `(s, √d * ξ)`-game.
- `succMatrices` (`A_suc`) and `card_succMatrices_ge` (`main.tex:1081`): at least a `1 / 4`
  fraction of matrices achieve conditional success probability `≥ 1 / 4`.
- `spread_output_prob_ge` (Lemma \ref{lem:spread}, `main.tex:1085-1116`): for `A ∈ A_suc`,
  Bob's output avoids any `exp(s / 8)`-sized set of balls of radius `1 / d^8` with probability at
  least `1 / 8`.
- `prob_large_cover_ge` (Lemma \ref{lem:probabilistic-v}, `main.tex:1128-1156`): a random
  collection `V` of `K * m_grp` vectors yields a `(1 / d^8)`-cover of `orthEntries` of size at
  least `K` with probability at least `1 - K * (7 / 8) ^ m_grp`.
- `exists_succinct_vector_set` (Lemma \ref{lem:exist-v}, `main.tex:1160-1167`): existence of a
  deterministic succinct set `V*` with `|V*| ≤ K * m_grp` for which at least `|SignMatrix| / 8`
  matrices have `(1 / d^8)`-cover size at least `K`.
-/

public section

noncomputable section

open Metric ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. Unit-Norm Protocol Reduction (`main.tex:1034-1045`) -/

/-- **Lemma (Unit norm, `main.tex:1034-1045`)**: if `P` is a deterministic `(k, n)`-COVG
protocol solving the `(s, ξ)`-game with probability at least `p` (where `1 ≤ d`, `1 ≤ s`,
`0 ≤ ξ`), then there exists a deterministic unit-output `(k, n)`-COVG protocol solving the
`(s, √d * ξ)`-game with probability at least `p`. -/
theorem exists_unit_norm_protocol {d k n : ℕ} (hd : 1 ≤ d) {s ξ p : ℝ}
    (hs : 1 ≤ s) (hξ : 0 ≤ ξ) (P : DetCOVGProtocol d k n) (hP : P.Succeeds s ξ p) :
    ∃ Q : DetCOVGProtocol d k n, Q.IsUnitOutput ∧ Q.Succeeds s (Real.sqrt d * ξ) p := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (s / (d : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let Q : DetCOVGProtocol d k n :=
    { msg := P.msg
      rows := P.rows
      rows_mem := P.rows_mem
      bobOut := fun M v R =>
        let x := P.bobOut M v R
        if Real.sqrt (s / (d : ℝ)) ≤ ‖x‖ then (‖x‖)⁻¹ • x else e0
      bobOut_mem_ball := fun M v R => by
        rw [mem_unitBall_iff]
        dsimp only
        split_ifs with hx
        · have hx_pos : 0 < ‖P.bobOut M v R‖ := lt_of_lt_of_le hsqrt_pos hx
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
        · rw [he0_norm] }
  refine ⟨Q, ?_, ?_⟩
  · rw [DetCOVGProtocol.isUnitOutput_iff]
    intro M v R
    dsimp only [Q]
    split_ifs with hx
    · have hx_pos : 0 < ‖P.bobOut M v R‖ := lt_of_lt_of_le hsqrt_pos hx
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    · exact he0_norm
  · rw [DetCOVGProtocol.succeeds_iff, DetCOVGProtocol.successProb_eq] at hP ⊢
    refine hP.trans (uniformProb_mono fun ⟨A, v⟩ hsucc => ?_)
    rw [DetCOVGProtocol.succeedsOn_iff] at hsucc ⊢
    obtain ⟨hAx, hcorr⟩ := hsucc
    set x := P.output A v
    have hx_ball : ‖x‖ ≤ 1 := mem_unitBall_iff.mp (P.output_mem_ball A v)
    have hx_ge : Real.sqrt (s / (d : ℝ)) ≤ ‖x‖ := by
      calc
        Real.sqrt (s / (d : ℝ)) ≤ |⟪rademacherSphereVec d v, x⟫_ℝ| := hcorr
        _ ≤ ‖rademacherSphereVec d v‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖x‖ := by rw [norm_rademacherSphereVec hd]
        _ = ‖x‖ := one_mul _
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hsqrt_pos hx_ge
    have hQout : Q.output A v = (‖x‖)⁻¹ • x := by
      rw [DetCOVGProtocol.output_eq]
      dsimp only [Q]
      rw [← DetCOVGProtocol.output_eq]
      simp only [x, hx_ge, ↓reduceIte]
    rw [hQout]
    constructor
    · rw [matMulInfNorm_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      have hinv_le : (‖x‖)⁻¹ ≤ Real.sqrt d := by
        have h1 : (‖x‖)⁻¹ ≤ (Real.sqrt (s / (d : ℝ)))⁻¹ := inv_anti₀ hsqrt_pos hx_ge
        have h2 : (Real.sqrt (s / (d : ℝ)))⁻¹ ≤ Real.sqrt d := by
          rw [inv_le_comm₀ hsqrt_pos (Real.sqrt_pos.mpr hd_pos), ← Real.sqrt_inv]
          refine Real.sqrt_le_sqrt ?_
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right hs hd_pos.le
        exact h1.trans h2
      calc
        (‖x‖)⁻¹ * matMulInfNorm A x ≤ (‖x‖)⁻¹ * ξ :=
          mul_le_mul_of_nonneg_left hAx (inv_nonneg.mpr hx_pos.le)
        _ ≤ Real.sqrt d * ξ := mul_le_mul_of_nonneg_right hinv_le hξ
    · rw [inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      have hone_le : 1 ≤ (‖x‖)⁻¹ := one_le_inv₀ hx_pos |>.mpr hx_ball
      calc
        Real.sqrt (s / (d : ℝ)) ≤ |⟪rademacherSphereVec d v, x⟫_ℝ| := hcorr
        _ = 1 * |⟪rademacherSphereVec d v, x⟫_ℝ| := (one_mul _).symm
        _ ≤ (‖x‖)⁻¹ * |⟪rademacherSphereVec d v, x⟫_ℝ| :=
          mul_le_mul_of_nonneg_right hone_le (abs_nonneg _)

/-! ### 2. Successful Matrices `A_suc` (`main.tex:1081`) -/

/-- The set $\mathcal{A}_{\mathrm{suc}}$ of sign matrices on which `P` succeeds with conditional
probability at least `1 / 4` over `v` (`main.tex:1081`). -/
def succMatrices {d k n : ℕ} (P : DetCOVGProtocol d k n) (s ξ' : ℝ) :
    Finset (SignMatrix (d / 2) d) :=
  let _ : DecidablePred (fun A : SignMatrix (d / 2) d =>
    (1 / 4 : ℝ) ≤ uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v)) :=
    Classical.decPred _
  Finset.univ.filter fun A : SignMatrix (d / 2) d =>
    (1 / 4 : ℝ) ≤ uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v)

/-- Membership characterization for `succMatrices`. -/
theorem mem_succMatrices_iff {d k n : ℕ} (P : DetCOVGProtocol d k n) (s ξ' : ℝ)
    {A : SignMatrix (d / 2) d} :
    A ∈ succMatrices P s ξ' ↔
      (1 / 4 : ℝ) ≤ uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) := by
  classical
  simp [succMatrices]

/-- Reverse Markov bound (`main.tex:1081`): if `P` succeeds with probability at least `1 / 2`
over uniform `(A, v)`, then `|succMatrices P s ξ'| ≥ |SignMatrix (d / 2) d| / 4`. -/
theorem card_succMatrices_ge {d k n : ℕ} (P : DetCOVGProtocol d k n) {s ξ' : ℝ}
    (hP : P.Succeeds s ξ' (1 / 2)) :
    (1 / 4 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) ≤ (succMatrices P s ξ').card := by
  classical
  rw [DetCOVGProtocol.succeeds_iff, DetCOVGProtocol.successProb_eq, uniformProb_eq_div] at hP
  have hApos : (0 : ℝ) < Fintype.card (SignMatrix (d / 2) d) := Nat.cast_pos.mpr Fintype.card_pos
  have hvpos : (0 : ℝ) < Fintype.card (Fin d → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_prob : (1 / 2 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) ≤
      ∑ A : SignMatrix (d / 2) d, uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) := by
    have hcard : (countPred (fun p : SignMatrix (d / 2) d × (Fin d → Bool) =>
        P.SucceedsOn s ξ' p.1 p.2) : ℝ) =
        ∑ A : SignMatrix (d / 2) d,
          (countPred (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      simp_rw [countPred_eq_card_filter]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
        (fun _ _ _ _ h => Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
    simp_rw [uniformProb_eq_div]
    rw [← Finset.sum_div, ← hcard]
    rw [Fintype.card_prod, Nat.cast_mul, le_div_iff₀ (mul_pos hApos hvpos)] at hP
    rw [le_div_iff₀ hvpos]
    linarith
  have hsplit : ∑ A : SignMatrix (d / 2) d,
      uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) ≤
      ((succMatrices P s ξ').card : ℝ) +
        (1 / 4 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun A : SignMatrix (d / 2) d => A ∈ succMatrices P s ξ')]
    have h1 : ∑ A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∈ succMatrices P s ξ'),
        uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) ≤
        ((succMatrices P s ξ').card : ℝ) := by
      calc
        ∑ A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∈ succMatrices P s ξ'),
            uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v)
            ≤ ∑ _A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∈ succMatrices P s ξ'),
                (1 : ℝ) :=
              Finset.sum_le_sum fun A _ => uniformProb_le_one _
        _ = ((Finset.univ.filter (fun A : SignMatrix (d / 2) d =>
              A ∈ succMatrices P s ξ')).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ((succMatrices P s ξ').card : ℝ) := by
              congr 1; simp
    have h2 : ∑ A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∉ succMatrices P s ξ'),
        uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v) ≤
        (1 / 4 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) := by
      calc
        ∑ A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∉ succMatrices P s ξ'),
            uniformProb (fun v : Fin d → Bool => P.SucceedsOn s ξ' A v)
            ≤ ∑ _A ∈ Finset.univ.filter (fun A : SignMatrix (d / 2) d => A ∉ succMatrices P s ξ'),
                (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun A hA => ?_
              have hnot : A ∉ succMatrices P s ξ' := (Finset.mem_filter.mp hA).2
              exact le_of_not_ge ((mem_succMatrices_iff P s ξ').not.mp hnot)
        _ = ((Finset.univ.filter (fun A : SignMatrix (d / 2) d =>
              A ∉ succMatrices P s ξ')).card : ℝ) * (1 / 4 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (SignMatrix (d / 2) d) : ℝ) * (1 / 4 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
        _ = (1 / 4 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) := mul_comm _ _
    linarith
  linarith

/-! ### 3. Lemma 4.5 (`lem:spread`): Spread of Protocol Outputs -/

/-- **Lemma \ref{lem:spread} (`main.tex:1085-1116`)**: for `2 ≤ d`, `32 ≤ s`, any
`A ∈ succMatrices P s ξ'`, and any finite set `Y` of vectors in the unit ball with
`|Y| ≤ exp (s / 8)`, Bob's output on `(A, v)` satisfies both `‖A x‖_∞ ≤ ξ'` and
`‖x - y‖ > 1 / d^8` for all `y ∈ Y` with probability at least `1 / 8` over `v`. -/
theorem spread_output_prob_ge {d k n : ℕ} (hd : 2 ≤ d)
    (P : DetCOVGProtocol d k n) {s ξ' : ℝ} (hs : 32 ≤ s)
    {A : SignMatrix (d / 2) d} (hA : A ∈ succMatrices P s ξ')
    (Y : Finset (EuclideanSpace ℝ (Fin d)))
    (hY_norm : ∀ y ∈ Y, ‖y‖ ≤ 1)
    (hY_card : (Y.card : ℝ) ≤ Real.exp (s / 8)) :
    (1 / 8 : ℝ) ≤ uniformProb (fun v : Fin d → Bool =>
      matMulInfNorm A (P.output A v) ≤ ξ' ∧
      ∀ y ∈ Y, (1 / (d : ℝ) ^ 8) < ‖P.output A v - y‖) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < s := by linarith
  let close : (Fin d → Bool) → Prop := fun v =>
    ∃ y ∈ Y, Real.sqrt (s / (2 * (d : ℝ))) ≤ |⟪rademacherSphereVec d v, y⟫_ℝ|
  -- Upper bound `uniformProb close ≤ 1 / 8`.
  have hclose : uniformProb close ≤ 1 / 8 := by
    have heach : ∀ y ∈ Y,
        uniformProb (fun v : Fin d → Bool =>
          Real.sqrt (s / (2 * (d : ℝ))) ≤ |⟪rademacherSphereVec d v, y⟫_ℝ|) ≤
          2 * Real.exp (-(s / 4)) := by
      intro y hy
      have htail := rademacherSphere_inner_tail_of_norm_le_one (by omega : 0 < d) (hY_norm y hy)
        (t := Real.sqrt (s / (2 * (d : ℝ)))) (Real.sqrt_nonneg _)
      have hexp : (d : ℝ) * (Real.sqrt (s / (2 * (d : ℝ)))) ^ 2 / 2 = s / 4 := by
        rw [Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne']
        ring
      rwa [hexp] at htail
    have hsum : uniformProb close ≤ (Y.card : ℝ) * (2 * Real.exp (-(s / 4))) := by
      calc
        uniformProb close
            ≤ ∑ y ∈ Y, uniformProb (fun v : Fin d → Bool =>
                Real.sqrt (s / (2 * (d : ℝ))) ≤ |⟪rademacherSphereVec d v, y⟫_ℝ|) :=
              uniformProb_exists_le Y _
        _ ≤ ∑ _y ∈ Y, (2 * Real.exp (-(s / 4))) := Finset.sum_le_sum heach
        _ = (Y.card : ℝ) * (2 * Real.exp (-(s / 4))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_mul : Real.exp (s / 8) * (2 * Real.exp (-(s / 4))) = 2 * Real.exp (-(s / 8)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hexp_le : 2 * Real.exp (-(s / 8)) ≤ 1 / 8 := by
      have h4 : (4 : ℝ) ≤ s / 8 := by linarith
      have he4 : (16 : ℝ) ≤ Real.exp (s / 8) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (16 : ℝ) ≤ Real.exp 4 := by
          have : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
          norm_num at this
          exact this
        exact hpow.trans (Real.exp_le_exp.mpr h4)
      rw [Real.exp_neg]
      have hinv : (Real.exp (s / 8))⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4
      linarith
    calc
      uniformProb close ≤ (Y.card : ℝ) * (2 * Real.exp (-(s / 4))) := hsum
      _ ≤ Real.exp (s / 8) * (2 * Real.exp (-(s / 4))) :=
            mul_le_mul_of_nonneg_right hY_card (by positivity)
      _ = 2 * Real.exp (-(s / 8)) := hexp_mul
      _ ≤ 1 / 8 := hexp_le
  -- Deterministic separation: if `P.SucceedsOn s ξ' A v`, then `close v` or the spread event holds.
  have hgap : Real.sqrt (s / (2 * (d : ℝ))) + 1 / (d : ℝ) ^ 8 < Real.sqrt (s / (d : ℝ)) := by
    have hsqrt2 : (Real.sqrt 2)⁻¹ < (3 / 4 : ℝ) := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hsq : ((4 / 3 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsplit : Real.sqrt (s / (2 * (d : ℝ))) = (Real.sqrt 2)⁻¹ * Real.sqrt (s / (d : ℝ)) := by
      have hrew : s / (2 * (d : ℝ)) = 2⁻¹ * (s / (d : ℝ)) := by ring
      rw [hrew, Real.sqrt_mul (by norm_num), Real.sqrt_inv]
    have hsd_lb : 1 / Real.sqrt d ≤ Real.sqrt (s / (d : ℝ)) := by
      rw [one_div, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have h1 : 1 / (d : ℝ) ^ 8 < (1 / 4 : ℝ) * (1 / Real.sqrt d) := by
      have hsqrt_le_d : Real.sqrt d ≤ (d : ℝ) := by
        have : (Real.sqrt d) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hd_pos.le]; nlinarith
        nlinarith [Real.sqrt_nonneg d]
      have h4d : 4 * (d : ℝ) < (d : ℝ) ^ 8 := by
        have h27 : (2 : ℝ) ^ 7 ≤ (d : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hd2 7
        have hpow8 : (d : ℝ) ^ 8 = (d : ℝ) * (d : ℝ) ^ 7 := by ring
        nlinarith [show (2 : ℝ) ^ 7 = 128 by norm_num]
      calc
        1 / (d : ℝ) ^ 8 < 1 / (4 * (d : ℝ)) :=
          one_div_lt_one_div_of_lt (by positivity) h4d
        _ ≤ 1 / (4 * Real.sqrt d) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (1 / 4 : ℝ) * (1 / Real.sqrt d) := by ring
    have h2 : (1 / 4 : ℝ) * Real.sqrt (s / (d : ℝ)) <
        Real.sqrt (s / (d : ℝ)) - Real.sqrt (s / (2 * (d : ℝ))) := by
      rw [hsplit]
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < s / (d : ℝ))]
    linarith [mul_le_mul_of_nonneg_left hsd_lb (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hcov : ∀ v : Fin d → Bool, P.SucceedsOn s ξ' A v →
      close v ∨ (matMulInfNorm A (P.output A v) ≤ ξ' ∧
        ∀ y ∈ Y, (1 / (d : ℝ) ^ 8) < ‖P.output A v - y‖) := by
    intro v hsucc
    rw [DetCOVGProtocol.succeedsOn_iff] at hsucc
    by_cases hfar : ∀ y ∈ Y, (1 / (d : ℝ) ^ 8) < ‖P.output A v - y‖
    · exact Or.inr ⟨hsucc.1, hfar⟩
    · left
      push Not at hfar
      obtain ⟨y, hy, hdist⟩ := hfar
      refine ⟨y, hy, ?_⟩
      by_contra hlt
      push Not at hlt
      have htri : |⟪rademacherSphereVec d v, P.output A v⟫_ℝ| ≤
          |⟪rademacherSphereVec d v, y⟫_ℝ| + (1 / (d : ℝ) ^ 8) := by
        have hsub : ⟪rademacherSphereVec d v, P.output A v⟫_ℝ =
            ⟪rademacherSphereVec d v, y⟫_ℝ +
              ⟪rademacherSphereVec d v, P.output A v - y⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
        have hcs : |⟪rademacherSphereVec d v, P.output A v - y⟫_ℝ| ≤ 1 / (d : ℝ) ^ 8 := by
          calc
            |⟪rademacherSphereVec d v, P.output A v - y⟫_ℝ|
                ≤ ‖rademacherSphereVec d v‖ * ‖P.output A v - y‖ := abs_real_inner_le_norm _ _
            _ = 1 * ‖P.output A v - y‖ := by rw [norm_rademacherSphereVec (by omega)]
            _ = ‖P.output A v - y‖ := one_mul _
            _ ≤ 1 / (d : ℝ) ^ 8 := hdist
        rw [hsub]
        linarith [abs_add_le ⟪rademacherSphereVec d v, y⟫_ℝ
          ⟪rademacherSphereVec d v, P.output A v - y⟫_ℝ]
      linarith [hsucc.2]
  have hA' := (mem_succMatrices_iff P s ξ').mp hA
  have hun := (uniformProb_mono hcov).trans (uniformProb_or_le _ _)
  linarith

/-! ### 4. Lemma 4.7 (`lem:probabilistic-v`): Greedy Cover on Random `V` -/

/-- The `Finset` of vectors appearing in a grouped tuple
`V : Fin K → Fin m_grp → (Fin d → Bool)`. -/
def tupleFinset {d K m_grp : ℕ} (V : Fin K → Fin m_grp → (Fin d → Bool)) :
    Finset (Fin d → Bool) :=
  (Finset.univ : Finset (Fin K × Fin m_grp)).image fun p => V p.1 p.2

/-- Cardinality of `tupleFinset V` is at most `K * m_grp`. -/
theorem card_tupleFinset_le {d K m_grp : ℕ} (V : Fin K → Fin m_grp → (Fin d → Bool)) :
    (tupleFinset V).card ≤ K * m_grp := by
  unfold tupleFinset
  calc
    ((Finset.univ : Finset (Fin K × Fin m_grp)).image fun p => V p.1 p.2).card
        ≤ (Finset.univ : Finset (Fin K × Fin m_grp)).card := Finset.card_image_le
    _ = K * m_grp := by simp

/-- Inductively constructed `(1 / d^8)`-separated subset of `orthEntries` across `i` groups
of `m_grp` vectors (matching the greedy construction in the proof of Lemma
\ref{lem:probabilistic-v}, `main.tex:1137-1156`). -/
private def greedyCover {d k n m_grp : ℕ} (P : DetCOVGProtocol d k n) (ξ' : ℝ)
    (A : SignMatrix (d / 2) d) :
    (i : ℕ) → (Fin i → Fin m_grp → (Fin d → Bool)) → Finset (EuclideanSpace ℝ (Fin d))
  | 0, _ => ∅
  | i + 1, V => by
      classical
      let prev := greedyCover P ξ' A i (fun r => V r.castSucc)
      let good : Fin m_grp → Prop := fun j =>
        let x := P.output A (V (Fin.last i) j)
        matMulInfNorm A x ≤ ξ' ∧ ∀ y ∈ prev, (1 / (d : ℝ) ^ 8) < ‖x - y‖
      let s := Finset.univ.filter good
      exact if h : s.Nonempty then
        insert (P.output A (V (Fin.last i) (s.min' h))) prev
      else
        prev

/-- Every element of `greedyCover` lies in `orthEntries` for `tupleFinset V`. -/
private lemma greedyCover_subset_orthEntries {d k n m_grp : ℕ} (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (A : SignMatrix (d / 2) d) :
    ∀ (i : ℕ) (V : Fin i → Fin m_grp → (Fin d → Bool)),
      greedyCover P ξ' A i V ⊆ orthEntries P ξ' (P.msg A) A (tupleFinset V) := by
  intro i
  induction i with
  | zero =>
      intro V
      simp [greedyCover]
  | succ i ih =>
      classical
      intro V
      have hsub_tuple : tupleFinset (fun r : Fin i => V r.castSucc) ⊆ tupleFinset V := by
        intro v hv
        simp only [tupleFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hv ⊢
        obtain ⟨r, j, rfl⟩ := hv
        exact ⟨r.castSucc, j, rfl⟩
      have hsub_orth :
          orthEntries P ξ' (P.msg A) A (tupleFinset (fun r : Fin i => V r.castSucc)) ⊆
            orthEntries P ξ' (P.msg A) A (tupleFinset V) := by
        intro x hx
        rw [mem_orthEntries_iff, mem_answerTable_iff] at hx ⊢
        obtain ⟨⟨v, hv, R, hR, rfl⟩, hAx⟩ := hx
        exact ⟨⟨v, hsub_tuple hv, R, hR, rfl⟩, hAx⟩
      have hprev_sub : greedyCover P ξ' A i (fun r => V r.castSucc) ⊆
          orthEntries P ξ' (P.msg A) A (tupleFinset V) :=
        (ih (fun r => V r.castSucc)).trans hsub_orth
      unfold greedyCover
      dsimp only
      split_ifs with hne
      · refine Finset.insert_subset_iff.mpr ⟨?_, hprev_sub⟩
        set j₀ := (Finset.univ.filter fun j : Fin m_grp =>
          matMulInfNorm A (P.output A (V (Fin.last i) j)) ≤ ξ' ∧
          ∀ y ∈ greedyCover P ξ' A i (fun r => V r.castSucc),
            1 / (d : ℝ) ^ 8 < ‖P.output A (V (Fin.last i) j) - y‖).min' hne
        have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        rw [mem_orthEntries_iff, mem_answerTable_iff]
        refine ⟨⟨V (Fin.last i) j₀, ?_, P.rows A (V (Fin.last i) j₀), ?_, ?_⟩, hj₀.1⟩
        · exact Finset.mem_image.mpr ⟨(Fin.last i, j₀), Finset.mem_univ _, rfl⟩
        · rw [validRowTuple_iff]
          exact fun j r hr => P.rows_mem A (V (Fin.last i) j₀) j r hr
        · exact (P.output_eq A (V (Fin.last i) j₀)).symm
      · exact hprev_sub

/-- Every element of `greedyCover` has norm at most `1`. -/
private lemma greedyCover_norm_le_one {d k n m_grp : ℕ} (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (A : SignMatrix (d / 2) d) :
    ∀ (i : ℕ) (V : Fin i → Fin m_grp → (Fin d → Bool)),
      ∀ x ∈ greedyCover P ξ' A i V, ‖x‖ ≤ 1 := by
  intro i
  induction i with
  | zero => intro V x hx; simp [greedyCover] at hx
  | succ i ih =>
      classical
      intro V x hx
      unfold greedyCover at hx
      dsimp only at hx
      split_ifs at hx with hne
      · rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_unitBall_iff.mp (P.output_mem_ball A (V (Fin.last i) (Finset.min' _ hne)))
        · exact ih (fun r => V r.castSucc) x hx
      · exact ih (fun r => V r.castSucc) x hx

/-- `greedyCover` is `(1 / d^8)`-separated. -/
private lemma greedyCover_separated {d k n m_grp : ℕ} (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (A : SignMatrix (d / 2) d) :
    ∀ (i : ℕ) (V : Fin i → Fin m_grp → (Fin d → Bool)),
      IsAlphaSeparated (greedyCover P ξ' A i V) (1 / (d : ℝ) ^ 8) := by
  intro i
  induction i with
  | zero =>
      intro V
      rw [isAlphaSeparated_iff]
      intro x hx; simp [greedyCover] at hx
  | succ i ih =>
      classical
      intro V
      unfold greedyCover
      dsimp only
      split_ifs with hne
      · rw [isAlphaSeparated_iff]
        set prev := greedyCover P ξ' A i (fun r => V r.castSucc)
        set j₀ := (Finset.univ.filter fun j : Fin m_grp =>
          matMulInfNorm A (P.output A (V (Fin.last i) j)) ≤ ξ' ∧
          ∀ y ∈ prev, 1 / (d : ℝ) ^ 8 < ‖P.output A (V (Fin.last i) j) - y‖).min' hne
        have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (hj₀.2 b hb).le
        · rw [norm_sub_rev]; exact (hj₀.2 a ha).le
        · exact (isAlphaSeparated_iff prev _).mp (ih (fun r => V r.castSucc)) a ha b hb hab
      · exact ih (fun r => V r.castSucc)

/-- Cardinality of `greedyCover` is at most `i`. -/
private lemma greedyCover_card_le {d k n m_grp : ℕ} (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (A : SignMatrix (d / 2) d) :
    ∀ (i : ℕ) (V : Fin i → Fin m_grp → (Fin d → Bool)),
      (greedyCover P ξ' A i V).card ≤ i := by
  intro i
  induction i with
  | zero => intro V; simp [greedyCover]
  | succ i ih =>
      classical
      intro V
      unfold greedyCover
      dsimp only
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih (fun r => V r.castSucc)))
      · exact (ih (fun r => V r.castSucc)).trans (Nat.le_succ i)

/-- **Lemma \ref{lem:probabilistic-v} (`main.tex:1128-1156`)**: for `2 ≤ d`, `32 ≤ s`,
`A ∈ succMatrices P s ξ'`, and `(K : ℝ) ≤ exp (s / 8)`, a uniformly random grouped collection
`V : Fin K → Fin m_grp → (Fin d → Bool)` fails to produce a `(1 / d^8)`-cover of `orthEntries`
of size at least `K` with probability at most `K * (7 / 8) ^ m_grp`. -/
theorem prob_large_cover_ge {d k n K m_grp : ℕ} (hd : 2 ≤ d)
    (P : DetCOVGProtocol d k n) {s ξ' : ℝ} (hs : 32 ≤ s)
    (hK : (K : ℝ) ≤ Real.exp (s / 8))
    {A : SignMatrix (d / 2) d} (hA : A ∈ succMatrices P s ξ') :
    uniformProb (fun V : Fin K → Fin m_grp → (Fin d → Bool) =>
      ¬ (K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
        (1 / (d : ℝ) ^ 8)).card)) ≤
      (K : ℝ) * (7 / 8 : ℝ) ^ m_grp := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- Product failure bound for `m_grp` independent draws from `Fin d → Bool`.
  have hprod_fail : ∀ (q : (Fin d → Bool) → Prop), uniformProb q ≤ 7 / 8 →
      uniformProb (fun w : Fin m_grp → (Fin d → Bool) => ∀ j : Fin m_grp, q (w j)) ≤
        (7 / 8 : ℝ) ^ m_grp := by
    intro q hq
    rw [uniformProb_eq_div, countPred_eq_card_filter] at hq ⊢
    have hcard_pi : (Finset.univ.filter fun w : Fin m_grp → (Fin d → Bool) =>
        ∀ j : Fin m_grp, q (w j)).card = (Finset.univ.filter q).card ^ m_grp := by
      have heq : (Finset.univ.filter fun w : Fin m_grp → (Fin d → Bool) =>
          ∀ j : Fin m_grp, q (w j)) =
          Fintype.piFinset (fun _ : Fin m_grp => Finset.univ.filter q) := by
        ext w
        simp [Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      simp
    rw [hcard_pi, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) hq m_grp
  -- Inductive bound on `greedyCover` shortfall for `i ≤ K`.
  have hind : ∀ i : ℕ, i ≤ K →
      uniformProb (fun V : Fin i → Fin m_grp → (Fin d → Bool) =>
        (greedyCover P ξ' A i V).card < i) ≤ (i : ℝ) * (7 / 8 : ℝ) ^ m_grp := by
    intro i
    induction i with
    | zero =>
        intro _
        have hfalse : ∀ V : Fin 0 → Fin m_grp → (Fin d → Bool),
            ((greedyCover P ξ' A 0 V).card < 0) ↔ False := fun _ => by simp
        rw [uniformProb_congr hfalse, uniformProb_const_false]
        simp
    | succ i ih =>
        intro hiK
        let e : (Fin (i + 1) → Fin m_grp → (Fin d → Bool)) ≃
            ((Fin i → Fin m_grp → (Fin d → Bool)) × (Fin m_grp → (Fin d → Bool))) :=
          { toFun := fun V => (fun r => V r.castSucc, V (Fin.last i))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun V => by
              funext r
              refine Fin.lastCases ?_ (fun j => ?_) r
              · simp
              · simp
            right_inv := fun ⟨Vprev, Vlast⟩ =>
              Prod.ext (funext fun r => by simp) (by simp) }
        let failPrev : (Fin (i + 1) → Fin m_grp → (Fin d → Bool)) → Prop := fun V =>
          (greedyCover P ξ' A i (e V).1).card < i
        let failStep : (Fin (i + 1) → Fin m_grp → (Fin d → Bool)) → Prop := fun V =>
          ∀ j : Fin m_grp, ¬ (matMulInfNorm A (P.output A ((e V).2 j)) ≤ ξ' ∧
            ∀ y ∈ greedyCover P ξ' A i (e V).1,
              (1 / (d : ℝ) ^ 8) < ‖P.output A ((e V).2 j) - y‖)
        have hcov : ∀ V : Fin (i + 1) → Fin m_grp → (Fin d → Bool),
            (greedyCover P ξ' A (i + 1) V).card < i + 1 →
            failPrev V ∨ failStep V := by
          intro V hlt
          by_cases hp : failPrev V
          · exact Or.inl hp
          · right
            by_contra hex
            dsimp only [failStep] at hex
            push Not at hex
            obtain ⟨j, hj⟩ := hex
            have hge : i ≤ (greedyCover P ξ' A i (e V).1).card := not_lt.mp hp
            have hstep_card : (greedyCover P ξ' A (i + 1) V).card =
                (greedyCover P ξ' A i (e V).1).card + 1 := by
              conv_lhs => unfold greedyCover
              dsimp only
              have hne : (Finset.univ.filter fun j : Fin m_grp =>
                  matMulInfNorm A (P.output A (V (Fin.last i) j)) ≤ ξ' ∧
                  ∀ y ∈ greedyCover P ξ' A i (fun r => V r.castSucc),
                    1 / (d : ℝ) ^ 8 < ‖P.output A (V (Fin.last i) j) - y‖).Nonempty :=
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
              simp only [hne, ↓reduceDIte]
              set j₀ := (Finset.univ.filter fun j : Fin m_grp =>
                matMulInfNorm A (P.output A (V (Fin.last i) j)) ≤ ξ' ∧
                ∀ y ∈ greedyCover P ξ' A i (fun r => V r.castSucc),
                  1 / (d : ℝ) ^ 8 < ‖P.output A (V (Fin.last i) j) - y‖).min' hne
              have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
              have hnotmem : P.output A (V (Fin.last i) j₀) ∉
                  greedyCover P ξ' A i (fun r => V r.castSucc) := by
                intro hmem
                have hgt := hj₀.2 _ hmem
                rw [sub_self, norm_zero] at hgt
                have hpos : (0 : ℝ) < 1 / (d : ℝ) ^ 8 := by positivity
                linarith
              rw [Finset.card_insert_of_notMem hnotmem]
              rfl
            omega
        have hprev_bound : uniformProb failPrev ≤ (i : ℝ) * (7 / 8 : ℝ) ^ m_grp := by
          have hmarg : uniformProb failPrev =
              uniformProb (fun U : Fin i → Fin m_grp → (Fin d → Bool) =>
                (greedyCover P ξ' A i U).card < i) := by
            let q : (Fin i → Fin m_grp → (Fin d → Bool)) → Prop := fun U =>
              (greedyCover P ξ' A i U).card < i
            rw [uniformProb_eq_div, uniformProb_eq_div,
              countPred_eq_card_filter, countPred_eq_card_filter]
            have hcard_bij : (Finset.univ.filter failPrev).card =
                (Finset.univ.filter q).card * Fintype.card (Fin m_grp → (Fin d → Bool)) := by
              rw [← Finset.card_univ (α := Fin m_grp → (Fin d → Bool)), ← Finset.card_product]
              refine Finset.card_bij (fun V _ => e V) (fun V hV => ?_)
                (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
                exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,
                  Finset.mem_univ _⟩
              · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                exact ⟨e.symm p, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by simpa [failPrev] using hp.1⟩,
                  e.apply_symm_apply p⟩
            rw [hcard_bij, Fintype.card_congr e, Fintype.card_prod]
            push_cast
            have hne : (Fintype.card (Fin m_grp → (Fin d → Bool)) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            rw [mul_div_mul_right _ _ hne]
          rw [hmarg]
          exact ih (by omega)
        have hstep_bound : uniformProb failStep ≤ (7 / 8 : ℝ) ^ m_grp := by
          rw [uniformProb_eq_div, countPred_eq_card_filter]
          let slice : (Fin i → Fin m_grp → (Fin d → Bool)) →
              (Fin m_grp → (Fin d → Bool)) → Prop := fun U w =>
            ∀ j : Fin m_grp, ¬ (matMulInfNorm A (P.output A (w j)) ≤ ξ' ∧
              ∀ y ∈ greedyCover P ξ' A i U, (1 / (d : ℝ) ^ 8) < ‖P.output A (w j) - y‖)
          have hcard_sum : (Finset.univ.filter failStep).card =
              ∑ U : Fin i → Fin m_grp → (Fin d → Bool), countPred (slice U) := by
            simp_rw [countPred_eq_card_filter]
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun V _ => ⟨(e V).1, (e V).2⟩) (fun V hV => ?_)
              (fun _ _ _ _ h => e.injective (Prod.ext (congrArg Sigma.fst h)
                (by simpa using congrArg Sigma.snd h)))
              (fun p hp => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩⟩
            · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
              exact ⟨e.symm (p.1, p.2), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa [failStep, slice] using hp⟩, by ext <;> simp⟩
          rw [hcard_sum, Nat.cast_sum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
          have htot : (0 : ℝ) < (Fintype.card (Fin i → Fin m_grp → (Fin d → Bool)) : ℝ) *
              (Fintype.card (Fin m_grp → (Fin d → Bool)) : ℝ) := by positivity
          rw [div_le_iff₀ htot]
          have hw_pos : (0 : ℝ) < Fintype.card (Fin m_grp → (Fin d → Bool)) :=
            Nat.cast_pos.mpr Fintype.card_pos
          have hslice : ∀ U : Fin i → Fin m_grp → (Fin d → Bool),
              (countPred (slice U) : ℝ) ≤
                (7 / 8 : ℝ) ^ m_grp * (Fintype.card (Fin m_grp → (Fin d → Bool)) : ℝ) := by
            intro U
            have hcard_Y : ((greedyCover P ξ' A i U).card : ℝ) ≤ Real.exp (s / 8) := by
              have hle : (greedyCover P ξ' A i U).card ≤ K :=
                (greedyCover_card_le P ξ' A i U).trans (by omega)
              exact (Nat.cast_le.mpr hle).trans hK
            have hspread := spread_output_prob_ge hd P hs hA (greedyCover P ξ' A i U)
              (greedyCover_norm_le_one P ξ' A i U) hcard_Y
            have hcompl : uniformProb (fun v : Fin d → Bool =>
                ¬ (matMulInfNorm A (P.output A v) ≤ ξ' ∧
                  ∀ y ∈ greedyCover P ξ' A i U, (1 / (d : ℝ) ^ 8) < ‖P.output A v - y‖)) ≤
                7 / 8 := by
              have hadd := uniformProb_add_compl (fun v : Fin d → Bool =>
                matMulInfNorm A (P.output A v) ≤ ξ' ∧
                ∀ y ∈ greedyCover P ξ' A i U, (1 / (d : ℝ) ^ 8) < ‖P.output A v - y‖)
              linarith
            have hp := hprod_fail _ hcompl
            rw [uniformProb_eq_div] at hp
            exact (div_le_iff₀ hw_pos).mp hp
          calc
            ∑ U : Fin i → Fin m_grp → (Fin d → Bool), (countPred (slice U) : ℝ)
                ≤ ∑ _U : Fin i → Fin m_grp → (Fin d → Bool),
                    (7 / 8 : ℝ) ^ m_grp * (Fintype.card (Fin m_grp → (Fin d → Bool)) : ℝ) :=
                  Finset.sum_le_sum fun U _ => hslice U
            _ = (7 / 8 : ℝ) ^ m_grp *
                  ((Fintype.card (Fin i → Fin m_grp → (Fin d → Bool)) : ℝ) *
                    (Fintype.card (Fin m_grp → (Fin d → Bool)) : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        have hun := (uniformProb_mono hcov).trans (uniformProb_or_le failPrev failStep)
        push_cast
        linarith
  have himp : ∀ V : Fin K → Fin m_grp → (Fin d → Bool),
      ¬ (K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
        (1 / (d : ℝ) ^ 8)).card) →
      (greedyCover P ξ' A K V).card < K := by
    intro V hfail
    by_contra hge
    have hK_le : K ≤ (greedyCover P ξ' A K V).card := not_lt.mp hge
    have hcov_le := card_le_alphaCover
      (greedyCover_subset_orthEntries P ξ' A K V)
      (greedyCover_separated P ξ' A K V)
    exact hfail (hK_le.trans hcov_le)
  exact (uniformProb_mono himp).trans (hind K le_rfl)

/-! ### 5. Lemma 4.8 (`lem:exist-v`): Existence of a Succinct Representative Set `V*` -/

/-- The set $\widetilde{\mathcal{A}}$ of nice matrices with respect to a vector set `V*` and
cover threshold `K` (`main.tex:1164`). -/
def niceMatrices {d k n : ℕ} (P : DetCOVGProtocol d k n) (s ξ' : ℝ)
    (V : Finset (Fin d → Bool)) (K : ℕ) : Finset (SignMatrix (d / 2) d) :=
  let _ : DecidablePred (fun A : SignMatrix (d / 2) d =>
    K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A V) (1 / (d : ℝ) ^ 8)).card) :=
    Classical.decPred _
  (succMatrices P s ξ').filter fun A =>
    K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A V) (1 / (d : ℝ) ^ 8)).card

/-- Membership characterization for `niceMatrices`. -/
theorem mem_niceMatrices_iff {d k n : ℕ} (P : DetCOVGProtocol d k n) (s ξ' : ℝ)
    (V : Finset (Fin d → Bool)) (K : ℕ) {A : SignMatrix (d / 2) d} :
    A ∈ niceMatrices P s ξ' V K ↔
      A ∈ succMatrices P s ξ' ∧
      K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A V) (1 / (d : ℝ) ^ 8)).card := by
  classical
  simp [niceMatrices]

/-- **Lemma \ref{lem:exist-v} (`main.tex:1160-1167`)**: for `2 ≤ d`, `32 ≤ s`, any
`P` with `P.Succeeds s ξ' (1 / 2)`, and parameters `K, m_grp` with `(K : ℝ) ≤ exp (s / 8)` and
`(K : ℝ) * (7 / 8) ^ m_grp ≤ 1 / 2`, there exists a succinct set `V* ⊆ Fin d → Bool` of size
`|V*| ≤ K * m_grp` such that `|niceMatrices P s ξ' V* K| ≥ |SignMatrix (d / 2) d| / 8`. -/
theorem exists_succinct_vector_set {d k n K m_grp : ℕ} (hd : 2 ≤ d)
    (P : DetCOVGProtocol d k n) {s ξ' : ℝ} (hs : 32 ≤ s)
    (hP : P.Succeeds s ξ' (1 / 2))
    (hK : (K : ℝ) ≤ Real.exp (s / 8))
    (hKm : (K : ℝ) * (7 / 8 : ℝ) ^ m_grp ≤ 1 / 2) :
    ∃ Vstar : Finset (Fin d → Bool),
      Vstar.card ≤ K * m_grp ∧
      (1 / 8 : ℝ) * (Fintype.card (SignMatrix (d / 2) d) : ℝ) ≤
        (niceMatrices P s ξ' Vstar K).card := by
  classical
  let τ := Fin K → Fin m_grp → (Fin d → Bool)
  have hτ_pos : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_ne : (Finset.univ : Finset τ).Nonempty := Finset.univ_nonempty
  -- Double count pairs `(A, V)` with `A ∈ succMatrices` and `A ∈ niceMatrices ... (tupleFinset V)`.
  have hsum_lb : (1 / 2 : ℝ) * ((succMatrices P s ξ').card : ℝ) * (Fintype.card τ : ℝ) ≤
      ∑ V : τ, ((niceMatrices P s ξ' (tupleFinset V) K).card : ℝ) := by
    have hswap : ∑ V : τ, ((niceMatrices P s ξ' (tupleFinset V) K).card : ℝ) =
        ∑ A ∈ succMatrices P s ξ',
          (countPred (fun V : τ =>
            K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
              (1 / (d : ℝ) ^ 8)).card) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      congr 1
      have h1 : ∀ V : τ, (niceMatrices P s ξ' (tupleFinset V) K).card =
          ∑ A ∈ succMatrices P s ξ',
            if K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
              (1 / (d : ℝ) ^ 8)).card then 1 else 0 := fun V => by
        unfold niceMatrices
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> rfl
      have h2 : ∀ A : SignMatrix (d / 2) d,
          countPred (fun V : τ =>
            K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
              (1 / (d : ℝ) ^ 8)).card) =
          ∑ V : τ,
            if K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
              (1 / (d : ℝ) ^ 8)).card then 1 else 0 := fun A => by
        rw [countPred_eq_card_filter, Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ A ∈ succMatrices P s ξ',
        (1 / 2 : ℝ) * (Fintype.card τ : ℝ) ≤
          (countPred (fun V : τ =>
            K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
              (1 / (d : ℝ) ^ 8)).card) : ℝ) := by
      intro A hA
      have hfail := (prob_large_cover_ge (m_grp := m_grp) hd P hs hK hA).trans hKm
      have hadd := uniformProb_add_compl (fun V : τ =>
        K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V)) (1 / (d : ℝ) ^ 8)).card)
      have hsucc : (1 / 2 : ℝ) ≤ uniformProb (fun V : τ =>
          K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
            (1 / (d : ℝ) ^ 8)).card) := by
        linarith
      rw [uniformProb_eq_div] at hsucc
      exact (le_div_iff₀ hτ_pos).mp hsucc
    calc
      (1 / 2 : ℝ) * ((succMatrices P s ξ').card : ℝ) * (Fintype.card τ : ℝ)
          = ∑ _A ∈ succMatrices P s ξ', (1 / 2 : ℝ) * (Fintype.card τ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ A ∈ succMatrices P s ξ',
            (countPred (fun V : τ =>
              K ≤ (alphaCover (orthEntries P ξ' (P.msg A) A (tupleFinset V))
                (1 / (d : ℝ) ^ 8)).card) : ℝ) :=
          Finset.sum_le_sum heach
  -- Pick a `V : τ` maximizing `(niceMatrices P s ξ' (tupleFinset V) K).card`.
  obtain ⟨V₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset τ)
    (fun V => (niceMatrices P s ξ' (tupleFinset V) K).card) hτ_ne
  refine ⟨tupleFinset V₀, card_tupleFinset_le V₀, ?_⟩
  have hsum_ub : ∑ V : τ, ((niceMatrices P s ξ' (tupleFinset V) K).card : ℝ) ≤
      (Fintype.card τ : ℝ) * ((niceMatrices P s ξ' (tupleFinset V₀) K).card : ℝ) := by
    calc
      ∑ V : τ, ((niceMatrices P s ξ' (tupleFinset V) K).card : ℝ)
          ≤ ∑ _V : τ, ((niceMatrices P s ξ' (tupleFinset V₀) K).card : ℝ) :=
            Finset.sum_le_sum fun V _ => Nat.cast_le.mpr (hmax V (Finset.mem_univ V))
      _ = (Fintype.card τ : ℝ) * ((niceMatrices P s ξ' (tupleFinset V₀) K).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hge_half : (1 / 2 : ℝ) * ((succMatrices P s ξ').card : ℝ) ≤
      ((niceMatrices P s ξ' (tupleFinset V₀) K).card : ℝ) := by
    have hmul : (1 / 2 : ℝ) * ((succMatrices P s ξ').card : ℝ) * (Fintype.card τ : ℝ) ≤
        ((niceMatrices P s ξ' (tupleFinset V₀) K).card : ℝ) * (Fintype.card τ : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hτ_pos
  have hsuc := card_succMatrices_ge P hP
  linarith

end Papers.arxiv_2306_12534
