module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404v1, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.NominalLosslessAndAsymptotics

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Appendix B: Asymptotic Optimal Value Tightness (`arXiv:2310.11404v1`)

Formalization of Appendix B (`main.tex:1173-1207`) of Dennis Gramlich, Carsten W. Scherer,
Hannah Häring, and Christian Ebenbauer, *Synthesis of constrained robust feedback policies and
model predictive control* (`arXiv:2310.11404v1`, `math.OC`, 2023): shifting the terminal matrix
`P_f` by `t • e_1 e_1ᵀ` shifts the open-loop objective Eq. (3) by `+t`; under strict
feasibility of Eq. (3), any feasible (in particular, optimal) trajectory `u` can be
approximated arbitrarily closely by strictly feasible trajectories, so `\tilde{\nu}^{-1} - t`
achieves `≤ nominalCost sys x₀ Pf N u + δ` for all sufficiently large `t ≥ 0` and the optimal
shifted SDP value converges to the optimal cost of Eq. (3) as `t → ∞`.

## Main declarations

- `Papers.arxiv_2310_11404.terminalShiftMat`: rank-one terminal offset `e_1 e_1ᵀ`.
- `Papers.arxiv_2310_11404.nominalCost_add_terminalShift`: exact identity
  `nominalCost sys x₀ (Pf + t • terminalShiftMat n) N u = nominalCost sys x₀ Pf N u + t`.
- `Papers.arxiv_2310_11404.asymptotic_optimal_value_shift`: asymptotic tightness of the shifted
  SDP upper bound `\tilde{\nu}^{-1} - t` for any strictly feasible trajectory `u`.
- `Papers.arxiv_2310_11404.asymptotic_optimal_value_shift_of_feasible`: extension to every
  feasible (possibly non-strictly-feasible) trajectory `u` (`main.tex:1206`).
- `Papers.arxiv_2310_11404.nominalOptimalCost`,
  `Papers.arxiv_2310_11404.shiftedSDPOptimalCost`,
  `Papers.arxiv_2310_11404.tendsto_shiftedSDPOptimalCost`: infimum optimal-value convergence
  `shiftedSDPOptimalCost sys x₀ Pf N t → nominalOptimalCost sys x₀ Pf N` as `t → ∞`
  (`main.tex:1206`).
-/

public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

section AppendixB

variable {n m p r s : ℕ}

/-- Rank-one constant terminal cost shift `e_1 e_1ᵀ = single (Sum.inl ()) (Sum.inl ()) 1`. -/
def terminalShiftMat (n : ℕ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.single (Sum.inl ()) (Sum.inl ()) 1

theorem terminalShiftMat_def (n : ℕ) :
    terminalShiftMat n = Matrix.single (Sum.inl ()) (Sum.inl ()) 1 := by
  rw [terminalShiftMat]

theorem terminalShiftMat_isSymm (n : ℕ) : (terminalShiftMat n).IsSymm := by
  ext (u1 | i1) (u2 | i2) <;> simp [terminalShiftMat]

theorem terminalShiftMat_posSemidef (n : ℕ) : (terminalShiftMat n).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using terminalShiftMat_isSymm n, fun v ↦ ?_⟩
  simp [terminalShiftMat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, mul_self_nonneg]

@[simp]
theorem quadForm_terminalShiftMat (x : Fin n → ℝ) :
    quadForm (terminalShiftMat n) (augVec x) = 1 := by
  simp [quadForm_def, terminalShiftMat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    augVec_def]

/-- Replacing `P_f` by `P_f + t • e_1 e_1ᵀ` shifts the nominal finite-horizon cost by `+t`
(`main.tex:1175-1176`). -/
theorem nominalCost_add_terminalShift (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) (u : ℕ → Fin m → ℝ) (t : ℝ) :
    nominalCost sys x₀ (Pf + t • terminalShiftMat n) N u =
      nominalCost sys x₀ Pf N u + t := by
  simp only [nominalCost_def, quadForm_add, quadForm_smul, quadForm_terminalShiftMat, mul_one]
  ring

/-- **Appendix B (`main.tex:1173-1207`)**:
Given any strictly feasible input sequence `u` for Eq. (3) and any tolerance `δ > 0`,
for every sufficiently large `t ≥ 0` the convexified SDP Eq. (8) with shifted
terminal matrix `P_f + t e_1 e_1ᵀ` admits a strictly feasible solution whose cost bound
`\tilde{\nu}^{-1} - t` satisfies `\tilde{\nu}^{-1} - t ≤ nominalCost sys x₀ Pf N u + δ`. -/
theorem asymptotic_optimal_value_shift (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    {u : ℕ → Fin m → ℝ} (hu_strict : IsNominalStrictlyFeasible sys x₀ N u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T,
      ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
        (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
        (ν_tilde : ℝ)
        (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
        0 < ν_tilde ∧
        (∀ k ≤ N, (P_tilde k).PosDef) ∧
        (∀ k < N, (linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)).PosDef) ∧
        (linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde).PosDef ∧
        Z.trace < ν_tilde ∧
        ((Pf + t • terminalShiftMat n)⁻¹ - P_tilde N).PosDef ∧
        (∀ k < N, ∀ i : Fin s,
          (linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i).PosDef) ∧
        ν_tilde⁻¹ - t ≤ nominalCost sys x₀ Pf N u + δ := by
  let x := nominalState sys x₀ u
  let y := nominalPerfOut sys x₀ u
  let v := nominalConstrOut sys x₀ u
  let z : ℕ → Unit ⊕ Fin n → ℝ := fun k ↦ augVec (x k)
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ k < N, ∀ i : Fin s, v k i ⬝ᵥ v k i ≤ 1 - ε := by
    by_cases h_empty : IsEmpty (Fin N × Fin s)
    · refine ⟨1 / 2, by norm_num, by norm_num, fun k hk i ↦ ?_⟩
      exact False.elim (h_empty.false (⟨k, hk⟩, i))
    · rw [not_isEmpty_iff] at h_empty
      let S_pairs : Finset (Fin N × Fin s) := Finset.univ
      have hS_ne : S_pairs.Nonempty := Finset.univ_nonempty
      let m_max : ℝ := S_pairs.sup' hS_ne fun p0 ↦ v p0.1.1 p0.2 ⬝ᵥ v p0.1.1 p0.2
      have hm_lt : m_max < 1 := by
        rw [Finset.sup'_lt_iff]
        intro p0 _
        exact hu_strict p0.1.1 p0.1.2 p0.2
      have hm_nonneg : 0 ≤ m_max := by
        obtain ⟨p0, hp0⟩ := hS_ne
        exact le_trans (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
          (Finset.le_sup' (fun q0 : Fin N × Fin s ↦ v q0.1.1 q0.2 ⬝ᵥ v q0.1.1 q0.2) hp0)
      refine ⟨(1 - m_max) / 2, by linarith, by linarith, fun k hk i ↦ ?_⟩
      have hle : v k i ⬝ᵥ v k i ≤ m_max :=
        Finset.le_sup' (fun q0 : Fin N × Fin s ↦ v q0.1.1 q0.2 ⬝ᵥ v q0.1.1 q0.2)
          (Finset.mem_univ (⟨k, hk⟩, i))
      linarith
  obtain ⟨ε, hε_pos, hε_lt, hv_eps⟩ := hε_exists
  let SY : ℝ := ∑ k ∈ Finset.range N, y k ⬝ᵥ y k
  have hSY_nonneg : 0 ≤ SY :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hPf_zN_pos : 0 < quadForm Pf (z N) := by
    rw [quadForm_def]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hPf).2 (augVec_ne_zero (x N))
  let δ₀ : ℝ := min (δ / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ) zero_lt_one
  have hδ₀_le_half : δ₀ ≤ δ / 2 := min_le_left _ _
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_right _ _
  let T : ℝ := max 0 (ε⁻¹ * SY + ε⁻¹ - quadForm Pf (z N))
  refine ⟨T, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht_ge : ε⁻¹ * SY + ε⁻¹ ≤ quadForm Pf (z N) + t := by
    have := le_trans (le_max_right _ _) ht; linarith
  let Pf_t := Pf + t • terminalShiftMat n
  have hPf_t : Pf_t.PosDef := by
    dsimp [Pf_t]; rw [add_comm]
    exact Matrix.PosDef.posSemidef_add ((terminalShiftMat_posSemidef n).smul ht_nonneg) hPf
  have hPf_t_val : quadForm Pf_t (z N) = quadForm Pf (z N) + t := by
    simp [Pf_t, z, quadForm_add, quadForm_smul, quadForm_terminalShiftMat]
  let M_t : ℝ := quadForm Pf_t (z N) + δ₀
  have hMt_pos : 0 < M_t := by dsimp [M_t]; rw [hPf_t_val]; linarith
  let c : ℕ → ℝ := fun j ↦ (∑ k ∈ Finset.Ico j N, y k ⬝ᵥ y k) + M_t
  have hc_ge_Mt : ∀ j, M_t ≤ c j := fun j ↦ by
    have hs : 0 ≤ ∑ k ∈ Finset.Ico j N, y k ⬝ᵥ y k :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _
    dsimp [c]; linarith
  have hc_pos : ∀ j, 0 < c j := fun j ↦ lt_of_lt_of_le hMt_pos (hc_ge_Mt j)
  have hc_diss : ∀ k < N, c (k + 1) + y k ⬝ᵥ y k ≤ c k := fun k hk ↦ by
    have hico : Finset.Ico k N = insert k (Finset.Ico (k + 1) N) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    dsimp [c]; rw [hico, Finset.sum_insert (by simp)]; linarith
  let ν_tilde : ℝ := (c 0 + δ₀)⁻¹
  have hc0_add_pos : 0 < c 0 + δ₀ := by linarith [hc_pos 0]
  have hν_tilde_pos : 0 < ν_tilde := inv_pos.mpr hc0_add_pos
  have hc_constr : ∀ k < N, ∀ i : Fin s, ν_tilde⁻¹ * (v k i ⬝ᵥ v k i) ≤ c k := by
    intro k hk i
    rw [inv_inv (c 0 + δ₀)]
    have h1 : (c 0 + δ₀) * (v k i ⬝ᵥ v k i) ≤ (c 0 + δ₀) * (1 - ε) :=
      mul_le_mul_of_nonneg_left (hv_eps k hk i) hc0_add_pos.le
    have hc0_eq : c 0 = SY + M_t := by simp [c, SY, Nat.Ico_zero_eq_range]
    have h2 : (c 0 + δ₀) * (1 - ε) ≤ M_t := by
      rw [hc0_eq]
      have hmul : ε * (ε⁻¹ * SY + ε⁻¹) ≤ ε * M_t := by
        apply mul_le_mul_of_nonneg_left _ hε_pos.le
        dsimp [M_t]; rw [hPf_t_val]; linarith
      have hsimpl : ε * (ε⁻¹ * SY + ε⁻¹) = SY + 1 := by field_simp [hε_pos.ne']
      have hSY_nn : 0 ≤ SY + δ₀ := by linarith
      nlinarith
    linarith [hc_ge_Mt k]
  have hc0_lt : c 0 * ν_tilde < 1 := by
    dsimp [ν_tilde]; rw [← div_eq_mul_inv, div_lt_one hc0_add_pos]; linarith
  have hcN_ge : quadForm Pf_t (z N) ≤ c N := by dsimp [M_t] at hc_ge_Mt; linarith [hc_ge_Mt N]
  obtain ⟨P_α, K_α, Z_α, hP, hcost, hinit, hZtr, hterm, hconstr⟩ :=
    exists_strictly_feasible_from_c_seq sys x₀ hPf_t N u c ν_tilde hc_pos hν_tilde_pos
      hc_diss hc_constr hc0_lt hcN_ge
  refine ⟨P_α, K_α, ν_tilde, Z_α, hν_tilde_pos, hP, hcost, hinit, hZtr, hterm, hconstr, ?_⟩
  have hν_inv : ν_tilde⁻¹ = c 0 + δ₀ := inv_inv (c 0 + δ₀)
  have hc0_eq : c 0 = SY + M_t := by simp [c, SY, Nat.Ico_zero_eq_range]
  rw [hν_inv, hc0_eq, nominalCost_def]
  dsimp [M_t, SY, y, z, x]
  rw [hPf_t_val]
  linarith

private lemma nominalState_convexCombo (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u₁ u₂ : ℕ → Fin m → ℝ) (θ : ℝ) (k : ℕ) :
    nominalState sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) k =
      (1 - θ) • nominalState sys x₀ u₁ k + θ • nominalState sys x₀ u₂ k := by
  induction k with
  | zero =>
    ext j
    simp [nominalState_zero]
    ring
  | succ k ih =>
    rw [nominalState_succ, ih, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext j
    simp only [nominalState_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma nominalPerfOut_convexCombo (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u₁ u₂ : ℕ → Fin m → ℝ) (θ : ℝ) (k : ℕ) :
    nominalPerfOut sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) k =
      (1 - θ) • nominalPerfOut sys x₀ u₁ k + θ • nominalPerfOut sys x₀ u₂ k := by
  rw [nominalPerfOut_def, nominalState_convexCombo, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext j
  simp only [nominalPerfOut_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma nominalConstrOut_convexCombo (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (u₁ u₂ : ℕ → Fin m → ℝ) (θ : ℝ) (k : ℕ) (i : Fin s) :
    nominalConstrOut sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) k i =
      (1 - θ) • nominalConstrOut sys x₀ u₁ k i + θ • nominalConstrOut sys x₀ u₂ k i := by
  rw [nominalConstrOut_def, nominalState_convexCombo, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext j
  simp only [nominalConstrOut_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_convexCombo_le {d : ℕ} (a b : Fin d → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((1 - θ) • a + θ • b) ⬝ᵥ ((1 - θ) • a + θ • b) ≤
      (1 - θ) * (a ⬝ᵥ a) + θ * (b ⬝ᵥ b) := by
  have hdiff :
      (1 - θ) * (a ⬝ᵥ a) + θ * (b ⬝ᵥ b) -
        ((1 - θ) • a + θ • b) ⬝ᵥ ((1 - θ) • a + θ • b) =
      θ * (1 - θ) * ∑ j : Fin d, (a j - b j) ^ 2 := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnn : 0 ≤ θ * (1 - θ) * ∑ j : Fin d, (a j - b j) ^ 2 :=
    mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  linarith

private lemma quadForm_convexCombo_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (z₁ z₂ : ι → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    quadForm M ((1 - θ) • z₁ + θ • z₂) ≤
      (1 - θ) * quadForm M z₁ + θ * quadForm M z₂ := by
  have hMt : Mᵀ = M := by simpa using hM.1.eq
  have hsym : z₁ ⬝ᵥ (M *ᵥ z₂) = z₂ ⬝ᵥ (M *ᵥ z₁) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMt, dotProduct_comm]
  have hdiff :
      (1 - θ) * quadForm M z₁ + θ * quadForm M z₂ -
        quadForm M ((1 - θ) • z₁ + θ • z₂) =
      θ * (1 - θ) * quadForm M (z₁ - z₂) := by
    simp only [quadForm_def, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hsym]
    ring
  have hq_nn : 0 ≤ quadForm M (z₁ - z₂) := by
    simpa [quadForm_def] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (z₁ - z₂)
  have hnn : 0 ≤ θ * (1 - θ) * quadForm M (z₁ - z₂) :=
    mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) hq_nn
  linarith

private lemma augVec_convexCombo (x₁ x₂ : Fin n → ℝ) (θ : ℝ) :
    augVec ((1 - θ) • x₁ + θ • x₂) = (1 - θ) • augVec x₁ + θ • augVec x₂ := by
  ext (u | i)
  · simp [augVec_def]
  · simp [augVec_def]

private lemma nominalCost_convexCombo_le (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (u₁ u₂ : ℕ → Fin m → ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    nominalCost sys x₀ Pf N (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) ≤
      (1 - θ) * nominalCost sys x₀ Pf N u₁ + θ * nominalCost sys x₀ Pf N u₂ := by
  simp only [nominalCost_def]
  have hsum :
      (∑ k ∈ Finset.range N,
        nominalPerfOut sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) k ⬝ᵥ
          nominalPerfOut sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) k) ≤
      (1 - θ) * (∑ k ∈ Finset.range N,
        nominalPerfOut sys x₀ u₁ k ⬝ᵥ nominalPerfOut sys x₀ u₁ k) +
      θ * (∑ k ∈ Finset.range N,
        nominalPerfOut sys x₀ u₂ k ⬝ᵥ nominalPerfOut sys x₀ u₂ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [nominalPerfOut_convexCombo]
    exact dotProduct_convexCombo_le _ _ hθ0 hθ1
  have hterm :
      quadForm Pf (augVec (nominalState sys x₀ (fun j ↦ (1 - θ) • u₁ j + θ • u₂ j) N)) ≤
      (1 - θ) * quadForm Pf (augVec (nominalState sys x₀ u₁ N)) +
        θ * quadForm Pf (augVec (nominalState sys x₀ u₂ N)) := by
    rw [nominalState_convexCombo, augVec_convexCombo]
    exact quadForm_convexCombo_le hPf.posSemidef _ _ hθ0 hθ1
  linarith

/-- Any feasible trajectory `u` of Eq. (3) can be approximated arbitrarily closely in
cost by a strictly feasible trajectory whenever Eq. (3) admits at least one strictly
feasible trajectory (`main.tex:1206`). -/
theorem exists_strictlyFeasible_cost_lt (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    {u u_strict : ℕ → Fin m → ℝ}
    (hu : IsNominalFeasible sys x₀ N u)
    (hu_strict : IsNominalStrictlyFeasible sys x₀ N u_strict)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u_s : ℕ → Fin m → ℝ,
      IsNominalStrictlyFeasible sys x₀ N u_s ∧
      nominalCost sys x₀ Pf N u_s < nominalCost sys x₀ Pf N u + δ := by
  let diff := nominalCost sys x₀ Pf N u_strict - nominalCost sys x₀ Pf N u
  let θ : ℝ := if diff ≤ 0 then 1 / 2 else min (1 / 2) (δ / (2 * diff))
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    split_ifs with hd
    · norm_num
    · have hd_pos : 0 < diff := by linarith
      exact lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    split_ifs with hd
    · norm_num
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let u_s : ℕ → Fin m → ℝ := fun j ↦ (1 - θ) • u j + θ • u_strict j
  refine ⟨u_s, fun k hk i ↦ ?_, ?_⟩
  · rw [nominalConstrOut_convexCombo]
    have hcv := dotProduct_convexCombo_le
      (nominalConstrOut sys x₀ u k i) (nominalConstrOut sys x₀ u_strict k i)
      hθ_pos.le hθ_lt.le
    have h1 : (1 - θ) * (nominalConstrOut sys x₀ u k i ⬝ᵥ nominalConstrOut sys x₀ u k i) ≤
        1 - θ := by
      have := mul_le_mul_of_nonneg_left (hu k hk i) (sub_nonneg.mpr hθ_lt.le)
      linarith
    have h2 : θ * (nominalConstrOut sys x₀ u_strict k i ⬝ᵥ
        nominalConstrOut sys x₀ u_strict k i) < θ := by
      have := mul_lt_mul_of_pos_left (hu_strict k hk i) hθ_pos
      linarith
    linarith
  · have hcost_le := nominalCost_convexCombo_le sys x₀ hPf N u u_strict hθ_pos.le hθ_lt.le
    have hrewrite : (1 - θ) * nominalCost sys x₀ Pf N u + θ * nominalCost sys x₀ Pf N u_strict =
        nominalCost sys x₀ Pf N u + θ * diff := by
      dsimp [diff]; ring
    rw [hrewrite] at hcost_le
    have hθ_diff : θ * diff < δ := by
      dsimp [θ]
      split_ifs with hd
      · have hmul : (1 / 2 : ℝ) * diff ≤ 0 := by nlinarith
        linarith
      · have hd_pos : 0 < diff := by linarith
        have hle : min (1 / 2) (δ / (2 * diff)) ≤ δ / (2 * diff) := min_le_right _ _
        have hmul : min (1 / 2) (δ / (2 * diff)) * diff ≤ (δ / (2 * diff)) * diff :=
          mul_le_mul_of_nonneg_right hle hd_pos.le
        have hsimp : (δ / (2 * diff)) * diff = δ / 2 := by
          field_simp [hd_pos.ne']
        linarith
    linarith

/-- **Appendix B (`main.tex:1206`) — Extension to arbitrary feasible trajectories**:
If Eq. (3) is strictly feasible, then for ANY feasible (possibly non-strictly-feasible,
e.g. optimal) trajectory `u` of Eq. (3) and any tolerance `δ > 0`, for every sufficiently
large `t ≥ 0` the shifted SDP Eq. (8) with `P_f + t e_1 e_1ᵀ` admits a strictly
feasible solution whose cost bound satisfies `\tilde{\nu}^{-1} - t ≤ nominalCost sys x₀ Pf N u + δ`.
-/
theorem asymptotic_optimal_value_shift_of_feasible
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (hstrict_feas : ∃ u_strict : ℕ → Fin m → ℝ, IsNominalStrictlyFeasible sys x₀ N u_strict)
    {u : ℕ → Fin m → ℝ} (hu : IsNominalFeasible sys x₀ N u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T,
      ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
        (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
        (ν_tilde : ℝ)
        (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
        0 < ν_tilde ∧
        (∀ k ≤ N, (P_tilde k).PosDef) ∧
        (∀ k < N, (linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)).PosDef) ∧
        (linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde).PosDef ∧
        Z.trace < ν_tilde ∧
        ((Pf + t • terminalShiftMat n)⁻¹ - P_tilde N).PosDef ∧
        (∀ k < N, ∀ i : Fin s,
          (linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i).PosDef) ∧
        ν_tilde⁻¹ - t ≤ nominalCost sys x₀ Pf N u + δ := by
  obtain ⟨u_strict, hu_strict⟩ := hstrict_feas
  obtain ⟨u_s, hu_s_strict, hu_s_cost⟩ :=
    exists_strictlyFeasible_cost_lt sys x₀ hPf N hu hu_strict (half_pos hδ)
  obtain ⟨T, hT0, hT⟩ :=
    asymptotic_optimal_value_shift sys x₀ hPf N hu_s_strict (half_pos hδ)
  refine ⟨T, hT0, fun t ht ↦ ?_⟩
  obtain ⟨P_tilde, K_tilde, ν_tilde, Z, hν, hP, hcost, hinit, hZ, hterm, hconstr, hval⟩ := hT t ht
  exact ⟨P_tilde, K_tilde, ν_tilde, Z, hν, hP, hcost, hinit, hZ, hterm, hconstr, by linarith⟩

/-- Optimal finite-horizon cost of Eq. (3) (`main.tex:167-177`): infimum of
`nominalCost sys x₀ Pf N u` over all feasible input sequences `u`. -/
noncomputable def nominalOptimalCost (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) : ℝ :=
  sInf { c : ℝ | ∃ u : ℕ → Fin m → ℝ, IsNominalFeasible sys x₀ N u ∧
    c = nominalCost sys x₀ Pf N u }

theorem nominalOptimalCost_def (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) :
    nominalOptimalCost sys x₀ Pf N =
      sInf { c : ℝ | ∃ u : ℕ → Fin m → ℝ, IsNominalFeasible sys x₀ N u ∧
        c = nominalCost sys x₀ Pf N u } := by
  rw [nominalOptimalCost]

/-- Optimal shifted SDP value `\inf (\tilde{\nu}^{-1} - t)` over feasible certificates of
Eq. (8) with shifted terminal matrix `P_f + t e_1 e_1ᵀ`
(`main.tex:1173-1207`). -/
noncomputable def shiftedSDPOptimalCost (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
      (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
      (ν_tilde : ℝ)
      (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      0 < ν_tilde ∧
      (∀ k ≤ N, (P_tilde k).PosDef) ∧
      (∀ k < N, 0 ≤ linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)) ∧
      0 ≤ linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde ∧
      Z.trace ≤ ν_tilde ∧
      P_tilde N ≤ (Pf + t • terminalShiftMat n)⁻¹ ∧
      (∀ k < N, ∀ i : Fin s,
        0 ≤ linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i) ∧
      c = ν_tilde⁻¹ - t }

theorem shiftedSDPOptimalCost_def (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ) (t : ℝ) :
    shiftedSDPOptimalCost sys x₀ Pf N t =
      sInf { c : ℝ | ∃ (P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
          (K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
          (ν_tilde : ℝ)
          (Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
          0 < ν_tilde ∧
          (∀ k ≤ N, (P_tilde k).PosDef) ∧
          (∀ k < N, 0 ≤ linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k)) ∧
          0 ≤ linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde ∧
          Z.trace ≤ ν_tilde ∧
          P_tilde N ≤ (Pf + t • terminalShiftMat n)⁻¹ ∧
          (∀ k < N, ∀ i : Fin s,
            0 ≤ linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i) ∧
          c = ν_tilde⁻¹ - t } := by
  rw [shiftedSDPOptimalCost]

private lemma nominalCost_nonneg (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (u : ℕ → Fin m → ℝ) :
    0 ≤ nominalCost sys x₀ Pf N u := by
  rw [nominalCost_def]
  have h1 : 0 ≤ ∑ k ∈ Finset.range N,
      nominalPerfOut sys x₀ u k ⬝ᵥ nominalPerfOut sys x₀ u k :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ quadForm Pf (augVec (nominalState sys x₀ u N)) := by
    simpa [quadForm_def] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPf.posSemidef).2
        (augVec (nominalState sys x₀ u N))
  linarith

private lemma nominalOptimalCost_le_of_feasible
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    {u : ℕ → Fin m → ℝ} (hu : IsNominalFeasible sys x₀ N u) :
    nominalOptimalCost sys x₀ Pf N ≤ nominalCost sys x₀ Pf N u := by
  rw [nominalOptimalCost_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact nominalCost_nonneg sys x₀ hPf N w

private lemma nominalOptimalCost_le_of_sdpSol
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t)
    {P_tilde : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    {K_tilde : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ}
    {ν_tilde : ℝ} {Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hν : 0 < ν_tilde)
    (hP : ∀ k ≤ N, (P_tilde k).PosDef)
    (hcost : ∀ k < N, 0 ≤ linearCostMatrix (sys k) (P_tilde k) (P_tilde (k + 1)) (K_tilde k))
    (hinit : 0 ≤ linearInitialMatrix x₀ (P_tilde 0) Z ν_tilde)
    (hZ : Z.trace ≤ ν_tilde)
    (hterm : P_tilde N ≤ (Pf + t • terminalShiftMat n)⁻¹)
    (hconstr : ∀ k < N, ∀ i : Fin s,
      0 ≤ linearConstraintMatrix (sys k) (P_tilde k) (K_tilde k) ν_tilde i) :
    nominalOptimalCost sys x₀ Pf N ≤ ν_tilde⁻¹ - t := by
  let Pf_t := Pf + t • terminalShiftMat n
  have hPf_t : Pf_t.PosDef := by
    dsimp [Pf_t]; rw [add_comm]
    exact Matrix.PosDef.posSemidef_add ((terminalShiftMat_posSemidef n).smul ht) hPf
  let P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := fun k ↦ (P_tilde k)⁻¹
  let K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ := fun k ↦ K_tilde k * P k
  let ν : ℝ := ν_tilde⁻¹
  have hν_pos : 0 < ν := inv_pos.mpr hν
  have hP_symm : ∀ k ≤ N, (P k).IsSymm := fun k hk ↦ (hP k hk).inv.1.eq
  have hPf_t_symm : Pf_t.IsSymm := hPf_t.1.eq
  have hbell : ∀ k < N, bellmanLMI (sys k) (P k) (P (k + 1)) (K k) := fun k hk ↦
    (thm_peak_gain_controller_synthesis (sys k)
      (hP k (Nat.le_of_lt hk)) (hP (k + 1) (Nat.succ_le_of_lt hk))
      (hP N (le_refl N)) hPf_t (K_tilde k) hν x₀).1.mpr (hcost k hk)
  have hinit' : initialLMI (P 0) x₀ ν :=
    (thm_peak_gain_controller_synthesis (sys 0)
      (hP 0 (Nat.zero_le N)) (hP 0 (Nat.zero_le N))
      (hP N (le_refl N)) hPf_t (K_tilde 0) hν x₀).2.1.mpr ⟨Z, hinit, hZ⟩
  have hterm' : terminalLMI (P N) Pf_t :=
    (thm_peak_gain_controller_synthesis (sys 0)
      (hP N (le_refl N)) (hP N (le_refl N))
      (hP N (le_refl N)) hPf_t (K_tilde 0) hν x₀).2.2.1.mpr hterm
  have hconstr' : ∀ k < N, constraintLMI (sys k) (P k) (K k) ν := fun k hk ↦
    (thm_peak_gain_controller_synthesis (sys k)
      (hP k (Nat.le_of_lt hk)) (hP k (Nat.le_of_lt hk))
      (hP N (le_refl N)) hPf_t (K_tilde k) hν x₀).2.2.2.mpr (hconstr k hk)
  let u_cl : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (closedLoopState sys x₀ K k)
  have hcl := nominal_closedLoop_performance_and_feasibility sys x₀ hPf_t_symm N P hP_symm
    K hν_pos hbell hinit' hterm' hconstr'
  have hopt_le := nominalOptimalCost_le_of_feasible sys x₀ hPf N hcl.1
  have hshift := nominalCost_add_terminalShift sys x₀ Pf N u_cl t
  have hcost_bound : nominalCost sys x₀ Pf N u_cl + t ≤ ν_tilde⁻¹ := by
    have hcl2 : nominalCost sys x₀ Pf_t N u_cl ≤ ν_tilde⁻¹ := hcl.2
    dsimp [Pf_t] at hcl2
    rw [hshift] at hcl2
    exact hcl2
  linarith

/-- For every `t ≥ 0`, the optimal cost of Eq. (3) is a lower bound on the shifted SDP
optimal value `shiftedSDPOptimalCost sys x₀ Pf N t` whenever Eq. (3) is strictly
feasible. -/
theorem nominalOptimalCost_le_shiftedSDPOptimalCost
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (hstrict_feas : ∃ u_strict : ℕ → Fin m → ℝ, IsNominalStrictlyFeasible sys x₀ N u_strict)
    {t : ℝ} (ht : 0 ≤ t) :
    nominalOptimalCost sys x₀ Pf N ≤ shiftedSDPOptimalCost sys x₀ Pf N t := by
  let Pf_t := Pf + t • terminalShiftMat n
  have hPf_t : Pf_t.PosDef := by
    dsimp [Pf_t]; rw [add_comm]
    exact Matrix.PosDef.posSemidef_add ((terminalShiftMat_posSemidef n).smul ht) hPf
  obtain ⟨P_tilde, K_tilde, ν_tilde, Z, hν, hP, hcost, hinit, hZ, hterm, hconstr⟩ :=
    (thm_lossless_case sys x₀ hPf_t N).mp hstrict_feas
  rw [shiftedSDPOptimalCost_def]
  refine le_csInf ?_ ?_
  · refine ⟨ν_tilde⁻¹ - t, P_tilde, K_tilde, ν_tilde, Z, hν, hP, ?_, ?_, hZ.le, ?_, ?_, rfl⟩
    · exact fun k hk ↦ Matrix.le_iff.mpr (by simpa using (hcost k hk).posSemidef)
    · exact Matrix.le_iff.mpr (by simpa using hinit.posSemidef)
    · exact Matrix.le_iff.mpr (by simpa using hterm.posSemidef)
    · exact fun k hk i ↦ Matrix.le_iff.mpr (by simpa using (hconstr k hk i).posSemidef)
  · rintro _ ⟨P_t, K_t, ν_t, Z_t, hν_t, hP_t, hcost_t, hinit_t, hZ_t, hterm_t, hconstr_t, rfl⟩
    exact nominalOptimalCost_le_of_sdpSol sys x₀ hPf N ht hν_t hP_t hcost_t hinit_t hZ_t
      hterm_t hconstr_t

/-- **Appendix B (`main.tex:1206`) — Infimum Convergence Theorem**:
If Eq. (3) is strictly feasible and `Pf.PosDef`, then as `t → ∞`, the shifted SDP
optimal value `shiftedSDPOptimalCost sys x₀ Pf N t` converges to the optimal cost
`nominalOptimalCost sys x₀ Pf N` of Eq. (3). -/
theorem tendsto_shiftedSDPOptimalCost
    (sys : ℕ → NominalStepData n m p r s) (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.PosDef) (N : ℕ)
    (hstrict_feas : ∃ u_strict : ℕ → Fin m → ℝ, IsNominalStrictlyFeasible sys x₀ N u_strict) :
    Filter.Tendsto (fun t ↦ shiftedSDPOptimalCost sys x₀ Pf N t)
      Filter.atTop (nhds (nominalOptimalCost sys x₀ Pf N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u_strict, hu_strict⟩ := hstrict_feas
  let S : Set ℝ := { c : ℝ | ∃ u : ℕ → Fin m → ℝ, IsNominalFeasible sys x₀ N u ∧
    c = nominalCost sys x₀ Pf N u }
  have hS_ne : S.Nonempty := ⟨nominalCost sys x₀ Pf N u_strict, u_strict,
    fun k hk i ↦ (hu_strict k hk i).le, rfl⟩
  have hlt : nominalOptimalCost sys x₀ Pf N < nominalOptimalCost sys x₀ Pf N + ε / 2 := by
    linarith
  obtain ⟨c, ⟨u_opt, hu_opt, rfl⟩, hc_lt⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨w, _, rfl⟩; exact nominalCost_nonneg sys x₀ hPf N w⟩ hS_ne).mp hlt
  obtain ⟨T, hT0, hT⟩ := asymptotic_optimal_value_shift_of_feasible sys x₀ hPf N
    ⟨u_strict, hu_strict⟩ hu_opt (half_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans hT0 ht
  have hlow := nominalOptimalCost_le_shiftedSDPOptimalCost sys x₀ hPf N ⟨u_strict, hu_strict⟩ ht0
  obtain ⟨P_tilde, K_tilde, ν_tilde, Z, hν, hP, hcost, hinit, hZ, hterm, hconstr, hval⟩ := hT t ht
  have hbdd : BddBelow { c : ℝ | ∃ (P_t : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
      (K_t : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
      (ν_t : ℝ)
      (Z_t : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      0 < ν_t ∧
      (∀ k ≤ N, (P_t k).PosDef) ∧
      (∀ k < N, 0 ≤ linearCostMatrix (sys k) (P_t k) (P_t (k + 1)) (K_t k)) ∧
      0 ≤ linearInitialMatrix x₀ (P_t 0) Z_t ν_t ∧
      Z_t.trace ≤ ν_t ∧
      P_t N ≤ (Pf + t • terminalShiftMat n)⁻¹ ∧
      (∀ k < N, ∀ i : Fin s,
        0 ≤ linearConstraintMatrix (sys k) (P_t k) (K_t k) ν_t i) ∧
      c = ν_t⁻¹ - t } := by
    refine ⟨nominalOptimalCost sys x₀ Pf N, ?_⟩
    rintro _ ⟨P_t, K_t, ν_t, Z_t, hν_t, hP_t, hcost_t, hinit_t, hZ_t, hterm_t, hconstr_t, rfl⟩
    exact nominalOptimalCost_le_of_sdpSol sys x₀ hPf N ht0 hν_t hP_t hcost_t hinit_t hZ_t
      hterm_t hconstr_t
  have hupp_mem : shiftedSDPOptimalCost sys x₀ Pf N t ≤ ν_tilde⁻¹ - t := by
    rw [shiftedSDPOptimalCost_def]
    refine csInf_le hbdd ⟨P_tilde, K_tilde, ν_tilde, Z, hν, hP, ?_, ?_, hZ.le, ?_, ?_, rfl⟩
    · exact fun k hk ↦ Matrix.le_iff.mpr (by simpa using (hcost k hk).posSemidef)
    · exact Matrix.le_iff.mpr (by simpa using hinit.posSemidef)
    · exact Matrix.le_iff.mpr (by simpa using hterm.posSemidef)
    · exact fun k hk i ↦ Matrix.le_iff.mpr (by simpa using (hconstr k hk i).posSemidef)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AppendixB

end Papers.arxiv_2310_11404
