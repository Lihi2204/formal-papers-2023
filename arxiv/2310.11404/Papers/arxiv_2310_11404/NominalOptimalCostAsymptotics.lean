module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.NominalLosslessAndAsymptotics

/-!
# Appendix B: Asymptotic Optimal Value Tightness (`arXiv:2310.11404`)

Formalization of Appendix B (`main.tex:1173-1207`) of Dennis Gramlich, Carsten W. Scherer,
Hannah Häring, and Christian Ebenbauer, *Synthesis of constrained robust feedback policies and
model predictive control* (`arXiv:2310.11404`, `math.OC`, 2023): shifting the terminal matrix
`P_f` by `t • e_1 e_1ᵀ` shifts the open-loop objective `\eqref{eq:DP1}` by `+t`, and for any
strictly feasible trajectory `u` and tolerance `δ > 0`, the shifted SDP relaxation
`\eqref{eq:relaxedDP1}` achieves `\tilde{\nu}^{-1} - t ≤ nominalCost sys x₀ Pf N u + δ` for all
sufficiently large `t ≥ 0`.

## Main declarations

- `Papers.«arxiv-2310.11404».terminalShiftMat`: rank-one terminal offset `e_1 e_1ᵀ`.
- `Papers.«arxiv-2310.11404».nominalCost_add_terminalShift`: exact identity
  `nominalCost sys x₀ (Pf + t • terminalShiftMat n) N u = nominalCost sys x₀ Pf N u + t`.
- `Papers.«arxiv-2310.11404».asymptotic_optimal_value_shift`: asymptotic tightness of the shifted
  SDP upper bound `\tilde{\nu}^{-1} - t` as `t → ∞`.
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
Given any strictly feasible input sequence `u` for `\eqref{eq:DP1}` and any tolerance `δ > 0`,
for every sufficiently large `t ≥ 0` the convexified SDP `\eqref{eq:relaxedDP1}` with shifted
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
  have hPf_zN_pos : 0 < quadForm Pf (z N) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hPf).2 (augVec_ne_zero (x N))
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

end AppendixB

end Papers.arxiv_2310_11404
