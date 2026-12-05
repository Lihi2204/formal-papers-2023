module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04150.CircuitError
public import Papers.arxiv_2301_04150.GateSynthesis
public import Papers.arxiv_2301_04150.UCCSD
public import Papers.arxiv_2301_04150.Variance

/-!
# Non-Vacuity Witnesses

Concrete, non-degenerate intended-domain instantiations witnessing the main theorems of
Kuroiwa and Nakagawa (`arXiv:2301.04150`) across single-qubit error averaging, variance
operators, multi-qubit averaged and naive circuit bounds, UCCSD Pauli-rotation decomposition,
and Algorithm 1 single-qubit gate synthesis.

## Main results

- `witness_errorAveraging_and_variance`: non-Hermitian `2 × 2` matrix at `δ = π / 4`.
- `witness_circuitError_averaged_and_naive`: 2-qubit, 2-layer circuit with nonzero approximation
  error and non-trivial Hamiltonian `X₀ + Z₁`.
- `witness_uccsd_and_pauli_rotation`: 2-qubit `X ⊗ Y` Pauli rotation and 4-qubit (`nOrb = 2`)
  UCCSD ansatz with nonzero cluster amplitudes.
- `witness_gateSynthesis_algorithm1`: non-Clifford angle `θ = π / 3` with `T`-count budget
  `N_T = 4` and initial estimate `ε̃ = 1 / 2`.
-/

public section

namespace Papers.arxiv_2301_04150

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

/-- Non-degenerate witness for Section 4 (`averagedErrorChannel_eq_depolarizingChannel`,
`exactDepolProb_bounds`) and Appendix A (`depolVarianceOperator_posSemidef`,
`varianceOperatorLeft_eq_depolVarianceOperator`, `traceNorm_varianceOperatorLeft`,
`traceNorm_varianceOperatorRight`) on a non-Hermitian `2 × 2` matrix at `δ = π / 4`. -/
theorem witness_errorAveraging_and_variance :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), Complex.I], ![2, 3]]
    let δ : ℝ := Real.pi / 4
    let p : ℝ := exactDepolProb δ
    0 < δ ∧
    A ≠ 0 ∧
    A ≠ 1 ∧
    A ≠ Aᴴ ∧
    averagedErrorChannel δ A = depolarizingChannel p A ∧
    0 ≤ p ∧
    p ≤ 4 / 3 ∧
    (depolVarianceOperator p A).PosSemidef ∧
    varianceOperatorLeft δ A = depolVarianceOperator p A ∧
    Matrix.traceNorm (varianceOperatorLeft δ A) =
      p * ((2 - p) * (Aᴴ * A).trace.re + (p / 2 - 1) * ‖A.trace‖ ^ 2) ∧
    Matrix.traceNorm (varianceOperatorRight δ A) =
      Matrix.traceNorm (varianceOperatorLeft δ A) := by
  intro A δ p
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hA0 : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hA1 : A ≠ 1 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [A] at h11
  have hAh : A ≠ Aᴴ := by
    intro h
    have h01 : Complex.I = (2 : ℂ) := by
      simpa [A, Matrix.conjTranspose_apply] using congrFun (congrFun h 0) 1
    have him := congrArg Complex.im h01
    norm_num at him
  have hb := exactDepolProb_bounds hδ
  refine ⟨hδ, hA0, hA1, hAh,
    averagedErrorChannel_eq_depolarizingChannel hδ A,
    hb.1, hb.2,
    depolVarianceOperator_posSemidef hb.1 (by linarith [hb.2]) A,
    varianceOperatorLeft_eq_depolVarianceOperator hδ A,
    traceNorm_varianceOperatorLeft hδ A,
    traceNorm_varianceOperatorRight hδ A⟩

/-- Non-degenerate 2-qubit, 2-layer witness for Section 5.1
(`traceNorm_noisyCircuit_sub_idealCircuit_le`, `norm_energy_noisyCircuit_sub_idealCircuit_le`) and
Remark `\label{remark:triangle}` (`traceNorm_naive_circuit_le`, `norm_energy_naive_circuit_le`)
on a nontrivial Hamiltonian `X₀ + Z₁` and strictly positive layer approximation error. -/
theorem witness_circuitError_averaged_and_naive :
    let U : Fin 2 → Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      ![liftSingleQubit 2 0 hadamardGate, liftSingleQubit 2 1 (rzGate (Real.pi / 3))]
    let Utilde : Fin 2 → Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      ![liftSingleQubit 2 0 hadamardGate, liftSingleQubit 2 1 (rzGate Real.pi)]
    let Δ : Fin 2 → Matrix (QubitBasis 2) (QubitBasis 2) ℂ →ₗ[ℂ]
        Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      ![localCompletelyDepol 2 0, localCompletelyDepol 2 1]
    let ρ₀ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      Cslib.Quantum.pureState (EuclideanSpace.single (fun _ : Fin 2 => (0 : Fin 2)) (1 : ℂ))
    let H : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      liftSingleQubit 2 0 pauliX + liftSingleQubit 2 1 pauliZ
    let p : ℝ := 1 / 10
    let ε : ℝ := ‖Utilde 1 - U 1‖
    Cslib.Quantum.IsDensityMatrix ρ₀ ∧
    H ≠ 0 ∧
    0 < ε ∧
    (noisyCircuit p Δ U ρ₀ - idealCircuit U ρ₀).traceNorm ≤ 2 * (1 - (1 - p) ^ 2) ∧
    ‖(noisyCircuit p Δ U ρ₀ * H).trace - (idealCircuit U ρ₀ * H).trace‖ ≤
      2 * ‖H‖ * (1 - (1 - p) ^ 2) ∧
    (idealCircuit Utilde ρ₀ - idealCircuit U ρ₀).traceNorm ≤ 2 * (2 : ℝ) * ε ∧
    ‖(idealCircuit Utilde ρ₀ * H).trace - (idealCircuit U ρ₀ * H).trace‖ ≤
      2 * ‖H‖ * (2 : ℝ) * ε := by
  intro U Utilde Δ ρ₀ H p ε
  have hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀ := by
    refine Cslib.Quantum.isDensityMatrix_pureState ?_
    simp
  have hU : ∀ i : Fin 2, U i ∈ Matrix.unitaryGroup (QubitBasis 2) ℂ := by
    intro i
    fin_cases i
    · exact liftSingleQubit_mem_unitaryGroup 2 0 hadamardGate_mem_unitaryGroup
    · exact liftSingleQubit_mem_unitaryGroup 2 1 (rzGate_mem_unitaryGroup (Real.pi / 3))
  have hUtilde : ∀ i : Fin 2, Utilde i ∈ Matrix.unitaryGroup (QubitBasis 2) ℂ := by
    intro i
    fin_cases i
    · exact liftSingleQubit_mem_unitaryGroup 2 0 hadamardGate_mem_unitaryGroup
    · exact liftSingleQubit_mem_unitaryGroup 2 1 (rzGate_mem_unitaryGroup Real.pi)
  have hΔ : ∀ (i : Fin 2) (σ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ),
      Cslib.Quantum.IsDensityMatrix σ → Cslib.Quantum.IsDensityMatrix (Δ i σ) := by
    intro i σ hσ
    fin_cases i
    · exact isDensityMatrix_localCompletelyDepol 2 0 hσ
    · exact isDensityMatrix_localCompletelyDepol 2 1 hσ
  have hH0 : H ≠ 0 := by
    intro h
    let b0 : QubitBasis 2 := fun _ => 0
    have h00 := congrFun (congrFun h b0) b0
    simp only [H, Matrix.add_apply, Matrix.zero_apply] at h00
    rw [liftSingleQubit_apply_of_eq 2 0 pauliX (fun _ _ => rfl),
      liftSingleQubit_apply_of_eq 2 1 pauliZ (fun _ _ => rfl)] at h00
    simp [b0, pauliX_eq, pauliZ_eq] at h00
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    let b0 : QubitBasis 2 := fun _ => 0
    have h00 := congrFun (congrFun heq b0) b0
    simp only [Utilde, U, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    rw [liftSingleQubit_apply_of_eq 2 1 (rzGate Real.pi) (fun _ _ => rfl),
      liftSingleQubit_apply_of_eq 2 1 (rzGate (Real.pi / 3)) (fun _ _ => rfl)] at h00
    simp only [b0, rzGate_eq_diagonal, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    have hre := congrArg Complex.re h00
    have hL : (Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))).re = 0 := by
      have harg : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two]
    have hR : (Complex.exp (-(Complex.I * ((Real.pi / 3 / 2 : ℝ) : ℂ)))).re =
        Real.sqrt 3 / 2 := by
      have harg : -(Complex.I * ((Real.pi / 3 / 2 : ℝ) : ℂ)) =
          ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_six]
    rw [hL, hR] at hre
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    linarith
  have happrox : ∀ i : Fin 2, ‖Utilde i - U i‖ ≤ ε := by
    intro i
    fin_cases i
    · simp only [Utilde, U, Fin.zero_eta, Matrix.cons_val_zero, sub_self, norm_zero]
      exact hε_pos.le
    · exact le_rfl
  refine ⟨hρ₀, hH0, hε_pos,
    traceNorm_noisyCircuit_sub_idealCircuit_le (by norm_num) (by norm_num) hΔ hU hρ₀,
    norm_energy_noisyCircuit_sub_idealCircuit_le (by norm_num) (by norm_num) hΔ hU hρ₀ H,
    traceNorm_naive_circuit_le hU hUtilde happrox hρ₀,
    norm_energy_naive_circuit_le hU hUtilde happrox hρ₀ H⟩

/-- Non-degenerate witness for Appendix B (`exists_clifford_conj_pauliRotation`,
`exists_clifford_conj_pauliRotation_half`, `uccsdAnsatz_mem_unitaryGroup`, and Jordan–Wigner
canonical anticommutation) on a 2-qubit `X ⊗ Y` Pauli rotation and a 4-qubit (`nOrb = 2`) UCCSD
ansatz with nonzero amplitudes. -/
theorem witness_uccsd_and_pauli_rotation :
    let p : Fin 2 → Pauli1 := ![Pauli1.X, Pauli1.Y]
    let θ : ℝ := Real.pi / 5
    let occ : Finset (Fin 2) := {0}
    let virt : Finset (Fin 2) := {1}
    let θs : Fin 2 → Fin 2 → ℝ := fun o v => if o = 0 ∧ v = 1 then 1 / 5 else 0
    let θd1 : Fin 2 → Fin 2 → ℝ := fun o v => if o = 0 ∧ v = 1 then 1 / 7 else 0
    let θd2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ => 0
    (∃ C : Matrix (QubitBasis 2) (QubitBasis 2) ℂ,
      IsCliffordGate 2 C ∧
        NormedSpace.exp ((Complex.I * (θ : ℂ)) • pauliStringOp p) =
          Cᴴ * liftSingleQubit 2 0 (rzGate (-2 * θ)) * C) ∧
    (∃ C : Matrix (QubitBasis 2) (QubitBasis 2) ℂ,
      IsCliffordGate 2 C ∧
        NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliStringOp p) =
          Cᴴ * liftSingleQubit 2 0 (rzGate θ) * C) ∧
    uccsdAnsatz occ virt θs θd1 θd2 ∈ Matrix.unitaryGroup (QubitBasis 4) ℂ ∧
    jwAnnihilation 4 0 * jwCreation 4 1 + jwCreation 4 1 * jwAnnihilation 4 0 = 0 ∧
    jwAnnihilation 4 0 * jwCreation 4 0 + jwCreation 4 0 * jwAnnihilation 4 0 = 1 := by
  intro p θ occ virt θs θd1 θd2
  have hp0 : p 0 ≠ Pauli1.I := by decide
  refine ⟨exists_clifford_conj_pauliRotation p hp0 θ,
    exists_clifford_conj_pauliRotation_half p hp0 θ,
    uccsdAnsatz_mem_unitaryGroup occ virt θs θd1 θd2,
    by simpa using jwAnnihilation_creation_anticomm 4 0 1,
    by simpa using jwAnnihilation_creation_anticomm 4 0 0⟩

/-- Non-degenerate witness for Section 5.2 (`algorithm1_global_optimal`,
`exists_optimal_feasiblePair`) at the non-Clifford angle `θ = π / 3`, `T`-count budget `N_T = 4`,
and initial error estimate `ε̃ = 1 / 2`. -/
theorem witness_gateSynthesis_algorithm1 :
    let θ : ℝ := Real.pi / 3
    let N_T : ℕ := 4
    let hε : (0 : ℝ) < 1 / 2 := by norm_num
    let p : SynthPair := algorithm1Output θ N_T hε
    p ∈ FeasiblePairs N_T ∧
    tCountFromDenomExp (leastDenominatorExponent p.u) ≤ N_T ∧
    ‖synthMatrix p.t p.u - rzGate θ‖ < 2 ∧
    (∀ q ∈ FeasiblePairs N_T,
      ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ‖synthMatrix q.t q.u - rzGate θ‖) ∧
    (∃ pOpt ∈ FeasiblePairs N_T,
      ∀ q ∈ FeasiblePairs N_T,
        (q.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re ≤
          (pOpt.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re) := by
  intro θ N_T hε p
  have hopt := algorithm1_global_optimal θ N_T hε
  exact ⟨hopt.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2, exists_optimal_feasiblePair θ N_T⟩

end Papers.arxiv_2301_04150
