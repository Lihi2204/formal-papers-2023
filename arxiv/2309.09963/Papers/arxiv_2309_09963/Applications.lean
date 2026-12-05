module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanqiang Zhao, Lei Zhang, Benchi Zhao, Xin
   Wang, "Power of quantum measurement in simulating unphysical operations", arXiv:2309.09963
   (v2), https://arxiv.org/abs/2309.09963, DOI:
   https://doi.org/10.1103/PhysRevResearch.7.013334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import Papers.arxiv_2309_09963.TwistedChannel

/-!
# Applications: Information Recovery Channels and Entry Extraction Maps

Formalization of the two practical application frameworks and the entry extraction map construction
from Xuanqiang Zhao, Lei Zhang, Benchi Zhao, and Xin Wang, *"Power of quantum measurement in
simulating unphysical operations"*, `arXiv:2309.09963` (`v2`), Phys. Rev. Research 7, 013334
(2025).

## Main declarations

- `Papers.arxiv_2309_09963.IsTraceScaling`,
  `Papers.arxiv_2309_09963.isTraceScaling_def`,
  `Papers.arxiv_2309_09963.QuantumChannel.IsCPTP.isTraceScaling`,
  `Papers.arxiv_2309_09963.IsTraceScaling.smul`:
  trace-scaling linear maps proportional to a trace-preserving map (Section V and Appendix D).
- `Papers.arxiv_2309_09963.pauliI`,
  `Papers.arxiv_2309_09963.pauliX`,
  `Papers.arxiv_2309_09963.pauliY`,
  `Papers.arxiv_2309_09963.pauliZ`,
  `Papers.arxiv_2309_09963.pauliObservableSum`,
  `Papers.arxiv_2309_09963.isHermitian_pauliObservableSum`:
  qubit Pauli operators and the Hermitian observable $O = X + Y + Z + I$ (Section V and
  Appendix D).
- `Papers.arxiv_2309_09963.amplitudeDampingChannel`,
  `Papers.arxiv_2309_09963.isCPTP_amplitudeDamping`,
  `Papers.arxiv_2309_09963.dephasingChannel`,
  `Papers.arxiv_2309_09963.isCPTP_dephasing`,
  `Papers.arxiv_2309_09963.dephasingInverseMap`,
  `Papers.arxiv_2309_09963.dephasingInverse_comp_dephasing`,
  `Papers.arxiv_2309_09963.isHermitianPreserving_dephasingInverse`,
  `Papers.arxiv_2309_09963.depolarizingChannel`,
  `Papers.arxiv_2309_09963.isCPTP_depolarizing`,
  `Papers.arxiv_2309_09963.depolarizingInverseMap`,
  `Papers.arxiv_2309_09963.depolarizingInverse_comp_depolarizing`,
  `Papers.arxiv_2309_09963.isHermitianPreserving_depolarizingInverse`:
  the three qubit noise models ($\mathcal{N}_{\mathrm{AD}}^\epsilon$,
  $\mathcal{N}_{\mathrm{deph}}^\epsilon$, $\mathcal{N}_{\mathrm{depo}}^\epsilon$) and exact
  Hermitian-preserving noise-inversion recovery maps (Section V and Appendix D).
- `Papers.arxiv_2309_09963.symmetrizeIndexPairs`,
  `Papers.arxiv_2309_09963.entryExtractionMap`,
  `Papers.arxiv_2309_09963.entryExtractionMap_def`,
  `Papers.arxiv_2309_09963.entryExtractionMap_apply`,
  `Papers.arxiv_2309_09963.entryExtractionMap_eq_sum_single`,
  `Papers.arxiv_2309_09963.choiMatrix_entryExtractionMap`,
  `Papers.arxiv_2309_09963.isHermitian_choiMatrix_entryExtractionMap`,
  `Papers.arxiv_2309_09963.isHermitianPreserving_entryExtractionMap`,
  `Papers.arxiv_2309_09963.exists_nonneg_smul_twistedChannel_entryExtractionMap`:
  entry extraction maps (Section V and Appendix E), Choi
  representation $J^{\mathcal{E}} = \sum_{(j, k) \in A \cup A^*} |i_j\rangle\langle i_k|_d \otimes
  |j\rangle\langle k|_{d'}$, Hermiticity preservation, and twisted-channel simulability.
- `Papers.arxiv_2309_09963.fig3aIndex`,
  `Papers.arxiv_2309_09963.fig3aPairs`,
  `Papers.arxiv_2309_09963.fig3aExtractionMap`,
  `Papers.arxiv_2309_09963.fig3aExtractionMap_isHermitianPreserving`,
  `Papers.arxiv_2309_09963.fig3aExtractionMap_not_isCPTN`:
  concrete $8 \times 8 \to 4 \times 4$ instantiation from Section V, Fig. 3(a), proving it is
  Hermitian-preserving and genuinely non-physical (`¬ IsCPTN`).

## Source correspondence

Formalized from `manuscript-final.tex` (`arXiv:2309.09963v2`):
- Information recovery framework & trace-scaling maps (Section V and Appendix D): `IsTraceScaling`,
  `isTraceScaling_def`, `QuantumChannel.IsCPTP.isTraceScaling`, `IsTraceScaling.smul`.
- Qubit noise models & observable $O = X + Y + Z + I$ (Section V and Appendix D): `pauliI`,
  `pauliX`, `pauliY`, `pauliZ`, `pauliObservableSum`, `isHermitian_pauliObservableSum`,
  `amplitudeDampingChannel`, `isCPTP_amplitudeDamping`, `dephasingChannel`, `isCPTP_dephasing`,
  `dephasingInverseMap`, `dephasingInverse_comp_dephasing`, `depolarizingChannel`,
  `isCPTP_depolarizing`, `depolarizingInverseMap`, `depolarizingInverse_comp_depolarizing`.
- Entry extraction maps (Section V and Appendix E): `symmetrizeIndexPairs`,
  `entryExtractionMap`, `entryExtractionMap_def`, `entryExtractionMap_apply`,
  `entryExtractionMap_eq_sum_single`, `choiMatrix_entryExtractionMap`,
  `isHermitian_choiMatrix_entryExtractionMap`, `isHermitianPreserving_entryExtractionMap`,
  `exists_nonneg_smul_twistedChannel_entryExtractionMap`.
- Section V, Fig. 3(a): `fig3aIndex`, `fig3aPairs`, `fig3aExtractionMap`,
  `fig3aExtractionMap_isHermitianPreserving`, `fig3aExtractionMap_not_isCPTN`.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2309_09963

/-! ### Section 1: Trace-Scaling Maps and Information Recovery Noise Models -/

section InformationRecovery

/-- A linear map $\mathcal{D} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is *trace-scaling* if it is
proportional to some trace-preserving linear map $\Phi$: $\mathcal{D} = c \Phi$ for some
$c \in \mathbb{R}$. -/
def IsTraceScaling {A B : Type*} [Fintype A] [Fintype B]
    (D : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∃ (c : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
    QuantumChannel.IsTracePreserving Φ ∧ D = c • Φ

/-- Explicit existential characterization of `IsTraceScaling`. -/
theorem isTraceScaling_def {A B : Type*} [Fintype A] [Fintype B]
    (D : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTraceScaling D =
      (∃ (c : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        QuantumChannel.IsTracePreserving Φ ∧ D = c • Φ) := rfl

/-- Every quantum channel (`IsCPTP`) is trace-scaling with scalar $c = 1$. -/
theorem QuantumChannel.IsCPTP.isTraceScaling {A B : Type*} [Fintype A] [Fintype B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : QuantumChannel.IsCPTP Φ) :
    IsTraceScaling Φ :=
  ⟨1, Φ, hΦ.2, (one_smul ℝ Φ).symm⟩

/-- Trace-scaling maps are closed under real scalar multiplication. -/
theorem IsTraceScaling.smul {A B : Type*} [Fintype A] [Fintype B]
    {D : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hD : IsTraceScaling D) (r : ℝ) :
    IsTraceScaling (r • D) := by
  obtain ⟨c, Φ, hΦ, rfl⟩ := hD
  exact ⟨r * c, Φ, hΦ, smul_smul r c Φ⟩

/-- Qubit $2 \times 2$ identity matrix $I$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- Qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Qubit observable $O = X + Y + Z + I$. -/
def pauliObservableSum : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliX + pauliY + pauliZ + pauliI

/-- The observable $O = X + Y + Z + I$ is Hermitian. -/
theorem isHermitian_pauliObservableSum : pauliObservableSum.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliObservableSum, pauliX, pauliY, pauliZ, pauliI]

/-- Two-operator Kraus superoperator $X \mapsto K_0 X K_0^\dagger + K_1 X K_1^\dagger$. -/
def krausTwo {A B : Type*} [Fintype A] (K₀ K₁ : Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := K₀ * X * K₀ᴴ + K₁ * X * K₁ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, smul_add]

private lemma isCompletelyPositive_krausTwo {A B : Type*} [Fintype A]
    (K₀ K₁ : Matrix B A ℂ) :
    QuantumChannel.IsCompletelyPositive (krausTwo K₀ K₁) := by
  refine QuantumChannel.isCompletelyPositive_of_kraus_mul_conjTranspose ![K₀, K₁] fun X ↦ ?_
  rw [Fin.sum_univ_two]
  simp [krausTwo]

/-- Amplitude-damping Kraus operator $K_0 = |0\rangle\langle 0| + \sqrt{1 - \epsilon}
|1\rangle\langle 1|$. -/
def amplitudeDampingKraus0 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, (Real.sqrt (1 - ε) : ℂ)]

/-- Amplitude-damping Kraus operator $K_1 = \sqrt{\epsilon}|0\rangle\langle 1|$. -/
def amplitudeDampingKraus1 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sqrt ε : ℂ); 0, 0]

/-- Qubit amplitude-damping noise channel $\mathcal{N}_{\mathrm{AD}}^\epsilon$. -/
def amplitudeDampingChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausTwo (amplitudeDampingKraus0 ε) (amplitudeDampingKraus1 ε)

/-- For $\epsilon \in [0, 1]$, $\mathcal{N}_{\mathrm{AD}}^\epsilon$ is a valid quantum channel
(`IsCPTP`). -/
theorem isCPTP_amplitudeDamping {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    QuantumChannel.IsCPTP (amplitudeDampingChannel ε) := by
  refine ⟨isCompletelyPositive_krausTwo _ _, fun X ↦ ?_⟩
  have hsq1 : ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt (1 - ε) : ℂ)) = ((1 - ε : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hε1)
  have hsq2 : ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) = (ε : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hε0
  suffices h : X 0 0 + (Real.sqrt ε : ℂ) * (X 1 1 * (Real.sqrt ε : ℂ)) +
      (Real.sqrt (1 - ε) : ℂ) * (X 1 1 * (Real.sqrt (1 - ε) : ℂ)) = X.trace by
    simpa [amplitudeDampingChannel, krausTwo, Matrix.trace, Matrix.diag_apply, Matrix.vecMul,
      dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      amplitudeDampingKraus0, amplitudeDampingKraus1] using h
  calc X 0 0 + (Real.sqrt ε : ℂ) * (X 1 1 * (Real.sqrt ε : ℂ)) +
        (Real.sqrt (1 - ε) : ℂ) * (X 1 1 * (Real.sqrt (1 - ε) : ℂ))
      = X 0 0 + X 1 1 * ((Real.sqrt (1 - ε) : ℂ) * (Real.sqrt (1 - ε) : ℂ) +
          (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)) := by ring
    _ = X 0 0 + X 1 1 * (((1 - ε : ℝ) : ℂ) + (ε : ℂ)) := by rw [hsq1, hsq2]
    _ = X 0 0 + X 1 1 := by push_cast; ring
    _ = X.trace := by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Qubit dephasing channel $\mathcal{N}_{\mathrm{deph}}^\epsilon$ with Kraus operators
$\sqrt{1 - \epsilon/2}\,I$ and $\sqrt{\epsilon/2}\,Z$. -/
def dephasingChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausTwo ((Real.sqrt (1 - ε / 2) : ℂ) • pauliI) ((Real.sqrt (ε / 2) : ℂ) • pauliZ)

private lemma dephasingChannel_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dephasingChannel ε X =
      !![X 0 0, ((1 - ε : ℝ) : ℂ) * X 0 1; ((1 - ε : ℝ) : ℂ) * X 1 0, X 1 1] := by
  have hsq1 : ((Real.sqrt (1 - ε / 2) : ℂ) * (Real.sqrt (1 - ε / 2) : ℂ)) =
      ((1 - ε / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq2 : ((Real.sqrt (ε / 2) : ℂ) * (Real.sqrt (ε / 2) : ℂ)) = ((ε / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith)
  have hsq2' : ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) =
      ((ε / 2 : ℝ) : ℂ) := by
    have h := hsq2
    rw [Real.sqrt_div hε0] at h
    simpa [Complex.ofReal_div] using h
  ext i j
  fin_cases i <;> fin_cases j
  · suffices h :
        (Real.sqrt (1 - ε / 2) : ℂ) * (X 0 0 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 0 0 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) = X 0 0 by
      simpa [dephasingChannel, krausTwo, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI, pauliZ] using h
    calc (Real.sqrt (1 - ε / 2) : ℂ) * (X 0 0 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 0 0 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)))
        = X 0 0 * ((Real.sqrt (1 - ε / 2) : ℂ) * (Real.sqrt (1 - ε / 2) : ℂ) +
            ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
              ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) := by ring
      _ = X 0 0 := by rw [hsq1, hsq2']; push_cast; ring
  · suffices h :
        (Real.sqrt (1 - ε / 2) : ℂ) * (X 0 1 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          -(((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 0 1 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)))) = (1 - (ε : ℂ)) * X 0 1 by
      simpa [dephasingChannel, krausTwo, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI, pauliZ] using h
    calc (Real.sqrt (1 - ε / 2) : ℂ) * (X 0 1 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          -(((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 0 1 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))))
        = X 0 1 * ((Real.sqrt (1 - ε / 2) : ℂ) * (Real.sqrt (1 - ε / 2) : ℂ) -
            ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
              ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) := by ring
      _ = (1 - (ε : ℂ)) * X 0 1 := by rw [hsq1, hsq2']; push_cast; ring
  · suffices h :
        (Real.sqrt (1 - ε / 2) : ℂ) * (X 1 0 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          -(((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 1 0 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)))) = (1 - (ε : ℂ)) * X 1 0 by
      simpa [dephasingChannel, krausTwo, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI, pauliZ] using h
    calc (Real.sqrt (1 - ε / 2) : ℂ) * (X 1 0 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          -(((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 1 0 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))))
        = X 1 0 * ((Real.sqrt (1 - ε / 2) : ℂ) * (Real.sqrt (1 - ε / 2) : ℂ) -
            ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
              ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) := by ring
      _ = (1 - (ε : ℂ)) * X 1 0 := by rw [hsq1, hsq2']; push_cast; ring
  · suffices h :
        (Real.sqrt (1 - ε / 2) : ℂ) * (X 1 1 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 1 1 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) = X 1 1 by
      simpa [dephasingChannel, krausTwo, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI, pauliZ] using h
    calc (Real.sqrt (1 - ε / 2) : ℂ) * (X 1 1 * (Real.sqrt (1 - ε / 2) : ℂ)) +
          ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
            (X 1 1 * ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)))
        = X 1 1 * ((Real.sqrt (1 - ε / 2) : ℂ) * (Real.sqrt (1 - ε / 2) : ℂ) +
            ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ)) *
              ((Real.sqrt ε : ℂ) / (Real.sqrt 2 : ℂ))) := by ring
      _ = X 1 1 := by rw [hsq1, hsq2']; push_cast; ring

/-- For $\epsilon \in [0, 2]$, $\mathcal{N}_{\mathrm{deph}}^\epsilon$ is a valid quantum channel
(`IsCPTP`). -/
theorem isCPTP_dephasing {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    QuantumChannel.IsCPTP (dephasingChannel ε) := by
  refine ⟨isCompletelyPositive_krausTwo _ _, fun X ↦ ?_⟩
  rw [dephasingChannel_apply hε0 hε2]
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- Exact linear inverse recovery map $\mathcal{D}_{\mathrm{deph}}^\epsilon$ for the dephasing
channel $\mathcal{N}_{\mathrm{deph}}^\epsilon$ when $\epsilon \neq 1$. -/
def dephasingInverseMap (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := !![X 0 0, ((1 - ε)⁻¹ : ℂ) * X 0 1; ((1 - ε)⁻¹ : ℂ) * X 1 0, X 1 1]
  map_add' X Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

/-- For $\epsilon \in [0, 1)$, $\mathcal{D}_{\mathrm{deph}}^\epsilon \circ
\mathcal{N}_{\mathrm{deph}}^\epsilon = \mathrm{id}$. -/
theorem dephasingInverse_comp_dephasing {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (dephasingInverseMap ε).comp (dephasingChannel ε) = LinearMap.id := by
  have hne : (1 : ℂ) - (ε : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - ε ≠ 0)
  ext X i j
  rw [LinearMap.comp_apply, dephasingChannel_apply hε0 (by linarith)]
  fin_cases i <;> fin_cases j <;>
    simp [dephasingInverseMap, inv_mul_cancel_left₀ hne]

/-- The dephasing inverse map $\mathcal{D}_{\mathrm{deph}}^\epsilon$ is Hermitian-preserving for
every $\epsilon \in \mathbb{R}$. -/
theorem isHermitianPreserving_dephasingInverse (ε : ℝ) :
    QuantumChannel.IsHermitianPreserving (dephasingInverseMap ε) := by
  intro X hX
  ext i j
  have h01 : star (X 1 0) = X 0 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 0) 1
  have h10 : star (X 0 1) = X 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 1) 0
  have h00 : star (X 0 0) = X 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 0) 0
  have h11 : star (X 1 1) = X 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 1) 1
  fin_cases i <;> fin_cases j <;>
    simp [dephasingInverseMap, Matrix.conjTranspose_apply, h00, h01, h10, h11]

/-- Qubit depolarizing noise channel $\mathcal{N}_{\mathrm{depo}}^\epsilon(\rho) =
(1 - \epsilon)\rho + \epsilon \mathrm{Tr}[\rho] I / 2$. -/
def depolarizingChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (1 - ε) • X + (ε / 2) • (X.trace • pauliI)
  map_add' X Y := by simp [smul_add, add_smul, add_add_add_comm]
  map_smul' c X := by
    ext i j
    simp [Complex.real_smul]
    ring

private def completelyDepolarizingChannel :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (1 / 2 : ℝ) • (X.trace • pauliI)
  map_add' X Y := by simp [add_smul, smul_add]
  map_smul' c X := by
    ext i j
    simp [Complex.real_smul]
    ring

private lemma isCPTP_completelyDepolarizingChannel :
    QuantumChannel.IsCPTP completelyDepolarizingChannel := by
  have htrI : pauliI.trace = 2 := by simp [pauliI, Matrix.trace]; norm_num
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt zero_le_two
    dsimp only [c]
    rw [← mul_inv, h2]
    norm_num
  let K : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun p ↦ c • Matrix.single p.1 p.2 (1 : ℂ)
  have hkraus : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      completelyDepolarizingChannel X = ∑ p : Fin 2 × Fin 2, K p * X * (K p)ᴴ := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j
    · suffices h : (2 : ℂ)⁻¹ * X 0 0 + (2 : ℂ)⁻¹ * X 1 1 =
          c * X 0 0 * c + c * X 1 1 * c by
        simpa [completelyDepolarizingChannel, K, c, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.trace, Matrix.diag_apply, pauliI] using h
      calc (2 : ℂ)⁻¹ * X 0 0 + (2 : ℂ)⁻¹ * X 1 1
          = (c * c) * (X 0 0 + X 1 1) := by rw [hc_sq]; norm_num; ring
        _ = c * X 0 0 * c + c * X 1 1 * c := by ring
    · simp [completelyDepolarizingChannel, K, c, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.trace, Matrix.diag_apply, pauliI]
    · simp [completelyDepolarizingChannel, K, c, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.trace, Matrix.diag_apply, pauliI]
    · suffices h : (2 : ℂ)⁻¹ * X 0 0 + (2 : ℂ)⁻¹ * X 1 1 =
          c * X 0 0 * c + c * X 1 1 * c by
        simpa [completelyDepolarizingChannel, K, c, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.trace, Matrix.diag_apply, pauliI] using h
      calc (2 : ℂ)⁻¹ * X 0 0 + (2 : ℂ)⁻¹ * X 1 1
          = (c * c) * (X 0 0 + X 1 1) := by rw [hc_sq]; norm_num; ring
        _ = c * X 0 0 * c + c * X 1 1 * c := by ring
  refine ⟨QuantumChannel.isCompletelyPositive_of_kraus_mul_conjTranspose K hkraus, fun X ↦ ?_⟩
  simp only [completelyDepolarizingChannel, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.trace_smul, Complex.real_smul, smul_eq_mul, htrI]
  push_cast
  ring

/-- For $\epsilon \in [0, 1]$, $\mathcal{N}_{\mathrm{depo}}^\epsilon$ is a valid quantum channel
(`IsCPTP`). -/
theorem isCPTP_depolarizing {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    QuantumChannel.IsCPTP (depolarizingChannel ε) := by
  have heq : depolarizingChannel ε =
      (1 - ε) • LinearMap.id + ε • completelyDepolarizingChannel := by
    ext X i j
    simp [depolarizingChannel, completelyDepolarizingChannel, Complex.real_smul]
    ring
  rw [heq]
  exact QuantumChannel.convex_setOf_isCPTP QuantumChannel.isCPTP_id
    isCPTP_completelyDepolarizingChannel (sub_nonneg.mpr hε1) hε0 (sub_add_cancel 1 ε)

/-- Exact linear inverse recovery map $\mathcal{D}_{\mathrm{depo}}^\epsilon(\rho) =
\frac{1}{1 - \epsilon}\rho - \frac{\epsilon}{2(1 - \epsilon)}\mathrm{Tr}[\rho] I$ for the
depolarizing channel $\mathcal{N}_{\mathrm{depo}}^\epsilon$ when $\epsilon \neq 1$. -/
def depolarizingInverseMap (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (1 - ε)⁻¹ • X - (ε / (2 * (1 - ε))) • (X.trace • pauliI)
  map_add' X Y := by simp [smul_add, add_smul, sub_add_sub_comm]
  map_smul' c X := by
    ext i j
    simp [Complex.real_smul]
    ring

/-- For $\epsilon \neq 1$, $\mathcal{D}_{\mathrm{depo}}^\epsilon \circ
\mathcal{N}_{\mathrm{depo}}^\epsilon = \mathrm{id}$. -/
theorem depolarizingInverse_comp_depolarizing {ε : ℝ} (hε : ε ≠ 1) :
    (depolarizingInverseMap ε).comp (depolarizingChannel ε) = LinearMap.id := by
  have hne : (1 : ℂ) - (ε : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hε.symm
  have htrI : pauliI.trace = 2 := by simp [pauliI, Matrix.trace]; norm_num
  ext X i j
  simp only [LinearMap.comp_apply, LinearMap.id_apply, depolarizingInverseMap, depolarizingChannel,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul, Matrix.trace_add, Matrix.trace_smul, htrI]
  push_cast
  field_simp [hne]
  ring

/-- The depolarizing inverse map $\mathcal{D}_{\mathrm{depo}}^\epsilon$ is Hermitian-preserving for
every $\epsilon \in \mathbb{R}$. -/
theorem isHermitianPreserving_depolarizingInverse (ε : ℝ) :
    QuantumChannel.IsHermitianPreserving (depolarizingInverseMap ε) := by
  intro X hX
  have hI : pauliI.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]
  have htr : star X.trace = X.trace := by
    simpa [Matrix.trace_conjTranspose] using congrArg Matrix.trace hX.eq
  ext i j
  have hXij : star (X j i) = X i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq i) j
  have hIij : star (pauliI j i) = pauliI i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hI.eq i) j
  simp [depolarizingInverseMap, Matrix.conjTranspose_apply, Complex.real_smul, hXij, hIij, htr]

end InformationRecovery

/-! ### Section 2: Entry Extraction Maps (Section V and Appendix E) -/

section EntryExtraction

/-- Symmetrized pair set $A \cup A^*$, where $A^* = \{(k, j) \mid (j, k) \in A\}$. -/
def symmetrizeIndexPairs {d' : ℕ} (A : Finset (Fin d' × Fin d')) : Finset (Fin d' × Fin d') :=
  A ∪ A.image Prod.swap

/-- Entry extraction map $\mathcal{E} : \mathbb{C}^{d \times d} \to \mathbb{C}^{d' \times d'}$
associated with index selection `idx : Fin d' → Fin d` ($\mathcal{I} = \{i_k\}_{k=0}^{d'-1}$) and
index pair set $A$. -/
def entryExtractionMap {d d' : ℕ} (idx : Fin d' → Fin d) (A : Finset (Fin d' × Fin d')) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ where
  toFun H := Matrix.of fun j k ↦
    if (j, k) ∈ symmetrizeIndexPairs A then H (idx j) (idx k) else 0
  map_add' H₁ H₂ := by
    ext j k; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c H := by
    ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Explicit matrix definition of `entryExtractionMap`. -/
theorem entryExtractionMap_def {d d' : ℕ} (idx : Fin d' → Fin d) (A : Finset (Fin d' × Fin d'))
    (H : Matrix (Fin d) (Fin d) ℂ) :
    entryExtractionMap idx A H =
      Matrix.of fun j k ↦ if (j, k) ∈ symmetrizeIndexPairs A then H (idx j) (idx k) else 0 :=
  rfl

/-- Entrywise evaluation of `entryExtractionMap`. -/
@[simp, grind =]
theorem entryExtractionMap_apply {d d' : ℕ} (idx : Fin d' → Fin d) (A : Finset (Fin d' × Fin d'))
    (H : Matrix (Fin d) (Fin d) ℂ) (j k : Fin d') :
    entryExtractionMap idx A H j k =
      if (j, k) ∈ symmetrizeIndexPairs A then H (idx j) (idx k) else 0 :=
  rfl

/-- Matrix-unit expansion of `entryExtractionMap`:
$\mathcal{E}(H) = \sum_{(j, k) \in A \cup A^*} H_{i_j, i_k} |j\rangle\langle k|_{d'}$. -/
theorem entryExtractionMap_eq_sum_single {d d' : ℕ} (idx : Fin d' → Fin d)
    (A : Finset (Fin d' × Fin d')) (H : Matrix (Fin d) (Fin d) ℂ) :
    entryExtractionMap idx A H =
      ∑ p ∈ symmetrizeIndexPairs A, H (idx p.1) (idx p.2) • Matrix.single p.1 p.2 (1 : ℂ) := by
  ext j k
  simp only [entryExtractionMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases hjk : (j, k) ∈ symmetrizeIndexPairs A
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single (j, k)]
    · simp
    · intro p _ hp
      have hne : ¬ (p.1 = j ∧ p.2 = k) := fun h ↦ hp (Prod.ext h.1 h.2)
      simp [hne]
    · intro hnot; exact False.elim (hnot hjk)
  · simp only [hjk, ↓reduceIte]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    have hne : ¬ (p.1 = j ∧ p.2 = k) := by
      rintro ⟨rfl, rfl⟩
      exact hjk hp
    simp [hne]

/-- **Choi representation of an entry extraction map**:
$$J^{\mathcal{E}} = \sum_{(j, k) \in A \cup A^*} |i_j\rangle\langle i_k|_d \otimes
|j\rangle\langle k|_{d'}.$$ -/
theorem choiMatrix_entryExtractionMap {d d' : ℕ} (idx : Fin d' → Fin d)
    (A : Finset (Fin d' × Fin d')) :
    QuantumChannel.choiMatrix (entryExtractionMap idx A) =
      ∑ p ∈ symmetrizeIndexPairs A,
        (Matrix.single (idx p.1) (idx p.2) (1 : ℂ)) ⊗ₖ (Matrix.single p.1 p.2 (1 : ℂ)) := by
  ext ⟨a₁, j⟩ ⟨a₂, k⟩
  simp only [QuantumChannel.choiMatrix_apply, entryExtractionMap_apply, Matrix.single_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : (j, k) ∈ symmetrizeIndexPairs A
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single (j, k)]
    · simp [eq_comm]
    · intro p _ hp
      have hne : ¬ (p.1 = j ∧ p.2 = k) := fun h ↦ hp (Prod.ext h.1 h.2)
      simp [hne]
    · intro hnot; exact False.elim (hnot hjk)
  · simp only [hjk, ↓reduceIte]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    have hne : ¬ (p.1 = j ∧ p.2 = k) := by
      rintro ⟨rfl, rfl⟩
      exact hjk hp
    simp [hne]

/-- The Choi matrix of every entry extraction map is Hermitian by symmetry of $A \cup A^*$. -/
theorem isHermitian_choiMatrix_entryExtractionMap {d d' : ℕ} (idx : Fin d' → Fin d)
    (A : Finset (Fin d' × Fin d')) :
    (QuantumChannel.choiMatrix (entryExtractionMap idx A)).IsHermitian := by
  ext ⟨a₁, j⟩ ⟨a₂, k⟩
  have hsymm : (k, j) ∈ symmetrizeIndexPairs A ↔ (j, k) ∈ symmetrizeIndexPairs A := by
    simp only [symmetrizeIndexPairs, Finset.mem_union, Finset.mem_image, Prod.swap_prod_mk,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (h | ⟨u, v, huv, rfl, rfl⟩)
      · exact Or.inr ⟨k, j, h, rfl, rfl⟩
      · exact Or.inl huv
    · rintro (h | ⟨u, v, huv, rfl, rfl⟩)
      · exact Or.inr ⟨j, k, h, rfl, rfl⟩
      · exact Or.inl huv
  simp only [Matrix.conjTranspose_apply, QuantumChannel.choiMatrix_apply, entryExtractionMap_apply,
    Matrix.single_apply, hsymm]
  by_cases hjk : (j, k) ∈ symmetrizeIndexPairs A
  · simp only [hjk, ↓reduceIte, apply_ite star, star_one, star_zero]
    by_cases h1 : a₂ = idx k ∧ a₁ = idx j
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬ (a₁ = idx j ∧ a₂ = idx k) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · simp only [hjk, ↓reduceIte, star_zero]

/-- Every entry extraction map is Hermitian-preserving. -/
theorem isHermitianPreserving_entryExtractionMap {d d' : ℕ} (idx : Fin d' → Fin d)
    (A : Finset (Fin d' × Fin d')) :
    QuantumChannel.IsHermitianPreserving (entryExtractionMap idx A) :=
  (QuantumChannel.isHermitianPreserving_iff_isHermitian_choiMatrix _).mpr
    (isHermitian_choiMatrix_entryExtractionMap idx A)

/-- Every entry extraction map with $d' > 0$ can be simulated by a single scaled twisted channel
$\alpha \mathcal{T}$ with $\alpha \ge 0$. -/
theorem exists_nonneg_smul_twistedChannel_entryExtractionMap {d d' : ℕ} [NeZero d']
    (idx : Fin d' → Fin d) (A : Finset (Fin d' × Fin d')) :
    ∃ (α : ℝ) (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ),
      0 ≤ α ∧ IsTwistedChannel T ∧ entryExtractionMap idx A = α • T :=
  (exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving _).mpr
    (isHermitianPreserving_entryExtractionMap idx A)

/-! #### Concrete $8 \times 8 \to 4 \times 4$ Entry Extraction Witness -/

/-- Increasing index selection $\mathcal{I} = \{0, 1, 5, 7\} \subseteq \{0, \dots, 7\}$
(rows and columns $1, 2, 6, 8$ in $1$-based numbering). -/
def fig3aIndex : Fin 4 → Fin 8 := ![0, 1, 5, 7]

/-- Upper-triangular extracted index pairs
$A = \{(0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 3)\}$ (corresponding to $1$-based flattened
$8 \times 8$ entries $6, 8, 10, 14, 46, 64$ and their conjugate-transpose positions $41, 57, 42$).
-/
def fig3aPairs : Finset (Fin 4 × Fin 4) :=
  {(0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 3)}

/-- Concrete $8 \times 8 \to 4 \times 4$ entry extraction map associated with `fig3aIndex` and
`fig3aPairs`. -/
def fig3aExtractionMap : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  entryExtractionMap fig3aIndex fig3aPairs

/-- The map `fig3aExtractionMap` is Hermitian-preserving. -/
theorem fig3aExtractionMap_isHermitianPreserving :
    QuantumChannel.IsHermitianPreserving fig3aExtractionMap :=
  isHermitianPreserving_entryExtractionMap fig3aIndex fig3aPairs

/-- The map `fig3aExtractionMap` is genuinely unphysical (`¬ IsCPTN`): it extracts the
off-diagonal coherence $(0, 5)$ into output $(0, 2)$ while zeroing out the diagonal $(0, 0)$, so it
does not preserve positive semidefiniteness. -/
theorem fig3aExtractionMap_not_isCPTN :
    ¬ QuantumChannel.IsCPTN fig3aExtractionMap := by
  intro hCPTN
  let v : Fin 8 → ℂ := fun i ↦ if i = 0 ∨ i = 5 then 1 else 0
  let ρ : Matrix (Fin 8) (Fin 8) ℂ := Matrix.vecMulVec v (star v)
  have hρ_psd : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hout_psd : (fig3aExtractionMap ρ).PosSemidef := hCPTN.1.posSemidef hρ_psd
  let w : Fin 4 →₀ ℂ := Finsupp.single 0 1 - Finsupp.single 2 1
  have hquad := (Complex.nonneg_iff.mp (hout_psd.2 w)).1
  have h00 : (0, 0) ∉ symmetrizeIndexPairs fig3aPairs := by decide
  have h02 : (0, 2) ∈ symmetrizeIndexPairs fig3aPairs := by decide
  have h20 : (2, 0) ∈ symmetrizeIndexPairs fig3aPairs := by decide
  have h22 : (2, 2) ∈ symmetrizeIndexPairs fig3aPairs := by decide
  have hsum : (w.sum fun i xi ↦ w.sum fun j xj ↦ star xi * fig3aExtractionMap ρ i j * xj) =
      ∑ i : Fin 4, ∑ j : Fin 4, star (w i) * fig3aExtractionMap ρ i j * w j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [hsum] at hquad
  simp only [Fin.sum_univ_four, w, Finsupp.sub_apply, Finsupp.single_apply,
    fig3aExtractionMap, entryExtractionMap_apply, h00, h02, h20, h22, ↓reduceIte,
    fig3aIndex, ρ, Matrix.vecMulVec_apply, Pi.star_apply, v] at hquad
  norm_num at hquad

end EntryExtraction

end Papers.arxiv_2309_09963
