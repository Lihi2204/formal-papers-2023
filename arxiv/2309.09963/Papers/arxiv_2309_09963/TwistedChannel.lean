module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanqiang Zhao, Lei Zhang, Benchi Zhao, Xin
   Wang, "Power of quantum measurement in simulating unphysical operations", arXiv:2309.09963
   (v1), https://arxiv.org/abs/2309.09963, DOI:
   https://doi.org/10.1103/PhysRevResearch.7.013334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Twisted Channels and Single-Instrument Simulation of Unphysical Operations

Formalization of the twisted-channel framework and the single-instrument reduction theorem from
Xuanqiang Zhao, Lei Zhang, Benchi Zhao, and Xin Wang, *"Power of quantum measurement in simulating
unphysical operations"*, `arXiv:2309.09963` (`v1`), Phys. Rev. Research 7, 013334 (2025).

## Main declarations

- `Papers.arxiv_2309_09963.IsTwistedChannel`,
  `Papers.arxiv_2309_09963.isTwistedChannel_def`,
  `Papers.arxiv_2309_09963.isTwistedChannel_iff`,
  `Papers.arxiv_2309_09963.isTwistedChannel_iff_exists_fintype`,
  `Papers.arxiv_2309_09963.IsTwistedChannel.of_fintype`,
  `Papers.arxiv_2309_09963.isTwistedChannel_iff_exists_cpn`,
  `Papers.arxiv_2309_09963.IsTwistedChannel.neg`,
  `Papers.arxiv_2309_09963.IsTwistedChannel.isHermitianPreserving`,
  `Papers.arxiv_2309_09963.isTwistedChannel_sub_of_isCPTN_add`,
  `Papers.arxiv_2309_09963.isTwistedChannel_of_isCPTN`,
  `Papers.arxiv_2309_09963.QuantumChannel.IsCPTN.isTwistedChannel`,
  `Papers.arxiv_2309_09963.IsTwistedChannel.smul_of_abs_le_one`,
  `Papers.arxiv_2309_09963.exists_isTwistedChannel`:
  definition, finite-index and CPTN-difference characterizations, closure properties, CPTN
  embedding, and nonemptiness of twisted channels.
- `Papers.arxiv_2309_09963.exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving`,
  `Papers.arxiv_2309_09963.exists_twistedChannel_smul_iff_isHermitianPreserving`:
  constructive spectral proof that real-scaled twisted channels characterize Hermitian-preserving
  linear maps.
- `Papers.arxiv_2309_09963.one_twisted_channel`,
  `Papers.arxiv_2309_09963.convex_setOf_isTwistedChannel`:
  collapse of any finite real linear combination $\sum_j \alpha_j \mathcal{T}_j$ of twisted
  channels into a single scaled twisted channel $\left(\sum_j |\alpha_j|\right) \mathcal{T}'$,
  and convexity of the set of twisted channels.
- `Papers.arxiv_2309_09963.scaled_twisted_eq_two_outcome_instrument`,
  `Papers.arxiv_2309_09963.instrument_eq_overhead_smul_twisted`,
  `Papers.arxiv_2309_09963.single_instrument_iff_scaled_twisted`,
  `Papers.arxiv_2309_09963.one_quantum_instrument`,
  `Papers.arxiv_2309_09963.one_quantum_instrument_born_expectation`,
  `Papers.arxiv_2309_09963.single_instrument_to_multi_instrument`:
  exact equivalence between multi-instrument measurement-controlled post-processing protocols and
  a single $2$-outcome quantum instrument with identical simulated map, sampling overhead, and
  Born-rule expectation values.
- `Papers.arxiv_2309_09963.exists_nontrivial_twistedChannel_not_isCPTN_fin_two`:
  concrete qubit (`Fin 2`) separation witness exhibiting a twisted channel that is neither
  completely positive nor trace-preserving.

## Source correspondence

Formalized from `manuscript.tex` (`arXiv:2309.09963v1`):
- Definition 1 (`\label{def:twisted_channel}`, line 148): `IsTwistedChannel`,
  `isTwistedChannel_def`, `isTwistedChannel_iff`, `isTwistedChannel_iff_exists_fintype`,
  `isTwistedChannel_iff_exists_cpn`, `IsTwistedChannel.neg`,
  `IsTwistedChannel.isHermitianPreserving`, `isTwistedChannel_of_isCPTN`,
  `QuantumChannel.IsCPTN.isTwistedChannel`, `IsTwistedChannel.smul_of_abs_le_one`,
  `exists_isTwistedChannel`.
- Appendix A, Proposition 4 (lines 289–296):
  `exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving`,
  `exists_twistedChannel_smul_iff_isHermitianPreserving`.
- Appendix A, Lemma 5 (`\label{lemma:one_twisted_channel}`, lines 309–318):
  `one_twisted_channel`, `convex_setOf_isTwistedChannel`.
- Theorem 2 (`\label{theorem:one_quantum_instrument}`, lines 155–157 & 302–320):
  `scaled_twisted_eq_two_outcome_instrument`, `instrument_eq_overhead_smul_twisted`,
  `single_instrument_iff_scaled_twisted`, `one_quantum_instrument`,
  `one_quantum_instrument_born_expectation`, `single_instrument_to_multi_instrument`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open PaperLib
open scoped ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2309_09963

/-! ### Section 1: Twisted Channels and CPTN Difference Characterization -/

section TwistedChannelDefs

/-- A $\mathbb{C}$-linear map $\mathcal{T} : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ is a *twisted
channel* if it can be written as $\mathcal{T} = \sum_j s_j \mathcal{M}_j$ for a quantum
instrument $\{\mathcal{M}_j\}$ and signs $s_j \in \{+1, -1\}$. -/
def IsTwistedChannel {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ℝ) (M : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
    (∀ j, s j = 1 ∨ s j = -1) ∧ QuantumChannel.IsQuantumInstrument M ∧ T = ∑ j, s j • M j

/-- Definitional expansion of `IsTwistedChannel`. -/
theorem isTwistedChannel_def {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTwistedChannel T =
      (∃ (n : ℕ) (s : Fin n → ℝ) (M : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        (∀ j, s j = 1 ∨ s j = -1) ∧ QuantumChannel.IsQuantumInstrument M ∧
          T = ∑ j, s j • M j) := rfl

/-- Unfolding characterization of `IsTwistedChannel`. -/
@[simp, grind =]
theorem isTwistedChannel_iff {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTwistedChannel T ↔
      ∃ (n : ℕ) (s : Fin n → ℝ) (M : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        (∀ j, s j = 1 ∨ s j = -1) ∧ QuantumChannel.IsQuantumInstrument M ∧
          T = ∑ j, s j • M j := Iff.rfl

/-- Any signed combination $\sum_{j \in \iota} s_j \mathcal{M}_j$ of a quantum instrument indexed
by an arbitrary finite type $\iota$ with $s_j \in \{+1, -1\}$ is a twisted channel. -/
theorem IsTwistedChannel.of_fintype {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B]
    (s : ι → ℝ) (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (hM : QuantumChannel.IsQuantumInstrument M) :
    IsTwistedChannel (∑ j, s j • M j) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, s ∘ e.symm, M ∘ e.symm, fun k ↦ hs (e.symm k), ?_, ?_⟩
  · rw [QuantumChannel.isQuantumInstrument_iff]
    refine ⟨fun k ↦ hM.isCPTN (e.symm k), ?_⟩
    have hsum : (∑ k : Fin (Fintype.card ι), (M ∘ e.symm) k) = ∑ j : ι, M j :=
      e.symm.sum_comp M
    rw [hsum]
    exact hM.isCPTP_sum
  · exact (e.symm.sum_comp (fun j ↦ s j • M j)).symm

/-- A linear map is a twisted channel if and only if it is a $\pm 1$-signed combination of a
quantum instrument indexed by some finite type $\iota$. -/
theorem isTwistedChannel_iff_exists_fintype {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTwistedChannel T ↔
      ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℝ) (M : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
        (∀ j, s j = 1 ∨ s j = -1) ∧ QuantumChannel.IsQuantumInstrument M ∧ T = ∑ j, s j • M j := by
  refine ⟨fun ⟨n, s, M, hs, hM, hT⟩ ↦ ⟨Fin n, inferInstance, s, M, hs, hM, hT⟩, ?_⟩
  rintro ⟨ι, _, s, M, hs, hM, rfl⟩
  exact IsTwistedChannel.of_fintype s M hs hM

/-- A linear map $\mathcal{T}$ is a twisted channel if and only if $\mathcal{T} = \mathcal{M}^+ -
\mathcal{M}^-$ for two quantum operations (`IsCPTN`) whose sum $\mathcal{M}^+ + \mathcal{M}^-$
is a quantum channel (`IsCPTP`). -/
theorem isTwistedChannel_iff_exists_cpn {A B : Type*} [Fintype A] [Fintype B]
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTwistedChannel T ↔
      ∃ Mplus Mminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        QuantumChannel.IsCPTN Mplus ∧ QuantumChannel.IsCPTN Mminus ∧
          QuantumChannel.IsCPTP (Mplus + Mminus) ∧ T = Mplus - Mminus := by
  classical
  constructor
  · rintro ⟨n, s, M, hs, hM, hT⟩
    let Splus : Finset (Fin n) := Finset.univ.filter fun j ↦ s j = 1
    let Sminus : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ (s j = 1)
    refine ⟨∑ j ∈ Splus, M j, ∑ j ∈ Sminus, M j,
      hM.isCPTN_sum_finset Splus, hM.isCPTN_sum_finset Sminus, ?_, ?_⟩
    · have hsum : (∑ j ∈ Splus, M j) + (∑ j ∈ Sminus, M j) = ∑ j : Fin n, M j :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ s j = 1) M
      rw [hsum]
      exact hM.isCPTP_sum
    · rw [hT, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ s j = 1)
        (fun j ↦ s j • M j)]
      have hp : (∑ j ∈ Splus, s j • M j) = ∑ j ∈ Splus, M j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsj : s j = 1 := (Finset.mem_filter.mp hj).2
        rw [hsj, one_smul]
      have hm : (∑ j ∈ Sminus, s j • M j) = -∑ j ∈ Sminus, M j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : s j ≠ 1 := (Finset.mem_filter.mp hj).2
        have hsj : s j = -1 := (hs j).resolve_left hne
        rw [hsj, neg_one_smul]
      rw [hp, hm, sub_eq_add_neg]
  · rintro ⟨Mplus, Mminus, hMp, hMm, hsum, hT⟩
    refine ⟨2, ![1, -1], ![Mplus, Mminus], ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · rw [QuantumChannel.isQuantumInstrument_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · fin_cases j
        · exact hMp
        · exact hMm
      · simpa [Fin.sum_univ_two] using hsum
    · rw [hT, Fin.sum_univ_two]
      simp [sub_eq_add_neg]

/-- The negation $-\mathcal{T}$ of a twisted channel $\mathcal{T}$ is a twisted channel. -/
theorem IsTwistedChannel.neg {A B : Type*} [Fintype A] [Fintype B]
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hT : IsTwistedChannel T) :
    IsTwistedChannel (-T) := by
  obtain ⟨Mplus, Mminus, hMp, hMm, hsum, rfl⟩ := (isTwistedChannel_iff_exists_cpn T).mp hT
  refine (isTwistedChannel_iff_exists_cpn (-(Mplus - Mminus))).mpr
    ⟨Mminus, Mplus, hMm, hMp, ?_, ?_⟩
  · rw [add_comm]
    exact hsum
  · rw [neg_sub]

/-- Every twisted channel is Hermitian-preserving. -/
theorem IsTwistedChannel.isHermitianPreserving {A B : Type*} [Fintype A] [Fintype B]
    {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hT : IsTwistedChannel T) :
    QuantumChannel.IsHermitianPreserving T := by
  obtain ⟨Mplus, Mminus, hMp, hMm, _, rfl⟩ := (isTwistedChannel_iff_exists_cpn T).mp hT
  exact hMp.isHermitianPreserving.sub hMm.isHermitianPreserving

private lemma posSemidef_single_self {B : Type*} [Finite B] [DecidableEq B] (b₀ : B) :
    (Matrix.single b₀ b₀ (1 : ℂ)).PosSemidef := by
  let v : B → ℂ := fun b ↦ if b = b₀ then 1 else 0
  have hv : Matrix.single b₀ b₀ (1 : ℂ) = Matrix.vecMulVec v (star v) := by
    ext b₁ b₂
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, v]
    by_cases h1 : b₁ = b₀ <;> by_cases h2 : b₂ = b₀
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  exact hv ▸ Matrix.posSemidef_vecMulVec_self_star v

private lemma trace_single_self {B : Type*} [Fintype B] [DecidableEq B] (b₀ : B) :
    (Matrix.single b₀ b₀ (1 : ℂ)).trace = 1 := by
  simp [Matrix.trace]

private lemma isCPTN_add_half_complement {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (P Q : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hP : QuantumChannel.IsCPTN P) (hQ : QuantumChannel.IsCPTN Q)
    (hPQ : QuantumChannel.IsCPTN (P + Q)) (b₀ : B) :
    QuantumChannel.IsCPTN (P + QuantumChannel.choiEquiv.symm
      ((1 / 2 : ℝ) • ((1 - Matrix.partialTraceRight (QuantumChannel.choiMatrix (P + Q))) ⊗ₖ
        Matrix.single b₀ b₀ (1 : ℂ)))) := by
  let Δ : Matrix A A ℂ := 1 - Matrix.partialTraceRight (QuantumChannel.choiMatrix (P + Q))
  let C' : Matrix (A × B) (A × B) ℂ :=
    (1 / 2 : ℝ) • (Δ ⊗ₖ Matrix.single b₀ b₀ (1 : ℂ))
  change QuantumChannel.IsCPTN (P + QuantumChannel.choiEquiv.symm C')
  obtain ⟨hCp_psd, h1p_psd⟩ := (QuantumChannel.isCPTN_iff_choiMatrix P).mp hP
  obtain ⟨hCq_psd, _⟩ := (QuantumChannel.isCPTN_iff_choiMatrix Q).mp hQ
  obtain ⟨_, hΔ_psd⟩ := (QuantumChannel.isCPTN_iff_choiMatrix (P + Q)).mp hPQ
  have hC'_psd : C'.PosSemidef :=
    (hΔ_psd.kronecker (posSemidef_single_self b₀)).smul (by norm_num)
  have hC'_pt : Matrix.partialTraceRight C' = (1 / 2 : ℝ) • Δ := by
    simp [C']
  have hM'_choi : QuantumChannel.choiMatrix (QuantumChannel.choiEquiv.symm C') = C' :=
    QuantumChannel.choiEquiv.apply_symm_apply C'
  rw [QuantumChannel.isCPTN_iff_choiMatrix, QuantumChannel.choiMatrix_add, hM'_choi]
  refine ⟨hCp_psd.add hC'_psd, ?_⟩
  have hpt : 1 - Matrix.partialTraceRight (QuantumChannel.choiMatrix P + C') =
      (1 / 2 : ℝ) • (1 - Matrix.partialTraceRight (QuantumChannel.choiMatrix P)) +
        (1 / 2 : ℝ) • Matrix.partialTraceRight (QuantumChannel.choiMatrix Q) := by
    rw [Matrix.partialTraceRight_add, hC'_pt]
    ext a₁ a₂
    simp only [Δ, QuantumChannel.choiMatrix_add, Matrix.partialTraceRight_add, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [hpt]
  exact (h1p_psd.smul (by norm_num)).add (hCq_psd.partialTraceRight.smul (by norm_num))

/-- If $\mathcal{P}^+$ and $\mathcal{P}^-$ are quantum operations (`IsCPTN`) whose sum
$\mathcal{P}^+ + \mathcal{P}^-$ is also `IsCPTN`, then $\mathcal{P}^+ - \mathcal{P}^-$ is a
twisted channel whenever $B$ is nonempty. -/
theorem isTwistedChannel_sub_of_isCPTN_add {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {Pplus Pminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hMp : QuantumChannel.IsCPTN Pplus) (hMm : QuantumChannel.IsCPTN Pminus)
    (hMsum : QuantumChannel.IsCPTN (Pplus + Pminus)) :
    IsTwistedChannel (Pplus - Pminus) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨hCp_psd, _⟩ := (QuantumChannel.isCPTN_iff_choiMatrix Pplus).mp hMp
  obtain ⟨hCm_psd, _⟩ := (QuantumChannel.isCPTN_iff_choiMatrix Pminus).mp hMm
  obtain ⟨_, hΔ_psd⟩ := (QuantumChannel.isCPTN_iff_choiMatrix (Pplus + Pminus)).mp hMsum
  let Δ : Matrix A A ℂ := 1 - Matrix.partialTraceRight (QuantumChannel.choiMatrix (Pplus + Pminus))
  let C' : Matrix (A × B) (A × B) ℂ :=
    (1 / 2 : ℝ) • (Δ ⊗ₖ Matrix.single b₀ b₀ (1 : ℂ))
  have hC'_psd : C'.PosSemidef :=
    (hΔ_psd.kronecker (posSemidef_single_self b₀)).smul (by norm_num)
  have hC'_pt : Matrix.partialTraceRight C' = (1 / 2 : ℝ) • Δ := by
    simp [C']
  let M' : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := QuantumChannel.choiEquiv.symm C'
  have hM'_choi : QuantumChannel.choiMatrix M' = C' :=
    QuantumChannel.choiEquiv.apply_symm_apply C'
  have hMp' : QuantumChannel.IsCPTN (Pplus + M') :=
    isCPTN_add_half_complement Pplus Pminus hMp hMm hMsum b₀
  have hMm' : QuantumChannel.IsCPTN (Pminus + M') := by
    have hMsum' : QuantumChannel.IsCPTN (Pminus + Pplus) := by rwa [add_comm]
    have hres := isCPTN_add_half_complement Pminus Pplus hMm hMp hMsum' b₀
    rwa [add_comm Pminus Pplus] at hres
  have hsum' : QuantumChannel.IsCPTP ((Pplus + M') + (Pminus + M')) := by
    rw [QuantumChannel.isCPTP_iff_choiMatrix, QuantumChannel.choiMatrix_add,
      QuantumChannel.choiMatrix_add, QuantumChannel.choiMatrix_add, hM'_choi]
    refine ⟨(hCp_psd.add hC'_psd).add (hCm_psd.add hC'_psd), ?_⟩
    rw [Matrix.partialTraceRight_add, Matrix.partialTraceRight_add, Matrix.partialTraceRight_add,
      hC'_pt]
    ext a₁ a₂
    simp only [Δ, QuantumChannel.choiMatrix_add, Matrix.partialTraceRight_add, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  refine (isTwistedChannel_iff_exists_cpn (Pplus - Pminus)).mpr
    ⟨Pplus + M', Pminus + M', hMp', hMm', hsum', ?_⟩
  exact (add_sub_add_right_eq_sub Pplus Pminus M').symm

/-- Every quantum operation (`IsCPTN`) is a twisted channel whenever the output space $B$ is
nonempty. -/
theorem isTwistedChannel_of_isCPTN {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : QuantumChannel.IsCPTN M) :
    IsTwistedChannel M := by
  have hsum : QuantumChannel.IsCPTN (M + 0) := by simpa using hM
  simpa using isTwistedChannel_sub_of_isCPTN_add hM QuantumChannel.isCPTN_zero hsum

/-- Dot-notation alias for `isTwistedChannel_of_isCPTN` on `QuantumChannel.IsCPTN`. -/
theorem QuantumChannel.IsCPTN.isTwistedChannel {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hM : PaperLib.QuantumChannel.IsCPTN M) :
    IsTwistedChannel M :=
  isTwistedChannel_of_isCPTN hM

/-- Scaling a twisted channel $\mathcal{T}$ by any real scalar $r$ with $|r| \le 1$ yields a
twisted channel whenever $B$ is nonempty. -/
theorem IsTwistedChannel.smul_of_abs_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {r : ℝ} (hr : |r| ≤ 1) {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hT : IsTwistedChannel T) :
    IsTwistedChannel (r • T) := by
  let Ttilde : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := if 0 ≤ r then T else -T
  have hTtilde : IsTwistedChannel Ttilde := by
    dsimp only [Ttilde]
    split_ifs
    · exact hT
    · exact hT.neg
  have hrT : r • T = |r| • Ttilde := by
    dsimp only [Ttilde]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), neg_smul_neg]
  obtain ⟨Mplus, Mminus, hMp, hMm, hsum, hEq⟩ := (isTwistedChannel_iff_exists_cpn Ttilde).mp hTtilde
  have habs_nn : 0 ≤ |r| := abs_nonneg r
  have hMp' : QuantumChannel.IsCPTN (|r| • Mplus) :=
    ⟨hMp.isCompletelyPositive.smul habs_nn, hMp.isTraceNonIncreasing.smul habs_nn hr⟩
  have hMm' : QuantumChannel.IsCPTN (|r| • Mminus) :=
    ⟨hMm.isCompletelyPositive.smul habs_nn, hMm.isTraceNonIncreasing.smul habs_nn hr⟩
  have hsum' : QuantumChannel.IsCPTN (|r| • Mplus + |r| • Mminus) := by
    rw [← smul_add]
    exact ⟨hsum.isCompletelyPositive.smul habs_nn,
      hsum.isTracePreserving.isTraceNonIncreasing.smul habs_nn hr⟩
  rw [hrT, hEq, smul_sub]
  exact isTwistedChannel_sub_of_isCPTN_add hMp' hMm' hsum'

/-- Whenever $B$ is nonempty, there exists at least one twisted channel
$M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C})$. -/
theorem exists_isTwistedChannel (A B : Type*) [Fintype A] [Fintype B] [Nonempty B] :
    ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, IsTwistedChannel T := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let Eb : Matrix B B ℂ := Matrix.single b₀ b₀ (1 : ℂ)
  let Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
    { toFun := fun X ↦ X.trace • Eb
      map_add' := fun X Y ↦ by simp [Matrix.trace_add, add_smul]
      map_smul' := fun c X ↦ by simp [Matrix.trace_smul, smul_smul] }
  let K : A → Matrix A B ℂ := fun a ↦ Matrix.single a b₀ (1 : ℂ)
  have hcp : QuantumChannel.IsCompletelyPositive Φ := by
    refine QuantumChannel.isCompletelyPositive_of_kraus K fun X ↦ ?_
    ext b₁ b₂
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul, Eb,
      Matrix.single_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K]
    by_cases hb1 : b₀ = b₁ <;> by_cases hb2 : b₀ = b₂
    · subst hb1; subst hb2
      simp [Matrix.trace, Matrix.diag_apply]
    · simp [hb2]
    · simp [hb1]
    · simp [hb1]
  have htp : QuantumChannel.IsTracePreserving Φ := fun X ↦ by
    simp [Φ, Eb]
  exact ⟨Φ, isTwistedChannel_of_isCPTN (QuantumChannel.IsCPTP.isCPTN ⟨hcp, htp⟩)⟩

end TwistedChannelDefs

/-! ### Section 2: Hermitian-Preserving Maps as Scaled Twisted Channels -/

section HermitianPreservingCharacterization

private lemma exists_posSemidef_sub_of_isHermitian {n : Type*} [Finite n]
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) :
    ∃ Jplus Jminus : Matrix n n ℂ, Jplus.PosSemidef ∧ Jminus.PosSemidef ∧ J = Jplus - Jminus := by
  classical
  have := Fintype.ofFinite n
  let U : Matrix n n ℂ := hJ.eigenvectorUnitary
  let lam : n → ℝ := hJ.eigenvalues
  let Dplus : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((max (lam i) 0 : ℝ) : ℂ)
  let Dminus : Matrix n n ℂ := Matrix.diagonal fun i ↦ ((max (-lam i) 0 : ℝ) : ℂ)
  have hDplus : Dplus.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  have hDminus : Dminus.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
  refine ⟨U * Dplus * Uᴴ, U * Dminus * Uᴴ,
    hDplus.mul_mul_conjTranspose_same U, hDminus.mul_mul_conjTranspose_same U, ?_⟩
  have hspec : J = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hJ.spectral_theorem
  have hdiag : Dplus - Dminus = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dplus, Dminus, Matrix.sub_apply, Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_sub]
      congr 1
      cases le_total (lam i) 0 with
      | inl h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      | inr h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [Dplus, Dminus, hij]
  rw [hspec, ← hdiag, Matrix.mul_sub, Matrix.sub_mul]

private lemma trace_smul_one_sub_posSemidef {A : Type*} [Fintype A] [DecidableEq A]
    {H : Matrix A A ℂ} (hH : H.PosSemidef) :
    ((H.trace.re : ℂ) • (1 : Matrix A A ℂ) - H).PosSemidef := by
  let V : Matrix A A ℂ := hH.1.eigenvectorUnitary
  let μ : A → ℝ := hH.1.eigenvalues
  have hμ_nn : ∀ a : A, 0 ≤ μ a := hH.eigenvalues_nonneg
  have htr_c : H.trace = ∑ a : A, (μ a : ℂ) := by
    simpa [μ] using hH.1.trace_eq_sum_eigenvalues
  have htr_re : H.trace.re = ∑ a : A, μ a := by
    rw [htr_c, Complex.re_sum]
    simp
  have hμ_le : ∀ a : A, μ a ≤ H.trace.re := fun a ↦ by
    rw [htr_re]
    exact Finset.single_le_sum (fun k _ ↦ hμ_nn k) (Finset.mem_univ a)
  let D : Matrix A A ℂ := Matrix.diagonal fun a ↦ ((H.trace.re - μ a : ℝ) : ℂ)
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun a ↦
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hμ_le a), rfl⟩
  have hV : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hH.1.eigenvectorUnitary.2
  have hH_spec : H = V * Matrix.diagonal (fun a ↦ (μ a : ℂ)) * Vᴴ := by
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.1.spectral_theorem
  have h1_spec : (H.trace.re : ℂ) • (1 : Matrix A A ℂ) =
      V * Matrix.diagonal (fun _ : A ↦ (H.trace.re : ℂ)) * Vᴴ := by
    have hdiag1 : Matrix.diagonal (fun _ : A ↦ (H.trace.re : ℂ)) =
        (H.trace.re : ℂ) • (1 : Matrix A A ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  have heq : (H.trace.re : ℂ) • (1 : Matrix A A ℂ) - H = V * D * Vᴴ := by
    calc (H.trace.re : ℂ) • (1 : Matrix A A ℂ) - H
        = V * Matrix.diagonal (fun _ : A ↦ (H.trace.re : ℂ)) * Vᴴ -
            V * Matrix.diagonal (fun a ↦ (μ a : ℂ)) * Vᴴ := by
          rw [h1_spec]
          nth_rw 2 [hH_spec]
      _ = V * (Matrix.diagonal (fun _ : A ↦ (H.trace.re : ℂ)) -
            Matrix.diagonal (fun a ↦ (μ a : ℂ))) * Vᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = V * D * Vᴴ := by
          congr 1
          congr 1
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [D, Complex.ofReal_sub]
          · simp [D, hij]
  exact heq ▸ hD.mul_mul_conjTranspose_same V

/-- A linear map $\mathcal{E} : M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C})$
(with $B$ nonempty) can be written as $\mathcal{E} = \alpha \mathcal{T}$ for a nonnegative real
$\alpha \ge 0$ and a twisted channel $\mathcal{T}$ iff $\mathcal{E}$ is Hermitian-preserving.
-/
theorem exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (∃ (α : ℝ) (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      0 ≤ α ∧ IsTwistedChannel T ∧ E = α • T) ↔
      QuantumChannel.IsHermitianPreserving E := by
  classical
  constructor
  · rintro ⟨α, T, _, hT, rfl⟩
    exact hT.isHermitianPreserving.smul α
  · intro hE
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let J : Matrix (A × B) (A × B) ℂ := QuantumChannel.choiMatrix E
    have hJ : J.IsHermitian :=
      (QuantumChannel.isHermitianPreserving_iff_isHermitian_choiMatrix E).mp hE
    obtain ⟨Jplus, Jminus, hJp_psd, hJm_psd, hJ_eq⟩ := exists_posSemidef_sub_of_isHermitian hJ
    let H : Matrix A A ℂ := Matrix.partialTraceRight (Jplus + Jminus)
    have hH_psd : H.PosSemidef := (hJp_psd.add hJm_psd).partialTraceRight
    let α : ℝ := H.trace.re
    have hα_nn : 0 ≤ α := (Complex.nonneg_iff.mp hH_psd.trace_nonneg).1
    let Δ : Matrix A A ℂ := (α : ℂ) • (1 : Matrix A A ℂ) - H
    have hΔ_psd : Δ.PosSemidef := trace_smul_one_sub_posSemidef hH_psd
    let Eb : Matrix B B ℂ := Matrix.single b₀ b₀ (1 : ℂ)
    let Mplus : Matrix (A × B) (A × B) ℂ := Jplus + (1 / 2 : ℝ) • (Δ ⊗ₖ Eb)
    let Mminus : Matrix (A × B) (A × B) ℂ := Jminus + (1 / 2 : ℝ) • (Δ ⊗ₖ Eb)
    have hpad_psd : ((1 / 2 : ℝ) • (Δ ⊗ₖ Eb)).PosSemidef :=
      (hΔ_psd.kronecker (posSemidef_single_self b₀)).smul (by norm_num)
    have hMp_psd : Mplus.PosSemidef := hJp_psd.add hpad_psd
    have hMm_psd : Mminus.PosSemidef := hJm_psd.add hpad_psd
    have hM_sub : Mplus - Mminus = J := by
      rw [add_sub_add_right_eq_sub, ← hJ_eq]
    have hM_pt :
        Matrix.partialTraceRight (Mplus + Mminus) = (α : ℂ) • (1 : Matrix A A ℂ) := by
      have hsum : Mplus + Mminus = (Jplus + Jminus) + (Δ ⊗ₖ Eb) := by
        ext p q
        simp only [Mplus, Mminus, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast
        ring
      rw [hsum, Matrix.partialTraceRight_add, Matrix.partialTraceRight_kronecker,
        trace_single_self, one_smul]
      change H + ((α : ℂ) • (1 : Matrix A A ℂ) - H) = (α : ℂ) • (1 : Matrix A A ℂ)
      exact add_sub_cancel H ((α : ℂ) • (1 : Matrix A A ℂ))
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · have htr0 : (Mplus + Mminus).trace = 0 := by
        rw [← Matrix.trace_partialTraceRight, hM_pt, ← hα0]
        simp
      have htr_re0 : Mplus.trace.re + Mminus.trace.re = 0 := by
        have h := congrArg Complex.re htr0
        simpa [Matrix.trace_add] using h
      have hMp_tr0 : Mplus.trace.re = 0 := by
        have h1 : 0 ≤ Mplus.trace.re := (Complex.nonneg_iff.mp hMp_psd.trace_nonneg).1
        have h2 : 0 ≤ Mminus.trace.re := (Complex.nonneg_iff.mp hMm_psd.trace_nonneg).1
        linarith
      have hMm_tr0 : Mminus.trace.re = 0 := by linarith
      have hMp0 : Mplus = 0 := hMp_psd.re_trace_eq_zero_iff.mp hMp_tr0
      have hMm0 : Mminus = 0 := hMm_psd.re_trace_eq_zero_iff.mp hMm_tr0
      have hJ0 : J = 0 := by rw [← hM_sub, hMp0, hMm0, sub_zero]
      have hE0 : E = 0 := QuantumChannel.choiEquiv.injective (by simpa [J] using hJ0)
      obtain ⟨T₀, hT₀⟩ := exists_isTwistedChannel A B
      exact ⟨0, T₀, le_rfl, hT₀, by simp [hE0]⟩
    · let PsiPlus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
        QuantumChannel.choiEquiv.symm (α⁻¹ • Mplus)
      let PsiMinus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
        QuantumChannel.choiEquiv.symm (α⁻¹ • Mminus)
      have hPp_choi : QuantumChannel.choiMatrix PsiPlus = α⁻¹ • Mplus :=
        QuantumChannel.choiEquiv.apply_symm_apply _
      have hPm_choi : QuantumChannel.choiMatrix PsiMinus = α⁻¹ • Mminus :=
        QuantumChannel.choiEquiv.apply_symm_apply _
      have hPp_psd : (QuantumChannel.choiMatrix PsiPlus).PosSemidef := by
        rw [hPp_choi]
        exact hMp_psd.smul (inv_nonneg.mpr hα_pos.le)
      have hPm_psd : (QuantumChannel.choiMatrix PsiMinus).PosSemidef := by
        rw [hPm_choi]
        exact hMm_psd.smul (inv_nonneg.mpr hα_pos.le)
      have hsum_pt : Matrix.partialTraceRight (QuantumChannel.choiMatrix (PsiPlus + PsiMinus)) =
          (1 : Matrix A A ℂ) := by
        rw [QuantumChannel.choiMatrix_add, hPp_choi, hPm_choi, ← smul_add,
          Matrix.partialTraceRight_smul, hM_pt]
        ext a₁ a₂
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hα_pos.ne',
          Complex.ofReal_one, one_mul]
      have hPp_cptn : QuantumChannel.IsCPTN PsiPlus := by
        rw [QuantumChannel.isCPTN_iff_choiMatrix]
        refine ⟨hPp_psd, ?_⟩
        have h1 :
            (1 : Matrix A A ℂ) - Matrix.partialTraceRight (QuantumChannel.choiMatrix PsiPlus) =
              Matrix.partialTraceRight (QuantumChannel.choiMatrix PsiMinus) := by
          rw [← hsum_pt, QuantumChannel.choiMatrix_add, Matrix.partialTraceRight_add]
          exact add_sub_cancel_left _ _
        rw [h1]
        exact hPm_psd.partialTraceRight
      have hPm_cptn : QuantumChannel.IsCPTN PsiMinus := by
        rw [QuantumChannel.isCPTN_iff_choiMatrix]
        refine ⟨hPm_psd, ?_⟩
        have h1 :
            (1 : Matrix A A ℂ) - Matrix.partialTraceRight (QuantumChannel.choiMatrix PsiMinus) =
              Matrix.partialTraceRight (QuantumChannel.choiMatrix PsiPlus) := by
          rw [← hsum_pt, QuantumChannel.choiMatrix_add, Matrix.partialTraceRight_add]
          exact add_sub_cancel_right _ _
        rw [h1]
        exact hPp_psd.partialTraceRight
      have hsum_cptp : QuantumChannel.IsCPTP (PsiPlus + PsiMinus) := by
        rw [QuantumChannel.isCPTP_iff_choiMatrix]
        exact ⟨QuantumChannel.choiMatrix_add PsiPlus PsiMinus ▸ hPp_psd.add hPm_psd, hsum_pt⟩
      have hT : IsTwistedChannel (PsiPlus - PsiMinus) :=
        (isTwistedChannel_iff_exists_cpn _).mpr
          ⟨PsiPlus, PsiMinus, hPp_cptn, hPm_cptn, hsum_cptp, rfl⟩
      refine ⟨α, PsiPlus - PsiMinus, hα_pos.le, hT, ?_⟩
      apply QuantumChannel.choiEquiv.injective
      change QuantumChannel.choiMatrix E = QuantumChannel.choiMatrix (α • (PsiPlus - PsiMinus))
      rw [QuantumChannel.choiMatrix_real_smul, QuantumChannel.choiMatrix_sub, hPp_choi, hPm_choi,
        ← smul_sub, smul_inv_smul₀ hα_pos.ne', hM_sub]

/-- A linear map $\mathcal{E} : M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C})$
(with $B$ nonempty) can be written as $\mathcal{E} = \alpha \mathcal{T}$ for some
$\alpha \in \mathbb{R}$ and twisted channel $\mathcal{T}$ iff $\mathcal{E}$ is
Hermitian-preserving. -/
theorem exists_twistedChannel_smul_iff_isHermitianPreserving
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (∃ (α : ℝ) (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      IsTwistedChannel T ∧ E = α • T) ↔
      QuantumChannel.IsHermitianPreserving E := by
  constructor
  · rintro ⟨α, T, hT, rfl⟩
    exact hT.isHermitianPreserving.smul α
  · intro hE
    obtain ⟨α, T, _, hT, hEq⟩ :=
      (exists_nonneg_smul_twistedChannel_iff_isHermitianPreserving E).mpr hE
    exact ⟨α, T, hT, hEq⟩

end HermitianPreservingCharacterization

/-! ### Section 3: Linear Combinations of Twisted Channels and Single-Instrument Reduction -/

section SingleInstrumentReduction

/-- Any finite real linear combination $\sum_j \alpha_j \mathcal{T}_j$ of twisted channels
equals $\left(\sum_j |\alpha_j|\right) \mathcal{T}'$ for a single twisted channel $\mathcal{T}'$.
-/
theorem one_twisted_channel {ι A B : Type*} [Fintype ι] [Fintype A] [Fintype B] [Nonempty B]
    (α : ι → ℝ) (T : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hT : ∀ j, IsTwistedChannel (T j)) :
    ∃ T' : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T' ∧ (∑ j, |α j|) • T' = ∑ j, α j • T j := by
  classical
  let γ : ℝ := ∑ j, |α j|
  have hγ_nn : 0 ≤ γ := Finset.sum_nonneg fun j _ ↦ abs_nonneg (α j)
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
  · have hα0 : ∀ j : ι, α j = 0 := fun j ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (α k)).mp
        hγ0.symm j (Finset.mem_univ j))
    obtain ⟨T', hT'⟩ := exists_isTwistedChannel A B
    refine ⟨T', hT', ?_⟩
    simp [hα0]
  · let p : ι → ℝ := fun j ↦ |α j| / γ
    have hp_nn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ p j := fun j _ ↦
      div_nonneg (abs_nonneg (α j)) hγ_pos.le
    have hp_sum : ∑ j : ι, p j = 1 := by
      simp only [p, ← Finset.sum_div]
      exact div_self hγ_pos.ne'
    let Ttilde : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
      fun j ↦ if 0 ≤ α j then T j else -T j
    have hTtilde : ∀ j, IsTwistedChannel (Ttilde j) := fun j ↦ by
      dsimp only [Ttilde]
      split_ifs
      · exact hT j
      · exact (hT j).neg
    have hα_eq : ∀ j, α j • T j = |α j| • Ttilde j := fun j ↦ by
      dsimp only [Ttilde]
      split_ifs with hj
      · rw [abs_of_nonneg hj]
      · rw [abs_of_neg (lt_of_not_ge hj), neg_smul_neg]
    have hex : ∀ j, ∃ Mplus Mminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
        QuantumChannel.IsCPTN Mplus ∧ QuantumChannel.IsCPTN Mminus ∧
          QuantumChannel.IsCPTP (Mplus + Mminus) ∧ Ttilde j = Mplus - Mminus :=
      fun j ↦ (isTwistedChannel_iff_exists_cpn (Ttilde j)).mp (hTtilde j)
    let Mplus : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun j ↦ (hex j).choose
    let Mminus : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun j ↦ (hex j).choose_spec.choose
    have hMp : ∀ j ∈ (Finset.univ : Finset ι), QuantumChannel.IsCPTN (Mplus j) :=
      fun j _ ↦ (hex j).choose_spec.choose_spec.1
    have hMm : ∀ j ∈ (Finset.univ : Finset ι), QuantumChannel.IsCPTN (Mminus j) :=
      fun j _ ↦ (hex j).choose_spec.choose_spec.2.1
    have hMsum : ∀ j ∈ (Finset.univ : Finset ι), QuantumChannel.IsCPTP (Mplus j + Mminus j) :=
      fun j _ ↦ (hex j).choose_spec.choose_spec.2.2.1
    have hMT : ∀ j, Ttilde j = Mplus j - Mminus j :=
      fun j ↦ (hex j).choose_spec.choose_spec.2.2.2
    let Wplus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ∑ j, p j • Mplus j
    let Wminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ∑ j, p j • Mminus j
    have hWp : QuantumChannel.IsCPTN Wplus :=
      QuantumChannel.isCPTN_sum_smul Finset.univ p Mplus hp_nn hp_sum.le hMp
    have hWm : QuantumChannel.IsCPTN Wminus :=
      QuantumChannel.isCPTN_sum_smul Finset.univ p Mminus hp_nn hp_sum.le hMm
    have hWsum : QuantumChannel.IsCPTP (Wplus + Wminus) := by
      have hadd : Wplus + Wminus = ∑ j : ι, p j • (Mplus j + Mminus j) := by
        simp only [Wplus, Wminus, ← Finset.sum_add_distrib, smul_add]
      rw [hadd]
      exact QuantumChannel.isCPTP_sum_smul Finset.univ p (fun j ↦ Mplus j + Mminus j)
        hp_nn hp_sum hMsum
    refine ⟨Wplus - Wminus, (isTwistedChannel_iff_exists_cpn _).mpr
      ⟨Wplus, Wminus, hWp, hWm, hWsum, rfl⟩, ?_⟩
    calc γ • (Wplus - Wminus)
        = γ • ∑ j : ι, p j • (Mplus j - Mminus j) := by
          simp only [Wplus, Wminus, ← Finset.sum_sub_distrib, smul_sub]
      _ = ∑ j : ι, (γ * p j) • Ttilde j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hMT j, smul_smul]
      _ = ∑ j : ι, |α j| • Ttilde j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_div_cancel₀ _ hγ_pos.ne']
      _ = ∑ j : ι, α j • T j := by
          refine Finset.sum_congr rfl fun j _ ↦ (hα_eq j).symm

/-- The set of twisted channels $M_A(\mathbb{C}) \to_{\mathbb{C}} M_B(\mathbb{C})$ is convex over
$\mathbb{R}$ whenever $B$ is nonempty. -/
theorem convex_setOf_isTwistedChannel (A B : Type*) [Fintype A] [Fintype B] [Nonempty B] :
    Convex ℝ {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ | IsTwistedChannel T} := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb hab
  let w : Bool → ℝ := fun i ↦ cond i a b
  let T : Bool → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun i ↦ cond i T₁ T₂
  obtain ⟨T', hT', hcomb⟩ := one_twisted_channel w T (fun i ↦ by cases i <;> assumption)
  have hw : ∑ i : Bool, |w i| = 1 := by
    rw [Fintype.sum_bool]
    simp [w, abs_of_nonneg ha, abs_of_nonneg hb, hab]
  have hsum : a • T₁ + b • T₂ = ∑ i : Bool, w i • T i := by
    rw [Fintype.sum_bool]
    rfl
  rw [Set.mem_ofPred_eq, hsum, ← hcomb, hw, one_smul]
  exact hT'

/-- Every scaled twisted channel $c \mathcal{T}$ ($c \in \mathbb{R}$) is realized by a single
$2$-outcome quantum instrument with post-processing weights $(c, -c)$ and sampling overhead $|c|$.
-/
theorem scaled_twisted_eq_two_outcome_instrument {A B : Type*} [Fintype A] [Fintype B]
    (c : ℝ) {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hT : IsTwistedChannel T) :
    ∃ (M : Fin 2 → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (α : Fin 2 → ℝ),
      QuantumChannel.IsQuantumInstrument M ∧
      c • T = ∑ k, α k • M k ∧
      max |α 0| |α 1| = |c| := by
  obtain ⟨Mplus, Mminus, hMp, hMm, hsum, rfl⟩ := (isTwistedChannel_iff_exists_cpn T).mp hT
  refine ⟨![Mplus, Mminus], ![c, -c], ?_, ?_, ?_⟩
  · rw [QuantumChannel.isQuantumInstrument_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · exact hMp
      · exact hMm
    · simpa [Fin.sum_univ_two] using hsum
  · rw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  · simp [abs_neg]

private lemma scaled_instrument_eq_smul_twisted {κ A B : Type*}
    [Fintype κ] [Nonempty κ] [Fintype A] [Fintype B] [Nonempty B]
    (M : κ → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hM : QuantumChannel.IsQuantumInstrument M)
    (α : κ → ℝ) {γ : ℝ}
    (hsup : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|) ≤ γ) :
    ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ ∑ k, α k • M k = γ • T := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hγ_nn : 0 ≤ γ :=
    (abs_nonneg (α k₀)).trans
      ((Finset.le_sup' (fun k ↦ |α k|) (Finset.mem_univ k₀)).trans hsup)
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
  · have hα0 : ∀ k : κ, α k = 0 := fun k ↦ by
      have hk : |α k| ≤ 0 :=
        (Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ k)).trans (hsup.trans_eq hγ0.symm)
      exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg (α k)))
    obtain ⟨T, hT⟩ := exists_isTwistedChannel A B
    exact ⟨T, hT, by simp [← hγ0, hα0]⟩
  · let r : κ → ℝ := fun k ↦ |α k| / γ
    have hr_nn : ∀ k : κ, 0 ≤ r k := fun k ↦ div_nonneg (abs_nonneg (α k)) hγ_pos.le
    have hr_le : ∀ k : κ, r k ≤ 1 := fun k ↦
      (div_le_one hγ_pos).mpr
        ((Finset.le_sup' (fun j ↦ |α j|) (Finset.mem_univ k)).trans hsup)
    let N : κ → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun k ↦ r k • M k
    have hN_cp : ∀ k : κ, QuantumChannel.IsCompletelyPositive (N k) :=
      fun k ↦ (hM.isCompletelyPositive k).smul (hr_nn k)
    have hN_sum_cptn : ∀ S : Finset κ, QuantumChannel.IsCPTN (∑ k ∈ S, N k) := by
      intro S
      refine ⟨QuantumChannel.isCompletelyPositive_sum S N fun k _ ↦ hN_cp k, fun X hX ↦ ?_⟩
      have hle_univ : (∑ k ∈ S, N k X).trace ≤ ∑ k : κ, (N k X).trace := by
        rw [Matrix.trace_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun k ↦
          ((hN_cp k).posSemidef hX).trace_nonneg
      have hle_M : (∑ k : κ, (N k X).trace) ≤ ∑ k : κ, (M k X).trace := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hMkX : (M k X).PosSemidef := (hM.isCompletelyPositive k).posSemidef hX
        have hre : 0 ≤ (M k X).trace.re := (Complex.nonneg_iff.mp hMkX.trace_nonneg).1
        have him : (M k X).trace.im = 0 := (Complex.nonneg_iff.mp hMkX.trace_nonneg).2.symm
        rw [show N k X = r k • M k X from rfl, Matrix.trace_smul, Complex.real_smul, Complex.le_def]
        refine ⟨?_, ?_⟩
        · simpa using mul_le_mul_of_nonneg_right (hr_le k) hre
        · simp [him]
      have hsum_M : (∑ k : κ, (M k X).trace) = X.trace := by
        simpa [LinearMap.sum_apply, Matrix.trace_sum] using hM.isTracePreserving_sum X
      simpa [LinearMap.sum_apply] using hle_univ.trans (hle_M.trans_eq hsum_M)
    let Splus : Finset κ := Finset.univ.filter fun k ↦ 0 ≤ α k
    let Sminus : Finset κ := Finset.univ.filter fun k ↦ ¬ (0 ≤ α k)
    let Pplus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ∑ k ∈ Splus, N k
    let Pminus : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := ∑ k ∈ Sminus, N k
    have hPp : QuantumChannel.IsCPTN Pplus := hN_sum_cptn Splus
    have hPm : QuantumChannel.IsCPTN Pminus := hN_sum_cptn Sminus
    have hPsum : QuantumChannel.IsCPTN (Pplus + Pminus) := by
      have hsum : Pplus + Pminus = ∑ k : κ, N k :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 0 ≤ α k) N
      rw [hsum]
      exact hN_sum_cptn Finset.univ
    refine ⟨Pplus - Pminus, isTwistedChannel_sub_of_isCPTN_add hPp hPm hPsum, ?_⟩
    have hsplit : (∑ k : κ, α k • M k) =
        (∑ k ∈ Splus, α k • M k) + (∑ k ∈ Sminus, α k • M k) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ 0 ≤ α k)
        (fun k ↦ α k • M k)).symm
    have hp_eq : (∑ k ∈ Splus, α k • M k) = γ • Pplus := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : 0 ≤ α k := (Finset.mem_filter.mp hk).2
      dsimp only [N, r]
      rw [smul_smul, abs_of_nonneg hk0, mul_div_cancel₀ _ hγ_pos.ne']
    have hm_eq : (∑ k ∈ Sminus, α k • M k) = - (γ • Pminus) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : α k < 0 := lt_of_not_ge (Finset.mem_filter.mp hk).2
      dsimp only [N, r]
      rw [smul_smul, abs_of_neg hk0, mul_div_cancel₀ _ hγ_pos.ne', neg_smul, neg_neg]
    rw [hsplit, hp_eq, hm_eq, smul_sub, sub_eq_add_neg]

/-- Any single quantum instrument $\{\mathcal{M}_k\}_{k \in \kappa}$ ($\kappa$ nonempty) with
real post-processing weights $\alpha_k$ realizes $\gamma_{\mathrm{inst}} \mathcal{T}$ for some
twisted channel $\mathcal{T}$ with $\gamma_{\mathrm{inst}} = \max_k |\alpha_k|$. -/
theorem instrument_eq_overhead_smul_twisted {κ A B : Type*}
    [Fintype κ] [Nonempty κ] [Fintype A] [Fintype B] [Nonempty B]
    (M : κ → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hM : QuantumChannel.IsQuantumInstrument M)
    (α : κ → ℝ) :
    ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧
      ∑ k, α k • M k = (Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|)) • T :=
  scaled_instrument_eq_smul_twisted M hM α le_rfl

/-- A linear map $\mathcal{E}$ can be simulated by a single quantum instrument with post-processing
weights bounded in magnitude by $\gamma \ge 0$ if and only if $\mathcal{E} = \gamma \mathcal{T}$
for some twisted channel $\mathcal{T}$. -/
theorem single_instrument_iff_scaled_twisted {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ (n : ℕ) (_ : NeZero n) (α : Fin n → ℝ) (M : Fin n → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      QuantumChannel.IsQuantumInstrument M ∧ E = ∑ k, α k • M k ∧
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|) ≤ γ) ↔
      ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ, IsTwistedChannel T ∧ E = γ • T := by
  constructor
  · rintro ⟨n, _, α, M, hM, rfl, hsup⟩
    exact scaled_instrument_eq_smul_twisted M hM α hsup
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨M, α, hM, hE, hmax⟩ := scaled_twisted_eq_two_outcome_instrument γ hT
    refine ⟨2, inferInstance, α, M, hM, hE, ?_⟩
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [← abs_of_nonneg hγ, ← hmax]
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- **One quantum instrument is all you need**: any multi-instrument measurement-controlled
post-processing protocol using a finite family of quantum instruments $\{\mathcal{M}_{i,k}\}$ with
instrument-dependent finite outcome sets $\kappa_i$, outcome weights $\beta_{i,k}$, and instrument
sampling weights $w_i$ is equivalent to a protocol using a single $2$-outcome quantum instrument
$\{\mathcal{M}'_b\}_{b \in \mathrm{Fin}\,2}$ and weights $\alpha'_b$ realizing the exact same
linear map and the exact same sampling overhead
$\Gamma = \sum_i |w_i| \max_k |\beta_{i,k}|$. -/
theorem one_quantum_instrument {ι : Type*} {κ : ι → Type*} {A B : Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] [Fintype A] [Fintype B] [Nonempty B]
    (M : (i : ι) → κ i → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hM : ∀ i, QuantumChannel.IsQuantumInstrument (M i))
    (β : (i : ι) → κ i → ℝ) (w : ι → ℝ) :
    let γ_inst : ι → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |β i k|)
    let Γ : ℝ := ∑ i, |w i| * γ_inst i
    ∃ (M' : Fin 2 → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (α' : Fin 2 → ℝ),
      QuantumChannel.IsQuantumInstrument M' ∧
      ∑ b : Fin 2, α' b • M' b = ∑ i : ι, w i • (∑ k : κ i, β i k • M i k) ∧
      max |α' 0| |α' 1| = Γ := by
  classical
  intro γ_inst Γ
  have hex : ∀ i : ι, ∃ T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      IsTwistedChannel T ∧ ∑ k : κ i, β i k • M i k = γ_inst i • T :=
    fun i ↦ instrument_eq_overhead_smul_twisted (M i) (hM i) (β i)
  let T : ι → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun i ↦ (hex i).choose
  have hT : ∀ i, IsTwistedChannel (T i) := fun i ↦ (hex i).choose_spec.1
  have hMi : ∀ i, ∑ k : κ i, β i k • M i k = γ_inst i • T i := fun i ↦ (hex i).choose_spec.2
  obtain ⟨T', hT', hcomb⟩ := one_twisted_channel (fun i ↦ w i * γ_inst i) T hT
  have hγ_nn : ∀ i : ι, 0 ≤ γ_inst i := fun i ↦ by
    obtain ⟨k₀⟩ := ‹∀ i, Nonempty (κ i)› i
    exact (abs_nonneg (β i k₀)).trans (Finset.le_sup' (fun k ↦ |β i k|) (Finset.mem_univ k₀))
  have hΓ_eq : (∑ i : ι, |w i * γ_inst i|) = Γ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hγ_nn i)]
  have hΓ_nn : 0 ≤ Γ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg (w i)) (hγ_nn i)
  obtain ⟨M', α', hM', hT'_eq, hmax⟩ := scaled_twisted_eq_two_outcome_instrument Γ hT'
  refine ⟨M', α', hM', ?_, ?_⟩
  · calc ∑ b : Fin 2, α' b • M' b
        = Γ • T' := hT'_eq.symm
      _ = (∑ i : ι, |w i * γ_inst i|) • T' := by rw [hΓ_eq]
      _ = ∑ i : ι, (w i * γ_inst i) • T i := hcomb
      _ = ∑ i : ι, w i • (∑ k : κ i, β i k • M i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hMi i, smul_smul]
  · rw [hmax, abs_of_nonneg hΓ_nn]

/-- Any single $2$-outcome quantum instrument simulation from `one_quantum_instrument` reproduces
the exact Born-rule expectation value $\mathrm{Tr}\!\left[\left(\sum_i w_i \sum_k \beta_{i,k}
\mathcal{M}_{i,k}(\rho)\right) O\right]$ for every input matrix $\rho$ and observable $O$. -/
theorem one_quantum_instrument_born_expectation {ι : Type*} {κ : ι → Type*} {A B : Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [Fintype B]
    (M : (i : ι) → κ i → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (β : (i : ι) → κ i → ℝ) (w : ι → ℝ)
    (M' : Fin 2 → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (α' : Fin 2 → ℝ)
    (hmap : ∑ b : Fin 2, α' b • M' b = ∑ i : ι, w i • (∑ k : κ i, β i k • M i k))
    (ρ : Matrix A A ℂ) (O : Matrix B B ℂ) :
    ∑ b : Fin 2, (α' b : ℂ) * (M' b ρ * O).trace =
      ∑ i : ι, (w i : ℂ) * ∑ k : κ i, (β i k : ℂ) * (M i k ρ * O).trace := by
  have hρ : (∑ b : Fin 2, α' b • M' b) ρ = (∑ i : ι, w i • (∑ k : κ i, β i k • M i k)) ρ :=
    DFunLike.congr_fun hmap ρ
  have htr : ((∑ b : Fin 2, α' b • M' b) ρ * O).trace =
      ((∑ i : ι, w i • (∑ k : κ i, β i k • M i k)) ρ * O).trace := by
    rw [hρ]
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.add_mul, Finset.sum_mul,
    Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Finset.mul_sum,
    mul_assoc] using htr

/-- Converse embedding: any single-instrument protocol $(M, \alpha)$ embeds trivially as a
`Unit`-indexed multi-instrument protocol with the exact same simulated map and sampling overhead.
-/
theorem single_instrument_to_multi_instrument {κ A B : Type*}
    [Fintype κ] [Nonempty κ] [Fintype A] [Fintype B]
    (M : κ → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hM : QuantumChannel.IsQuantumInstrument M)
    (α : κ → ℝ) :
    let M_multi : Unit → κ → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ := fun _ ↦ M
    let β : Unit → κ → ℝ := fun _ ↦ α
    let w : Unit → ℝ := fun _ ↦ 1
    (∀ i : Unit, QuantumChannel.IsQuantumInstrument (M_multi i)) ∧
    ∑ i : Unit, w i • (∑ k : κ, β i k • M_multi i k) = ∑ k : κ, α k • M k ∧
    (∑ i : Unit, |w i| * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |β i k|)) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |α k|) := by
  refine ⟨fun _ ↦ hM, ?_, ?_⟩
  · simp
  · simp

end SingleInstrumentReduction

/-! ### Section 4: Concrete Intended-Domain Qubit Witnesses (`Fin 2`) -/

section FinTwoWitnesses

/-- Positive and negative qubit separation witness on $M_2(\mathbb{C})$: the signed difference
$X \mapsto E_{00} X E_{00} - E_{11} X E_{11}$ of computational-basis projections is a genuine
twisted channel that is neither completely positive (hence not `IsCPTN`) nor trace-preserving.
-/
theorem exists_nontrivial_twistedChannel_not_isCPTN_fin_two :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsTwistedChannel T ∧
      ¬ QuantumChannel.IsCompletelyPositive T ∧
      ¬ QuantumChannel.IsCPTN T ∧
      ¬ QuantumChannel.IsTracePreserving T := by
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ Matrix.single j j (1 : ℂ)
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := fun j ↦
    { toFun := fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j
      map_add' := fun X Y : Matrix (Fin 2) (Fin 2) ℂ ↦ by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        change (P j * (c • X) : Matrix (Fin 2) (Fin 2) ℂ) * P j =
          c • ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j)
        simp }
  have hPj (j : Fin 2) : (P j)ᴴ = P j := by
    ext a b
    simp [P, Matrix.single_apply, and_comm]
  have hcp (j : Fin 2) : QuantumChannel.IsCompletelyPositive (M j) :=
    QuantumChannel.isCompletelyPositive_of_kraus (fun _ : Unit ↦ P j) fun X ↦ by simp [M, hPj j]
  have htr (j : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ((P j * X : Matrix (Fin 2) (Fin 2) ℂ) * P j).trace = X j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, P, Matrix.single_apply,
      Fin.sum_univ_two]
    fin_cases j <;> simp
  have hinst : QuantumChannel.IsQuantumInstrument M := by
    rw [QuantumChannel.isQuantumInstrument_iff_isTracePreserving]
    refine ⟨hcp, fun X ↦ ?_⟩
    simp only [LinearMap.sum_apply, Matrix.trace_sum, LinearMap.coe_mk, AddHom.coe_mk, M]
    simp_rw [htr]
    rfl
  let s : Fin 2 → ℝ := ![1, -1]
  let T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    ∑ j : Fin 2, s j • M j
  have hT : IsTwistedChannel T := by
    refine ⟨2, s, M, ?_, hinst, rfl⟩
    intro j
    fin_cases j <;> simp [s]
  have hnot_cp : ¬ QuantumChannel.IsCompletelyPositive T := by
    intro hTcp
    have hX_psd : (P 1).PosSemidef := posSemidef_single_self 1
    have hTX_psd : (T (P 1)).PosSemidef := hTcp.posSemidef hX_psd
    have hdiag := hTX_psd.diag_nonneg (i := 1)
    have hval : T (P 1) 1 1 = (-1 : ℂ) := by
      simp [T, s, M, P, Fin.sum_univ_two]
    rw [hval, Complex.nonneg_iff] at hdiag
    norm_num at hdiag
  have hnot_cptn : ¬ QuantumChannel.IsCPTN T := fun h ↦ hnot_cp h.1
  have hnot_tp : ¬ QuantumChannel.IsTracePreserving T := by
    intro hTtp
    have h1 := hTtp (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hval : (T (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
      dsimp only [T]
      rw [Fin.sum_univ_two]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul,
        Complex.real_smul, s, Matrix.cons_val_zero, Matrix.cons_val_one, M, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [htr 0 1, htr 1 1]
      simp
    rw [hval] at h1
    simp [Matrix.trace] at h1
  exact ⟨T, hT, hnot_cp, hnot_cptn, hnot_tp⟩

end FinTwoWitnesses

end Papers.arxiv_2309_09963
