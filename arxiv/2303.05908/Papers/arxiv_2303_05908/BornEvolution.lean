module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.ManyVortexHamiltonian
public import Papers.arxiv_2303_05908.SplittingOperator
public import Papers.arxiv_2303_05908.DecaySchedule
public import Papers.arxiv_2303_05908.CanonicalRingCoords

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Channel Splitting Operators, Interaction Picture, and First-Born Dyson Evolution

Formalization of Section 4 of S. V. Talalov, *"The turbulence development at its initial stage: a
scenario based on the idea of vortices decay"*, `arXiv:2303.05908v3`
(`https://arxiv.org/abs/2303.05908`), verified under standard Lean axioms.

## Main declarations

* `channelSplitSector`, `channelSplitOp`, `channelOpPairing`, `interactionSumPairing`,
  `channelOnIntervalSector`, `channelOnIntervalSector_comp_eq_zero`: channel
  splitting operators $U_{n \to n+1}$, distributional
  time-localized pairing, and temporal-support orthogonality.
* `interactionStepSector`, `interactionStepOp`, `interactionStepOp_sectorIncl`,
  `interactionStepOp_sectorIncl_of_lt`, `continuous_interactionStepSector`: interaction-picture
  operators $V_n = e^{i H_0 t_n / \hbar} :\Omega_1 \Omega_0^{n-1}: e^{-i H_0 t_n / \hbar}$.
* `IsInterleavedPartition`, `exists_isInterleavedPartition`, `firstBornStepFock`,
  `firstBornStepLM`, `firstBornIntervalLM`, `firstBornDysonProduct`, `firstBornStepProduct`,
  `firstBornDysonProduct_eq_firstBornStepProduct`: interleaved partition, first-Born subinterval
  Dyson factors, and independence of $\xi$.
* `evolvedState`, `evolvedState_one`, `evolvedState_support`, `continuous_evolvedState`,
  `evolvedState_erratum_counterexample_one`, `evolvedState_erratum_counterexample_two`: evolved
  state $|\Psi(t)\rangle$, sector support in
  $\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$, continuity in $t_1, \dots, t_N$, and non-vacuous
  counterexamples to the upper sector bound $N$ printed in Section 4.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`),
Section 4 and Fig. 1 (`vortices.eps`, line 482).

## Formalization Notes

- **Upper sector index in Section 4 (`arXiv:2303.05908v3`, `Talalov_2023_revised2.tex`,
  line 473)**: Line 471 proves $|\Psi(t)\rangle \in \boldsymbol{H}_1 \oplus \boldsymbol{H}_2$
  for $N = 1$, and Fig. 1 (`vortices.eps`, line 482) shows $N$ sequential binary decays
  producing $N + 1$ vortices at time $t$; however, line 473 writes
  $|\Psi(t)\rangle \in \boldsymbol{H}_1 \oplus \dots \oplus \boldsymbol{H}_N$ for general $N$.
  Because the product $\prod_{n=N}^1 (1 - i \varepsilon V_n) |\boldsymbol{1}_f\rangle$ carries
  the nonzero $(N+1)$-vortex component $(-i\varepsilon)^N V_N \cdots V_1 |\boldsymbol{1}_f\rangle
  \in \boldsymbol{H}_{N+1}$ (`evolvedState_erratum_counterexample_one`,
  `evolvedState_erratum_counterexample_two`), the sharp sector support is
  $\bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$ (`evolvedState_support`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib PaperLib.SymmetricFock Set Submodule SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

namespace Papers.arxiv_2303_05908

/-! ### 1. Channel Splitting Operators $U_{n \to n+1}$ and Temporal Orthogonality -/

section ChannelOperators

/-- Sector-level channel splitting operator $U_{n \to n+1}$ on `VortexSector m`: equals
`normalOrderedOmegaOneZeroSector S n m` for $1 \le n \le N$ and `0` otherwise. -/
def channelSplitSector (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N n m : ℕ) :
    VortexSector m →L[ℂ] VortexSector (m + 1) :=
  if 1 ≤ n ∧ n ≤ N then normalOrderedOmegaOneZeroSector S n m else 0

/-- Unfolding lemma for `channelSplitSector`. -/
theorem channelSplitSector_def (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N n m : ℕ) :
    channelSplitSector S N n m =
      if 1 ≤ n ∧ n ≤ N then normalOrderedOmegaOneZeroSector S n m else 0 := by rfl

/-- Evaluation of `channelSplitSector` for $1 \le n \le N$. -/
@[simp] theorem channelSplitSector_of_mem (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (m : ℕ) :
    channelSplitSector S N n m = normalOrderedOmegaOneZeroSector S n m := by
  rw [channelSplitSector_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn1, hnN⟩ h]

/-- Vanishing of `channelSplitSector` for $n = 0$. -/
@[simp] theorem channelSplitSector_zero (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N m : ℕ) : channelSplitSector S N 0 m = 0 := by
  rw [channelSplitSector_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Vanishing of `channelSplitSector` for $n > N$. -/
@[simp] theorem channelSplitSector_of_gt (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn : N < n) (m : ℕ) : channelSplitSector S N n m = 0 := by
  rw [channelSplitSector_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Vanishing of `channelSplitSector` on sectors $m < n$. -/
theorem channelSplitSector_eq_zero_of_lt (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) {n m : ℕ} (hm : m < n) : channelSplitSector S N n m = 0 := by
  rw [channelSplitSector_def]
  split_ifs with h
  · exact normalOrderedOmegaOneZeroSector_eq_zero_of_lt S hm
  · rfl

/-- Full Fock-space channel splitting operator $U_{n \to n+1}$: acts as
`normalOrderedOmegaOneZeroOp S n` for $1 \le n \le N$ and `0` otherwise. -/
def channelSplitOp (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N n : ℕ) :
    VortexFockSpace →ₗ.[ℂ] VortexFockSpace :=
  if 1 ≤ n ∧ n ≤ N then normalOrderedOmegaOneZeroOp S n else 0

/-- Unfolding lemma for `channelSplitOp`. -/
theorem channelSplitOp_def (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N n : ℕ) :
    channelSplitOp S N n =
      if 1 ≤ n ∧ n ≤ N then normalOrderedOmegaOneZeroOp S n else 0 := by rfl

/-- Evaluation of `channelSplitOp` for $1 \le n \le N$. -/
@[simp] theorem channelSplitOp_of_mem (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    channelSplitOp S N n = normalOrderedOmegaOneZeroOp S n := by
  rw [channelSplitOp_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn1, hnN⟩ h]

/-- Vanishing of `channelSplitOp` for $n > N$. -/
@[simp] theorem channelSplitOp_of_gt (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn : N < n) : channelSplitOp S N n = 0 := by
  rw [channelSplitOp_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Vanishing of `channelSplitOp` for $n = 0$. -/
@[simp] theorem channelSplitOp_zero (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) :
    channelSplitOp S N 0 = 0 := by
  rw [channelSplitOp_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Every finite-particle vector lies in `(channelSplitOp S N n).domain`. -/
theorem finiteParticleSubmodule_le_channelSplitOp_domain
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N n : ℕ) :
    FiniteParticleSubmodule SingleVortexHilbert ≤ (channelSplitOp S N n).domain := by
  rw [channelSplitOp_def]
  split_ifs
  · exact finiteParticleSubmodule_le_normalOrderedOmegaOneZeroOp_domain S n
  · simp

/-- Every single-sector vector lies in `(channelSplitOp S N n).domain`. -/
theorem sectorIncl_mem_channelSplitOp_domain (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N n m : ℕ) (ψ : VortexSector m) :
    sectorIncl m ψ ∈ (channelSplitOp S N n).domain :=
  finiteParticleSubmodule_le_channelSplitOp_domain S N n
    (sectorIncl_mem_finiteParticleSubmodule m ψ)

/-- Action of `channelSplitOp S N n` on an embedded sector vector `sectorIncl m ψ`. -/
@[simp] theorem channelSplitOp_sectorIncl (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N n m : ℕ) (ψ : VortexSector m) :
    channelSplitOp S N n ⟨sectorIncl m ψ, sectorIncl_mem_channelSplitOp_domain S N n m ψ⟩ =
      sectorIncl (m + 1) (channelSplitSector S N n m ψ) := by
  by_cases h : 1 ≤ n ∧ n ≤ N
  · have heq := channelSplitOp_of_mem S h.1 h.2
    rw [linearPMap_congr_apply heq _ (sectorIncl_mem_normalOrderedOmegaOneZeroOp_domain S n m ψ),
      normalOrderedOmegaOneZeroOp_sectorIncl, channelSplitSector_of_mem S h.1 h.2]
  · have heq : channelSplitOp S N n = 0 := by
      simp only [channelSplitOp_def, h, ite_false]
    have hsec : channelSplitSector S N n m = 0 := by
      simp only [channelSplitSector_def, h, ite_false]
    have hz := (linearPMap_congr_apply heq
      (sectorIncl_mem_channelSplitOp_domain S N n m ψ) Submodule.mem_top).trans
      (LinearPMap.zero_apply _)
    simp [hz, hsec]

/-- Vanishing of `channelSplitOp` on `sectorIncl m ψ` whenever $m < n$. -/
theorem channelSplitOp_sectorIncl_of_lt (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) {n m : ℕ} (hm : m < n) (ψ : VortexSector m) :
    channelSplitOp S N n ⟨sectorIncl m ψ, sectorIncl_mem_channelSplitOp_domain S N n m ψ⟩ = 0 := by
  rw [channelSplitOp_sectorIncl, channelSplitSector_eq_zero_of_lt S N hm, zero_apply, map_zero]

/-- Distributional evaluation (test-function pairing) of the channel operator
$U_{n \to n+1}(\tau) = \hbar \delta(\tau - t_n) :\Omega_1 \Omega_0^{n-1}:$ against $\varphi$:
for $1 \le n \le N$, produces $\hbar \, \varphi(t_n) \cdot \mathrm{channelSplitSector}$, and `0`
for $n = 0$ or $n > N$. -/
def channelOpPairing (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (n m : ℕ) (φ : ℝ → ℂ) : VortexSector m →L[ℂ] VortexSector (m + 1) :=
  if h : 1 ≤ n ∧ n ≤ N then
    ((ℏ : ℂ) * φ (ts ⟨n - 1, by omega⟩)) • channelSplitSector S N n m
  else 0

/-- Unfolding lemma for `channelOpPairing`. -/
theorem channelOpPairing_def (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (n m : ℕ) (φ : ℝ → ℂ) :
    channelOpPairing ℏ S N ts n m φ =
      if h : 1 ≤ n ∧ n ≤ N then
        ((ℏ : ℂ) * φ (ts ⟨n - 1, by omega⟩)) • channelSplitSector S N n m
      else 0 := by rfl

/-- Evaluation of `channelOpPairing` for $1 \le n \le N$. -/
@[simp] theorem channelOpPairing_of_mem (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (ts : Fin N → ℝ) (m : ℕ) (φ : ℝ → ℂ) :
    channelOpPairing ℏ S N ts n m φ =
      ((ℏ : ℂ) * φ (ts ⟨n - 1, by omega⟩)) • normalOrderedOmegaOneZeroSector S n m := by
  rw [channelOpPairing_def]
  split_ifs with h
  · rw [channelSplitSector_of_mem S hn1 hnN m]
  · exact absurd ⟨hn1, hnN⟩ h

/-- Vanishing of `channelOpPairing` for $n > N$. -/
@[simp] theorem channelOpPairing_of_gt (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n : ℕ} (hn : N < n) (ts : Fin N → ℝ) (m : ℕ) (φ : ℝ → ℂ) :
    channelOpPairing ℏ S N ts n m φ = 0 := by
  rw [channelOpPairing_def]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- Total interaction Hamiltonian pairing
$\langle U, \varphi \rangle = \sum_{n=1}^\infty \langle U_{n\to n+1}, \varphi \rangle
= \sum_{n=1}^N \hbar\,\varphi(t_n) :\Omega_1 \Omega_0^{n-1}:$ on `VortexSector m`. -/
def interactionSumPairing (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (m : ℕ) (φ : ℝ → ℂ) : VortexSector m →L[ℂ] VortexSector (m + 1) :=
  ∑ n : Fin N, channelOpPairing ℏ S N ts (n.1 + 1) m φ

/-- Unfolding lemma for `interactionSumPairing`. -/
theorem interactionSumPairing_def (ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (m : ℕ) (φ : ℝ → ℂ) :
    interactionSumPairing ℏ S N ts m φ =
      ∑ n : Fin N, channelOpPairing ℏ S N ts (n.1 + 1) m φ := by rfl

/-- Reduction of the formal infinite channel sum $\sum_{n=1}^M \langle U_{n\to n+1}, \varphi\rangle$
to `interactionSumPairing` for every truncation $M \ge N$ (Eq. (17)). -/
theorem sum_channelOpPairing_eq_interactionSumPairing (ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ) (m : ℕ) (φ : ℝ → ℂ)
    {M : ℕ} (hNM : N ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, channelOpPairing ℏ S N ts n m φ) =
      interactionSumPairing ℏ S N ts m φ := by
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hzero : (∑ n ∈ Finset.Icc (N + 1) M, channelOpPairing ℏ S N ts n m φ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦
      channelOpPairing_of_gt ℏ S (by simp only [Finset.mem_Icc] at hn; omega) ts m φ
  rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, interactionSumPairing_def]
  refine Finset.sum_bij (fun (n : ℕ) hn ↦ ⟨n - 1, by simp only [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun n₁ hn₁ n₂ hn₂ h ↦ by
      simp only [Finset.mem_Icc] at hn₁ hn₂
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun k _ ↦ ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun n hn ↦ by
      simp only [Finset.mem_Icc] at hn
      rw [show n - 1 + 1 = n by omega])

/-- Channel operator restricted to a measurable time window $I \subseteq \mathbb{R}$,
implementing $\mathbf{1}_I(t_n) \cdot \mathrm{channelSplitSector}$ for $1 \le n \le N$. -/
def channelOnIntervalSector (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (I : Set ℝ) (n m : ℕ) : VortexSector m →L[ℂ] VortexSector (m + 1) :=
  if h : 1 ≤ n ∧ n ≤ N then
    @ite _ (ts ⟨n - 1, by omega⟩ ∈ I) (Classical.propDecidable _)
      (channelSplitSector S N n m) 0
  else 0

/-- Unfolding lemma for `channelOnIntervalSector`. -/
theorem channelOnIntervalSector_def (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ)
    (ts : Fin N → ℝ) (I : Set ℝ) (n m : ℕ) :
    channelOnIntervalSector S N ts I n m =
      if h : 1 ≤ n ∧ n ≤ N then
        @ite _ (ts ⟨n - 1, by omega⟩ ∈ I) (Classical.propDecidable _)
          (channelSplitSector S N n m) 0
      else 0 := by rfl

/-- Evaluation of `channelOnIntervalSector` when $1 \le n \le N$ and $t_n \in I$. -/
theorem channelOnIntervalSector_of_mem (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {N : ℕ}
    (ts : Fin N → ℝ) (I : Set ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (ht : ts ⟨n - 1, by omega⟩ ∈ I) (m : ℕ) :
    channelOnIntervalSector S N ts I n m = channelSplitSector S N n m := by
  rw [channelOnIntervalSector_def, dite_eq_left ⟨hn1, hnN⟩, ite_eq_left ht]

/-- Vanishing of `channelOnIntervalSector` when $n = 0$ or $n > N$. -/
theorem channelOnIntervalSector_of_not_range (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N : ℕ} (ts : Fin N → ℝ) (I : Set ℝ) {n : ℕ} (hn : ¬ (1 ≤ n ∧ n ≤ N)) (m : ℕ) :
    channelOnIntervalSector S N ts I n m = 0 := by
  rw [channelOnIntervalSector_def, dite_eq_right hn]

/-- Vanishing of `channelOnIntervalSector` when $1 \le n \le N$ and $t_n \notin I$. -/
theorem channelOnIntervalSector_of_notMem (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {N : ℕ}
    (ts : Fin N → ℝ) (I : Set ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (ht : ts ⟨n - 1, by omega⟩ ∉ I) (m : ℕ) :
    channelOnIntervalSector S N ts I n m = 0 := by
  rw [channelOnIntervalSector_def, dite_eq_left ⟨hn1, hnN⟩, ite_eq_right ht]

/-- Temporal-support orthogonality on test functions: if $t_n \neq t_m$ (as in any strictly
increasing schedule) and $\varphi$ vanishes at $t_m$, then `channelOpPairing` for channel $m$
vanishes; more generally, if $\varphi$ vanishes outside $I$ and $\psi$ vanishes outside $J$ with
$t_n \notin J$ or $t_m \notin I$, the product of their pairings vanishes identically. -/
theorem channelOpPairing_comp_eq_zero_of_disjoint_support (ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {N n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁ ∧ n₁ ≤ N) (hn₂ : 1 ≤ n₂ ∧ n₂ ≤ N) (ts : Fin N → ℝ)
    (hne_t : ts ⟨n₁ - 1, by omega⟩ ≠ ts ⟨n₂ - 1, by omega⟩) (τ : ℝ) (k : ℕ) :
    (τ ≠ ts ⟨n₁ - 1, by omega⟩ →
      channelOpPairing ℏ S N ts n₁ (k + 1) (fun s ↦ if s = τ then 1 else 0) = 0) ∧
    (τ ≠ ts ⟨n₂ - 1, by omega⟩ →
      channelOpPairing ℏ S N ts n₂ k (fun s ↦ if s = τ then 1 else 0) = 0) ∧
    (channelOpPairing ℏ S N ts n₁ (k + 1) (fun s ↦ if s = τ then 1 else 0)) ∘L
      (channelOpPairing ℏ S N ts n₂ k (fun s ↦ if s = τ then 1 else 0)) = 0 := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, ?_⟩
  · rw [channelOpPairing_of_mem ℏ S hn₁.1 hn₁.2 ts (k + 1)]
    simp only [ite_eq_right h1.symm, mul_zero, zero_smul]
  · rw [channelOpPairing_of_mem ℏ S hn₂.1 hn₂.2 ts k]
    simp only [ite_eq_right h2.symm, mul_zero, zero_smul]
  · by_cases hτ : τ = ts ⟨n₁ - 1, by omega⟩
    · have h2 : τ ≠ ts ⟨n₂ - 1, by omega⟩ := hτ ▸ hne_t
      rw [channelOpPairing_of_mem ℏ S hn₂.1 hn₂.2 ts k]
      simp only [ite_eq_right h2.symm, mul_zero, zero_smul, ContinuousLinearMap.comp_zero]
    · rw [channelOpPairing_of_mem ℏ S hn₁.1 hn₁.2 ts (k + 1)]
      simp only [ite_eq_right (Ne.symm hτ), mul_zero, zero_smul, ContinuousLinearMap.zero_comp]

/-- Interval-support orthogonality: on any set $I$ containing at most one of $t_n, t_m$ (for
example, any subinterval $(\xi_{n-1}, \xi_n)$ of an interleaved partition),
`channelOnIntervalSector S N ts I n₁ (k + 1) ∘L channelOnIntervalSector S N ts I n₂ k = 0` for
$n_1 \neq n_2$. -/
theorem channelOnIntervalSector_comp_eq_zero (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    {N n₁ n₂ : ℕ} (ts : Fin N → ℝ) (I : Set ℝ)
    (huniq : ∀ (h1 : 1 ≤ n₁ ∧ n₁ ≤ N) (h2 : 1 ≤ n₂ ∧ n₂ ≤ N),
      ¬ (ts ⟨n₁ - 1, by omega⟩ ∈ I ∧ ts ⟨n₂ - 1, by omega⟩ ∈ I)) (k : ℕ) :
    channelOnIntervalSector S N ts I n₁ (k + 1) ∘L
      channelOnIntervalSector S N ts I n₂ k = 0 := by
  by_cases h1 : 1 ≤ n₁ ∧ n₁ ≤ N
  · by_cases h2 : 1 ≤ n₂ ∧ n₂ ≤ N
    · by_cases ht1 : ts ⟨n₁ - 1, by omega⟩ ∈ I
      · have ht2 : ts ⟨n₂ - 1, by omega⟩ ∉ I := fun ht2 ↦ huniq h1 h2 ⟨ht1, ht2⟩
        have h0 := channelOnIntervalSector_of_notMem S ts I h2.1 h2.2 ht2 k
        simp only [h0, ContinuousLinearMap.comp_zero]
      · have h0 := channelOnIntervalSector_of_notMem S ts I h1.1 h1.2 ht1 (k + 1)
        simp only [h0, ContinuousLinearMap.zero_comp]
    · have h0 := channelOnIntervalSector_of_not_range S ts I h2 k
      simp only [h0, ContinuousLinearMap.comp_zero]
  · have h0 := channelOnIntervalSector_of_not_range S ts I h1 (k + 1)
    simp only [h0, ContinuousLinearMap.zero_comp]

end ChannelOperators

/-! ### 2. Interaction-Picture Operators $V_n$ -/

section InteractionOperators

/-- Sector-level free unitary propagator $e^{-i \tau \hat{H}_0 / \hbar}$ acting on
`VortexSector m`. -/
def sectorFreePropagator (μ₀ β₂ t₀ ℏ τ : ℝ) (m : ℕ) :
    VortexSector m ≃ₗᵢ[ℂ] VortexSector m :=
  SymmetricFock.symEquiv m
    (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
      (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ))

/-- Unfolding lemma for `sectorFreePropagator`. -/
theorem sectorFreePropagator_def (μ₀ β₂ t₀ ℏ τ : ℝ) (m : ℕ) :
    sectorFreePropagator μ₀ β₂ t₀ ℏ τ m =
      SymmetricFock.symEquiv m
        (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
          (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-τ / ℏ)) := by rfl

/-- Sector-level interaction-picture operator
$V_n = e^{i \hat{H}_0 t_n / \hbar} :\Omega_1 \Omega_0^{n-1}: e^{-i \hat{H}_0 t_n / \hbar}$
mapping `VortexSector m →L[ℂ] VortexSector (m + 1)`. -/
def interactionStepSector (μ₀ β₂ t₀ ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (t_n : ℝ) (n m : ℕ) : VortexSector m →L[ℂ] VortexSector (m + 1) :=
  (sectorFreePropagator μ₀ β₂ t₀ ℏ (-t_n) (m + 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    normalOrderedOmegaOneZeroSector S n m ∘L
    (sectorFreePropagator μ₀ β₂ t₀ ℏ t_n m).toContinuousLinearEquiv.toContinuousLinearMap

/-- Unfolding lemma for `interactionStepSector`. -/
theorem interactionStepSector_def (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n m : ℕ) :
    interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m =
      (SymmetricFock.symEquiv (m + 1)
        (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
          (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-(-t_n) / ℏ))
        ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        normalOrderedOmegaOneZeroSector S n m ∘L
        (SymmetricFock.symEquiv m
          (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
            (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-t_n / ℏ))
          ).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Vanishing of `interactionStepSector` on sectors $m < n$. -/
theorem interactionStepSector_eq_zero_of_lt (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) {n m : ℕ} (hm : m < n) :
    interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m = 0 := by
  rw [interactionStepSector, normalOrderedOmegaOneZeroSector_eq_zero_of_lt S hm,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- At $n = 1$ and $m = 1$ on `symPow 1 f`, `interactionStepSector` acts as
$e^{i t_1 \hat{H}_0/\hbar} S(e^{-i t_1 \hat{H}_1/\hbar} f)$. -/
theorem interactionStepSector_one_symPow (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t₁ : ℝ) (f : SingleVortexHilbert) :
    interactionStepSector μ₀ β₂ t₀ ℏ S t₁ 1 1 (symPow 1 f) =
      sectorFreePropagator μ₀ β₂ t₀ ℏ (-t₁) 2
        (S (SymmetricFock.pvmUnitaryEquiv (singleVortexHamiltonian μ₀ β₂ t₀ ℏ)
          (isSelfAdjoint_singleVortexHamiltonian μ₀ β₂ t₀ ℏ) (-t₁ / ℏ) f)) := by
  rw [interactionStepSector]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, sectorFreePropagator_def, symEquiv_symPow,
    normalOrderedOmegaOneZeroSector_one_eq, omegaOneSector_one_symPow]

/-- Unbounded interaction-picture operator
$V_n = e^{i \hat{H}_0 t_n / \hbar} :\Omega_1 \Omega_0^{n-1}: e^{-i \hat{H}_0 t_n / \hbar}$
on `VortexFockSpace` (Eq. (21)). -/
def interactionStepOp (μ₀ β₂ t₀ ℏ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (t_n : ℝ) (n : ℕ) : VortexFockSpace →ₗ.[ℂ] VortexFockSpace :=
  let U := (freePropagator μ₀ β₂ t₀ ℏ t_n).toLinearMap
  let D := (normalOrderedOmegaOneZeroOp S n).domain.comap U
  { domain := D
    toFun := (freePropagator μ₀ β₂ t₀ ℏ (-t_n)).toLinearMap.comp
      ((normalOrderedOmegaOneZeroOp S n).toFun.comp
        ((U.domRestrict D).codRestrict (normalOrderedOmegaOneZeroOp S n).domain fun Ψ ↦ Ψ.2)) }

/-- Characterization of `(interactionStepOp ...).domain`. -/
theorem mem_interactionStepOp_domain_iff (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ) (Ψ : VortexFockSpace) :
    Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain ↔
      freePropagator μ₀ β₂ t₀ ℏ t_n Ψ ∈ (normalOrderedOmegaOneZeroOp S n).domain := Iff.rfl

/-- Direct evaluation of `interactionStepOp` on its domain. -/
theorem interactionStepOp_apply (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ)
    {Ψ : VortexFockSpace} (hΨ : Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Ψ, hΨ⟩ =
      freePropagator μ₀ β₂ t₀ ℏ (-t_n)
        (normalOrderedOmegaOneZeroOp S n
          ⟨freePropagator μ₀ β₂ t₀ ℏ t_n Ψ,
            (mem_interactionStepOp_domain_iff μ₀ β₂ t₀ ℏ S t_n n Ψ).mp hΨ⟩) := by rfl

private lemma freePropagator_mem_finiteParticleSubmodule (μ₀ β₂ t₀ ℏ τ : ℝ)
    {Ψ : VortexFockSpace} (hΨ : Ψ ∈ FiniteParticleSubmodule SingleVortexHilbert) :
    freePropagator μ₀ β₂ t₀ ℏ τ Ψ ∈ FiniteParticleSubmodule SingleVortexHilbert := by
  rw [mem_finiteParticleSubmodule_iff] at hΨ ⊢
  refine hΨ.subset fun m hm ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hm ⊢
  intro hm0
  apply hm
  rw [freePropagator_def, secondQuantUnitary_apply, hm0, map_zero]

/-- `FiniteParticleSubmodule` is contained in `(interactionStepOp ...).domain`. -/
theorem finiteParticleSubmodule_le_interactionStepOp_domain (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ) :
    FiniteParticleSubmodule SingleVortexHilbert ≤
      (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain := by
  intro Ψ hΨ
  rw [mem_interactionStepOp_domain_iff]
  exact finiteParticleSubmodule_le_normalOrderedOmegaOneZeroOp_domain S n
    (freePropagator_mem_finiteParticleSubmodule μ₀ β₂ t₀ ℏ t_n hΨ)

/-- Every sector vector `sectorIncl m ψ` lies in `(interactionStepOp ...).domain`. -/
theorem sectorIncl_mem_interactionStepOp_domain (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n m : ℕ) (ψ : VortexSector m) :
    sectorIncl m ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain :=
  finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n
    (sectorIncl_mem_finiteParticleSubmodule m ψ)

/-- Exact sector-shifting action of `interactionStepOp`:
$V_n (\mathrm{sectorIncl}\,m\,\psi) =
\mathrm{sectorIncl}\,(m + 1)\,(\mathrm{interactionStepSector}\,t_n\,n\,m\,\psi)$. -/
@[simp] theorem interactionStepOp_sectorIncl (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n m : ℕ) (ψ : VortexSector m) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n
        ⟨sectorIncl m ψ, sectorIncl_mem_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n m ψ⟩ =
      sectorIncl (m + 1) (interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m ψ) := by
  rw [interactionStepOp_apply]
  have h1 := freePropagator_sectorIncl μ₀ β₂ t₀ ℏ t_n m ψ
  have hdom1 : sectorIncl m (sectorFreePropagator μ₀ β₂ t₀ ℏ t_n m ψ) ∈
      (normalOrderedOmegaOneZeroOp S n).domain :=
    sectorIncl_mem_normalOrderedOmegaOneZeroOp_domain S n m _
  have hsub : (⟨freePropagator μ₀ β₂ t₀ ℏ t_n (sectorIncl m ψ),
      (mem_interactionStepOp_domain_iff μ₀ β₂ t₀ ℏ S t_n n (sectorIncl m ψ)).mp
        (sectorIncl_mem_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n m ψ)⟩ :
      (normalOrderedOmegaOneZeroOp S n).domain) =
      ⟨sectorIncl m (sectorFreePropagator μ₀ β₂ t₀ ℏ t_n m ψ), hdom1⟩ :=
    Subtype.ext h1
  rw [hsub, normalOrderedOmegaOneZeroOp_sectorIncl, freePropagator_sectorIncl]
  rfl

/-- Vanishing of $V_n |\Psi_m\rangle = 0$ on `VortexFockSpace` for $m < n$. -/
theorem interactionStepOp_sectorIncl_of_lt (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) {n m : ℕ} (hm : m < n)
    (ψ : VortexSector m) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n
        ⟨sectorIncl m ψ, sectorIncl_mem_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n m ψ⟩ = 0 := by
  rw [interactionStepOp_sectorIncl, interactionStepSector_eq_zero_of_lt μ₀ β₂ t₀ ℏ S t_n hm,
    zero_apply, map_zero]

/-- Strong continuity of `sectorFreePropagator μ₀ β₂ t₀ ℏ · m` in `(τ, ψ)`. -/
private lemma continuous_sectorIncl_freePropagator (μ₀ β₂ t₀ ℏ : ℝ) (m : ℕ) :
    Continuous (fun p : ℝ × VortexSector m ↦
      sectorFreePropagator μ₀ β₂ t₀ ℏ p.1 m p.2) := by
  have hcomp : (fun p : ℝ × VortexSector m ↦ sectorFreePropagator μ₀ β₂ t₀ ℏ p.1 m p.2) =
      fun p : ℝ × VortexSector m ↦
        (freePropagator μ₀ β₂ t₀ ℏ p.1 (sectorIncl m p.2)) m := by
    funext ⟨τ, ψ⟩
    rw [freePropagator_sectorIncl, sectorIncl_apply_same]; rfl
  rw [hcomp]
  have heval : Continuous (fun Ψ : VortexFockSpace ↦ Ψ m) :=
    (lp.evalCLM ℂ (fun n ↦ VortexSector n) 2 m).continuous
  exact heval.comp ((continuous_freePropagator_uncurry μ₀ β₂ t₀ ℏ).comp
    (continuous_fst.prodMk ((sectorIncl m).continuous.comp continuous_snd)))

/-- Joint continuity of `(t_n, ψ) ↦ interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m ψ` on
`ℝ × VortexSector m`. -/
theorem continuous_interactionStepSector (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n m : ℕ) :
    Continuous (fun p : ℝ × VortexSector m ↦
      interactionStepSector μ₀ β₂ t₀ ℏ S p.1 n m p.2) := by
  have h1 := continuous_sectorIncl_freePropagator μ₀ β₂ t₀ ℏ m
  have h2 := (normalOrderedOmegaOneZeroSector S n m).continuous.comp h1
  have h3 := (continuous_sectorIncl_freePropagator μ₀ β₂ t₀ ℏ (m + 1)).comp
    ((continuous_neg.comp continuous_fst).prodMk h2)
  exact h3

end InteractionOperators

/-! ### 3. Interleaved Partition, First-Born Subinterval Operators, and Dyson Factorization -/

section DysonFactorization

/-- Interleaved partition predicate (Eq. (23)): `ξ : Fin (N - 1) → ℝ` satisfies
$0 < t_1 < \xi_1 < t_2 < \dots < \xi_{N-1} < t_N < t$, where `ts k` corresponds to $t_{k+1}$. -/
def IsInterleavedPartition (_t : ℝ) (N : ℕ) (ts : Fin N → ℝ) (ξ : Fin (N - 1) → ℝ) : Prop :=
  (∀ i : Fin (N - 1), ts ⟨i.1, by omega⟩ < ξ i ∧ ξ i < ts ⟨i.1 + 1, by omega⟩)

/-- Unfolding lemma for `IsInterleavedPartition`. -/
theorem isInterleavedPartition_def (t : ℝ) (N : ℕ) (ts : Fin N → ℝ) (ξ : Fin (N - 1) → ℝ) :
    IsInterleavedPartition t N ts ξ ↔
      ∀ i : Fin (N - 1), ts ⟨i.1, by omega⟩ < ξ i ∧ ξ i < ts ⟨i.1 + 1, by omega⟩ := by rfl

/-- Existence of an interleaved partition $\xi_1, \dots, \xi_{N-1}$ for any ordered decay
schedule $0 < t_1 < \dots < t_N < t$. -/
theorem exists_isInterleavedPartition {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (hts : IsOrderedDecaySchedule t N ts) :
    ∃ ξ : Fin (N - 1) → ℝ, IsInterleavedPartition t N ts ξ := by
  refine ⟨fun i ↦ (ts ⟨i.1, by omega⟩ + ts ⟨i.1 + 1, by omega⟩) / 2, fun i ↦ ?_⟩
  have hlt : ts ⟨i.1, by omega⟩ < ts ⟨i.1 + 1, by omega⟩ :=
    hts.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  exact ⟨by linarith, by linarith⟩

/-- Boundary endpoints of the $N$ subintervals induced by an interleaved partition `ξ`:
$a_0 = 0$, $a_k = \xi_{k-1}$ ($1 \le k \le N-1$), and $a_N = t$. -/
def partitionEndpoint (t : ℝ) (N : ℕ) (ξ : Fin (N - 1) → ℝ) (k : ℕ) : ℝ :=
  if h0 : k = 0 then 0 else if hN : k < N then ξ ⟨k - 1, by omega⟩ else t

/-- Unfolding lemma for `partitionEndpoint`. -/
theorem partitionEndpoint_def (t : ℝ) (N : ℕ) (ξ : Fin (N - 1) → ℝ) (k : ℕ) :
    partitionEndpoint t N ξ k =
      if h0 : k = 0 then 0 else if hN : k < N then ξ ⟨k - 1, by omega⟩ else t := by rfl

/-- Uniqueness of the decay instant $t_k$ inside $(a_{k-1}, a_k)$ for any ordered decay schedule
and interleaved partition: $t_j \in (a_{k-1}, a_k) \iff j = k - 1$ (i.e., $j + 1 = k$). -/
theorem mem_partitionInterval_iff {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (hts : IsOrderedDecaySchedule t N ts) {ξ : Fin (N - 1) → ℝ}
    (hξ : IsInterleavedPartition t N ts ξ) (j k : Fin N) :
    (partitionEndpoint t N ξ k.1 < ts j ∧ ts j < partitionEndpoint t N ξ (k.1 + 1)) ↔ j = k := by
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have hk0 : k.1 ≠ 0 := by omega
      have hjk1 : j.1 ≤ k.1 - 1 := Nat.le_sub_one_of_lt (Fin.mk_lt_mk.mp hjk)
      have hj_le : ts j ≤ ts ⟨k.1 - 1, by omega⟩ :=
        hts.strictMono.monotone (Fin.mk_le_mk.mpr hjk1)
      have hxi : ts ⟨k.1 - 1, by omega⟩ < ξ ⟨k.1 - 1, by omega⟩ :=
        (hξ ⟨k.1 - 1, by omega⟩).1
      rw [partitionEndpoint_def, dite_eq_right hk0, dite_eq_left k.isLt] at hlo
      linarith
    · rfl
    · have hkN : k.1 + 1 < N := by omega
      have hk1j : k.1 + 1 ≤ j.1 := Fin.mk_lt_mk.mp hjk
      have hj_ge : ts ⟨k.1 + 1, hkN⟩ ≤ ts j :=
        hts.strictMono.monotone (Fin.mk_le_mk.mpr hk1j)
      have hxi : ξ ⟨k.1, by omega⟩ < ts ⟨k.1 + 1, hkN⟩ :=
        (hξ ⟨k.1, by omega⟩).2
      rw [partitionEndpoint_def, dite_eq_right (Nat.succ_ne_zero k.1), dite_eq_left hkN] at hhi
      simp only [Nat.add_sub_cancel] at hhi
      linarith
  · rintro rfl
    constructor
    · by_cases hj0 : j.1 = 0
      · rw [partitionEndpoint_def, dite_eq_left hj0]; exact hts.pos j
      · rw [partitionEndpoint_def, dite_eq_right hj0, dite_eq_left j.isLt]
        exact lt_of_lt_of_eq (hξ ⟨j.1 - 1, by omega⟩).2 (congrArg ts (Fin.ext (by dsimp; omega)))
    · by_cases hjN : j.1 + 1 < N
      · rw [partitionEndpoint_def, dite_eq_right (Nat.succ_ne_zero j.1), dite_eq_left hjN]
        simp only [Nat.add_sub_cancel]
        exact (hξ ⟨j.1, by omega⟩).1
      · rw [partitionEndpoint_def, dite_eq_right (Nat.succ_ne_zero j.1), dite_eq_right hjN]
        exact hts.lt j

private lemma interactionStepOp_coe_add (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ)
    (Ψ Φ : VortexFockSpace) (hΨ : Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain)
    (hΦ : Φ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain)
    (hsum : Ψ + Φ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Ψ + Φ, hsum⟩ =
      interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Ψ, hΨ⟩ +
      interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Φ, hΦ⟩ :=
  (congrArg (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n)
    (Subtype.ext rfl : (⟨Ψ + Φ, hsum⟩ : (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) =
      ⟨Ψ, hΨ⟩ + ⟨Φ, hΦ⟩)).trans
    ((interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).map_add ⟨Ψ, hΨ⟩ ⟨Φ, hΦ⟩)

private lemma interactionStepOp_coe_smul (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ)
    (c : ℂ) (Ψ : VortexFockSpace) (hΨ : Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain)
    (hsm : c • Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨c • Ψ, hsm⟩ =
      c • interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Ψ, hΨ⟩ :=
  (congrArg (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n)
    (Subtype.ext rfl : (⟨c • Ψ, hsm⟩ : (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) =
      c • ⟨Ψ, hΨ⟩)).trans
    ((interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).map_smul c ⟨Ψ, hΨ⟩)

/-- Fock-space first-Born elementary step $1 - i \varepsilon V_n$ acting on `VortexFockSpace`
restricted to `FiniteParticleSubmodule` (or sector-by-sector). On sector `m`, it equals
`sectorIncl m ψ - (I * ε) • sectorIncl (m + 1) (interactionStepSector ... t_n n m ψ)`. -/
def firstBornStepFock (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (t_n : ℝ) (n : ℕ) (Ψ : FiniteParticleSubmodule SingleVortexHilbert) :
    FiniteParticleSubmodule SingleVortexHilbert :=
  let hdom := finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n Ψ.2
  ⟨(Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) •
      interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨(Ψ : VortexFockSpace), hdom⟩, by
    refine Submodule.sub_mem _ Ψ.2 (Submodule.smul_mem _ _ ?_)
    rw [interactionStepOp_apply]
    exact freePropagator_mem_finiteParticleSubmodule μ₀ β₂ t₀ ℏ (-t_n)
      (normalOrderedOmegaOneZeroOp_mem_finiteParticleSubmodule S n
        (freePropagator_mem_finiteParticleSubmodule μ₀ β₂ t₀ ℏ t_n Ψ.2))⟩

/-- Unfolding lemma for `firstBornStepFock` coerced to `VortexFockSpace`. -/
theorem coe_firstBornStepFock (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ)
    (Ψ : FiniteParticleSubmodule SingleVortexHilbert) :
    (firstBornStepFock μ₀ β₂ t₀ ℏ ε S t_n n Ψ : VortexFockSpace) =
      (Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) •
        interactionStepOp μ₀ β₂ t₀ ℏ S t_n n
          ⟨(Ψ : VortexFockSpace),
            finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n Ψ.2⟩ := by rfl

/-- Linearity of `firstBornStepFock` on `FiniteParticleSubmodule`. -/
def firstBornStepLM (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (t_n : ℝ) (n : ℕ) :
    FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
      FiniteParticleSubmodule SingleVortexHilbert where
  toFun := firstBornStepFock μ₀ β₂ t₀ ℏ ε S t_n n
  map_add' Ψ Φ := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, coe_firstBornStepFock]
    have hadd := interactionStepOp_coe_add μ₀ β₂ t₀ ℏ S t_n n (Ψ : VortexFockSpace)
      (Φ : VortexFockSpace)
      (finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n Ψ.2)
      (finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n Φ.2)
      (finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n
        (Submodule.add_mem _ Ψ.2 Φ.2))
    simp only [hadd, smul_add]
    abel
  map_smul' c Ψ := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, coe_firstBornStepFock, RingHom.id_apply]
    have hsm := interactionStepOp_coe_smul μ₀ β₂ t₀ ℏ S t_n n c (Ψ : VortexFockSpace)
      (finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n Ψ.2)
      (finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S t_n n
        (Submodule.smul_mem _ c Ψ.2))
    simp only [hsm, smul_sub, smul_comm c (Complex.I * (ε : ℂ))]

/-- Action of `firstBornStepLM` on a sector vector `sectorIncl m ψ`. -/
@[simp] theorem coe_firstBornStepLM_sectorIncl (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n m : ℕ) (ψ : VortexSector m) :
    (firstBornStepLM μ₀ β₂ t₀ ℏ ε S t_n n
      ⟨sectorIncl m ψ, sectorIncl_mem_finiteParticleSubmodule m ψ⟩ : VortexFockSpace) =
      sectorIncl m ψ - (Complex.I * (ε : ℂ)) •
        sectorIncl (m + 1) (interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m ψ) := by
  change (firstBornStepFock μ₀ β₂ t₀ ℏ ε S t_n n
    ⟨sectorIncl m ψ, sectorIncl_mem_finiteParticleSubmodule m ψ⟩ : VortexFockSpace) = _
  simp only [coe_firstBornStepFock, interactionStepOp_sectorIncl]

/-- First-Born subinterval Dyson operator $\mathcal{U}_{\mathrm{Born}}(a, b)$ on
`FiniteParticleSubmodule`, obtained by integrating
$I - \frac{i}{\hbar} \int_a^b \varepsilon \, V(\tau) \, d\tau$ with
$V(\tau) = \hbar \sum_{n=1}^N \delta(\tau - t_n) V_n$ over the open subinterval $(a, b)$:
equals $I - i\varepsilon \sum_{n : t_n \in (a, b)} V_n$ (Eq. (22)). -/
def firstBornIntervalLM (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (a b : ℝ) :
    FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
      FiniteParticleSubmodule SingleVortexHilbert where
  toFun Ψ :=
    ⟨(Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • ∑ n : Fin N,
      if a < ts n ∧ ts n < b then
        interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
          ⟨(Ψ : VortexFockSpace),
            finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
              Ψ.2⟩
      else 0, by
    refine Submodule.sub_mem _ Ψ.2 (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ ?_))
    split_ifs
    · rw [interactionStepOp_apply]
      exact freePropagator_mem_finiteParticleSubmodule μ₀ β₂ t₀ ℏ (-(ts n))
        (normalOrderedOmegaOneZeroOp_mem_finiteParticleSubmodule S (n.1 + 1)
          (freePropagator_mem_finiteParticleSubmodule μ₀ β₂ t₀ ℏ (ts n) Ψ.2))
    · exact Submodule.zero_mem _⟩
  map_add' Ψ Φ := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add]
    have hterm : ∀ n : Fin N,
        (if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Ψ : VortexFockSpace) + (Φ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                (Submodule.add_mem _ Ψ.2 Φ.2)⟩ else 0) =
        (if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Ψ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Ψ.2⟩ else 0) +
        (if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Φ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Φ.2⟩ else 0) := fun n ↦ by
      split_ifs
      · exact interactionStepOp_coe_add μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
          (Ψ : VortexFockSpace) (Φ : VortexFockSpace) _ _ _
      · rw [add_zero]
    have hsum : (∑ n : Fin N, if a < ts n ∧ ts n < b then
        interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
          ⟨(Ψ : VortexFockSpace) + (Φ : VortexFockSpace),
            finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
              (Submodule.add_mem _ Ψ.2 Φ.2)⟩ else 0) =
        (∑ n : Fin N, if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Ψ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Ψ.2⟩ else 0) +
        (∑ n : Fin N, if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Φ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Φ.2⟩ else 0) :=
      (Finset.sum_congr rfl fun n _ ↦ hterm n).trans Finset.sum_add_distrib
    change (Ψ : VortexFockSpace) + (Φ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • _ =
      ((Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • _) +
      ((Φ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • _)
    simp only [hsum, smul_add]
    abel
  map_smul' c Ψ := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, RingHom.id_apply]
    have hterm : ∀ n : Fin N,
        (if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨c • (Ψ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                (Submodule.smul_mem _ c Ψ.2)⟩ else 0) =
        c • (if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Ψ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Ψ.2⟩ else 0) := fun n ↦ by
      split_ifs
      · exact interactionStepOp_coe_smul μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1) c
          (Ψ : VortexFockSpace) _ _
      · rw [smul_zero]
    have hsum : (∑ n : Fin N, if a < ts n ∧ ts n < b then
        interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
          ⟨c • (Ψ : VortexFockSpace),
            finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
              (Submodule.smul_mem _ c Ψ.2)⟩ else 0) =
        c • (∑ n : Fin N, if a < ts n ∧ ts n < b then
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
            ⟨(Ψ : VortexFockSpace),
              finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts n) (n.1 + 1)
                Ψ.2⟩ else 0) :=
      (Finset.sum_congr rfl fun n _ ↦ hterm n).trans Finset.smul_sum.symm
    change c • (Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • _ =
      c • ((Ψ : VortexFockSpace) - (Complex.I * (ε : ℂ)) • _)
    simp only [hsum, smul_sub, smul_comm c (Complex.I * (ε : ℂ))]

/-- On the $k$-th subinterval $(a_{k-1}, a_k)$ of any interleaved partition `ξ`,
`firstBornIntervalLM` reduces to the single step operator `firstBornStepLM ... (ts k) (k + 1)`. -/
theorem firstBornIntervalLM_eq_firstBornStepLM (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (hts : IsOrderedDecaySchedule t N ts) {ξ : Fin (N - 1) → ℝ}
    (hξ : IsInterleavedPartition t N ts ξ) (k : Fin N) :
    firstBornIntervalLM μ₀ β₂ t₀ ℏ ε S N ts
        (partitionEndpoint t N ξ k.1) (partitionEndpoint t N ξ (k.1 + 1)) =
      firstBornStepLM μ₀ β₂ t₀ ℏ ε S (ts k) (k.1 + 1) := by
  ext Ψ : 1
  refine Subtype.ext ?_
  change (firstBornIntervalLM μ₀ β₂ t₀ ℏ ε S N ts
    (partitionEndpoint t N ξ k.1) (partitionEndpoint t N ξ (k.1 + 1)) Ψ : VortexFockSpace) =
    (firstBornStepFock μ₀ β₂ t₀ ℏ ε S (ts k) (k.1 + 1) Ψ : VortexFockSpace)
  dsimp only [firstBornIntervalLM, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [coe_firstBornStepFock]
  have hsum : (∑ j : Fin N, if partitionEndpoint t N ξ k.1 < ts j ∧
        ts j < partitionEndpoint t N ξ (k.1 + 1) then
        interactionStepOp μ₀ β₂ t₀ ℏ S (ts j) (j.1 + 1)
          ⟨(Ψ : VortexFockSpace),
            finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts j) (j.1 + 1) Ψ.2⟩
        else 0) =
      interactionStepOp μ₀ β₂ t₀ ℏ S (ts k) (k.1 + 1)
        ⟨(Ψ : VortexFockSpace),
          finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S (ts k) (k.1 + 1)
            Ψ.2⟩ := by
    refine (Finset.sum_eq_single k
      (fun j _ hjk ↦ ite_eq_right fun h ↦
        absurd ((mem_partitionInterval_iff hts hξ j k).mp h) hjk)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
      (ite_eq_left ((mem_partitionInterval_iff hts hξ k k).mpr rfl))
  simp only [hsum]

/-- Ordered composition of the first-Born subinterval Dyson operators over an interleaved
partition `ξ`:
$\mathcal{U}_{\mathrm{Born}}(t, \xi_{N-1}) \cdots \mathcal{U}_{\mathrm{Born}}(\xi_1, 0)$
(Eq. (24)). -/
def firstBornDysonProduct (μ₀ β₂ t₀ ℏ ε t : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (ξ : Fin (N - 1) → ℝ) :
    FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
      FiniteParticleSubmodule SingleVortexHilbert :=
  (List.ofFn (fun k : Fin N ↦ firstBornIntervalLM μ₀ β₂ t₀ ℏ ε S N ts
    (partitionEndpoint t N ξ k.1) (partitionEndpoint t N ξ (k.1 + 1)))).reverse.foldr
    LinearMap.comp LinearMap.id

/-- Ordered composition of the elementary first-Born step operators
$(1 - i \varepsilon V_N) \cdots (1 - i \varepsilon V_1)$ (Eq. (25)). -/
def firstBornStepProduct (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) :
    FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
      FiniteParticleSubmodule SingleVortexHilbert :=
  (List.ofFn (fun k : Fin N ↦ firstBornStepLM μ₀ β₂ t₀ ℏ ε S (ts k) (k.1 + 1))).reverse.foldr
    LinearMap.comp LinearMap.id

/-- Unfolding lemma for `firstBornStepProduct` at $N = 0$. -/
@[simp] theorem firstBornStepProduct_zero (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (ts : Fin 0 → ℝ) :
    firstBornStepProduct μ₀ β₂ t₀ ℏ ε S 0 ts = LinearMap.id := by rfl

private lemma foldr_reverse_ofFn_succ {α : Type*} (op : α → α → α) (e : α) {n : ℕ}
    (g : Fin (n + 1) → α) :
    (List.ofFn g).reverse.foldr op e =
      op (g (Fin.last n)) ((List.ofFn fun k : Fin n ↦ g k.castSucc).reverse.foldr op e) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.foldr_cons]

/-- Unfolding lemma for `firstBornStepProduct` at $N + 1$ (append-right recursion). -/
theorem firstBornStepProduct_succ (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin (N + 1) → ℝ) :
    firstBornStepProduct μ₀ β₂ t₀ ℏ ε S (N + 1) ts =
      (firstBornStepLM μ₀ β₂ t₀ ℏ ε S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1)).comp
        (firstBornStepProduct μ₀ β₂ t₀ ℏ ε S N (fun k ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) :=
  foldr_reverse_ofFn_succ LinearMap.comp LinearMap.id _

/-- Partition independence of the Dyson first-Born factorization (Eq. (24)):
for every ordered decay schedule `ts` and every interleaved partition `ξ`,
$\prod_{n=N}^1 \mathcal{U}_{\mathrm{Born}}(a_n, a_{n-1}) = \prod_{n=N}^1 (1 - i \varepsilon V_n)$,
independent of `ξ`. -/
theorem firstBornDysonProduct_eq_firstBornStepProduct (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (hts : IsOrderedDecaySchedule t N ts) {ξ : Fin (N - 1) → ℝ}
    (hξ : IsInterleavedPartition t N ts ξ) :
    firstBornDysonProduct μ₀ β₂ t₀ ℏ ε t S N ts ξ =
      firstBornStepProduct μ₀ β₂ t₀ ℏ ε S N ts := by
  dsimp only [firstBornDysonProduct, firstBornStepProduct]
  congr 2
  exact List.ofFn_inj.mpr (funext fun k ↦
    firstBornIntervalLM_eq_firstBornStepLM μ₀ β₂ t₀ ℏ ε S hts hξ k)

end DysonFactorization

/-! ### 4. Evolved State $|\Psi(t)\rangle$, Sector Support, Continuity, and Counterexamples -/

section EvolvedState

/-- Evolved pure state
$|\Psi(t)\rangle = \prod_{n=N}^1 (1 - i \varepsilon V_n) |\boldsymbol{1}_f\rangle$
in `VortexFockSpace` (Eq. (25)). -/
def evolvedState (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (f : SingleVortexHilbert) : VortexFockSpace :=
  (firstBornStepProduct μ₀ β₂ t₀ ℏ ε S N ts
    ⟨initialVortexState f, by
      rw [initialVortexState_def]; exact sectorIncl_mem_finiteParticleSubmodule 1 _⟩ :
    VortexFockSpace)

/-- Unfolding lemma for `evolvedState`. -/
theorem evolvedState_def (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S N ts f =
      (firstBornStepProduct μ₀ β₂ t₀ ℏ ε S N ts
        ⟨initialVortexState f, by
          rw [initialVortexState_def]; exact sectorIncl_mem_finiteParticleSubmodule 1 _⟩ :
        VortexFockSpace) := by rfl

/-- At $N = 0$, `evolvedState` equals `initialVortexState f`. -/
@[simp] theorem evolvedState_zero (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (ts : Fin 0 → ℝ) (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S 0 ts f = initialVortexState f := by
  simp only [evolvedState_def, firstBornStepProduct_zero, LinearMap.id_apply]

/-- Explicit recursion for `evolvedState` in $N + 1$ decay steps:
$|\Psi_{N+1}\rangle = |\Psi_N\rangle - i \varepsilon V_{N+1} |\Psi_N\rangle$. -/
theorem evolvedState_succ (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin (N + 1) → ℝ) (f : SingleVortexHilbert) :
    let ts' : Fin N → ℝ := fun k ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    let Ψ' := evolvedState μ₀ β₂ t₀ ℏ ε S N ts' f
    ∃ hΨ' : Ψ' ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1)).domain,
      evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f =
        Ψ' - (Complex.I * (ε : ℂ)) •
          interactionStepOp μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) ⟨Ψ', hΨ'⟩ := by
  intro ts' Ψ'
  let X₀ : FiniteParticleSubmodule SingleVortexHilbert := ⟨initialVortexState f,
    by rw [initialVortexState_def]; exact sectorIncl_mem_finiteParticleSubmodule 1 _⟩
  let X : FiniteParticleSubmodule SingleVortexHilbert :=
    firstBornStepProduct μ₀ β₂ t₀ ℏ ε S N ts' X₀
  have hΨ' : Ψ' ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S
      (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1)).domain :=
    finiteParticleSubmodule_le_interactionStepOp_domain μ₀ β₂ t₀ ℏ S
      (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) X.2
  refine ⟨hΨ', ?_⟩
  have h1 : evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f =
      (firstBornStepLM μ₀ β₂ t₀ ℏ ε S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) X :
        VortexFockSpace) :=
    congrArg (fun T : FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
        FiniteParticleSubmodule SingleVortexHilbert ↦ (T X₀ : VortexFockSpace))
      (firstBornStepProduct_succ μ₀ β₂ t₀ ℏ ε S N ts)
  exact h1.trans (coe_firstBornStepFock μ₀ β₂ t₀ ℏ ε S
    (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) X)

/-- Exact Dyson-product evaluation: for any ordered schedule `ts` and interleaved partition `ξ`,
`evolvedState` coincides with applying `firstBornDysonProduct` to `initialVortexState f`. -/
theorem evolvedState_eq_firstBornDysonProduct (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) {t : ℝ} {N : ℕ} {ts : Fin N → ℝ}
    (hts : IsOrderedDecaySchedule t N ts) {ξ : Fin (N - 1) → ℝ}
    (hξ : IsInterleavedPartition t N ts ξ) (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S N ts f =
      (firstBornDysonProduct μ₀ β₂ t₀ ℏ ε t S N ts ξ
        ⟨initialVortexState f, by
          rw [initialVortexState_def]; exact sectorIncl_mem_finiteParticleSubmodule 1 _⟩ :
        VortexFockSpace) := by
  exact congrArg (fun T : FiniteParticleSubmodule SingleVortexHilbert →ₗ[ℂ]
      FiniteParticleSubmodule SingleVortexHilbert ↦
      (T ⟨initialVortexState f, by
        rw [initialVortexState_def]; exact sectorIncl_mem_finiteParticleSubmodule 1 _⟩ :
        VortexFockSpace))
    (firstBornDysonProduct_eq_firstBornStepProduct μ₀ β₂ t₀ ℏ ε S hts hξ).symm

/-- Explicit $N = 1$ formula:
$|\Psi(t)\rangle = |\boldsymbol{1}_f\rangle - i \varepsilon \, V_1 |\boldsymbol{1}_f\rangle \in
\boldsymbol{H}_1 \oplus \boldsymbol{H}_2$. -/
theorem evolvedState_one (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (ts : Fin 1 → ℝ) (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S 1 ts f =
      initialVortexState f - (Complex.I * (ε : ℂ)) •
        sectorIncl 2 (interactionStepSector μ₀ β₂ t₀ ℏ S (ts 0) 1 1 (symPow 1 f)) := by
  obtain ⟨hΨ', hsucc⟩ := evolvedState_succ μ₀ β₂ t₀ ℏ ε S 0 ts f
  have hPsi :
      evolvedState μ₀ β₂ t₀ ℏ ε S 0 (fun k ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩) f =
        initialVortexState f :=
    evolvedState_zero μ₀ β₂ t₀ ℏ ε S _ f
  have h0 : (⟨_, hΨ'⟩ :
      (interactionStepOp μ₀ β₂ t₀ ℏ S (ts ⟨0, Nat.lt_succ_self 0⟩) 1).domain) =
      ⟨sectorIncl 1 (symPow 1 f),
        sectorIncl_mem_interactionStepOp_domain μ₀ β₂ t₀ ℏ S
          (ts ⟨0, Nat.lt_succ_self 0⟩) 1 1 (symPow 1 f)⟩ :=
    Subtype.ext (hPsi.trans (initialVortexState_def f))
  have h1 := (congrArg (interactionStepOp μ₀ β₂ t₀ ℏ S (ts ⟨0, Nat.lt_succ_self 0⟩) 1) h0).trans
    (interactionStepOp_sectorIncl μ₀ β₂ t₀ ℏ S (ts ⟨0, Nat.lt_succ_self 0⟩) 1 1 (symPow 1 f))
  have hts0 : ts ⟨0, Nat.lt_succ_self 0⟩ = ts 0 := congrArg ts (Fin.ext rfl)
  have h2 : sectorIncl 2 (interactionStepSector μ₀ β₂ t₀ ℏ S
      (ts ⟨0, Nat.lt_succ_self 0⟩) 1 1 (symPow 1 f)) =
      sectorIncl 2 (interactionStepSector μ₀ β₂ t₀ ℏ S (ts 0) 1 1 (symPow 1 f)) :=
    congrArg (fun τ ↦ sectorIncl 2 (interactionStepSector μ₀ β₂ t₀ ℏ S τ 1 1 (symPow 1 f))) hts0
  exact hsucc.trans (congrArg₂ (· - (Complex.I * (ε : ℂ)) • ·) hPsi (h1.trans h2))

/-- Membership of `evolvedState ... 1 ts f` in $\boldsymbol{H}_1 \oplus \boldsymbol{H}_2$. -/
theorem evolvedState_one_support (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (ts : Fin 1 → ℝ) (f : SingleVortexHilbert)
    {k : ℕ} (hk : k ≠ 1 ∧ k ≠ 2) :
    evolvedState μ₀ β₂ t₀ ℏ ε S 1 ts f k = 0 := by
  rw [evolvedState_one, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    initialVortexState_def, sectorIncl_apply_of_ne hk.1, sectorIncl_apply_of_ne hk.2, smul_zero,
    sub_zero]

private lemma interactionStepOp_apply_sector (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (t_n : ℝ) (n : ℕ)
    {Ψ : VortexFockSpace} (hΨ : Ψ ∈ (interactionStepOp μ₀ β₂ t₀ ℏ S t_n n).domain) (k : ℕ) :
    interactionStepOp μ₀ β₂ t₀ ℏ S t_n n ⟨Ψ, hΨ⟩ k =
      match k with
      | 0 => 0
      | m + 1 => interactionStepSector μ₀ β₂ t₀ ℏ S t_n n m (Ψ m) := by
  rw [interactionStepOp_apply]
  simp only [freePropagator_def, SymmetricFock.secondQuantUnitary_apply]
  cases k with
  | zero => rw [normalOrderedOmegaOneZeroOp_apply_zero, map_zero]
  | succ m => rw [normalOrderedOmegaOneZeroOp_apply_succ]; rfl

/-- Component-wise sector recursion for `evolvedState`:
for $N + 1$ steps and sector $k = m + 1$,
`evolvedState (N + 1) (m + 1) = evolvedState N (m + 1) - (i * ε) • V_{N+1}(evolvedState N m)`. -/
theorem evolvedState_succ_apply_succ (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N m : ℕ) (ts : Fin (N + 1) → ℝ)
    (f : SingleVortexHilbert) :
    let ts' : Fin N → ℝ := fun k ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f (m + 1) =
      evolvedState μ₀ β₂ t₀ ℏ ε S N ts' f (m + 1) - (Complex.I * (ε : ℂ)) •
        interactionStepSector μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) m
          (evolvedState μ₀ β₂ t₀ ℏ ε S N ts' f m) := by
  intro ts'
  dsimp only [ts']
  obtain ⟨hΨ', hsucc⟩ := evolvedState_succ μ₀ β₂ t₀ ℏ ε S N ts f
  have h1 : evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f (m + 1) = _ :=
    congrArg (fun Ψ : VortexFockSpace ↦ Ψ (m + 1)) hsucc
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    interactionStepOp_apply_sector] at h1
  exact h1

/-- Exact sharp sector support for general $N$:
$|\Psi(t)\rangle \in \bigoplus_{k=1}^{N+1} \boldsymbol{H}_k$,
i.e., `evolvedState ... N ts f k = 0` whenever $k = 0$ or $N + 1 < k$. -/
theorem evolvedState_support (μ₀ β₂ t₀ ℏ ε : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (N : ℕ) (ts : Fin N → ℝ) (f : SingleVortexHilbert) {k : ℕ} (hk : k = 0 ∨ N + 1 < k) :
    evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k = 0 := by
  induction N generalizing k with
  | zero =>
    rw [evolvedState_zero, initialVortexState_def, sectorIncl_apply_of_ne (by omega)]
  | succ N ih =>
    rcases hk with rfl | hk_gt
    · obtain ⟨hΨ', hsucc⟩ := evolvedState_succ μ₀ β₂ t₀ ℏ ε S N ts f
      have h1 : evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f 0 = _ :=
        congrArg (fun Ψ : VortexFockSpace ↦ Ψ 0) hsucc
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
        interactionStepOp_apply_sector] at h1
      have h0 := ih (fun j ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (Or.inl rfl)
      exact h1.trans (by rw [h0, smul_zero, sub_zero])
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hrec := evolvedState_succ_apply_succ μ₀ β₂ t₀ ℏ ε S N m ts f
      dsimp only at hrec
      have hm1 := ih (fun j ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (k := m + 1) (Or.inr (by omega))
      have hm0 := ih (fun j ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) (k := m) (Or.inr (by omega))
      have h2 := congrArg₂
        (fun (a : VortexSector (m + 1)) (b : VortexSector m) ↦
          a - (Complex.I * (ε : ℂ)) •
            interactionStepSector μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) m b)
        hm1 hm0
      exact hrec.trans (h2.trans (by rw [map_zero, smul_zero, sub_zero]))

private lemma zero_sub_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (v : V) :
    (0 : V) - c • v = (-c) • v :=
  (zero_sub (c • v)).trans (neg_smul c v).symm

/-- Top-sector formula at $k = N + 1$:
`evolvedState N (N + 1) = (-i ε)^N • (V_N ⋯ V_1 |1_f⟩)_{N+1}`. -/
theorem evolvedState_top_sector (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (ts : Fin N → ℝ)
    (f : SingleVortexHilbert) :
    evolvedState μ₀ β₂ t₀ ℏ ε S N ts f (N + 1) =
      Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
        (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
          interactionStepSector μ₀ β₂ t₀ ℏ S
            (if hk : k < N then ts ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) N := by
  induction N with
  | zero =>
    rw [evolvedState_zero, initialVortexState_def, sectorIncl_apply_same]
    rfl
  | succ N ih =>
    let ts' : Fin N → ℝ := fun k ↦ ts ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    have hrec := evolvedState_succ_apply_succ μ₀ β₂ t₀ ℏ ε S N (N + 1) ts f
    dsimp only at hrec
    have h0 : evolvedState μ₀ β₂ t₀ ℏ ε S N ts' f (N + 2) = 0 :=
      evolvedState_support μ₀ β₂ t₀ ℏ ε S N ts' f (Or.inr (by omega))
    have htop := ih ts'
    have hstep0 := congrArg₂
      (fun (a : VortexSector (N + 2)) (b : VortexSector (N + 1)) ↦
        a - (Complex.I * (ε : ℂ)) •
          interactionStepSector μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) (N + 1) b)
      h0 htop
    have hlhs : evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f (N + 2) =
        (-(Complex.I * (ε : ℂ))) •
          interactionStepSector μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) (N + 1)
            (Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
              (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
                interactionStepSector μ₀ β₂ t₀ ℏ S
                  (if hk : k < N then ts' ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) N) :=
      hrec.trans (hstep0.trans (zero_sub_smul _ _))
    have hstep :
        Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
          (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
            interactionStepSector μ₀ β₂ t₀ ℏ S
              (if hk : k < N + 1 then ts ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) N =
        Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
          (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
            interactionStepSector μ₀ β₂ t₀ ℏ S
              (if hk : k < N then ts' ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) N := by
      suffices h : ∀ m (hm : m ≤ N),
          Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
            (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
              interactionStepSector μ₀ β₂ t₀ ℏ S
                (if hk : k < N + 1 then ts ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) m =
          Nat.rec (motive := fun k ↦ VortexSector (k + 1)) (symPow 1 f)
            (fun k ψ ↦ (-(Complex.I * (ε : ℂ))) •
              interactionStepSector μ₀ β₂ t₀ ℏ S
                (if hk : k < N then ts' ⟨k, hk⟩ else 0) (k + 1) (k + 1) ψ) m from
        h N le_rfl
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hmN : m < N := Nat.lt_of_succ_le hm
        simp only [dite_eq_left (Nat.lt_succ_of_lt hmN), dite_eq_left hmN, ihm hmN.le]
        rfl
    have hts_eq : ts ⟨N, Nat.lt_succ_self N⟩ = if hk : N < N + 1 then ts ⟨N, hk⟩ else 0 := by
      rw [dite_eq_left (Nat.lt_succ_self N)]
    exact hlhs.trans (congrArg₂
      (fun τ ψ ↦
        (-(Complex.I * (ε : ℂ))) • interactionStepSector μ₀ β₂ t₀ ℏ S τ (N + 1) (N + 1) ψ)
      hts_eq hstep.symm)

private lemma continuous_evolvedState_sector (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert) (k : ℕ) :
    Continuous (fun ts : Fin N → ℝ ↦ evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k) := by
  induction N generalizing k with
  | zero =>
    have h0 : (fun ts : Fin 0 → ℝ ↦ evolvedState μ₀ β₂ t₀ ℏ ε S 0 ts f k) =
        fun _ ↦ initialVortexState f k := funext fun ts ↦ by rw [evolvedState_zero]
    rw [h0]
    exact continuous_const
  | succ N ih =>
    have hrest : Continuous (fun ts : Fin (N + 1) → ℝ ↦
        (fun j : Fin N ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)) :=
      continuous_pi fun j ↦ continuous_apply (⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ : Fin (N + 1))
    have hlast : Continuous (fun ts : Fin (N + 1) → ℝ ↦ ts ⟨N, Nat.lt_succ_self N⟩) :=
      continuous_apply (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))
    cases k with
    | zero =>
      have h0 : (fun ts : Fin (N + 1) → ℝ ↦ evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f 0) =
          fun _ ↦ 0 :=
        funext fun ts ↦ evolvedState_support μ₀ β₂ t₀ ℏ ε S (N + 1) ts f (Or.inl rfl)
      rw [h0]
      exact continuous_const
    | succ m =>
      have h_eq : (fun ts : Fin (N + 1) → ℝ ↦
          evolvedState μ₀ β₂ t₀ ℏ ε S (N + 1) ts f (m + 1)) =
          fun ts : Fin (N + 1) → ℝ ↦
            evolvedState μ₀ β₂ t₀ ℏ ε S N
              (fun j : Fin N ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) f (m + 1) -
            (Complex.I * (ε : ℂ)) •
              interactionStepSector μ₀ β₂ t₀ ℏ S (ts ⟨N, Nat.lt_succ_self N⟩) (N + 1) m
                (evolvedState μ₀ β₂ t₀ ℏ ε S N
                  (fun j : Fin N ↦ ts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) f m) :=
        funext fun ts ↦ evolvedState_succ_apply_succ μ₀ β₂ t₀ ℏ ε S N m ts f
      rw [h_eq]
      have h1 := (ih (m + 1)).comp hrest
      have h2 := (continuous_interactionStepSector μ₀ β₂ t₀ ℏ S (N + 1) m).comp
        (hlast.prodMk ((ih m).comp hrest))
      exact h1.sub ((continuous_const (y := Complex.I * (ε : ℂ))).smul h2)

private lemma continuous_sum_range_sectorIncl (N : ℕ) (g : ℕ → (Fin N → ℝ) → VortexFockSpace)
    (hg : ∀ k, Continuous (g k)) (M : ℕ) :
    Continuous (fun ts : Fin N → ℝ ↦ ∑ k ∈ Finset.range M, g k ts) := by
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact continuous_const
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hg M)

/-- Joint continuity of `ts ↦ evolvedState μ₀ β₂ t₀ ℏ ε S N ts f` on `Fin N → ℝ`. -/
theorem continuous_evolvedState (μ₀ β₂ t₀ ℏ ε : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (N : ℕ) (f : SingleVortexHilbert) :
    Continuous (fun ts : Fin N → ℝ ↦ evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) := by
  have hsum_eq : (fun ts : Fin N → ℝ ↦ evolvedState μ₀ β₂ t₀ ℏ ε S N ts f) =
      fun ts : Fin N → ℝ ↦
        ∑ k ∈ Finset.range (N + 2),
          sectorIncl k (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k) := by
    ext ts j
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hj : j < N + 2
    · rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ sectorIncl_apply_of_ne hkj.symm (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k))
        (fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem), sectorIncl_apply_same]
    · have hj0 : evolvedState μ₀ β₂ t₀ ℏ ε S N ts f j = 0 :=
        evolvedState_support μ₀ β₂ t₀ ℏ ε S N ts f (Or.inr (by omega))
      rw [hj0, Finset.sum_eq_zero]
      intro k hk
      have hk_lt := Finset.mem_range.mp hk
      exact sectorIncl_apply_of_ne (by omega) (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k)
  rw [hsum_eq]
  exact continuous_sum_range_sectorIncl N
    (fun k ts ↦ sectorIncl k (evolvedState μ₀ β₂ t₀ ℏ ε S N ts f k))
    (fun k ↦ (sectorIncl k).continuous.comp (continuous_evolvedState_sector μ₀ β₂ t₀ ℏ ε S N f k))
    (N + 2)

private lemma sectorFreePropagator_zero (μ₀ β₂ t₀ ℏ : ℝ) (m : ℕ) (ψ : VortexSector m) :
    sectorFreePropagator μ₀ β₂ t₀ ℏ 0 m ψ = ψ := by
  have h := freePropagator_sectorIncl μ₀ β₂ t₀ ℏ 0 m ψ
  rw [freePropagator_zero, LinearIsometryEquiv.coe_refl, id_eq] at h
  have hm := congrArg (fun Ψ : VortexFockSpace ↦ Ψ m) h.symm
  rw [sectorIncl_apply_same, sectorIncl_apply_same] at hm
  exact hm

private lemma interactionStepSector_zero_apply (μ₀ β₂ t₀ ℏ : ℝ)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (n m : ℕ) (ψ : VortexSector m) :
    interactionStepSector μ₀ β₂ t₀ ℏ S 0 n m ψ = normalOrderedOmegaOneZeroSector S n m ψ := by
  change sectorFreePropagator μ₀ β₂ t₀ ℏ (-0) (m + 1)
      (normalOrderedOmegaOneZeroSector S n m (sectorFreePropagator μ₀ β₂ t₀ ℏ 0 m ψ)) =
    normalOrderedOmegaOneZeroSector S n m ψ
  rw [neg_zero, sectorFreePropagator_zero, sectorFreePropagator_zero]

private lemma cascadeSplitting_omegaOne_symPow (u : SingleVortexHilbert) (k : ℕ) :
    let S := InnerProductSpace.rankOne ℂ
      (createSector 1 u (createSector 0 u (symPow 0 0))) u
    omegaOneSector S (k + 1) (symPow (k + 1) u) =
      ((((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * ⟪u, u⟫_ℂ) *
        ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (k + 2 : ℝ) : ℝ) : ℂ)) • symPow (k + 2) u := by
  intro S
  rw [omegaOneSector_rankOne_eq, annihilSector_symPow, (createSector k u).map_smul,
    createSector_symPow_self, (createSector (k + 1) u).map_smul,
    (createSector (k + 1) u).map_smul, createSector_symPow_self, smul_smul, smul_smul]
  have hsym : symPow (k + 1 + 1) u = symPow (k + 2) u := rfl
  rw [hsym]
  congr 1
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]

private lemma cascadeSplitting_evolvedState_zero (u : SingleVortexHilbert)
    (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
    (hS : S = InnerProductSpace.rankOne ℂ
      (createSector 1 u (createSector 0 u (symPow 0 0))) u)
    (hu_inner : ⟪u, u⟫_ℂ ≠ 0) (N : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ evolvedState 1 1 1 1 1 S N 0 u (N + 1) = c • symPow (N + 1) u := by
  induction N with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [evolvedState_zero, initialVortexState_def, sectorIncl_apply_same, one_smul]
  | succ N ih =>
    obtain ⟨c, hc, hih⟩ := ih
    have hrec := evolvedState_succ_apply_succ 1 1 1 1 1 S N (N + 1) 0 u
    dsimp only at hrec
    have h0 : evolvedState 1 1 1 1 1 S N (fun k : Fin N ↦ (0 : Fin (N + 1) → ℝ)
        ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩) u (N + 2) = 0 :=
      evolvedState_support 1 1 1 1 1 S N _ u (Or.inr (by omega))
    have hts0 : (fun k : Fin N ↦ (0 : Fin (N + 1) → ℝ) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩) =
        (0 : Fin N → ℝ) := rfl
    have hih' : evolvedState 1 1 1 1 1 S N
        (fun k : Fin N ↦ (0 : Fin (N + 1) → ℝ) ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩) u (N + 1) =
        c • symPow (N + 1) u :=
      (congrArg (fun τ : Fin N → ℝ ↦ evolvedState 1 1 1 1 1 S N τ u (N + 1)) hts0).trans hih
    have hstep0 := congrArg₂
      (fun (a : VortexSector (N + 2)) (b : VortexSector (N + 1)) ↦
        a - (Complex.I * ((1 : ℝ) : ℂ)) • interactionStepSector 1 1 1 1 S 0 (N + 1) (N + 1) b)
      h0 hih'
    have hlhs : evolvedState 1 1 1 1 1 S (N + 1) 0 u (N + 2) =
        (-(Complex.I * ((1 : ℝ) : ℂ))) •
          interactionStepSector 1 1 1 1 S 0 (N + 1) (N + 1) (c • symPow (N + 1) u) :=
      hrec.trans (hstep0.trans (zero_sub_smul _ _))
    have hrhs1 : interactionStepSector 1 1 1 1 S 0 (N + 1) (N + 1) (c • symPow (N + 1) u) =
        (c * (((N.factorial : ℕ) : ℂ) *
          ((((Real.sqrt (N + 1 : ℝ) : ℝ) : ℂ) * ⟪u, u⟫_ℂ) *
            ((Real.sqrt (N + 1 : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N + 2 : ℝ) : ℝ) : ℂ)))) • symPow (N + 2) u := by
      rw [interactionStepSector_zero_apply,
        normalOrderedOmegaOneZeroSector_self S (n := N + 1) (by omega),
        smul_apply, ContinuousLinearMap.map_smul, hS,
        cascadeSplitting_omegaOne_symPow u N, smul_smul, smul_smul]
      congr 1
      simp only [Nat.add_sub_cancel]
      ring
    have hrhs : (-(Complex.I * ((1 : ℝ) : ℂ))) •
        interactionStepSector 1 1 1 1 S 0 (N + 1) (N + 1) (c • symPow (N + 1) u) =
        ((-(Complex.I * ((1 : ℝ) : ℂ))) * (c * (((N.factorial : ℕ) : ℂ) *
          ((((Real.sqrt (N + 1 : ℝ) : ℝ) : ℂ) * ⟪u, u⟫_ℂ) *
            ((Real.sqrt (N + 1 : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N + 2 : ℝ) : ℝ) : ℂ))))) • symPow (N + 2) u := by
      rw [hrhs1, smul_smul]
    refine ⟨_, ?_, hlhs.trans hrhs⟩
    have hfac : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hs1 : ((Real.sqrt (N + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : ((Real.sqrt (N + 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    refine mul_ne_zero (by simp) (mul_ne_zero hc (mul_ne_zero hfac ?_))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hu_inner) hs1) hs2

private lemma exists_cascade_topSector_ne_zero (N : ℕ) :
    ∃ (δ : ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2) (u : SingleVortexHilbert),
      0 < δ ∧ ‖u‖ = 1 ∧
      ∀ ts : Fin N → ℝ, (∀ i, |ts i| < δ) → evolvedState 1 1 1 1 1 S N ts u (N + 1) ≠ 0 := by
  let u₀ := singleVortexKet (momentumBallWavepacket 0 1) (oscKet 0)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : SingleVortexHilbert ↦ ‖x‖) h0
    rw [norm_zero, norm_singleVortexKet, norm_oscKet, mul_one, momentumBallWavepacket_def,
      MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul] at h1
    have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hsq := Real.rpow_pos_of_pos hpos (1 / (2 : ℝ≥0∞).toReal)
    linarith
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : SingleVortexHilbert := ((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀
  have hu_norm : ‖u‖ = 1 := by
    change ‖((‖u₀‖⁻¹ : ℝ) : ℂ) • u₀‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_norm_pos.le)]
    exact inv_mul_cancel₀ hu₀_norm_pos.ne'
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  let S := InnerProductSpace.rankOne ℂ (createSector 1 u (createSector 0 u (symPow 0 0))) u
  have hu_inner : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  obtain ⟨c, hc, htop_eq⟩ := cascadeSplitting_evolvedState_zero u S rfl hu_inner N
  have htop_ne : evolvedState 1 1 1 1 1 S N 0 u (N + 1) ≠ 0 := by
    rw [htop_eq]
    refine smul_ne_zero hc fun hsym ↦ ?_
    have hn := congrArg (fun ψ : VortexSector (N + 1) ↦ ‖ψ‖) hsym
    rw [norm_zero, norm_symPow] at hn
    exact pow_ne_zero (N + 1) (norm_ne_zero_iff.mpr hu_ne) hn
  have hcont := (continuous_evolvedState_sector 1 1 1 1 1 S N u (N + 1)).continuousAt (x := 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont
    ‖evolvedState 1 1 1 1 1 S N 0 u (N + 1)‖ (norm_pos_iff.mpr htop_ne)
  refine ⟨δ, S, u, hδ, hu_norm, fun ts hts hzero ↦ ?_⟩
  have hdist : dist ts 0 < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    simpa [Real.dist_eq] using hts i
  have hlt := hball hdist
  rw [hzero, dist_zero_left] at hlt
  exact lt_irrefl _ hlt

/-- Non-vacuous $N = 1$ counterexample to the Section 4 upper-sector bound
$|\Psi(t)\rangle \in \boldsymbol{H}_1 \oplus \dots \oplus \boldsymbol{H}_N$:
with $N = [t/\mathsf{t^v}] - 1 = 1$, an ordered decay schedule $0 < t_1 < t$, a normalized
initial state $\|f\| = 1$, and a nonzero binary splitting operator, the $\boldsymbol{H}_2$ sector
component is nonzero. -/
theorem evolvedState_erratum_counterexample_one :
    ∃ (t tv : ℝ) (ts : Fin 1 → ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
      (f : SingleVortexHilbert),
      0 < t ∧ 0 < tv ∧ decayCountNat t tv = 1 ∧ IsOrderedDecaySchedule t 1 ts ∧
      ‖f‖ = 1 ∧ evolvedState 1 1 1 1 1 S 1 ts f 2 ≠ 0 := by
  obtain ⟨δ, S, u, hδ, hu_norm, hne⟩ := exists_cascade_topSector_ne_zero 1
  let t := min (1 / 2) (δ / 2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos hδ)
  let tv := t / 2
  have htv : 0 < tv := half_pos ht
  let ts : Fin 1 → ℝ := fun _ ↦ t / 2
  refine ⟨t, tv, ts, S, u, ht, htv, ?_, ?_, hu_norm, hne ts fun i ↦ ?_⟩
  · rw [decayCountNat_def]
    have hdiv : t / tv = 2 := by dsimp [tv]; field_simp [ht.ne']
    rw [hdiv]; norm_num
  · rw [isOrderedDecaySchedule_iff]
    refine ⟨fun k ↦ ?_, fun i j hij ↦ absurd hij (by omega)⟩
    fin_cases k; dsimp [ts]; exact ⟨half_pos ht, half_lt_self ht⟩
  · fin_cases i; dsimp [ts]
    rw [abs_of_pos (half_pos ht)]
    linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]

/-- Non-vacuous $N = 2$ counterexample to the Section 4 upper-sector bound
$|\Psi(t)\rangle \in \boldsymbol{H}_1 \oplus \dots \oplus \boldsymbol{H}_N$:
with $N = [t/\mathsf{t^v}] - 1 = 2$, an ordered decay schedule $0 < t_1 < t_2 < t$, a normalized
initial state $\|f\| = 1$, and a nonzero binary splitting operator, the $\boldsymbol{H}_3$ sector
component is nonzero. -/
theorem evolvedState_erratum_counterexample_two :
    ∃ (t tv : ℝ) (ts : Fin 2 → ℝ) (S : SingleVortexHilbert →L[ℂ] VortexSector 2)
      (f : SingleVortexHilbert),
      0 < t ∧ 0 < tv ∧ decayCountNat t tv = 2 ∧ IsOrderedDecaySchedule t 2 ts ∧
      ‖f‖ = 1 ∧ evolvedState 1 1 1 1 1 S 2 ts f 3 ≠ 0 := by
  obtain ⟨δ, S, u, hδ, hu_norm, hne⟩ := exists_cascade_topSector_ne_zero 2
  let t := min (1 / 2) (δ / 2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos hδ)
  let tv := t / 3
  have htv : 0 < tv := by positivity
  let ts : Fin 2 → ℝ := ![t / 4, t / 2]
  refine ⟨t, tv, ts, S, u, ht, htv, ?_, ?_, hu_norm, hne ts fun i ↦ ?_⟩
  · rw [decayCountNat_def]
    have hdiv : t / tv = 3 := by dsimp [tv]; field_simp [ht.ne']
    rw [hdiv]; norm_num
  · rw [isOrderedDecaySchedule_iff]
    refine ⟨fun k ↦ ?_, Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_⟩
    · fin_cases k <;> dsimp [ts] <;> exact ⟨by linarith, by linarith⟩
    · fin_cases i; dsimp [ts]; linarith
  · fin_cases i <;> dsimp [ts] <;>
      rw [abs_of_pos (by positivity)] <;>
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]

end EvolvedState

end Papers.arxiv_2303_05908

end
