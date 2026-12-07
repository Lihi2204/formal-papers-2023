module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi,
   Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty, "MU-Massive MIMO with Multiple
   RISs: SINR Maximization and Asymptotic Analysis", arXiv:2303.04272 (v2),
   https://arxiv.org/abs/2303.04272v2, DOI: https://doi.org/10.1109/LWC.2023.3256187. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# System Model for Multi-RIS Multi-User Massive MIMO Downlink

This module formalizes Section II of `arXiv:2303.04272v2` (*MU-Massive MIMO with Multiple RISs:
SINR Maximization and Asymptotic Analysis*), including:
- The diagonal reflection matrix $\mathbf{\Phi}_k = \mathrm{diag}(e^{j\phi_{k,1}}, \dots,
  e^{j\phi_{k,N}})$ of the $k$-th reconfigurable intelligent surface (RIS), its unitarity, and
  the diagonal extraction operator $\mathrm{Vec}(\cdot)$.
- The effective BS-to-blocked-UE channel vector $\mathbf{g}_{k,\ell} =
  \mathbf{H}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,\ell}$ and bilinear Hermitian pairing identities.
- The received downlink signal decompositions at blocked UEs (`eq_block_sig`, Eq. (1)) and direct
  UEs (`eq_direct_sig`, Eq. (2)).
- The signal-to-interference-plus-noise ratio (SINR) and interference power expressions for blocked
  UEs (`SINR`, Eq. (3)) and direct UEs (`SINR`, Eq. (4)), together with their zero-interference
  reductions.
- The user scheduling and RIS assignment procedure (`alg1`, Algorithm 1, with steps `powBS` and
  `powIRS` and Footnote 1).

## Main declarations

- `Papers.arxiv_2303_04272.risPhaseFactor`: complex unit-modulus phase shift $e^{j\theta}$.
- `Papers.arxiv_2303_04272.risDiagMatrix`: diagonal reflection matrix $\mathbf{\Phi}_k$.
- `Papers.arxiv_2303_04272.diagVec` / `Papers.arxiv_2303_04272.risPhaseVec`: diagonal vector
  extraction operator $\mathrm{Vec}(\cdot)$ and $\mathbf{v}_k = \mathrm{Vec}(\mathbf{\Phi}_k^H)$.
- `Papers.arxiv_2303_04272.effectiveBlockedChannel`: effective channel vector
  $\mathbf{g}_{k,\ell} = \mathbf{H}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,\ell}$.
- `Papers.arxiv_2303_04272.blockedReceivedSignal` /
  `Papers.arxiv_2303_04272.blockedReceivedSignal_eq_totalTransmitted`: Eq. (1) (`eq_block_sig`).
- `Papers.arxiv_2303_04272.directReceivedSignal` /
  `Papers.arxiv_2303_04272.directReceivedSignal_eq_totalTransmitted`: Eq. (2) (`eq_direct_sig`).
- `Papers.arxiv_2303_04272.blockedInterferencePower` /
  `Papers.arxiv_2303_04272.blockedSINR`: Eq. (3) (`SINR` for blocked UEs).
- `Papers.arxiv_2303_04272.directInterferencePower` /
  `Papers.arxiv_2303_04272.directSINR`: Eq. (4) (`SINR` for direct UEs).
- `Papers.arxiv_2303_04272.ueMaxPower` /
  `Papers.arxiv_2303_04272.IsAlgorithm1Schedule` /
  `Papers.arxiv_2303_04272.exists_algorithm1Schedule` /
  `Papers.arxiv_2303_04272.bsBroadcastReceivePower` /
  `Papers.arxiv_2303_04272.risBroadcastReceivePower` /
  `Papers.arxiv_2303_04272.exists_algorithm1Schedule_of_channels`: Algorithm 1 (`alg1`).

## Source correspondence

- Section II (`Zeinalpour_WCL2022-1976.tex:367-423`, `arXiv:2303.04272v2`):
  - Eq. (1) (lines 374–380) ↔ `blockedReceivedSignal`,
    `blockedReceivedSignal_eq_totalTransmitted`
  - Eq. (2) (lines 382–384) ↔ `directReceivedSignal`,
    `directReceivedSignal_eq_totalTransmitted`
  - Eq. (3) blocked UE (lines 388–391) ↔ `blockedInterferencePower`, `blockedSINR`,
    `blockedSINR_of_zero_interference`
  - Eq. (4) direct UE (lines 394–397) ↔ `directInterferencePower`, `directSINR`,
    `directSINR_of_zero_interference`
  - Algorithm 1 (lines 399–423; Footnote 1, line 426) ↔ `ueMaxPower`,
    `IsOptimalModeAssignment`, `IsAlgorithm1Schedule`, `exists_algorithm1Schedule`,
    `bsBroadcastReceivePower`, `risBroadcastReceivePower`,
    `exists_algorithm1Schedule_of_channels`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04272

open Matrix Complex
open scoped BigOperators Matrix

/-! ### Complex Hermitian Vector Pairing and RIS Reflection Matrices -/

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_i u_i^* v_i$ on $\mathbb{C}$-vectors
indexed by a finite type. -/
noncomputable def vecPairing {n : Type*} [Fintype n] (u v : n → ℂ) : ℂ :=
  ∑ i : n, star (u i) * v i

theorem vecPairing_def {n : Type*} [Fintype n] (u v : n → ℂ) :
    vecPairing u v = ∑ i : n, star (u i) * v i := by rfl

theorem vecPairing_eq_dotProduct {n : Type*} [Fintype n] (u v : n → ℂ) :
    vecPairing u v = dotProduct (star u) v := by rfl

@[simp]
theorem vecPairing_zero_right {n : Type*} [Fintype n] (u : n → ℂ) :
    vecPairing u 0 = 0 := by
  simp [vecPairing]

@[simp]
theorem vecPairing_zero_left {n : Type*} [Fintype n] (v : n → ℂ) :
    vecPairing 0 v = 0 := by
  simp [vecPairing]

theorem vecPairing_add_right {n : Type*} [Fintype n] (u v w : n → ℂ) :
    vecPairing u (v + w) = vecPairing u v + vecPairing u w := by
  simp [vecPairing, mul_add, Finset.sum_add_distrib]

theorem vecPairing_sum_right {n ι : Type*} [Fintype n] (s : Finset ι) (u : n → ℂ)
    (v : ι → n → ℂ) :
    vecPairing u (fun i ↦ ∑ a ∈ s, v a i) = ∑ a ∈ s, vecPairing u (v a) := by
  simp only [vecPairing, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem vecPairing_smul_right {n : Type*} [Fintype n] (u v : n → ℂ) (c : ℂ) :
    vecPairing u (fun i ↦ v i * c) = vecPairing u v * c := by
  simp only [vecPairing, Finset.sum_mul, mul_assoc]

theorem star_vecPairing {n : Type*} [Fintype n] (u v : n → ℂ) :
    star (vecPairing u v) = vecPairing v u := by
  rw [vecPairing_def, vecPairing_def, ← starRingEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

theorem vecPairing_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℂ) (A : Matrix m n ℂ) (v : n → ℂ) :
    vecPairing u (A.mulVec v) = vecPairing (Aᴴ.mulVec u) v := by
  simp only [vecPairing, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have h_star : ∀ j : n,
      star (∑ i : m, star (A i j) * u i) = ∑ i : m, star (u i) * A i j := by
    intro j
    rw [← starRingEnd_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
  simp only [h_star, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Unit-modulus complex reflection coefficient $e^{j\theta}$ of an RIS element with phase shift
$\theta \in \mathbb{R}$. -/
noncomputable def risPhaseFactor (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

theorem risPhaseFactor_def (θ : ℝ) :
    risPhaseFactor θ = Complex.exp (Complex.I * (θ : ℂ)) := by rfl

@[simp]
theorem risPhaseFactor_zero : risPhaseFactor 0 = 1 := by
  simp [risPhaseFactor]

@[simp]
theorem norm_risPhaseFactor (θ : ℝ) : ‖risPhaseFactor θ‖ = 1 := by
  rw [risPhaseFactor, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

@[simp]
theorem risPhaseFactor_ne_zero (θ : ℝ) : risPhaseFactor θ ≠ 0 :=
  Complex.exp_ne_zero _

theorem star_risPhaseFactor (θ : ℝ) :
    star (risPhaseFactor θ) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [risPhaseFactor, ← starRingEnd_apply, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem risPhaseFactor_mul_star (θ : ℝ) :
    risPhaseFactor θ * star (risPhaseFactor θ) = 1 := by
  rw [star_risPhaseFactor, risPhaseFactor, ← Complex.exp_add]
  have h : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

theorem star_mul_risPhaseFactor (θ : ℝ) :
    star (risPhaseFactor θ) * risPhaseFactor θ = 1 := by
  rw [mul_comm, risPhaseFactor_mul_star]

/-- Diagonal reflection matrix $\mathbf{\Phi}_k = \mathrm{diag}(e^{j\phi_{k,1}}, \dots,
e^{j\phi_{k,N}}) \in \mathbb{C}^{N \times N}$ of an $N$-element RIS with phase shifts
$\phi_k : \mathrm{Fin}\ N \to \mathbb{R}$. -/
noncomputable def risDiagMatrix {N : ℕ} (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ risPhaseFactor (φ i)

theorem risDiagMatrix_def {N : ℕ} (φ : Fin N → ℝ) :
    risDiagMatrix φ = Matrix.diagonal fun i ↦ risPhaseFactor (φ i) := by rfl

@[simp]
theorem risDiagMatrix_apply_same {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    risDiagMatrix φ i i = risPhaseFactor (φ i) := by
  simp [risDiagMatrix]

theorem risDiagMatrix_apply_ne {N : ℕ} (φ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    risDiagMatrix φ i j = 0 := by
  simp [risDiagMatrix, h]

theorem risDiagMatrix_conjTranspose {N : ℕ} (φ : Fin N → ℝ) :
    (risDiagMatrix φ)ᴴ = Matrix.diagonal fun i ↦ star (risPhaseFactor (φ i)) := by
  rw [risDiagMatrix, Matrix.diagonal_conjTranspose]
  rfl

theorem risDiagMatrix_conjTranspose_apply_same {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    (risDiagMatrix φ)ᴴ i i = star (risPhaseFactor (φ i)) := by
  rw [risDiagMatrix_conjTranspose, Matrix.diagonal_apply_eq]

theorem risDiagMatrix_conjTranspose_apply_ne {N : ℕ} (φ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    (risDiagMatrix φ)ᴴ i j = 0 := by
  rw [risDiagMatrix_conjTranspose, Matrix.diagonal_apply_ne _ h]

/-- The RIS diagonal reflection matrix $\mathbf{\Phi}_k$ is unitary:
$\mathbf{\Phi}_k \mathbf{\Phi}_k^H = \mathbf{I}_N$. -/
@[simp]
theorem risDiagMatrix_mul_conjTranspose {N : ℕ} (φ : Fin N → ℝ) :
    risDiagMatrix φ * (risDiagMatrix φ)ᴴ = 1 := by
  rw [risDiagMatrix_conjTranspose, risDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [risPhaseFactor_mul_star, Matrix.diagonal_one]

/-- The RIS diagonal reflection matrix satisfies $\mathbf{\Phi}_k^H \mathbf{\Phi}_k =
\mathbf{I}_N$. -/
@[simp]
theorem risDiagMatrix_conjTranspose_mul {N : ℕ} (φ : Fin N → ℝ) :
    (risDiagMatrix φ)ᴴ * risDiagMatrix φ = 1 := by
  rw [risDiagMatrix_conjTranspose, risDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [star_mul_risPhaseFactor, Matrix.diagonal_one]

/-- Diagonal vector extraction operator $\mathrm{Vec}(\mathbf{D})$ returning the vector of diagonal
components of a square matrix $\mathbf{D}$. -/
def diagVec {n : Type*} {α : Type*} (D : Matrix n n α) : n → α :=
  Matrix.diag D

theorem diagVec_def {n : Type*} {α : Type*} (D : Matrix n n α) :
    diagVec D = Matrix.diag D := by rfl

@[simp]
theorem diagVec_apply {n : Type*} {α : Type*} (D : Matrix n n α) (i : n) :
    diagVec D i = D i i := by rfl

/-- The phase vector $\mathbf{v}_k = \mathrm{Vec}(\mathbf{\Phi}_k^H) \in \mathbb{C}^N$ with entries
$v_{k,i} = e^{-j\phi_{k,i}}$ so that $(\mathbf{v}_k^H)_i = e^{j\phi_{k,i}}$. -/
noncomputable def risPhaseVec {N : ℕ} (φ : Fin N → ℝ) : Fin N → ℂ :=
  diagVec (risDiagMatrix φ)ᴴ

theorem risPhaseVec_def {N : ℕ} (φ : Fin N → ℝ) :
    risPhaseVec φ = diagVec (risDiagMatrix φ)ᴴ := by rfl

@[simp]
theorem risPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    risPhaseVec φ i = star (risPhaseFactor (φ i)) := by
  simp [risPhaseVec]

theorem star_risPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    star (risPhaseVec φ i) = risPhaseFactor (φ i) := by
  rw [risPhaseVec_apply, star_star]

theorem norm_risPhaseVec_apply {N : ℕ} (φ : Fin N → ℝ) (i : Fin N) :
    ‖risPhaseVec φ i‖ = 1 := by
  rw [risPhaseVec_apply, norm_star, norm_risPhaseFactor]

/-- Diagonal reflection factorization: for any $\mathbf{h}, \mathbf{u} \in \mathbb{C}^N$,
$\mathbf{h}^H \mathbf{\Phi}_k \mathbf{u} = \sum_{i=1}^N e^{j\phi_{k,i}} h_i^* u_i =
\mathbf{v}_k^H (\mathrm{diag}(\mathbf{h}^H) \mathbf{u})$. -/
theorem vecPairing_risDiagMatrix_mulVec {N : ℕ} (h : Fin N → ℂ) (φ : Fin N → ℝ)
    (u : Fin N → ℂ) :
    vecPairing h ((risDiagMatrix φ).mulVec u) =
      vecPairing (risPhaseVec φ)
        ((Matrix.diagonal fun i ↦ star (h i)).mulVec u) := by
  simp only [vecPairing, risDiagMatrix_def, Matrix.mulVec_diagonal,
    risPhaseVec_apply, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Effective Channel Vector and Adjoint Pairing -/

/-- Effective channel vector $\mathbf{g}_{k,\ell} =
\mathbf{H}_k \mathbf{\Phi}_k^H \mathbf{h}_{k,\ell} \in \mathbb{C}^M$ between the $M$-antenna BS
and the $\ell$-th blocked UE served through the $k$-th RIS. -/
noncomputable def effectiveBlockedChannel {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) : Fin M → ℂ :=
  (H_k * (risDiagMatrix φ_k)ᴴ).mulVec h_kl

theorem effectiveBlockedChannel_def {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) :
    effectiveBlockedChannel H_k φ_k h_kl = (H_k * (risDiagMatrix φ_k)ᴴ).mulVec h_kl := by rfl

@[simp]
theorem effectiveBlockedChannel_apply {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) (m : Fin M) :
    effectiveBlockedChannel H_k φ_k h_kl m =
      ∑ i : Fin N, H_k m i * (star (risPhaseFactor (φ_k i)) * h_kl i) := by
  simp [effectiveBlockedChannel, Matrix.mulVec, dotProduct, risDiagMatrix_conjTranspose,
    Matrix.mul_diagonal, mul_assoc]

/-- Adjoint channel identity: the effective channel pairing $\mathbf{g}_{k,\ell}^H \mathbf{w}$
equals the cascaded RIS reflection pairing $\mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H
\mathbf{w}$. -/
theorem vecPairing_effectiveBlockedChannel {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) (w : Fin M → ℂ) :
    vecPairing (effectiveBlockedChannel H_k φ_k h_kl) w =
      vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec w) := by
  rw [vecPairing_mulVec h_kl (risDiagMatrix φ_k * H_kᴴ) w, effectiveBlockedChannel_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-! ### Received Downlink Signals: Equations (1) and (2) -/

/-- Desired signal component $\mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H
\mathbf{w}_{b,k,\ell} x_{b,k,\ell}$ at the $\ell$-th blocked UE connected to the $k$-th RIS
(first term of Eq. (1), `eq_block_sig`). -/
noncomputable def blockedDesiredSignal {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) (w_bkl : Fin M → ℂ) (x_bkl : ℂ) : ℂ :=
  vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec w_bkl) * x_bkl

theorem blockedDesiredSignal_def {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ) (w_bkl : Fin M → ℂ) (x_bkl : ℂ) :
    blockedDesiredSignal H_k φ_k h_kl w_bkl x_bkl =
      vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec w_bkl) * x_bkl := by rfl

/-- Inter-RIS interference component
$\sum_{m \neq k} \sum_{i=1}^{L_m} \mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H
\mathbf{w}_{b,m,i} x_{b,m,i}$ at the $\ell$-th blocked UE connected to the $k$-th RIS (second term
of Eq. (1), `eq_block_sig`). -/
noncomputable def blockedInterRisInterference {K M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (k : Fin K) : ℂ :=
  ∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m),
    vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i)) * x_b m i

theorem blockedInterRisInterference_def {K M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (k : Fin K) :
    blockedInterRisInterference H_k φ_k h_kl w_b x_b k =
      ∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m),
        vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i)) * x_b m i := by rfl

/-- Intra-RIS interference component
$\sum_{i \neq \ell} \mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H \mathbf{w}_{b,k,i}
x_{b,k,i}$ at the $\ell$-th blocked UE connected to the $k$-th RIS (third term of Eq. (1),
`eq_block_sig`). -/
noncomputable def blockedIntraRisInterference {K M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) : ℂ :=
  ∑ i ∈ Finset.univ.erase ℓ,
    vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i)) * x_b k i

theorem blockedIntraRisInterference_def {K M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    blockedIntraRisInterference H_k φ_k h_kl w_b x_b k ℓ =
      ∑ i ∈ Finset.univ.erase ℓ,
        vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i)) * x_b k i := by rfl

/-- Direct-UE interference component
$\sum_{n=1}^{U_d} \mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H \mathbf{w}_{d,n} x_{d,n}$
at the $\ell$-th blocked UE connected to the $k$-th RIS (fourth term of Eq. (1),
`eq_block_sig`). -/
noncomputable def blockedDirectInterference {U_d M N : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) : ℂ :=
  ∑ n : Fin U_d,
    vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n)) * x_d n

theorem blockedDirectInterference_def {U_d M N : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) :
    blockedDirectInterference H_k φ_k h_kl w_d x_d =
      ∑ n : Fin U_d,
        vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n)) * x_d n := by rfl

/-- Received signal $y_{b,k,\ell}$ at the $\ell$-th blocked UE connected to the $k$-th RIS
(Eq. (1), `eq_block_sig`, `Zeinalpour_WCL2022-1976.tex:374-380`). -/
noncomputable def blockedReceivedSignal {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_bkl : ℂ) (k : Fin K) (ℓ : Fin (L k)) : ℂ :=
  blockedDesiredSignal (H k) (φ k) (h_b k ℓ) (w_b k ℓ) (x_b k ℓ) +
    blockedInterRisInterference (H k) (φ k) (h_b k ℓ) w_b x_b k +
    blockedIntraRisInterference (H k) (φ k) (h_b k ℓ) w_b x_b k ℓ +
    blockedDirectInterference (H k) (φ k) (h_b k ℓ) w_d x_d +
    z_bkl

theorem blockedReceivedSignal_def {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_bkl : ℂ) (k : Fin K) (ℓ : Fin (L k)) :
    blockedReceivedSignal H φ h_b w_b x_b w_d x_d z_bkl k ℓ =
      blockedDesiredSignal (H k) (φ k) (h_b k ℓ) (w_b k ℓ) (x_b k ℓ) +
        blockedInterRisInterference (H k) (φ k) (h_b k ℓ) w_b x_b k +
        blockedIntraRisInterference (H k) (φ k) (h_b k ℓ) w_b x_b k ℓ +
        blockedDirectInterference (H k) (φ k) (h_b k ℓ) w_d x_d +
        z_bkl := by rfl

/-- Total downlink baseband signal vector transmitted across the $M$ BS antennas:
$\mathbf{x}_{\mathrm{BS}} = \sum_{m=1}^K \sum_{i=1}^{L_m} \mathbf{w}_{b,m,i} x_{b,m,i} +
\sum_{n=1}^{U_d} \mathbf{w}_{d,n} x_{d,n} \in \mathbb{C}^M$. -/
noncomputable def totalTransmittedSignal {K U_d M : ℕ} {L : Fin K → ℕ}
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) : Fin M → ℂ :=
  fun a ↦
    (∑ m : Fin K, ∑ i : Fin (L m), w_b m i a * x_b m i) +
      (∑ n : Fin U_d, w_d n a * x_d n)

theorem totalTransmittedSignal_def {K U_d M : ℕ} {L : Fin K → ℕ}
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) (a : Fin M) :
    totalTransmittedSignal w_b x_b w_d x_d a =
      (∑ m : Fin K, ∑ i : Fin (L m), w_b m i a * x_b m i) +
        (∑ n : Fin U_d, w_d n a * x_d n) := by rfl

private lemma vecPairing_totalTransmittedSignal {K U_d M : ℕ} {L : Fin K → ℕ}
    (g : Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) :
    vecPairing g (totalTransmittedSignal w_b x_b w_d x_d) =
      (∑ m : Fin K, ∑ i : Fin (L m), vecPairing g (w_b m i) * x_b m i) +
        (∑ n : Fin U_d, vecPairing g (w_d n) * x_d n) := by
  have h_add :
      totalTransmittedSignal w_b x_b w_d x_d =
        (fun a ↦ ∑ m : Fin K, ∑ i : Fin (L m), w_b m i a * x_b m i) +
          (fun a ↦ ∑ n : Fin U_d, w_d n a * x_d n) := by
    ext a
    rfl
  rw [h_add, vecPairing_add_right]
  congr 1
  · rw [vecPairing_sum_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [vecPairing_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact vecPairing_smul_right g (w_b m i) (x_b m i)
  · rw [vecPairing_sum_right]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact vecPairing_smul_right g (w_d n) (x_d n)

/-- The decomposed blocked-UE received signal in Eq. (1) (`eq_block_sig`) equals the cascaded
channel response $\mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H$ applied to the total BS
transmitted vector plus additive noise $z_{b,k,\ell}$. -/
theorem blockedReceivedSignal_eq_totalTransmitted {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_b : ∀ k : Fin K, Fin (L k) → Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_bkl : ℂ) (k : Fin K) (ℓ : Fin (L k)) :
    blockedReceivedSignal H φ h_b w_b x_b w_d x_d z_bkl k ℓ =
      vecPairing (h_b k ℓ)
        ((risDiagMatrix (φ k) * (H k)ᴴ).mulVec (totalTransmittedSignal w_b x_b w_d x_d)) +
        z_bkl := by
  let g := (risDiagMatrix (φ k) * (H k)ᴴ)ᴴ.mulVec (h_b k ℓ)
  have hg : ∀ w : Fin M → ℂ,
      vecPairing (h_b k ℓ) ((risDiagMatrix (φ k) * (H k)ᴴ).mulVec w) = vecPairing g w :=
    fun w ↦ vecPairing_mulVec (h_b k ℓ) (risDiagMatrix (φ k) * (H k)ᴴ) w
  rw [hg (totalTransmittedSignal w_b x_b w_d x_d),
    vecPairing_totalTransmittedSignal g w_b x_b w_d x_d]
  simp only [← hg]
  let f : (Fin M → ℂ) → ℂ :=
    fun w ↦ vecPairing (h_b k ℓ) ((risDiagMatrix (φ k) * (H k)ᴴ).mulVec w)
  have h_split_m :
      (∑ m : Fin K, ∑ i : Fin (L m), f (w_b m i) * x_b m i) =
        (∑ i : Fin (L k), f (w_b k i) * x_b k i) +
          ∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m), f (w_b m i) * x_b m i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h_split_i :
      (∑ i : Fin (L k), f (w_b k i) * x_b k i) =
        f (w_b k ℓ) * x_b k ℓ +
          ∑ i ∈ Finset.univ.erase ℓ, f (w_b k i) * x_b k i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
  change blockedReceivedSignal H φ h_b w_b x_b w_d x_d z_bkl k ℓ =
    ((∑ m : Fin K, ∑ i : Fin (L m), f (w_b m i) * x_b m i) +
      (∑ n : Fin U_d, f (w_d n) * x_d n)) + z_bkl
  rw [h_split_m, h_split_i]
  simp only [blockedReceivedSignal_def, blockedDesiredSignal_def,
    blockedInterRisInterference_def, blockedIntraRisInterference_def,
    blockedDirectInterference_def, f]
  ring

/-- Desired signal component $\mathbf{h}_{d,u}^H \mathbf{w}_{d,u} x_{d,u}$ at the $u$-th direct UE
(first term of Eq. (2), `eq_direct_sig`). -/
noncomputable def directDesiredSignal {M : ℕ} (h_du w_du : Fin M → ℂ) (x_du : ℂ) : ℂ :=
  vecPairing h_du w_du * x_du

theorem directDesiredSignal_def {M : ℕ} (h_du w_du : Fin M → ℂ) (x_du : ℂ) :
    directDesiredSignal h_du w_du x_du = vecPairing h_du w_du * x_du := by rfl

/-- Inter-direct-UE interference component
$\sum_{n \neq u} \mathbf{h}_{d,u}^H \mathbf{w}_{d,n} x_{d,n}$ at the $u$-th direct UE (second term
of Eq. (2), `eq_direct_sig`). -/
noncomputable def directInterDirectInterference {U_d M : ℕ} (h_du : Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) (u : Fin U_d) : ℂ :=
  ∑ n ∈ Finset.univ.erase u, vecPairing h_du (w_d n) * x_d n

theorem directInterDirectInterference_def {U_d M : ℕ} (h_du : Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ) (u : Fin U_d) :
    directInterDirectInterference h_du w_d x_d u =
      ∑ n ∈ Finset.univ.erase u, vecPairing h_du (w_d n) * x_d n := by rfl

/-- Blocked-UE interference component
$\sum_{m=1}^K \sum_{\ell=1}^{L_m} \mathbf{h}_{d,u}^H \mathbf{w}_{b,m,\ell} x_{b,m,\ell}$ at the
$u$-th direct UE (third term of Eq. (2), `eq_direct_sig`). -/
noncomputable def directBlockedInterference {K M : ℕ} {L : Fin K → ℕ} (h_du : Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ) : ℂ :=
  ∑ m : Fin K, ∑ ℓ : Fin (L m), vecPairing h_du (w_b m ℓ) * x_b m ℓ

theorem directBlockedInterference_def {K M : ℕ} {L : Fin K → ℕ} (h_du : Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ) :
    directBlockedInterference h_du w_b x_b =
      ∑ m : Fin K, ∑ ℓ : Fin (L m), vecPairing h_du (w_b m ℓ) * x_b m ℓ := by rfl

/-- Received signal $y_{d,u}$ at the $u$-th direct UE (Eq. (2), `eq_direct_sig`,
`Zeinalpour_WCL2022-1976.tex:382-384`). -/
noncomputable def directReceivedSignal {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_d : Fin U_d → Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_du : ℂ) (u : Fin U_d) : ℂ :=
  directDesiredSignal (h_d u) (w_d u) (x_d u) +
    directInterDirectInterference (h_d u) w_d x_d u +
    directBlockedInterference (h_d u) w_b x_b +
    z_du

theorem directReceivedSignal_def {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_d : Fin U_d → Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_du : ℂ) (u : Fin U_d) :
    directReceivedSignal h_d w_b x_b w_d x_d z_du u =
      directDesiredSignal (h_d u) (w_d u) (x_d u) +
        directInterDirectInterference (h_d u) w_d x_d u +
        directBlockedInterference (h_d u) w_b x_b +
        z_du := by rfl

/-- The decomposed direct-UE received signal in Eq. (2) (`eq_direct_sig`) equals the direct channel
response $\mathbf{h}_{d,u}^H$ applied to the total BS transmitted vector plus additive noise
$z_{d,u}$. -/
theorem directReceivedSignal_eq_totalTransmitted {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_d : Fin U_d → Fin M → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (x_b : ∀ m : Fin K, Fin (L m) → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (x_d : Fin U_d → ℂ)
    (z_du : ℂ) (u : Fin U_d) :
    directReceivedSignal h_d w_b x_b w_d x_d z_du u =
      vecPairing (h_d u) (totalTransmittedSignal w_b x_b w_d x_d) + z_du := by
  rw [vecPairing_totalTransmittedSignal (h_d u) w_b x_b w_d x_d]
  have h_split :
      (∑ n : Fin U_d, vecPairing (h_d u) (w_d n) * x_d n) =
        vecPairing (h_d u) (w_d u) * x_d u +
          ∑ n ∈ Finset.univ.erase u, vecPairing (h_d u) (w_d n) * x_d n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  rw [h_split]
  simp only [directReceivedSignal_def, directDesiredSignal_def,
    directInterDirectInterference_def, directBlockedInterference_def]
  ring

/-! ### SINR and Interference Power: Equations (3) and (4) -/

/-- Total interference power $\mathcal{I}_{b,k,\ell}$ at the $\ell$-th blocked UE connected to the
$k$-th RIS (Eq. (3), `SINR`, `Zeinalpour_WCL2022-1976.tex:390-391`). -/
noncomputable def blockedInterferencePower {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) : ℝ :=
  (∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m),
      ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i))‖ ^ 2) +
    (∑ i ∈ Finset.univ.erase ℓ,
      ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i))‖ ^ 2) +
    (∑ n : Fin U_d,
      ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n))‖ ^ 2)

theorem blockedInterferencePower_def {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ =
      (∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m),
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i))‖ ^ 2) +
        (∑ i ∈ Finset.univ.erase ℓ,
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i))‖ ^ 2) +
        (∑ n : Fin U_d,
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n))‖ ^ 2) := by rfl

theorem blockedInterferencePower_nonneg {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (ℓ : Fin (L k)) :
    0 ≤ blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ := by
  rw [blockedInterferencePower_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR}_{b,k,\ell}$ of the $\ell$-th blocked UE
connected to the $k$-th RIS (Eq. (3), `SINR`, `Zeinalpour_WCL2022-1976.tex:388-391`). -/
noncomputable def blockedSINR {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k)) : ℝ :=
  ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k ℓ))‖ ^ 2 /
    (blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ + σ_sq)

theorem blockedSINR_def {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k)) :
    blockedSINR H_k φ_k h_kl w_b w_d σ_sq k ℓ =
      ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k ℓ))‖ ^ 2 /
        (blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ + σ_sq) := by rfl

theorem blockedSINR_nonneg {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) (ℓ : Fin (L k)) :
    0 ≤ blockedSINR H_k φ_k h_kl w_b w_d σ_sq k ℓ := by
  rw [blockedSINR_def]
  have hI := blockedInterferencePower_nonneg H_k φ_k h_kl w_b w_d k ℓ
  positivity

/-- When all interfering beamforming vectors are orthogonal to the effective channel of blocked UE
$(k,\ell)$, the interference power $\mathcal{I}_{b,k,\ell}$ vanishes and $\mathrm{SINR}_{b,k,\ell}$
reduces to $|\mathbf{h}_{k,\ell}^H \mathbf{\Phi}_k \mathbf{H}_k^H \mathbf{w}_{b,k,\ell}|^2 /
\sigma_{k,\ell}^2$. -/
theorem blockedSINR_of_zero_interference {K U_d M N : ℕ} {L : Fin K → ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (φ_k : Fin N → ℝ) (h_kl : Fin N → ℂ)
    (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ) (w_d : Fin U_d → Fin M → ℂ)
    (σ_sq : ℝ) (k : Fin K) (ℓ : Fin (L k))
    (h_inter_ris : ∀ m : Fin K, m ≠ k → ∀ i : Fin (L m),
      vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i)) = 0)
    (h_intra_ris : ∀ i : Fin (L k), i ≠ ℓ →
      vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i)) = 0)
    (h_direct : ∀ n : Fin U_d,
      vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n)) = 0) :
    blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ = 0 ∧
      blockedSINR H_k φ_k h_kl w_b w_d σ_sq k ℓ =
        ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k ℓ))‖ ^ 2 / σ_sq := by
  have hI : blockedInterferencePower H_k φ_k h_kl w_b w_d k ℓ = 0 := by
    rw [blockedInterferencePower_def]
    have h1 :
        (∑ m ∈ Finset.univ.erase k, ∑ i : Fin (L m),
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b m i))‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      rw [h_inter_ris m (Finset.ne_of_mem_erase hm) i, norm_zero, sq, mul_zero]
    have h2 :
        (∑ i ∈ Finset.univ.erase ℓ,
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_b k i))‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [h_intra_ris i (Finset.ne_of_mem_erase hi), norm_zero, sq, mul_zero]
    have h3 :
        (∑ n : Fin U_d,
          ‖vecPairing h_kl ((risDiagMatrix φ_k * H_kᴴ).mulVec (w_d n))‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [h_direct n, norm_zero, sq, mul_zero]
    linarith
  refine ⟨hI, ?_⟩
  rw [blockedSINR_def, hI, zero_add]

/-- Total interference power at the $u$-th direct UE (denominator of Eq. (4), `SINR`,
`Zeinalpour_WCL2022-1976.tex:395-397`). -/
noncomputable def directInterferencePower {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (u : Fin U_d) : ℝ :=
  (∑ n ∈ Finset.univ.erase u, ‖vecPairing h_du (w_d n)‖ ^ 2) +
    (∑ m : Fin K, ∑ ℓ : Fin (L m), ‖vecPairing h_du (w_b m ℓ)‖ ^ 2)

theorem directInterferencePower_def {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (u : Fin U_d) :
    directInterferencePower h_du w_b w_d u =
      (∑ n ∈ Finset.univ.erase u, ‖vecPairing h_du (w_d n)‖ ^ 2) +
        (∑ m : Fin K, ∑ ℓ : Fin (L m), ‖vecPairing h_du (w_b m ℓ)‖ ^ 2) := by rfl

theorem directInterferencePower_nonneg {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (u : Fin U_d) :
    0 ≤ directInterferencePower h_du w_b w_d u := by
  rw [directInterferencePower_def]
  refine add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR}_{d,u}$ of the $u$-th direct UE
(Eq. (4), `SINR`, `Zeinalpour_WCL2022-1976.tex:394-397`). -/
noncomputable def directSINR {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (σ_u_sq : ℝ) (u : Fin U_d) : ℝ :=
  ‖vecPairing h_du (w_d u)‖ ^ 2 / (directInterferencePower h_du w_b w_d u + σ_u_sq)

theorem directSINR_def {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (σ_u_sq : ℝ) (u : Fin U_d) :
    directSINR h_du w_b w_d σ_u_sq u =
      ‖vecPairing h_du (w_d u)‖ ^ 2 / (directInterferencePower h_du w_b w_d u + σ_u_sq) := by rfl

theorem directSINR_nonneg {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) {σ_u_sq : ℝ} (hσ : 0 < σ_u_sq) (u : Fin U_d) :
    0 ≤ directSINR h_du w_b w_d σ_u_sq u := by
  rw [directSINR_def]
  have hI := directInterferencePower_nonneg h_du w_b w_d u
  positivity

/-- When all interfering beamforming vectors are orthogonal to $\mathbf{h}_{d,u}$, the direct-UE
interference power vanishes and $\mathrm{SINR}_{d,u}$ reduces to $|\mathbf{h}_{d,u}^H
\mathbf{w}_{d,u}|^2 / \sigma_u^2$. -/
theorem directSINR_of_zero_interference {K U_d M : ℕ} {L : Fin K → ℕ}
    (h_du : Fin M → ℂ) (w_b : ∀ m : Fin K, Fin (L m) → Fin M → ℂ)
    (w_d : Fin U_d → Fin M → ℂ) (σ_u_sq : ℝ) (u : Fin U_d)
    (h_direct : ∀ n : Fin U_d, n ≠ u → vecPairing h_du (w_d n) = 0)
    (h_blocked : ∀ m : Fin K, ∀ ℓ : Fin (L m), vecPairing h_du (w_b m ℓ) = 0) :
    directInterferencePower h_du w_b w_d u = 0 ∧
      directSINR h_du w_b w_d σ_u_sq u = ‖vecPairing h_du (w_d u)‖ ^ 2 / σ_u_sq := by
  have hI : directInterferencePower h_du w_b w_d u = 0 := by
    rw [directInterferencePower_def]
    have h1 : (∑ n ∈ Finset.univ.erase u, ‖vecPairing h_du (w_d n)‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [h_direct n (Finset.ne_of_mem_erase hn), norm_zero, sq, mul_zero]
    have h2 : (∑ m : Fin K, ∑ ℓ : Fin (L m), ‖vecPairing h_du (w_b m ℓ)‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [h_blocked m ℓ, norm_zero, sq, mul_zero]
    linarith
  refine ⟨hI, ?_⟩
  rw [directSINR_def, hI, zero_add]

/-! ### Algorithm 1: User Scheduling and RIS Assignment -/

/-- Received power of candidate UE $u$ under mode $m \in \mathrm{Option}\ (\mathrm{Fin}\ K)$,
where `none` corresponds to direct BS transmission with all RISs turned off (Step 4, `powBS`) and
`some k` corresponds to transmission with the $k$-th RIS turned on (Step 7, `powIRS`). -/
def ueModePower {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) : Option (Fin K) → ℝ
  | none => P_BS u
  | some k => P_RIS u k

@[simp]
theorem ueModePower_none {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ) (u : Fin U) :
    ueModePower P_BS P_RIS u none = P_BS u := by rfl

@[simp]
theorem ueModePower_some {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) (k : Fin K) :
    ueModePower P_BS P_RIS u (some k) = P_RIS u k := by rfl

/-- Maximum received power of candidate UE $u$ across direct BS transmission (`powBS`) and all $K$
single-RIS transmissions (`powIRS`) in Algorithm 1 (`alg1`). -/
noncomputable def ueMaxPower {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) : ℝ :=
  Finset.sup' Finset.univ ⟨none, Finset.mem_univ _⟩ (ueModePower P_BS P_RIS u)

theorem ueMaxPower_def {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) :
    ueMaxPower P_BS P_RIS u =
      Finset.sup' Finset.univ ⟨none, Finset.mem_univ _⟩ (ueModePower P_BS P_RIS u) := by rfl

theorem le_ueMaxPower {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) (m : Option (Fin K)) :
    ueModePower P_BS P_RIS u m ≤ ueMaxPower P_BS P_RIS u :=
  Finset.le_sup' (ueModePower P_BS P_RIS u) (Finset.mem_univ m)

theorem exists_mode_eq_ueMaxPower {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (u : Fin U) :
    ∃ m : Option (Fin K), ueModePower P_BS P_RIS u m = ueMaxPower P_BS P_RIS u := by
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_mem_eq_sup' ⟨none, Finset.mem_univ _⟩ (ueModePower P_BS P_RIS u)
  exact ⟨m, hm.symm⟩

/-- An assignment `assign : Fin U → Option (Fin K)` satisfies Footnote 1 of Algorithm 1 (`alg1`)
if each UE is assigned to the transmission mode (direct BS or maximizing RIS $k \in \mathcal{K}$)
that achieves its maximum received power. -/
def IsOptimalModeAssignment {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (assign : Fin U → Option (Fin K)) : Prop :=
  ∀ u : Fin U, ueModePower P_BS P_RIS u (assign u) = ueMaxPower P_BS P_RIS u

@[simp]
theorem isOptimalModeAssignment_iff {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (assign : Fin U → Option (Fin K)) :
    IsOptimalModeAssignment P_BS P_RIS assign ↔
      ∀ u : Fin U, ueModePower P_BS P_RIS u (assign u) = ueMaxPower P_BS P_RIS u := Iff.rfl

/-- Canonical mode assignment selecting for each UE a mode (direct BS or RIS $k$) that maximizes
its received power across Steps 4 (`powBS`) and 7 (`powIRS`) of Algorithm 1. -/
noncomputable def optimalModeAssignment {U K : ℕ} (P_BS : Fin U → ℝ)
    (P_RIS : Fin U → Fin K → ℝ) (u : Fin U) : Option (Fin K) :=
  (exists_mode_eq_ueMaxPower P_BS P_RIS u).choose

theorem optimalModeAssignment_spec {U K : ℕ} (P_BS : Fin U → ℝ)
    (P_RIS : Fin U → Fin K → ℝ) :
    IsOptimalModeAssignment P_BS P_RIS (optimalModeAssignment P_BS P_RIS) :=
  fun u ↦ (exists_mode_eq_ueMaxPower P_BS P_RIS u).choose_spec

/-- The set of candidate UEs whose maximum received power strictly exceeds $p_{\min}$ (Step 10 of
Algorithm 1, `alg1`). -/
noncomputable def eligibleUEs {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (p_min : ℝ) : Finset (Fin U) :=
  Finset.univ.filter fun u ↦ p_min < ueMaxPower P_BS P_RIS u

@[simp]
theorem mem_eligibleUEs_iff {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (p_min : ℝ) (u : Fin U) :
    u ∈ eligibleUEs P_BS P_RIS p_min ↔ p_min < ueMaxPower P_BS P_RIS u := by
  simp [eligibleUEs]

/-- Specification of a valid output `(S, assign)` of Algorithm 1 (`alg1`, lines 399–423 and
Footnote 1):
1. Every scheduled UE $u \in S$ has maximum received power $> p_{\min}$;
2. The number of scheduled UEs is $\min(U_{\max}, |\text{eligible UEs}|) \le U_{\max}$;
3. Every scheduled UE $u \in S$ has maximum received power at least that of any unscheduled
   candidate UE $v \notin S$ (Footnote 1 highest receive power selection);
4. Every UE is assigned to the transmission mode (direct BS or RIS $k$) maximizing its received
   power (Footnote 1 RIS assignment). -/
structure IsAlgorithm1Schedule {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (U_max : ℕ) (p_min : ℝ) (S : Finset (Fin U))
    (assign : Fin U → Option (Fin K)) : Prop where
  /-- Every scheduled UE satisfies the minimum power requirement $p_{\min}$. -/
  subset_eligible : S ⊆ eligibleUEs P_BS P_RIS p_min
  /-- Up to $U_{\max}$ eligible UEs are scheduled. -/
  card_eq : S.card = min U_max (eligibleUEs P_BS P_RIS p_min).card
  /-- Scheduled UEs have the highest maximum receive powers among all eligible UEs. -/
  highest_power : ∀ u ∈ S, ∀ v ∈ eligibleUEs P_BS P_RIS p_min, v ∉ S →
    ueMaxPower P_BS P_RIS v ≤ ueMaxPower P_BS P_RIS u
  /-- Each UE is assigned to the mode (BS or RIS $k$) maximizing its receive power. -/
  optimal_assign : IsOptimalModeAssignment P_BS P_RIS assign

theorem IsAlgorithm1Schedule.card_le_umax {U K : ℕ}
    {P_BS : Fin U → ℝ} {P_RIS : Fin U → Fin K → ℝ} {U_max : ℕ} {p_min : ℝ}
    {S : Finset (Fin U)} {assign : Fin U → Option (Fin K)}
    (h : IsAlgorithm1Schedule P_BS P_RIS U_max p_min S assign) :
    S.card ≤ U_max := by
  rw [h.card_eq]
  exact Nat.min_le_left _ _

theorem IsAlgorithm1Schedule.power_gt_pmin {U K : ℕ}
    {P_BS : Fin U → ℝ} {P_RIS : Fin U → Fin K → ℝ} {U_max : ℕ} {p_min : ℝ}
    {S : Finset (Fin U)} {assign : Fin U → Option (Fin K)}
    (h : IsAlgorithm1Schedule P_BS P_RIS U_max p_min S assign)
    {u : Fin U} (hu : u ∈ S) :
    p_min < ueModePower P_BS P_RIS u (assign u) := by
  rw [h.optimal_assign u]
  exact (mem_eligibleUEs_iff P_BS P_RIS p_min u).mp (h.subset_eligible hu)

private lemma exists_top_subset_of_finset {α : Type*}
    (E : Finset α) (f : α → ℝ) (k : ℕ) :
    ∃ S : Finset α, S ⊆ E ∧ S.card = min k E.card ∧
      ∀ u ∈ S, ∀ v ∈ E, v ∉ S → f v ≤ f u := by
  classical
  induction k generalizing E with
  | zero =>
    refine ⟨∅, Finset.empty_subset E, by simp, ?_⟩
    intro u hu
    exact False.elim (Finset.notMem_empty u hu)
  | succ k ih =>
    by_cases hE : E.Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := E.exists_max_image f hE
      obtain ⟨S', hS'_sub, hS'_card, hS'_top⟩ := ih (E.erase u₀)
      refine ⟨insert u₀ S', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu₀
        · exact Finset.mem_of_mem_erase (hS'_sub hx')
      · have hnot : u₀ ∉ S' := fun h ↦ (Finset.notMem_erase u₀ E) (hS'_sub h)
        rw [Finset.card_insert_of_notMem hnot, hS'_card, Finset.card_erase_of_mem hu₀]
        have hpos : 0 < E.card := Finset.Nonempty.card_pos hE
        omega
      · intro u hu v hv hv_not
        have hv_ne : v ≠ u₀ := fun h ↦ hv_not (h ▸ Finset.mem_insert_self u₀ S')
        have hv_erase : v ∈ E.erase u₀ := Finset.mem_erase.mpr ⟨hv_ne, hv⟩
        have hv_not_S' : v ∉ S' := fun h ↦ hv_not (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hmax v hv
        · exact hS'_top u hu' v hv_erase hv_not_S'
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩
      intro u hu
      exact False.elim (Finset.notMem_empty u hu)

/-- Existence of a valid scheduled UE set and RIS assignment satisfying Algorithm 1 (`alg1`,
lines 399–423 and Footnote 1). -/
theorem exists_algorithm1Schedule {U K : ℕ} (P_BS : Fin U → ℝ) (P_RIS : Fin U → Fin K → ℝ)
    (U_max : ℕ) (p_min : ℝ) :
    ∃ (S : Finset (Fin U)) (assign : Fin U → Option (Fin K)),
      IsAlgorithm1Schedule P_BS P_RIS U_max p_min S assign := by
  obtain ⟨S, hS_sub, hS_card, hS_top⟩ :=
    exists_top_subset_of_finset (eligibleUEs P_BS P_RIS p_min) (ueMaxPower P_BS P_RIS) U_max
  exact ⟨S, optimalModeAssignment P_BS P_RIS,
    ⟨hS_sub, hS_card, hS_top, optimalModeAssignment_spec P_BS P_RIS⟩⟩

/-- Direct BS-to-UE broadcast receive power $|\mathbf{h}_{d,u}^H \mathbf{w}_{\mathrm{bc}}|^2$
measured when all RISs are turned off (Algorithm 1, Step 4, `powBS`). -/
noncomputable def bsBroadcastReceivePower {M : ℕ} (h_du w_bc : Fin M → ℂ) : ℝ :=
  ‖vecPairing h_du w_bc‖ ^ 2

theorem bsBroadcastReceivePower_def {M : ℕ} (h_du w_bc : Fin M → ℂ) :
    bsBroadcastReceivePower h_du w_bc = ‖vecPairing h_du w_bc‖ ^ 2 := by rfl

/-- RIS-assisted broadcast receive power
$|\mathbf{h}_{k,u}^H \mathbf{\Phi}_k \mathbf{H}_k^H \mathbf{w}_{\mathrm{bc}}|^2$ measured when
only the $k$-th RIS is turned on (Algorithm 1, Step 7, `powIRS`). -/
noncomputable def risBroadcastReceivePower {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_ku : Fin N → ℂ) (w_bc : Fin M → ℂ) : ℝ :=
  ‖vecPairing h_ku ((risDiagMatrix φ_k * H_kᴴ).mulVec w_bc)‖ ^ 2

theorem risBroadcastReceivePower_def {M N : ℕ} (H_k : Matrix (Fin M) (Fin N) ℂ)
    (φ_k : Fin N → ℝ) (h_ku : Fin N → ℂ) (w_bc : Fin M → ℂ) :
    risBroadcastReceivePower H_k φ_k h_ku w_bc =
      ‖vecPairing h_ku ((risDiagMatrix φ_k * H_kᴴ).mulVec w_bc)‖ ^ 2 := by rfl

/-- Instantiation of Algorithm 1 (`alg1`) directly on the Section II BS and RIS broadcast channel
receive powers (`powBS` and `powIRS`). -/
theorem exists_algorithm1Schedule_of_channels {U K M N : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (φ : Fin K → Fin N → ℝ)
    (h_ris : Fin U → Fin K → Fin N → ℂ) (h_dir : Fin U → Fin M → ℂ)
    (w_bc : Fin M → ℂ) (U_max : ℕ) (p_min : ℝ) :
    ∃ (S : Finset (Fin U)) (assign : Fin U → Option (Fin K)),
      IsAlgorithm1Schedule
        (fun u ↦ bsBroadcastReceivePower (h_dir u) w_bc)
        (fun u k ↦ risBroadcastReceivePower (H k) (φ k) (h_ris u k) w_bc)
        U_max p_min S assign :=
  exists_algorithm1Schedule _ _ U_max p_min

end Papers.arxiv_2303_04272
