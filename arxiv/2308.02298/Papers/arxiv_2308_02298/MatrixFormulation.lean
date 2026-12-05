module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhu, Yifeng Xiong, Junsheng Mu, Ronghui
   Zhang, Xiaojun Jing, "Efficient Spectrum Sharing Between Coexisting OFDM Radar and Downlink
   Multiuser Communication Systems", arXiv:2308.02298 (v1), https://arxiv.org/abs/2308.02298.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2308_02298.ContinuousReformulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Reformulation of the Continuous Radar-Communication Coexistence Problem

This module formalizes the matrix reformulation from the first half of Section III-B of the paper
(Equations (18)–(20), `\label{R_k}`, `\label{SINR-Re}`, `\label{OP1}`), merging the communication
power variables $w_{n,k}$ and the radar power variables $P_n^r$ into a single $(K+1) \times N$
matrix $\bm{P} = [\bm{w}_1; \dots; \bm{w}_K; \bm{p}^r]$ to avoid alternating optimization between
communication and radar power vectors.

## Main declarations

- `Papers.arxiv_2308_02298.basisRowVec` and `Papers.arxiv_2308_02298.basisColVec`: standard
  basis vectors $\bm{e}_i \in \mathbb{R}^{K+1}$ and $\bm{v}_n \in \mathbb{R}^N$.
- `Papers.arxiv_2308_02298.vecMatrixCol`: bilinear form $\bm{x}^T \bm{P} \bm{v}_n$.
- `Papers.arxiv_2308_02298.alphaVec`, `Papers.arxiv_2308_02298.betaVec`,
  `Papers.arxiv_2308_02298.betaVecVerbatim`, `Papers.arxiv_2308_02298.xiVec`, and
  `Papers.arxiv_2308_02298.gammaVec`: coefficient vectors $\bm{\alpha}_{n,k}$,
  $\bm{\beta}_{n,k}$, $\bm{\xi}_n$, and $\bm{\gamma}_n$.
- `Papers.arxiv_2308_02298.powerMatrix`: combined $(K+1) \times N$ power allocation matrix
  $\bm{P} = [\bm{w}_1; \dots; \bm{w}_K; \bm{p}^r]$.
- `Papers.arxiv_2308_02298.matrixSubcarrierRate`, `Papers.arxiv_2308_02298.matrixUserRate`,
  `Papers.arxiv_2308_02298.matrixSumRate`,
  `Papers.arxiv_2308_02298.matrixAlignedSubcarrierRate`,
  `Papers.arxiv_2308_02298.matrixAlignedUserRate`, and
  `Papers.arxiv_2308_02298.matrixAlignedSumRate`: matrix-form subcarrier, user, and sum rates.
- `Papers.arxiv_2308_02298.matrixRadarSINR`: matrix-form radar receiver SINR.
- `Papers.arxiv_2308_02298.IsMatrixFeasible` and
  `Papers.arxiv_2308_02298.IsMatrixSubcarrierSumFeasible`: verbatim and per-subcarrier-sum
  matrix feasibility predicates for Problem (20).
- `Papers.arxiv_2308_02298.matrixRadarSINR_powerMatrix_eq_relaxedRadarSINR`,
  `Papers.arxiv_2308_02298.isMatrixFeasible_powerMatrix_iff`, and
  `Papers.arxiv_2308_02298.isMatrixSubcarrierSumFeasible_powerMatrix_iff`: equivalences between
  the matrix feasibility conditions of Problem (20) and the continuous relaxed feasibility
  conditions of Problem (8).

## Source correspondence

- `basisRowVec`, `basisColVec`, `alphaVec`, `betaVec`, `xiVec`, `gammaVec`, `powerMatrix`:
  Section III-B (`Main-Sharing_V1.2.tex`, lines 264–273, `arXiv:2308.02298v1`).
- `matrixSubcarrierRate`, `matrixUserRate`, `matrixAlignedSubcarrierRate`, and
  `matrixAlignedUserRate`: `\label{R_k}` (Equation (18)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `matrixRadarSINR`: `\label{SINR-Re}` (Equation (19)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `matrixSumRate`, `matrixAlignedSumRate`, `IsMatrixFeasible`, and
  `IsMatrixSubcarrierSumFeasible`: `\label{OP1}` (Problem (20)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02298

open Finset Matrix

section MatrixFormulation

variable {N K : ℕ}

/-- Standard basis vector $\bm{e}_i \in \mathbb{R}^{K+1}$ with $1$ at index $i$ and $0$
elsewhere. -/
def basisRowVec (i : Fin (K + 1)) : Fin (K + 1) → ℝ :=
  fun j ↦ if j = i then 1 else 0

/-- Standard basis vector $\bm{v}_n \in \mathbb{R}^N$ with $1$ at index $n$ and $0$ elsewhere. -/
def basisColVec (n : Fin N) : Fin N → ℝ :=
  fun j ↦ if j = n then 1 else 0

/-- Bilinear evaluation $\bm{x}^T \bm{P} \bm{v}_n$ extracting the inner product of $\bm{x}$ with
column $n$ of the $(K+1) \times N$ matrix $\bm{P}$. -/
def vecMatrixCol (x : Fin (K + 1) → ℝ) (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) : ℝ :=
  x ⬝ᵥ P.mulVec (basisColVec n)

@[simp]
theorem mulVec_basisColVec (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (i : Fin (K + 1)) :
    P.mulVec (basisColVec n) i = P i n := by
  simp [mulVec, dotProduct, basisColVec]

theorem vecMatrixCol_eq (x : Fin (K + 1) → ℝ) (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) :
    vecMatrixCol x P n = ∑ i : Fin (K + 1), x i * P i n := by
  simp [vecMatrixCol, dotProduct]

@[simp]
theorem vecMatrixCol_scale_basisRowVec (c : ℝ) (i : Fin (K + 1))
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) :
    vecMatrixCol (fun j ↦ c * basisRowVec i j) P n = c * P i n := by
  simp [vecMatrixCol_eq, basisRowVec]

/-- Communication signal coefficient vector
$\bm{\alpha}_{n,k} = \frac{h_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_k \in \mathbb{R}^{K+1}$. -/
noncomputable def alphaVec (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (n : Fin N) (k : Fin K) : Fin (K + 1) → ℝ :=
  fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec k.castSucc j

/-- Repaired radar-to-user interference coefficient vector
$\bm{\beta}_{n,k} = \frac{s_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_{K+1} \in \mathbb{R}^{K+1}$
selecting the radar power row $K+1$ of $\bm{P}$. -/
noncomputable def betaVec (s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (n : Fin N) (k : Fin K) : Fin (K + 1) → ℝ :=
  fun j ↦ ((s n k) ^ 2 / (σc k) ^ 2) * basisRowVec (Fin.last K) j

/-- Verbatim printed radar-to-user interference coefficient vector
$\bm{\beta}_{n,k}^{\mathrm{verb}} = \frac{s_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_k \in
\mathbb{R}^{K+1}$. -/
noncomputable def betaVecVerbatim (s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (n : Fin N) (k : Fin K) : Fin (K + 1) → ℝ :=
  fun j ↦ ((s n k) ^ 2 / (σc k) ^ 2) * basisRowVec k.castSucc j

/-- Radar signal coefficient vector
$\bm{\xi}_n = \frac{g_n^2}{\sigma_r^2} \bm{e}_{K+1} \in \mathbb{R}^{K+1}$. -/
noncomputable def xiVec (g : Fin N → ℝ) (σr : ℝ) (n : Fin N) : Fin (K + 1) → ℝ :=
  fun j ↦ ((g n) ^ 2 / σr ^ 2) * basisRowVec (Fin.last K) j

/-- BS-to-radar interference coefficient vector
$\bm{\gamma}_n = [\frac{u_n^2}{\sigma_r^2}, \dots, \frac{u_n^2}{\sigma_r^2}, 0]^T \in
\mathbb{R}^{K+1}$. -/
noncomputable def gammaVec (u : Fin N → ℝ) (σr : ℝ) (n : Fin N) : Fin (K + 1) → ℝ :=
  Fin.lastCases 0 (fun _ ↦ (u n) ^ 2 / σr ^ 2)

/-- Combined $(K+1) \times N$ power allocation matrix
$\bm{P} = [\bm{w}_1; \bm{w}_2; \dots; \bm{w}_K; \bm{p}^r]$ whose first $K$ rows store the
communication power vectors $\bm{w}_k^T$ and whose $(K+1)$-st row stores $(\bm{p}^r)^T$. -/
def powerMatrix (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) : Matrix (Fin (K + 1)) (Fin N) ℝ :=
  Matrix.of (Fin.lastCases pR (fun k n ↦ w n k))

/-- Extracting communication power allocation $w_{n,k} = P_{k, n}$ from $\bm{P}$. -/
def commAllocOfMatrix (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  P k.castSucc n

/-- Extracting radar power allocation $P_n^r = P_{K+1, n}$ from $\bm{P}$. -/
def radarPowerOfMatrix (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) : ℝ :=
  P (Fin.last K) n

@[simp]
theorem powerMatrix_castSucc (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    powerMatrix w pR k.castSucc n = w n k := by
  simp [powerMatrix]

@[simp]
theorem powerMatrix_last (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) :
    powerMatrix w pR (Fin.last K) n = pR n := by
  simp [powerMatrix]

@[simp]
theorem commAllocOfMatrix_powerMatrix (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    commAllocOfMatrix (powerMatrix w pR) = w := by
  ext n k
  simp [commAllocOfMatrix]

@[simp]
theorem radarPowerOfMatrix_powerMatrix (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    radarPowerOfMatrix (powerMatrix w pR) = pR := by
  ext n
  simp [radarPowerOfMatrix]

@[simp]
theorem powerMatrix_commAlloc_radarPower (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    powerMatrix (commAllocOfMatrix P) (radarPowerOfMatrix P) = P := by
  ext i n
  refine Fin.lastCases ?_ ?_ i
  · simp [powerMatrix, radarPowerOfMatrix]
  · intro k
    simp [powerMatrix, commAllocOfMatrix]

@[simp]
theorem vecMatrixCol_alphaVec (h : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    vecMatrixCol (alphaVec h σc n k) P n =
      ((h n k) ^ 2 / (σc k) ^ 2) * P k.castSucc n :=
  vecMatrixCol_scale_basisRowVec _ _ _ _

@[simp]
theorem vecMatrixCol_betaVec (s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    vecMatrixCol (betaVec s σc n k) P n =
      ((s n k) ^ 2 / (σc k) ^ 2) * P (Fin.last K) n :=
  vecMatrixCol_scale_basisRowVec _ _ _ _

@[simp]
theorem vecMatrixCol_betaVecVerbatim (s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    vecMatrixCol (betaVecVerbatim s σc n k) P n =
      ((s n k) ^ 2 / (σc k) ^ 2) * P k.castSucc n :=
  vecMatrixCol_scale_basisRowVec _ _ _ _

/-- Counterexample demonstrating that the verbatim definition
$\bm{\beta}_{n,k} = \frac{s_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_k$ yields
$\bm{\beta}_{n,k}^T \bm{P} \bm{v}_n = \frac{s_{n,k}^2}{\sigma_{c,k}^2} w_{n,k}$ rather than the
radar interference term $\frac{s_{n,k}^2}{\sigma_{c,k}^2} P_n^r$ whenever $w_{n,k} \ne P_n^r$ and
$s_{n,k}, \sigma_{c,k} \ne 0$. -/
theorem vecMatrixCol_betaVecVerbatim_ne_radar_term :
    let s : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let σc : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let pR : Fin 1 → ℝ := fun _ ↦ 2
    vecMatrixCol (betaVecVerbatim s σc 0 0) (powerMatrix w pR) 0 ≠
      ((s 0 0) ^ 2 / (σc 0) ^ 2) * pR 0 := by
  dsimp only
  rw [vecMatrixCol_betaVecVerbatim, powerMatrix_castSucc]
  norm_num

@[simp]
theorem vecMatrixCol_xiVec (g : Fin N → ℝ) (σr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) :
    vecMatrixCol (xiVec g σr n) P n = ((g n) ^ 2 / σr ^ 2) * P (Fin.last K) n :=
  vecMatrixCol_scale_basisRowVec _ _ _ _

@[simp]
theorem vecMatrixCol_gammaVec (u : Fin N → ℝ) (σr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) :
    vecMatrixCol (gammaVec u σr n) P n =
      ∑ k : Fin K, ((u n) ^ 2 / σr ^ 2) * P k.castSucc n := by
  rw [vecMatrixCol_eq, Fin.sum_univ_castSucc]
  simp [gammaVec]

/-- Matrix-form radar receiver SINR (Equation (19), `\label{SINR-Re}`):
$\mathrm{SINR}(\bm{P}) =
  \frac{\sum_{n=1}^N \bm{\xi}_n^T \bm{P} \bm{v}_n}{\sum_{n=1}^N (\bm{\gamma}_n^T \bm{P} \bm{v}_n +
  1)}$. -/
noncomputable def matrixRadarSINR (g u : Fin N → ℝ) (σr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : ℝ :=
  (∑ n : Fin N, vecMatrixCol (xiVec g σr n) P n) /
    (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P n + 1))

theorem matrixRadarSINR_def (g u : Fin N → ℝ) (σr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    matrixRadarSINR g u σr P =
      (∑ n : Fin N, vecMatrixCol (xiVec g σr n) P n) /
        (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) P n + 1)) :=
  rfl

/-- The matrix radar SINR (Equation (19)) evaluated at $\bm{P} = \mathrm{powerMatrix}\,w\,pR$
equals the continuous radar SINR (Equation (5)) whenever $\sigma_r \ne 0$. -/
theorem matrixRadarSINR_powerMatrix_eq_relaxedRadarSINR
    (g u : Fin N → ℝ) (σr : ℝ) (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hσr : σr ≠ 0) :
    matrixRadarSINR g u σr (powerMatrix w pR) = relaxedRadarSINR g u σr w pR := by
  rw [matrixRadarSINR_def, relaxedRadarSINR_def]
  have hσr2 : σr ^ 2 ≠ 0 := pow_ne_zero 2 hσr
  have hnum :
      (∑ n : Fin N, vecMatrixCol (xiVec g σr n) (powerMatrix w pR) n) =
        (∑ n : Fin N, (g n) ^ 2 * pR n) / σr ^ 2 := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [vecMatrixCol_xiVec, powerMatrix_last]
    ring
  have hden :
      (∑ n : Fin N, (vecMatrixCol (gammaVec u σr n) (powerMatrix w pR) n + 1)) =
        (∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * w n k) + σr ^ 2)) / σr ^ 2 := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [vecMatrixCol_gammaVec, add_mul, mul_inv_cancel₀ hσr2]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [powerMatrix_castSucc]
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hσr2]

/-- Matrix-form communication rate of user $k$ on subcarrier $n$ (inner summand of Equation (18),
`\label{R_k}`):
$\log_2(1 + \frac{\bm{\alpha}_{n,k}^T \bm{P} \bm{v}_n}{\bm{\beta}_{n,k}^T \bm{P} \bm{v}_n +
  \eta \sum_{i \ne k} \bm{\alpha}_{n,i}^T \bm{P} \bm{v}_n + 1})$. -/
noncomputable def matrixSubcarrierRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + vecMatrixCol (alphaVec h σc n k) P n /
    (vecMatrixCol (betaVec s σc n k) P n +
      η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1))

theorem matrixSubcarrierRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    matrixSubcarrierRate h s σc η P n k =
      Real.logb 2 (1 + vecMatrixCol (alphaVec h σc n k) P n /
        (vecMatrixCol (betaVec s σc n k) P n +
          η * (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) P n) + 1)) :=
  rfl

/-- Matrix-form total rate $R_k(\bm{P})$ of user $k$ across all $N$ subcarriers (Equation (18),
`\label{R_k}`). -/
noncomputable def matrixUserRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, matrixSubcarrierRate h s σc η P n k

theorem matrixUserRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (k : Fin K) :
    matrixUserRate h s σc η P k = ∑ n : Fin N, matrixSubcarrierRate h s σc η P n k :=
  rfl

/-- Matrix-form multiuser sum-rate objective $\sum_{k=1}^K R_k(\bm{P})$ of Problem (20)
(`\label{OP1}`). -/
noncomputable def matrixSumRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : ℝ :=
  ∑ k : Fin K, matrixUserRate h s σc η P k

theorem matrixSumRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    matrixSumRate h s σc η P = ∑ k : Fin K, matrixUserRate h s σc η P k :=
  rfl

/-- When all users share the same channel-to-noise ratio on subcarrier $n$
($\frac{h_{n,i}^2}{\sigma_{c,i}^2} = \frac{h_{n,k}^2}{\sigma_{c,k}^2}$) and $\sigma_{c,k} \ne 0$,
the matrix subcarrier rate in Equation (18) equals the relaxed subcarrier rate in Equation (7). -/
theorem matrixSubcarrierRate_powerMatrix_eq_relaxedSubcarrierRate_of_cnr_eq
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hσ : σc k ≠ 0)
    (hcnr : ∀ i ∈ univ.erase k, (h n i) ^ 2 / (σc i) ^ 2 = (h n k) ^ 2 / (σc k) ^ 2) :
    matrixSubcarrierRate h s σc η (powerMatrix w pR) n k =
      relaxedSubcarrierRate h s σc η w pR n k := by
  rw [matrixSubcarrierRate_def, relaxedSubcarrierRate_def]
  have hσ2 : (σc k) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [vecMatrixCol_alphaVec, vecMatrixCol_betaVec, powerMatrix_castSucc, powerMatrix_last]
  have hpen :
      (∑ i ∈ univ.erase k, vecMatrixCol (alphaVec h σc n i) (powerMatrix w pR) n) =
        (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) / (σc k) ^ 2 := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [vecMatrixCol_alphaVec, powerMatrix_castSucc, hcnr i hi]
    ring
  rw [hpen]
  congr 2
  field_simp [hσ2]

/-- Total user rate equivalence between Equation (18) and Equation (7) when users share equal
channel-to-noise ratio on each subcarrier. -/
theorem matrixUserRate_powerMatrix_eq_relaxedUserRate_of_cnr_eq
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (k : Fin K)
    (hσ : σc k ≠ 0)
    (hcnr : ∀ n, ∀ i ∈ univ.erase k, (h n i) ^ 2 / (σc i) ^ 2 = (h n k) ^ 2 / (σc k) ^ 2) :
    matrixUserRate h s σc η (powerMatrix w pR) k =
      relaxedUserRate h s σc η w pR k := by
  rw [matrixUserRate_def, relaxedUserRate_def]
  refine sum_congr rfl fun n _ ↦ ?_
  exact matrixSubcarrierRate_powerMatrix_eq_relaxedSubcarrierRate_of_cnr_eq
    h s σc η w pR n k hσ (hcnr n)

/-- Multiuser sum-rate equivalence between Problem (20) and Problem (8) when users share equal
channel-to-noise ratio on each subcarrier and $\sigma_{c,k} \ne 0$ for all $k$. -/
theorem matrixSumRate_powerMatrix_eq_relaxedSumRate_of_cnr_eq
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hσ : ∀ k, σc k ≠ 0)
    (hcnr : ∀ n k, ∀ i ∈ univ.erase k, (h n i) ^ 2 / (σc i) ^ 2 = (h n k) ^ 2 / (σc k) ^ 2) :
    matrixSumRate h s σc η (powerMatrix w pR) =
      relaxedSumRate h s σc η w pR := by
  rw [matrixSumRate_def, relaxedSumRate_def]
  refine sum_congr rfl fun k _ ↦ ?_
  exact matrixUserRate_powerMatrix_eq_relaxedUserRate_of_cnr_eq
    h s σc η w pR k (hσ k) (fun n i hi ↦ hcnr n k i hi)

/-- Matrix-form subcarrier rate of user $k$ on subcarrier $n$ weighting row $i \ne k$ by user
$k$'s channel-to-noise ratio $\frac{h_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_i$, matching Equation (7)
for arbitrary heterogeneous channel gains. -/
noncomputable def matrixAlignedSubcarrierRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + vecMatrixCol (alphaVec h σc n k) P n /
    (vecMatrixCol (betaVec s σc n k) P n +
      η * (∑ i ∈ univ.erase k,
        vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) +
      1))

theorem matrixAlignedSubcarrierRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (n : Fin N) (k : Fin K) :
    matrixAlignedSubcarrierRate h s σc η P n k =
      Real.logb 2 (1 + vecMatrixCol (alphaVec h σc n k) P n /
        (vecMatrixCol (betaVec s σc n k) P n +
          η * (∑ i ∈ univ.erase k,
            vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) +
          1)) :=
  rfl

/-- Matrix-form user rate weighting row $i \ne k$ by user $k$'s channel-to-noise ratio
$\frac{h_{n,k}^2}{\sigma_{c,k}^2} \bm{e}_i$, matching Equation (7) for arbitrary heterogeneous
channel gains. -/
noncomputable def matrixAlignedUserRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, matrixAlignedSubcarrierRate h s σc η P n k

theorem matrixAlignedUserRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) (k : Fin K) :
    matrixAlignedUserRate h s σc η P k =
      ∑ n : Fin N, Real.logb 2 (1 + vecMatrixCol (alphaVec h σc n k) P n /
        (vecMatrixCol (betaVec s σc n k) P n +
          η * (∑ i ∈ univ.erase k,
            vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j) P n) +
          1)) :=
  rfl

/-- Repaired matrix-form multiuser sum rate $\sum_{k=1}^K R_k^{\mathrm{aligned}}(\bm{P})$ matching
the continuous relaxed sum rate for arbitrary heterogeneous channel-to-noise ratios. -/
noncomputable def matrixAlignedSumRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : ℝ :=
  ∑ k : Fin K, matrixAlignedUserRate h s σc η P k

theorem matrixAlignedSumRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    matrixAlignedSumRate h s σc η P = ∑ k : Fin K, matrixAlignedUserRate h s σc η P k :=
  rfl

/-- For arbitrary heterogeneous channel gains $h_{n,k}$ and noise variances $\sigma_{c,k}^2 > 0$,
`matrixAlignedSubcarrierRate` evaluated at $\bm{P} = \mathrm{powerMatrix}\,w\,pR$ equals
`relaxedSubcarrierRate`. -/
theorem matrixAlignedSubcarrierRate_powerMatrix_eq_relaxedSubcarrierRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hσ : σc k ≠ 0) :
    matrixAlignedSubcarrierRate h s σc η (powerMatrix w pR) n k =
      relaxedSubcarrierRate h s σc η w pR n k := by
  rw [matrixAlignedSubcarrierRate_def, relaxedSubcarrierRate_def]
  have hσ2 : (σc k) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [vecMatrixCol_alphaVec, vecMatrixCol_betaVec, powerMatrix_castSucc, powerMatrix_last]
  have hpen :
      (∑ i ∈ univ.erase k,
        vecMatrixCol (fun j ↦ ((h n k) ^ 2 / (σc k) ^ 2) * basisRowVec i.castSucc j)
          (powerMatrix w pR) n) =
        (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) / (σc k) ^ 2 := by
    simp_rw [div_eq_mul_inv]
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [vecMatrixCol_scale_basisRowVec, powerMatrix_castSucc]
    ring
  rw [hpen]
  congr 2
  field_simp [hσ2]

/-- For arbitrary heterogeneous channel gains $h_{n,k}$ and noise variances $\sigma_{c,k}^2 > 0$,
`matrixAlignedUserRate` evaluated at $\bm{P} = \mathrm{powerMatrix}\,w\,pR$ equals
`relaxedUserRate`. -/
theorem matrixAlignedUserRate_powerMatrix_eq_relaxedUserRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (k : Fin K)
    (hσ : σc k ≠ 0) :
    matrixAlignedUserRate h s σc η (powerMatrix w pR) k =
      relaxedUserRate h s σc η w pR k := by
  rw [matrixAlignedUserRate, relaxedUserRate_def]
  refine sum_congr rfl fun n _ ↦ ?_
  exact matrixAlignedSubcarrierRate_powerMatrix_eq_relaxedSubcarrierRate
    h s σc η w pR n k hσ

/-- For arbitrary heterogeneous channel gains $h_{n,k}$ and noise variances $\sigma_{c,k}^2 > 0$,
`matrixAlignedSumRate` evaluated at $\bm{P} = \mathrm{powerMatrix}\,w\,pR$ equals
`relaxedSumRate`. -/
theorem matrixAlignedSumRate_powerMatrix_eq_relaxedSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hσ : ∀ k, σc k ≠ 0) :
    matrixAlignedSumRate h s σc η (powerMatrix w pR) =
      relaxedSumRate h s σc η w pR := by
  rw [matrixAlignedSumRate_def, relaxedSumRate_def]
  refine sum_congr rfl fun k _ ↦ ?_
  exact matrixAlignedUserRate_powerMatrix_eq_relaxedUserRate h s σc η w pR k (hσ k)

/-- Counterexample with strictly positive physical parameters showing that when two users have
distinct channel-to-noise ratios
($\frac{h_{n,0}^2}{\sigma_{c,0}^2} = 1 \ne 4 = \frac{h_{n,1}^2}{\sigma_{c,1}^2}$), the penalty
term $\eta \sum_{i \ne k} \bm{\alpha}_{n,i}^T \bm{P} \bm{v}_n$ in Equation (18) differs from the
penalty term $\eta \sum_{i \ne k} \frac{h_{n,k}^2}{\sigma_{c,k}^2} w_{n,i}$ of Equation (7)
($\log_2(7/6) < \log_2(4/3)$). -/
theorem matrixSubcarrierRate_ne_relaxedSubcarrierRate_of_cnr_ne :
    let h : Fin 1 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 2
    let s : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let σc : Fin 2 → ℝ := fun _ ↦ 1
    let η : ℝ := 1
    let w : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let pR : Fin 1 → ℝ := fun _ ↦ 1
    matrixSubcarrierRate h s σc η (powerMatrix w pR) 0 0 ≠
      relaxedSubcarrierRate h s σc η w pR 0 0 := by
  dsimp only
  rw [matrixSubcarrierRate_def, relaxedSubcarrierRate_def]
  have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase0]
  simp only [sum_singleton, vecMatrixCol_alphaVec, vecMatrixCol_betaVec,
    powerMatrix_castSucc, powerMatrix_last]
  norm_num
  intro heq
  have h1 : Real.logb 2 (7 / 6) < Real.logb 2 (4 / 3) :=
    Real.strictMonoOn_logb (by norm_num)
      (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  linarith

/-- Matrix feasibility predicate for Problem (20) (`\label{OP1}`). -/
def IsMatrixFeasible (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : Prop :=
  μ ≤ matrixRadarSINR g u σr P ∧
  (∑ k : Fin K, ∑ n : Fin N, P k.castSucc n) ≤ PcMax ∧
  (∑ n : Fin N, P (Fin.last K) n) ≤ PrMax ∧
  (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n ∧ P k.castSucc n ≤ Pc) ∧
  (∀ n : Fin N, 0 ≤ P (Fin.last K) n ∧ P (Fin.last K) n ≤ Pr)

theorem isMatrixFeasible_def (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr P ↔
      μ ≤ matrixRadarSINR g u σr P ∧
      (∑ k : Fin K, ∑ n : Fin N, P k.castSucc n) ≤ PcMax ∧
      (∑ n : Fin N, P (Fin.last K) n) ≤ PrMax ∧
      (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n ∧ P k.castSucc n ≤ Pc) ∧
      (∀ n : Fin N, 0 ≤ P (Fin.last K) n ∧ P (Fin.last K) n ≤ Pr) :=
  Iff.rfl

/-- Repaired matrix feasibility predicate for Problem (20) (`\label{OP1}`) enforcing the
per-subcarrier total communication power bound $\sum_{k=1}^K P_{k,n} \le P_c$ alongside
$0 \le P_{k,n}$. -/
def IsMatrixSubcarrierSumFeasible (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) : Prop :=
  μ ≤ matrixRadarSINR g u σr P ∧
  (∑ k : Fin K, ∑ n : Fin N, P k.castSucc n) ≤ PcMax ∧
  (∑ n : Fin N, P (Fin.last K) n) ≤ PrMax ∧
  (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n) ∧
  (∀ n : Fin N, ∑ k : Fin K, P k.castSucc n ≤ Pc) ∧
  (∀ n : Fin N, 0 ≤ P (Fin.last K) n ∧ P (Fin.last K) n ≤ Pr)

theorem isMatrixSubcarrierSumFeasible_def (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (P : Matrix (Fin (K + 1)) (Fin N) ℝ) :
    IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P ↔
      μ ≤ matrixRadarSINR g u σr P ∧
      (∑ k : Fin K, ∑ n : Fin N, P k.castSucc n) ≤ PcMax ∧
      (∑ n : Fin N, P (Fin.last K) n) ≤ PrMax ∧
      (∀ (n : Fin N) (k : Fin K), 0 ≤ P k.castSucc n) ∧
      (∀ n : Fin N, ∑ k : Fin K, P k.castSucc n ≤ Pc) ∧
      (∀ n : Fin N, 0 ≤ P (Fin.last K) n ∧ P (Fin.last K) n ≤ Pr) :=
  Iff.rfl

/-- Every matrix allocation satisfying the per-subcarrier sum bound $\sum_{k=1}^K P_{k,n} \le P_c$
and $0 \le P_{k,n}$ automatically satisfies the componentwise bound $0 \le P_{k,n} \le P_c$. -/
theorem IsMatrixSubcarrierSumFeasible.toIsMatrixFeasible
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {P : Matrix (Fin (K + 1)) (Fin N) ℝ}
    (hfeas : IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P) :
    IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr P := by
  rcases hfeas with ⟨hsinr, hPcMax, hPrMax, hPnonneg, hPsum, hPr⟩
  refine ⟨hsinr, hPcMax, hPrMax, fun n k ↦ ⟨hPnonneg n k, ?_⟩, hPr⟩
  exact (single_le_sum (fun i _ ↦ hPnonneg n i) (mem_univ k)).trans (hPsum n)

/-- Conversely, when $P_c^{\max} \le P_c$, the total communication power constraint
$\sum_{k=1}^K \sum_{n=1}^N P_{k,n} \le P_c^{\max}$ implies the per-subcarrier sum bound
$\sum_{k=1}^K P_{k,n} \le P_c$, so `IsMatrixFeasible` and `IsMatrixSubcarrierSumFeasible`
coincide. -/
theorem IsMatrixFeasible.toIsMatrixSubcarrierSumFeasible_of_pcMax_le_pc
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {P : Matrix (Fin (K + 1)) (Fin N) ℝ}
    (hfeas : IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr P)
    (hPc : PcMax ≤ Pc) :
    IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr P := by
  rcases hfeas with ⟨hsinr, hPcMax, hPrMax, hPc_bounds, hPr⟩
  refine ⟨hsinr, hPcMax, hPrMax, fun n k ↦ (hPc_bounds n k).1, fun n ↦ ?_, hPr⟩
  have hswap :
      (∑ k : Fin K, ∑ m : Fin N, P k.castSucc m) =
        ∑ m : Fin N, ∑ k : Fin K, P k.castSucc m :=
    sum_comm
  have hn_le :
      (∑ k : Fin K, P k.castSucc n) ≤ ∑ m : Fin N, ∑ k : Fin K, P k.castSucc m :=
    single_le_sum (fun m _ ↦ sum_nonneg fun k _ ↦ (hPc_bounds m k).1) (mem_univ n)
  linarith

/-- Equivalence of matrix feasibility in Problem (20) (`\label{OP1}`) and continuous relaxed
feasibility in Problem (8) (`\label{Optimization Problem re}`) when $\sigma_r \ne 0$. -/
theorem isMatrixFeasible_powerMatrix_iff
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (hσr : σr ≠ 0) :
    IsMatrixFeasible g u σr μ PcMax PrMax Pc Pr (powerMatrix w pR) ↔
      IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR := by
  rw [isMatrixFeasible_def, isRelaxedFeasible_def]
  simp [matrixRadarSINR_powerMatrix_eq_relaxedRadarSINR g u σr w pR hσr]

/-- Equivalence of repaired per-subcarrier-sum matrix feasibility in Problem (20) and repaired
continuous relaxed feasibility in Problem (8) when $\sigma_r \ne 0$. -/
theorem isMatrixSubcarrierSumFeasible_powerMatrix_iff
    (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (hσr : σr ≠ 0) :
    IsMatrixSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr (powerMatrix w pR) ↔
      IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR := by
  rw [isMatrixSubcarrierSumFeasible_def, isRelaxedSubcarrierSumFeasible_def]
  simp [matrixRadarSINR_powerMatrix_eq_relaxedRadarSINR g u σr w pR hσr]

end MatrixFormulation

end Papers.arxiv_2308_02298
