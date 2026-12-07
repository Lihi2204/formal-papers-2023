module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Vlachos, Aryan Kaushik, Yonina C.
   Eldar, George C. Alexandropoulos, "Time-Domain Channel Estimation for Extremely Large MIMO
   THz Communication Systems Under Dual-Wideband Fading Conditions", arXiv:2310.14745 (v2),
   https://arxiv.org/abs/2310.14745. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14745.ChannelModel
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Time-Domain Matrix Factorization and Beamspace Decomposition (Propositions 1 and 2)

This module formalizes Proposition 1 and Proposition 2 of `arXiv:2310.14745v2`, establishing:
1. The Kronecker and block-diagonal input-output factorization
   $\mathbf{Y} = \mathbf{H}\mathbf{\Phi}\mathbf{E} + \mathbf{N}$ separating the effective
   multipath channel matrix $\mathbf{H}$ from the binary delay-shift matrix $\mathbf{E}$
   (Section III.A, Proposition 1).
2. The block-sparse beamspace decomposition $\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$
   expressing $\mathbf{H}$ via receive/transmit Fourier-beamspace dictionaries and per-path
   rank-one outer products (Section III.C, Proposition 2).
3. Scale invariance of the delay-support kernel under nonzero complex gain rescaling
   (Section III.E).

## Main declarations

- `phiMatrix`, `delayMatrix`, `delayIndicator`: training-symbol Kronecker-block matrix
  $\mathbf{\Phi}$, time-expanded delay matrix $\mathbf{E}$, and unit-vector delay encoding.
- `channelMatrix_mul_phiMatrix_mul_delayMatrix`,
  `receivedMatrix_eq_channelMatrix_mul_phiMatrix_mul_delayMatrix`: Proposition 1 in full
  multi-tap generality and its single-tap specialization `receivedMatrix_eq_mul_singleTap`.
- `beamspacePathMatrix`, `beamspaceLeftFactor`, `beamspaceMiddleMatrix`,
  `beamspaceRightFactor`, `channelMatrix_eq_beamspace_factorization`: Proposition 2
  ($\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$) together with explicit Kronecker and
  block-diagonal structural characterizations of $\mathbf{F}_1$, $\mathbf{Z}$, and $\mathbf{F}_2$.

## Source correspondence

- `manuscript.tex` (Proposition 1, `manuscript.tex:183`; Eq. (11), `manuscript.tex:185`;
  Eq. (13), `manuscript.tex:195`; Eq. (14), `manuscript.tex:206`; Eq. (18), `manuscript.tex:231`;
  Proposition 2 / Eq. (22), `manuscript.tex:314–318`).
-/

public section

namespace Papers.arxiv_2310_14745

open Complex Matrix
open scoped Kronecker

/-- Per-transmit-antenna training-symbol block
$\mathbf{Q}_n(t) = [\mathbf{I}_{L_p} \otimes \mathbf{q}_n^{\mathrm{T}}(t, 1), \ldots,
\mathbf{I}_{L_p} \otimes \mathbf{q}_n^{\mathrm{T}}(t, L_t)] \in \mathbb{C}^{L_p \times
L_t L_p K}$ (Eq. (18), `manuscript.tex:231`). -/
@[expose] def txTrainingBlock {T L_t N K : ℕ} (L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T) (n : Fin N) :
    Matrix (Fin L_p) (Fin L_t × Fin L_p × Fin K) ℂ :=
  Matrix.of fun ℓ ⟨i, ℓ', k⟩ ↦ if ℓ = ℓ' then q t i n k else 0

@[simp]
theorem txTrainingBlock_apply {T L_t N K : ℕ} (L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T) (n : Fin N)
    (ℓ : Fin L_p) (i : Fin L_t) (ℓ' : Fin L_p) (k : Fin K) :
    txTrainingBlock L_p q t n ℓ (i, ℓ', k) = if ℓ = ℓ' then q t i n k else 0 :=
  rfl

/-- Per-slot block-diagonal training matrix
$\bar{\mathbf{Q}}(t) = \mathrm{blkdiag}(\mathbf{Q}_1(t), \ldots, \mathbf{Q}_N(t)) \in
\mathbb{C}^{N L_p \times N L_t L_p K}$ (Eq. (18), `manuscript.tex:231`). -/
@[expose] def slotTrainingBlock {T L_t N K : ℕ} (L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T) :
    Matrix (Fin N × Fin L_p) (Fin N × Fin L_t × Fin L_p × Fin K) ℂ :=
  Matrix.of fun ⟨n, ℓ⟩ ⟨n', i, ℓ', k⟩ ↦ if n = n' ∧ ℓ = ℓ' then q t i n k else 0

@[simp]
theorem slotTrainingBlock_apply {T L_t N K : ℕ} (L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T)
    (n n' : Fin N) (ℓ ℓ' : Fin L_p) (i : Fin L_t) (k : Fin K) :
    slotTrainingBlock L_p q t (n, ℓ) (n', i, ℓ', k) =
      if n = n' ∧ ℓ = ℓ' then q t i n k else 0 :=
  rfl

/-- `slotTrainingBlock` equals `Matrix.blockDiagonal (txTrainingBlock L_p q t)` up to product
index reindexing. -/
theorem slotTrainingBlock_eq_reindex_blockDiagonal {T L_t N K : ℕ} (L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T) :
    slotTrainingBlock L_p q t =
      Matrix.reindex (Equiv.prodComm (Fin L_p) (Fin N))
        (Equiv.prodComm (Fin L_t × Fin L_p × Fin K) (Fin N))
        (Matrix.blockDiagonal fun n : Fin N ↦ txTrainingBlock L_p q t n) := by
  ext ⟨n, ℓ⟩ ⟨n', i, ℓ', k⟩
  simp only [slotTrainingBlock_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Matrix.blockDiagonal_apply]
  by_cases hn : n = n' <;> by_cases hℓ : ℓ = ℓ' <;> simp [hn, hℓ]

/-- Full multi-tap training symbol matrix
$\mathbf{\Phi} = [\mathbf{I}_M \otimes \bar{\mathbf{Q}}(1), \ldots, \mathbf{I}_M \otimes
\bar{\mathbf{Q}}(T)] \in \mathbb{C}^{M N L_p \times M N L_t L_p K T}$
(Eq. (13), `manuscript.tex:195`). -/
@[expose] def phiMatrix {T L_t N K : ℕ} (M L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) :
    Matrix (Fin M × Fin N × Fin L_p)
      (Fin T × Fin M × Fin N × Fin L_t × Fin L_p × Fin K) ℂ :=
  Matrix.of fun ⟨m, n, ℓ⟩ ⟨t, m', n', i, ℓ', k⟩ ↦
    if m = m' ∧ n = n' ∧ ℓ = ℓ' then q t i n k else 0

@[simp]
theorem phiMatrix_apply {T L_t N K : ℕ} (M L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (m m' : Fin M) (n n' : Fin N) (ℓ ℓ' : Fin L_p) (t : Fin T) (i : Fin L_t) (k : Fin K) :
    phiMatrix M L_p q (m, n, ℓ) (t, m', n', i, ℓ', k) =
      if m = m' ∧ n = n' ∧ ℓ = ℓ' then q t i n k else 0 :=
  rfl

/-- Each time-slot slice of `phiMatrix` equals the Kronecker product
$\mathbf{I}_M \otimes \bar{\mathbf{Q}}(t)$. -/
theorem phiMatrix_slot_eq_one_kronecker {T L_t N K : ℕ} (M L_p : ℕ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ) (t : Fin T) :
    (phiMatrix M L_p q).submatrix id (fun idx ↦ (t, idx)) =
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ slotTrainingBlock L_p q t := by
  ext ⟨m, n, ℓ⟩ ⟨m', n', i, ℓ', k⟩
  simp only [Matrix.submatrix_apply, id_eq, phiMatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, slotTrainingBlock_apply]
  by_cases hm : m = m' <;> by_cases hn : n = n' <;> by_cases hℓ : ℓ = ℓ' <;>
    simp [hm, hn, hℓ]

/-- Time-expanded binary delay matrix
$\mathbf{E} = \mathbf{I}_T \otimes \mathbf{e} \in \mathbb{C}^{(T M N L_t L_p K) \times T}$
(Eq. (14), `manuscript.tex:206`). -/
@[expose] def delayMatrix {M N L_t L_p K : ℕ} (T : ℕ)
    (e : Fin M → Fin N → Fin L_t → Fin L_p → Fin K → ℂ) :
    Matrix (Fin T × Fin M × Fin N × Fin L_t × Fin L_p × Fin K) (Fin T) ℂ :=
  Matrix.of fun ⟨t, m, n, i, ℓ, k⟩ t' ↦ if t = t' then e m n i ℓ k else 0

@[simp]
theorem delayMatrix_apply {M N L_t L_p K : ℕ} (T : ℕ)
    (e : Fin M → Fin N → Fin L_t → Fin L_p → Fin K → ℂ)
    (t t' : Fin T) (m : Fin M) (n : Fin N) (i : Fin L_t) (ℓ : Fin L_p) (k : Fin K) :
    delayMatrix T e (t, m, n, i, ℓ, k) t' = if t = t' then e m n i ℓ k else 0 :=
  rfl

/-- `delayMatrix` equals the Kronecker product $\mathbf{I}_T \otimes \mathbf{e}$ up to dropping
the singleton column unit index. -/
theorem delayMatrix_eq_one_kronecker {M N L_t L_p K : ℕ} (T : ℕ)
    (e : Fin M → Fin N → Fin L_t → Fin L_p → Fin K → ℂ) :
    delayMatrix T e =
      ((1 : Matrix (Fin T) (Fin T) ℂ) ⊗ₖ
        Matrix.replicateCol PUnit
          (fun idx : Fin M × Fin N × Fin L_t × Fin L_p × Fin K ↦
            e idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2)).submatrix
        id (fun t' ↦ (t', PUnit.unit)) := by
  ext ⟨t, m, n, i, ℓ, k⟩ t'
  simp only [delayMatrix_apply, Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.replicateCol_apply]
  by_cases ht : t = t' <;> simp [ht]

/-- Standard basis delay-indicator tensor $\mathbf{e}_{m,n,i,\ell} = \boldsymbol{\delta}_{
\kappa_{m,n,i,\ell}} \in \{0, 1\}^K$ encoding the integer delay bin $\kappa_{m,n,i,\ell}$. -/
@[expose] def delayIndicator {M N L_t L_p K : ℕ}
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (n : Fin N) (i : Fin L_t) (ℓ : Fin L_p) (k : Fin K) : ℂ :=
  if k = κ m n i ℓ then 1 else 0

@[simp]
theorem delayIndicator_apply {M N L_t L_p K : ℕ}
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (n : Fin N) (i : Fin L_t) (ℓ : Fin L_p) (k : Fin K) :
    delayIndicator κ m n i ℓ k = if k = κ m n i ℓ then 1 else 0 :=
  rfl

theorem delayIndicator_mem_zero_one {M N L_t L_p K : ℕ}
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (n : Fin N) (i : Fin L_t) (ℓ : Fin L_p) (k : Fin K) :
    delayIndicator κ m n i ℓ k ∈ ({0, 1} : Set ℂ) := by
  simp only [delayIndicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> simp

theorem sum_delayIndicator_eq_one {M N L_t L_p K : ℕ}
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (m : Fin M) (n : Fin N) (i : Fin L_t) (ℓ : Fin L_p) :
    ∑ k : Fin K, delayIndicator κ m n i ℓ k = 1 := by
  simp [delayIndicator_apply]

/-- Core bilinear contraction identity for Proposition 1 (`manuscript.tex:183`):
for any channel tensor $h$, training tensor $q$, and delay weights $e$, the $(m, t)$ entry of
$\mathbf{H}\mathbf{\Phi}\mathbf{E}$ equals
$\sum_{n, i, \ell, k} h_{m,n,\ell} q_{t,i,n,k} e_{m,n,i,\ell,k}$. -/
theorem channelMatrix_mul_phiMatrix_mul_delayMatrix {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (e : Fin M → Fin N → Fin L_t → Fin L_p → Fin K → ℂ)
    (m : Fin M) (t : Fin T) :
    (channelMatrix h * phiMatrix M L_p q * delayMatrix T e) m t =
      ∑ n : Fin N, ∑ i : Fin L_t, ∑ ℓ : Fin L_p, ∑ k : Fin K,
        h m n ℓ * q t i n k * e m n i ℓ k := by
  have hcol :
      ∀ m' : Fin M, ∀ n : Fin N, ∀ ℓ : Fin L_p,
        (phiMatrix M L_p q * delayMatrix T e) (m', n, ℓ) t =
          ∑ i : Fin L_t, ∑ k : Fin K, q t i n k * e m' n i ℓ k := by
    intro m' n ℓ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, phiMatrix_apply, delayMatrix_apply]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single n]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single ℓ]
          · simp
          · intro ℓ' _ hℓ'
            simp [Ne.symm hℓ']
          · intro hℓ
            exact absurd (Finset.mem_univ ℓ) hℓ
        · intro n' _ hn'
          simp [Ne.symm hn']
        · intro hn
          exact absurd (Finset.mem_univ n) hn
      · intro m'' _ hm''
        simp [Ne.symm hm'']
      · intro hm
        exact absurd (Finset.mem_univ m') hm
    · intro t' _ ht'
      simp [ht']
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hrow :
      (channelMatrix h * (phiMatrix M L_p q * delayMatrix T e)) m t =
        ∑ n : Fin N, ∑ ℓ : Fin L_p,
          h m n ℓ * (phiMatrix M L_p q * delayMatrix T e) (m, n, ℓ) t := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, channelMatrix_apply]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [Ne.symm hm']
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  rw [Matrix.mul_assoc, hrow]
  simp_rw [hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Proposition 1** (Eq. (11), `manuscript.tex:183–185`):
when $\mathbf{E} = \mathbf{I}_T \otimes \mathbf{e}$ uses the standard-basis delay indicators
$\mathbf{e}_{m,n,i,\ell} = \boldsymbol{\delta}_{\kappa_{m,n,i,\ell}}$, the received baseband
matrix satisfies $\mathbf{Y} = \mathbf{H}\mathbf{\Phi}\mathbf{E} + \mathbf{N}$. -/
theorem receivedMatrix_eq_channelMatrix_mul_phiMatrix_mul_delayMatrix {M N L_t L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin L_t → Fin L_p → Fin K)
    (NMat : Matrix (Fin M) (Fin T) ℂ) :
    receivedMatrix h q κ NMat =
      channelMatrix h * phiMatrix M L_p q * delayMatrix T (delayIndicator κ) + NMat := by
  ext m t
  simp only [receivedMatrix_apply, Matrix.add_apply, noiselessReceived_apply,
    channelMatrix_mul_phiMatrix_mul_delayMatrix, delayIndicator_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp

/-- Single-tap specialization ($L_t = 1$) of Proposition 1 (`manuscript.tex:183`), matching
the $M \times M N L_p K T$ and $M N L_p K T \times T$ matrix dimensions in Eqs. (11)–(14). -/
theorem receivedMatrix_eq_mul_singleTap {M N L_p K T : ℕ}
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin 1 → Fin N → Fin K → ℂ)
    (κ : Fin M → Fin N → Fin 1 → Fin L_p → Fin K)
    (NMat : Matrix (Fin M) (Fin T) ℂ) :
    receivedMatrix h q κ NMat =
      channelMatrix h * phiMatrix M L_p q * delayMatrix T (delayIndicator κ) + NMat :=
  receivedMatrix_eq_channelMatrix_mul_phiMatrix_mul_delayMatrix h q κ NMat

/-- Per-path beamspace rank-one matrix $\mathbf{Z}(\ell) = \bar{\alpha}_\ell
\mathbf{z}_{\mathrm{RX}}(\ell) \mathbf{z}_{\mathrm{TX}}^{\mathrm{H}}(\ell) \in
\mathbb{C}^{M \times N}$ (Proposition 2, `manuscript.tex:314–318`). -/
@[expose] def beamspacePathMatrix {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ) (ℓ : Fin L_p) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun r c ↦ αBar ℓ * zRX ℓ r * star (zTX ℓ c)

@[simp]
theorem beamspacePathMatrix_apply {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ)
    (ℓ : Fin L_p) (r : Fin M) (c : Fin N) :
    beamspacePathMatrix αBar zRX zTX ℓ r c = αBar ℓ * zRX ℓ r * star (zTX ℓ c) :=
  rfl

/-- Left beamspace dictionary matrix
$\mathbf{F}_1 = \mathrm{blkdiag}(\mathbf{1}_{1 \times N L_p} \otimes (\boldsymbol{\delta}_1^{
\mathrm{T}} \mathbf{F}_{\mathrm{RX}}), \ldots, \mathbf{1}_{1 \times N L_p}
\otimes (\boldsymbol{\delta}_M^{\mathrm{T}} \mathbf{F}_{\mathrm{RX}})) \in
\mathbb{C}^{M \times M^2 N L_p}$ (Proposition 2 / Eq. (22), `manuscript.tex:314–318`). -/
@[expose] def beamspaceLeftFactor {M : ℕ} (N L_p : ℕ) (F_RX : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M × Fin N × Fin L_p × Fin M) ℂ :=
  Matrix.of fun m ⟨m', _, _, r⟩ ↦ if m = m' then F_RX m r else 0

@[simp]
theorem beamspaceLeftFactor_apply {M : ℕ} (N L_p : ℕ) (F_RX : Matrix (Fin M) (Fin M) ℂ)
    (m m' : Fin M) (n : Fin N) (ℓ : Fin L_p) (r : Fin M) :
    beamspaceLeftFactor N L_p F_RX m (m', n, ℓ, r) = if m = m' then F_RX m r else 0 :=
  rfl

/-- Block-diagonal Kronecker form of `beamspaceLeftFactor`: the $m$-th diagonal block is
$\mathbf{1}_{1 \times N L_p} \otimes (\boldsymbol{\delta}_m^{\mathrm{T}}
\mathbf{F}_{\mathrm{RX}})$. -/
theorem beamspaceLeftFactor_eq_submatrix_blockDiagonal {M : ℕ} (N L_p : ℕ)
    (F_RX : Matrix (Fin M) (Fin M) ℂ) :
    beamspaceLeftFactor N L_p F_RX =
      (Matrix.blockDiagonal fun m : Fin M ↦
        Matrix.of (fun (_ : PUnit) (_ : Fin N × Fin L_p) ↦ (1 : ℂ)) ⊗ₖ
          Matrix.replicateRow PUnit (fun r : Fin M ↦ F_RX m r)).submatrix
        (fun m ↦ ((PUnit.unit, PUnit.unit), m))
        (fun ⟨m', n, ℓ, r⟩ ↦ (((n, ℓ), r), m')) := by
  ext m ⟨m', n, ℓ, r⟩
  simp only [beamspaceLeftFactor_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.replicateRow_apply, one_mul]

/-- Block-sparse extended beamspace matrix
$\mathbf{Z} \in \mathbb{C}^{M^2 N L_p \times M N^2 L_p}$ repeating $\mathrm{blkdiag}(\mathbf{Z}(1),
\ldots, \mathbf{Z}(L_p))$ across the $M \times N$ antenna-pair diagonal
(Proposition 2 / Eq. (22), `manuscript.tex:314–318`). -/
@[expose] def beamspaceMiddleMatrix {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ) :
    Matrix (Fin M × Fin N × Fin L_p × Fin M) (Fin M × Fin N × Fin L_p × Fin N) ℂ :=
  Matrix.of fun ⟨m, n, ℓ, r⟩ ⟨m', n', ℓ', c⟩ ↦
    if m = m' ∧ n = n' ∧ ℓ = ℓ' then beamspacePathMatrix αBar zRX zTX ℓ r c else 0

@[simp]
theorem beamspaceMiddleMatrix_apply {M N L_p : ℕ} (αBar : Fin L_p → ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ)
    (m m' : Fin M) (n n' : Fin N) (ℓ ℓ' : Fin L_p) (r : Fin M) (c : Fin N) :
    beamspaceMiddleMatrix αBar zRX zTX (m, n, ℓ, r) (m', n', ℓ', c) =
      if m = m' ∧ n = n' ∧ ℓ = ℓ' then beamspacePathMatrix αBar zRX zTX ℓ r c else 0 :=
  rfl

/-- Right beamspace dictionary matrix
$\mathbf{F}_2 = \mathbf{I}_M \otimes \mathrm{blkdiag}(\mathbf{I}_{L_p} \otimes
\mathbf{F}_{\mathrm{TX}}^{\mathrm{H}} \boldsymbol{\delta}_1, \ldots, \mathbf{I}_{L_p} \otimes
\mathbf{F}_{\mathrm{TX}}^{\mathrm{H}} \boldsymbol{\delta}_N) \in
\mathbb{C}^{M N^2 L_p \times M N L_p}$ (Proposition 2 / Eq. (22), `manuscript.tex:314–318`). -/
@[expose] def beamspaceRightFactor {N : ℕ} (M L_p : ℕ) (F_TX : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin M × Fin N × Fin L_p × Fin N) (Fin M × Fin N × Fin L_p) ℂ :=
  Matrix.of fun ⟨m, n, ℓ, c⟩ ⟨m', n', ℓ'⟩ ↦
    if m = m' ∧ n = n' ∧ ℓ = ℓ' then F_TXᴴ c n else 0

@[simp]
theorem beamspaceRightFactor_apply {N : ℕ} (M L_p : ℕ) (F_TX : Matrix (Fin N) (Fin N) ℂ)
    (m m' : Fin M) (n n' : Fin N) (ℓ ℓ' : Fin L_p) (c : Fin N) :
    beamspaceRightFactor M L_p F_TX (m, n, ℓ, c) (m', n', ℓ') =
      if m = m' ∧ n = n' ∧ ℓ = ℓ' then F_TXᴴ c n else 0 :=
  rfl

/-- **Proposition 2** (Eq. (22), `manuscript.tex:314–318`):
when the RX and TX array steering vectors admit beamspace representations
$\mathbf{a}_{\mathrm{RX}}(\ell) = \mathbf{F}_{\mathrm{RX}}
\mathbf{z}_{\mathrm{RX}}(\ell)$ and $\mathbf{a}_{\mathrm{TX}}(\ell) =
\mathbf{F}_{\mathrm{TX}} \mathbf{z}_{\mathrm{TX}}(\ell)$ (`manuscript.tex:338–343`), the
effective MIMO channel matrix $\mathbf{H} \in \mathbb{C}^{M \times M N L_p}$ factors as
$\mathbf{H} = \mathbf{F}_1 \mathbf{Z} \mathbf{F}_2$. -/
theorem channelMatrix_eq_beamspace_factorization {M N L_p : ℕ}
    (αBar : Fin L_p → ℂ)
    (F_RX : Matrix (Fin M) (Fin M) ℂ) (F_TX : Matrix (Fin N) (Fin N) ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ) :
    channelMatrix (fun m n ℓ ↦
        αBar ℓ * (F_RX *ᵥ zRX ℓ) m * star ((F_TX *ᵥ zTX ℓ) n)) =
      beamspaceLeftFactor N L_p F_RX *
        beamspaceMiddleMatrix αBar zRX zTX *
        beamspaceRightFactor M L_p F_TX := by
  ext m ⟨m', n', ℓ'⟩
  have hmid :
      ∀ m₁ : Fin M, ∀ n₁ : Fin N, ∀ ℓ₁ : Fin L_p, ∀ r : Fin M,
        (beamspaceMiddleMatrix αBar zRX zTX * beamspaceRightFactor M L_p F_TX)
          (m₁, n₁, ℓ₁, r) (m', n', ℓ') =
          if m₁ = m' ∧ n₁ = n' ∧ ℓ₁ = ℓ' then
            αBar ℓ' * zRX ℓ' r * star ((F_TX *ᵥ zTX ℓ') n')
          else 0 := by
    intro m₁ n₁ ℓ₁ r
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, beamspaceMiddleMatrix_apply,
      beamspaceRightFactor_apply, beamspacePathMatrix_apply]
    by_cases hcond : m₁ = m' ∧ n₁ = n' ∧ ℓ₁ = ℓ'
    · rcases hcond with ⟨rfl, rfl, rfl⟩
      simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single n₁]
        · rw [Finset.sum_eq_single ℓ₁]
          · simp only [true_and, ↓reduceIte, Matrix.mulVec, dotProduct, star_sum, star_mul']
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [Matrix.conjTranspose_apply]
            ring
          · intro ℓ₂ _ hℓ₂
            simp [Ne.symm hℓ₂]
          · intro hℓ
            exact absurd (Finset.mem_univ ℓ₁) hℓ
        · intro n₂ _ hn₂
          simp [Ne.symm hn₂]
        · intro hn
          exact absurd (Finset.mem_univ n₁) hn
      · intro m₂ _ hm₂
        simp [Ne.symm hm₂]
      · intro hm
        exact absurd (Finset.mem_univ m₁) hm
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun m₂ _ ↦ Finset.sum_eq_zero fun n₂ _ ↦
        Finset.sum_eq_zero fun ℓ₂ _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h1 h2
      · exfalso
        exact hcond ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
      · simp
      · simp
      · simp
  have houter :
      (beamspaceLeftFactor N L_p F_RX *
        (beamspaceMiddleMatrix αBar zRX zTX * beamspaceRightFactor M L_p F_TX)) m (m', n', ℓ') =
        ∑ m₁ : Fin M, ∑ n₁ : Fin N, ∑ ℓ₁ : Fin L_p, ∑ r : Fin M,
          beamspaceLeftFactor N L_p F_RX m (m₁, n₁, ℓ₁, r) *
            (beamspaceMiddleMatrix αBar zRX zTX * beamspaceRightFactor M L_p F_TX)
              (m₁, n₁, ℓ₁, r) (m', n', ℓ') := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Matrix.mul_assoc, houter]
  simp_rw [beamspaceLeftFactor_apply, hmid]
  simp only [channelMatrix_apply]
  by_cases hm : m = m'
  · subst hm
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single n']
      · rw [Finset.sum_eq_single ℓ']
        · simp only [true_and, ↓reduceIte, Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        · intro ℓ₁ _ hℓ₁
          simp [hℓ₁]
        · intro hℓ
          exact absurd (Finset.mem_univ ℓ') hℓ
      · intro n₁ _ hn₁
        simp [hn₁]
      · intro hn
        exact absurd (Finset.mem_univ n') hn
    · intro m₁ _ hm₁
      simp [hm₁]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · simp only [hm, ↓reduceIte]
    rw [eq_comm]
    refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun n₁ _ ↦
      Finset.sum_eq_zero fun ℓ₁ _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.1) hm
    · simp
    · simp
    · simp

/-- Symmetric conjugate-transpose convention of Proposition 2 (`manuscript.tex:333–334`):
when $\mathbf{a}_{\mathrm{RX}}(\ell) = \mathbf{F}_{\mathrm{RX}}^{\mathrm{H}}
\mathbf{z}_{\mathrm{RX}}(\ell)$ and $\mathbf{a}_{\mathrm{TX}}(\ell) =
\mathbf{F}_{\mathrm{TX}}^{\mathrm{H}} \mathbf{z}_{\mathrm{TX}}(\ell)$, replacing
$(\mathbf{F}_{\mathrm{RX}}, \mathbf{F}_{\mathrm{TX}})$ by
$(\mathbf{F}_{\mathrm{RX}}^{\mathrm{H}}, \mathbf{F}_{\mathrm{TX}}^{\mathrm{H}})$ yields the
corresponding factorization. -/
theorem channelMatrix_eq_beamspace_factorization_conjTranspose {M N L_p : ℕ}
    (αBar : Fin L_p → ℂ)
    (F_RX : Matrix (Fin M) (Fin M) ℂ) (F_TX : Matrix (Fin N) (Fin N) ℂ)
    (zRX : Fin L_p → Fin M → ℂ) (zTX : Fin L_p → Fin N → ℂ) :
    channelMatrix (fun m n ℓ ↦
        αBar ℓ * (F_RXᴴ *ᵥ zRX ℓ) m * star ((F_TXᴴ *ᵥ zTX ℓ) n)) =
      beamspaceLeftFactor N L_p F_RXᴴ *
        beamspaceMiddleMatrix αBar zRX zTX *
        beamspaceRightFactor M L_p F_TXᴴ :=
  channelMatrix_eq_beamspace_factorization αBar F_RXᴴ F_TXᴴ zRX zTX

/-- Scale invariance of the delay-support kernel (Section III.E): rescaling the channel tensor
$h$ by any nonzero complex gain $\gamma \neq 0$ leaves the noiseless linear equation
$\mathbf{H}\mathbf{\Phi}\mathbf{E} = \mathbf{0}$ invariant. -/
theorem channelMatrix_smul_mul_phiMatrix_mul_delayMatrix_eq_zero_iff {M N L_t L_p K T : ℕ}
    {γ : ℂ} (hγ : γ ≠ 0)
    (h : Fin M → Fin N → Fin L_p → ℂ)
    (q : Fin T → Fin L_t → Fin N → Fin K → ℂ)
    (e : Fin M → Fin N → Fin L_t → Fin L_p → Fin K → ℂ) :
    channelMatrix (fun m n ℓ ↦ γ * h m n ℓ) * phiMatrix M L_p q * delayMatrix T e = 0 ↔
      channelMatrix h * phiMatrix M L_p q * delayMatrix T e = 0 := by
  have hsmul : channelMatrix (fun m n ℓ ↦ γ * h m n ℓ) = γ • channelMatrix h := by
    ext m ⟨m', n, ℓ⟩
    simp only [channelMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hsmul, Matrix.smul_mul, Matrix.smul_mul, smul_eq_zero]
  simp [hγ]

end Papers.arxiv_2310_14745
