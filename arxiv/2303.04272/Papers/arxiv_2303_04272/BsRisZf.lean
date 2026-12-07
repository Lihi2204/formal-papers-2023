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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2303_04272.SystemModel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Topology.Instances.Matrix

/-!
# BS-RIS-ZF Beamforming and Asymptotic Analysis

This module formalizes Section III-B of `arXiv:2303.04272v2` (*MU-Massive MIMO with Multiple
RISs: SINR Maximization and Asymptotic Analysis*) under standard Lean axioms, covering:
- The BS-RIS-ZF channel matrix $\mathbf{Q}_2$, selector matrix $\mathbf{\Gamma}$, and beamforming
  matrix $\mathbf{W}_{\mathrm{ZF}}'$ (Eqs. (14)–(15)), together with the antenna requirement
  $KN + U_d \le M$ and exact zero-interference reductions in the Section II system model.
- The blocked-UE SINR formula (Eq. (16), `eq_SINR3`) and closed-form optimal RIS phase shifts
  (Eq. (17), `eq_phi_opt2`) maximizing the SINR.
- Proposition 2 (Eqs. (18)–(21), `eq_phase_aymp`, `eq_SINR_asymp`, `eq_HH^H`, `eq_HkH`):
  asymptotic Gram-inverse convergence, asymptotic optimal phase shifts, and convergence of both
  asymptotic-phase and optimal-phase SINRs as $M \to \infty$.
- A concrete non-vacuity witness ($K = 2, N = 2, U_d = 1, M = 5$) with non-diagonal invertible
  correlation matrices jointly satisfying all BS-RIS-ZF and Proposition 2 hypotheses.

## Main declarations

- `Papers.arxiv_2303_04272.bsRisChannelMatrix` / `Papers.arxiv_2303_04272.gammaMatrix` /
  `Papers.arxiv_2303_04272.bsRisZfMatrix`: $\mathbf{Q}_2$, $\mathbf{\Gamma}$, and
  $\mathbf{W}_{\mathrm{ZF}}'$ (Eq. (15)).
- `Papers.arxiv_2303_04272.bsRisZf_satisfies_eq14`: simultaneous verification of all six
  zero-forcing conditions in Eq. (14).
- `Papers.arxiv_2303_04272.bsRisZf_min_antennas`: antenna count lower bound $KN + U_d \le M$.
- `Papers.arxiv_2303_04272.bsRisZf_blockedSINR_eq16` /
  `Papers.arxiv_2303_04272.bsRisOptimalPhase` /
  `Papers.arxiv_2303_04272.bsRisOptimalPhase_maximizes_sinr`: Eqs. (16)–(17).
- `Papers.arxiv_2303_04272.proposition2_bsRisZf_asymptotic` /
  `Papers.arxiv_2303_04272.proposition2_bsRisZf_asymptotic_nat` /
  `Papers.arxiv_2303_04272.bsRisZf_optimalPhase_tendsto`: Proposition 2 (Eqs. (18)–(21)).
- `Papers.arxiv_2303_04272.bsRisZf_nonvacuity_witness`: concrete $K=2, N=2, U_d=1, M=5$ witness.

## Source correspondence

- Section III-B (`Zeinalpour_WCL2022-1976.tex:562-674`, `arXiv:2303.04272v2`):
  - Eq. (14) (lines 566–569) ↔ `bsRisZf_satisfies_eq14`
  - Eq. (15) (lines 571–590) ↔ `bsRisChannelMatrix`, `gammaMatrix`, `bsRisZfMatrix`
  - Eq. (16) (`eq_SINR3`, lines 608–611) ↔ `bsRisZf_blockedSINR_eq16`
  - Eq. (17) (`eq_phi_opt2`, lines 615–617) ↔ `bsRisOptimalPhase`,
    `bsRisOptimalPhase_maximizes_sinr`, `bsRisZf_optimalPhase_maximizes_blockedSINR`
  - Proposition 2 (`eq_phase_aymp`, `eq_SINR_asymp`, `eq_HH^H`, `eq_HkH`, lines 622–674) ↔
    `bsRisZf_gramInv_tendsto`, `bsRisZf_blockRow_tendsto`, `bsRisAsympFVec_eq_ones`,
    `proposition2_bsRisZf_asymptotic`, `proposition2_bsRisZf_asymptotic_nat`,
    `bsRisZf_optimalPhase_tendsto`

## Formalization Notes

- Section III-B (`Zeinalpour_WCL2022-1976.tex:622-674`, `arXiv:2303.04272v2`): Proposition 2
  writes $(\mathbf{Q}_2 \mathbf{Q}_2^H)^{-1} \to \mathrm{blkdiag}(\mathbf{R}_1^{-1}, \dots,
  \mathbf{R}_K^{-1}, \mathbf{I}_{U_d})$ (Eq. (20)), tacitly normalizing direct-UE channels to
  asymptotic unit norm and pairwise orthogonality (`hdd : ∀ u v, Tendsto (fun n ↦ vecPairing
  (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))`), together with $1/\sqrt{M}$
  channel scaling so $\mathbf{H}_k^H \mathbf{H}_m \to \delta_{k,m} \mathbf{R}_k$.
-/

public section

namespace Papers.arxiv_2303_04272

open Matrix Complex Filter Topology
open scoped BigOperators Matrix

/-! ### Section III-B: BS-RIS-ZF Channel Matrix, Selector, and Beamforming (Eqs. (14)–(15)) -/

/-- Row index type for the BS-RIS-ZF channel matrix
$\mathbf{Q}_2 \in \mathbb{C}^{(KN + U_d) \times M}$, indexing the $KN$ RIS elements across all
$K$ RISs together with the $U_d$ direct UEs. -/
abbrev RisElemIdx (K N U_d : ℕ) := (Fin K × Fin N) ⊕ Fin U_d

/-- Column index type for the BS-RIS-ZF beamforming matrix $\mathbf{W}_{\mathrm{ZF}}' \in
\mathbb{C}^{M \times (K + U_d)}$, indexing one blocked UE per RIS together with the $U_d$ direct
UEs. -/
abbrev SingleUserIdx (K U_d : ℕ) := Fin K ⊕ Fin U_d

/-- The stacked conjugate-transpose channel matrix
$\mathbf{Q}_2 = [\mathbf{H}_1, \dots, \mathbf{H}_K, \mathbf{h}_{d,1}, \dots, \mathbf{h}_{d,U_d}]^H
\in \mathbb{C}^{(KN + U_d) \times M}$ used in BS-RIS-ZF beamforming. -/
def bsRisChannelMatrix {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    Matrix (RisElemIdx K N U_d) (Fin M) ℂ :=
  Matrix.of fun r m ↦
    match r with
    | Sum.inl (k, i) => star (H k m i)
    | Sum.inr u => star (h_d u m)

theorem bsRisChannelMatrix_def {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    bsRisChannelMatrix H h_d =
      Matrix.of fun r m ↦
        match r with
        | Sum.inl (k, i) => star (H k m i)
        | Sum.inr u => star (h_d u m) := by rfl

@[simp]
theorem bsRisChannelMatrix_apply_inl {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (i : Fin N) (m : Fin M) :
    bsRisChannelMatrix H h_d (Sum.inl (k, i)) m = star (H k m i) := by rfl

@[simp]
theorem bsRisChannelMatrix_apply_inr {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) (m : Fin M) :
    bsRisChannelMatrix H h_d (Sum.inr u) m = star (h_d u m) := by rfl

theorem bsRisChannelMatrix_conjTranspose_inl {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (m : Fin M) (k : Fin K) (i : Fin N) :
    (bsRisChannelMatrix H h_d)ᴴ m (Sum.inl (k, i)) = H k m i := by
  simp [Matrix.conjTranspose_apply, bsRisChannelMatrix_def]

theorem bsRisChannelMatrix_conjTranspose_inr {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (m : Fin M) (u : Fin U_d) :
    (bsRisChannelMatrix H h_d)ᴴ m (Sum.inr u) = h_d u m := by
  simp [Matrix.conjTranspose_apply, bsRisChannelMatrix_def]

/-- The block selector matrix $\mathbf{\Gamma} \in \mathbb{C}^{(KN + U_d) \times (K + U_d)}$
mapping each blocked UE index $k$ to the all-ones vector across the $N$ elements of the $k$-th RIS
and each direct UE index $u$ to the corresponding standard basis vector. -/
def gammaMatrix (K N U_d : ℕ) :
    Matrix (RisElemIdx K N U_d) (SingleUserIdx K U_d) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (k, _), Sum.inl k' => if k = k' then 1 else 0
    | Sum.inr u, Sum.inr u' => if u = u' then 1 else 0
    | _, _ => 0

theorem gammaMatrix_def (K N U_d : ℕ) :
    gammaMatrix K N U_d =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl (k, _), Sum.inl k' => if k = k' then 1 else 0
        | Sum.inr u, Sum.inr u' => if u = u' then 1 else 0
        | _, _ => 0 := by rfl

@[simp]
theorem gammaMatrix_apply_inl_inl (K N U_d : ℕ) (k k' : Fin K) (i : Fin N) :
    gammaMatrix K N U_d (Sum.inl (k, i)) (Sum.inl k') = if k = k' then 1 else 0 := by rfl

@[simp]
theorem gammaMatrix_apply_inl_inr (K N U_d : ℕ) (k : Fin K) (i : Fin N) (u : Fin U_d) :
    gammaMatrix K N U_d (Sum.inl (k, i)) (Sum.inr u) = 0 := by rfl

@[simp]
theorem gammaMatrix_apply_inr_inl (K N U_d : ℕ) (u : Fin U_d) (k : Fin K) :
    gammaMatrix K N U_d (Sum.inr u) (Sum.inl k) = 0 := by rfl

@[simp]
theorem gammaMatrix_apply_inr_inr (K N U_d : ℕ) (u u' : Fin U_d) :
    gammaMatrix K N U_d (Sum.inr u) (Sum.inr u') = if u = u' then 1 else 0 := by rfl

/-- The BS-RIS-ZF beamforming matrix
$\mathbf{W}_{\mathrm{ZF}}' = \mathbf{Q}_2^H (\mathbf{Q}_2 \mathbf{Q}_2^H)^{-1} \mathbf{\Gamma}
\in \mathbb{C}^{M \times (K + U_d)}$. -/
noncomputable def bsRisZfMatrix {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    Matrix (Fin M) (SingleUserIdx K U_d) ℂ :=
  (bsRisChannelMatrix H h_d)ᴴ *
    (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)⁻¹ *
    gammaMatrix K N U_d

theorem bsRisZfMatrix_def {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    bsRisZfMatrix H h_d =
      (bsRisChannelMatrix H h_d)ᴴ *
        (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)⁻¹ *
        gammaMatrix K N U_d := by rfl

/-- Blocked-UE beamforming vector $\mathbf{w}_{b,k,1} = \mathbf{W}_{\mathrm{ZF}}' \mathbf{e}_k$
extracted from column `Sum.inl k` of `bsRisZfMatrix`. -/
noncomputable def bsRisZfBlockedBeamformer {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) : Fin M → ℂ :=
  fun m ↦ bsRisZfMatrix H h_d m (Sum.inl k)

theorem bsRisZfBlockedBeamformer_def {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) :
    bsRisZfBlockedBeamformer H h_d k = fun m ↦ bsRisZfMatrix H h_d m (Sum.inl k) := by rfl

@[simp]
theorem bsRisZfBlockedBeamformer_apply {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) (m : Fin M) :
    bsRisZfBlockedBeamformer H h_d k m = bsRisZfMatrix H h_d m (Sum.inl k) := by rfl

/-- Direct-UE beamforming vector $\mathbf{w}_{d,u} = \mathbf{W}_{\mathrm{ZF}}' \mathbf{e}_{K+u}$
extracted from column `Sum.inr u` of `bsRisZfMatrix`. -/
noncomputable def bsRisZfDirectBeamformer {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) : Fin M → ℂ :=
  fun m ↦ bsRisZfMatrix H h_d m (Sum.inr u)

theorem bsRisZfDirectBeamformer_def {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) :
    bsRisZfDirectBeamformer H h_d u = fun m ↦ bsRisZfMatrix H h_d m (Sum.inr u) := by rfl

@[simp]
theorem bsRisZfDirectBeamformer_apply {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (u : Fin U_d) (m : Fin M) :
    bsRisZfDirectBeamformer H h_d u m = bsRisZfMatrix H h_d m (Sum.inr u) := by rfl

private lemma bsRisChannelMatrix_mul_bsRisZfMatrix {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    bsRisChannelMatrix H h_d * bsRisZfMatrix H h_d = gammaMatrix K N U_d := by
  rw [bsRisZfMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

private lemma bsRisZfBlockedBeamformer_eq_mulVec_single {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (k : Fin K) :
    bsRisZfBlockedBeamformer H h_d k =
      (bsRisZfMatrix H h_d).mulVec (Pi.single (Sum.inl k) 1) := by
  ext m
  simp [bsRisZfBlockedBeamformer_apply, Matrix.mulVec_single, Matrix.col_apply]

/-- Under invertibility of the Gram matrix $\mathbf{Q}_2 \mathbf{Q}_2^H$, the BS-RIS-ZF
beamforming vectors satisfy all six zero-forcing and normalization conditions simultaneously. -/
theorem bsRisZf_satisfies_eq14 {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    (∀ k : Fin K, (H k)ᴴ.mulVec (bsRisZfBlockedBeamformer H h_d k) = fun _ ↦ 1) ∧
    (∀ k m : Fin K, m ≠ k → (H m)ᴴ.mulVec (bsRisZfBlockedBeamformer H h_d k) = 0) ∧
    (∀ (k : Fin K) (u : Fin U_d), vecPairing (h_d u) (bsRisZfBlockedBeamformer H h_d k) = 0) ∧
    (∀ u : Fin U_d, vecPairing (h_d u) (bsRisZfDirectBeamformer H h_d u) = 1) ∧
    (∀ (k : Fin K) (u : Fin U_d), (H k)ᴴ.mulVec (bsRisZfDirectBeamformer H h_d u) = 0) ∧
    (∀ u n : Fin U_d, n ≠ u → vecPairing (h_d n) (bsRisZfDirectBeamformer H h_d u) = 0) := by
  have hQ := bsRisChannelMatrix_mul_bsRisZfMatrix H h_d hdet
  have hrow_inl : ∀ (m : Fin K) (i : Fin N) (c : SingleUserIdx K U_d),
      (H m)ᴴ.mulVec (fun a ↦ bsRisZfMatrix H h_d a c) i =
        gammaMatrix K N U_d (Sum.inl (m, i)) c := by
    intro m i c
    have h := congr_fun (congr_fun hQ (Sum.inl (m, i))) c
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      bsRisChannelMatrix_apply_inl] using h
  have hrow_inr : ∀ (u : Fin U_d) (c : SingleUserIdx K U_d),
      vecPairing (h_d u) (fun a ↦ bsRisZfMatrix H h_d a c) =
        gammaMatrix K N U_d (Sum.inr u) c := by
    intro u c
    have h := congr_fun (congr_fun hQ (Sum.inr u)) c
    simpa [Matrix.mul_apply, vecPairing_def, bsRisChannelMatrix_apply_inr] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    ext i
    simpa [bsRisZfBlockedBeamformer_def] using hrow_inl k i (Sum.inl k)
  · intro k m hmk
    ext i
    simpa [bsRisZfBlockedBeamformer_def, hmk] using hrow_inl m i (Sum.inl k)
  · intro k u
    simpa [bsRisZfBlockedBeamformer_def] using hrow_inr u (Sum.inl k)
  · intro u
    simpa [bsRisZfDirectBeamformer_def] using hrow_inr u (Sum.inr u)
  · intro k u
    ext i
    simpa [bsRisZfDirectBeamformer_def] using hrow_inl k i (Sum.inr u)
  · intro u n hnu
    simpa [bsRisZfDirectBeamformer_def, hnu] using hrow_inr n (Sum.inr u)

/-- Necessary BS antenna count for nonsingular BS-RIS-ZF Gram matrix: invertibility of
$\mathbf{Q}_2 \mathbf{Q}_2^H$ requires $KN + U_d \le M$. -/
theorem bsRisZf_min_antennas {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    K * N + U_d ≤ M := by
  let Q2 := bsRisChannelMatrix H h_d
  have h1 : (Q2 * Q2ᴴ).rank = Fintype.card (RisElemIdx K N U_d) :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  have h2 : (Q2 * Q2ᴴ).rank ≤ Q2.rank := Matrix.rank_mul_le_left Q2 Q2ᴴ
  have h3 : Q2.rank ≤ Fintype.card (Fin M) := Matrix.rank_le_card_width Q2
  have hcard : Fintype.card (RisElemIdx K N U_d) = K * N + U_d := by
    simp [RisElemIdx]
  have hM : Fintype.card (Fin M) = M := Fintype.card_fin M
  omega

/-- Under BS-RIS-ZF beamforming with one blocked UE per RIS, all inter-RIS, intra-RIS, and direct
interference at every blocked UE vanishes identically. -/
theorem bsRisZf_zero_interference_blocked {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (φ : Fin K → Fin N → ℝ) (h_b : Fin K → Fin N → ℂ) (σ_sq : ℝ) (k : Fin K)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    let w_b : ∀ m : Fin K, Fin ((fun _ : Fin K ↦ 1) m) → Fin M → ℂ :=
      fun m _ ↦ bsRisZfBlockedBeamformer H h_d m
    let w_d : Fin U_d → Fin M → ℂ := bsRisZfDirectBeamformer H h_d
    blockedInterferencePower (H k) (φ k) (h_b k) w_b w_d k 0 = 0 ∧
      blockedSINR (H k) (φ k) (h_b k) w_b w_d σ_sq k 0 =
        ‖vecPairing (h_b k)
          ((risDiagMatrix (φ k) * (H k)ᴴ).mulVec (bsRisZfBlockedBeamformer H h_d k))‖ ^ 2 /
          σ_sq := by
  have ⟨_, h_inter, _, _, h_dir, _⟩ := bsRisZf_satisfies_eq14 H h_d hdet
  refine blockedSINR_of_zero_interference (L := fun _ : Fin K ↦ 1) (H k) (φ k) (h_b k)
    (fun m _ ↦ bsRisZfBlockedBeamformer H h_d m) (bsRisZfDirectBeamformer H h_d) σ_sq k 0
    ?_ ?_ ?_
  · intro m hmk _
    rw [← Matrix.mulVec_mulVec, h_inter m k (Ne.symm hmk), Matrix.mulVec_zero,
      vecPairing_zero_right]
  · intro i hi
    exact absurd (Fin.eq_zero i) hi
  · intro u
    rw [← Matrix.mulVec_mulVec, h_dir k u, Matrix.mulVec_zero, vecPairing_zero_right]

/-- Under BS-RIS-ZF beamforming with one blocked UE per RIS, all interference at every direct UE
vanishes identically and the direct-UE SINR reduces to $1 / \sigma_u^2$. -/
theorem bsRisZf_zero_interference_direct {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (σ_u_sq : ℝ) (u : Fin U_d)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    let w_b : ∀ m : Fin K, Fin ((fun _ : Fin K ↦ 1) m) → Fin M → ℂ :=
      fun m _ ↦ bsRisZfBlockedBeamformer H h_d m
    let w_d : Fin U_d → Fin M → ℂ := bsRisZfDirectBeamformer H h_d
    directInterferencePower (h_d u) w_b w_d u = 0 ∧
      directSINR (h_d u) w_b w_d σ_u_sq u = 1 / σ_u_sq := by
  have ⟨_, _, h_blk, h_self, _, h_oth⟩ := bsRisZf_satisfies_eq14 H h_d hdet
  have hres := directSINR_of_zero_interference (L := fun _ : Fin K ↦ 1) (h_d u)
    (fun m _ ↦ bsRisZfBlockedBeamformer H h_d m) (bsRisZfDirectBeamformer H h_d) σ_u_sq u
    (fun n hnu ↦ h_oth n u (Ne.symm hnu)) (fun m _ ↦ h_blk m u)
  refine ⟨hres.1, ?_⟩
  rw [hres.2, h_self u, norm_one, one_pow]

/-! ### Equations (16) and (17): Blocked-UE SINR and Optimal Phase Shifts -/

/-- Exact blocked-UE SINR under BS-RIS-ZF beamforming. -/
theorem bsRisZf_blockedSINR_eq16 {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (φ : Fin K → Fin N → ℝ) (h_b : Fin K → Fin N → ℂ) (σ_sq : ℝ) (k : Fin K)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    let w_b : ∀ m : Fin K, Fin ((fun _ : Fin K ↦ 1) m) → Fin M → ℂ :=
      fun m _ ↦ bsRisZfBlockedBeamformer H h_d m
    let w_d : Fin U_d → Fin M → ℂ := bsRisZfDirectBeamformer H h_d
    blockedSINR (H k) (φ k) (h_b k) w_b w_d σ_sq k 0 =
      ‖∑ i : Fin N, risPhaseFactor (φ k i) * star (h_b k i) *
        (((H k)ᴴ * bsRisZfMatrix H h_d).mulVec (Pi.single (Sum.inl k) 1) i)‖ ^ 2 / σ_sq := by
  have h0 := (bsRisZf_zero_interference_blocked H h_d φ h_b σ_sq k hdet).2
  dsimp only at h0 ⊢
  rw [h0]
  apply congrArg (fun z : ℂ ↦ ‖z‖ ^ 2 / σ_sq)
  rw [bsRisZfBlockedBeamformer_eq_mulVec_single, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, vecPairing_def, risDiagMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Closed-form optimal RIS phase shift vector $\phi_{k,i} = -\sphericalangle(h_{k,i}^* v_{k,i})$
aligning all RIS element contributions coherently. -/
noncomputable def bsRisOptimalPhase {N : ℕ} (h_k v_k : Fin N → ℂ) : Fin N → ℝ :=
  fun i ↦ -Complex.arg (star (h_k i) * v_k i)

theorem bsRisOptimalPhase_def {N : ℕ} (h_k v_k : Fin N → ℂ) :
    bsRisOptimalPhase h_k v_k = fun i ↦ -Complex.arg (star (h_k i) * v_k i) := by rfl

@[simp]
theorem bsRisOptimalPhase_apply {N : ℕ} (h_k v_k : Fin N → ℂ) (i : Fin N) :
    bsRisOptimalPhase h_k v_k i = -Complex.arg (star (h_k i) * v_k i) := by rfl

private lemma risPhaseFactor_neg_arg_mul (z : ℂ) :
    risPhaseFactor (-Complex.arg z) * z = (‖z‖ : ℂ) := by
  conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [risPhaseFactor_def, ← mul_assoc, mul_comm (Complex.exp _) (‖z‖ : ℂ), mul_assoc,
    ← Complex.exp_add]
  have h : Complex.I * ((-Complex.arg z : ℝ) : ℂ) + (Complex.arg z : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h, Complex.exp_zero, mul_one]

/-- Coherent phase-alignment maximization: for any vectors $\mathbf{h}_k, \mathbf{v}_k \in
\mathbb{C}^N$ and noise variance $\sigma^2 > 0$, the SINR objective
$|\sum_i e^{j\phi_i} h_{k,i}^* v_{k,i}|^2 / \sigma^2$ is bounded above by
$(\sum_i |v_{k,i}| |h_{k,i}|)^2 / \sigma^2$ for all phase vectors $\phi$, with equality at
`bsRisOptimalPhase h_k v_k`. -/
theorem bsRisOptimalPhase_maximizes_sinr {N : ℕ} (h_k v_k : Fin N → ℂ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    (∀ φ : Fin N → ℝ,
      ‖∑ i : Fin N, risPhaseFactor (φ i) * star (h_k i) * v_k i‖ ^ 2 / σ_sq ≤
        (∑ i : Fin N, ‖v_k i‖ * ‖h_k i‖) ^ 2 / σ_sq) ∧
    ‖∑ i : Fin N, risPhaseFactor (bsRisOptimalPhase h_k v_k i) * star (h_k i) * v_k i‖ ^ 2 /
      σ_sq = (∑ i : Fin N, ‖v_k i‖ * ‖h_k i‖) ^ 2 / σ_sq := by
  constructor
  · intro φ
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hσ)
    have hle : ‖∑ i : Fin N, risPhaseFactor (φ i) * star (h_k i) * v_k i‖ ≤
        ∑ i : Fin N, ‖v_k i‖ * ‖h_k i‖ := by
      calc
        ‖∑ i : Fin N, risPhaseFactor (φ i) * star (h_k i) * v_k i‖
            ≤ ∑ i : Fin N, ‖risPhaseFactor (φ i) * star (h_k i) * v_k i‖ := norm_sum_le _ _
        _ = ∑ i : Fin N, ‖v_k i‖ * ‖h_k i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_mul, norm_risPhaseFactor, one_mul, norm_star, mul_comm]
    exact sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin N,
      risPhaseFactor (φ i) * star (h_k i) * v_k i)]) hle
  · congr 1
    have hsum :
        (∑ i : Fin N, risPhaseFactor (bsRisOptimalPhase h_k v_k i) * star (h_k i) * v_k i) =
          ((∑ i : Fin N, ‖v_k i‖ * ‖h_k i‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_assoc, bsRisOptimalPhase_apply, risPhaseFactor_neg_arg_mul, norm_mul, norm_star,
        mul_comm]
    rw [hsum, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _)
      (norm_nonneg _))]

/-- Optimality of the closed-form BS-RIS-ZF RIS phase shifts: for invertible
$\mathbf{Q}_2 \mathbf{Q}_2^H$ and $\sigma^2 > 0$, `bsRisOptimalPhase (h_b k) v_k` with
$v_k = \mathbf{H}_k^H \mathbf{W}_{\mathrm{ZF}}' \mathbf{e}_k$ maximizes `blockedSINR`. -/
theorem bsRisZf_optimalPhase_maximizes_blockedSINR {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ)
    (h_b : Fin K → Fin N → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K)
    (hdet : IsUnit (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ).det) :
    let v_k : Fin N → ℂ := ((H k)ᴴ * bsRisZfMatrix H h_d).mulVec (Pi.single (Sum.inl k) 1)
    let w_b : ∀ m : Fin K, Fin ((fun _ : Fin K ↦ 1) m) → Fin M → ℂ :=
      fun m _ ↦ bsRisZfBlockedBeamformer H h_d m
    let w_d : Fin U_d → Fin M → ℂ := bsRisZfDirectBeamformer H h_d
    (∀ φ : Fin K → Fin N → ℝ,
      blockedSINR (H k) (φ k) (h_b k) w_b w_d σ_sq k 0 ≤
        (∑ i : Fin N, ‖v_k i‖ * ‖h_b k i‖) ^ 2 / σ_sq) ∧
    (∀ φ : Fin K → Fin N → ℝ, φ k = bsRisOptimalPhase (h_b k) v_k →
      blockedSINR (H k) (φ k) (h_b k) w_b w_d σ_sq k 0 =
        (∑ i : Fin N, ‖v_k i‖ * ‖h_b k i‖) ^ 2 / σ_sq) := by
  intro v_k w_b w_d
  have hmax := bsRisOptimalPhase_maximizes_sinr (h_b k) v_k hσ
  refine ⟨fun φ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [bsRisZf_blockedSINR_eq16 H h_d φ h_b σ_sq k hdet]
    exact hmax.1 (φ k)
  · rw [bsRisZf_blockedSINR_eq16 H h_d φ h_b σ_sq k hdet, hφ]
    exact hmax.2

/-! ### Proposition 2: Asymptotic Analysis as $M \to \infty$ (Eqs. (18)–(21)) -/

/-- Block-diagonal asymptotic Gram limit
$\mathrm{blkdiag}(\mathbf{R}_1, \dots, \mathbf{R}_K, \mathbf{I}_{U_d})$. -/
def blockDiagCorr {K N : ℕ} (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) :
    Matrix (RisElemIdx K N U_d) (RisElemIdx K N U_d) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (k, i), Sum.inl (m, j) => if k = m then R k i j else 0
    | Sum.inr u, Sum.inr v => if u = v then 1 else 0
    | _, _ => 0

theorem blockDiagCorr_def {K N : ℕ} (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) :
    blockDiagCorr R U_d =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl (k, i), Sum.inl (m, j) => if k = m then R k i j else 0
        | Sum.inr u, Sum.inr v => if u = v then 1 else 0
        | _, _ => 0 := by rfl

/-- Block-diagonal asymptotic Gram inverse
$\mathrm{blkdiag}(\mathbf{R}_1^{-1}, \dots, \mathbf{R}_K^{-1}, \mathbf{I}_{U_d})$. -/
noncomputable def blockDiagCorrInv {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) :
    Matrix (RisElemIdx K N U_d) (RisElemIdx K N U_d) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (k, i), Sum.inl (m, j) => if k = m then (R k)⁻¹ i j else 0
    | Sum.inr u, Sum.inr v => if u = v then 1 else 0
    | _, _ => 0

theorem blockDiagCorrInv_def {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) :
    blockDiagCorrInv R U_d =
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl (k, i), Sum.inl (m, j) => if k = m then (R k)⁻¹ i j else 0
        | Sum.inr u, Sum.inr v => if u = v then 1 else 0
        | _, _ => 0 := by rfl

/-- Block-row asymptotic cross-correlation matrix
$[\mathbf{0}_{N \times (k-1)N}, \mathbf{R}_k, \mathbf{0}_{N \times ((K-k)N + U_d)}]$. -/
def blockRowCorr {K N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (U_d : ℕ) :
    Matrix (Fin N) (RisElemIdx K N U_d) ℂ :=
  Matrix.of fun i c ↦
    match c with
    | Sum.inl (m, j) => if k = m then R_k i j else 0
    | Sum.inr _ => 0

theorem blockRowCorr_def {K N : ℕ} (R_k : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (U_d : ℕ) :
    blockRowCorr R_k k U_d =
      Matrix.of fun i c ↦
        match c with
        | Sum.inl (m, j) => if k = m then R_k i j else 0
        | Sum.inr _ => 0 := by rfl

/-- The asymptotic post-beamforming vector $\mathbf{f}_k$ in the massive-MIMO limit. -/
noncomputable def bsRisAsympFVec {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) (k : Fin K) : Fin N → ℂ :=
  (blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d * gammaMatrix K N U_d).mulVec
    (Pi.single (Sum.inl k) 1)

theorem bsRisAsympFVec_def {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) (k : Fin K) :
    bsRisAsympFVec R U_d k =
      (blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d * gammaMatrix K N U_d).mulVec
        (Pi.single (Sum.inl k) 1) := by rfl

/-- The asymptotic maximum blocked-UE SINR
$\mathrm{SINR}_{b,k,1}^* = \frac{1}{\sigma_k^2} (\sum_{i=1}^N |f_{k,i}| |h_{k,i}|)^2$. -/
noncomputable def bsRisAsympMaxSINR {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) (h_b : Fin K → Fin N → ℂ)
    (σ_sq : ℝ) (k : Fin K) : ℝ :=
  (∑ i : Fin N, ‖bsRisAsympFVec R U_d k i‖ * ‖h_b k i‖) ^ 2 / σ_sq

theorem bsRisAsympMaxSINR_def {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) (h_b : Fin K → Fin N → ℂ)
    (σ_sq : ℝ) (k : Fin K) :
    bsRisAsympMaxSINR R U_d h_b σ_sq k =
      (∑ i : Fin N, ‖bsRisAsympFVec R U_d k i‖ * ‖h_b k i‖) ^ 2 / σ_sq := by rfl

/-- Right-inverse identity `blockDiagCorr R U_d * blockDiagCorrInv R U_d = 1` when every
correlation block $\mathbf{R}_m$ is invertible. -/
theorem blockDiagCorr_mul_blockDiagCorrInv {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ)
    (hR : ∀ m : Fin K, IsUnit (R m).det) :
    blockDiagCorr R U_d * blockDiagCorrInv R U_d = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases r with
  | inl ki =>
    rcases ki with ⟨k, i⟩
    cases c with
    | inl mj =>
      rcases mj with ⟨m, j⟩
      simp only [blockDiagCorr_def, blockDiagCorrInv_def, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        by_cases hkm : k = m
        · subst hkm
          simp only [↓reduceIte, Sum.inl.injEq, Prod.mk.injEq, true_and]
          have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (R k) (hR k)) i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
        · simp [hkm]
      · intro b _ hbk
        have : k ≠ b := hbk.symm
        simp [this]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    | inr v =>
      simp [blockDiagCorr_def, blockDiagCorrInv_def]
  | inr u =>
    cases c with
    | inl mj =>
      simp [blockDiagCorr_def, blockDiagCorrInv_def]
    | inr v =>
      simp [blockDiagCorr_def, blockDiagCorrInv_def, Matrix.one_apply]

/-- Invertibility of the block-diagonal asymptotic Gram matrix whenever every correlation block
$\mathbf{R}_m$ is invertible. -/
theorem isUnit_det_blockDiagCorr {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ)
    (hR : ∀ m : Fin K, IsUnit (R m).det) :
    IsUnit (blockDiagCorr R U_d).det := by
  have hmul : (blockDiagCorr R U_d).det * (blockDiagCorrInv R U_d).det = 1 := by
    rw [← Matrix.det_mul, blockDiagCorr_mul_blockDiagCorrInv R U_d hR, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hmul)

/-- Explicit inverse formula `(blockDiagCorr R U_d)⁻¹ = blockDiagCorrInv R U_d`. -/
theorem blockDiagCorr_inv_eq {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ)
    (hR : ∀ m : Fin K, IsUnit (R m).det) :
    (blockDiagCorr R U_d)⁻¹ = blockDiagCorrInv R U_d :=
  Matrix.inv_eq_right_inv (blockDiagCorr_mul_blockDiagCorrInv R U_d hR)

/-- When $\mathbf{R}_k$ is invertible, the asymptotic vector $\mathbf{f}_k$ simplifies identically
to the all-ones vector $\mathbf{1}_N$. -/
theorem bsRisAsympFVec_eq_ones {K N : ℕ}
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (U_d : ℕ) (k : Fin K)
    (hRk : IsUnit (R k).det) :
    bsRisAsympFVec R U_d k = fun _ ↦ 1 := by
  have hprod : blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d =
      Matrix.of fun i c ↦
        match c with
        | Sum.inl (m, j) => if k = m ∧ i = j then 1 else 0
        | Sum.inr _ => 0 := by
    ext i c
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    cases c with
    | inl mj =>
      rcases mj with ⟨m, j⟩
      simp only [blockRowCorr_def, blockDiagCorrInv_def, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        by_cases hkm : k = m
        · subst hkm
          simp only [↓reduceIte, true_and]
          have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (R k) hRk) i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
        · simp [hkm]
      · intro b _ hbk
        have : k ≠ b := hbk.symm
        simp [this]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    | inr v =>
      simp [blockRowCorr_def, blockDiagCorrInv_def]
  ext i
  rw [bsRisAsympFVec_def, hprod, Matrix.mulVec_single]
  simp only [Pi.smul_apply, Matrix.col_apply, op_smul_eq_smul, one_smul, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.of_apply, gammaMatrix_apply_inl_inl,
    gammaMatrix_apply_inr_inl, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : i ≠ j := hji.symm
      simp [this]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro m _ hmk
    have : k ≠ m := hmk.symm
    simp [this]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma bsRisChannelMatrix_mul_conjTranspose_apply {K M N U_d : ℕ}
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (h_d : Fin U_d → Fin M → ℂ) :
    (∀ k m i j, (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)
        (Sum.inl (k, i)) (Sum.inl (m, j)) = ((H k)ᴴ * H m) i j) ∧
    (∀ k i u, (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)
        (Sum.inl (k, i)) (Sum.inr u) = (H k)ᴴ.mulVec (h_d u) i) ∧
    (∀ u k i, (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)
        (Sum.inr u) (Sum.inl (k, i)) = star ((H k)ᴴ.mulVec (h_d u) i)) ∧
    (∀ u v, (bsRisChannelMatrix H h_d * (bsRisChannelMatrix H h_d)ᴴ)
        (Sum.inr u) (Sum.inr v) = vecPairing (h_d u) (h_d v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, bsRisChannelMatrix_def]
  · intro k i u
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      bsRisChannelMatrix_def]
  · intro u k i
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      bsRisChannelMatrix_def, Matrix.of_apply, star_star]
    rw [← starRingEnd_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]
  · intro u v
    simp [Matrix.mul_apply, vecPairing_def, bsRisChannelMatrix_def]

private lemma tendsto_matrix_iff {α m n R : Type*} [TopologicalSpace R] {l : Filter α}
    {f : α → Matrix m n R} {A : Matrix m n R} :
    Tendsto f l (nhds A) ↔ ∀ i j, Tendsto (fun x ↦ f x i j) l (nhds (A i j)) := by
  change Tendsto (fun x (i : m) (j : n) ↦ f x i j) l (nhds (fun i j ↦ A i j)) ↔ _
  simp only [tendsto_pi_nhds]

private lemma bsRisZf_gram_tendsto {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun n ↦ (H n k)ᴴ * H n m) atTop (nhds (if k = m then R k else 0)))
    (hHd : ∀ (k : Fin K) (u : Fin U_d),
      Tendsto (fun n ↦ (H n k)ᴴ.mulVec (h_d n u)) atTop (nhds 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun n ↦ vecPairing (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))) :
    Tendsto (fun n ↦ bsRisChannelMatrix (H n) (h_d n) * (bsRisChannelMatrix (H n) (h_d n))ᴴ)
      atTop (nhds (blockDiagCorr R U_d)) := by
  rw [tendsto_matrix_iff]
  intro r c
  cases r with
  | inl ki =>
    rcases ki with ⟨k, i⟩
    cases c with
    | inl mj =>
      rcases mj with ⟨m, j⟩
      have h := tendsto_matrix_iff.mp (hHH k m) i j
      simpa only [(bsRisChannelMatrix_mul_conjTranspose_apply (H _) (h_d _)).1 k m i j,
        blockDiagCorr_def, Matrix.of_apply, apply_ite (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A i j),
        Matrix.zero_apply] using h
    | inr u =>
      have h := (tendsto_pi_nhds.mp (hHd k u)) i
      simpa only [(bsRisChannelMatrix_mul_conjTranspose_apply (H _) (h_d _)).2.1 k i u,
        blockDiagCorr_def, Matrix.of_apply, Pi.zero_apply] using h
  | inr u =>
    cases c with
    | inl ki =>
      rcases ki with ⟨k, i⟩
      have h := (continuous_star.tendsto 0).comp ((tendsto_pi_nhds.mp (hHd k u)) i)
      simpa only [Function.comp_def,
        (bsRisChannelMatrix_mul_conjTranspose_apply (H _) (h_d _)).2.2.1 u k i,
        blockDiagCorr_def, Matrix.of_apply, Pi.zero_apply, star_zero] using h
    | inr v =>
      simpa only [(bsRisChannelMatrix_mul_conjTranspose_apply (H _) (h_d _)).2.2.2 u v,
        blockDiagCorr_def, Matrix.of_apply] using hdd u v

/-- Under asymptotic channel Gram convergence and invertibility of all correlation matrices
$\mathbf{R}_m$, $(\mathbf{Q}_2 \mathbf{Q}_2^H)^{-1}$ converges to
$\mathrm{blkdiag}(\mathbf{R}_1^{-1}, \dots, \mathbf{R}_K^{-1}, \mathbf{I}_{U_d})$. -/
theorem bsRisZf_gramInv_tendsto {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hR : ∀ m : Fin K, IsUnit (R m).det)
    (hHH : ∀ k m : Fin K,
      Tendsto (fun n ↦ (H n k)ᴴ * H n m) atTop (nhds (if k = m then R k else 0)))
    (hHd : ∀ (k : Fin K) (u : Fin U_d),
      Tendsto (fun n ↦ (H n k)ᴴ.mulVec (h_d n u)) atTop (nhds 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun n ↦ vecPairing (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))) :
    Tendsto (fun n ↦ (bsRisChannelMatrix (H n) (h_d n) *
        (bsRisChannelMatrix (H n) (h_d n))ᴴ)⁻¹)
      atTop (nhds (blockDiagCorrInv R U_d)) := by
  have hG := bsRisZf_gram_tendsto H h_d R hHH hHd hdd
  have hdet : (blockDiagCorr R U_d).det ≠ 0 := (isUnit_det_blockDiagCorr R U_d hR).ne_zero
  have hcont : ContinuousAt (fun A : Matrix (RisElemIdx K N U_d) (RisElemIdx K N U_d) ℂ ↦ A⁻¹)
      (blockDiagCorr R U_d) :=
    ContinuousAt.matrix_inv continuousAt_id hdet
  rw [← blockDiagCorr_inv_eq R U_d hR]
  exact hcont.tendsto.comp hG

/-- Under asymptotic channel Gram convergence, $\mathbf{H}_k^H \mathbf{Q}_2^H$ converges to the
block-row matrix $[\mathbf{0}, \mathbf{R}_k, \mathbf{0}]$. -/
theorem bsRisZf_blockRow_tendsto {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (k : Fin K)
    (hHH : ∀ m : Fin K,
      Tendsto (fun n ↦ (H n k)ᴴ * H n m) atTop (nhds (if k = m then R k else 0)))
    (hHd : ∀ u : Fin U_d,
      Tendsto (fun n ↦ (H n k)ᴴ.mulVec (h_d n u)) atTop (nhds 0)) :
    Tendsto (fun n ↦ (H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ)
      atTop (nhds (blockRowCorr (R k) k U_d)) := by
  rw [tendsto_matrix_iff]
  intro i c
  cases c with
  | inl mj =>
    rcases mj with ⟨m, j⟩
    have h := tendsto_matrix_iff.mp (hHH m) i j
    have heq : ∀ n, ((H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ) i (Sum.inl (m, j)) =
        ((H n k)ᴴ * H n m) i j := fun n ↦ by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, bsRisChannelMatrix_def]
    simpa only [heq, blockRowCorr_def, Matrix.of_apply,
      apply_ite (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A i j), Matrix.zero_apply] using h
  | inr u =>
    have h := (tendsto_pi_nhds.mp (hHd u)) i
    have heq : ∀ n, ((H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ) i (Sum.inr u) =
        (H n k)ᴴ.mulVec (h_d n u) i := fun n ↦ by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        bsRisChannelMatrix_def]
    simpa only [heq, blockRowCorr_def, Matrix.of_apply, Pi.zero_apply] using h

/-- Convergence of the effective post-beamforming vector
$\mathbf{H}_k^H \mathbf{W}_{\mathrm{ZF}}' \mathbf{e}_k$ to the asymptotic vector
$\mathbf{f}_k$. -/
theorem bsRisZf_fVec_tendsto {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ) (k : Fin K)
    (hR : ∀ m : Fin K, IsUnit (R m).det)
    (hHH : ∀ k' m : Fin K,
      Tendsto (fun n ↦ (H n k')ᴴ * H n m) atTop (nhds (if k' = m then R k' else 0)))
    (hHd : ∀ (k' : Fin K) (u : Fin U_d),
      Tendsto (fun n ↦ (H n k')ᴴ.mulVec (h_d n u)) atTop (nhds 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun n ↦ vecPairing (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))) :
    Tendsto (fun n ↦ ((H n k)ᴴ * bsRisZfMatrix (H n) (h_d n)).mulVec (Pi.single (Sum.inl k) 1))
      atTop (nhds (bsRisAsympFVec R U_d k)) := by
  have h1 := bsRisZf_blockRow_tendsto H h_d R k (hHH k) (hHd k)
  have h2 := bsRisZf_gramInv_tendsto H h_d R hR hHH hHd hdd
  have hprod : Tendsto
      (fun n ↦ ((H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ) *
        (bsRisChannelMatrix (H n) (h_d n) * (bsRisChannelMatrix (H n) (h_d n))ᴴ)⁻¹ *
        gammaMatrix K N U_d)
      atTop (nhds (blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d * gammaMatrix K N U_d)) := by
    have h12 : Tendsto
        (fun n ↦ ((H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ) *
          (bsRisChannelMatrix (H n) (h_d n) * (bsRisChannelMatrix (H n) (h_d n))ᴴ)⁻¹)
        atTop (nhds (blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d)) := by
      rw [tendsto_matrix_iff]
      intro i c
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun r _ ↦
        (tendsto_matrix_iff.mp h1 i r).mul (tendsto_matrix_iff.mp h2 r c)
    rw [tendsto_matrix_iff]
    intro i c
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun r _ ↦
      (tendsto_matrix_iff.mp h12 i r).mul tendsto_const_nhds
  rw [tendsto_pi_nhds]
  intro i
  have heq : ∀ n, ((H n k)ᴴ * bsRisZfMatrix (H n) (h_d n)).mulVec (Pi.single (Sum.inl k) 1) i =
      (((H n k)ᴴ * (bsRisChannelMatrix (H n) (h_d n))ᴴ) *
        (bsRisChannelMatrix (H n) (h_d n) * (bsRisChannelMatrix (H n) (h_d n))ᴴ)⁻¹ *
        gammaMatrix K N U_d) i (Sum.inl k) := fun n ↦ by
    rw [bsRisZfMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mulVec_single]
    simp [Matrix.col_apply]
  have hlim : bsRisAsympFVec R U_d k i =
      (blockRowCorr (R k) k U_d * blockDiagCorrInv R U_d * gammaMatrix K N U_d) i (Sum.inl k) := by
    rw [bsRisAsympFVec_def, Matrix.mulVec_single]
    simp [Matrix.col_apply]
  simpa only [heq, hlim] using tendsto_matrix_iff.mp hprod i (Sum.inl k)

/-- Asymptotic optimality and SINR convergence for BS-RIS-ZF beamforming: under asymptotic Gram
convergence with invertible correlation matrices $\mathbf{R}_m$ and noise variance $\sigma^2 > 0$,
1. The asymptotic phase vector $\phi_{k,i} = -\sphericalangle(h_{k,i}^* f_{k,i})$ maximizes the
   asymptotic SINR, achieving `bsRisAsympMaxSINR`;
2. Both the finite-antenna `blockedSINR` evaluated at the asymptotic phase shifts and the
   finite-antenna optimal-phase `blockedSINR` converge to `bsRisAsympMaxSINR` as $n \to \infty$. -/
theorem proposition2_bsRisZf_asymptotic {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h_b : Fin K → Fin N → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K)
    (hR : ∀ m : Fin K, IsUnit (R m).det)
    (hHH : ∀ k' m : Fin K,
      Tendsto (fun n ↦ (H n k')ᴴ * H n m) atTop (nhds (if k' = m then R k' else 0)))
    (hHd : ∀ (k' : Fin K) (u : Fin U_d),
      Tendsto (fun n ↦ (H n k')ᴴ.mulVec (h_d n u)) atTop (nhds 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun n ↦ vecPairing (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))) :
    let f_k := bsRisAsympFVec R U_d k
    let φ_asymp := bsRisOptimalPhase (h_b k) f_k
    let v_n := fun n ↦ ((H n k)ᴴ * bsRisZfMatrix (H n) (h_d n)).mulVec (Pi.single (Sum.inl k) 1)
    let w_b : ∀ n (m : Fin K), Fin ((fun _ : Fin K ↦ 1) m) → Fin (M n) → ℂ :=
      fun n m _ ↦ bsRisZfBlockedBeamformer (H n) (h_d n) m
    let w_d : ∀ n, Fin U_d → Fin (M n) → ℂ := fun n ↦ bsRisZfDirectBeamformer (H n) (h_d n)
    ((∀ φ : Fin N → ℝ,
      ‖∑ i : Fin N, risPhaseFactor (φ i) * star (h_b k i) * f_k i‖ ^ 2 / σ_sq ≤
        bsRisAsympMaxSINR R U_d h_b σ_sq k) ∧
      ‖∑ i : Fin N, risPhaseFactor (φ_asymp i) * star (h_b k i) * f_k i‖ ^ 2 / σ_sq =
        bsRisAsympMaxSINR R U_d h_b σ_sq k) ∧
    Tendsto (fun n ↦ blockedSINR (H n k) φ_asymp (h_b k) (w_b n) (w_d n) σ_sq k 0)
      atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) ∧
    Tendsto (fun n ↦ blockedSINR (H n k) (bsRisOptimalPhase (h_b k) (v_n n)) (h_b k)
        (w_b n) (w_d n) σ_sq k 0)
      atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) := by
  intro f_k φ_asymp v_n w_b w_d
  have hmax := bsRisOptimalPhase_maximizes_sinr (h_b k) f_k hσ
  have hf := bsRisZf_fVec_tendsto H h_d R k hR hHH hHd hdd
  have hG := bsRisZf_gram_tendsto H h_d R hHH hHd hdd
  have hdet_lim : (blockDiagCorr R U_d).det ≠ 0 := (isUnit_det_blockDiagCorr R U_d hR).ne_zero
  have hdet_ev : ∀ᶠ n in atTop,
      IsUnit (bsRisChannelMatrix (H n) (h_d n) * (bsRisChannelMatrix (H n) (h_d n))ᴴ).det := by
    have hdet_t := ((continuous_id.matrix_det).tendsto (blockDiagCorr R U_d)).comp hG
    have hne := hdet_t.eventually_ne hdet_lim
    filter_upwards [hne] with n hn
    exact isUnit_iff_ne_zero.mpr hn
  refine ⟨hmax, ?_, ?_⟩
  · have h_rhs : Tendsto
        (fun n ↦ ‖∑ i : Fin N, risPhaseFactor (φ_asymp i) * star (h_b k i) * v_n n i‖ ^ 2 / σ_sq)
        atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) := by
      rw [bsRisAsympMaxSINR_def, ← hmax.2]
      refine (((tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp hf) i)).norm).pow 2).div_const σ_sq
    refine h_rhs.congr' ?_
    filter_upwards [hdet_ev] with n hn
    exact (bsRisZf_blockedSINR_eq16 (H n) (h_d n) (fun _ ↦ φ_asymp) h_b σ_sq k hn).symm
  · have h_rhs : Tendsto
        (fun n ↦ (∑ i : Fin N, ‖v_n n i‖ * ‖h_b k i‖) ^ 2 / σ_sq)
        atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) := by
      rw [bsRisAsympMaxSINR_def]
      refine ((tendsto_finsetSum _ fun i _ ↦
        ((tendsto_pi_nhds.mp hf) i).norm.mul tendsto_const_nhds).pow 2).div_const σ_sq
    refine h_rhs.congr' ?_
    filter_upwards [hdet_ev] with n hn
    have hopt := (bsRisZf_optimalPhase_maximizes_blockedSINR (H n) (h_d n) h_b hσ k hn).2
      (fun _ ↦ bsRisOptimalPhase (h_b k) (v_n n)) rfl
    exact hopt.symm

/-- Direct `M : ℕ` parameterization of Proposition 2 (`M → ∞`) obtained by instantiating
`proposition2_bsRisZf_asymptotic` at `M n := n`. -/
theorem proposition2_bsRisZf_asymptotic_nat {K N U_d : ℕ}
    (H : ∀ M : ℕ, Fin K → Matrix (Fin M) (Fin N) ℂ)
    (h_d : ∀ M : ℕ, Fin U_d → Fin M → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h_b : Fin K → Fin N → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K)
    (hR : ∀ m : Fin K, IsUnit (R m).det)
    (hHH : ∀ k' m : Fin K,
      Tendsto (fun M ↦ (H M k')ᴴ * H M m) atTop (nhds (if k' = m then R k' else 0)))
    (hHd : ∀ (k' : Fin K) (u : Fin U_d),
      Tendsto (fun M ↦ (H M k')ᴴ.mulVec (h_d M u)) atTop (𝓝 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun M ↦ vecPairing (h_d M u) (h_d M v)) atTop (nhds (if u = v then 1 else 0))) :
    let f_k := bsRisAsympFVec R U_d k
    let φ_asymp := bsRisOptimalPhase (h_b k) f_k
    let v_M := fun M ↦ ((H M k)ᴴ * bsRisZfMatrix (H M) (h_d M)).mulVec (Pi.single (Sum.inl k) 1)
    let w_b : ∀ M (m : Fin K), Fin ((fun _ : Fin K ↦ 1) m) → Fin M → ℂ :=
      fun M m _ ↦ bsRisZfBlockedBeamformer (H M) (h_d M) m
    let w_d : ∀ M, Fin U_d → Fin M → ℂ := fun M ↦ bsRisZfDirectBeamformer (H M) (h_d M)
    ((∀ φ : Fin N → ℝ,
      ‖∑ i : Fin N, risPhaseFactor (φ i) * star (h_b k i) * f_k i‖ ^ 2 / σ_sq ≤
        bsRisAsympMaxSINR R U_d h_b σ_sq k) ∧
      ‖∑ i : Fin N, risPhaseFactor (φ_asymp i) * star (h_b k i) * f_k i‖ ^ 2 / σ_sq =
        bsRisAsympMaxSINR R U_d h_b σ_sq k) ∧
    Tendsto (fun M ↦ blockedSINR (H M k) φ_asymp (h_b k) (w_b M) (w_d M) σ_sq k 0)
      atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) ∧
    Tendsto (fun M ↦ blockedSINR (H M k) (bsRisOptimalPhase (h_b k) (v_M M)) (h_b k)
        (w_b M) (w_d M) σ_sq k 0)
      atTop (nhds (bsRisAsympMaxSINR R U_d h_b σ_sq k)) :=
  proposition2_bsRisZf_asymptotic (M := id) H h_d R h_b hσ k hR hHH hHd hdd

/-- Asymptotic convergence of the BS-RIS-ZF optimal RIS phase shifts (Eq. (18), `eq_phase_aymp`):
whenever $h_{k,i} \ne 0$, the finite-antenna optimal phase factor
$e^{j\phi_{\mathrm{opt},k,i}(n)}$ converges as $n \to \infty$ to the asymptotic optimal phase
factor $e^{j\phi_{\mathrm{asymp},k,i}}$; moreover, when $h_{k,i}^* f_{k,i}$ lies off the
negative real branch cut (`Complex.slitPlane`), the principal angle
$\phi_{\mathrm{opt},k,i}(n)$ converges directly to $\phi_{\mathrm{asymp},k,i}$. -/
theorem bsRisZf_optimalPhase_tendsto {K N U_d : ℕ} {M : ℕ → ℕ}
    (H : ∀ n, Fin K → Matrix (Fin (M n)) (Fin N) ℂ)
    (h_d : ∀ n, Fin U_d → Fin (M n) → ℂ)
    (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h_b : Fin K → Fin N → ℂ) (k : Fin K) (i : Fin N)
    (hh : h_b k i ≠ 0) (hR : ∀ m : Fin K, IsUnit (R m).det)
    (hHH : ∀ k' m : Fin K,
      Tendsto (fun n ↦ (H n k')ᴴ * H n m) atTop (nhds (if k' = m then R k' else 0)))
    (hHd : ∀ (k' : Fin K) (u : Fin U_d),
      Tendsto (fun n ↦ (H n k')ᴴ.mulVec (h_d n u)) atTop (nhds 0))
    (hdd : ∀ u v : Fin U_d,
      Tendsto (fun n ↦ vecPairing (h_d n u) (h_d n v)) atTop (nhds (if u = v then 1 else 0))) :
    let f_k := bsRisAsympFVec R U_d k
    let v_n := fun n ↦ ((H n k)ᴴ * bsRisZfMatrix (H n) (h_d n)).mulVec (Pi.single (Sum.inl k) 1)
    Tendsto (fun n ↦ risPhaseFactor (bsRisOptimalPhase (h_b k) (v_n n) i))
      atTop (nhds (risPhaseFactor (bsRisOptimalPhase (h_b k) f_k i))) ∧
    (star (h_b k i) * f_k i ∈ Complex.slitPlane →
      Tendsto (fun n ↦ bsRisOptimalPhase (h_b k) (v_n n) i)
        atTop (nhds (bsRisOptimalPhase (h_b k) f_k i))) := by
  intro f_k v_n
  have hf := bsRisZf_fVec_tendsto H h_d R k hR hHH hHd hdd
  have hz_t : Tendsto (fun n ↦ star (h_b k i) * v_n n i) atTop
      (nhds (star (h_b k i) * f_k i)) :=
    tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hf) i)
  have hf_one : f_k i = 1 := congrFun (bsRisAsympFVec_eq_ones R U_d k (hR k)) i
  have hz_ne : star (h_b k i) * f_k i ≠ 0 := by
    rw [hf_one, mul_one]
    exact star_ne_zero.mpr hh
  have hphase_eq : ∀ z : ℂ, z ≠ 0 → risPhaseFactor (-Complex.arg z) = (‖z‖ : ℂ) / z := by
    intro z hz
    exact eq_div_of_mul_eq hz (risPhaseFactor_neg_arg_mul z)
  constructor
  · have hcont : ContinuousAt (fun z : ℂ ↦ (‖z‖ : ℂ) / z) (star (h_b k i) * f_k i) :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousAt.div continuousAt_id hz_ne
    have ht := hcont.tendsto.comp hz_t
    rw [← hphase_eq _ hz_ne] at ht
    refine ht.congr' ?_
    filter_upwards [hz_t.eventually_ne hz_ne] with n hzn
    dsimp only [Function.comp_apply]
    rw [bsRisOptimalPhase_apply, hphase_eq _ hzn]
  · intro hslit
    have hcont : ContinuousAt (fun z : ℂ ↦ -Complex.arg z) (star (h_b k i) * f_k i) :=
      (Complex.continuousAt_arg hslit).neg
    exact (hcont.tendsto.comp hz_t :
      Tendsto (fun n ↦ bsRisOptimalPhase (h_b k) (v_n n) i)
        atTop (nhds (bsRisOptimalPhase (h_b k) f_k i)))

/-! ### Concrete Non-Vacuity Witness ($K = 2, N = 2, U_d = 1, M = 5$) -/

/-- Explicit non-diagonal invertible correlation matrices $\mathbf{R}_0 = \begin{pmatrix} 2 & 1 \\
1 & 1 \end{pmatrix}$ and $\mathbf{R}_1 = \begin{pmatrix} 5 & 1 \\ 1 & 1 \end{pmatrix}$ for the
$K = 2, N = 2$ non-vacuity witness. -/
def bsRisWitnessCorr : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 5 else 1

/-- Explicit BS-to-RIS channel matrices $\mathbf{H}_0, \mathbf{H}_1 \in \mathbb{C}^{5 \times 2}$
with disjoint BS antenna supports realizing `bsRisWitnessCorr`. -/
def bsRisWitnessH : Fin 2 → Matrix (Fin 5) (Fin 2) ℂ
  | ⟨0, _⟩ => Matrix.of fun m i ↦
      if m = 0 then 1 else if m = 1 ∧ i = 0 then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun m i ↦
      if m = 2 then 1 else if m = 3 ∧ i = 0 then 2 else 0

/-- Explicit direct-UE channel vector $\mathbf{h}_{d,0} = \mathbf{e}_4 \in \mathbb{C}^5$
orthogonal to both RIS channel blocks. -/
def bsRisWitnessHd : Fin 1 → Fin 5 → ℂ :=
  fun _ m ↦ if m = 4 then 1 else 0

/-- Joint satisfiability (non-vacuity) witness for BS-RIS-ZF and asymptotic convergence with
$K = 2$, $N = 2$, $U_d = 1$, $M = 5$: both correlation matrices are non-diagonal and invertible,
the stacked Gram matrix $\mathbf{Q}_2 \mathbf{Q}_2^H$ is invertible and equals `blockDiagCorr`,
and the Gram orthogonality hypotheses hold simultaneously. -/
theorem bsRisZf_nonvacuity_witness :
    (∀ k : Fin 2, bsRisWitnessCorr k 0 1 ≠ 0) ∧
    (∀ k : Fin 2, IsUnit (bsRisWitnessCorr k).det) ∧
    IsUnit (bsRisChannelMatrix bsRisWitnessH bsRisWitnessHd *
      (bsRisChannelMatrix bsRisWitnessH bsRisWitnessHd)ᴴ).det ∧
    (∀ k m : Fin 2,
      (bsRisWitnessH k)ᴴ * bsRisWitnessH m =
        if k = m then bsRisWitnessCorr k else 0) ∧
    (∀ (k : Fin 2) (u : Fin 1), (bsRisWitnessH k)ᴴ.mulVec (bsRisWitnessHd u) = 0) ∧
    (∀ u v : Fin 1,
      vecPairing (bsRisWitnessHd u) (bsRisWitnessHd v) = if u = v then 1 else 0) := by
  have hR_nd : ∀ k : Fin 2, bsRisWitnessCorr k 0 1 ≠ 0 := by
    intro k
    fin_cases k <;> simp [bsRisWitnessCorr]
  have hR_det : ∀ k : Fin 2, IsUnit (bsRisWitnessCorr k).det := by
    intro k
    fin_cases k
    · rw [Matrix.det_fin_two]
      simp [bsRisWitnessCorr]
      norm_num
    · rw [Matrix.det_fin_two]
      simp [bsRisWitnessCorr]
      norm_num
  have hHH : ∀ k m : Fin 2,
      (bsRisWitnessH k)ᴴ * bsRisWitnessH m = if k = m then bsRisWitnessCorr k else 0 := by
    intro k m
    fin_cases k <;> fin_cases m <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five,
            bsRisWitnessH, bsRisWitnessCorr, map_ofNat]
  have hHd : ∀ (k : Fin 2) (u : Fin 1), (bsRisWitnessH k)ᴴ.mulVec (bsRisWitnessHd u) = 0 := by
    intro k u
    fin_cases k
    all_goals
      fin_cases u
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, bsRisWitnessH, bsRisWitnessHd]
  have hdd : ∀ u v : Fin 1,
      vecPairing (bsRisWitnessHd u) (bsRisWitnessHd v) = if u = v then 1 else 0 := by
    intro u v
    fin_cases u
    fin_cases v
    simp [vecPairing_def, bsRisWitnessHd]
  have hQ2 : bsRisChannelMatrix bsRisWitnessH bsRisWitnessHd *
      (bsRisChannelMatrix bsRisWitnessH bsRisWitnessHd)ᴴ =
      blockDiagCorr bsRisWitnessCorr 1 := by
    ext r c
    cases r with
    | inl ki =>
      rcases ki with ⟨k, i⟩
      cases c with
      | inl mj =>
        rcases mj with ⟨m, j⟩
        rw [(bsRisChannelMatrix_mul_conjTranspose_apply bsRisWitnessH bsRisWitnessHd).1, hHH k m]
        by_cases hkm : k = m <;> simp [blockDiagCorr_def, hkm]
      | inr u =>
        rw [(bsRisChannelMatrix_mul_conjTranspose_apply bsRisWitnessH bsRisWitnessHd).2.1,
          hHd k u]
        simp [blockDiagCorr_def]
    | inr u =>
      cases c with
      | inl ki =>
        rcases ki with ⟨k, i⟩
        rw [(bsRisChannelMatrix_mul_conjTranspose_apply bsRisWitnessH bsRisWitnessHd).2.2.1,
          hHd k u]
        simp [blockDiagCorr_def]
      | inr v =>
        rw [(bsRisChannelMatrix_mul_conjTranspose_apply bsRisWitnessH bsRisWitnessHd).2.2.2,
          hdd u v]
        simp [blockDiagCorr_def]
  refine ⟨hR_nd, hR_det, ?_, hHH, hHd, hdd⟩
  rw [hQ2]
  exact isUnit_det_blockDiagCorr bsRisWitnessCorr 1 hR_det

end Papers.arxiv_2303_04272
