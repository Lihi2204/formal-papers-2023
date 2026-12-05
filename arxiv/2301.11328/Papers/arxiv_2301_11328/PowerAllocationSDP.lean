module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Demirhan, Ahmed Alkhateeb, "Cell-Free
   ISAC MIMO Systems: Joint Sensing and Communication Beamforming", arXiv:2301.11328 (v1),
   https://arxiv.org/abs/2301.11328. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11328.SystemModel

/-!
# Joint Sensing and Communication: Power Allocation with Fixed Beams

This module formalizes the fixed-beam power allocation problem `(P3.1a)`, its stacked-vector
reformulation `(P3.1b)`, its semidefinite programming reformulation `(P3.1-SDP)`, and its
semidefinite relaxation `(P3.1-SDR)` from Demirhan and Alkhateeb (`arXiv:2301.11328v1`,
Section VI).

## Main declarations

* `Papers.«arxiv-2301.11328».effectiveCommChannel` and
  `Papers.«arxiv-2301.11328».effectiveSensingGain`: effective channels $\rho_{mus}$ and sensing
  gains $\varrho_{ms}$ for fixed normalized beams.
* `Papers.«arxiv-2301.11328».IsFeasibleP31a` and `Papers.«arxiv-2301.11328».IsFeasibleP31b`:
  feasibility predicates for `(P3.1a)` and `(P3.1b)`, connected by `p31a_to_p31b` and
  `p31b_to_p31a`.
* `Papers.«arxiv-2301.11328».IsFeasibleP31Sdp` and `Papers.«arxiv-2301.11328».IsFeasibleP31Sdr`:
  SDP and SDR formulations of fixed-beam power allocation, connected by `p31b_to_p31Sdp` and
  `p31Sdr_relaxes_p31Sdp`.
* `Papers.«arxiv-2301.11328».fixedBeamPowerAlloc_preserves_sensingSnr`:
  embedding of fixed-beam power allocation objective into the joint beamforming objective.

## Source correspondence

* Section VI (`sec:power-allocation`, eqs. (40)–(42)): `(P3.1a)`, `(P3.1b)`, `(P3.1-SDP)`, and
  `(P3.1-SDR)`.
-/

@[expose] public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder Matrix
open Complex Matrix

noncomputable section

section Definitions

/-- Effective communication channel $\rho_{mus} = \mathbf{h}_{mu}^H \bar{\mathbf{f}}_{ms}$
between UE $u$ and AP $m$ due to stream $s$ with pre-determined beam $\bar{\mathbf{f}}_{ms}$
(Section VI). -/
def effectiveCommChannel {ιMt ιNt ιU ιQ : Type*} [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (m : ιMt) (u : ιU) (s : ιU ⊕ ιQ) : ℂ :=
  star (h m u) ⬝ᵥ fBar m s

lemma effectiveCommChannel_def {ιMt ιNt ιU ιQ : Type*} [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (m : ιMt) (u : ιU) (s : ιU ⊕ ιQ) :
    effectiveCommChannel h fBar m u s = star (h m u) ⬝ᵥ fBar m s :=
  rfl

/-- Effective sensing channel gain
$\varrho_{ms} = |\mathbf{a}^H(\theta_m)\bar{\mathbf{f}}_{ms}|^2 \sum_{m_r \in \mathcal{M}_r}
\zeta_{m m_r}^2$ due to stream $s$ of AP $m$ (Section VI). -/
def effectiveSensingGain {ιMt ιMr ιNt ιU ιQ : Type*} [Fintype ιMr] [Fintype ιNt]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (m : ιMt) (s : ιU ⊕ ιQ) : ℝ :=
  Complex.normSq (star (aTx m) ⬝ᵥ fBar m s) * totalSensingGain zetaSq m

/-- Stacked effective channel vector $\bm{\rho}_{us} = [\rho_{1us}, \dots, \rho_{M_t u s}]^T
\in \mathbb{C}^{M_t}$ (Section VI). -/
def effChannelVec {ιMt ιNt ιU ιQ : Type*} [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (u : ιU) (s : ιU ⊕ ιQ) : ιMt → ℂ :=
  fun m ↦ effectiveCommChannel h fBar m u s

/-- Stacked effective sensing gain vector $\bm{\varrho}_s = [\varrho_{1s}, \dots, \varrho_{M_t s}]^T
\in \mathbb{R}^{M_t}$ (Section VI). -/
def effSensingVec {ιMt ιMr ιNt ιU ιQ : Type*} [Fintype ιMr] [Fintype ιNt]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (s : ιU ⊕ ιQ) : ιMt → ℝ :=
  fun m ↦ effectiveSensingGain aTx fBar zetaSq m s

/-- Per-stream square-root power vector $\mathbf{p}_s = [\sqrt{p_{1s}}, \dots, \sqrt{p_{M_t s}}]^T
\in \mathbb{R}^{M_t}$ (Section VI). -/
def sqrtPowerVec {ιMt ιU ιQ : Type*} (p : ιMt → ιU ⊕ ιQ → ℝ) (s : ιU ⊕ ιQ) : ιMt → ℝ :=
  fun m ↦ Real.sqrt (p m s)

/-- AP selection matrix $\widetilde{\mathbf{D}}_m \in \mathbb{R}^{M_t \times M_t}$ for the
power allocation problem, with $[\widetilde{\mathbf{D}}_m]_{ij} = 1$ if $i = j = m$ and $0$
otherwise (Section VI). -/
def apDiagSelection {ιMt : Type*} [DecidableEq ιMt] (m : ιMt) : Matrix ιMt ιMt ℝ :=
  Matrix.of fun i j ↦ if i = m ∧ j = m then 1 else 0

lemma apDiagSelection_apply {ιMt : Type*} [DecidableEq ιMt] (m i j : ιMt) :
    apDiagSelection m i j = if i = m ∧ j = m then 1 else 0 :=
  rfl

lemma apDiagSelection_isSymm {ιMt : Type*} [DecidableEq ιMt] (m : ιMt) :
    (apDiagSelection m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, apDiagSelection_apply]
  split_ifs with h1 h2 h2 <;> simp_all

lemma apDiagSelection_posSemidef {ιMt : Type*} [Finite ιMt] [DecidableEq ιMt] (m : ιMt) :
    (apDiagSelection m).PosSemidef := by
  have : Fintype ιMt := Fintype.ofFinite ιMt
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨apDiagSelection_isSymm m, fun x ↦ ?_⟩
  simp only [dotProduct, mulVec, apDiagSelection_apply, star_trivial, ite_mul, zero_mul,
    one_mul]
  rw [Finset.sum_eq_single m]
  · simp only [true_and]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      exact mul_self_nonneg (x m)
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · intro b _ hb; simp [hb]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Real rank-1 symmetric outer product $\mathbf{P}_s = \mathbf{p}_s \mathbf{p}_s^T \in
\mathbb{R}^{M_t \times M_t}$ (Section VI). -/
def realOuterSelf {ι : Type*} (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ v i * v j

lemma realOuterSelf_apply {ι : Type*} (v : ι → ℝ) (i j : ι) :
    realOuterSelf v i j = v i * v j :=
  rfl

lemma realOuterSelf_isSymm {ι : Type*} (v : ι → ℝ) :
    (realOuterSelf v).IsSymm := by
  ext i j
  simp [realOuterSelf_apply, mul_comm]

lemma realOuterSelf_posSemidef {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (realOuterSelf v).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨realOuterSelf_isSymm v, fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ realOuterSelf v *ᵥ x = (∑ i : ι, x i * v i) * (∑ i : ι, x i * v i) := by
    simp only [dotProduct, mulVec, realOuterSelf_apply, star_trivial, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact mul_self_nonneg _

/-- Channel outer product $\bm{\Gamma}_{us} = \bm{\rho}_{us} \bm{\rho}_{us}^H \in
\mathbb{C}^{M_t \times M_t}$ (Section VI). -/
def gammaCommMatrix {ιMt : Type*} (rho : ιMt → ℂ) : Matrix ιMt ιMt ℂ :=
  outerSelf rho

/-- Diagonal sensing gain matrix $\bm{\Gamma}'_s = \mathrm{diag}(\bm{\varrho}_s) \in
\mathbb{R}^{M_t \times M_t}$ (Section VI). -/
def gammaSensingDiag {ιMt : Type*} [DecidableEq ιMt] (varrho : ιMt → ℝ) : Matrix ιMt ιMt ℝ :=
  Matrix.diagonal varrho

/-- Objective of `(P3.1a)` (eq. (40a)): $\sum_{m \in \mathcal{M}_t} \sum_{s \in \mathcal{S}}
p_{ms} \varrho_{ms}$. -/
def powerAllocObjective {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (p : ιMt → ιU ⊕ ιQ → ℝ) : ℝ :=
  ∑ m : ιMt, ∑ s : ιU ⊕ ιQ, p m s * effectiveSensingGain aTx fBar zetaSq m s

/-- Feasibility of power allocation coefficients $\{p_{ms}\}$ for `(P3.1a)`
(eq. (40), `\label{eq:power-allocation}`). -/
def IsFeasibleP31a {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιU] [DecidableEq ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (p : ιMt → ιU ⊕ ιQ → ℝ) : Prop :=
  (∀ m s, 0 ≤ p m s) ∧
  (∀ u : ιU, (gamma u)⁻¹ *
      Complex.normSq (∑ m : ιMt,
        (Real.sqrt (p m (Sum.inl u)) : ℂ) * effectiveCommChannel h fBar m u (Sum.inl u)) ≥
    (∑ s ∈ Finset.univ.erase (Sum.inl u),
      Complex.normSq (∑ m : ιMt,
        (Real.sqrt (p m s) : ℂ) * effectiveCommChannel h fBar m u s)) + sigmaSq u) ∧
  (∀ m : ιMt, ∑ s : ιU ⊕ ιQ, p m s ≤ P m)

/-- Stacked-vector objective of `(P3.1b)` (eq. (41a)):
$\sum_{s \in \mathcal{S}} (\mathbf{p}_s \odot \mathbf{p}_s)^T \bm{\varrho}_s$. -/
def powerAllocVecObjective {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (pVec : ιU ⊕ ιQ → ιMt → ℝ) : ℝ :=
  ∑ s : ιU ⊕ ιQ, ∑ m : ιMt, (pVec s m * pVec s m) * effSensingVec aTx fBar zetaSq s m

/-- Feasibility of stacked square-root power vectors $\{\mathbf{p}_s\}$ for `(P3.1b)`
(eq. (41), `\label{eq:power-allocation-new_vars}`). -/
def IsFeasibleP31b {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (pVec : ιU ⊕ ιQ → ιMt → ℝ) : Prop :=
  (∀ u : ιU, (gamma u)⁻¹ *
      Complex.normSq (∑ m : ιMt,
        (pVec (Sum.inl u) m : ℂ) * effChannelVec h fBar u (Sum.inl u) m) ≥
    (∑ s ∈ Finset.univ.erase (Sum.inl u),
      Complex.normSq (∑ m : ιMt,
        (pVec s m : ℂ) * effChannelVec h fBar u s m)) + sigmaSq u) ∧
  (∀ m : ιMt, ∑ s : ιU ⊕ ιQ, ∑ i : ιMt, (apDiagSelection m *ᵥ pVec s) i ^ 2 ≤ P m)

/-- Objective of `(P3.1-SDP)` and `(P3.1-SDR)` (eq. (42a)):
$\sum_{s \in \mathcal{S}} \mathrm{Tr}(\mathbf{P}_s \bm{\Gamma}'_s)$. -/
def powerAllocSdpObjective {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιMt]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (PMat : ιU ⊕ ιQ → Matrix ιMt ιMt ℝ) : ℝ :=
  ∑ s : ιU ⊕ ιQ, (PMat s * gammaSensingDiag (effSensingVec aTx fBar zetaSq s)).trace

/-- Feasibility of PSD matrices $\{\mathbf{P}_s\}$ for the relaxed problem `(P3.1-SDR)`
(eqs. (42a)–(42d)). -/
def IsFeasibleP31Sdr {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (PMat : ιU ⊕ ιQ → Matrix ιMt ιMt ℝ) : Prop :=
  (∀ u : ιU, (gamma u)⁻¹ *
      (((PMat (Sum.inl u)).map Complex.ofReal *
        gammaCommMatrix (effChannelVec h fBar u (Sum.inl u))).trace).re ≥
    (∑ s ∈ Finset.univ.erase (Sum.inl u),
      (((PMat s).map Complex.ofReal *
        gammaCommMatrix (effChannelVec h fBar u s)).trace).re) + sigmaSq u) ∧
  (∀ m : ιMt, ∑ s : ιU ⊕ ιQ, (PMat s * apDiagSelection m).trace ≤ P m) ∧
  (∀ s : ιU ⊕ ιQ, (PMat s).PosSemidef)

/-- Feasibility for the rank-constrained SDP `(P3.1-SDP)` (eq. (42),
`\label{eq:power-allocation-SDP}`), relaxing the paper's literal `rank(P_s) = 1` to
`(PMat s).rank ≤ 1` so that zero-power streams remain feasible. -/
def IsFeasibleP31Sdp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (PMat : ιU ⊕ ιQ → Matrix ιMt ιMt ℝ) : Prop :=
  IsFeasibleP31Sdr h fBar gamma sigmaSq P PMat ∧ ∀ s : ιU ⊕ ιQ, (PMat s).rank ≤ 1

end Definitions

section ReformulationEquivalences

/-- Trace identity $\mathrm{Tr}((\mathbf{v}\mathbf{v}^T) \mathrm{diag}(\bm{\varrho})) =
\sum_m v_m^2 \varrho_m$. -/
lemma trace_realOuterSelf_gammaSensingDiag {ιMt : Type*} [Fintype ιMt] [DecidableEq ιMt]
    (v : ιMt → ℝ) (varrho : ιMt → ℝ) :
    (realOuterSelf v * gammaSensingDiag varrho).trace = ∑ m : ιMt, (v m * v m) * varrho m := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realOuterSelf_apply, gammaSensingDiag,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Trace identity $\mathrm{Re}\,\mathrm{Tr}(\mathbf{v}\mathbf{v}^T (\bm{\rho}\bm{\rho}^H)) =
|\sum_m v_m \rho_m|^2$. -/
lemma re_trace_realOuterSelf_gammaComm {ιMt : Type*} [Fintype ιMt]
    (v : ιMt → ℝ) (rho : ιMt → ℂ) :
    (((realOuterSelf v).map Complex.ofReal * gammaCommMatrix rho).trace).re =
      Complex.normSq (∑ m : ιMt, (v m : ℂ) * rho m) := by
  have hmap : (realOuterSelf v).map Complex.ofReal = outerSelf (fun m ↦ (v m : ℂ)) := by
    ext i j
    simp [realOuterSelf_apply, outerSelf_apply]
  rw [hmap, gammaCommMatrix, trace_mul_outerSelf]
  have hdot : star rho ⬝ᵥ (outerSelf (fun m ↦ (v m : ℂ)) *ᵥ rho) =
      star (∑ m : ιMt, (v m : ℂ) * rho m) * (∑ m : ιMt, (v m : ℂ) * rho m) := by
    simp only [dotProduct, mulVec, outerSelf_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]

/-- Trace identity $\mathrm{Tr}((\mathbf{v}\mathbf{v}^T) \widetilde{\mathbf{D}}_m) =
\|\widetilde{\mathbf{D}}_m \mathbf{v}\|_2^2$. -/
lemma trace_realOuterSelf_apDiagSelection {ιMt : Type*} [Fintype ιMt] [DecidableEq ιMt]
    (v : ιMt → ℝ) (m : ιMt) :
    (realOuterSelf v * apDiagSelection m).trace =
      ∑ i : ιMt, (apDiagSelection m *ᵥ v) i ^ 2 := by
  have hleft : (realOuterSelf v * apDiagSelection m).trace = v m * v m := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realOuterSelf_apply,
      apDiagSelection_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hright : (∑ i : ιMt, (apDiagSelection m *ᵥ v) i ^ 2) = v m * v m := by
    rw [Finset.sum_eq_single m]
    · simp only [mulVec, dotProduct, apDiagSelection_apply, true_and, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
    · intro b _ hb
      simp [mulVec, dotProduct, apDiagSelection_apply, hb]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  rw [hleft, hright]

/-- Mapping from `(P3.1a)` to `(P3.1b)` via $\mathbf{p}_s = [\sqrt{p_{ms}}]$ preserves
feasibility and objective value (eqs. (40)–(41)). -/
theorem p31a_to_p31b {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (aTx : ιMt → ιNt → ℂ) (h : ιMt → ιU → ιNt → ℂ)
    (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ) (p : ιMt → ιU ⊕ ιQ → ℝ)
    (hfeas : IsFeasibleP31a h fBar gamma sigmaSq P p) :
    IsFeasibleP31b h fBar gamma sigmaSq P (sqrtPowerVec p) ∧
      powerAllocVecObjective aTx fBar zetaSq (sqrtPowerVec p) =
        powerAllocObjective aTx fBar zetaSq p := by
  rcases hfeas with ⟨hp0, hsinr, hpow⟩
  refine ⟨⟨hsinr, ?_⟩, ?_⟩
  · intro m
    have hterm : ∀ s : ιU ⊕ ιQ,
        ∑ i : ιMt, (apDiagSelection m *ᵥ sqrtPowerVec p s) i ^ 2 = p m s := by
      intro s
      rw [← trace_realOuterSelf_apDiagSelection]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realOuterSelf_apply,
        apDiagSelection_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single m]
      · simp [sqrtPowerVec, Real.mul_self_sqrt (hp0 m s)]
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hterm]
    exact hpow m
  · unfold powerAllocVecObjective powerAllocObjective sqrtPowerVec effSensingVec
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.mul_self_sqrt (hp0 m s)]

/-- Mapping from `(P3.1b)` back to `(P3.1a)` via $p_{ms} = (\mathbf{p}_s)_m^2$ preserves
feasibility and objective value (eqs. (40)–(41)). -/
theorem p31b_to_p31a {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (aTx : ιMt → ιNt → ℂ) (h : ιMt → ιU → ιNt → ℂ)
    (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ) (pVec : ιU ⊕ ιQ → ιMt → ℝ)
    (hnonneg : ∀ s m, 0 ≤ pVec s m)
    (hfeas : IsFeasibleP31b h fBar gamma sigmaSq P pVec) :
    IsFeasibleP31a h fBar gamma sigmaSq P (fun m s ↦ pVec s m ^ 2) ∧
      powerAllocObjective aTx fBar zetaSq (fun m s ↦ pVec s m ^ 2) =
        powerAllocVecObjective aTx fBar zetaSq pVec := by
  rcases hfeas with ⟨hsinr, hpow⟩
  have hsqrt : ∀ m s, Real.sqrt (pVec s m ^ 2) = pVec s m := fun m s ↦
    Real.sqrt_sq (hnonneg s m)
  refine ⟨⟨fun m s ↦ sq_nonneg _, ?_, ?_⟩, ?_⟩
  · intro u
    simpa [hsqrt, effChannelVec] using hsinr u
  · intro m
    have hpowm := hpow m
    simp_rw [← trace_realOuterSelf_apDiagSelection] at hpowm
    have hterm : ∀ s : ιU ⊕ ιQ,
        (realOuterSelf (pVec s) * apDiagSelection m).trace = pVec s m ^ 2 := by
      intro s
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, realOuterSelf_apply,
        apDiagSelection_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single m]
      · simp [sq]
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    simp_rw [hterm] at hpowm
    exact hpowm
  · unfold powerAllocObjective powerAllocVecObjective effSensingVec
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Mapping from `(P3.1b)` to `(P3.1-SDP)` via $\mathbf{P}_s = \mathbf{p}_s \mathbf{p}_s^T$
preserves feasibility and objective value (eqs. (41)–(42)). -/
theorem p31b_to_p31Sdp {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (aTx : ιMt → ιNt → ℂ) (h : ιMt → ιU → ιNt → ℂ)
    (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ) (pVec : ιU ⊕ ιQ → ιMt → ℝ)
    (hfeas : IsFeasibleP31b h fBar gamma sigmaSq P pVec) :
    IsFeasibleP31Sdp h fBar gamma sigmaSq P (fun s ↦ realOuterSelf (pVec s)) ∧
      powerAllocSdpObjective aTx fBar zetaSq (fun s ↦ realOuterSelf (pVec s)) =
        powerAllocVecObjective aTx fBar zetaSq pVec := by
  rcases hfeas with ⟨hsinr, hpow⟩
  refine ⟨⟨⟨?_, ?_, fun s ↦ realOuterSelf_posSemidef (pVec s)⟩, ?_⟩, ?_⟩
  · intro u
    simpa [re_trace_realOuterSelf_gammaComm] using hsinr u
  · intro m
    simpa [trace_realOuterSelf_apDiagSelection] using hpow m
  · intro s
    dsimp only
    have hmul : realOuterSelf (pVec s) =
        Matrix.replicateCol Unit (pVec s) * Matrix.replicateRow Unit (pVec s) := by
      ext i j
      simp [realOuterSelf_apply, Matrix.mul_apply]
    rw [hmul]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_card_width (Matrix.replicateCol Unit (pVec s)))
  · unfold powerAllocSdpObjective powerAllocVecObjective
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact trace_realOuterSelf_gammaSensingDiag (pVec s) (effSensingVec aTx fBar zetaSq s)

/-- `(P3.1-SDR)` is a relaxation of `(P3.1-SDP)`: every feasible solution of `(P3.1-SDP)` is
feasible for `(P3.1-SDR)` with the same objective value (Section VI). -/
theorem p31Sdr_relaxes_p31Sdp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιU] [DecidableEq ιQ]
    (h : ιMt → ιU → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (gamma : ιU → ℝ) (sigmaSq : ιU → ℝ) (P : ιMt → ℝ)
    (PMat : ιU ⊕ ιQ → Matrix ιMt ιMt ℝ)
    (hfeas : IsFeasibleP31Sdp h fBar gamma sigmaSq P PMat) :
    IsFeasibleP31Sdr h fBar gamma sigmaSq P PMat :=
  hfeas.1

/-- Constructing beamforming vectors $\mathbf{f}_{ms} = \sqrt{p_{ms}} \bar{\mathbf{f}}_{ms}$ from
any feasible solution of `(P3.1a)` achieves the exact same sensing SNR as `(P3.1a)`. -/
theorem fixedBeamPowerAlloc_preserves_sensingSnr {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (aTx : ιMt → ιNt → ℂ) (fBar : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ) (p : ιMt → ιU ⊕ ιQ → ℝ)
    (hp0 : ∀ m s, 0 ≤ p m s) :
    sensingSnr aTx (fun m s ↦ (Real.sqrt (p m s) : ℂ) • fBar m s) zetaSq varsigSq =
      powerAllocObjective aTx fBar zetaSq p / ∑ mr : ιMr, varsigSq mr := by
  rw [sensingSnr_def]
  unfold powerAllocObjective effectiveSensingGain
  simp_rw [totalSensingGain_def, vecNormSq_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : ∀ s : ιU ⊕ ιQ,
      Complex.normSq (star (aTx m) ⬝ᵥ ((Real.sqrt (p m s) : ℂ) • fBar m s)) =
        p m s * Complex.normSq (star (aTx m) ⬝ᵥ fBar m s) := by
    intro s
    rw [dotProduct_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (hp0 m s)]
  simp_rw [hinner]
  calc ∑ mr : ιMr, zetaSq m mr * ∑ s : ιU ⊕ ιQ, p m s * Complex.normSq (star (aTx m) ⬝ᵥ fBar m s)
      = ∑ s : ιU ⊕ ιQ, p m s * (Complex.normSq (star (aTx m) ⬝ᵥ fBar m s) *
          ∑ mr : ιMr, zetaSq m mr) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun mr _ ↦ by ring

end ReformulationEquivalences

end

end Papers.arxiv_2301_11328
