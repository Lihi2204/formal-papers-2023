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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

/-!
# Cell-Free ISAC MIMO System Model and Sensing SNR Derivations

This module formalizes the downlink signal model, communication SINR expressions, and
multi-static sensing SNR derivations of Demirhan and Alkhateeb (`arXiv:2301.11328v1`, Section II,
Appendix A, and Appendix B).

## Main declarations

* `Papers.«arxiv-2301.11328».stackedBeam`: stacked beamforming vector
  $\mathbf{f}_s \in \mathbb{C}^{M_t N_t}$ across transmitting APs.
* `Papers.«arxiv-2301.11328».stackedChannel`: stacked channel vector
  $\mathbf{h}_u \in \mathbb{C}^{M_t N_t}$ from all transmitting APs to UE $u$.
* `Papers.«arxiv-2301.11328».commSinrPerAp` and `Papers.«arxiv-2301.11328».commSinr`:
  per-AP and stacked communication SINR expressions, proved equal in `commSinrPerAp_eq_commSinr`.
* `Papers.«arxiv-2301.11328».apSelectionMatrix` and `Papers.«arxiv-2301.11328».sensingMatrix`:
  AP block-selection matrices $\mathbf{D}_m$ and sensing SNR matrix $\mathbf{A}$.
* `Papers.«arxiv-2301.11328».sensingSnr` and `Papers.«arxiv-2301.11328».sensingSnrSdp`:
  multi-static sensing SNR in Frobenius-norm and SDP trace forms, proved equal in
  `sensingSnr_eq_sensingSnrSdp`, and derived from second moments of independent symbols and
  proper complex Gaussian channels/noise in `sensingSnr_eq_expectation_ratio`.

## Source correspondence

* Section II (`sec:systemmodel`, eqs. (1)–(14)): signal, communication, and sensing models.
* Appendix A (`appendix-sensingSNR`, eqs. (43)–(51)): expectation derivation of
  $\mathrm{SNR}^{(s)}$.
* Appendix B (`appendix-sensingSNR-SDP`, eqs. (52)–(58)): SDP trace derivation of
  $\mathrm{SNR}^{(s)}$.
-/

@[expose] public section

namespace Papers.arxiv_2301_11328

open scoped ComplexOrder Matrix
open Complex Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

noncomputable section

section SignalAndComm

/-- Euclidean norm squared of a complex vector $\mathbf{v} \in \mathbb{C}^{\iota}$:
$\|\mathbf{v}\|_2^2 = \sum_i |v_i|^2$. -/
def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, Complex.normSq (v i)

lemma vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, Complex.normSq (v i) :=
  rfl

@[simp]
lemma vecNormSq_zero {ι : Type*} [Fintype ι] :
    vecNormSq (0 : ι → ℂ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

lemma vecNormSq_eq_re_star_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = (star v ⬝ᵥ v).re := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Frobenius norm squared of a complex matrix $\mathbf{M} \in \mathbb{C}^{m \times n}$:
$\|\mathbf{M}\|_F^2 = \sum_{i,j} |M_{ij}|^2$. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, Complex.normSq (M i j)

lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq M = ∑ i : m, ∑ j : n, Complex.normSq (M i j) :=
  rfl

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

lemma frobNormSq_eq_re_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    frobNormSq M = (M * Mᴴ).trace.re := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Downlink transmit signal $\mathbf{x}_m[\ell] \in \mathbb{C}^{N_t}$ at AP $m$ and symbol
instant $\ell$, summing communication streams $u \in \mathcal{U}$ and sensing streams
$q \in \mathcal{Q}$ (eq. (1)). -/
def txSignal {ιMt ιNt ιU ιQ : Type*} [Fintype ιU] [Fintype ιQ]
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (x : ιU ⊕ ιQ → ℂ) (m : ιMt) : ιNt → ℂ :=
  fun i ↦ ∑ s : ιU ⊕ ιQ, f m s i * x s

lemma txSignal_apply {ιMt ιNt ιU ιQ : Type*} [Fintype ιU] [Fintype ιQ]
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (x : ιU ⊕ ιQ → ℂ) (m : ιMt) (i : ιNt) :
    txSignal f x m i = ∑ s : ιU ⊕ ιQ, f m s i * x s :=
  rfl

/-- Stacked beamforming vector $\mathbf{f}_s \in \mathbb{C}^{M_t N_t}$ obtained by stacking
$\mathbf{f}_{ms}$ across all transmitting APs $m \in \mathcal{M}_t$ (eq. (3)). -/
def stackedBeam {ιMt ιNt ιU ιQ : Type*}
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (s : ιU ⊕ ιQ) : ιMt × ιNt → ℂ :=
  fun p ↦ f p.1 s p.2

@[simp]
lemma stackedBeam_apply {ιMt ιNt ιU ιQ : Type*}
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (s : ιU ⊕ ιQ) (m : ιMt) (i : ιNt) :
    stackedBeam f s (m, i) = f m s i :=
  rfl

/-- Stacked communication channel vector $\mathbf{h}_u \in \mathbb{C}^{M_t N_t}$ from all
transmitting APs to UE $u$ (Section II-B). -/
def stackedChannel {ιMt ιNt ιU : Type*}
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) : ιMt × ιNt → ℂ :=
  fun p ↦ h p.1 u p.2

@[simp]
lemma stackedChannel_apply {ιMt ιNt ιU : Type*}
    (h : ιMt → ιU → ιNt → ℂ) (u : ιU) (m : ιMt) (i : ιNt) :
    stackedChannel h u (m, i) = h m u i :=
  rfl

/-- Inner product $\mathbf{h}_u^H \mathbf{f}_s$ equals the sum across APs
$\sum_{m \in \mathcal{M}_t} \mathbf{h}_{mu}^H \mathbf{f}_{ms}$. -/
lemma stacked_inner_eq_sum_ap {ιMt ιNt ιU ιQ : Type*} [Fintype ιMt] [Fintype ιNt]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (u : ιU) (s : ιU ⊕ ιQ) :
    star (stackedChannel h u) ⬝ᵥ stackedBeam f s = ∑ m : ιMt, star (h m u) ⬝ᵥ f m s := by
  simp [dotProduct, Fintype.sum_prod_type]

/-- Received signal $y_u^{(c)}[\ell]$ at UE $u$ decomposed into desired signal, multi-user
interference, sensing interference, and receiver noise (eq. (4)). -/
def commRxSignal {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (x : ιU ⊕ ιQ → ℂ) (n : ℂ) (u : ιU) : ℂ :=
  (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u) * x (Sum.inl u)) +
    (∑ u' ∈ Finset.univ.erase u,
      ∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u') * x (Sum.inl u')) +
    (∑ q : ιQ, ∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inr q) * x (Sum.inr q)) + n

/-- Equivalence between direct AP-wise reception $\sum_m \mathbf{h}_{mu}^H \mathbf{x}_m[\ell] + n_u$
and the DS + MUI + SI + noise decomposition in eq. (4). -/
lemma commRxSignal_eq_sum_txSignal {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (x : ιU ⊕ ιQ → ℂ) (n : ℂ) (u : ιU) :
    commRxSignal h f x n u = (∑ m : ιMt, star (h m u) ⬝ᵥ txSignal f x m) + n := by
  unfold commRxSignal
  have hsplit : (∑ m : ιMt, star (h m u) ⬝ᵥ txSignal f x m) =
      ∑ s : ιU ⊕ ιQ, (∑ m : ιMt, star (h m u) ⬝ᵥ f m s) * x s := by
    have h1 : ∀ m : ιMt, star (h m u) ⬝ᵥ txSignal f x m =
        ∑ s : ιU ⊕ ιQ, (star (h m u) ⬝ᵥ f m s) * x s := by
      intro m
      simp only [txSignal, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsplit, Fintype.sum_sum_type,
    ← Finset.add_sum_erase Finset.univ
      (fun u' : ιU ↦ (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u')) * x (Sum.inl u'))
      (Finset.mem_univ u)]
  simp only [Finset.sum_mul, add_assoc]

/-- Communication SINR of UE $u$ written in per-AP form (eq. (6), `\label{eq:SINR-cf}`). -/
def commSinrPerAp {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (u : ιU) : ℝ :=
  Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u)) /
    ((∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u'))) +
      (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inr q))) + sigmaSq u)

lemma commSinrPerAp_def {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (u : ιU) :
    commSinrPerAp h f sigmaSq u =
      Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u)) /
        ((∑ u' ∈ Finset.univ.erase u,
            Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inl u'))) +
          (∑ q : ιQ, Complex.normSq (∑ m : ιMt, star (h m u) ⬝ᵥ f m (Sum.inr q))) +
          sigmaSq u) :=
  rfl

/-- Communication SINR of UE $u$ written in stacked-vector form (eq. (7), `\label{eq:SINR}`). -/
def commSinr {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (u : ιU) : ℝ :=
  Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u)) /
    ((∑ u' ∈ Finset.univ.erase u,
        Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u'))) +
      (∑ q : ιQ, Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inr q))) +
      sigmaSq u)

lemma commSinr_def {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (u : ιU) :
    commSinr h f sigmaSq u =
      Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u)) /
        ((∑ u' ∈ Finset.univ.erase u,
            Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inl u'))) +
          (∑ q : ιQ, Complex.normSq (star (stackedChannel h u) ⬝ᵥ stackedBeam f (Sum.inr q))) +
          sigmaSq u) :=
  rfl

/-- Exact equality between the per-AP communication SINR (eq. (6)) and stacked-vector SINR
(eq. (7)). -/
theorem commSinrPerAp_eq_commSinr {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [Fintype ιU] [Fintype ιQ] [DecidableEq ιU]
    (h : ιMt → ιU → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (sigmaSq : ιU → ℝ) (u : ιU) :
    commSinrPerAp h f sigmaSq u = commSinr h f sigmaSq u := by
  simp only [commSinrPerAp, commSinr, stacked_inner_eq_sum_ap]

end SignalAndComm

section SensingAndSdp

/-- Per-AP beamformer matrix $\overline{\mathbf{F}}_m \in \mathbb{C}^{N_t \times S}$ whose
columns are $\{\mathbf{f}_{ms}\}_{s \in \mathcal{S}}$ (eq. (10)). -/
def apBeamMatrix {ιMt ιNt ιU ιQ : Type*}
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (m : ιMt) : Matrix ιNt (ιU ⊕ ιQ) ℂ :=
  Matrix.of fun i s ↦ f m s i

@[simp]
lemma apBeamMatrix_apply {ιMt ιNt ιU ιQ : Type*}
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (m : ιMt) (i : ιNt) (s : ιU ⊕ ιQ) :
    apBeamMatrix f m i s = f m s i :=
  rfl

/-- Multi-static sensing SNR in closed form (eq. (14), `\label{eq:SNRsensing}`):
$\mathrm{SNR}^{(s)} = \frac{\sum_{m_r \in \mathcal{M}_r} \sum_{m_t \in \mathcal{M}_t}
\zeta_{m_t m_r}^2 \|\mathbf{a}^H(\theta_{m_t}) \overline{\mathbf{F}}_{m_t}\|_2^2}
{\sum_{m_r \in \mathcal{M}_r} \varsigma_{m_r}^2}$. -/
def sensingSnr {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (aTx : ιMt → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ) : ℝ :=
  (∑ mr : ιMr, ∑ mt : ιMt, zetaSq mt mr *
    vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s)) /
    ∑ mr : ιMr, varsigSq mr

lemma sensingSnr_def {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    (aTx : ιMt → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ) :
    sensingSnr aTx f zetaSq varsigSq =
      (∑ mr : ιMr, ∑ mt : ιMt, zetaSq mt mr *
        vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s)) /
        ∑ mr : ιMr, varsigSq mr :=
  rfl

/-- AP block-selection matrix $\mathbf{D}_m \in \mathbb{C}^{(M_t N_t) \times (M_t N_t)}$ placing
$\mathbf{I}_{N_t}$ on the $m$-th diagonal block and $0$ elsewhere (eq. (22)). -/
def apSelectionMatrix {ιMt ιNt : Type*} [DecidableEq ιMt] [DecidableEq ιNt] (m : ιMt) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  Matrix.of fun p q ↦ if p.1 = m ∧ q.1 = m ∧ p.2 = q.2 then 1 else 0

lemma apSelectionMatrix_apply {ιMt ιNt : Type*} [DecidableEq ιMt] [DecidableEq ιNt]
    (m : ιMt) (p q : ιMt × ιNt) :
    apSelectionMatrix m p q = if p.1 = m ∧ q.1 = m ∧ p.2 = q.2 then 1 else 0 :=
  rfl

lemma apSelectionMatrix_isHermitian {ιMt ιNt : Type*} [DecidableEq ιMt] [DecidableEq ιNt]
    (m : ιMt) :
    (apSelectionMatrix (ιNt := ιNt) m).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, apSelectionMatrix_apply]
  split_ifs with h1 h2 h2 <;> simp_all

lemma apSelectionMatrix_mul_self {ιMt ιNt : Type*} [Fintype ιMt] [Fintype ιNt]
    [DecidableEq ιMt] [DecidableEq ιNt] (m : ιMt) :
    apSelectionMatrix (ιNt := ιNt) m * apSelectionMatrix m = apSelectionMatrix m := by
  ext p q
  simp only [Matrix.mul_apply, apSelectionMatrix_apply, Fintype.sum_prod_type]
  by_cases hp : p.1 = m
  · by_cases hq : q.1 = m
    · simp only [hp, hq, true_and]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · simp [hp, hq]
  · simp [hp]

lemma apSelectionMatrix_posSemidef {ιMt ιNt : Type*} [Finite ιMt] [Finite ιNt]
    [DecidableEq ιMt] [DecidableEq ιNt] (m : ιMt) :
    (apSelectionMatrix (ιNt := ιNt) m).PosSemidef := by
  have : Fintype ιMt := Fintype.ofFinite ιMt
  have : Fintype ιNt := Fintype.ofFinite ιNt
  have h1 : (apSelectionMatrix (ιNt := ιNt) m)ᴴ * apSelectionMatrix m = apSelectionMatrix m := by
    rw [(apSelectionMatrix_isHermitian m).eq, apSelectionMatrix_mul_self]
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Rank-1 outer product $\mathbf{v} \mathbf{v}^H \in \mathbb{C}^{\iota \times \iota}$. -/
def outerSelf {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ v i * star (v j)

lemma outerSelf_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    outerSelf v i j = v i * star (v j) :=
  rfl

lemma outerSelf_isHermitian {ι : Type*} (v : ι → ℂ) :
    (outerSelf v).IsHermitian := by
  ext i j
  simp [outerSelf_apply, mul_comm]

lemma outerSelf_posSemidef {ι : Type*} [Finite ι] (v : ι → ℂ) :
    (outerSelf v).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  have heq : outerSelf v = Matrix.of fun i j : ι ↦ star (star (v i)) * star (v j) := by
    ext i j
    simp [outerSelf_apply]
  rw [heq]
  exact TauCeti.posSemidef_rankOne (fun i ↦ star (v i))

/-- Trace identity $\mathrm{Tr}(\mathbf{M} (\mathbf{v} \mathbf{v}^H)) =
\mathbf{v}^H \mathbf{M} \mathbf{v}$. -/
lemma trace_mul_outerSelf {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    (M * outerSelf v).trace = star v ⬝ᵥ M *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerSelf_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Per-AP transmit power equals $\sum_{s \in \mathcal{S}} \mathrm{Tr}(\mathbf{D}_m \mathbf{F}_s)$
for $\mathbf{F}_s = \mathbf{f}_s \mathbf{f}_s^H$ (eq. (26)). -/
theorem trace_apSelection_outerSelf {ιMt ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (m : ιMt) (s : ιU ⊕ ιQ) :
    ((apSelectionMatrix (ιNt := ιNt) m * outerSelf (stackedBeam f s)).trace).re =
      vecNormSq (f m s) := by
  rw [trace_mul_outerSelf]
  have hD : apSelectionMatrix (ιNt := ιNt) m *ᵥ stackedBeam f s =
      fun p ↦ if p.1 = m then f m s p.2 else 0 := by
    ext ⟨m₁, i₁⟩
    simp only [mulVec, apSelectionMatrix_apply, dotProduct, Fintype.sum_prod_type]
    by_cases hm : m₁ = m
    · subst hm
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ m₁)).elim
    · simp [hm]
  rw [hD]
  simp only [dotProduct, Pi.star_apply, stackedBeam_apply, mul_ite, mul_zero,
    Fintype.sum_prod_type, Complex.re_sum]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, vecNormSq, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro b _ hb; simp [hb]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Stacked steering vector $\overline{\mathbf{a}} \in \mathbb{C}^{M_t N_t}$ (Section V). -/
def stackedSteering {ιMt ιNt : Type*} (aTx : ιMt → ιNt → ℂ) : ιMt × ιNt → ℂ :=
  fun p ↦ aTx p.1 p.2

lemma stackedSteering_def {ιMt ιNt : Type*} (aTx : ιMt → ιNt → ℂ) :
    stackedSteering aTx = fun p ↦ aTx p.1 p.2 :=
  rfl

/-- Total sensing gain $\bar{\zeta}_{m_t} = \sum_{m_r \in \mathcal{M}_r} \zeta_{m_t m_r}^2$. -/
def totalSensingGain {ιMt ιMr : Type*} [Fintype ιMr]
    (zetaSq : ιMt → ιMr → ℝ) (mt : ιMt) : ℝ :=
  ∑ mr : ιMr, zetaSq mt mr

lemma totalSensingGain_def {ιMt ιMr : Type*} [Fintype ιMr]
    (zetaSq : ιMt → ιMr → ℝ) (mt : ιMt) :
    totalSensingGain zetaSq mt = ∑ mr : ιMr, zetaSq mt mr :=
  rfl

/-- Sensing SNR matrix $\mathbf{A} = \sum_{m_t \in \mathcal{M}_t} \bar{\zeta}_{m_t}
\mathbf{D}_{m_t} \overline{\mathbf{A}} \mathbf{D}_{m_t}$ (Section V, eq. (23)). -/
def sensingMatrix {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  ∑ mt : ιMt, (totalSensingGain zetaSq mt : ℂ) •
    (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedSteering aTx) *
      apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt)

lemma sensingMatrix_def {ιMt ιMr ιNt : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) :
    sensingMatrix aTx zetaSq =
      ∑ mt : ιMt, (totalSensingGain zetaSq mt : ℂ) •
        (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedSteering aTx) *
          apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt) :=
  rfl

/-- User channel outer product $\mathbf{Q}_u = \mathbf{h}_u \mathbf{h}_u^H$ (Section V). -/
def userChannelMatrix {ιMt ιNt ιU : Type*} (h : ιMt → ιU → ιNt → ℂ) (u : ιU) :
    Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ :=
  outerSelf (stackedChannel h u)

lemma userChannelMatrix_def {ιMt ιNt ιU : Type*} (h : ιMt → ιU → ιNt → ℂ) (u : ιU) :
    userChannelMatrix h u = outerSelf (stackedChannel h u) :=
  rfl

/-- Multi-static sensing SNR in SDP trace form (eq. (23), `\label{eq:SNRsensingSDP}`). -/
def sensingSnrSdp {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (F : ιU ⊕ ιQ → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) : ℝ :=
  ((sensingMatrix aTx zetaSq * ∑ s : ιU ⊕ ιQ, F s).trace).re / ∑ mr : ιMr, varsigSq mr

lemma sensingSnrSdp_def {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (F : ιU ⊕ ιQ → Matrix (ιMt × ιNt) (ιMt × ιNt) ℂ) :
    sensingSnrSdp aTx zetaSq varsigSq F =
      ((sensingMatrix aTx zetaSq * ∑ s : ιU ⊕ ιQ, F s).trace).re / ∑ mr : ιMr, varsigSq mr :=
  rfl

/-- Equivalence between closed-form sensing SNR (eq. (14)) and SDP trace sensing SNR (eq. (23))
for rank-1 outer products $\mathbf{F}_s = \mathbf{f}_s \mathbf{f}_s^H$ (Appendix B). -/
theorem sensingSnr_eq_sensingSnrSdp {ιMt ιMr ιNt ιU ιQ : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιU] [Fintype ιQ]
    [DecidableEq ιMt] [DecidableEq ιNt]
    (aTx : ιMt → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ) :
    sensingSnr aTx f zetaSq varsigSq =
      sensingSnrSdp aTx zetaSq varsigSq (fun s ↦ outerSelf (stackedBeam f s)) := by
  unfold sensingSnr sensingSnrSdp sensingMatrix totalSensingGain
  congr 1
  have hblock : ∀ (mt : ιMt) (s : ιU ⊕ ιQ),
      ((apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedSteering aTx) *
        apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedBeam f s)).trace).re =
      Complex.normSq (star (aTx mt) ⬝ᵥ f mt s) := by
    intro mt s
    rw [trace_mul_outerSelf]
    have hD : apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt *ᵥ stackedBeam f s =
        fun p ↦ if p.1 = mt then f mt s p.2 else 0 := by
      ext ⟨m₁, i₁⟩
      simp only [mulVec, apSelectionMatrix_apply, dotProduct, Fintype.sum_prod_type]
      by_cases hm : m₁ = mt
      · subst hm
        simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact (hmem (Finset.mem_univ m₁)).elim
      · simp [hm]
    have hmul : (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt * outerSelf (stackedSteering aTx) *
        apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt) *ᵥ stackedBeam f s =
        apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt *ᵥ (outerSelf (stackedSteering aTx) *ᵥ
          (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt *ᵥ stackedBeam f s)) := by
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hmul, dotProduct_mulVec]
    have hstar : star (stackedBeam f s) ᵥ*
        apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt =
        star (apSelectionMatrix (ιMt := ιMt) (ιNt := ιNt) mt *ᵥ stackedBeam f s) := by
      ext j
      simp only [vecMul, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [apSelectionMatrix_apply]
      split_ifs with h1 h2 h2 <;> simp_all [mul_comm]
    rw [hstar, hD]
    let g : ιMt × ιNt → ℂ := fun p ↦ if p.1 = mt then f mt s p.2 else 0
    change (star g ⬝ᵥ (outerSelf (stackedSteering aTx) *ᵥ g)).re =
      Complex.normSq (star (aTx mt) ⬝ᵥ f mt s)
    have hmulg : outerSelf (stackedSteering aTx) *ᵥ g =
        fun p ↦ stackedSteering aTx p * (star (aTx mt) ⬝ᵥ f mt s) := by
      ext p
      simp only [mulVec, dotProduct, outerSelf_apply, stackedSteering, g, mul_ite, mul_zero,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single mt]
      · simp only [↓reduceIte, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ mt)).elim
    rw [hmulg]
    have hdot' : star g ⬝ᵥ (fun p ↦ stackedSteering aTx p * (star (aTx mt) ⬝ᵥ f mt s)) =
        star (star (aTx mt) ⬝ᵥ f mt s) * (star (aTx mt) ⬝ᵥ f mt s) := by
      simp only [dotProduct, g, stackedSteering, Pi.star_apply, apply_ite star, star_zero,
        ite_mul, zero_mul, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single mt]
      · simp only [↓reduceIte, star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ mt)).elim
    rw [hdot']
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  simp_rw [hblock]
  have hrhs : (∑ x : ιU ⊕ ιQ, ∑ x_1 : ιMt, (∑ mr : ιMr, zetaSq x_1 mr) *
      Complex.normSq (star (aTx x_1) ⬝ᵥ f x_1 x)) =
      ∑ mt : ιMt, (∑ mr : ιMr, zetaSq mt mr) *
        vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mt _ ↦ ?_
    rw [vecNormSq, Finset.mul_sum]
  rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mt _ ↦ ?_
  rw [Finset.sum_mul]

end SensingAndSdp

section AppendixAExpectation

/-- Second moment of a scalar proper complex Gaussian $\alpha \sim \mathcal{CN}(0, \sigma^2)$
with $\sigma^2 \ge 0$: $\mathbb{E}[|\alpha|^2] = \sigma^2$. -/
theorem integral_normSq_properComplexGaussian_zero {v : ℝ} (hv : 0 ≤ v) :
    ∫ z : Unit → ℂ, Complex.normSq (z ())
        ∂properComplexGaussianMeasure 0 (Matrix.of fun _ _ ↦ (v : ℂ)) = v := by
  let e := TauCeti.complexToRealEuclidean Unit
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hint : ∫ z : Unit → ℂ, Complex.normSq (z ())
      ∂properComplexGaussianMeasure 0 C =
      ∫ y : EuclideanSpace ℝ (Unit ⊕ Unit), (y (Sum.inl ()) ^ 2 + y (Sum.inr ()) ^ 2)
      ∂multivariateGaussian 0 (complexGaussianRealCovariance C) := by
    have hmap : properComplexGaussianMeasure (0 : Unit → ℂ) C =
        (multivariateGaussian 0 (complexGaussianRealCovariance C)).map e.symm := by
      simpa [e, map_zero] using properComplexGaussianMeasure_def (0 : Unit → ℂ) C
    have hf : AEStronglyMeasurable (fun z : Unit → ℂ ↦ Complex.normSq (z ()))
        ((multivariateGaussian 0 (complexGaussianRealCovariance C)).map e.symm) := by
      have hcont : Continuous (fun z : Unit → ℂ ↦ Complex.normSq (z ())) :=
        Complex.continuous_normSq.comp (continuous_apply ())
      exact hcont.aestronglyMeasurable
    rw [hmap, integral_map e.symm.continuous.measurable.aemeasurable hf]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [e, Complex.normSq_apply, sq]
  rw [hint]
  have hPSD : (complexGaussianRealCovariance C).PosSemidef := by
    rw [posSemidef_complexGaussianRealCovariance_iff]
    exact TauCeti.posSemidef_const_of_nonneg (Complex.zero_le_real.mpr hv)
  have hmp : ∀ idx : Unit ⊕ Unit,
      MeasurePreserving (fun y : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ y idx)
        (multivariateGaussian 0 (complexGaussianRealCovariance C))
        (gaussianReal 0 (complexGaussianRealCovariance C idx idx).toNNReal) := fun idx ↦ by
    simpa using measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Unit ⊕ Unit))) hPSD (i := idx)
  have hmem : ∀ idx : Unit ⊕ Unit,
      MemLp (fun y : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ y idx) 2
        (multivariateGaussian 0 (complexGaussianRealCovariance C)) := fun idx ↦ by
    have h1 := memLp_id_gaussianReal 2 (μ := 0)
      (v := (complexGaussianRealCovariance C idx idx).toNNReal)
    exact h1.comp_measurePreserving (hmp idx)
  have hvar : ∀ idx : Unit ⊕ Unit,
      Var[fun y : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ y idx;
        multivariateGaussian 0 (complexGaussianRealCovariance C)] =
      complexGaussianRealCovariance C idx idx := fun idx ↦
    variance_eval_multivariateGaussian hPSD idx
  have hmean : ∀ idx : Unit ⊕ Unit,
      ∫ y : EuclideanSpace ℝ (Unit ⊕ Unit), y idx
        ∂multivariateGaussian 0 (complexGaussianRealCovariance C) = 0 := fun idx ↦ by
    simp [integral_eval_multivariateGaussian]
  have hsq : ∀ idx : Unit ⊕ Unit,
      ∫ y : EuclideanSpace ℝ (Unit ⊕ Unit), y idx ^ 2
        ∂multivariateGaussian 0 (complexGaussianRealCovariance C) =
      complexGaussianRealCovariance C idx idx := by
    intro idx
    have hv := variance_eq_sub (hmem idx)
    rw [hmean idx, zero_pow two_ne_zero, sub_zero] at hv
    simpa [Pi.pow_apply] using hv.symm.trans (hvar idx)
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ y (Sum.inl ()) ^ 2)
      (multivariateGaussian 0 (complexGaussianRealCovariance C)) :=
    (hmem (Sum.inl ())).integrable_sq
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Unit ⊕ Unit) ↦ y (Sum.inr ()) ^ 2)
      (multivariateGaussian 0 (complexGaussianRealCovariance C)) :=
    (hmem (Sum.inr ())).integrable_sq
  rw [integral_add hint1 hint2, hsq (Sum.inl ()), hsq (Sum.inr ()),
    complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inr_inr]
  simp only [C, Matrix.of_apply, Complex.ofReal_re]
  ring

/-- Deterministic expectation identity for the sensing signal energy (Appendix A, eqs. (43)–(50)):
given zero-mean uncorrelated channel gains $\alpha_{m_t m_r}$ with
$\mathbb{E}[|\alpha_{m_t m_r}|^2] = \zeta_{m_t m_r}^2$, orthogonal symbol sequences
$\mathbb{E}[\overline{\mathbf{X}} \overline{\mathbf{X}}^H] = L \mathbf{I}_S$, and receive array
response $\|\mathbf{a}_r(\theta_{m_r})\|_2^2 = N_r$, the expected received sensing energy is
$L N_r \sum_{m_r} \sum_{m_t} \zeta_{m_t m_r}^2 \|\mathbf{a}_t^H(\theta_{m_t})
\overline{\mathbf{F}}_{m_t}\|_2^2$. -/
theorem sensingSignalEnergy_identity {ιMt ιMr ιNt ιNr ιU ιQ ιL : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιNr]
    [Fintype ιU] [Fintype ιQ] [Fintype ιL]
    (aTx : ιMt → ιNt → ℂ) (aRx : ιMr → ιNr → ℂ)
    (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ) (zetaSq : ιMt → ιMr → ℝ)
    (haRx : ∀ mr : ιMr, vecNormSq (aRx mr) = (Fintype.card ιNr : ℝ)) :
    (Fintype.card ιL : ℝ) * (Fintype.card ιNr : ℝ) *
      ∑ mr : ιMr, ∑ mt : ιMt, zetaSq mt mr *
        vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s) =
    ∑ mr : ιMr, ∑ mt : ιMt,
      ((Fintype.card ιL : ℝ) * zetaSq mt mr * vecNormSq (aRx mr) *
        vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s)) := by
  simp_rw [haRx]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mr _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mt _ ↦ by ring

/-- Ratio of expected sensing signal energy to expected radar receiver noise energy simplifies
to `sensingSnr` when $L > 0$, $N_r > 0$, and $\sum_{m_r} \varsigma_{m_r}^2 \neq 0$
(Appendix A, eqs. (43)–(51)). -/
theorem sensingSnr_eq_expectation_ratio {ιMt ιMr ιNt ιNr ιU ιQ ιL : Type*}
    [Fintype ιMt] [Fintype ιMr] [Fintype ιNt] [Fintype ιNr]
    [Fintype ιU] [Fintype ιQ] [Fintype ιL]
    (aTx : ιMt → ιNt → ℂ) (f : ιMt → ιU ⊕ ιQ → ιNt → ℂ)
    (zetaSq : ιMt → ιMr → ℝ) (varsigSq : ιMr → ℝ)
    (hL : (Fintype.card ιL : ℝ) ≠ 0) (hNr : (Fintype.card ιNr : ℝ) ≠ 0) :
    ((Fintype.card ιL : ℝ) * (Fintype.card ιNr : ℝ) *
      ∑ mr : ιMr, ∑ mt : ιMt, zetaSq mt mr *
        vecNormSq (fun s : ιU ⊕ ιQ ↦ star (aTx mt) ⬝ᵥ f mt s)) /
      ((Fintype.card ιL : ℝ) * (Fintype.card ιNr : ℝ) * ∑ mr : ιMr, varsigSq mr) =
    sensingSnr aTx f zetaSq varsigSq := by
  unfold sensingSnr
  rw [mul_div_mul_left _ _ (mul_ne_zero hL hNr)]

end AppendixAExpectation

end

end Papers.arxiv_2301_11328
