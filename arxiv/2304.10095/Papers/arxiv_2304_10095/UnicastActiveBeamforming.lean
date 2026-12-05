module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2304_10095.SystemModel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
/-!
# Active Beamforming Optimization for the Unicasting Signal Model

Formalizes Section IV and Section IV.A (`\textbf{P4}`, `\textbf{P5}`, `\textbf{P5.1}`) and the
epigraph equivalence to `\textbf{P.A}` in Appendix A of `arXiv:2304.10095v1` under standard Lean
axioms: unicasting power minimization, block-diagonal SDR lifting, exact trace reformulations,
first-order Taylor SCA lower bounds, convexity of `\textbf{P5.1}`, block-diagonal pinching
invariance, and epigraph equivalence.

## Main declarations

* `Papers.arxiv_2304_10095.unicastTotalPower`, `Papers.arxiv_2304_10095.IsUnicastQoSFeasible`,
  `Papers.arxiv_2304_10095.IsUnicastFeasible`
* `Papers.arxiv_2304_10095.pinchBlockDiag`, `Papers.arxiv_2304_10095.unicastLift`,
  `Papers.arxiv_2304_10095.blockEmbedVec`
* `Papers.arxiv_2304_10095.IsUnicastP51Feasible`, `Papers.arxiv_2304_10095.IsUnicastP51Optimal`,
  `Papers.arxiv_2304_10095.IsAppendixPAFeasible`
* `Papers.arxiv_2304_10095.convex_isUnicastP51Feasible`,
  `Papers.arxiv_2304_10095.exists_appendixPA_iff_p51`,
  `Papers.arxiv_2304_10095.isUnicastQoSFeasible_of_isUnicastP51Feasible_unicastLift`

## Source correspondence

* Section IV & IV.A, `arxiv.tex` lines 538–606
  (`arXiv:2304.10095v1`): `\textbf{P4}`, `\textbf{P5}`, Eqs. (28)–(32)
  (–), and `\textbf{P5.1}`.
* Appendix A, `arxiv.tex` lines 881–900: `\textbf{P.A}` epigraph form.

## Formalization Notes

* Line 574: `unicastD` subtracts the block-embedded outer product `vecOuter (dpVec hPk k)` rather
  than the $N \times N$ matrix $\bm{h}_{p,k}\bm{h}_{p,k}^H$.
* Lines 895, 897: constraints `A.3` and `A.4` at $u = 3$ require the reversed upper-bound direction
  $\mathrm{Tr}(\bm{B}_{3,k}\bm{W}) \le b_{3,k}$ and $\mathrm{Tr}(\overline{\bm{B}}_{3,q,k}\bm{W})
  \le \overline{b}_{3,q,k}$ (`IsAppendixPAFeasible`, `exists_appendixPA_iff_p51`).
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix

local notation:max "ES(" n ")" => EuclideanSpace ℂ (Fin n)
local notation:max "Mat(" m "," n ")" => Matrix (Fin m) (Fin n) ℂ
local notation:max "MatNK(" N "," K ")" => Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ

section UnicastDefs

variable {K M N Q : ℕ}

/-- Total BS transmit power $\sum_{k=1}^K \lVert w_k\rVert^2$ in the unicasting signal model. -/
noncomputable def unicastTotalPower (w : Fin K → ES(N)) : ℝ := ∑ k : Fin K, ‖w k‖ ^ 2

theorem unicastTotalPower_def (w : Fin K → ES(N)) :
    unicastTotalPower w = ∑ k, ‖w k‖ ^ 2 := by rfl

/-- Total BS transmit power in the unicasting signal model is nonnegative. -/
theorem unicastTotalPower_nonneg (w : Fin K → ES(N)) : 0 ≤ unicastTotalPower w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

section QoSDefs

variable (L : ℕ) (μ : Fin K → ℝ) (hPk : Fin K → ES(N)) (gPk : Fin K → ES(M))
  (hSq : Fin Q → ES(N)) (gSq : Fin Q → ES(M)) (F : Mat(M,N)) (σPkSq : Fin K → ℝ)
  (σSqSq : Fin Q → ℝ) (rMin γMin : ℝ)

/-- Unicasting QoS feasibility (`C13`–`C15`) for active beamformers $w$ given passive $v_r, v_t$. -/
def IsUnicastQoSFeasible (vR vT : ES(M)) (w : Fin K → ES(N)) : Prop :=
  (∀ k, rMin ≤ unicastPrimaryRate (hPk k) (gPk k) F vR w (σPkSq k) k) ∧
    (∀ q k, rMin ≤ unicastSecondaryDecodeRate μ (hSq q) (gSq q) F vT w (σSqSq q) k) ∧
    (∀ q, γMin ≤ unicastSecondarySinr L μ (hSq q) (gSq q) F vT w (σSqSq q))

@[simp, grind =] theorem isUnicastQoSFeasible_iff (vR vT : ES(M)) (w : Fin K → ES(N)) :
    IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT w ↔
      (∀ k, rMin ≤ unicastPrimaryRate (hPk k) (gPk k) F vR w (σPkSq k) k) ∧
      (∀ q k, rMin ≤ unicastSecondaryDecodeRate μ (hSq q) (gSq q) F vT w (σSqSq q) k) ∧
      (∀ q, γMin ≤ unicastSecondarySinr L μ (hSq q) (gSq q) F vT w (σSqSq q)) := Iff.rfl

/-- Joint active and coupled STAR-RIS passive feasibility for problem `P4`. -/
def IsUnicastFeasible (βR βT θR θT : Fin M → ℝ) (w : Fin K → ES(N)) : Prop :=
  IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
    (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧ IsStarRisFeasible βR βT θR θT

@[simp, grind =] theorem isUnicastFeasible_iff (βR βT θR θT : Fin M → ℝ) (w : Fin K → ES(N)) :
    IsUnicastFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin βR βT θR θT w ↔
      IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧ IsStarRisFeasible βR βT θR θT :=
  Iff.rfl

end QoSDefs

/-- Every $N \times N$ diagonal sub-block of a positive semidefinite matrix is positive
semidefinite. -/
theorem posSemidef_blockDiag {W : MatNK(N,K)} (hW : W.PosSemidef) (k : Fin K) :
    (Matrix.blockDiag W k).PosSemidef := hW.submatrix fun r ↦ (r, k)

/-- Block-diagonal pinching projection replacing off-diagonal blocks of $W$ by zero. -/
def pinchBlockDiag (W : MatNK(N,K)) : MatNK(N,K) := Matrix.blockDiagonal (Matrix.blockDiag W)

theorem pinchBlockDiag_def (W : MatNK(N,K)) :
    pinchBlockDiag W = Matrix.blockDiagonal (Matrix.blockDiag W) := by rfl

@[simp, grind =] theorem blockDiag_pinchBlockDiag (W : MatNK(N,K)) (k : Fin K) :
    Matrix.blockDiag (pinchBlockDiag W) k = Matrix.blockDiag W k :=
  congr_fun (Matrix.blockDiag_blockDiagonal _) k

@[simp, grind =] theorem pinchBlockDiag_blockDiagonal (M : Fin K → Mat(N,N)) :
    pinchBlockDiag (Matrix.blockDiagonal M) = Matrix.blockDiagonal M := by
  rw [pinchBlockDiag_def, Matrix.blockDiag_blockDiagonal]

@[simp, grind =] theorem pinchBlockDiag_idem (W : MatNK(N,K)) :
    pinchBlockDiag (pinchBlockDiag W) = pinchBlockDiag W := pinchBlockDiag_blockDiagonal _

@[simp, grind =] theorem trace_pinchBlockDiag (W : MatNK(N,K)) :
    (pinchBlockDiag W).trace = W.trace := by
  rw [pinchBlockDiag_def, Matrix.trace_blockDiagonal, Matrix.trace]
  rw [Fintype.sum_prod_type_right]; rfl

/-- Action of a block-diagonal matrix on a product-indexed vector acts blockwise on each index
$k$. -/
theorem blockDiagonal_mulVec_apply (M : Fin K → Mat(N,N)) (x : Fin N × Fin K → ℂ) (k : Fin K)
    (r : Fin N) : (Matrix.blockDiagonal M *ᵥ x) (r, k) = (M k *ᵥ fun s ↦ x (s, k)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk']) (by simp)]; simp

/-- A block-diagonal matrix whose diagonal blocks are positive semidefinite is itself positive
semidefinite. -/
theorem posSemidef_blockDiagonal {M : Fin K → Mat(N,N)} (hM : ∀ k, (M k).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]; congr 1; ext k r s
    exact congr_fun (congr_fun (hM k).isHermitian.eq r) s) fun x ↦ ?_
  rw [show star x ⬝ᵥ (Matrix.blockDiagonal M *ᵥ x) = ∑ k, star (fun r ↦ x (r, k)) ⬝ᵥ
      (M k *ᵥ fun r ↦ x (r, k)) by
    simp only [dotProduct, Fintype.sum_prod_type_right, Pi.star_apply,
      blockDiagonal_mulVec_apply]]
  exact Finset.sum_nonneg fun k _ ↦ (hM k).dotProduct_mulVec_nonneg _

/-- Pinching a positive semidefinite matrix to its block diagonal preserves positive
semidefiniteness. -/
theorem posSemidef_pinchBlockDiag {W : MatNK(N,K)} (hW : W.PosSemidef) :
    (pinchBlockDiag W).PosSemidef := posSemidef_blockDiagonal fun k ↦ posSemidef_blockDiag hW k

/-- Trace of the product of a block-diagonal matrix with $W$ equals the sum of the blockwise
trace products. -/
theorem trace_blockDiagonal_mul_eq_sum_blockDiag (M : Fin K → Mat(N,N)) (W : MatNK(N,K)) :
    (Matrix.blockDiagonal M * W).trace = ∑ k, (M k * Matrix.blockDiag W k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type_right,
    Matrix.blockDiagonal_apply, Matrix.blockDiag_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk']) (by simp)]; simp

/-- Trace product with any block-diagonal matrix is invariant under `pinchBlockDiag`. -/
theorem trace_blockDiagonal_mul_pinchBlockDiag (M : Fin K → Mat(N,N)) (W : MatNK(N,K)) :
    (Matrix.blockDiagonal M * pinchBlockDiag W).trace = (Matrix.blockDiagonal M * W).trace := by
  rw [trace_blockDiagonal_mul_eq_sum_blockDiag, trace_blockDiagonal_mul_eq_sum_blockDiag]; simp

/-- Trace product with any matrix fixed by `pinchBlockDiag` is invariant under pinching $W$. -/
theorem trace_mul_pinchBlockDiag {A : MatNK(N,K)} (hA : pinchBlockDiag A = A)
    (W : MatNK(N,K)) : (A * pinchBlockDiag W).trace = (A * W).trace := by
  rw [← hA, pinchBlockDiag_def, trace_blockDiagonal_mul_pinchBlockDiag]

/-- Block-diagonal SDR lift $\mathrm{BlDiag}(\{w_k w_k^H\}_{k=1}^K)$ of $K$ active beamformers. -/
def unicastLift (w : Fin K → ES(N)) : MatNK(N,K) :=
  Matrix.blockDiagonal fun k ↦ vecOuter (w k).ofLp

theorem unicastLift_def (w : Fin K → ES(N)) :
    unicastLift w = Matrix.blockDiagonal fun k ↦ vecOuter (w k).ofLp := by rfl

@[simp, grind =] theorem blockDiag_unicastLift (w : Fin K → ES(N)) (k : Fin K) :
    Matrix.blockDiag (unicastLift w) k = vecOuter (w k).ofLp :=
  congr_fun (Matrix.blockDiag_blockDiagonal _) k

@[simp, grind =] theorem pinchBlockDiag_unicastLift (w : Fin K → ES(N)) :
    pinchBlockDiag (unicastLift w) = unicastLift w := pinchBlockDiag_blockDiagonal _

/-- Every block-diagonal SDR lift `unicastLift w` is positive semidefinite. -/
theorem posSemidef_unicastLift (w : Fin K → ES(N)) : (unicastLift w).PosSemidef :=
  posSemidef_blockDiagonal fun k ↦ posSemidef_vecOuter (w k).ofLp

@[simp, grind =] theorem re_trace_unicastLift (w : Fin K → ES(N)) :
    ((unicastLift w).trace).re = unicastTotalPower w := by
  rw [unicastLift_def, Matrix.trace_blockDiagonal, Complex.re_sum, unicastTotalPower_def]
  exact Finset.sum_congr rfl fun k _ ↦ re_trace_vecOuter (w k)

/-- Block-slot embedding placing $u \in \mathbb{C}^N$ in block $k$ and $0$ elsewhere. -/
def blockEmbedVec (k : Fin K) (u : ES(N)) : Fin N × Fin K → ℂ :=
  fun p ↦ if p.2 = k then u p.1 else 0

theorem blockEmbedVec_def (k : Fin K) (u : ES(N)) :
    blockEmbedVec k u = fun p ↦ if p.2 = k then u p.1 else 0 := by rfl

@[simp, grind =] theorem blockEmbedVec_apply (k : Fin K) (u : ES(N)) (p : Fin N × Fin K) :
    blockEmbedVec k u p = if p.2 = k then u p.1 else 0 := by rfl

theorem blockEmbedVec_add (k : Fin K) (u v : ES(N)) :
    blockEmbedVec k u + blockEmbedVec k v = blockEmbedVec k (u + v) := by
  ext p; simp only [Pi.add_apply, blockEmbedVec_apply, PiLp.add_apply]; split_ifs <;> simp

theorem blockEmbedVec_sub (k : Fin K) (u v : ES(N)) :
    blockEmbedVec k u - blockEmbedVec k v = blockEmbedVec k (u - v) := by
  ext p; simp only [Pi.sub_apply, blockEmbedVec_apply, PiLp.sub_apply]; split_ifs <;> simp

/-- Outer product of a single block-embedded vector is block-diagonal, supported on block $k$. -/
theorem vecOuter_blockEmbedVec (k : Fin K) (u : ES(N)) :
    vecOuter (blockEmbedVec k u) =
      Matrix.blockDiagonal fun i ↦ if i = k then vecOuter u.ofLp else 0 := by
  ext ⟨r, i⟩ ⟨s, j⟩; by_cases hij : i = j <;> by_cases hik : i = k <;>
    simp_all [vecOuter_apply, Matrix.blockDiagonal_apply, Ne.symm]

/-- Removing block $k$ from a constant block-diagonal outer product zeroes only block $k$. -/
theorem erase_blockDiagonal_vecOuter (u : ES(N)) (k : Fin K) :
    Matrix.blockDiagonal (fun _ : Fin K ↦ vecOuter u.ofLp) - vecOuter (blockEmbedVec k u) =
      Matrix.blockDiagonal fun i ↦ if i = k then 0 else vecOuter u.ofLp := by
  rw [vecOuter_blockEmbedVec, ← Matrix.blockDiagonal_sub]
  congr 1; ext i r s; by_cases hik : i = k <;> simp [hik]

/-- Real-part trace pairing with a single block-embedded outer product depends only on block $k$. -/
theorem re_trace_vecOuter_blockEmbedVec_mul (k : Fin K) (u : ES(N)) (W : MatNK(N,K)) :
    ((vecOuter (blockEmbedVec k u) * W).trace).re =
      ((vecOuter u.ofLp * Matrix.blockDiag W k).trace).re := by
  rw [vecOuter_blockEmbedVec, trace_blockDiagonal_mul_eq_sum_blockDiag,
    Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]; simp

/-- Block-embedded primary direct channel $d_{p,k}$. -/
def dpVec (hPk : ES(N)) (k : Fin K) : Fin N × Fin K → ℂ := blockEmbedVec k hPk

theorem dpVec_def (hPk : ES(N)) (k : Fin K) :
    dpVec hPk k = blockEmbedVec k hPk := by rfl

/-- Block-embedded secondary direct channel $\overline{d}_{q,k}$. -/
def dqBarVec (hSq : ES(N)) (k : Fin K) : Fin N × Fin K → ℂ := blockEmbedVec k hSq

theorem dqBarVec_def (hSq : ES(N)) (k : Fin K) :
    dqBarVec hSq k = blockEmbedVec k hSq := by rfl

/-- Block-embedded primary reflected channel $r_{p,k}$. -/
noncomputable def rpVec (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M)) (k : Fin K) :
    Fin N × Fin K → ℂ := blockEmbedVec k (cascadedVec gPk F vR)

theorem rpVec_def (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M)) (k : Fin K) :
    rpVec gPk F vR k = blockEmbedVec k (cascadedVec gPk F vR) := by rfl

/-- Block-embedded secondary transmitted channel $\overline{r}_{q,k}$. -/
noncomputable def rqBarVec (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) :
    Fin N × Fin K → ℂ := blockEmbedVec k (cascadedVec gSq F vT)

theorem rqBarVec_def (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) :
    rqBarVec gSq F vT k = blockEmbedVec k (cascadedVec gSq F vT) := by rfl

section AuxMats

variable (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M)) (k : Fin K)

/-- Positive-branch rank-one primary channel matrix $H_{1,k}$. -/
noncomputable def unicastH1 : MatNK(N,K) := vecOuter (dpVec hPk k + rpVec gPk F vR k)

theorem unicastH1_def :
    unicastH1 hPk gPk F vR k = vecOuter (dpVec hPk k + rpVec gPk F vR k) := by rfl

/-- Negative-branch rank-one primary channel matrix $H_{2,k}$. -/
noncomputable def unicastH2 : MatNK(N,K) := vecOuter (dpVec hPk k - rpVec gPk F vR k)

theorem unicastH2_def :
    unicastH2 hPk gPk F vR k = vecOuter (dpVec hPk k - rpVec gPk F vR k) := by rfl

/-- Positive-branch rank-one secondary decoding matrix $\overline{H}_{1,q,k}$. -/
noncomputable def unicastH1Bar : MatNK(N,K) := vecOuter (dqBarVec hPk k + rqBarVec gPk F vR k)

theorem unicastH1Bar_def :
    unicastH1Bar hPk gPk F vR k = vecOuter (dqBarVec hPk k + rqBarVec gPk F vR k) := by rfl

/-- Negative-branch rank-one secondary decoding matrix $\overline{H}_{2,q,k}$. -/
noncomputable def unicastH2Bar : MatNK(N,K) := vecOuter (dqBarVec hPk k - rqBarVec gPk F vR k)

theorem unicastH2Bar_def :
    unicastH2Bar hPk gPk F vR k = vecOuter (dqBarVec hPk k - rqBarVec gPk F vR k) := by rfl

/-- Direct-link inter-user interference matrix $D_k$. -/
def unicastD : MatNK(N,K) :=
  Matrix.blockDiagonal (fun _ ↦ vecOuter hPk.ofLp) - vecOuter (dpVec hPk k)

theorem unicastD_def :
    unicastD hPk k = Matrix.blockDiagonal (fun _ ↦ vecOuter hPk.ofLp) -
      vecOuter (dpVec hPk k) := by rfl

/-- Reflected-link inter-user interference matrix $R_k$. -/
noncomputable def unicastR : MatNK(N,K) :=
  Matrix.blockDiagonal (fun _ ↦ vecOuter (cascadedVec gPk F vR).ofLp) - vecOuter (rpVec gPk F vR k)

theorem unicastR_def :
    unicastR gPk F vR k =
      Matrix.blockDiagonal (fun _ ↦ vecOuter (cascadedVec gPk F vR).ofLp) -
        vecOuter (rpVec gPk F vR k) := by rfl

/-- Total primary interference matrix $B_{3,k} = D_k + R_k$. -/
noncomputable def unicastB3 : MatNK(N,K) := unicastD hPk k + unicastR gPk F vR k

theorem unicastB3_def :
    unicastB3 hPk gPk F vR k = unicastD hPk k + unicastR gPk F vR k := by rfl

/-- Positive-branch primary signal-plus-interference matrix $B_{1,k} = H_{1,k} + B_{3,k}$. -/
noncomputable def unicastB1 : MatNK(N,K) := unicastH1 hPk gPk F vR k + unicastB3 hPk gPk F vR k

theorem unicastB1_def :
    unicastB1 hPk gPk F vR k = unicastH1 hPk gPk F vR k + unicastB3 hPk gPk F vR k := by rfl

/-- Negative-branch primary signal-plus-interference matrix $B_{2,k} = H_{2,k} + B_{3,k}$. -/
noncomputable def unicastB2 : MatNK(N,K) := unicastH2 hPk gPk F vR k + unicastB3 hPk gPk F vR k

theorem unicastB2_def :
    unicastB2 hPk gPk F vR k = unicastH2 hPk gPk F vR k + unicastB3 hPk gPk F vR k := by rfl

end AuxMats

/-- SIC-weighted secondary direct interference matrix $\overline{D}_{q,k}$. -/
noncomputable def unicastDBar (μ : Fin K → ℝ) (hSq : ES(N)) (k : Fin K) : MatNK(N,K) :=
  ∑ i ∈ Finset.univ.erase k, (sicOrderWeight μ k i : ℂ) • vecOuter (dqBarVec hSq i)

theorem unicastDBar_def (μ : Fin K → ℝ) (hSq : ES(N)) (k : Fin K) :
    unicastDBar μ hSq k =
      ∑ i ∈ Finset.univ.erase k, (sicOrderWeight μ k i : ℂ) • vecOuter (dqBarVec hSq i) := by
  rfl

/-- Secondary transmitted inter-user interference matrix $\overline{R}_{q,k}$. -/
noncomputable def unicastRBar (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) :
    MatNK(N,K) := ∑ i ∈ Finset.univ.erase k, vecOuter (rqBarVec gSq F vT i)

theorem unicastRBar_def (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) :
    unicastRBar gSq F vT k = ∑ i ∈ Finset.univ.erase k, vecOuter (rqBarVec gSq F vT i) := by rfl

/-- Aggregate secondary transmitted channel matrix $\overline{R}_q$. -/
noncomputable def unicastRBarAll (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) : MatNK(N,K) :=
  ∑ i, vecOuter (rqBarVec gSq F vT i)

theorem unicastRBarAll_def (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) :
    unicastRBarAll (K := K) gSq F vT = ∑ i : Fin K, vecOuter (rqBarVec gSq F vT i) := by rfl

/-- Aggregate SIC-residual secondary direct channel matrix $\overline{H}_q$. -/
noncomputable def unicastHBarAll (μ : Fin K → ℝ) (hSq : ES(N)) : MatNK(N,K) :=
  ∑ i, (μ i : ℂ) • vecOuter (dqBarVec hSq i)

theorem unicastHBarAll_def (μ : Fin K → ℝ) (hSq : ES(N)) :
    unicastHBarAll μ hSq = ∑ i : Fin K, (μ i : ℂ) • vecOuter (dqBarVec hSq i) := by rfl

/-- Total secondary decoding interference matrix $\overline{B}_{3,q,k}$. -/
noncomputable def unicastB3Bar (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) : MatNK(N,K) := unicastDBar μ hSq k + unicastRBar gSq F vT k

theorem unicastB3Bar_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) :
    unicastB3Bar μ hSq gSq F vT k = unicastDBar μ hSq k + unicastRBar gSq F vT k := by rfl

/-- Positive-branch secondary decoding matrix $\overline{B}_{1,q,k}$. -/
noncomputable def unicastB1Bar (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) : MatNK(N,K) :=
  unicastH1Bar hSq gSq F vT k + unicastB3Bar μ hSq gSq F vT k

theorem unicastB1Bar_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) :
    unicastB1Bar μ hSq gSq F vT k =
      unicastH1Bar hSq gSq F vT k + unicastB3Bar μ hSq gSq F vT k := by rfl

/-- Negative-branch secondary decoding matrix $\overline{B}_{2,q,k}$. -/
noncomputable def unicastB2Bar (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) : MatNK(N,K) :=
  unicastH2Bar hSq gSq F vT k + unicastB3Bar μ hSq gSq F vT k

theorem unicastB2Bar_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) :
    unicastB2Bar μ hSq gSq F vT k =
      unicastH2Bar hSq gSq F vT k + unicastB3Bar μ hSq gSq F vT k := by rfl

/-- Secondary SINR matrix $\overline{G}_q = L\overline{R}_q - \gamma\overline{H}_q$. -/
noncomputable def unicastGBar (L : ℕ) (μ : Fin K → ℝ) (γMin : ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) : MatNK(N,K) :=
  (L : ℂ) • unicastRBarAll gSq F vT - (γMin : ℂ) • unicastHBarAll μ hSq

theorem unicastGBar_def (L : ℕ) (μ : Fin K → ℝ) (γMin : ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) :
    unicastGBar L μ γMin hSq gSq F vT =
      (L : ℂ) • unicastRBarAll gSq F vT - (γMin : ℂ) • unicastHBarAll μ hSq := by rfl

private noncomputable def pinchLM (K N : ℕ) : MatNK(N,K) →ₗ[ℂ] MatNK(N,K) where
  toFun := pinchBlockDiag
  map_add' _ _ := by
    ext ⟨_, i⟩ ⟨_, j⟩; by_cases h : i = j <;> simp [pinchBlockDiag_def, blockDiagonal_apply, h]
  map_smul' _ _ := by
    ext ⟨_, i⟩ ⟨_, j⟩; by_cases h : i = j <;> simp [pinchBlockDiag_def, blockDiagonal_apply, h]

private theorem pinch_vo (k : Fin K) (u : ES(N)) :
    pinchLM K N (vecOuter (blockEmbedVec k u)) = vecOuter (blockEmbedVec k u) := by
  change pinchBlockDiag _ = _; rw [vecOuter_blockEmbedVec, pinchBlockDiag_blockDiagonal]

/-- Primary unicasting channel matrices `B3`, `B1`, and `B2` are block diagonal. -/
theorem pinchBlockDiag_unicastBp (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (k : Fin K) :
    pinchBlockDiag (unicastB3 hPk gPk F vR k) = unicastB3 hPk gPk F vR k ∧
    pinchBlockDiag (unicastB1 hPk gPk F vR k) = unicastB1 hPk gPk F vR k ∧
    pinchBlockDiag (unicastB2 hPk gPk F vR k) = unicastB2 hPk gPk F vR k := by
  have h3 : pinchBlockDiag (unicastB3 hPk gPk F vR k) = unicastB3 hPk gPk F vR k := by
    change pinchLM K N _ = _; rw [unicastB3_def, map_add]
    change pinchBlockDiag (unicastD hPk k) + pinchBlockDiag (unicastR gPk F vR k) = _
    rw [unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter, unicastR_def, rpVec_def,
      erase_blockDiagonal_vecOuter, pinchBlockDiag_blockDiagonal, pinchBlockDiag_blockDiagonal]
  refine ⟨h3, ?_, ?_⟩ <;> change pinchLM K N _ = _
  · rw [unicastB1_def, map_add, show pinchLM K N (unicastB3 hPk gPk F vR k) = _ from h3,
      unicastH1_def, dpVec_def, rpVec_def, blockEmbedVec_add, pinch_vo]
  · rw [unicastB2_def, map_add, show pinchLM K N (unicastB3 hPk gPk F vR k) = _ from h3,
      unicastH2_def, dpVec_def, rpVec_def, blockEmbedVec_sub, pinch_vo]

/-- Secondary decoding channel matrices `B3Bar`, `B1Bar`, and `B2Bar` are block diagonal. -/
theorem pinchBlockDiag_unicastBs (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (k : Fin K) :
    pinchBlockDiag (unicastB3Bar μ hSq gSq F vT k) = unicastB3Bar μ hSq gSq F vT k ∧
    pinchBlockDiag (unicastB1Bar μ hSq gSq F vT k) = unicastB1Bar μ hSq gSq F vT k ∧
    pinchBlockDiag (unicastB2Bar μ hSq gSq F vT k) = unicastB2Bar μ hSq gSq F vT k := by
  have h3 : pinchBlockDiag (unicastB3Bar μ hSq gSq F vT k) = unicastB3Bar μ hSq gSq F vT k := by
    change pinchLM K N _ = _; simp only [unicastB3Bar_def, unicastDBar_def, unicastRBar_def,
      map_add, map_sum, map_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [dqBarVec_def, pinch_vo]
    · rw [rqBarVec_def, pinch_vo]
  refine ⟨h3, ?_, ?_⟩ <;> change pinchLM K N _ = _
  · rw [unicastB1Bar_def, map_add,
      show pinchLM K N (unicastB3Bar μ hSq gSq F vT k) = _ from h3,
      unicastH1Bar_def, dqBarVec_def, rqBarVec_def, blockEmbedVec_add, pinch_vo]
  · rw [unicastB2Bar_def, map_add,
      show pinchLM K N (unicastB3Bar μ hSq gSq F vT k) = _ from h3,
      unicastH2Bar_def, dqBarVec_def, rqBarVec_def, blockEmbedVec_sub, pinch_vo]

/-- Secondary SINR matrix `unicastGBar` is block diagonal. -/
theorem pinchBlockDiag_unicastGBar (L : ℕ) (μ : Fin K → ℝ) (γMin : ℝ) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) :
    pinchBlockDiag (unicastGBar L μ γMin hSq gSq F vT) = unicastGBar L μ γMin hSq gSq F vT := by
  change pinchLM K N _ = _; simp only [unicastGBar_def, unicastRBarAll_def, unicastHBarAll_def,
    map_sub, map_smul, map_sum]; congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [rqBarVec_def, pinch_vo]
  · rw [dqBarVec_def, pinch_vo]

/-- Primary interference matrix `unicastB3` is positive semidefinite. -/
theorem posSemidef_unicastB3 (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (k : Fin K) : (unicastB3 hPk gPk F vR k).PosSemidef :=
  Matrix.PosSemidef.add (by
    rw [unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter]
    exact posSemidef_blockDiagonal fun i ↦ by
      split_ifs <;> [exact Matrix.PosSemidef.zero; exact posSemidef_vecOuter _]) (by
    rw [unicastR_def, rpVec_def, erase_blockDiagonal_vecOuter]
    exact posSemidef_blockDiagonal fun i ↦ by
      split_ifs <;> [exact Matrix.PosSemidef.zero; exact posSemidef_vecOuter _])

/-- Primary signal-plus-interference matrix `unicastB1` is positive semidefinite. -/
theorem posSemidef_unicastB1 (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (k : Fin K) : (unicastB1 hPk gPk F vR k).PosSemidef :=
  (posSemidef_vecOuter _).add (posSemidef_unicastB3 hPk gPk F vR k)

/-- Primary signal-plus-interference matrix `unicastB2` is positive semidefinite. -/
theorem posSemidef_unicastB2 (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (k : Fin K) : (unicastB2 hPk gPk F vR k).PosSemidef :=
  (posSemidef_vecOuter _).add (posSemidef_unicastB3 hPk gPk F vR k)

private theorem sic_nn {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (k i : Fin K) :
    0 ≤ sicOrderWeight μ k i := by rw [sicOrderWeight_def]; split_ifs <;> [exact hμ i; norm_num]

/-- Secondary interference matrix `unicastB3Bar` is positive semidefinite under nonnegative
$\mu$. -/
theorem posSemidef_unicastB3Bar {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) : (unicastB3Bar μ hSq gSq F vT k).PosSemidef :=
  Matrix.PosSemidef.add (Matrix.posSemidef_sum _ fun i _ ↦
      (posSemidef_vecOuter _).smul (Complex.zero_le_real.mpr (sic_nn hμ k i)))
    (Matrix.posSemidef_sum _ fun _ _ ↦ posSemidef_vecOuter _)

/-- Secondary signal-plus-interference matrix `unicastB1Bar` is positive semidefinite under
nonnegative $\mu$. -/
theorem posSemidef_unicastB1Bar {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) : (unicastB1Bar μ hSq gSq F vT k).PosSemidef :=
  (posSemidef_vecOuter _).add (posSemidef_unicastB3Bar hμ hSq gSq F vT k)

/-- Secondary signal-plus-interference matrix `unicastB2Bar` is positive semidefinite under
nonnegative $\mu$. -/
theorem posSemidef_unicastB2Bar {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (k : Fin K) : (unicastB2Bar μ hSq gSq F vT k).PosSemidef :=
  (posSemidef_vecOuter _).add (posSemidef_unicastB3Bar hμ hSq gSq F vT k)

private noncomputable def exactLogDiff (B1 B2 B3 W : MatNK(N,K)) (σSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (((B1 * W).trace).re + σSq) +
    (1 / 2 : ℝ) * Real.logb 2 (((B2 * W).trace).re + σSq) - Real.logb 2 (((B3 * W).trace).re + σSq)

private noncomputable def scaLogDiff (B1 B2 B3 WRef W : MatNK(N,K)) (σSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (((B1 * W).trace).re + σSq) +
    (1 / 2 : ℝ) * Real.logb 2 (((B2 * W).trace).re + σSq) -
    Real.logb 2 (((B3 * WRef).trace).re + σSq) -
    (((B3 * (W - WRef)).trace).re) / ((((B3 * WRef).trace).re + σSq) * Real.log 2)

/-- Exact difference-of-logarithms left-hand side of `C13` on a lifted matrix $W$. -/
noncomputable def unicastExactRateLHS (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (σSq : ℝ) (k : Fin K) (W : MatNK(N,K)) : ℝ :=
  exactLogDiff (unicastB1 hPk gPk F vR k) (unicastB2 hPk gPk F vR k)
    (unicastB3 hPk gPk F vR k) W σSq

theorem unicastExactRateLHS_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (σSq : ℝ) (k : Fin K) (W : MatNK(N,K)) :
    unicastExactRateLHS hPk gPk F vR σSq k W =
      (1 / 2 : ℝ) * Real.logb 2 (((unicastB1 hPk gPk F vR k * W).trace).re + σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (((unicastB2 hPk gPk F vR k * W).trace).re + σSq) -
        Real.logb 2 (((unicastB3 hPk gPk F vR k * W).trace).re + σSq) := by rfl

/-- Exact difference-of-logarithms left-hand side of `C14` on a lifted matrix $W$. -/
noncomputable def unicastExactSecDecodeLHS (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (W : MatNK(N,K)) : ℝ :=
  exactLogDiff (unicastB1Bar μ hSq gSq F vT k) (unicastB2Bar μ hSq gSq F vT k)
    (unicastB3Bar μ hSq gSq F vT k) W σSq

theorem unicastExactSecDecodeLHS_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (W : MatNK(N,K)) :
    unicastExactSecDecodeLHS μ hSq gSq F vT σSq k W =
      (1 / 2 : ℝ) * Real.logb 2 (((unicastB1Bar μ hSq gSq F vT k * W).trace).re + σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (((unicastB2Bar μ hSq gSq F vT k * W).trace).re + σSq) -
        Real.logb 2 (((unicastB3Bar μ hSq gSq F vT k * W).trace).re + σSq) := by rfl

private theorem re_tr_be_lift (k : Fin K) (u : ES(N)) (w : Fin K → ES(N)) :
    ((vecOuter (blockEmbedVec k u) * unicastLift w).trace).re = ‖⟪u, w k⟫_ℂ‖ ^ 2 := by
  rw [re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift, re_trace_vecOuter_mul_vecOuter]

private theorem re_tr_erase_lift (u : ES(N)) (w : Fin K → ES(N)) (k : Fin K) :
    (((Matrix.blockDiagonal (fun _ ↦ vecOuter u.ofLp) - vecOuter (blockEmbedVec k u)) *
        unicastLift w).trace).re = ∑ i ∈ Finset.univ.erase k, ‖⟪u, w i⟫_ℂ‖ ^ 2 := by
  rw [erase_blockDiagonal_vecOuter, unicastLift_def, trace_blockDiagonal_mul_eq_sum_blockDiag,
    Complex.re_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  simp only [Matrix.blockDiag_blockDiagonal, ↓reduceIte, zero_mul, Matrix.trace_zero,
    Complex.zero_re, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp [Finset.ne_of_mem_erase hi, re_trace_vecOuter_mul_vecOuter]

private theorem half_logb_div {a b den : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hden : 0 < den) :
    (1 / 2 : ℝ) * Real.logb 2 (1 + a / den) + (1 / 2 : ℝ) * Real.logb 2 (1 + b / den) =
      (1 / 2 : ℝ) * Real.logb 2 (a + den) + (1 / 2 : ℝ) * Real.logb 2 (b + den) -
        Real.logb 2 den := by
  rw [show 1 + a / den = (a + den) / den by field_simp; ring,
    show 1 + b / den = (b + den) / den by field_simp; ring,
    Real.logb_div (by positivity) hden.ne', Real.logb_div (by positivity) hden.ne']; ring

/-- On the rank-$1$ block-diagonal lift `unicastLift w`, `unicastExactRateLHS` equals
`unicastPrimaryRate`. -/
theorem unicastExactRateLHS_unicastLift (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    unicastExactRateLHS hPk gPk F vR σSq k (unicastLift w) =
      unicastPrimaryRate hPk gPk F vR w σSq k := by
  have hB3 : ((unicastB3 hPk gPk F vR k * unicastLift w).trace).re =
      (∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2) +
        (∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2) := by
    rw [unicastB3_def, add_mul, Matrix.trace_add, Complex.add_re, unicastD_def, dpVec_def,
      re_tr_erase_lift, unicastR_def, rpVec_def, re_tr_erase_lift]
  rw [unicastPrimaryRate_eq, unicastExactRateLHS_def, unicastB1_def, unicastB2_def, add_mul,
    add_mul, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
  simp only [unicastH1_def, unicastH2_def, dpVec_def, rpVec_def, blockEmbedVec_add,
    blockEmbedVec_sub, re_tr_be_lift, inner_add_left, inner_sub_left]
  rw [← hB3]; symm
  rw [half_logb_div (by positivity) (by positivity) (by rw [hB3]; positivity)]; ring_nf

/-- On the rank-$1$ block-diagonal lift `unicastLift w`, `unicastExactSecDecodeLHS` equals
`unicastSecondaryDecodeRate`. -/
theorem unicastExactSecDecodeLHS_unicastLift {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq)
    (k : Fin K) : unicastExactSecDecodeLHS μ hSq gSq F vT σSq k (unicastLift w) =
      unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k := by
  have hB3B : ((unicastB3Bar μ hSq gSq F vT k * unicastLift w).trace).re =
      ∑ i ∈ Finset.univ.erase k,
        (sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2 + ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2) := by
    rw [unicastB3Bar_def, add_mul, Matrix.trace_add, Complex.add_re, unicastDBar_def,
      unicastRBar_def, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum,
      Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [dqBarVec_def, rqBarVec_def, re_tr_be_lift]
  have hnn : 0 ≤ ((unicastB3Bar μ hSq gSq F vT k * unicastLift w).trace).re := by
    rw [hB3B]; exact Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (sic_nn hμ k i) (sq_nonneg _)) (sq_nonneg _)
  rw [unicastSecondaryDecodeRate_eq, unicastExactSecDecodeLHS_def, unicastB1Bar_def,
    unicastB2Bar_def, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, Complex.add_re,
    Complex.add_re]
  simp only [unicastH1Bar_def, unicastH2Bar_def, dqBarVec_def, rqBarVec_def, blockEmbedVec_add,
    blockEmbedVec_sub, re_tr_be_lift, inner_add_left, inner_sub_left]
  rw [← hB3B]; symm; rw [half_logb_div (by positivity) (by positivity) (by linarith)]; ring_nf

/-- Equivalence between the linear trace constraint $\overline{\mathrm{C15}}$ on `unicastLift w`
and the secondary SINR threshold $\gamma_{\min} \le \gamma_{u,q}$. -/
theorem unicastC15Bar_unicastLift_iff (L : ℕ) {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq)
    (γMin : ℝ) : σSq * γMin ≤ ((unicastGBar L μ γMin hSq gSq F vT * unicastLift w).trace).re ↔
      γMin ≤ unicastSecondarySinr L μ hSq gSq F vT w σSq := by
  have hG : ((unicastGBar L μ γMin hSq gSq F vT * unicastLift w).trace).re =
      (L : ℝ) * (∑ k, ‖⟪cascadedVec gSq F vT, w k⟫_ℂ‖ ^ 2) -
        γMin * (∑ k, μ k * ‖⟪hSq, w k⟫_ℂ‖ ^ 2) := by
    rw [unicastGBar_def, sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, unicastRBarAll_def, unicastHBarAll_def,
      Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    simp [rqBarVec_def, dqBarVec_def, re_tr_be_lift]
  have hden : 0 < (∑ k, μ k * ‖⟪hSq, w k⟫_ℂ‖ ^ 2) + σSq :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (sq_nonneg _)) hσ
  rw [hG, unicastSecondarySinr_def, le_div_iff₀ hden]; constructor <;> intro h <;> linarith

/-- First-order concavity upper bound $\log_2 x \le \log_2 x_0 + (x - x_0)/(x_0 \ln 2)$. -/
theorem logb_two_le_firstOrderTaylor {x x0 : ℝ} (hx : 0 < x) (hx0 : 0 < x0) :
    Real.logb 2 x ≤ Real.logb 2 x0 + (x - x0) / (x0 * Real.log 2) := by
  have h1 := div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hx0))
    (Real.log_pos one_lt_two).le
  rw [show x / x0 - 1 = (x - x0) / x0 by field_simp, div_div] at h1
  linarith [show Real.logb 2 x - Real.logb 2 x0 = Real.log (x / x0) / Real.log 2 by
    rw [Real.logb, Real.logb, ← sub_div, Real.log_div hx.ne' hx0.ne']]

/-- Trace pairing of a matrix $A$ with an outer product $u u^H$ equals the quadratic form
$u^H A u$. -/
theorem trace_mul_vecMulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℂ) :
    (A * Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The trace of the product of two positive semidefinite complex matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  rcases Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB with ⟨m, v, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [trace_mul_vecMulVec]; exact hA.dotProduct_mulVec_nonneg (v i)

/-- The real part of the trace of the product of two positive semidefinite matrices is
nonnegative. -/
theorem re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re :=
  (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef hA hB)).1

/-- First-order Taylor SCA lower-bound left-hand side $\overline{\mathrm{C13}}$ around $W^{(x)}$. -/
noncomputable def unicastScaRateLHS (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) : ℝ :=
  scaLogDiff (unicastB1 hPk gPk F vR k) (unicastB2 hPk gPk F vR k)
    (unicastB3 hPk gPk F vR k) WRef W σSq

theorem unicastScaRateLHS_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) :
    unicastScaRateLHS hPk gPk F vR σSq k WRef W =
      (1 / 2 : ℝ) * Real.logb 2 (((unicastB1 hPk gPk F vR k * W).trace).re + σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (((unicastB2 hPk gPk F vR k * W).trace).re + σSq) -
        Real.logb 2 (((unicastB3 hPk gPk F vR k * WRef).trace).re + σSq) -
        (((unicastB3 hPk gPk F vR k * (W - WRef)).trace).re) /
          ((((unicastB3 hPk gPk F vR k * WRef).trace).re + σSq) * Real.log 2) := by rfl

/-- First-order Taylor SCA lower-bound left-hand side $\overline{\mathrm{C14}}$ around $W^{(x)}$. -/
noncomputable def unicastScaSecDecodeLHS (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) : ℝ :=
  scaLogDiff (unicastB1Bar μ hSq gSq F vT k) (unicastB2Bar μ hSq gSq F vT k)
    (unicastB3Bar μ hSq gSq F vT k) WRef W σSq

theorem unicastScaSecDecodeLHS_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) :
    unicastScaSecDecodeLHS μ hSq gSq F vT σSq k WRef W =
      (1 / 2 : ℝ) * Real.logb 2 (((unicastB1Bar μ hSq gSq F vT k * W).trace).re + σSq) +
        (1 / 2 : ℝ) * Real.logb 2 (((unicastB2Bar μ hSq gSq F vT k * W).trace).re + σSq) -
        Real.logb 2 (((unicastB3Bar μ hSq gSq F vT k * WRef).trace).re + σSq) -
        (((unicastB3Bar μ hSq gSq F vT k * (W - WRef)).trace).re) /
          ((((unicastB3Bar μ hSq gSq F vT k * WRef).trace).re + σSq) * Real.log 2) := by rfl

private theorem sca_le_exact_gen {B1 B2 B3 WRef W : MatNK(N,K)} {σSq : ℝ} (hB3 : B3.PosSemidef)
    (hWRef : WRef.PosSemidef) (hW : W.PosSemidef) (hσ : 0 < σSq) :
    scaLogDiff B1 B2 B3 WRef W σSq ≤ exactLogDiff B1 B2 B3 W σSq := by
  have hup := logb_two_le_firstOrderTaylor
    (add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB3 hW) hσ)
    (add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB3 hWRef) hσ)
  rw [scaLogDiff, exactLogDiff, show ((B3 * (W - WRef)).trace).re =
      (((B3 * W).trace).re + σSq) - (((B3 * WRef).trace).re + σSq) by
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re]; ring]; linarith

private theorem pinch_sca {B1 B2 B3 WRef W : MatNK(N,K)} {σSq : ℝ}
    (h : pinchBlockDiag B3 = B3 ∧ pinchBlockDiag B1 = B1 ∧ pinchBlockDiag B2 = B2) :
    scaLogDiff B1 B2 B3 WRef (pinchBlockDiag W) σSq = scaLogDiff B1 B2 B3 WRef W σSq := by
  simp only [scaLogDiff, trace_mul_pinchBlockDiag h.2.1 W, trace_mul_pinchBlockDiag h.2.2 W]
  rw [show (B3 * (pinchBlockDiag W - WRef)).trace = (B3 * (W - WRef)).trace by
    rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, trace_mul_pinchBlockDiag h.1 W]]

/-- First-order Taylor SCA primary rate surrogate lower bounds the exact primary rate LHS. -/
theorem unicastScaRateLHS_le_exact (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) {WRef W : MatNK(N,K)} (hWRef : WRef.PosSemidef)
    (hW : W.PosSemidef) :
    unicastScaRateLHS hPk gPk F vR σSq k WRef W ≤ unicastExactRateLHS hPk gPk F vR σSq k W :=
  sca_le_exact_gen (posSemidef_unicastB3 hPk gPk F vR k) hWRef hW hσ

@[simp, grind =] theorem unicastScaRateLHS_self (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N))
    (vR : ES(M)) (σSq : ℝ) (k : Fin K) (WRef : MatNK(N,K)) :
    unicastScaRateLHS hPk gPk F vR σSq k WRef WRef =
      unicastExactRateLHS hPk gPk F vR σSq k WRef := by
  simp [unicastScaRateLHS, unicastExactRateLHS, scaLogDiff, exactLogDiff]

/-- First-order Taylor SCA secondary-decoding rate surrogate lower bounds the exact LHS. -/
theorem unicastScaSecDecodeLHS_le_exact {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K)
    {WRef W : MatNK(N,K)} (hWRef : WRef.PosSemidef) (hW : W.PosSemidef) :
    unicastScaSecDecodeLHS μ hSq gSq F vT σSq k WRef W ≤
      unicastExactSecDecodeLHS μ hSq gSq F vT σSq k W :=
  sca_le_exact_gen (posSemidef_unicastB3Bar hμ hSq gSq F vT k) hWRef hW hσ

@[simp, grind =] theorem unicastScaSecDecodeLHS_self (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (WRef : MatNK(N,K)) :
    unicastScaSecDecodeLHS μ hSq gSq F vT σSq k WRef WRef =
      unicastExactSecDecodeLHS μ hSq gSq F vT σSq k WRef := by
  simp [unicastScaSecDecodeLHS, unicastExactSecDecodeLHS, scaLogDiff, exactLogDiff]

/-- Block-diagonal pinching leaves `unicastScaRateLHS` invariant. -/
@[simp, grind =] theorem unicastScaRateLHS_pinchBlockDiag (hPk : ES(N)) (gPk : ES(M))
    (F : Mat(M,N)) (vR : ES(M)) (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) :
    unicastScaRateLHS hPk gPk F vR σSq k WRef (pinchBlockDiag W) =
      unicastScaRateLHS hPk gPk F vR σSq k WRef W :=
  pinch_sca (pinchBlockDiag_unicastBp hPk gPk F vR k)

/-- Block-diagonal pinching leaves `unicastScaSecDecodeLHS` invariant. -/
@[simp, grind =] theorem unicastScaSecDecodeLHS_pinchBlockDiag (μ : Fin K → ℝ) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M)) (σSq : ℝ) (k : Fin K) (WRef W : MatNK(N,K)) :
    unicastScaSecDecodeLHS μ hSq gSq F vT σSq k WRef (pinchBlockDiag W) =
      unicastScaSecDecodeLHS μ hSq gSq F vT σSq k WRef W :=
  pinch_sca (pinchBlockDiag_unicastBs μ hSq gSq F vT k)

section P51Section

variable (L : ℕ) (μ : Fin K → ℝ) (hPk : Fin K → ES(N)) (gPk : Fin K → ES(M)) (hSq : Fin Q → ES(N))
  (gSq : Fin Q → ES(M)) (F : Mat(M,N)) (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ) (rMin γMin : ℝ)
  (vR vT : ES(M)) (WRef : MatNK(N,K))

/-- Feasibility of $W \succeq 0$ for the convex SCA SDP subproblem `P5.1` around $W^{(x)}$. -/
def IsUnicastP51Feasible (W : MatNK(N,K)) : Prop :=
  W.PosSemidef ∧ (∀ k, rMin ≤ unicastScaRateLHS (hPk k) (gPk k) F vR (σPkSq k) k WRef W) ∧
    (∀ q k, rMin ≤ unicastScaSecDecodeLHS μ (hSq q) (gSq q) F vT (σSqSq q) k WRef W) ∧
    (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re)

@[simp, grind =] theorem isUnicastP51Feasible_iff (W : MatNK(N,K)) :
    IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W ↔ W.PosSemidef ∧
      (∀ k, rMin ≤ unicastScaRateLHS (hPk k) (gPk k) F vR (σPkSq k) k WRef W) ∧
      (∀ q k, rMin ≤ unicastScaSecDecodeLHS μ (hSq q) (gSq q) F vT (σSqSq q) k WRef W) ∧
      (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re) :=
  Iff.rfl

/-- Global optimality of $W^*$ for the convex SDP subproblem `P5.1` around $W^{(x)}$. -/
def IsUnicastP51Optimal (WStar : MatNK(N,K)) : Prop :=
  IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WStar ∧
    ∀ W, IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W →
      (WStar.trace).re ≤ (W.trace).re

@[simp, grind =] theorem isUnicastP51Optimal_iff (WStar : MatNK(N,K)) :
    IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WStar ↔
      IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WStar ∧
        ∀ W, IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W →
          (WStar.trace).re ≤ (W.trace).re := Iff.rfl

/-- Auxiliary slack-variable epigraph feasibility (`P.A`) equivalent to `P5.1`. -/
def IsAppendixPAFeasible (W : MatNK(N,K)) (b1 b2 b3 : Fin K → ℝ)
    (bBar1 bBar2 bBar3 : Fin Q → Fin K → ℝ) : Prop :=
  W.PosSemidef ∧ (∀ k, 0 < b1 k + σPkSq k ∧ 0 < b2 k + σPkSq k ∧
      rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (b1 k + σPkSq k) + (1 / 2 : ℝ) * Real.logb 2 (b2 k + σPkSq k)
        - Real.logb 2 (((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) -
        (b3 k - ((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re) /
          ((((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) * Real.log 2)) ∧
    (∀ q k, 0 < bBar1 q k + σSqSq q ∧ 0 < bBar2 q k + σSqSq q ∧
      rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (bBar1 q k + σSqSq q) +
        (1 / 2 : ℝ) * Real.logb 2 (bBar2 q k + σSqSq q) -
        Real.logb 2 (((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) -
        (bBar3 q k - ((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re) /
          ((((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) * Real.log 2)) ∧
    (∀ k, b1 k ≤ ((unicastB1 (hPk k) (gPk k) F vR k * W).trace).re ∧
      b2 k ≤ ((unicastB2 (hPk k) (gPk k) F vR k * W).trace).re ∧
      ((unicastB3 (hPk k) (gPk k) F vR k * W).trace).re ≤ b3 k) ∧
    (∀ q k, bBar1 q k ≤ ((unicastB1Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
      bBar2 q k ≤ ((unicastB2Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
      ((unicastB3Bar μ (hSq q) (gSq q) F vT k * W).trace).re ≤ bBar3 q k) ∧
    (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re)

@[simp, grind =] theorem isAppendixPAFeasible_iff (W : MatNK(N,K)) (b1 b2 b3 : Fin K → ℝ)
    (bBar1 bBar2 bBar3 : Fin Q → Fin K → ℝ) :
    IsAppendixPAFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W b1 b2 b3
        bBar1 bBar2 bBar3 ↔
      W.PosSemidef ∧ (∀ k, 0 < b1 k + σPkSq k ∧ 0 < b2 k + σPkSq k ∧
          rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (b1 k + σPkSq k) +
            (1 / 2 : ℝ) * Real.logb 2 (b2 k + σPkSq k) -
            Real.logb 2 (((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) -
            (b3 k - ((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re) /
              ((((unicastB3 (hPk k) (gPk k) F vR k * WRef).trace).re + σPkSq k) * Real.log 2)) ∧
        (∀ q k, 0 < bBar1 q k + σSqSq q ∧ 0 < bBar2 q k + σSqSq q ∧
          rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (bBar1 q k + σSqSq q) +
            (1 / 2 : ℝ) * Real.logb 2 (bBar2 q k + σSqSq q) -
            Real.logb 2 (((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) -
            (bBar3 q k - ((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re) /
              ((((unicastB3Bar μ (hSq q) (gSq q) F vT k * WRef).trace).re + σSqSq q) *
                Real.log 2)) ∧
        (∀ k, b1 k ≤ ((unicastB1 (hPk k) (gPk k) F vR k * W).trace).re ∧
          b2 k ≤ ((unicastB2 (hPk k) (gPk k) F vR k * W).trace).re ∧
          ((unicastB3 (hPk k) (gPk k) F vR k * W).trace).re ≤ b3 k) ∧
        (∀ q k, bBar1 q k ≤ ((unicastB1Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
          bBar2 q k ≤ ((unicastB2Bar μ (hSq q) (gSq q) F vT k * W).trace).re ∧
          ((unicastB3Bar μ (hSq q) (gSq q) F vT k * W).trace).re ≤ bBar3 q k) ∧
        (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re) :=
  Iff.rfl

end P51Section

section P51Theorems

variable {L : ℕ} {μ : Fin K → ℝ} {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)} {hSq : Fin Q → ES(N)}
  {gSq : Fin Q → ES(M)} {F : Mat(M,N)} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} {rMin γMin : ℝ}
  {vR vT : ES(M)} {WRef W WStar : MatNK(N,K)}

/-- Any feasible solution of `P5.1` satisfies the exact unapproximated unicasting constraints on
lifted matrices. -/
theorem exact_constraints_of_isUnicastP51Feasible (hμ : ∀ i, 0 ≤ μ i)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) (hWRef : WRef.PosSemidef)
    (hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W) :
    (∀ k, rMin ≤ unicastExactRateLHS (hPk k) (gPk k) F vR (σPkSq k) k W) ∧
      (∀ q k, rMin ≤ unicastExactSecDecodeLHS μ (hSq q) (gSq q) F vT (σSqSq q) k W) ∧
      (∀ q, σSqSq q * γMin ≤ ((unicastGBar L μ γMin (hSq q) (gSq q) F vT * W).trace).re) :=
  ⟨fun k ↦ (hFeas.2.1 k).trans (unicastScaRateLHS_le_exact _ _ _ _ (hσP k) k hWRef hFeas.1),
   fun q k ↦ (hFeas.2.2.1 q k).trans
     (unicastScaSecDecodeLHS_le_exact hμ _ _ _ _ (hσS q) k hWRef hFeas.1), hFeas.2.2.2⟩

/-- Any lifted beamformer `unicastLift w` feasible for `P5.1` is QoS-feasible for `P5`. -/
theorem isUnicastQoSFeasible_of_isUnicastP51Feasible_unicastLift (hμ : ∀ i, 0 ≤ μ i)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) (hWRef : WRef.PosSemidef)
    {w : Fin K → ES(N)}
    (hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
      (unicastLift w)) :
    IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT w := by
  have hex := exact_constraints_of_isUnicastP51Feasible hμ hσP hσS hWRef hFeas
  rw [isUnicastQoSFeasible_iff]
  refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
  · simpa only [unicastExactRateLHS_unicastLift _ _ _ _ _ (hσP k) k] using hex.1 k
  · simpa only [unicastExactSecDecodeLHS_unicastLift hμ _ _ _ _ _ (hσS q) k] using hex.2.1 q k
  · exact (unicastC15Bar_unicastLift_iff L hμ _ _ _ _ _ (hσS q) γMin).mp (hex.2.2 q)

/-- Every `P5`-feasible beamformer family `wRef` lifts to a `P5.1`-feasible reference matrix
`unicastLift wRef`. -/
theorem isUnicastP51Feasible_unicastLift_self (hμ : ∀ i, 0 ≤ μ i) (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) {wRef : Fin K → ES(N)}
    (hQoS : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT wRef) :
    IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT
      (unicastLift wRef) (unicastLift wRef) := by
  rw [isUnicastQoSFeasible_iff] at hQoS
  rw [isUnicastP51Feasible_iff]
  refine ⟨posSemidef_unicastLift wRef, fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
  · rw [unicastScaRateLHS_self, unicastExactRateLHS_unicastLift _ _ _ _ _ (hσP k) k]
    exact hQoS.1 k
  · rw [unicastScaSecDecodeLHS_self, unicastExactSecDecodeLHS_unicastLift hμ _ _ _ _ _ (hσS q) k]
    exact hQoS.2.1 q k
  · exact (unicastC15Bar_unicastLift_iff L hμ _ _ _ _ _ (hσS q) γMin).mpr (hQoS.2.2 q)

/-- Convexity of the SDP subproblem `P5.1` feasible region. -/
theorem convex_isUnicastP51Feasible (hμ : ∀ i, 0 ≤ μ i) (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) :
    Convex ℝ {W : MatNK(N,K) |
      IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isUnicastP51Feasible_iff] at hW₁ hW₂ ⊢
  have htr_comb (B : MatNK(N,K)) :
      ((B * (a • W₁ + b • W₂)).trace).re =
        a * ((B * W₁).trace).re + b * ((B * W₂).trace).re := by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re]
    change (a • (B * W₁).trace).re + (b • (B * W₂).trace).re = _
    rw [Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
    convert strictConcaveOn_log_Ioi.concaveOn.smul
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le) using 1
    ext x; simp [Real.logb, div_eq_inv_mul]
  have hsca_comb {B1 B2 B3 : MatNK(N,K)} {σSq : ℝ} (hB1 : B1.PosSemidef) (hB2 : B2.PosSemidef)
      (hσ : 0 < σSq) (hr₁ : rMin ≤ scaLogDiff B1 B2 B3 WRef W₁ σSq)
      (hr₂ : rMin ≤ scaLogDiff B1 B2 B3 WRef W₂ σSq) :
      rMin ≤ scaLogDiff B1 B2 B3 WRef (a • W₁ + b • W₂) σSq := by
    have h1a : 0 < ((B1 * W₁).trace).re + σSq :=
      add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB1 hW₁.1) hσ
    have h1b : 0 < ((B1 * W₂).trace).re + σSq :=
      add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB1 hW₂.1) hσ
    have h2a : 0 < ((B2 * W₁).trace).re + σSq :=
      add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB2 hW₁.1) hσ
    have h2b : 0 < ((B2 * W₂).trace).re + σSq :=
      add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB2 hW₂.1) hσ
    have hc1 := hlog.2 h1a h1b ha hb hab
    have hc2 := hlog.2 h2a h2b ha hb hab
    simp only [smul_eq_mul] at hc1 hc2
    have hσab : a * σSq + b * σSq = σSq := by rw [← add_mul, hab, one_mul]
    have hrab : a * rMin + b * rMin = rMin := by rw [← add_mul, hab, one_mul]
    have hRref : a * ((B3 * WRef).trace).re + b * ((B3 * WRef).trace).re =
        ((B3 * WRef).trace).re := by rw [← add_mul, hab, one_mul]
    have hlref : a * Real.logb 2 (((B3 * WRef).trace).re + σSq) +
        b * Real.logb 2 (((B3 * WRef).trace).re + σSq) =
        Real.logb 2 (((B3 * WRef).trace).re + σSq) := by rw [← add_mul, hab, one_mul]
    have hrhs1 : a * (((B1 * W₁).trace).re + σSq) + b * (((B1 * W₂).trace).re + σSq) =
        ((B1 * (a • W₁ + b • W₂)).trace).re + σSq := by rw [htr_comb]; linarith
    have hrhs2 : a * (((B2 * W₁).trace).re + σSq) + b * (((B2 * W₂).trace).re + σSq) =
        ((B2 * (a • W₁ + b • W₂)).trace).re + σSq := by rw [htr_comb]; linarith
    have haff : a * ((B3 * (W₁ - WRef)).trace).re + b * ((B3 * (W₂ - WRef)).trace).re =
        ((B3 * (a • W₁ + b • W₂ - WRef)).trace).re := by
      simp only [mul_sub, Matrix.trace_sub, Complex.sub_re, htr_comb]; linarith
    rw [hrhs1] at hc1; rw [hrhs2] at hc2
    rw [scaLogDiff] at hr₁ hr₂ ⊢
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
    have hdiv : a * (((B3 * (W₁ - WRef)).trace).re /
          ((((B3 * WRef).trace).re + σSq) * Real.log 2)) +
        b * (((B3 * (W₂ - WRef)).trace).re / ((((B3 * WRef).trace).re + σSq) * Real.log 2)) =
        ((B3 * (a • W₁ + b • W₂ - WRef)).trace).re /
          ((((B3 * WRef).trace).re + σSq) * Real.log 2) := by
      rw [← haff]; ring
    linarith
  refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb), fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
  · exact hsca_comb (posSemidef_unicastB1 _ _ _ _ k) (posSemidef_unicastB2 _ _ _ _ k) (hσP k)
      (hW₁.2.1 k) (hW₂.2.1 k)
  · exact hsca_comb (posSemidef_unicastB1Bar hμ _ _ _ _ k)
      (posSemidef_unicastB2Bar hμ _ _ _ _ k) (hσS q) (hW₁.2.2.1 q k) (hW₂.2.2.1 q k)
  · rw [htr_comb]
    have hgam : a * (σSqSq q * γMin) + b * (σSqSq q * γMin) = σSqSq q * γMin := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hW₁.2.2.2 q) ha,
      mul_le_mul_of_nonneg_left (hW₂.2.2.2 q) hb]

/-- Pinching off-diagonal blocks preserves `P5.1` feasibility and trace. -/
theorem isUnicastP51Feasible_pinchBlockDiag
    (hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W) :
    IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef (pinchBlockDiag W) ∧
      ((pinchBlockDiag W).trace).re = (W.trace).re := by
  rcases hFeas with ⟨hW, hC13, hC14, hC15⟩
  refine ⟨⟨posSemidef_pinchBlockDiag hW, fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩,
    by rw [trace_pinchBlockDiag]⟩
  · rw [unicastScaRateLHS, pinch_sca (pinchBlockDiag_unicastBp (hPk k) (gPk k) F vR k)]
    exact hC13 k
  · rw [unicastScaSecDecodeLHS, pinch_sca (pinchBlockDiag_unicastBs μ (hSq q) (gSq q) F vT k)]
    exact hC14 q k
  · rw [trace_mul_pinchBlockDiag (pinchBlockDiag_unicastGBar L μ γMin (hSq q) (gSq q) F vT) W]
    exact hC15 q

/-- Pinching off-diagonal blocks preserves `P5.1` global optimality. -/
theorem isUnicastP51Optimal_pinchBlockDiag
    (hOpt : IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WStar) :
    IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
      (pinchBlockDiag WStar) :=
  ⟨(isUnicastP51Feasible_pinchBlockDiag hOpt.1).1, fun W hW ↦ by
    rw [trace_pinchBlockDiag]; exact hOpt.2 W hW⟩

/-- For positive primary rate target $r_{\min} > 0$, every diagonal block of a `P5.1`-feasible
matrix is nonzero. -/
theorem blockDiag_ne_zero_of_isUnicastP51Feasible (hrMin : 0 < rMin) (hWRef : WRef.PosSemidef)
    (hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W)
    (k : Fin K) (hσk : 0 < σPkSq k) : Matrix.blockDiag W k ≠ 0 := by
  intro hz
  have hex := (hFeas.2.1 k).trans (unicastScaRateLHS_le_exact _ _ _ _ hσk k hWRef hFeas.1)
  have h12 (u : ES(N)) : ((vecOuter (blockEmbedVec k u) * W).trace).re = 0 := by
    rw [re_trace_vecOuter_blockEmbedVec_mul, hz]; simp
  rw [unicastExactRateLHS, exactLogDiff, unicastB1_def, unicastB2_def, add_mul, add_mul,
    Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, unicastH1_def,
    unicastH2_def, dpVec_def, rpVec_def, blockEmbedVec_add, blockEmbedVec_sub, h12, h12,
    zero_add] at hex
  linarith

private theorem sca_epigraph {B1 B2 B3 WRef W : MatNK(N,K)} {σSq rMin b1 b2 b3 : ℝ}
    (hB3 : B3.PosSemidef) (hWRef : WRef.PosSemidef) (hσ : 0 < σSq) (h1 : 0 < b1 + σSq)
    (h2 : 0 < b2 + σSq)
    (hr : rMin ≤ (1 / 2 : ℝ) * Real.logb 2 (b1 + σSq) + (1 / 2 : ℝ) * Real.logb 2 (b2 + σSq) -
      Real.logb 2 ((B3 * WRef).trace.re + σSq) -
      (b3 - (B3 * WRef).trace.re) / (((B3 * WRef).trace.re + σSq) * Real.log 2))
    (hl1 : b1 ≤ (B1 * W).trace.re) (hl2 : b2 ≤ (B2 * W).trace.re) (hl3 : (B3 * W).trace.re ≤ b3) :
    rMin ≤ scaLogDiff B1 B2 B3 WRef W σSq := by
  have hl1' := Real.logb_le_logb_of_le (b := 2) one_lt_two h1
    (show b1 + σSq ≤ (B1 * W).trace.re + σSq by linarith)
  have hl2' := Real.logb_le_logb_of_le (b := 2) one_lt_two h2
    (show b2 + σSq ≤ (B2 * W).trace.re + σSq by linarith)
  have hden : 0 < ((B3 * WRef).trace.re + σSq) * Real.log 2 :=
    mul_pos (add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB3 hWRef) hσ)
      (Real.log_pos one_lt_two)
  have hdiv : (B3 * (W - WRef)).trace.re / (((B3 * WRef).trace.re + σSq) * Real.log 2) ≤
      (b3 - (B3 * WRef).trace.re) / (((B3 * WRef).trace.re + σSq) * Real.log 2) := by
    apply div_le_div_of_nonneg_right _ hden.le
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re]; linarith
  rw [scaLogDiff]; linarith

/-- Equivalence between `P5.1` feasibility and epigraph `P.A` feasibility (with the repaired
$u = 3$ upper-bound direction in `A.3` and `A.4`). -/
theorem exists_appendixPA_iff_p51 (hμ : ∀ i, 0 ≤ μ i) (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) (hWRef : WRef.PosSemidef) :
    IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W ↔
      ∃ b1 b2 b3 bBar1 bBar2 bBar3, IsAppendixPAFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin
        γMin vR vT WRef W b1 b2 b3 bBar1 bBar2 bBar3 := by
  constructor
  · rintro ⟨hW, hC13, hC14, hC15⟩
    have hpos {B : MatNK(N,K)} {σSq : ℝ} (hB : B.PosSemidef) (hσ : 0 < σSq) :
        0 < (B * W).trace.re + σSq :=
      add_pos_of_nonneg_of_pos (re_trace_mul_nonneg_of_posSemidef hB hW) hσ
    refine ⟨_, _, _, _, _, _, hW, fun k ↦ ⟨hpos (posSemidef_unicastB1 _ _ _ _ k)
        (hσP k), hpos (posSemidef_unicastB2 _ _ _ _ k) (hσP k), by
        have hk := hC13 k; rwa [unicastScaRateLHS, scaLogDiff, mul_sub, Matrix.trace_sub,
        Complex.sub_re] at hk⟩,
      fun q k ↦ ⟨hpos (posSemidef_unicastB1Bar hμ _ _ _ _ k) (hσS q),
        hpos (posSemidef_unicastB2Bar hμ _ _ _ _ k) (hσS q), by
        have hqk := hC14 q k; rwa [unicastScaSecDecodeLHS, scaLogDiff, mul_sub, Matrix.trace_sub,
        Complex.sub_re] at hqk⟩,
      fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, hC15⟩
  · rintro ⟨_, _, _, _, _, _, hW, hA1, hA2, hA3, hA4, hA5⟩
    exact ⟨hW, fun k ↦ sca_epigraph (posSemidef_unicastB3 _ _ _ _ k) hWRef (hσP k) (hA1 k).1
        (hA1 k).2.1 (hA1 k).2.2 (hA3 k).1 (hA3 k).2.1 (hA3 k).2.2,
      fun q k ↦ sca_epigraph (posSemidef_unicastB3Bar hμ _ _ _ _ k) hWRef (hσS q) (hA2 q k).1
        (hA2 q k).2.1 (hA2 q k).2.2 (hA4 q k).1 (hA4 q k).2.1 (hA4 q k).2.2, hA5⟩

end P51Theorems

end UnicastDefs

end Papers.arxiv_2304_10095
