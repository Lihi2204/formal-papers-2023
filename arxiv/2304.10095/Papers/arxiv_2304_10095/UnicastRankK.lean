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
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2304_10095.UnicastActiveBeamforming
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!
# KKT Dichotomy, Repaired Rank-$K$ Tightness, and Counterexamples for Unicasting

Formalizes Proposition 3 and Appendix A KKT analysis of `arXiv:2304.10095v1` under standard Lean
axioms: KKT stationarity and dual matrices `\Pi`, `\Omega^*`, spectral dichotomy on each
diagonal block, repaired rank-$K$ tightness under simple nullspace $\mathrm{rank}(I_N - \Pi_k)
= N - 1$, joint non-vacuity on a non-degenerate $N = K = M = 2$ system, and genuine-carrier
counterexamples to the unrepaired rank-$K$ and block-diagonal uniqueness claims.

## Main declarations

* `Papers.arxiv_2304_10095.kktPiMatrix`, `Papers.arxiv_2304_10095.kktPiBlock`,
  `Papers.arxiv_2304_10095.IsUnicastP51KKT`
* `Papers.arxiv_2304_10095.kkt_eigenvalue_dichotomy`,
  `Papers.arxiv_2304_10095.unicast_p51_rank_k_of_kkt`
* `Papers.arxiv_2304_10095.unicast_rank_one_non_blockDiag_of_lift_opt`
* `Papers.arxiv_2304_10095.unicast_kkt_joint_nonvacuity`,
  `Papers.arxiv_2304_10095.errata_prop3_unique_opt_rank_two`,
  `Papers.arxiv_2304_10095.errata_prop3_exists_non_blockDiag_opt`

## Source correspondence

* Section IV.A, `arxiv.tex` lines 607–618 (`arXiv:2304.10095v1`):
  Proposition 3.
* Appendix A, `arxiv.tex` lines 901–931: KKT conditions `(41)`, `(42)`,
  and `(44)`–`(46)`, plus `(43)` for `\bm{\Pi}`.

## Formalization Notes

* Line 910: $\bm{\Pi}$ omits $\sum_{q=1}^Q$ before $\tilde{\varepsilon}_q^* \overline{\bm{G}}_q$
  and needs negative signs on the $u = 3$ multipliers (`kktPiMatrix`).
* Lines 607–614, 919–930: `P5.1` neither forces $\bm{W}^*$ to be block-diagonal
  (`errata_prop3_exists_non_blockDiag_opt`) nor guarantees $\mathrm{rank}(\bm{W}^*) = K$ without
  simple nullspace multiplicity (`errata_prop3_unique_opt_rank_two`).
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix

local notation:max "ES(" n ")" => EuclideanSpace ℂ (Fin n)
local notation:max "Mat(" m "," n ")" => Matrix (Fin m) (Fin n) ℂ
local notation:max "MatNK(" N "," K ")" => Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ

section KKTSection

variable {K M N Q : ℕ}
variable (L : ℕ) (μ : Fin K → ℝ) (hPk : Fin K → ES(N)) (gPk : Fin K → ES(M)) (hSq : Fin Q → ES(N))
  (gSq : Fin Q → ES(M)) (F : Mat(M,N)) (γMin : ℝ) (vR vT : ES(M))

/-- Aggregated KKT Lagrangian gradient matrix $\Pi$ of `P.A`. -/
noncomputable def kktPiMatrix (ε1 ε2 ε3 : Fin K → ℝ) (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ)
    (εTilde : Fin Q → ℝ) : MatNK(N,K) :=
  (∑ k, ((ε1 k : ℂ) • unicastB1 (hPk k) (gPk k) F vR k +
      (ε2 k : ℂ) • unicastB2 (hPk k) (gPk k) F vR k -
      (ε3 k : ℂ) • unicastB3 (hPk k) (gPk k) F vR k)) +
    (∑ q, ∑ k, ((εBar1 q k : ℂ) • unicastB1Bar μ (hSq q) (gSq q) F vT k +
      (εBar2 q k : ℂ) • unicastB2Bar μ (hSq q) (gSq q) F vT k -
      (εBar3 q k : ℂ) • unicastB3Bar μ (hSq q) (gSq q) F vT k)) +
    (∑ q, (εTilde q : ℂ) • unicastGBar L μ γMin (hSq q) (gSq q) F vT)

theorem kktPiMatrix_def (ε1 ε2 ε3 : Fin K → ℝ) (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ)
    (εTilde : Fin Q → ℝ) :
    kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde =
      (∑ k, ((ε1 k : ℂ) • unicastB1 (hPk k) (gPk k) F vR k +
          (ε2 k : ℂ) • unicastB2 (hPk k) (gPk k) F vR k -
          (ε3 k : ℂ) • unicastB3 (hPk k) (gPk k) F vR k)) +
        (∑ q, ∑ k, ((εBar1 q k : ℂ) • unicastB1Bar μ (hSq q) (gSq q) F vT k +
          (εBar2 q k : ℂ) • unicastB2Bar μ (hSq q) (gSq q) F vT k -
          (εBar3 q k : ℂ) • unicastB3Bar μ (hSq q) (gSq q) F vT k)) +
        (∑ q, (εTilde q : ℂ) • unicastGBar L μ γMin (hSq q) (gSq q) F vT) := by rfl

/-- $k$-th $N \times N$ diagonal block $\Pi_k$ of `kktPiMatrix`. -/
noncomputable def kktPiBlock (ε1 ε2 ε3 : Fin K → ℝ) (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ)
    (εTilde : Fin Q → ℝ) (k : Fin K) : Mat(N,N) :=
  Matrix.blockDiag
    (kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde) k

theorem kktPiBlock_def (ε1 ε2 ε3 : Fin K → ℝ) (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ)
    (εTilde : Fin Q → ℝ) (k : Fin K) :
    kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde k =
      Matrix.blockDiag
        (kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde) k := by
  rfl

/-- KKT stationarity, dual semidefiniteness, and complementary slackness for `P.A` / `P5.1`. -/
def IsUnicastP51KKT (ε1 ε2 ε3 : Fin K → ℝ) (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ)
    (εTilde : Fin Q → ℝ) (Ω W : MatNK(N,K)) : Prop :=
  (∀ k, 0 ≤ ε1 k ∧ 0 ≤ ε2 k ∧ 0 ≤ ε3 k) ∧
    (∀ q k, 0 ≤ εBar1 q k ∧ 0 ≤ εBar2 q k ∧ 0 ≤ εBar3 q k) ∧
    (∀ q, 0 ≤ εTilde q) ∧ -(1 : MatNK(N,K)) + kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT
      ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde + Ω = 0 ∧ Ω.PosSemidef ∧ (Ω * W).trace = 0

@[simp, grind =] theorem isUnicastP51KKT_iff (ε1 ε2 ε3 : Fin K → ℝ)
    (εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ) (εTilde : Fin Q → ℝ) (Ω W : MatNK(N,K)) :
    IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde Ω W ↔
      (∀ k, 0 ≤ ε1 k ∧ 0 ≤ ε2 k ∧ 0 ≤ ε3 k) ∧
        (∀ q k, 0 ≤ εBar1 q k ∧ 0 ≤ εBar2 q k ∧ 0 ≤ εBar3 q k) ∧
        (∀ q, 0 ≤ εTilde q) ∧ -(1 : MatNK(N,K)) + kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT
          ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde + Ω = 0 ∧ Ω.PosSemidef ∧ (Ω * W).trace = 0 :=
  Iff.rfl

end KKTSection

section KKTTheorems

variable {K M N Q L : ℕ} {μ : Fin K → ℝ} {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)}
  {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)} {F : Mat(M,N)} {σPkSq : Fin K → ℝ}
  {σSqSq : Fin Q → ℝ} {rMin γMin : ℝ} {vR vT : ES(M)} {ε1 ε2 ε3 : Fin K → ℝ}
  {εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ} {εTilde : Fin Q → ℝ} {Ω WRef W WStar : MatNK(N,K)}

private noncomputable def pinchLMRank (K N : ℕ) : MatNK(N,K) →ₗ[ℂ] MatNK(N,K) where
  toFun := pinchBlockDiag
  map_add' _ _ := by
    ext ⟨_, i⟩ ⟨_, j⟩; by_cases h : i = j <;> simp [pinchBlockDiag_def, blockDiagonal_apply, h]
  map_smul' _ _ := by
    ext ⟨_, i⟩ ⟨_, j⟩; by_cases h : i = j <;> simp [pinchBlockDiag_def, blockDiagonal_apply, h]

/-- The aggregated KKT gradient matrix `kktPiMatrix` is block-diagonal. -/
theorem kktPiMatrix_eq_blockDiagonal :
    kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde =
      Matrix.blockDiagonal (kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
        εBar1 εBar2 εBar3 εTilde) := by
  symm
  have hblk : Matrix.blockDiagonal (kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
        εBar1 εBar2 εBar3 εTilde) =
      pinchLMRank K N (kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
        εBar1 εBar2 εBar3 εTilde) := by
    change _ = pinchBlockDiag _
    rw [pinchBlockDiag_def]
    congr 1
  rw [hblk]
  simp only [kktPiMatrix_def, map_add, map_sum, map_sub, map_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rcases pinchBlockDiag_unicastBp (hPk k) (gPk k) F vR k with ⟨h3, h1, h2⟩
      change (ε1 k : ℂ) • pinchBlockDiag _ + (ε2 k : ℂ) • pinchBlockDiag _ -
        (ε3 k : ℂ) • pinchBlockDiag _ = _; rw [h1, h2, h3]
  · exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rcases pinchBlockDiag_unicastBs μ (hSq q) (gSq q) F vT k with ⟨h3, h1, h2⟩
      change (εBar1 q k : ℂ) • pinchBlockDiag _ + (εBar2 q k : ℂ) • pinchBlockDiag _ -
        (εBar3 q k : ℂ) • pinchBlockDiag _ = _; rw [h1, h2, h3]
  · exact Finset.sum_congr rfl fun q _ ↦ by
      change (εTilde q : ℂ) • pinchBlockDiag _ = _
      rw [pinchBlockDiag_unicastGBar]

/-- Under KKT stationarity, the dual slack matrix $\Omega^*$ is block-diagonal with blocks
$I_N - \Pi_k$. -/
theorem kkt_omega_eq_blockDiagonal (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT
    ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde Ω W) :
    Ω = Matrix.blockDiagonal fun k ↦ (1 : Mat(N,N)) -
      kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde k := by
  have hΩ : Ω = 1 - kktPiMatrix L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde := by
    rw [← sub_eq_zero]; convert hKKT.2.2.2.1 using 1; abel
  rw [hΩ, ← Matrix.blockDiagonal_one, kktPiMatrix_eq_blockDiagonal, ← Matrix.blockDiagonal_sub]
  rfl

/-- Every diagonal block $I_N - \Pi_k$ of the KKT dual matrix is positive semidefinite. -/
theorem posSemidef_one_sub_kktPiBlock (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT
    ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde Ω W) (k : Fin K) :
    ((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde k).PosSemidef := by
  have hblk := posSemidef_blockDiag hKKT.2.2.2.2.1 k
  rwa [kkt_omega_eq_blockDiagonal hKKT, Matrix.blockDiag_blockDiagonal] at hblk

/-- Every diagonal block $\Pi_k$ is Hermitian. -/
theorem isHermitian_kktPiBlock (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT
    ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde Ω W) (k : Fin K) :
    (kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde k).IsHermitian := by
  convert Matrix.isHermitian_one.sub (posSemidef_one_sub_kktPiBlock hKKT k).isHermitian using 1
  abel

/-- Complementary slackness decouples blockwise into $\mathrm{Tr}((I_N - \Pi_k) W_k) = 0$. -/
theorem trace_one_sub_kktPiBlock_mul_blockDiag_eq_zero
    (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
      Ω W) (hW : W.PosSemidef) (k : Fin K) :
    (((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
        εTilde k) * Matrix.blockDiag W k).trace = 0 := by
  have hre : ∑ j, ((((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
      εBar1 εBar2 εBar3 εTilde j) * Matrix.blockDiag W j).trace).re = 0 := by
    rw [← Complex.re_sum, ← trace_blockDiagonal_mul_eq_sum_blockDiag,
      ← kkt_omega_eq_blockDiagonal hKKT, hKKT.2.2.2.2.2, Complex.zero_re]
  have hnn := fun j ↦ trace_mul_nonneg_of_posSemidef (posSemidef_one_sub_kktPiBlock hKKT j)
    (posSemidef_blockDiag hW j)
  exact Complex.ext ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    (Complex.nonneg_iff.mp (hnn j)).1).mp hre k (Finset.mem_univ k))
    (Complex.nonneg_iff.mp (hnn k)).2.symm

/-- Two positive semidefinite complex matrices with zero trace product have zero matrix product. -/
theorem mul_eq_zero_of_posSemidef_trace_eq_zero {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  rcases Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB with ⟨m, v, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  have hre : ∑ i, (star (v i) ⬝ᵥ (A *ᵥ v i)).re = 0 := by
    have hs := congr_arg Complex.re htr; rw [Complex.re_sum, Complex.zero_re] at hs
    simpa only [trace_mul_vecMulVec] using hs
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ (A *ᵥ v i) := fun i ↦ hA.dotProduct_mulVec_nonneg (v i)
  have hz : ∀ i, star (v i) ⬝ᵥ (A *ᵥ v i) = 0 := fun i ↦ Complex.ext
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (Complex.nonneg_iff.mp (hnn j)).1).mp hre i (Finset.mem_univ i))
    (Complex.nonneg_iff.mp (hnn i)).2.symm
  rw [Matrix.mul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmv : A * Matrix.vecMulVec (v i) (star (v i)) =
      Matrix.vecMulVec (A *ᵥ v i) (star (v i)) := by
    ext r s; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  rw [hmv, hA.dotProduct_mulVec_zero_iff.mp (hz i)]; ext r s; simp

/-- Complementary slackness $\mathrm{Tr}(A B) = 0$ for PSD $N \times N$ matrices forces
$\mathrm{rank}(B) + \mathrm{rank}(A) \le N$. -/
theorem rank_add_rank_le_of_posSemidef_trace_eq_zero {A B : Mat(N,N)} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (htr : (A * B).trace = 0) : B.rank + A.rank ≤ N := by
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [Matrix.mulVec_mulVec, mul_eq_zero_of_posSemidef_trace_eq_zero hA hB htr]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun ℂ] at hrn
  have hle := Submodule.finrank_mono hsub; rw [Matrix.rank, Matrix.rank]; omega

private theorem one_le_rk {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ} (hB : B ≠ 0) :
    1 ≤ B.rank := by
  classical
  by_contra hlt
  have hbot : LinearMap.range B.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.rank] at hlt; omega)
  apply hB; ext i j
  have hmem : B *ᵥ Pi.single j 1 ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congr_fun hmem i

/-- Rank of a block-diagonal matrix equals the sum of the ranks of its diagonal blocks. -/
theorem rank_blockDiagonal (M : Fin K → Mat(N,N)) :
    (Matrix.blockDiagonal M).rank = ∑ k, (M k).rank := by
  have hmv (x : Fin N × Fin K → ℂ) (k : Fin K) :
      (fun r ↦ (Matrix.blockDiagonal M *ᵥ x) (r, k)) = M k *ᵥ fun r ↦ x (r, k) :=
    funext (blockDiagonal_mulVec_apply M x k)
  let e : LinearMap.range (Matrix.blockDiagonal M).mulVecLin ≃ₗ[ℂ]
      ∀ k, LinearMap.range (M k).mulVecLin :=
    { toFun := fun y k ↦ ⟨fun r ↦ y.1 (r, k), let ⟨x, hx⟩ := y.2
        ⟨fun r ↦ x (r, k), by rw [← hx]; exact (hmv x k).symm⟩⟩
      invFun := fun f ↦ ⟨fun p ↦ (f p.2).1 p.1, ⟨fun p ↦ Classical.choose (f p.2).2 p.1, by
        ext ⟨r, k⟩
        exact (congr_fun (hmv _ k) r).trans (congr_fun (Classical.choose_spec (f k).2) r)⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  rw [Matrix.rank, LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]; rfl

private theorem kkt_block_spectral {piK Wk : Mat(N,N)} (hPi : piK.IsHermitian)
    (hΩk : (1 - piK).PosSemidef) (hWk : Wk.PosSemidef) (hWne : Wk ≠ 0)
    (htr : ((1 - piK) * Wk).trace = 0) :
    (1 - piK).rank < N ∧ (∀ i, hPi.eigenvalues i ≤ 1) ∧ ∃ i, hPi.eigenvalues i = 1 := by
  have hrkW := one_le_rk hWne
  have hrksum := rank_add_rank_le_of_posSemidef_trace_eq_zero hΩk hWk htr
  refine ⟨by omega, fun i ↦ ?_, ?_⟩
  · have hnn := hΩk.re_dotProduct_nonneg (hPi.eigenvectorBasis i).ofLp
    have hnorm : star (hPi.eigenvectorBasis i).ofLp ⬝ᵥ (hPi.eigenvectorBasis i).ofLp = 1 := by
      have hin : ⟪hPi.eigenvectorBasis i, hPi.eigenvectorBasis i⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hPi.eigenvectorBasis.orthonormal.norm_eq_one i]; simp
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hin
    have heig := hPi.eigenvalues_eq i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub,
      show RCLike.re (star (hPi.eigenvectorBasis i).ofLp ⬝ᵥ (hPi.eigenvectorBasis i).ofLp) = 1
        by rw [hnorm]; simp] at hnn
    linarith
  · have hni : ¬Function.Injective (1 - piK).mulVec := fun hinj ↦ by
      have heq := Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      rw [Fintype.card_fin] at heq; omega
    have hmem : (1 : ℝ) ∈ spectrum ℝ piK :=
      spectrum.mem_iff.mpr (mt Matrix.mulVec_injective_iff_isUnit.mpr (by simpa using hni))
    rwa [hPi.spectrum_real_eq_range_eigenvalues] at hmem

/-- Blockwise spectral KKT dichotomy: for positive $r_{\min} > 0$, each $\Pi_k$ has largest
eigenvalue equal to $1$ and $I_N - \Pi_k$ is singular. -/
theorem kkt_eigenvalue_dichotomy (hrMin : 0 < rMin) (hWRef : WRef.PosSemidef)
    (hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef W)
    (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde Ω W) (k : Fin K) (hσk : 0 < σPkSq k) :
    ((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
        εTilde k).rank < N ∧ (∀ i, (isHermitian_kktPiBlock hKKT k).eigenvalues i ≤ 1) ∧
      (∃ i, (isHermitian_kktPiBlock hKKT k).eigenvalues i = 1) := by
  have hF := (isUnicastP51Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hFeas
  exact kkt_block_spectral (isHermitian_kktPiBlock hKKT k) (posSemidef_one_sub_kktPiBlock hKKT k)
    (posSemidef_blockDiag hF.1 k)
    (blockDiag_ne_zero_of_isUnicastP51Feasible hrMin hWRef hFeas k hσk)
    (trace_one_sub_kktPiBlock_mul_blockDiag_eq_zero hKKT hF.1 k)

/-- Rank-$K$ active beamforming extraction under KKT stationarity and simple nullspace
$\mathrm{rank}(I_N - \Pi_k) = N - 1$ for every $k$: each diagonal block has rank $1$, the
block-pinched optimal solution `pinchBlockDiag WStar` has rank $K$, and it admits an exact
rank-$1$-per-user active beamformer decomposition `unicastLift wStar`. -/
theorem unicast_p51_rank_k_of_kkt (hσP : ∀ k, 0 < σPkSq k) (hrMin : 0 < rMin)
    (hWRef : WRef.PosSemidef)
    (hOpt : IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WStar)
    (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde Ω WStar)
    (hSimple : ∀ k, ((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
      εBar1 εBar2 εBar3 εTilde k).rank = N - 1) :
    (∀ k, (Matrix.blockDiag WStar k).rank = 1) ∧
      IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
        (pinchBlockDiag WStar) ∧ (pinchBlockDiag WStar).rank = K ∧
      ∃ wStar : Fin K → ES(N), pinchBlockDiag WStar = unicastLift wStar ∧
        unicastTotalPower wStar = (WStar.trace).re := by
  have hOpt' := (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt
  have hFeas' := (isUnicastP51Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt'.1
  have hrk1 : ∀ k, (Matrix.blockDiag WStar k).rank = 1 := fun k ↦ by
    have := one_le_rk (blockDiag_ne_zero_of_isUnicastP51Feasible hrMin hWRef hOpt'.1 k (hσP k))
    have := rank_add_rank_le_of_posSemidef_trace_eq_zero (posSemidef_one_sub_kktPiBlock hKKT k)
      (posSemidef_blockDiag hFeas'.1 k)
      (trace_one_sub_kktPiBlock_mul_blockDiag_eq_zero hKKT hFeas'.1 k)
    have := hSimple k; omega
  have hrkK : (pinchBlockDiag WStar).rank = K := by
    rw [pinchBlockDiag_def, rank_blockDiagonal]; simp [hrk1]
  choose wStar hwStar using fun k ↦
    exists_vec_of_posSemidef_rank_le_one (posSemidef_blockDiag hFeas'.1 k) (by rw [hrk1 k])
  have hlift : pinchBlockDiag WStar = unicastLift wStar := by
    rw [pinchBlockDiag_def, unicastLift_def]; congr 1; exact funext hwStar
  refine ⟨hrk1, isUnicastP51Optimal_pinchBlockDiag hOpt, hrkK, wStar, hlift, ?_⟩
  rw [← re_trace_unicastLift, ← hlift, trace_pinchBlockDiag]

/-- Whenever `unicastLift wStar` is optimal for `P5.1` with at least two nonzero user beamformers,
the rank-$1$ matrix `vecOuter (∑ k, blockEmbedVec k (wStar k))` has identical diagonal blocks, is
also `P5.1`-optimal, has rank $1$, and is not block-diagonal. -/
theorem unicast_rank_one_non_blockDiag_of_lift_opt (hK : 2 ≤ K) {wStar : Fin K → ES(N)}
    (hwNe : ∀ k, wStar k ≠ 0)
    (hOpt : IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
      (unicastLift wStar)) :
    let u : Fin N × Fin K → ℂ := ∑ k, blockEmbedVec k (wStar k)
    let WAlt : MatNK(N,K) := vecOuter u
    IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef WAlt ∧
      WAlt ≠ pinchBlockDiag WAlt ∧ WAlt.rank = 1 := by
  intro u WAlt
  have hu_apply (r : Fin N) (k : Fin K) : u (r, k) = wStar k r := by
    change (∑ j : Fin K, blockEmbedVec j (wStar j)) (r, k) = wStar k r
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp
  have hpinch : pinchBlockDiag WAlt = unicastLift wStar := by
    ext ⟨r, i⟩ ⟨s, j⟩; by_cases hij : i = j
    · subst hij; simp [WAlt, vecOuter_apply, hu_apply, pinchBlockDiag_def, blockDiagonal_apply,
        Matrix.blockDiag_apply, unicastLift_def]
    · simp [pinchBlockDiag_def, unicastLift_def, blockDiagonal_apply, hij]
  have hOpt' := (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt
  have hFeas : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
      WAlt := by
    rcases (isUnicastP51Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOpt'.1 with
      ⟨_, hC13, hC14, hC15⟩
    rw [isUnicastP51Feasible_iff]
    refine ⟨posSemidef_vecOuter u, fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
    · rw [← unicastScaRateLHS_pinchBlockDiag, hpinch]
      exact hC13 k
    · rw [← unicastScaSecDecodeLHS_pinchBlockDiag, hpinch]
      exact hC14 q k
    · rw [← trace_mul_pinchBlockDiag
        (pinchBlockDiag_unicastGBar L μ γMin (hSq q) (gSq q) F vT) WAlt, hpinch]
      exact hC15 q
  have hOptAlt : IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT WRef
      WAlt :=
    (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hFeas, fun W hW ↦ by
      rw [← trace_pinchBlockDiag WAlt, hpinch]; exact hOpt'.2 W hW⟩
  let k0 : Fin K := ⟨0, by omega⟩
  let k1 : Fin K := ⟨1, by omega⟩
  have hk01 : k0 ≠ k1 := by intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
  have hne0 : ∃ r0, wStar k0 r0 ≠ 0 := by
    by_contra h; push Not at h; exact hwNe k0 (by ext r; exact h r)
  have hne1 : ∃ r1, wStar k1 r1 ≠ 0 := by
    by_contra h; push Not at h; exact hwNe k1 (by ext r; exact h r)
  rcases hne0 with ⟨r0, hr0⟩; rcases hne1 with ⟨r1, hr1⟩
  have hnot_bd : WAlt ≠ pinchBlockDiag WAlt := fun heq ↦ by
    have h0 := congr_fun (congr_fun heq (r0, k0)) (r1, k1)
    simp only [WAlt, vecOuter_apply, hu_apply, hpinch, unicastLift_def, blockDiagonal_apply,
      hk01, ↓reduceIte, mul_eq_zero, star_eq_zero] at h0
    rcases h0 with h | h <;> contradiction
  have hrk : WAlt.rank = 1 := by
    have hrk_le : WAlt.rank ≤ 1 := rank_vecOuter_le_one u
    have hnz : WAlt ≠ 0 := fun hz ↦ by
      have h0 := congr_fun (congr_fun hz (r0, k0)) (r0, k0)
      simp [WAlt, vecOuter_apply, hu_apply, hr0] at h0
    have hrk_ge := one_le_rk hnz
    omega
  exact ⟨hOptAlt, hnot_bd, hrk⟩

end KKTTheorems

/-! ### Genuine-Carrier Joint Non-Vacuity and Counterexamples -/

private theorem sr_half_pi {M : ℕ} : IsStarRisFeasible (fun _ : Fin M ↦ (1 / 2 : ℝ))
    (fun _ : Fin M ↦ (1 / 2 : ℝ)) (fun _ : Fin M ↦ (0 : ℝ)) (fun _ : Fin M ↦ Real.pi / 2) := by
  have hpi := Real.pi_pos
  rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff, isEnergySplitting_iff,
    isPhaseCorrelated_iff]
  exact ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨le_rfl, by linarith, by positivity, by linarith⟩,
    fun _ ↦ by norm_num, fun _ ↦ by simp⟩

private theorem casc_half_pi {M : ℕ} (g : ES(M)) :
    cascadedVec g ((Real.sqrt 2 : ℂ) • (1 : Mat(M,M)))
        (starRisCoeffVec (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ))) = g ∧
      cascadedVec g ((Real.sqrt 2 : ℂ) • (1 : Mat(M,M)))
        (starRisCoeffVec (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ Real.pi / 2)) = (-I) • g := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hscR : (Real.sqrt 2 : ℂ) * starRisCoeff (1 / 2) 0 = 1 := by rw [starRisCoeff_def]; simp
  have hscT : (Real.sqrt 2 : ℂ) * starRisCoeff (1 / 2) (Real.pi / 2) = I := by
    rw [starRisCoeff_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    rw [← mul_assoc, hsq, one_mul]
  have hmat {θ : ℝ} {c : ℂ} (hc : (Real.sqrt 2 : ℂ) * starRisCoeff (1 / 2) θ = c) :
      passiveMatrix (starRisCoeffVec (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ θ)) *
        ((Real.sqrt 2 : ℂ) • (1 : Mat(M,M))) = c • 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.mul_smul, passiveMatrix_apply_same, starRisCoeffVec_apply] using hc
    · simp [passiveMatrix_def, hij]
  refine ⟨?_, ?_⟩
  · rw [cascadedVec_def, hmat hscR, one_smul, conjTranspose_one]; ext; simp
  · rw [cascadedVec_def, hmat hscT, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_I]; ext; simp

private theorem half_eye_psd {α β : ℕ} :
    ((1 / 2 : ℂ) • (1 : Matrix (Fin α × Fin β) (Fin α × Fin β) ℂ)).PosSemidef := by
  rw [show (1 / 2 : ℂ) • (1 : Matrix (Fin α × Fin β) (Fin α × Fin β) ℂ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin α × Fin β) (Fin α × Fin β) ℂ) by ext; simp [Complex.real_smul]]
  exact Matrix.PosSemidef.one.smul (by norm_num)

private theorem c1_re_tr (u : ES(2)) (W : MatNK(2,1)) :
    ((vecOuter (blockEmbedVec (0 : Fin 1) u) * W).trace).re =
      ((u 0 * star (u 0)) * W (0, 0) (0, 0) + (u 1 * star (u 0)) * W (0, 0) (1, 0) +
        (u 0 * star (u 1)) * W (1, 0) (0, 0) + (u 1 * star (u 1)) * W (1, 0) (1, 0)).re := by
  rw [re_trace_vecOuter_blockEmbedVec_mul]; simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, vecOuter_apply, Matrix.blockDiag_apply, Fin.sum_univ_two]; congr 1; ring

private theorem c1_c15_01 (hS gS : Fin 3 → ES(2)) (W : MatNK(2,1))
    (hh : hS = ![WithLp.toLp 2 ![40, 0], WithLp.toLp 2 ![0, 40], WithLp.toLp 2 ![1, 0]])
    (hg : gS = ![WithLp.toLp 2 ![(3 / 5 : ℂ) * I, 0], WithLp.toLp 2 ![0, (3 / 5 : ℂ) * I],
      WithLp.toLp 2 ![0, -1]]) (q : Fin 3) :
    ((unicastGBar 50 (fun _ ↦ (1 / 100 : ℝ)) 1 (hS q) (gS q) ((Real.sqrt 2 : ℂ) • 1)
        (starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ Real.pi / 2)) * W).trace).re = match q with
      | 0 => 2 * (W (0, 0) (0, 0)).re | 1 => 2 * (W (1, 0) (1, 0)).re
      | 2 => 50 * ((vecOuter (blockEmbedVec (0 : Fin 1) ((-I) • gS 2)) * W).trace).re -
          (1 / 100 : ℝ) * ((vecOuter (blockEmbedVec (0 : Fin 1) (hS 2)) * W).trace).re := by
  rw [unicastGBar_def, unicastRBarAll_def, unicastHBarAll_def, Fin.sum_univ_one, Fin.sum_univ_one,
    rqBarVec_def, dqBarVec_def, (casc_half_pi (gS q)).2, sub_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.sub_re]; norm_num
  fin_cases q
  · rw [c1_re_tr, c1_re_tr]; subst hh; subst hg; simp [Complex.mul_re]; norm_num; ring
  · rw [c1_re_tr, c1_re_tr]; subst hh; subst hg; simp [Complex.mul_re]; norm_num; ring
  · simp

private theorem c1_off_z {B1 B2 W : MatNK(2,1)} {x : ℝ} (hB1P : B1.PosSemidef)
    (hB2P : B2.PosSemidef) (hW : W.PosSemidef) (h1 : (B1 * W).trace.re = 1 + 2 * x)
    (h2 : (B2 * W).trace.re = 1 - 2 * x) (hR : 1 ≤ (1 / 2 : ℝ) * Real.logb 2 ((B1 * W).trace.re + 1)
      + (1 / 2 : ℝ) * Real.logb 2 ((B2 * W).trace.re + 1)) : x = 0 := by
  have hp1 : 0 < 2 + 2 * x := by linarith [re_trace_mul_nonneg_of_posSemidef hB1P hW]
  have hp2 : 0 < 2 - 2 * x := by linarith [re_trace_mul_nonneg_of_posSemidef hB2P hW]
  rw [h1, h2, show 1 + 2 * x + 1 = 2 + 2 * x by ring, show 1 - 2 * x + 1 = 2 - 2 * x by ring] at hR
  have hge2 : (2 : ℝ) ≤ Real.logb 2 ((2 + 2 * x) * (2 - 2 * x)) := by
    rw [Real.logb_mul hp1.ne' hp2.ne']; linarith
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  have hle := (Real.logb_le_logb one_lt_two (by norm_num : (0 : ℝ) < 4)
    (mul_pos hp1 hp2)).mp (by linarith)
  nlinarith

/-- Counterexample showing `P5.1` can have a unique block-diagonal KKT optimal solution of rank
$2 > K = 1$ (with $\Pi_0 = I_2$ failing simple nullspace multiplicity) when the simple-nullspace
assumption fails. -/
theorem errata_prop3_unique_opt_rank_two :
    ∃ (βR βT θR θT : Fin 2 → ℝ) (hPk : Fin 1 → ES(2)) (gPk : Fin 1 → ES(2))
      (hSq : Fin 3 → ES(2)) (gSq : Fin 3 → ES(2)) (F : Mat(2,2)) (WStar : MatNK(2,1)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧
      IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        1 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) WStar WStar ∧
      (∀ W, IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1)
        (fun _ ↦ 1) 1 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) WStar W → W = WStar) ∧
      (∃ (ε1 ε2 ε3 : Fin 1 → ℝ) (εBar1 εBar2 εBar3 : Fin 3 → Fin 1 → ℝ) (εTilde : Fin 3 → ℝ)
        (Ω : MatNK(2,1)),
        IsUnicastP51KKT 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
          Ω WStar ∧
        ∀ k, kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
          k = 1) ∧
      WStar = pinchBlockDiag WStar ∧ WStar.rank = 2 := by
  let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2; let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR : Fin 2 → ℝ := fun _ ↦ 0; let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  let hP : Fin 1 → ES(2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let gP : Fin 1 → ES(2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let hS : Fin 3 → ES(2) := ![WithLp.toLp 2 ![40, 0], WithLp.toLp 2 ![0, 40], WithLp.toLp 2 ![1, 0]]
  let gS : Fin 3 → ES(2) :=
    ![WithLp.toLp 2 ![(3 / 5 : ℂ) * I, 0], WithLp.toLp 2 ![0, (3 / 5 : ℂ) * I],
      WithLp.toLp 2 ![0, -1]]
  let F : Mat(2,2) := (Real.sqrt 2 : ℂ) • 1; let WS : MatNK(2,1) := (1 / 2 : ℂ) • 1
  have hcR := (casc_half_pi (gP 0)).1; have hcT (q : Fin 3) := (casc_half_pi (gS q)).2
  have hb3p (h g : ES(2)) : unicastB3 (K := 1) h g F (starRisCoeffVec βR θR) 0 = 0 := by
    rw [unicastB3_def, unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter, unicastR_def,
      rpVec_def, erase_blockDiagonal_vecOuter]
    ext ⟨_, i⟩ ⟨_, j⟩; fin_cases i; fin_cases j; simp
  have hb3s (h g : ES(2)) :
      unicastB3Bar (fun _ : Fin 1 ↦ (1 / 100 : ℝ)) h g F (starRisCoeffVec βT θT) 0 = 0 := by
    simp [unicastB3Bar_def, unicastDBar_def, unicastRBar_def, Finset.univ_unique]
  have htr (W : MatNK(2,1)) : (W.trace).re = (W (0, 0) (0, 0)).re + (W (1, 0) (1, 0)).re := by
    simp [Matrix.trace, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  have hre_eye (u : ES(2)) : ((vecOuter (blockEmbedVec (0 : Fin 1) u) * WS).trace).re =
      (1 / 2 : ℝ) * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
    rw [c1_re_tr]
    simp [WS, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc15 (W : MatNK(2,1)) (q : Fin 3) := c1_c15_01 hS gS W rfl rfl q
  have hfeas : IsUnicastP51Feasible 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F (fun _ ↦ 1)
      (fun _ ↦ 1) 1 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) WS WS := by
    have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
    have h1_ge {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
        (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (a + 1) + (1 / 2 : ℝ) * Real.logb 2 (b + 1) := by
      have l1 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ a + 1)
      have l2 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ b + 1)
      rw [hl2] at l1 l2; linarith
    rw [isUnicastP51Feasible_iff]
    refine ⟨half_eye_psd, fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
    · cases Fin.eq_zero k
      rw [unicastScaRateLHS_self, unicastExactRateLHS_def, unicastB1_def, unicastB2_def, hb3p]
      simp only [add_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, zero_add, Real.logb_one,
        sub_zero, unicastH1_def, unicastH2_def, dpVec_def, rpVec_def, blockEmbedVec_add,
        blockEmbedVec_sub]
      rw [show cascadedVec (gP 0) F (starRisCoeffVec βR θR) = gP 0 from hcR, hre_eye, hre_eye]
      simp [hP, gP]; norm_num [hl2]
    · cases Fin.eq_zero k
      rw [unicastScaSecDecodeLHS_self, unicastExactSecDecodeLHS_def, unicastB1Bar_def,
        unicastB2Bar_def, hb3s]
      simp only [add_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, zero_add, Real.logb_one,
        sub_zero, unicastH1Bar_def, unicastH2Bar_def, dqBarVec_def, rqBarVec_def,
        blockEmbedVec_add, blockEmbedVec_sub]
      rw [show cascadedVec (gS q) F (starRisCoeffVec βT θT) = (-I) • gS q from hcT q,
        hre_eye, hre_eye]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      have h40m : (1 : ℝ) ≤ 1 / 2 * ‖(40 : ℂ) + -(I * (3 / 5 * I))‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      have h40p : (1 : ℝ) ≤ 1 / 2 * ‖(40 : ℂ) + I * (3 / 5 * I)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      fin_cases q
      · exact h1_ge (by simpa [hS, gS] using h40m) (by simpa [hS, gS] using h40p)
      · exact h1_ge (by simpa [hS, gS] using h40m) (by simpa [hS, gS] using h40p)
      · simp [hS, gS]; norm_num [hl2]
    · rw [one_mul, hc15 WS q]; fin_cases q <;>
        [simp [WS]; simp [WS]; (dsimp; rw [hre_eye, hre_eye]; simp [hS, gS]; norm_num)]
  have htrS : (WS.trace).re = 1 := by rw [htr WS]; simp [WS]; norm_num
  have h0_num : (50 : ℝ) * (3 / 5 * (3 / 5)) - 100⁻¹ * (40 * 40) = 2 := by norm_num
  have hG0 : unicastGBar 50 (fun _ : Fin 1 ↦ (1 / 100 : ℝ)) 1 (hS 0) (gS 0) F
      (starRisCoeffVec βT θT) = Matrix.blockDiagonal ![Matrix.diagonal ![(2 : ℂ), 0]] := by
    rw [unicastGBar_def, unicastRBarAll_def, unicastHBarAll_def, Fin.sum_univ_one, Fin.sum_univ_one,
      rqBarVec_def, dqBarVec_def, hcT 0]
    ext ⟨r, i⟩ ⟨s, j⟩; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
      simp [hS, gS, vecOuter_apply, blockDiagonal_apply, Complex.ext_iff, h0_num]
  have hG1 : unicastGBar 50 (fun _ : Fin 1 ↦ (1 / 100 : ℝ)) 1 (hS 1) (gS 1) F
      (starRisCoeffVec βT θT) = Matrix.blockDiagonal ![Matrix.diagonal ![(0 : ℂ), 2]] := by
    rw [unicastGBar_def, unicastRBarAll_def, unicastHBarAll_def, Fin.sum_univ_one, Fin.sum_univ_one,
      rqBarVec_def, dqBarVec_def, hcT 1]
    ext ⟨r, i⟩ ⟨s, j⟩; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
      simp [hS, gS, vecOuter_apply, blockDiagonal_apply, Complex.ext_iff, h0_num]
  have hPi : kktPiMatrix 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F 1
      (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) 0 0 0 0 0 0 ![1 / 2, 1 / 2, 0] = 1 := by
    rw [kktPiMatrix_def]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero, sub_zero,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [hG0, hG1]
    ext ⟨r, i⟩ ⟨s, j⟩; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
      simp [blockDiagonal_apply]
  refine ⟨βR, βT, θR, θT, hP, gP, hS, gS, F, WS, ?_, ?_, ?_, sr_half_pi,
    (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hfeas, fun W hW ↦ by
      rw [isUnicastP51Feasible_iff] at hW
      have h0 := hW.2.2.2 0; rw [hc15 W 0, one_mul] at h0
      have h1 := hW.2.2.2 1; rw [hc15 W 1, one_mul] at h1; rw [htrS, htr W]; linarith⟩,
    fun W hOptW ↦ ?_,
    ⟨0, 0, 0, 0, 0, 0, ![1 / 2, 1 / 2, 0], 0,
      (isUnicastP51KKT_iff ..).mpr ⟨fun _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩,
        fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩, fun q ↦ by fin_cases q <;> norm_num,
        by rw [hPi]; simp, Matrix.PosSemidef.zero, by simp⟩,
      fun k ↦ by
        cases Fin.eq_zero k; rw [kktPiBlock_def, hPi]
        ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.blockDiag_apply]⟩,
    by ext ⟨r, i⟩ ⟨s, j⟩; fin_cases i; fin_cases j
       simp [pinchBlockDiag_def, blockDiagonal_apply, Matrix.blockDiag_apply], ?_⟩
  · intro k; cases Fin.eq_zero k
    exact ⟨fun h ↦ by simpa [hP] using congr_arg (fun v : ES(2) ↦ v 0) h,
      fun h ↦ by simpa [gP] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
  · intro q; fin_cases q
    · exact ⟨fun h ↦ by simpa [hS] using congr_arg (fun v : ES(2) ↦ v 0) h,
        fun h ↦ by simpa [gS] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [hS] using congr_arg (fun v : ES(2) ↦ v 1) h,
        fun h ↦ by simpa [gS] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
    · exact ⟨fun h ↦ by simpa [hS] using congr_arg (fun v : ES(2) ↦ v 0) h,
        fun h ↦ by simpa [gS] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [F] at h0
  · rw [isUnicastP51Optimal_iff] at hOptW
    have hOptW1 := (isUnicastP51Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hOptW.1
    have h0 := hOptW1.2.2.2 0; rw [hc15 W 0, one_mul] at h0
    have h1 := hOptW1.2.2.2 1; rw [hc15 W 1, one_mul] at h1
    have htle := hOptW.2 WS hfeas; rw [htrS, htr W] at htle
    have hHerm := hOptW1.1.isHermitian.eq
    have him (a : Fin 2) : (W (a, 0) (a, 0)).im = 0 := by
      have h : -(W (a, 0) (a, 0)).im = (W (a, 0) (a, 0)).im := by
        simpa [Matrix.conjTranspose_apply, Complex.ext_iff] using
          congr_fun (congr_fun hHerm (a, 0)) (a, 0)
      linarith
    have h00 : W (0, 0) (0, 0) = (1 / 2 : ℂ) :=
      Complex.ext (by simp; linarith) (by simpa using him 0)
    have h11 : W (1, 0) (1, 0) = (1 / 2 : ℂ) :=
      Complex.ext (by simp; linarith) (by simpa using him 1)
    have h10 : W (1, 0) (0, 0) = star (W (0, 0) (1, 0)) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hHerm (1, 0)) (0, 0)).symm
    have hC13 := hOptW1.2.1 0
    rw [unicastScaRateLHS_def, unicastB1_def, unicastB2_def, hb3p, unicastH1_def, unicastH2_def,
      dpVec_def, rpVec_def, hcR, blockEmbedVec_add, blockEmbedVec_sub] at hC13
    simp only [add_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, zero_add, Real.logb_one,
      zero_div, sub_zero] at hC13
    have hre01 : (W (0, 0) (1, 0)).re = 0 := c1_off_z (posSemidef_vecOuter _)
      (posSemidef_vecOuter _) hOptW1.1
      (by rw [c1_re_tr]; simp [hP, gP, h00, h11, h10]; ring)
      (by rw [c1_re_tr]; simp [hP, gP, h00, h11, h10]; ring) hC13
    have hC14 := hOptW1.2.2.1 2 0
    rw [unicastScaSecDecodeLHS_def, unicastB1Bar_def, unicastB2Bar_def, hb3s, unicastH1Bar_def,
      unicastH2Bar_def, dqBarVec_def, rqBarVec_def, hcT 2, blockEmbedVec_add,
      blockEmbedVec_sub] at hC14
    simp only [add_zero, zero_mul, Matrix.trace_zero, Complex.zero_re, zero_add, Real.logb_one,
      zero_div, sub_zero] at hC14
    have him01 : (W (0, 0) (1, 0)).im = 0 := neg_eq_zero.mp (c1_off_z (posSemidef_vecOuter _)
      (posSemidef_vecOuter _) hOptW1.1
      (by rw [c1_re_tr]; simp [hS, gS, h00, h11, h10, Complex.mul_re]; ring)
      (by rw [c1_re_tr]; simp [hS, gS, h00, h11, h10, Complex.mul_re]; ring) hC14)
    have h01 : W (0, 0) (1, 0) = 0 := Complex.ext hre01 him01
    have h10' : W (1, 0) (0, 0) = 0 := by simpa [h01] using h10
    ext ⟨r, i⟩ ⟨s, j⟩; fin_cases i; fin_cases j; fin_cases r <;> fin_cases s <;>
      simp [WS, h00, h11, h01, h10']
  · have hinj : Function.Injective WS.mulVec := fun x y hxy ↦ by
      ext p; simpa [WS, Matrix.smul_mulVec] using congr_fun hxy p
    rw [Matrix.rank_of_isUnit WS (Matrix.mulVec_injective_iff_isUnit.mp hinj)]; simp

private theorem rk_diag2_one {a : ℂ} (ha : a ≠ 0) :
    (Matrix.diagonal ![a, (0 : ℂ)]).rank = 1 := by
  have hsub : LinearMap.range (Matrix.diagonal ![a, (0 : ℂ)]).mulVecLin ≤
      Submodule.span ℂ {![(1 : ℂ), 0]} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨a * x 0, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hrk_le : (Matrix.diagonal ![a, (0 : ℂ)]).rank ≤ 1 := by
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hsub).trans
      (finrank_span_singleton (fun h ↦ by simpa using congr_fun h 0)).le
  have hnz : Matrix.diagonal ![a, (0 : ℂ)] ≠ 0 := fun h ↦
    ha (by simpa using congr_fun (congr_fun h 0) 0)
  have hrk_ge := one_le_rk hnz
  omega

private theorem rk_diag2_one' {b : ℂ} (hb : b ≠ 0) :
    (Matrix.diagonal ![(0 : ℂ), b]).rank = 1 := by
  have hsub : LinearMap.range (Matrix.diagonal ![(0 : ℂ), b]).mulVecLin ≤
      Submodule.span ℂ {![(0 : ℂ), 1]} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨b * x 1, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hrk_le : (Matrix.diagonal ![(0 : ℂ), b]).rank ≤ 1 := by
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hsub).trans
      (finrank_span_singleton (fun h ↦ by simpa using congr_fun h 1)).le
  have hnz : Matrix.diagonal ![(0 : ℂ), b] ≠ 0 := fun h ↦
    hb (by simpa using congr_fun (congr_fun h 1) 1)
  have hrk_ge := one_le_rk hnz
  omega

private theorem kkt_witness_core :
    let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let θR : Fin 2 → ℝ := fun _ ↦ 0
    let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    ∃ (hPk gPk : Fin 2 → ES(2)) (hSq gSq : Fin 1 → ES(2)) (F : Mat(2,2))
      (wStar : Fin 2 → ES(2)) (ε1 ε2 ε3 : Fin 2 → ℝ) (εBar1 εBar2 εBar3 : Fin 1 → Fin 2 → ℝ)
      (εTilde : Fin 1 → ℝ) (Ω : MatNK(2,2)),
      IsStarRisFeasible βR βT θR θT ∧
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ k, wStar k ≠ 0) ∧
      IsUnicastFeasible 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 βR βT θR θT wStar ∧
      IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        (unicastLift wStar) (unicastLift wStar) ∧
      IsUnicastP51KKT 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
        Ω (unicastLift wStar) ∧
      (∀ k : Fin 2, ((1 : Mat(2,2)) - kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde k).rank
          = 1) := by
  let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2; let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR : Fin 2 → ℝ := fun _ ↦ 0; let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  let hP : Fin 2 → ES(2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let gP : Fin 2 → ES(2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let hS : Fin 1 → ES(2) := ![WithLp.toLp 2 ![10, 10]]
  let gS : Fin 1 → ES(2) := ![WithLp.toLp 2 ![10, 10]]
  let F : Mat(2,2) := (Real.sqrt 2 : ℂ) • 1
  let wS : Fin 2 → ES(2) := ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]]
  let WS := unicastLift wS
  let vR := starRisCoeffVec βR θR; let vT := starRisCoeffVec βT θT
  have hcR (k : Fin 2) : cascadedVec (gP k) F vR = gP k := (casc_half_pi (gP k)).1
  have hcT : cascadedVec (gS 0) F vT = (-I) • gS 0 := (casc_half_pi (gS 0)).2
  have htr_be (k : Fin 2) (u : ES(2)) (W : MatNK(2,2)) :
      ((vecOuter (blockEmbedVec k u) * W).trace).re =
        ((u 0 * star (u 0)) * W (0, k) (0, k) + (u 1 * star (u 0)) * W (0, k) (1, k) +
          (u 0 * star (u 1)) * W (1, k) (0, k) + (u 1 * star (u 1)) * W (1, k) (1, k)).re := by
    rw [re_trace_vecOuter_blockEmbedVec_mul]; simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, vecOuter_apply, Matrix.blockDiag_apply, Fin.sum_univ_two]
    congr 1; ring
  have hB3_0 (W : MatNK(2,2)) :
      ((unicastB3 (hP 0) (gP 0) F vR 0 * W).trace).re = 2 * (W (0, 1) (0, 1)).re := by
    rw [unicastB3_def, unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter, unicastR_def,
      rpVec_def, erase_blockDiagonal_vecOuter, hcR, add_mul, Matrix.trace_add, Complex.add_re,
      trace_blockDiagonal_mul_eq_sum_blockDiag]
    simp_rw [Complex.re_sum, Fin.sum_univ_two]
    simp [hP, Matrix.trace, Matrix.mul_apply, vecOuter_apply, Matrix.blockDiag_apply]; ring
  have hB3_1 (W : MatNK(2,2)) :
      ((unicastB3 (hP 1) (gP 1) F vR 1 * W).trace).re = 2 * (W (1, 0) (1, 0)).re := by
    rw [unicastB3_def, unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter, unicastR_def,
      rpVec_def, erase_blockDiagonal_vecOuter, hcR, add_mul, Matrix.trace_add, Complex.add_re,
      trace_blockDiagonal_mul_eq_sum_blockDiag]
    simp_rw [Complex.re_sum, Fin.sum_univ_two]
    simp [hP, Matrix.trace, Matrix.mul_apply, vecOuter_apply, Matrix.blockDiag_apply]; ring
  have hH1_0 (W : MatNK(2,2)) :
      ((unicastH1 (hP 0) (gP 0) F vR 0 * W).trace).re = 4 * (W (0, 0) (0, 0)).re := by
    rw [unicastH1_def, dpVec_def, rpVec_def, hcR, blockEmbedVec_add, htr_be]
    simp [hP, gP]; norm_num
  have hH1_1 (W : MatNK(2,2)) :
      ((unicastH1 (hP 1) (gP 1) F vR 1 * W).trace).re = 4 * (W (1, 1) (1, 1)).re := by
    rw [unicastH1_def, dpVec_def, rpVec_def, hcR, blockEmbedVec_add, htr_be]
    simp [hP, gP]; norm_num
  have hH2_0 : unicastH2 (hP 0) (gP 0) F vR (0 : Fin 2) = 0 := by
    rw [unicastH2_def, dpVec_def, rpVec_def, hcR, blockEmbedVec_sub]; ext
    simp [hP, gP, vecOuter_apply]
  have hH2_1 : unicastH2 (hP 1) (gP 1) F vR (1 : Fin 2) = 0 := by
    rw [unicastH2_def, dpVec_def, rpVec_def, hcR, blockEmbedVec_sub]; ext
    simp [hP, gP, vecOuter_apply]
  have hB3_0S : ((unicastB3 (hP 0) (gP 0) F vR 0 * WS).trace).re = 0 := by
    rw [hB3_0]; simp [WS, unicastLift_def, blockDiagonal_apply, vecOuter_apply, wS]
  have hB3_1S : ((unicastB3 (hP 1) (gP 1) F vR 1 * WS).trace).re = 0 := by
    rw [hB3_1]; simp [WS, unicastLift_def, blockDiagonal_apply, vecOuter_apply, wS]
  have hQoS : IsUnicastQoSFeasible 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F (fun _ ↦ 1)
      (fun _ ↦ 1) (1 / 2) 1 vR vT wS := by
    rw [isUnicastQoSFeasible_iff]
    refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
    · have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
      fin_cases k
      · rw [unicastPrimaryRate_eq, hcR]; simp [hP, gP, wS, inner]; norm_num [hl2]
      · rw [unicastPrimaryRate_eq, hcR]; simp [hP, gP, wS, inner]; norm_num [hl2]
    · cases Fin.eq_zero q
      have hn : ∀ k : Fin 2, ‖⟪hS 0, wS k⟫_ℂ + ⟪cascadedVec (gS 0) F vT, wS k⟫_ℂ‖ ^ 2 = 50 ∧
          ‖⟪hS 0, wS k⟫_ℂ - ⟪cascadedVec (gS 0) F vT, wS k⟫_ℂ‖ ^ 2 = 50 := fun k ↦ by
        rw [hcT]; fin_cases k <;> simp only [hS, gS, wS, inner_smul_left,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> norm_num
      have hden_le : ∀ k : Fin 2, (∑ i ∈ Finset.univ.erase k,
          (sicOrderWeight (fun _ ↦ (1 / 100 : ℝ)) k i * ‖⟪hS 0, wS i⟫_ℂ‖ ^ 2 +
            ‖⟪cascadedVec (gS 0) F vT, wS i⟫_ℂ‖ ^ 2)) + 1 ≤ 51 := fun k ↦ by
        rw [hcT]; fin_cases k <;>
          simp only [inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_two, hS, gS, wS, Matrix.cons_val_zero, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, sicOrderWeight_def] <;> norm_num
      have hrate : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + 50 / 51) +
          (1 / 2 : ℝ) * Real.logb 2 (1 + 50 / 51) := by
        have h2 : (2 : ℝ) ≤ (1 + 50 / 51 : ℝ) * (1 + 50 / 51) := by norm_num
        have hl : Real.logb 2 2 ≤ Real.logb 2 ((1 + 50 / 51) * (1 + 50 / 51)) :=
          Real.logb_le_logb_of_le one_lt_two (by norm_num) h2
        rw [Real.logb_self_eq_one one_lt_two, Real.logb_mul (by norm_num) (by norm_num)] at hl
        linarith
      rw [unicastSecondaryDecodeRate_eq, (hn k).1, (hn k).2]
      have hdpos : (0 : ℝ) < (∑ i ∈ Finset.univ.erase k,
          (sicOrderWeight (fun _ ↦ (1 / 100 : ℝ)) k i * ‖⟪hS 0, wS i⟫_ℂ‖ ^ 2 +
            ‖⟪cascadedVec (gS 0) F vT, wS i⟫_ℂ‖ ^ 2)) + 1 :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦
          add_nonneg (mul_nonneg (by rw [sicOrderWeight_def]; split_ifs <;> norm_num)
            (sq_nonneg _)) (sq_nonneg _)) one_pos
      have hl := Real.logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 1 + 50 / 51)
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 50) hdpos
          (hden_le k)))
      linarith
    · cases Fin.eq_zero q
      rw [unicastSecondarySinr_def, hcT, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hS, gS, wS, inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      norm_num
  have hP51Feas : IsUnicastP51Feasible 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F (fun _ ↦ 1)
      (fun _ ↦ 1) (1 / 2) 1 vR vT WS WS :=
    isUnicastP51Feasible_unicastLift_self (fun _ ↦ by norm_num) (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) hQoS
  have hOpt : IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F (fun _ ↦ 1)
      (fun _ ↦ 1) (1 / 2) 1 vR vT WS WS := by
    rw [isUnicastP51Optimal_iff]
    refine ⟨hP51Feas, fun W hW ↦ ?_⟩
    rw [isUnicastP51Feasible_iff] at hW
    have hdiag_nn (r : Fin 2) (k : Fin 2) : 0 ≤ (W (r, k) (r, k)).re := by
      have h := hW.1.re_dotProduct_nonneg (Pi.single (r, k) 1)
      simpa using h
    have hsum_lb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlog : 1 / 2 ≤
        (1 / 2 : ℝ) * Real.logb 2 (4 * a + 2 * b + 1) + (1 / 2 : ℝ) * Real.logb 2 (2 * b + 1) -
          2 * b / Real.log 2) : 1 / 4 ≤ a + b := by
      by_contra hlt; push Not at hlt
      have hl1 : Real.logb 2 (4 * a + 2 * b + 1) < 1 := by
        have hlt2 := Real.logb_lt_logb one_lt_two (by linarith : (0 : ℝ) < 4 * a + 2 * b + 1)
          (by linarith : 4 * a + 2 * b + 1 < 2)
        rwa [Real.logb_self_eq_one one_lt_two] at hlt2
      have hl2 : (1 / 2 : ℝ) * Real.logb 2 (2 * b + 1) ≤ b / Real.log 2 := by
        rw [Real.logb, show (1 / 2 : ℝ) * (Real.log (2 * b + 1) / Real.log 2) =
            ((1 / 2 : ℝ) * Real.log (2 * b + 1)) / Real.log 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * b + 1)]
      have hneg : (1 / 2 : ℝ) * Real.logb 2 (2 * b + 1) - 2 * b / Real.log 2 ≤ 0 := by
        have hpos : 0 ≤ b / Real.log 2 := div_nonneg hb (Real.log_pos one_lt_two).le
        have heq : 2 * b / Real.log 2 = 2 * (b / Real.log 2) := by ring
        linarith
      linarith
    have hc0 := hW.2.1 0
    rw [unicastScaRateLHS_def, unicastB1_def, unicastB2_def, hH2_0, zero_add, add_mul,
      Matrix.trace_add, Complex.add_re, mul_sub, Matrix.trace_sub, Complex.sub_re, hH1_0,
      hB3_0S, hB3_0, zero_add, Real.logb_one, sub_zero, sub_zero, one_mul] at hc0
    have hc1 := hW.2.1 1
    rw [unicastScaRateLHS_def, unicastB1_def, unicastB2_def, hH2_1, zero_add, add_mul,
      Matrix.trace_add, Complex.add_re, mul_sub, Matrix.trace_sub, Complex.sub_re, hH1_1,
      hB3_1S, hB3_1, zero_add, Real.logb_one, sub_zero, sub_zero, one_mul] at hc1
    have hlb0 := hsum_lb (hdiag_nn 0 0) (hdiag_nn 0 1) hc0
    have hlb1 := hsum_lb (hdiag_nn 1 1) (hdiag_nn 1 0) hc1
    have htrWS : (WS.trace).re = 1 / 2 := by
      rw [re_trace_unicastLift, unicastTotalPower_def, Fin.sum_univ_two]
      simp [wS, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    have htrW : (W.trace).re = (W (0, 0) (0, 0)).re + (W (1, 0) (1, 0)).re +
        ((W (0, 1) (0, 1)).re + (W (1, 1) (1, 1)).re) := by
      simp [Matrix.trace, Fintype.sum_prod_type_right, Fin.sum_univ_two]
    linarith
  let ε1 : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let Ω₀ : Mat(2,2) := Matrix.diagonal ![0, (1 / 2 : ℂ)]
  let Ω₁ : Mat(2,2) := Matrix.diagonal ![(1 / 2 : ℂ), 0]
  let Ω : MatNK(2,2) := Matrix.blockDiagonal ![Ω₀, Ω₁]
  have hPi0 : kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F 1 vR vT ε1 0 0 0 0 0 0 0 =
      Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)] := by
    rw [kktPiBlock_def, kktPiMatrix_def]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero, sub_zero,
      Finset.sum_const_zero]
    rw [Fin.sum_univ_two]
    simp_rw [unicastB1_def, unicastH1_def, unicastB3_def, unicastD_def, unicastR_def, dpVec_def,
      rpVec_def, hcR]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.blockDiag_apply, ε1, blockEmbedVec_add, hP, gP, vecOuter_apply,
        blockDiagonal_apply] <;> norm_num
  have hPi1 : kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F 1 vR vT ε1 0 0 0 0 0 0 1 =
      Matrix.diagonal ![(1 / 2 : ℂ), (1 : ℂ)] := by
    rw [kktPiBlock_def, kktPiMatrix_def]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero, sub_zero,
      Finset.sum_const_zero]
    rw [Fin.sum_univ_two]
    simp_rw [unicastB1_def, unicastH1_def, unicastB3_def, unicastD_def, unicastR_def, dpVec_def,
      rpVec_def, hcR]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [Matrix.blockDiag_apply, ε1, blockEmbedVec_add, hP, gP, vecOuter_apply,
        blockDiagonal_apply] <;> norm_num
  have hKKT : IsUnicastP51KKT 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F 1 vR vT ε1 0 0 0 0 0 0 Ω
      WS := by
    rw [isUnicastP51KKT_iff]
    refine ⟨fun _ ↦ ⟨by norm_num [ε1], le_rfl, le_rfl⟩, fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl⟩,
      fun _ ↦ le_rfl, ?_, ?_, ?_⟩
    · rw [← Matrix.blockDiagonal_one, kktPiMatrix_eq_blockDiagonal, ← Matrix.blockDiagonal_neg,
        ← Matrix.blockDiagonal_add, show Ω = Matrix.blockDiagonal ![Ω₀, Ω₁] from rfl,
        ← Matrix.blockDiagonal_add]
      have hz : (fun k : Fin 2 ↦ -(1 : Mat(2,2)) +
          kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS F 1 vR vT ε1 0 0 0 0 0 0 k +
          ![Ω₀, Ω₁] k) = 0 := funext fun k ↦ by
        fin_cases k <;> dsimp
        · rw [hPi0]; ext r s; fin_cases r <;> fin_cases s <;> simp [Ω₀]; norm_num
        · rw [hPi1]; ext r s; fin_cases r <;> fin_cases s <;> simp [Ω₁]; norm_num
      exact (congr_arg Matrix.blockDiagonal hz).trans Matrix.blockDiagonal_zero
    · refine posSemidef_blockDiagonal fun k ↦ by
        fin_cases k <;> exact Matrix.PosSemidef.diagonal fun r ↦ by
          fin_cases r <;> norm_num [Complex.le_def, Ω₀, Ω₁]
    · rw [show Ω = Matrix.blockDiagonal ![Ω₀, Ω₁] from rfl,
        trace_blockDiagonal_mul_eq_sum_blockDiag, Fin.sum_univ_two]
      simp [WS, blockDiag_unicastLift, Ω₀, Ω₁, wS, Matrix.trace, Matrix.mul_apply,
        vecOuter_apply]
  have hSimp : ∀ k : Fin 2, ((1 : Mat(2,2)) - kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hP gP hS gS
      F 1 vR vT ε1 0 0 0 0 0 0 k).rank = 1 := fun k ↦ by
    fin_cases k <;> dsimp
    · have hD0 : (1 : Mat(2,2)) - Matrix.diagonal ![(1 : ℂ), 1 / 2] =
          Matrix.diagonal ![(0 : ℂ), (1 / 2 : ℂ)] := by
        ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num
      rw [hPi0, hD0]; exact rk_diag2_one' (by norm_num)
    · have hD1 : (1 : Mat(2,2)) - Matrix.diagonal ![(1 / 2 : ℂ), 1] =
          Matrix.diagonal ![(1 / 2 : ℂ), (0 : ℂ)] := by
        ext r s; fin_cases r <;> fin_cases s <;> simp; norm_num
      rw [hPi1, hD1]; exact rk_diag2_one (by norm_num)
  refine ⟨hP, gP, hS, gS, F, wS, ε1, 0, 0, 0, 0, 0, 0, Ω, sr_half_pi, ?_, ?_, ?_,
    fun k heq ↦ ?_, (isUnicastFeasible_iff ..).mpr ⟨hQoS, sr_half_pi⟩, hOpt, hKKT, hSimp⟩
  · intro k; fin_cases k
    · exact ⟨fun h ↦ by simpa [hP] using congr_arg (fun v : ES(2) ↦ v 0) h,
        fun h ↦ by simpa [gP] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [hP] using congr_arg (fun v : ES(2) ↦ v 1) h,
        fun h ↦ by simpa [gP] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [hS] using congr_arg (fun v : ES(2) ↦ v 0) h,
      fun h ↦ by simpa [gS] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [F] at h0
  · fin_cases k
    · have h := congr_arg (fun v : ES(2) ↦ v 0) heq; simp [wS] at h
    · have h := congr_arg (fun v : ES(2) ↦ v 1) heq; simp [wS] at h

/-- Explicit $(\beta_r, \beta_t, \theta_r, \theta_t) = (1/2, 1/2, 0, \pi/2)$ witness for the
non-degenerate $N = K = M = 2, Q = 1$ STAR-RIS unicasting KKT and optimality conditions. -/
theorem unicast_kkt_half_pi_witness :
    let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let θR : Fin 2 → ℝ := fun _ ↦ 0
    let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
    ∃ (hPk gPk : Fin 2 → ES(2)) (hSq gSq : Fin 1 → ES(2)) (F : Mat(2,2))
      (wStar : Fin 2 → ES(2)) (ε1 ε2 ε3 : Fin 2 → ℝ) (εBar1 εBar2 εBar3 : Fin 1 → Fin 2 → ℝ)
      (εTilde : Fin 1 → ℝ) (Ω : MatNK(2,2)),
      IsStarRisFeasible βR βT θR θT ∧
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ k, wStar k ≠ 0) ∧
      IsUnicastFeasible 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 βR βT θR θT wStar ∧
      IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        (unicastLift wStar) (unicastLift wStar) ∧
      IsUnicastP51KKT 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
        Ω (unicastLift wStar) ∧
      (∀ k : Fin 2, ((1 : Mat(2,2)) - kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde k).rank
          = 1) :=
  kkt_witness_core

/-- Non-degenerate $N = K = M = 2, Q = 1$ STAR-RIS unicasting system with $r_{\min} = 1/2$,
$\gamma_{\min} = 1$, $\mu = 1/100$, $L = 50$, and nonzero channels jointly satisfying
`IsStarRisFeasible`, `IsUnicastFeasible`, `IsUnicastP51Optimal`, `IsUnicastP51KKT`, and the
simple-nullspace rank condition $\mathrm{rank}(I_N - \Pi_k) = N - 1$. -/
theorem unicast_kkt_joint_nonvacuity :
    ∃ (βR βT θR θT : Fin 2 → ℝ) (hPk : Fin 2 → ES(2)) (gPk : Fin 2 → ES(2)) (hSq : Fin 1 → ES(2))
      (gSq : Fin 1 → ES(2)) (F : Mat(2,2)) (wStar : Fin 2 → ES(2))
      (ε1 ε2 ε3 : Fin 2 → ℝ) (εBar1 εBar2 εBar3 : Fin 1 → Fin 2 → ℝ) (εTilde : Fin 1 → ℝ)
      (Ω : MatNK(2,2)),
      IsStarRisFeasible βR βT θR θT ∧
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ k, wStar k ≠ 0) ∧
      IsUnicastFeasible 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 βR βT θR θT wStar ∧
      IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        (unicastLift wStar) (unicastLift wStar) ∧
      IsUnicastP51KKT 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde
        Ω (unicastLift wStar) ∧
      (∀ k : Fin 2, ((1 : Mat(2,2)) - kktPiBlock 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F 1
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) ε1 ε2 ε3 εBar1 εBar2 εBar3 εTilde k).rank
          = 1) :=
  ⟨_, _, _, _, kkt_witness_core⟩

/-- Counterexample on a non-degenerate system ($r_{\min} = 1/2 > 0$, $\gamma_{\min} = 1 > 0$,
$\mu = 1/100$, $N = K = M = 2$) showing `P5.1` admits a rank-$1$ non-block-diagonal optimal
solution $\bm{W}^* \neq \mathrm{BlDiag}(\{\bm{W}_k^*\})$. -/
theorem errata_prop3_exists_non_blockDiag_opt :
    ∃ (βR βT θR θT : Fin 2 → ℝ) (hPk : Fin 2 → ES(2)) (gPk : Fin 2 → ES(2)) (hSq : Fin 1 → ES(2))
      (gSq : Fin 1 → ES(2)) (F : Mat(2,2)) (WRef WStar : MatNK(2,2)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧ WRef.PosSemidef ∧
      IsUnicastP51Optimal 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) WRef WStar ∧
      WStar ≠ pinchBlockDiag WStar ∧ WStar.rank = 1 := by
  rcases unicast_kkt_joint_nonvacuity with
    ⟨βR, βT, θR, θT, hPk, gPk, hSq, gSq, F, wStar, _, _, _, _, _, _, _, _,
      hSR, hPkNe, hSqNe, hFNe, hwNe, _, hOpt, _, _⟩
  rcases unicast_rank_one_non_blockDiag_of_lift_opt (le_refl 2) hwNe hOpt with
    ⟨hOptAlt, hNotBD, hRk⟩
  exact ⟨βR, βT, θR, θT, hPk, gPk, hSq, gSq, F, unicastLift wStar, _,
    hPkNe, hSqNe, hFNe, hSR, posSemidef_unicastLift wStar, hOptAlt, hNotBD, hRk⟩

end Papers.arxiv_2304_10095
