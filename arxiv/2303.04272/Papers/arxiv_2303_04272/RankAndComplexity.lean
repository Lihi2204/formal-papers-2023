module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Aghashahi, Zolfa Zeinalpour-Yazdi,
   Aliakbar Tadaion, Mahdi Boloursaz Mashhadi, Ahmed Elzanaty, "MU-Massive MIMO with Multiple
   RISs: SINR Maximization and Asymptotic Analysis", arXiv:2303.04272 (v1),
   https://arxiv.org/abs/2303.04272v1, DOI: https://doi.org/10.1109/LWC.2023.3256187. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2303_04272.BsRisZf

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank Analysis of $\mathbf{Q}_2$ and Computational Complexity

This module formalizes the rank analysis of $\mathbf{Q}_2$ at the end of Section III-B and the
computational complexity analysis in Section III-C of `arXiv:2303.04272v1` (*MU-Massive MIMO with
Multiple RISs: SINR Maximization and Asymptotic Analysis*) under standard Lean axioms, covering:
- The rank analysis of $\mathbf{Q}_2$ under spatial correlation factorizations
  $\mathbf{H}_k = \mathbf{F}_k \mathbf{D}_k$, including row-space subadditivity, exact additivity
  under `iSupIndep`, and the correlation rank bound
  $\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K \mathrm{rank}(\mathbf{D}_k^H) + U_d$.
- Section III-C computational complexity: exact scalar multiplication counts for BS-UE-ZF and
  BS-RIS-ZF, their $\mathcal{O}(M)$ and $\mathcal{O}(N^3)$ scaling, a formal disproof of the
  paper's $\mathcal{O}(N)$ claim for BS-UE-ZF (source erratum), the sharp $\mathcal{O}(N^2)$
  repair, and the little-$o$ comparison confirming that BS-RIS-ZF is strictly more sensitive to $N$.

## Main declarations

- `Papers.arxiv_2303_04272.bsRisBlockRowSpace`: block row-space family for $\mathbf{Q}_2$.
- `Papers.arxiv_2303_04272.rank_D_conj_mul_F_conj_le` /
  `Papers.arxiv_2303_04272.rank_Q2_le_sum_blocks` /
  `Papers.arxiv_2303_04272.rank_Q2_eq_sum_of_iSupIndep` /
  `Papers.arxiv_2303_04272.rank_Q2_le_sum_rank_D_add_rank_Hd` /
  `Papers.arxiv_2303_04272.rank_Hd_le_min` /
  `Papers.arxiv_2303_04272.rank_Q2_le_sum_rank_D_add_Ud`: rank analysis of $\mathbf{Q}_2$.
- `Papers.arxiv_2303_04272.bsUeZfComplexity` / `Papers.arxiv_2303_04272.bsRisZfComplexity`:
  exact multiplication counts for BS-UE-ZF and BS-RIS-ZF.
- `Papers.arxiv_2303_04272.bsUeZfComplexity_isBigO_M` /
  `Papers.arxiv_2303_04272.bsRisZfComplexity_isBigO_M` /
  `Papers.arxiv_2303_04272.bsRisZfComplexity_isBigO_N_cube`: asymptotic $M$ and $N^3$ bounds.
- `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N` /
  `Papers.arxiv_2303_04272.bsUeZfComplexity_not_isBigO_N_witness` /
  `Papers.arxiv_2303_04272.bsUeZfComplexity_isBigO_N_sq` /
  `Papers.arxiv_2303_04272.bsUeZfComplexity_isLittleO_bsRisZfComplexity_N`: disproof of the
  claimed $\mathcal{O}(N)$ bound, concrete instantiation witness, sharp $\mathcal{O}(N^2)$ repair,
  and little-$o$ comparison against BS-RIS-ZF.

## Source correspondence

- Section III-B rank analysis (`Zeinalpour_WCL2022-1976.tex:676-690`, `arXiv:2303.04272v1`):
  - `rank_D_conj_mul_F_conj_le`, `rank_Q2_le_sum_blocks`, `rank_Q2_eq_sum_of_iSupIndep`,
    `rank_Q2_le_sum_rank_D_add_rank_Hd`, `rank_Hd_le_min`, `rank_Q2_le_sum_rank_D_add_Ud`
- Section III-C complexity (`Zeinalpour_WCL2022-1976.tex:691-694`, `arXiv:2303.04272v1`):
  - `bsUeZfComplexity`, `bsRisZfComplexity`, `bsUeZfComplexity_isBigO_M`,
    `bsRisZfComplexity_isBigO_M`, `bsRisZfComplexity_isBigO_N_cube`,
    `bsUeZfComplexity_not_isBigO_N`, `bsUeZfComplexity_not_isBigO_N_witness`,
    `bsUeZfComplexity_isBigO_N_sq`, `bsUeZfComplexity_isLittleO_bsRisZfComplexity_N`

## Formalization Notes

- Section III-C (`Zeinalpour_WCL2022-1976.tex:694`, `arXiv:2303.04272v1`): The paper states that
  the BS-UE-ZF multiplication count
  $U_b((U_b+U_d)^3 + 2M(U_b+U_d)^2 + MN(U_b+U_d) + MN^2 + MN + 1)$ scales as $\mathcal{O}(N)$ with
  respect to $N$. Because of the quadratic $U_b M N^2$ term, it is not $\mathcal{O}(N)$ for any
  $M > 0$ and $U_b > 0$ (`bsUeZfComplexity_not_isBigO_N`, instantiated concretely at
  $M = 1, U_b = 1, U_d = 0$ in `bsUeZfComplexity_not_isBigO_N_witness`). Its sharp asymptotic
  order in $N$ is $\mathcal{O}(N^2)$ (`bsUeZfComplexity_isBigO_N_sq`), which preserves the paper's
  qualitative conclusion that BS-UE-ZF is strictly less sensitive to $N$ than BS-RIS-ZF's
  $\mathcal{O}(N^3)$ scaling (`bsUeZfComplexity_isLittleO_bsRisZfComplexity_N`).
-/

public section

namespace Papers.arxiv_2303_04272

open Matrix Complex Filter Asymptotics
open scoped BigOperators Matrix

/-! ### Analysis of the Rank of $\mathbf{Q}_2$ -/

/-- The family of row spaces of the $K$ cascaded blocks $\mathbf{D}_k^H \mathbf{F}_k^H$ (indexed
by `some k`) together with the direct-channel block $\mathbf{H}_d^H$ (indexed by `none`). -/
def bsRisBlockRowSpace {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    Option (Fin K) → Submodule ℂ (Fin M → ℂ)
  | some k => LinearMap.range ((D k)ᴴ * (F k)ᴴ).vecMulLinear
  | none => LinearMap.range H_dᴴ.vecMulLinear

@[simp]
theorem bsRisBlockRowSpace_some {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) (k : Fin K) :
    bsRisBlockRowSpace F D H_d (some k) = LinearMap.range ((D k)ᴴ * (F k)ᴴ).vecMulLinear := by rfl

@[simp]
theorem bsRisBlockRowSpace_none {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    bsRisBlockRowSpace F D H_d none = LinearMap.range H_dᴴ.vecMulLinear := by rfl

private lemma finrank_iSup_le_sum {ι : Type*} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (s : Finset ι) (W : ι → Submodule ℂ V) :
    Module.finrank ℂ ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank ℂ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hinsert : (⨆ i ∈ insert a s, W i) = W a ⊔ ⨆ i ∈ s, W i := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hinsert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    omega

private lemma span_row_bsRisChannelMatrix_eq_iSup {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    Submodule.span ℂ (Set.range
        (bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)).row) =
      ⨆ x : Option (Fin K), bsRisBlockRowSpace F D H_d x := by
  let Q2 := bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)
  have hrow_inl : ∀ (k : Fin K) (i : Fin N),
      Q2.row (Sum.inl (k, i)) = ((D k)ᴴ * (F k)ᴴ).row i := by
    intro k i
    ext m
    simp only [Q2, Matrix.row_apply, bsRisChannelMatrix_apply_inl]
    rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply]
  have hrow_inr : ∀ u : Fin U_d, Q2.row (Sum.inr u) = H_dᴴ.row u := by
    intro u
    ext m
    simp only [Q2, Matrix.row_apply, bsRisChannelMatrix_apply_inr, Matrix.conjTranspose_apply]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    cases r with
    | inl ki =>
      rcases ki with ⟨k, i⟩
      refine Submodule.mem_iSup_of_mem (some k) ?_
      rw [bsRisBlockRowSpace_some, range_vecMulLinear, hrow_inl]
      exact Submodule.subset_span ⟨i, rfl⟩
    | inr u =>
      refine Submodule.mem_iSup_of_mem none ?_
      rw [bsRisBlockRowSpace_none, range_vecMulLinear, hrow_inr]
      exact Submodule.subset_span ⟨u, rfl⟩
  · refine iSup_le fun x ↦ ?_
    cases x with
    | none =>
      rw [bsRisBlockRowSpace_none, range_vecMulLinear, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      rw [← hrow_inr u]
      exact Submodule.subset_span ⟨Sum.inr u, rfl⟩
    | some k =>
      rw [bsRisBlockRowSpace_some, range_vecMulLinear, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← hrow_inl k i]
      exact Submodule.subset_span ⟨Sum.inl (k, i), rfl⟩

/-- Rank product bound for each cascaded BS-RIS block:
$\mathrm{rank}(\mathbf{D}_k^H \mathbf{F}_k^H) \le \min\{\mathrm{rank}(\mathbf{D}_k^H),
\mathrm{rank}(\mathbf{F}_k^H)\}$ and $\mathrm{rank}(\mathbf{F}_k^H) \le \min\{M, N\}$. -/
theorem rank_D_conj_mul_F_conj_le {K M N : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ((D k)ᴴ * (F k)ᴴ).rank ≤ min (D k)ᴴ.rank (F k)ᴴ.rank ∧ (F k)ᴴ.rank ≤ min M N := by
  refine ⟨Matrix.rank_mul_le (D k)ᴴ (F k)ᴴ, le_min ?_ ?_⟩
  · exact Matrix.rank_le_width (F k)ᴴ
  · exact Matrix.rank_le_height (F k)ᴴ

/-- Subadditivity bound on $\mathrm{rank}(\mathbf{Q}_2)$ across the $K$ RIS blocks and direct
channel matrix $\mathbf{H}_d$. -/
theorem rank_Q2_le_sum_blocks {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    (bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)).rank ≤
      (∑ k : Fin K, ((D k)ᴴ * (F k)ᴴ).rank) + H_d.rank := by
  rw [Matrix.rank_eq_finrank_span_row, span_row_bsRisChannelMatrix_eq_iSup]
  have h1 : (⨆ x : Option (Fin K), bsRisBlockRowSpace F D H_d x) =
      ⨆ x ∈ (Finset.univ : Finset (Option (Fin K))), bsRisBlockRowSpace F D H_d x := by
    simp
  rw [h1]
  refine (finrank_iSup_le_sum Finset.univ (bsRisBlockRowSpace F D H_d)).trans ?_
  rw [Fintype.sum_option, add_comm]
  have hnone : Module.finrank ℂ (bsRisBlockRowSpace F D H_d none) = H_d.rank := by
    rw [bsRisBlockRowSpace_none, range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_conjTranspose_of_field]
  have hsome : ∀ k : Fin K,
      Module.finrank ℂ (bsRisBlockRowSpace F D H_d (some k)) = ((D k)ᴴ * (F k)ᴴ).rank := by
    intro k
    rw [bsRisBlockRowSpace_some, range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  simp [hnone, hsome]

/-- Exact rank additivity of $\mathbf{Q}_2$: when the block row spaces of
$\mathbf{D}_k^H \mathbf{F}_k^H$ ($k \in \mathcal{K}$) and $\mathbf{H}_d^H$ are independent
(`iSupIndep`), $\mathrm{rank}(\mathbf{Q}_2) = \sum_{k=1}^K
\mathrm{rank}(\mathbf{D}_k^H \mathbf{F}_k^H) + \mathrm{rank}(\mathbf{H}_d)$. -/
theorem rank_Q2_eq_sum_of_iSupIndep {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ)
    (hind : iSupIndep (bsRisBlockRowSpace F D H_d)) :
    (bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)).rank =
      (∑ k : Fin K, ((D k)ᴴ * (F k)ᴴ).rank) + H_d.rank := by
  rw [Matrix.rank_eq_finrank_span_row, span_row_bsRisChannelMatrix_eq_iSup,
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind, Fintype.sum_option, add_comm]
  have hnone : Module.finrank ℂ (bsRisBlockRowSpace F D H_d none) = H_d.rank := by
    rw [bsRisBlockRowSpace_none, range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_conjTranspose_of_field]
  have hsome : ∀ k : Fin K,
      Module.finrank ℂ (bsRisBlockRowSpace F D H_d (some k)) = ((D k)ᴴ * (F k)ᴴ).rank := by
    intro k
    rw [bsRisBlockRowSpace_some, range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  simp [hnone, hsome]

/-- Correlation rank bound: $\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K
\mathrm{rank}(\mathbf{D}_k^H) + \mathrm{rank}(\mathbf{H}_d)$. -/
theorem rank_Q2_le_sum_rank_D_add_rank_Hd {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    (bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)).rank ≤
      (∑ k : Fin K, (D k)ᴴ.rank) + H_d.rank := by
  refine (rank_Q2_le_sum_blocks F D H_d).trans ?_
  gcongr with k _
  exact Matrix.rank_mul_le_left (D k)ᴴ (F k)ᴴ

/-- Direct-channel rank bound $\mathrm{rank}(\mathbf{H}_d) \le \min\{M, U_d\}$. -/
theorem rank_Hd_le_min {M U_d : ℕ} (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    H_d.rank ≤ min M U_d :=
  le_min (Matrix.rank_le_height H_d) (Matrix.rank_le_width H_d)

/-- Final correlation rank restriction on $\mathbf{Q}_2$:
$\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K \mathrm{rank}(\mathbf{D}_k^H) + U_d$. -/
theorem rank_Q2_le_sum_rank_D_add_Ud {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (D : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    (bsRisChannelMatrix (fun k ↦ F k * D k) (fun u m ↦ H_d m u)).rank ≤
      (∑ k : Fin K, (D k)ᴴ.rank) + U_d := by
  refine (rank_Q2_le_sum_rank_D_add_rank_Hd F D H_d).trans ?_
  exact Nat.add_le_add_left (Matrix.rank_le_width H_d) _

open scoped ComplexOrder MatrixOrder in
/-- Specialization of the correlation rank bound to $\mathbf{D}_k = \mathbf{R}_k^{1/2}$
(`CFC.sqrt (R k)`), where $\mathbf{R}_k$ is positive semidefinite:
$\mathrm{rank}(\mathbf{Q}_2) \le \sum_{k=1}^K \mathrm{rank}(\mathbf{R}_k) + U_d$. -/
theorem rank_Q2_le_sum_rank_sqrt_R_add_Ud {K M N U_d : ℕ}
    (F : Fin K → Matrix (Fin M) (Fin N) ℂ) (R : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hR : ∀ k : Fin K, (R k).PosSemidef) (H_d : Matrix (Fin M) (Fin U_d) ℂ) :
    (bsRisChannelMatrix (fun k ↦ F k * CFC.sqrt (R k)) (fun u m ↦ H_d m u)).rank ≤
      (∑ k : Fin K, (R k).rank) + U_d := by
  refine (rank_Q2_le_sum_rank_D_add_Ud F (fun k ↦ CFC.sqrt (R k)) H_d).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt_psd : (CFC.sqrt (R k)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (R k))
  rw [hsqrt_psd.isHermitian.eq, (hR k).rank_sqrt]

/-! ### Section III-C: Computational Complexity, Erratum Disproof, and Sharp Repair -/

/-- Exact scalar multiplication count for beamforming and RIS phase-shift design in the BS-UE-ZF
approach. -/
def bsUeZfComplexity (M N U_b U_d : ℕ) : ℕ :=
  U_b * ((U_b + U_d) ^ 3 + 2 * M * (U_b + U_d) ^ 2 + M * N * (U_b + U_d) +
    M * N ^ 2 + M * N + 1)

theorem bsUeZfComplexity_def (M N U_b U_d : ℕ) :
    bsUeZfComplexity M N U_b U_d =
      U_b * ((U_b + U_d) ^ 3 + 2 * M * (U_b + U_d) ^ 2 + M * N * (U_b + U_d) +
        M * N ^ 2 + M * N + 1) := by rfl

/-- Exact scalar multiplication count for beamforming and RIS phase-shift design in the BS-RIS-ZF
approach. -/
def bsRisZfComplexity (M N U_b K d U_d : ℕ) : ℕ :=
  U_b * ((N * U_b + U_d) ^ 3 + (2 * M + U_b + K + d) * (N * U_b + U_d) ^ 2 +
    M * N * (N * U_b + U_d) + 1)

theorem bsRisZfComplexity_def (M N U_b K d U_d : ℕ) :
    bsRisZfComplexity M N U_b K d U_d =
      U_b * ((N * U_b + U_d) ^ 3 + (2 * M + U_b + K + d) * (N * U_b + U_d) ^ 2 +
        M * N * (N * U_b + U_d) + 1) := by rfl

/-- The BS-UE-ZF computational complexity scales as $\mathcal{O}(M)$ in the number of BS antennas
$M$. -/
theorem bsUeZfComplexity_isBigO_M (N U_b U_d : ℕ) :
    (fun M : ℕ ↦ (bsUeZfComplexity M N U_b U_d : ℝ)) =O[atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  let C : ℝ := ((U_b * ((U_b + U_d) ^ 3 + 2 * (U_b + U_d) ^ 2 + N * (U_b + U_d) +
    N ^ 2 + N + 1) : ℕ) : ℝ)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : bsUeZfComplexity M N U_b U_d ≤
      U_b * ((U_b + U_d) ^ 3 + 2 * (U_b + U_d) ^ 2 + N * (U_b + U_d) + N ^ 2 + N + 1) * M := by
    rw [bsUeZfComplexity_def, Nat.mul_assoc U_b]
    refine Nat.mul_le_mul_left U_b ?_
    have h1 : (U_b + U_d) ^ 3 ≤ (U_b + U_d) ^ 3 * M := Nat.le_mul_of_pos_right _ hM
    have h2 : 1 ≤ 1 * M := by omega
    nlinarith
  dsimp only [C]
  exact_mod_cast hnat

/-- The BS-RIS-ZF computational complexity scales as $\mathcal{O}(M)$ in the number of BS antennas
$M$. -/
theorem bsRisZfComplexity_isBigO_M (N U_b K d U_d : ℕ) :
    (fun M : ℕ ↦ (bsRisZfComplexity M N U_b K d U_d : ℝ)) =O[atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  let A : ℕ := N * U_b + U_d
  let C : ℝ := ((U_b * (A ^ 3 + (2 + U_b + K + d) * A ^ 2 + N * A + 1) : ℕ) : ℝ)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : bsRisZfComplexity M N U_b K d U_d ≤
      U_b * (A ^ 3 + (2 + U_b + K + d) * A ^ 2 + N * A + 1) * M := by
    rw [bsRisZfComplexity_def, Nat.mul_assoc U_b]
    refine Nat.mul_le_mul_left U_b ?_
    have h1 : A ^ 3 ≤ A ^ 3 * M := Nat.le_mul_of_pos_right _ hM
    have h2 : (U_b + K + d) * A ^ 2 ≤ (U_b + K + d) * A ^ 2 * M :=
      Nat.le_mul_of_pos_right _ hM
    have h3 : 1 ≤ 1 * M := by omega
    change A ^ 3 + (2 * M + U_b + K + d) * A ^ 2 + M * N * A + 1 ≤
      (A ^ 3 + (2 + U_b + K + d) * A ^ 2 + N * A + 1) * M
    nlinarith
  dsimp only [C]
  exact_mod_cast hnat

/-- The BS-RIS-ZF computational complexity scales as $\mathcal{O}(N^3)$ in the number of RIS
elements $N$. -/
theorem bsRisZfComplexity_isBigO_N_cube (M U_b K d U_d : ℕ) :
    (fun N : ℕ ↦ (bsRisZfComplexity M N U_b K d U_d : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  let B : ℕ := U_b + U_d
  let C : ℝ := ((U_b * (B ^ 3 + (2 * M + U_b + K + d) * B ^ 2 + M * B + 1) : ℕ) : ℝ)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
  have hA : N * U_b + U_d ≤ B * N := by
    have : U_d ≤ U_d * N := Nat.le_mul_of_pos_right _ hN
    dsimp only [B]
    nlinarith
  have hN1 : 1 ≤ N ^ 3 := one_le_pow₀ hN
  have hN2 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hnat : bsRisZfComplexity M N U_b K d U_d ≤
      U_b * (B ^ 3 + (2 * M + U_b + K + d) * B ^ 2 + M * B + 1) * N ^ 3 := by
    rw [bsRisZfComplexity_def, Nat.mul_assoc U_b]
    refine Nat.mul_le_mul_left U_b ?_
    have h3 : (N * U_b + U_d) ^ 3 ≤ B ^ 3 * N ^ 3 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hA 3
    have h2 : (N * U_b + U_d) ^ 2 ≤ B ^ 2 * N ^ 3 := by
      calc
        (N * U_b + U_d) ^ 2 ≤ (B * N) ^ 2 := Nat.pow_le_pow_left hA 2
        _ = B ^ 2 * N ^ 2 := mul_pow B N 2
        _ ≤ B ^ 2 * N ^ 3 := Nat.mul_le_mul_left _ hN2
    have h4 : M * N * (N * U_b + U_d) ≤ M * B * N ^ 3 := by
      calc
        M * N * (N * U_b + U_d) ≤ M * N * (B * N) := Nat.mul_le_mul_left _ hA
        _ = M * B * N ^ 2 := by ring
        _ ≤ M * B * N ^ 3 := Nat.mul_le_mul_left _ hN2
    nlinarith
  dsimp only [C]
  exact_mod_cast hnat

/-- Disproof of the claimed $\mathcal{O}(N)$ bound: for any $M > 0$ and $U_b > 0$, the BS-UE-ZF
multiplication count is not $\mathcal{O}(N)$ because of its quadratic $U_b M N^2$ term. -/
theorem bsUeZfComplexity_not_isBigO_N {M U_b : ℕ} (U_d : ℕ) (hM : 0 < M) (hUb : 0 < U_b) :
    ¬ ((fun N : ℕ ↦ (bsUeZfComplexity M N U_b U_d : ℝ)) =O[atTop] (fun N : ℕ ↦ (N : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let N : ℕ := max N₀ (max 1 (Nat.ceil C + 1))
  have hge0 : N₀ ≤ N := le_max_left _ _
  have hge1 : 1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hgeC : Nat.ceil C + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hbound := hN₀ N hge0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hsq_nat : N ^ 2 ≤ bsUeZfComplexity M N U_b U_d := by
    rw [bsUeZfComplexity_def]
    calc
      N ^ 2 = 1 * (1 * N ^ 2) := by ring
      _ ≤ U_b * (M * N ^ 2) :=
        Nat.mul_le_mul hUb (Nat.mul_le_mul_right (N ^ 2) hM)
      _ ≤ U_b * ((U_b + U_d) ^ 3 + 2 * M * (U_b + U_d) ^ 2 + M * N * (U_b + U_d) +
            M * N ^ 2 + M * N + 1) :=
        Nat.mul_le_mul_left U_b (by omega)
  have hsq : ((N : ℝ) ^ 2) ≤ (bsUeZfComplexity M N U_b U_d : ℝ) := by
    exact_mod_cast hsq_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hge1
  have hleC : (N : ℝ) ≤ C := by
    nlinarith
  have hgtC : C < (N : ℝ) := by
    have hc : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hn : ((Nat.ceil C + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgeC
    push_cast at hn
    linarith
  linarith

/-- Concrete counterexample instantiation ($M = 1, U_b = 1, U_d = 0$) of the source erratum
disproof showing that the BS-UE-ZF multiplication count is not $\mathcal{O}(N)$. -/
theorem bsUeZfComplexity_not_isBigO_N_witness :
    ¬ ((fun N : ℕ ↦ (bsUeZfComplexity 1 N 1 0 : ℝ)) =O[atTop] (fun N : ℕ ↦ (N : ℝ))) :=
  bsUeZfComplexity_not_isBigO_N 0 Nat.one_pos Nat.one_pos

/-- Sharp complexity repair for BS-UE-ZF: the BS-UE-ZF multiplication count scales as
$\mathcal{O}(N^2)$ with respect to the number of RIS elements $N$. -/
theorem bsUeZfComplexity_isBigO_N_sq (M U_b U_d : ℕ) :
    (fun N : ℕ ↦ (bsUeZfComplexity M N U_b U_d : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  let C : ℝ := ((U_b * ((U_b + U_d) ^ 3 + 2 * M * (U_b + U_d) ^ 2 + M * (U_b + U_d) +
    M + M + 1) : ℕ) : ℝ)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have h2 : N ≤ N ^ 2 := by nlinarith
  have hnat : bsUeZfComplexity M N U_b U_d ≤
      U_b * ((U_b + U_d) ^ 3 + 2 * M * (U_b + U_d) ^ 2 + M * (U_b + U_d) + M + M + 1) * N ^ 2 := by
    rw [bsUeZfComplexity_def, Nat.mul_assoc U_b]
    refine Nat.mul_le_mul_left U_b ?_
    have ha : (U_b + U_d) ^ 3 ≤ (U_b + U_d) ^ 3 * N ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hb : 2 * M * (U_b + U_d) ^ 2 ≤ 2 * M * (U_b + U_d) ^ 2 * N ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hc : M * N * (U_b + U_d) ≤ M * (U_b + U_d) * N ^ 2 := by
      calc
        M * N * (U_b + U_d) = M * (U_b + U_d) * N := by ring
        _ ≤ M * (U_b + U_d) * N ^ 2 := Nat.mul_le_mul_left _ h2
    have hd : M * N ≤ M * N ^ 2 := Nat.mul_le_mul_left M h2
    nlinarith
  dsimp only [C]
  exact_mod_cast hnat

/-- Qualitative complexity comparison: for any $U_b > 0$, BS-UE-ZF complexity is strictly smaller
asymptotically ($o(\cdot)$) than BS-RIS-ZF complexity as $N \to \infty$, confirming that
BS-RIS-ZF is more sensitive to $N$. -/
theorem bsUeZfComplexity_isLittleO_bsRisZfComplexity_N (M K d U_d : ℕ) {U_b : ℕ} (hUb : 0 < U_b) :
    (fun N : ℕ ↦ (bsUeZfComplexity M N U_b U_d : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (bsRisZfComplexity M N U_b K d U_d : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_iff).mp (bsUeZfComplexity_isBigO_N_sq M U_b U_d)
  filter_upwards [hC, eventually_ge_atTop (Nat.ceil (C / c) + 1)] with N hCN hgeC
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hCN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcube_nat : N ^ 3 ≤ bsRisZfComplexity M N U_b K d U_d := by
    rw [bsRisZfComplexity_def]
    have h1 : N ≤ N * U_b + U_d := by
      have : N ≤ N * U_b := Nat.le_mul_of_pos_right N hUb
      omega
    have h3 : N ^ 3 ≤ (N * U_b + U_d) ^ 3 := Nat.pow_le_pow_left h1 3
    calc
      N ^ 3 = 1 * N ^ 3 := (one_mul _).symm
      _ ≤ U_b * (N * U_b + U_d) ^ 3 := Nat.mul_le_mul hUb h3
      _ ≤ U_b * ((N * U_b + U_d) ^ 3 + (2 * M + U_b + K + d) * (N * U_b + U_d) ^ 2 +
            M * N * (N * U_b + U_d) + 1) :=
        Nat.mul_le_mul_left U_b (by omega)
  have hcube : ((N : ℝ) ^ 3) ≤ (bsRisZfComplexity M N U_b K d U_d : ℝ) := by
    exact_mod_cast hcube_nat
  have hCN_le : C ≤ c * (N : ℝ) := by
    have hdiv : C / c ≤ (N : ℝ) := by
      have hceil : C / c ≤ (Nat.ceil (C / c) : ℝ) := Nat.le_ceil _
      have hn : ((Nat.ceil (C / c) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgeC
      push_cast at hn
      linarith
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hdiv
  calc
    (bsUeZfComplexity M N U_b U_d : ℝ) ≤ C * (N : ℝ) ^ 2 := hCN
    _ ≤ c * (N : ℝ) * (N : ℝ) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
    _ = c * (N : ℝ) ^ 3 := by ring
    _ ≤ c * (bsRisZfComplexity M N U_b K d U_d : ℝ) :=
      mul_le_mul_of_nonneg_left hcube (le_of_lt hc)

end Papers.arxiv_2303_04272
