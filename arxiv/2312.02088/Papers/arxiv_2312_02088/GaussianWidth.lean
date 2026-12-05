module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.WStateRank
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2312_02088.Defs

/-!
# Gaussian Width Framework, Rank-Two Orthogonal Projections, and Tensor Format Embeddings

This module formalizes the mathematical results of `arXiv:2312.02088v2` from Section 2 (cone
properties of canonical, Tucker, and Tensor-Train low-rank sets), Section 3 (the Gaussian width /
$\mathcal{K}$-norm filtration framework and rank-one to rank-two reduction), Section 4 (rank-two
Kronecker factor parametrization, the $W$-state unbounded condition number closure example
`\label{eq:unboundcond}`, and Lemma 4.1 `\label{lemma:widthtoq}`), Section 5 (Tucker rank-$R$ to
canonical rank-$R^d$ embedding), and Section 6 (exact rank-one tensorization of quantized wireless
steering vectors).

## Main declarations

* `Papers.arxiv_2312_02088.isCone_cpLowRankSet`,
  `Papers.arxiv_2312_02088.isCone_tuckerLowRankSet`,
  `Papers.arxiv_2312_02088.isCone_ttLowRankSet`:
  cone condition (`\label{eq:cone}`) for the canonical, Tucker, and Tensor-Train low-rank sets.
* `Papers.arxiv_2312_02088.satisfiesApproxHyp_of_isOptimal`,
  `Papers.arxiv_2312_02088.sq_frobeniusNorm_sub_add_eq`,
  `Papers.arxiv_2312_02088.sq_frobeniusNorm_sub_le_two_mul_frobeniusInner`,
  `Papers.arxiv_2312_02088.filtrationError_le_two_mul_kNorm`:
  Section 3 derivation of the fundamental Gaussian-width filtration bound (`\label{eq:gauss}`).
* `Papers.arxiv_2312_02088.kNorm_nonneg`, `Papers.arxiv_2312_02088.kNorm_le_frobeniusNorm`,
  `Papers.arxiv_2312_02088.kNorm_smul`, `Papers.arxiv_2312_02088.kNorm_add_le`,
  `Papers.arxiv_2312_02088.kNorm_cpLowRankSet_eq_zero_iff`,
  `Papers.arxiv_2312_02088.sInf_sq_frobeniusNorm_sub_eq`,
  `Papers.arxiv_2312_02088.cpLowRankSet_one_sub_self_eq_two`,
  `Papers.arxiv_2312_02088.kNorm_cpLowRankSet_one_eq_rankTwoWidthSup`,
  `Papers.arxiv_2312_02088.filtrationError_le_two_mul_rankTwoWidthSup`:
  norm and best-approximation properties of $\|\mathbf{N}\|_{\mathcal{K}}$ and reduction of the
  rank-one case to rank-two canonical tensors.
* `Papers.arxiv_2312_02088.exists_kroneckerFactorMatrix_mulVec_of_cpRank_le_two`,
  `Papers.arxiv_2312_02088.cpRank_colMajorVecEquiv_symm_kroneckerFactorMatrix_mulVec_le_two`:
  rank-two unit-factor Kronecker parametrization (`\label{eq:parrank2}`).
* `Papers.arxiv_2312_02088.wStateBasis`,
  `Papers.arxiv_2312_02088.isOrthonormalCols_wStateBasis`,
  `Papers.arxiv_2312_02088.wStateBasis_not_mem_q2Infty`,
  `Papers.arxiv_2312_02088.wStateBasis_not_mem_q2Omega`,
  `Papers.arxiv_2312_02088.wStateBasis_mem_q2Set`:
  the $2 \times 2 \times 2$ $W$-state boundary basis $\hat{Q} \in \mathcal{Q}_2 \setminus
  \mathcal{Q}_{2,\infty}$ (repaired indices for `\label{eq:unboundcond}`).
* `Papers.arxiv_2312_02088.q2Infty_nonempty`, `Papers.arxiv_2312_02088.q2Set_nonempty`,
  `Papers.arxiv_2312_02088.isCompact_q2Set`,
  `Papers.arxiv_2312_02088.rankTwoWidthSup_eq_sSup_q2Infty`,
  `Papers.arxiv_2312_02088.rankTwoWidthSup_eq_sSup_q2Set`,
  `Papers.arxiv_2312_02088.exists_mem_q2Set_projNorm_eq_rankTwoWidthSup`:
  Lemma 4.1 (Structured orthogonal projection, `\label{lemma:widthtoq}`).
* `Papers.arxiv_2312_02088.cpRank_tuckerDecomp_eval_le`,
  `Papers.arxiv_2312_02088.steeringVec`, `Papers.arxiv_2312_02088.steeringModeFactors`,
  `Papers.arxiv_2312_02088.colMajorVecEquiv_symm_steeringVec_eq_outerProd`,
  `Papers.arxiv_2312_02088.cpRank_colMajorVecEquiv_symm_steeringVec`:
  Section 5 Tucker-to-CP rank bound (`R^d`) and Section 6 quantized steering vector rank-one
  representation.

## Source correspondence

* `article.tex`, Section 2 (`\label{eq:set}`, `\label{eq:cone}`):
  `isCone_cpLowRankSet`, `isCone_tuckerLowRankSet`, `isCone_ttLowRankSet`.
* `article.tex`, Section 3 (`\label{eq:hypo}`, `\label{eq:gauss}`,
  `\label{eq:knorm}`): `satisfiesApproxHyp_of_isOptimal`, `sq_frobeniusNorm_sub_add_eq`,
  `sq_frobeniusNorm_sub_le_two_mul_frobeniusInner`, `filtrationError_le_two_mul_kNorm`,
  `kNorm_le_frobeniusNorm`, `sInf_sq_frobeniusNorm_sub_eq`,
  `cpLowRankSet_one_sub_self_eq_two`, `kNorm_cpLowRankSet_one_eq_rankTwoWidthSup`,
  `filtrationError_le_two_mul_rankTwoWidthSup`.
* `article.tex`, Section 4 (`\label{eq:parrank2}`,
  `\label{eq:unboundcond}`, `\label{lemma:widthtoq}`):
  `exists_kroneckerFactorMatrix_mulVec_of_cpRank_le_two`, `wStateBasis`,
  `wStateBasis_not_mem_q2Omega`, `wStateBasis_mem_q2Set`,
  `rankTwoWidthSup_eq_sSup_q2Set`, `exists_mem_q2Set_projNorm_eq_rankTwoWidthSup`.
* `article.tex`, Sections 5 & 6 (`article.tex:702`,
  `article.tex:746-753`): `cpRank_tuckerDecomp_eval_le`,
  `colMajorVecEquiv_symm_steeringVec_eq_outerProd`,
  `cpRank_colMajorVecEquiv_symm_steeringVec`.

## Formalization notes

* Section 4, eq. `\label{eq:unboundcond}` (`article.tex:241-254`): the printed $8 \times 2$ matrix
  places $1/\sqrt{3}$ at $0$-indexed rows $1, 3, 7$ ($1$-indexed rows $2, 4, 8$), which does not
  belong to $\mathcal{Q}_2$ (disproved in `Papers.arxiv_2312_02088.Errata`,
  `paperUnboundCondBasis_not_mem_q2Set`); the intended $3$-qubit $W$-state basis places
  $1/\sqrt{3}$ at $0$-indexed rows $1, 2, 4$ (`wStateBasis`). See
  `Papers/arxiv_2312_02088/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2312_02088

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius Pointwise Topology

/-! ### 1. Section 2: Cone Condition for Low-Rank Tensor Formats -/

section ConeConditions

variable {d : ℕ}

/-- The set of tensors $\mathcal{K}_{\mathrm{CP}}(R)$ of canonical polyadic rank at most $R$
satisfies the cone condition (`\label{eq:set}`, `\label{eq:cone}`). -/
theorem isCone_cpLowRankSet (m : Fin d → ℕ) (R : ℕ) : IsCone (cpLowRankSet m R) := by
  rw [isCone_iff]
  intro α T hT
  rw [mem_cpLowRankSet_iff] at hT ⊢
  exact (cpRank_smul_le α T).trans hT

/-- The set of tensors $\mathcal{K}_{\mathrm{Tucker}}(R)$ of multilinear (Tucker) rank at most $R$
satisfies the cone condition (`\label{eq:set}`, `\label{eq:cone}`). -/
theorem isCone_tuckerLowRankSet (m : Fin d → ℕ) (R : ℕ) : IsCone (tuckerLowRankSet m R) := by
  rw [isCone_iff]
  intro α T hT
  rw [mem_tuckerLowRankSet_iff] at hT ⊢
  intro s
  have hsmul : modeUnfold s (α • T) =
      (α • (1 : Matrix (Fin (m s)) (Fin (m s)) ℝ)) * modeUnfold s T := by
    ext i rest
    simp [modeUnfold_apply]
  rw [hsmul]
  exact (Matrix.rank_mul_le_right _ _).trans (hT s)

/-- The set of tensors $\mathcal{K}_{\mathrm{TT}}(R)$ of Tensor-Train rank at most $R$ satisfies
the cone condition (`\label{eq:set}`, `\label{eq:cone}`). -/
theorem isCone_ttLowRankSet (m : Fin (d + 1) → ℕ) (R : ℕ) : IsCone (ttLowRankSet m R) := by
  rw [isCone_iff]
  intro α T hT
  rw [mem_ttLowRankSet_iff] at hT ⊢
  exact HasTTRankAtMost.smul α hT

end ConeConditions

/-! ### 2. Section 3: Gaussian Width Framework and $\mathcal{K}$-Norm Properties -/

section GaussianWidthFramework

variable {d : ℕ} {m : Fin d → ℕ}

/-- Any optimal approximation operator $\mathcal{P}_{\mathcal{K}}$ onto $\mathcal{K}$ satisfies the
approximation hypothesis `\label{eq:hypo}` whenever $\mathbf{T} \in \mathcal{K}$
(`article.tex:166`). -/
theorem satisfiesApproxHyp_of_isOptimal
    {K : Set (((s : Fin d) → Fin (m s)) → ℝ)}
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ} (hT : T ∈ K)
    (hopt : ∀ S ∈ K, frobeniusNorm (P_K (T + N) - (T + N)) ≤ frobeniusNorm (S - (T + N))) :
    SatisfiesApproxHyp P_K T N := by
  rw [satisfiesApproxHyp_iff]
  have h1 := hopt T hT
  have hsub : T - (T + N) = -N := by abel
  rwa [hsub, frobeniusNorm_neg] at h1

/-- Polarization expansion of the squared Frobenius norm of a tensor difference
$\|\mathbf{A} - \mathbf{B}\|_F^2 = \|\mathbf{A}\|_F^2 + \|\mathbf{B}\|_F^2 -
2 (\mathbf{A}, \mathbf{B})_F$. -/
theorem sq_frobeniusNorm_sub (A B : ((s : Fin d) → Fin (m s)) → ℝ) :
    frobeniusNorm (A - B) ^ 2 =
      frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * frobeniusInner A B := by
  rw [sq_frobeniusNorm, sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_sub_left,
    frobeniusInner_sub_right, frobeniusInner_sub_right, frobeniusInner_comm B A]
  ring

/-- The arithmetic identity expanding $\|\mathcal{P}_{\mathcal{K}}(\tilde{\mathbf{T}}) -
\tilde{\mathbf{T}}\|_F^2$ (`article.tex:169-173`), where $\tilde{\mathbf{T}} = \mathbf{T} +
\mathbf{N}$. -/
theorem sq_frobeniusNorm_sub_add_eq
    (P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ)
    (T N : ((s : Fin d) → Fin (m s)) → ℝ) :
    frobeniusNorm (P_K (T + N) - (T + N)) ^ 2 =
      frobeniusNorm (P_K (T + N) - T) ^ 2 + frobeniusNorm N ^ 2 -
        2 * frobeniusInner (P_K (T + N) - T) N := by
  have hrew : P_K (T + N) - (T + N) = (P_K (T + N) - T) - N := by abel
  rw [hrew, sq_frobeniusNorm_sub]

/-- Under the approximation hypothesis `\label{eq:hypo}`, the squared filtration error is bounded by
$2 (\mathcal{P}_{\mathcal{K}}(\mathbf{T} + \mathbf{N}) - \mathbf{T}, \mathbf{N})_F$
(`article.tex:175-177`). -/
theorem sq_frobeniusNorm_sub_le_two_mul_frobeniusInner
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ} (hHyp : SatisfiesApproxHyp P_K T N) :
    frobeniusNorm (P_K (T + N) - T) ^ 2 ≤ 2 * frobeniusInner (P_K (T + N) - T) N := by
  rw [satisfiesApproxHyp_iff] at hHyp
  have hsq : frobeniusNorm (P_K (T + N) - (T + N)) ^ 2 ≤ frobeniusNorm N ^ 2 :=
    pow_le_pow_left₀ (frobeniusNorm_nonneg _) hHyp 2
  rw [sq_frobeniusNorm_sub_add_eq] at hsq
  linarith

private theorem bddAbove_kNormSet (K : Set (((s : Fin d) → Fin (m s)) → ℝ))
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    BddAbove {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner N V} := by
  refine ⟨frobeniusNorm N, ?_⟩
  rintro x ⟨V, -, hnorm, rfl⟩
  calc frobeniusInner N V ≤ |frobeniusInner N V| := le_abs_self _
    _ ≤ frobeniusNorm N * frobeniusNorm V := abs_frobeniusInner_le_mul_frobeniusNorm N V
    _ = frobeniusNorm N := by rw [hnorm, mul_one]

/-- Every unit-norm difference vector $\mathbf{V} \in \mathcal{K} - \mathcal{K}$ satisfies
$(\mathbf{N}, \mathbf{V})_F \le \|\mathbf{N}\|_{\mathcal{K}}$ (`\label{eq:knorm}`). -/
theorem frobeniusInner_le_kNorm {K : Set (((s : Fin d) → Fin (m s)) → ℝ)}
    {V : ((s : Fin d) → Fin (m s)) → ℝ} (hV : V ∈ K - K) (hnorm : frobeniusNorm V = 1)
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    frobeniusInner N V ≤ kNorm K N := by
  rw [kNorm_def]
  exact le_csSup (bddAbove_kNormSet K N) ⟨V, hV, hnorm, rfl⟩

/-- When $\mathcal{K}$ satisfies the cone condition, $\|\mathbf{N}\|_{\mathcal{K}} \ge 0$. -/
theorem kNorm_nonneg {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K)
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    0 ≤ kNorm K N := by
  by_cases hex : ∃ V ∈ K - K, frobeniusNorm V = 1
  · rcases hex with ⟨V, hV, hnorm⟩
    have hnegV : -V ∈ K - K := hK.sub_self.neg_mem hV
    have hnegnorm : frobeniusNorm (-V) = 1 := by rw [frobeniusNorm_neg, hnorm]
    have h1 := frobeniusInner_le_kNorm hV hnorm N
    have h2 := frobeniusInner_le_kNorm hnegV hnegnorm N
    rw [frobeniusInner_neg_right] at h2
    linarith
  · have hemp : {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner N V} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, hnorm, -⟩
      exact hex ⟨V, hV, hnorm⟩
    rw [kNorm_def, hemp, Real.sSup_empty]

/-- For any set $\mathcal{K}$ and tensor $\mathbf{N}$, $\|\mathbf{N}\|_{\mathcal{K}} \le
\|\mathbf{N}\|_F$ (`article.tex:194-196`). -/
theorem kNorm_le_frobeniusNorm (K : Set (((s : Fin d) → Fin (m s)) → ℝ))
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm K N ≤ frobeniusNorm N := by
  rw [kNorm_def]
  by_cases hne : {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner N V}.Nonempty
  · refine csSup_le hne ?_
    rintro x ⟨V, -, hnorm, rfl⟩
    calc frobeniusInner N V ≤ |frobeniusInner N V| := le_abs_self _
      _ ≤ frobeniusNorm N * frobeniusNorm V := abs_frobeniusInner_le_mul_frobeniusNorm N V
      _ = frobeniusNorm N := by rw [hnorm, mul_one]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact frobeniusNorm_nonneg N

/-- Normalized error direction bound (`article.tex:180-186`): when the filtration error is nonzero,
the unit vector $\mathbf{Z} = (\|\mathcal{P}_{\mathcal{K}}(\mathbf{T} + \mathbf{N}) -
\mathbf{T}\|_F)^{-1} (\mathcal{P}_{\mathcal{K}}(\mathbf{T} + \mathbf{N}) - \mathbf{T})$ belongs to
$\mathcal{K} - \mathcal{K}$, has unit Frobenius norm, and satisfies
$\varepsilon_{\mathcal{P}_{\mathcal{K}}}(\mathbf{T}, \mathbf{N}) \le 2 (\mathbf{N}, \mathbf{Z})_F
\le 2 \|\mathbf{N}\|_{\mathcal{K}}$. -/
theorem filtrationError_le_two_mul_frobeniusInner_unitDir
    {K : Set (((s : Fin d) → Fin (m s)) → ℝ)}
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ} (hK : IsCone K) (hT : T ∈ K)
    (hPK : P_K (T + N) ∈ K) (hHyp : SatisfiesApproxHyp P_K T N)
    (hne : filtrationError P_K T N ≠ 0) :
    let Z := (filtrationError P_K T N)⁻¹ • (P_K (T + N) - T)
    Z ∈ K - K ∧ frobeniusNorm Z = 1 ∧
      filtrationError P_K T N ≤ 2 * frobeniusInner N Z ∧
      frobeniusInner N Z ≤ kNorm K N := by
  intro Z
  have hpos : 0 < filtrationError P_K T N :=
    lt_of_le_of_ne (filtrationError_nonneg P_K T N) hne.symm
  have hZmem : Z ∈ K - K :=
    hK.sub_self.smul_mem (filtrationError P_K T N)⁻¹ (Set.sub_mem_sub hPK hT)
  have hZnorm : frobeniusNorm Z = 1 := by
    dsimp only [Z]
    rw [frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos), ← filtrationError_def,
      inv_mul_cancel₀ hne]
  have hquad := sq_frobeniusNorm_sub_le_two_mul_frobeniusInner hHyp
  rw [← filtrationError_def, sq, frobeniusInner_comm] at hquad
  have hbound : filtrationError P_K T N ≤ 2 * frobeniusInner N Z := by
    dsimp only [Z]
    rw [frobeniusInner_smul_right, ← mul_assoc, mul_comm 2, mul_assoc,
      le_inv_mul_iff₀ hpos, mul_comm]
    exact hquad
  exact ⟨hZmem, hZnorm, hbound, frobeniusInner_le_kNorm hZmem hZnorm N⟩

/-- **Fundamental Gaussian-width filtration error bound** (`\label{eq:gauss}`,
`article.tex:185-188`): under the cone condition `\label{eq:cone}` and the approximation hypothesis
`\label{eq:hypo}`, $\varepsilon_{\mathcal{P}_{\mathcal{K}}}(\mathbf{T}, \mathbf{N}) \le
2 \|\mathbf{N}\|_{\mathcal{K}}$. -/
theorem filtrationError_le_two_mul_kNorm
    {K : Set (((s : Fin d) → Fin (m s)) → ℝ)}
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ} (hK : IsCone K) (hT : T ∈ K)
    (hPK : P_K (T + N) ∈ K) (hHyp : SatisfiesApproxHyp P_K T N) :
    filtrationError P_K T N ≤ 2 * kNorm K N := by
  by_cases hne : filtrationError P_K T N = 0
  · rw [hne]
    linarith [kNorm_nonneg hK N]
  · obtain ⟨-, -, h1, h2⟩ := filtrationError_le_two_mul_frobeniusInner_unitDir hK hT hPK hHyp hne
    linarith

/-- For any cone $\mathcal{K}$, the $\mathcal{K}$-norm is invariant under negation:
$\|-\mathbf{N}\|_{\mathcal{K}} = \|\mathbf{N}\|_{\mathcal{K}}$. -/
theorem kNorm_neg {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K)
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm K (-N) = kNorm K N := by
  rw [kNorm_def, kNorm_def]
  congr 1
  ext x
  constructor
  · rintro ⟨V, hV, hnorm, rfl⟩
    refine ⟨-V, hK.sub_self.neg_mem hV, by rw [frobeniusNorm_neg, hnorm], ?_⟩
    rw [frobeniusInner_neg_left, frobeniusInner_neg_right]
  · rintro ⟨V, hV, hnorm, rfl⟩
    refine ⟨-V, hK.sub_self.neg_mem hV, by rw [frobeniusNorm_neg, hnorm], ?_⟩
    rw [frobeniusInner_neg_left, frobeniusInner_neg_right, neg_neg]

/-- Absolute homogeneity of $\|\cdot\|_{\mathcal{K}}$ when $\mathcal{K}$ is a cone
(`article.tex:196`). -/
theorem kNorm_smul {K : Set (((s : Fin d) → Fin (m s)) → ℝ)} (hK : IsCone K)
    (c : ℝ) (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm K (c • N) = |c| * kNorm K N := by
  have hnonneg : ∀ {a : ℝ}, 0 ≤ a →
      ∀ M : ((s : Fin d) → Fin (m s)) → ℝ, kNorm K (a • M) = a * kNorm K M := by
    intro a ha M
    by_cases hex : ∃ V ∈ K - K, frobeniusNorm V = 1
    · rcases hex with ⟨V₀, hV₀, hnorm₀⟩
      apply le_antisymm
      · rw [kNorm_def]
        refine csSup_le ⟨frobeniusInner (a • M) V₀, V₀, hV₀, hnorm₀, rfl⟩ ?_
        rintro x ⟨V, hV, hnorm, rfl⟩
        rw [frobeniusInner_smul_left]
        exact mul_le_mul_of_nonneg_left (frobeniusInner_le_kNorm hV hnorm M) ha
      · rcases eq_or_lt_of_le ha with rfl | hpos
        · rw [zero_smul, zero_mul]
          exact kNorm_nonneg hK 0
        · rw [← le_div_iff₀' hpos, kNorm_def]
          refine csSup_le ⟨frobeniusInner M V₀, V₀, hV₀, hnorm₀, rfl⟩ ?_
          rintro x ⟨V, hV, hnorm, rfl⟩
          rw [le_div_iff₀' hpos, ← frobeniusInner_smul_left]
          exact frobeniusInner_le_kNorm hV hnorm (a • M)
    · have hemp : ∀ B : ((s : Fin d) → Fin (m s)) → ℝ,
          {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner B V} = ∅ := by
        intro B; ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨V, hV, hnorm, -⟩; exact hex ⟨V, hV, hnorm⟩
      rw [kNorm_def, kNorm_def, hemp, hemp, Real.sSup_empty, mul_zero]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, hnonneg hc N]
  · have hrew : c • N = (-c) • (-N) := by rw [neg_smul_neg]
    rw [abs_of_nonpos hc, hrew, hnonneg (neg_nonneg.mpr hc) (-N), kNorm_neg hK N]

/-- Subadditivity (triangle inequality) of $\|\cdot\|_{\mathcal{K}}$ (`article.tex:196`). -/
theorem kNorm_add_le (K : Set (((s : Fin d) → Fin (m s)) → ℝ))
    (N₁ N₂ : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm K (N₁ + N₂) ≤ kNorm K N₁ + kNorm K N₂ := by
  by_cases hex : ∃ V ∈ K - K, frobeniusNorm V = 1
  · rcases hex with ⟨V₀, hV₀, hnorm₀⟩
    rw [kNorm_def]
    refine csSup_le ⟨frobeniusInner (N₁ + N₂) V₀, V₀, hV₀, hnorm₀, rfl⟩ ?_
    rintro x ⟨V, hV, hnorm, rfl⟩
    rw [frobeniusInner_add_left]
    exact add_le_add (frobeniusInner_le_kNorm hV hnorm N₁) (frobeniusInner_le_kNorm hV hnorm N₂)
  · have hemp : ∀ B : ((s : Fin d) → Fin (m s)) → ℝ,
        {x : ℝ | ∃ V ∈ K - K, frobeniusNorm V = 1 ∧ x = frobeniusInner B V} = ∅ := by
      intro B; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨V, hV, hnorm, -⟩; exact hex ⟨V, hV, hnorm⟩
    rw [kNorm_def, kNorm_def, kNorm_def, hemp, hemp, hemp, Real.sSup_empty, add_zero]

/-- Positive definiteness of $\|\cdot\|_{\mathcal{K}_{\mathrm{CP}}(R)}$ for $R \ge 1$
(`article.tex:196`): $\|\mathbf{N}\|_{\mathcal{K}_{\mathrm{CP}}(R)} = 0 \iff \mathbf{N} = 0$. -/
theorem kNorm_cpLowRankSet_eq_zero_iff {R : ℕ} (hR : 1 ≤ R)
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm (cpLowRankSet m R) N = 0 ↔ N = 0 := by
  constructor
  · intro hk
    ext i
    have hE_mem : outerProd (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ)) ∈
        cpLowRankSet m R - cpLowRankSet m R := by
      have h1 : outerProd (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ)) ∈ cpLowRankSet m R :=
        mem_cpLowRankSet_iff.mpr ((cpRank_outerProd_le_one _).trans hR)
      simpa using Set.sub_mem_sub h1 (zero_mem_cpLowRankSet m R)
    have hE_unit : IsUnitModeFactors (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ)) :=
      isUnitModeFactors_iff.mpr fun s ↦ by simp [dotProduct, Pi.single_apply]
    have hE_norm : frobeniusNorm (outerProd (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ))) = 1 :=
      hE_unit.frobeniusNorm_outerProd
    have hinner : frobeniusInner N (outerProd (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ))) =
        N i := by
      rw [outerProd_single_one, frobeniusInner_comm, frobeniusInner_eq_dotProduct]
      simp
    have hle1 : N i ≤ kNorm (cpLowRankSet m R) N := by
      rw [← hinner]
      exact frobeniusInner_le_kNorm hE_mem hE_norm N
    have hle2 : -N i ≤ kNorm (cpLowRankSet m R) N := by
      have hneg_mem := (isCone_cpLowRankSet m R).sub_self.neg_mem hE_mem
      have hneg_norm : frobeniusNorm (-outerProd (fun s ↦ (Pi.single (i s) 1 : Fin (m s) → ℝ))) =
          1 := by rw [frobeniusNorm_neg, hE_norm]
      have h := frobeniusInner_le_kNorm hneg_mem hneg_norm N
      rwa [frobeniusInner_neg_right, hinner] at h
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl
    apply le_antisymm
    · simpa using kNorm_le_frobeniusNorm (cpLowRankSet m R) 0
    · exact kNorm_nonneg (isCone_cpLowRankSet m R) 0

/-- **Optimal approximation identity in $\mathcal{K} - \mathcal{K}$** (`article.tex:199-201`):
for any cone $\mathcal{K}$ containing a unit-norm difference vector in $\mathcal{K} - \mathcal{K}$,
$$\inf_{\mathbf{Z} \in \mathcal{K} - \mathcal{K}} \|\mathbf{N} - \mathbf{Z}\|_F^2 =
  \|\mathbf{N}\|_F^2 - \|\mathbf{N}\|_{\mathcal{K}}^2.$$ -/
theorem sInf_sq_frobeniusNorm_sub_eq {K : Set (((s : Fin d) → Fin (m s)) → ℝ)}
    (hK : IsCone K) (hex : ∃ V ∈ K - K, frobeniusNorm V = 1)
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    sInf {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2} =
      frobeniusNorm N ^ 2 - kNorm K N ^ 2 := by
  rcases hex with ⟨V₀, hV₀, hnorm₀⟩
  have hKsub : IsCone (K - K) := hK.sub_self
  have hzero_mem : (0 : ((s : Fin d) → Fin (m s)) → ℝ) ∈ K - K :=
    hKsub.zero_mem ⟨V₀, hV₀⟩
  have hne : {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2}.Nonempty :=
    ⟨frobeniusNorm (N - 0) ^ 2, 0, hzero_mem, rfl⟩
  have hbdd : BddBelow {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2} := by
    refine ⟨0, ?_⟩
    rintro y ⟨Z, -, rfl⟩
    exact sq_nonneg _
  apply le_antisymm
  · have hle_zero :
        sInf {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2} ≤ frobeniusNorm N ^ 2 := by
      have h := csInf_le hbdd ⟨0, hzero_mem, rfl⟩
      simpa using h
    have hk_le :
        kNorm K N ≤
          Real.sqrt (frobeniusNorm N ^ 2 -
            sInf {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2}) := by
      rw [kNorm_def]
      refine csSup_le ⟨frobeniusInner N V₀, V₀, hV₀, hnorm₀, rfl⟩ ?_
      rintro x ⟨V, hV, hnorm, rfl⟩
      rcases le_or_gt (frobeniusInner N V) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · have hZmem : frobeniusInner N V • V ∈ K - K := hKsub.smul_mem (frobeniusInner N V) hV
        have hsq_eq : frobeniusNorm (N - frobeniusInner N V • V) ^ 2 =
            frobeniusNorm N ^ 2 - frobeniusInner N V ^ 2 := by
          rw [sq_frobeniusNorm_sub, frobeniusNorm_smul, hnorm, mul_one, sq_abs,
            frobeniusInner_smul_right]
          ring
        have hinf_le : sInf {y : ℝ | ∃ Z ∈ K - K, y = frobeniusNorm (N - Z) ^ 2} ≤
            frobeniusNorm N ^ 2 - frobeniusInner N V ^ 2 :=
          csInf_le hbdd ⟨frobeniusInner N V • V, hZmem, hsq_eq.symm⟩
        rw [← Real.sqrt_sq hpos.le]
        exact Real.sqrt_le_sqrt (by linarith)
    have hsq := pow_le_pow_left₀ (kNorm_nonneg hK N) hk_le 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hle_zero)] at hsq
    linarith
  · refine le_csInf hne ?_
    rintro y ⟨Z, hZ, rfl⟩
    by_cases hZ0 : Z = 0
    · subst hZ0
      simp only [sub_zero]
      linarith [sq_nonneg (kNorm K N)]
    · have hZpos : 0 < frobeniusNorm Z :=
        lt_of_le_of_ne (frobeniusNorm_nonneg Z) (Ne.symm (mt (frobeniusNorm_eq_zero Z).mp hZ0))
      let V := (frobeniusNorm Z)⁻¹ • Z
      have hV : V ∈ K - K := hKsub.smul_mem (frobeniusNorm Z)⁻¹ hZ
      have hVnorm : frobeniusNorm V = 1 := by
        dsimp only [V]
        rw [frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hZpos), inv_mul_cancel₀ hZpos.ne']
      have hZ_eq : Z = frobeniusNorm Z • V := by
        dsimp only [V]
        rw [smul_smul, mul_inv_cancel₀ hZpos.ne', one_smul]
      have h1 : frobeniusInner N V ≤ kNorm K N := frobeniusInner_le_kNorm hV hVnorm N
      have h2 : -frobeniusInner N V ≤ kNorm K N := by
        have h := frobeniusInner_le_kNorm (hKsub.neg_mem hV)
          (by rw [frobeniusNorm_neg, hVnorm]) N
        rwa [frobeniusInner_neg_right] at h
      have hsq_inner : frobeniusInner N V ^ 2 ≤ kNorm K N ^ 2 :=
        sq_le_sq.mpr (by rw [abs_le, abs_of_nonneg (kNorm_nonneg hK N)]; exact ⟨by linarith, h1⟩)
      have hdecomp : frobeniusNorm (N - Z) ^ 2 =
          frobeniusNorm N ^ 2 - frobeniusInner N V ^ 2 +
            (frobeniusNorm Z - frobeniusInner N V) ^ 2 := by
        conv_lhs => rw [hZ_eq]
        rw [sq_frobeniusNorm_sub, frobeniusNorm_smul, hVnorm, mul_one, sq_abs,
          frobeniusInner_smul_right]
        ring
      linarith [sq_nonneg (frobeniusNorm Z - frobeniusInner N V)]

/-- For rank-one canonical tensors $\mathcal{K} = \mathcal{K}_{\mathrm{CP}}(1)$, the difference set
$\mathcal{K} - \mathcal{K}$ is exactly the set $\mathcal{K}_{\mathrm{CP}}(2)$ of tensors of
canonical rank at most $2$ (`article.tex:205-208`). -/
theorem cpLowRankSet_one_sub_self_eq_two (m : Fin d → ℕ) :
    cpLowRankSet m 1 - cpLowRankSet m 1 = cpLowRankSet m 2 := by
  ext V
  simp only [Set.mem_sub, mem_cpLowRankSet_iff]
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    rw [sub_eq_add_neg]
    calc cpRank (A + -B) ≤ cpRank A + cpRank (-B) := cpRank_add_le A (-B)
      _ = cpRank A + cpRank ((-1 : ℝ) • B) := by rw [neg_one_smul]
      _ ≤ 1 + 1 := add_le_add hA ((cpRank_smul_le (-1 : ℝ) B).trans hB)
  · intro hV
    rcases cpRank_le_iff.mp hV with ⟨c, u, rfl⟩
    refine ⟨c 0 • outerProd (u 0), ?_, (-c 1) • outerProd (u 1), ?_, ?_⟩
    · exact (cpRank_smul_le (c 0) _).trans (cpRank_outerProd_le_one _)
    · exact (cpRank_smul_le (-c 1) _).trans (cpRank_outerProd_le_one _)
    · rw [Fin.sum_univ_two, neg_smul, sub_neg_eq_add]

/-- For $\mathcal{K} = \mathcal{K}_{\mathrm{CP}}(1)$, the $\mathcal{K}$-norm
$\|\mathbf{N}\|_{\mathcal{K}}$ coincides with the rank-two directional width supremum
`rankTwoWidthSup N` (`article.tex:205-215`, `\label{eq:target2}`). -/
theorem kNorm_cpLowRankSet_one_eq_rankTwoWidthSup (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    kNorm (cpLowRankSet m 1) N = rankTwoWidthSup N := by
  rw [kNorm_def, cpLowRankSet_one_sub_self_eq_two, rankTwoWidthSup_def]
  simp only [mem_cpLowRankSet_iff]

/-- Specialization of `\label{eq:gauss}` to rank-one tensor filtration (`article.tex:205-215`):
under `\label{eq:hypo}`, $\varepsilon_{\mathcal{P}_{\mathcal{K}}}(\mathbf{T}, \mathbf{N}) \le
2 \sup_{\mathrm{rank}(\mathbf{V}) \le 2, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F$. -/
theorem filtrationError_le_two_mul_rankTwoWidthSup
    {P_K : (((s : Fin d) → Fin (m s)) → ℝ) → ((s : Fin d) → Fin (m s)) → ℝ}
    {T N : ((s : Fin d) → Fin (m s)) → ℝ}
    (hT : T ∈ cpLowRankSet m 1) (hPK : P_K (T + N) ∈ cpLowRankSet m 1)
    (hHyp : SatisfiesApproxHyp P_K T N) :
    filtrationError P_K T N ≤ 2 * rankTwoWidthSup N := by
  rw [← kNorm_cpLowRankSet_one_eq_rankTwoWidthSup]
  exact filtrationError_le_two_mul_kNorm (isCone_cpLowRankSet m 1) hT hPK hHyp

end GaussianWidthFramework

/-! ### 3. Section 4: Rank-Two Parametrization, $W$-State Closure Example, and Lemma 4.1 -/

section RankTwoParametrizationAndProjection

variable {d : ℕ} {m : Fin d → ℕ}

private theorem exists_isUnitModeFactors (hm : ∀ s : Fin d, 0 < m s) :
    ∃ w : (s : Fin d) → Fin (m s) → ℝ, IsUnitModeFactors w :=
  ⟨fun s ↦ Pi.single ⟨0, hm s⟩ 1,
    isUnitModeFactors_iff.mpr fun s ↦ by simp [dotProduct, Pi.single_apply]⟩

private theorem exists_unit_smul_outerProd (hm : ∀ s : Fin d, 0 < m s) (c : ℝ)
    (u : (s : Fin d) → Fin (m s) → ℝ) :
    ∃ (a : ℝ) (w : (s : Fin d) → Fin (m s) → ℝ),
      IsUnitModeFactors w ∧ c • outerProd u = a • outerProd w := by
  by_cases hzero : ∃ s : Fin d, dotProduct (u s) (u s) = 0
  · rcases hzero with ⟨s₀, hs₀⟩
    obtain ⟨w₀, hw₀⟩ := exists_isUnitModeFactors hm
    have hu0 : u s₀ = 0 := dotProduct_self_eq_zero.mp hs₀
    have hout0 : outerProd u = 0 := by
      ext i
      rw [outerProd_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hu0]; rfl)
    exact ⟨0, w₀, hw₀, by rw [hout0, smul_zero, zero_smul]⟩
  · push Not at hzero
    let r : Fin d → ℝ := fun s ↦ Real.sqrt (dotProduct (u s) (u s))
    have hr_pos : ∀ s : Fin d, 0 < r s := fun s ↦
      Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (hzero s).symm)
    let w : (s : Fin d) → Fin (m s) → ℝ := fun s ↦ (r s)⁻¹ • u s
    have hw : IsUnitModeFactors w := isUnitModeFactors_iff.mpr fun s ↦ by
      have hrs : r s ^ 2 = dotProduct (u s) (u s) :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      change dotProduct ((r s)⁻¹ • u s) ((r s)⁻¹ • u s) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        inv_pow, hrs, inv_mul_cancel₀ (hzero s)]
    refine ⟨c * ∏ s : Fin d, r s, w, hw, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, outerProd_apply, w, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, mul_assoc]
    rw [mul_inv_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun s _ ↦ (hr_pos s).ne')]

/-- **Rank-two unit-factor Kronecker parametrization** (`\label{eq:parrank2}`,
`article.tex:217-227`): every tensor $\mathbf{V}$ with canonical rank at most $2$ and positive mode
dimensions admits unit-norm mode factors $w_1, w_2$ and a coefficient vector $\alpha \in
\mathbb{R}^2$ such that $\mathrm{vec}(\mathbf{V}) = W \alpha$. -/
theorem exists_kroneckerFactorMatrix_mulVec_of_cpRank_le_two
    (hm : ∀ s : Fin d, 0 < m s) {V : ((s : Fin d) → Fin (m s)) → ℝ} (hV : cpRank V ≤ 2) :
    ∃ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (α : Fin 2 → ℝ),
      IsUnitModeFactors w₁ ∧ IsUnitModeFactors w₂ ∧
      colMajorVecEquiv ℝ m V = kroneckerFactorMatrix w₁ w₂ *ᵥ α := by
  rcases cpRank_le_iff.mp hV with ⟨c, u, rfl⟩
  obtain ⟨a₁, w₁, hw₁, h1⟩ := exists_unit_smul_outerProd hm (c 0) (u 0)
  obtain ⟨a₂, w₂, hw₂, h2⟩ := exists_unit_smul_outerProd hm (c 1) (u 1)
  refine ⟨w₁, w₂, ![a₁, a₂], hw₁, hw₂, ?_⟩
  rw [Fin.sum_univ_two, h1, h2, map_add, map_smul, map_smul,
    colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
    colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, kroneckerFactorMatrix_mulVec]
  rfl

/-- Converse of `\label{eq:parrank2}`: for any two mode-factor families $w_1, w_2$ and coefficient
vector $\alpha \in \mathbb{R}^2$, the unvectorized tensor $\mathrm{vec}^{-1}(W \alpha)$ has
canonical rank at most $2$. -/
theorem cpRank_colMajorVecEquiv_symm_kroneckerFactorMatrix_mulVec_le_two
    (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) (α : Fin 2 → ℝ) :
    cpRank ((colMajorVecEquiv ℝ m).symm (kroneckerFactorMatrix w₁ w₂ *ᵥ α)) ≤ 2 := by
  have heq : (colMajorVecEquiv ℝ m).symm (kroneckerFactorMatrix w₁ w₂ *ᵥ α) =
      α 0 • outerProd w₁ + α 1 • outerProd w₂ := by
    apply (colMajorVecEquiv ℝ m).injective
    rw [LinearEquiv.apply_symm_apply, kroneckerFactorMatrix_mulVec, map_add, map_smul, map_smul,
      colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
      colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec]
  rw [heq]
  calc cpRank (α 0 • outerProd w₁ + α 1 • outerProd w₂)
      ≤ cpRank (α 0 • outerProd w₁) + cpRank (α 1 • outerProd w₂) := cpRank_add_le _ _
    _ ≤ 1 + 1 := add_le_add ((cpRank_smul_le _ _).trans (cpRank_outerProd_le_one _))
        ((cpRank_smul_le _ _).trans (cpRank_outerProd_le_one _))

/-! #### Explicit two-column Gram-Schmidt QR helper for non-collinear unit Kronecker vectors -/

private noncomputable def gramSchmidtQ (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    Matrix (Fin (∏ s, m s)) (Fin 2) ℝ :=
  let x₁ := iteratedKroneckerVec w₁
  let x₂ := iteratedKroneckerVec w₂
  let c := dotProduct x₁ x₂
  let s := Real.sqrt (1 - c ^ 2)
  Matrix.of fun p j ↦ if j = 0 then x₁ p else s⁻¹ * (x₂ p - c * x₁ p)

private noncomputable def gramSchmidtR (w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let c := dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂)
  let s := Real.sqrt (1 - c ^ 2)
  !![1, c; 0, s]

private theorem gramSchmidtQ_isOrthonormalCols_and_mem_q2Infty
    {w₁ w₂ : (s : Fin d) → Fin (m s) → ℝ}
    (hw₁ : IsUnitModeFactors w₁) (hw₂ : IsUnitModeFactors w₂)
    (hc : dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ^ 2 < 1) :
    (gramSchmidtQ w₁ w₂).IsOrthonormalCols ∧
    kroneckerFactorMatrix w₁ w₂ = gramSchmidtQ w₁ w₂ * gramSchmidtR w₁ w₂ ∧
    0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 ∧
    gramSchmidtQ w₁ w₂ ∈ q2Infty m := by
  set x₁ := iteratedKroneckerVec w₁
  set x₂ := iteratedKroneckerVec w₂
  set c := dotProduct x₁ x₂
  set s := Real.sqrt (1 - c ^ 2)
  have hx₁ : dotProduct x₁ x₁ = 1 := hw₁.dotProduct_iteratedKroneckerVec_self
  have hx₂ : dotProduct x₂ x₂ = 1 := hw₂.dotProduct_iteratedKroneckerVec_self
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hc)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc.le)
  have hQ : (gramSchmidtQ w₁ w₂).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [gramSchmidtQ, Matrix.mul_apply, dotProduct] using hx₁
    · have h01 : ∑ p : Fin (∏ k, m k), x₁ p * (s⁻¹ * (x₂ p - c * x₁ p)) =
          s⁻¹ * dotProduct x₁ x₂ - s⁻¹ * c * dotProduct x₁ x₁ := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      change (∑ p : Fin (∏ k, m k), x₁ p * (s⁻¹ * (x₂ p - c * x₁ p))) = 0
      rw [h01, hx₁]
      change s⁻¹ * c - s⁻¹ * c * 1 = 0
      ring
    · have h10 : ∑ p : Fin (∏ k, m k), s⁻¹ * (x₂ p - c * x₁ p) * x₁ p =
          s⁻¹ * dotProduct x₁ x₂ - s⁻¹ * c * dotProduct x₁ x₁ := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      change (∑ p : Fin (∏ k, m k), s⁻¹ * (x₂ p - c * x₁ p) * x₁ p) = 0
      rw [h10, hx₁]
      change s⁻¹ * c - s⁻¹ * c * 1 = 0
      ring
    · have h11 : ∑ p : Fin (∏ k, m k),
            s⁻¹ * (x₂ p - c * x₁ p) * (s⁻¹ * (x₂ p - c * x₁ p)) =
          s⁻¹ ^ 2 * dotProduct x₂ x₂ - 2 * s⁻¹ ^ 2 * c * dotProduct x₁ x₂ +
            s⁻¹ ^ 2 * c ^ 2 * dotProduct x₁ x₁ := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      change (∑ p : Fin (∏ k, m k),
        s⁻¹ * (x₂ p - c * x₁ p) * (s⁻¹ * (x₂ p - c * x₁ p))) = 1
      rw [h11, hx₁, hx₂]
      change s⁻¹ ^ 2 * 1 - 2 * s⁻¹ ^ 2 * c * c + s⁻¹ ^ 2 * c ^ 2 * 1 = 1
      have hring : s⁻¹ ^ 2 * 1 - 2 * s⁻¹ ^ 2 * c * c + s⁻¹ ^ 2 * c ^ 2 * 1 =
          s⁻¹ ^ 2 * (1 - c ^ 2) := by ring
      rw [hring, ← hs_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs_ne)]
  have hQR : kroneckerFactorMatrix w₁ w₂ = gramSchmidtQ w₁ w₂ * gramSchmidtR w₁ w₂ := by
    ext p j
    fin_cases j
    · simp [gramSchmidtQ, gramSchmidtR, Matrix.mul_apply, Fin.sum_univ_two]
    · change kroneckerFactorMatrix w₁ w₂ p 1 = (gramSchmidtQ w₁ w₂ * gramSchmidtR w₁ w₂) p 1
      rw [kroneckerFactorMatrix_apply_one, Matrix.mul_apply, Fin.sum_univ_two]
      change x₂ p = x₁ p * c + s⁻¹ * (x₂ p - c * x₁ p) * s
      field_simp
      ring
  have hpos : 0 < (kroneckerFactorMatrix w₁ w₂).singularValue 1 := by
    rw [singularValue_pos_iff]
    let Rinv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -c * s⁻¹; 0, s⁻¹]
    have hRinvR : Rinv * gramSchmidtR w₁ w₂ = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Rinv, gramSchmidtR, Matrix.mul_apply, Fin.sum_univ_two]
      · change (Rinv * gramSchmidtR w₁ w₂) 0 1 = 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (1 : ℝ) * c + -c * s⁻¹ * s = 0
        rw [mul_assoc (-c), inv_mul_cancel₀ hs_ne]
        ring
      · simp [Rinv, gramSchmidtR, Matrix.mul_apply, Fin.sum_univ_two]
      · change (Rinv * gramSchmidtR w₁ w₂) 1 1 = 1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        change (0 : ℝ) * c + s⁻¹ * s = 1
        rw [zero_mul, zero_add, inv_mul_cancel₀ hs_ne]
    have hleft : (Rinv * (gramSchmidtQ w₁ w₂)ᵀ) * kroneckerFactorMatrix w₁ w₂ = 1 := by
      rw [hQR, Matrix.mul_assoc, ← Matrix.mul_assoc (gramSchmidtQ w₁ w₂)ᵀ,
        isOrthonormalCols_iff.mp hQ, Matrix.one_mul, hRinvR]
    have hrank : 2 ≤ (kroneckerFactorMatrix w₁ w₂).rank := by
      have h1 : ((Rinv * (gramSchmidtQ w₁ w₂)ᵀ) * kroneckerFactorMatrix w₁ w₂).rank ≤
          (kroneckerFactorMatrix w₁ w₂).rank :=
        Matrix.rank_mul_le_right _ _
      rwa [hleft, Matrix.rank_one, Fintype.card_fin] at h1
    omega
  exact ⟨hQ, hQR, hpos, mem_q2Infty_iff.mpr ⟨hQ, w₁, w₂, gramSchmidtR w₁ w₂, hw₁, hw₂, hQR, hpos⟩⟩

/-! #### Unbounded condition number $W$-state closure example (`\label{eq:unboundcond}`) -/

/-- The $8 \times 2$ orthonormal basis matrix $\hat{Q}$ of the $2 \times 2 \times 2$ $W$-state
closure example (`\label{eq:unboundcond}`, `article.tex:241-254`), whose first column is
$\mathrm{vec}(e_0 \otimes e_0 \otimes e_0)$ and whose second column is
$\frac{1}{\sqrt{3}} \mathrm{vec}(\mathbf{W}_3)$. -/
noncomputable def wStateBasis : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ :=
  Matrix.of fun p j ↦
    if j = 0 then
      colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2)
        (outerProd (fun _ : Fin 3 ↦ (Pi.single 0 1 : Fin 2 → ℝ))) p
    else
      (1 / Real.sqrt 3) *
        colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3) p

theorem wStateBasis_def :
    wStateBasis =
      Matrix.of fun p j ↦
        if j = 0 then
          colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2)
            (outerProd (fun _ : Fin 3 ↦ (Pi.single 0 1 : Fin 2 → ℝ))) p
        else
          (1 / Real.sqrt 3) *
            colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3) p := by rfl

private theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem frobeniusInner_wState_three_self :
    frobeniusInner (wState (R := ℝ) 3) (wState (R := ℝ) 3) = 3 := by
  let u : Fin 3 → Fin 3 → Fin 2 → ℝ := fun t k ↦
    Pi.single ((Pi.single t (1 : Fin 2) : Fin 3 → Fin 2) k) 1
  have hsum : wState (R := ℝ) 3 = ∑ t : Fin 3, (1 : ℝ) • outerProd (u t) := by
    simpa only [one_smul] using wState_eq_sum_outerProd (R := ℝ) 3
  have hunit : ∀ t k : Fin 3, dotProduct (u t k) (u t k) = 1 :=
    fun t k ↦ by simp [u, dotProduct, Pi.single_apply]
  have horth : Pairwise fun i j : Fin 3 ↦
      frobeniusInner (outerProd (u i)) (outerProd (u j)) = 0 := by
    intro i j hij
    rw [frobeniusInner_outerProd_eq_zero_iff]
    refine ⟨i, ?_⟩
    simp [u, dotProduct, Pi.single_apply, hij]
  rw [← sq_frobeniusNorm, hsum,
    sq_frobeniusNorm_sum_of_normalized_orthogonal (fun _ ↦ (1 : ℝ)) u hunit horth]
  norm_num

/-- The boundary matrix $\hat{Q}$ (`wStateBasis`, `\label{eq:unboundcond}`) has orthonormal
columns: $\hat{Q}^T \hat{Q} = I_2$. -/
theorem isOrthonormalCols_wStateBasis : wStateBasis.IsOrthonormalCols := by
  let e₀ : (Fin 3 → Fin 2) → ℝ := outerProd (fun _ : Fin 3 ↦ (Pi.single 0 1 : Fin 2 → ℝ))
  have he₀_norm : frobeniusInner e₀ e₀ = 1 := by
    have hunit : IsUnitModeFactors (fun _ : Fin 3 ↦ (Pi.single 0 1 : Fin 2 → ℝ)) :=
      isUnitModeFactors_iff.mpr fun _ ↦ by simp [dotProduct, Pi.single_apply]
    rw [← sq_frobeniusNorm, hunit.frobeniusNorm_outerProd, one_pow]
  have he₀_orth : frobeniusInner e₀ (wState (R := ℝ) 3) = 0 := by
    dsimp only [e₀]
    rw [outerProd_single_one, frobeniusInner_eq_dotProduct]
    change dotProduct (Pi.single (0 : Fin 3 → Fin 2) (1 : ℝ)) (wState (R := ℝ) 3) = 0
    rw [single_dotProduct, one_mul, wState_apply, wStateShift_zero_idx]
  rw [isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · change dotProduct (colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) e₀)
        (colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) e₀) = 1
    rw [dotProduct_colMajorVecEquiv_eq_frobeniusInner, he₀_norm]
  · change dotProduct (colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) e₀)
        ((1 / Real.sqrt 3) • colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3)) = 0
    rw [dotProduct_smul, smul_eq_mul, dotProduct_colMajorVecEquiv_eq_frobeniusInner,
      he₀_orth, mul_zero]
  · change dotProduct ((1 / Real.sqrt 3) • colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3))
        (colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) e₀) = 0
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm,
      dotProduct_colMajorVecEquiv_eq_frobeniusInner, he₀_orth, mul_zero]
  · change dotProduct ((1 / Real.sqrt 3) • colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3))
        ((1 / Real.sqrt 3) • colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3)) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_colMajorVecEquiv_eq_frobeniusInner, frobeniusInner_wState_three_self]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    linarith

private theorem exists_mulVec_eq_of_two_by_two_singularValue_one_pos
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hpos : 0 < R.singularValue 1) (y : Fin 2 → ℝ) :
    ∃ α : Fin 2 → ℝ, R *ᵥ α = y := by
  have hlt : 1 < R.rank := (singularValue_pos_iff R 1).mp hpos
  have hle : R.rank ≤ 2 := by simpa using R.rank_le_card_width
  have hrank : Module.finrank ℝ (LinearMap.range R.mulVecLin) =
      Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [← Matrix.rank, Module.finrank_fin_fun]
    omega
  have htop : LinearMap.range R.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  have hy : y ∈ LinearMap.range R.mulVecLin := htop ▸ Submodule.mem_top
  exact hy

/-- The $W$-state basis $\hat{Q}$ does not belong to $\mathcal{Q}_{2,\infty}$, because the
$3$-qubit $W$-state has canonical rank $3 > 2$ (`article.tex:241-254`,
`Matrix.not_isCPDecomp_wState_three_two`). -/
theorem wStateBasis_not_mem_q2Infty :
    wStateBasis ∉ q2Infty (fun _ : Fin 3 ↦ 2) := by
  intro hmem
  rcases mem_q2Infty_iff.mp hmem with ⟨-, w₁, w₂, R, -, -, hW, hpos⟩
  have hRpos : 0 < R.singularValue 1 := by
    rwa [hW, isOrthonormalCols_wStateBasis.singularValue_mul_left] at hpos
  obtain ⟨α, hα⟩ := exists_mulVec_eq_of_two_by_two_singularValue_one_pos hRpos ![0, Real.sqrt 3]
  have hvec : kroneckerFactorMatrix w₁ w₂ *ᵥ α =
      colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wState 3) := by
    rw [hW, ← Matrix.mulVec_mulVec, hα]
    ext p
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wStateBasis_def, of_apply,
      ↓reduceIte, one_ne_zero, cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_add]
    have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hsqrt]
  have hsymm : (colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2)).symm
      (kroneckerFactorMatrix w₁ w₂ *ᵥ α) = wState (R := ℝ) 3 := by
    rw [hvec, LinearEquiv.symm_apply_apply]
  have hle := cpRank_colMajorVecEquiv_symm_kroneckerFactorMatrix_mulVec_le_two w₁ w₂ α
  rw [hsymm] at hle
  exact not_isCPDecomp_wState_three_two (cpRank_le_iff.mp hle)

/-- For every condition number bound $\Omega \in \mathbb{R}$, $\hat{Q} \notin
\mathcal{Q}_{2,\Omega}$ (`article.tex:241-254`, `\label{eq:unboundcond}`). -/
theorem wStateBasis_not_mem_q2Omega (Ω : ℝ) :
    wStateBasis ∉ q2Omega (fun _ : Fin 3 ↦ 2) Ω :=
  fun h ↦ wStateBasis_not_mem_q2Infty (q2Omega_subset_q2Infty Ω h)

private noncomputable def wStateApproxFactor1 : Fin 3 → Fin 2 → ℝ :=
  Function.const (Fin 3) (Pi.single 0 1)

private noncomputable def wStateApproxFactor2 (ε : ℝ) : Fin 3 → Fin 2 → ℝ :=
  Function.const (Fin 3) (fun i ↦ (Real.sqrt (1 + ε ^ 2))⁻¹ * (if i = 0 then 1 else ε))

private theorem isUnitModeFactors_wStateApproxFactor1 :
    IsUnitModeFactors wStateApproxFactor1 :=
  isUnitModeFactors_iff.mpr fun _ ↦ by simp [wStateApproxFactor1, dotProduct, Pi.single_apply]

private theorem isUnitModeFactors_wStateApproxFactor2 (ε : ℝ) :
    IsUnitModeFactors (wStateApproxFactor2 ε) := by
  rw [isUnitModeFactors_iff]
  intro s
  have hpos : 0 < 1 + ε ^ 2 := by positivity
  simp only [wStateApproxFactor2, Function.const_apply, dotProduct, Fin.sum_univ_two,
    ↓reduceIte, one_ne_zero]
  have hsq : Real.sqrt (1 + ε ^ 2) * Real.sqrt (1 + ε ^ 2) = 1 + ε ^ 2 :=
    Real.mul_self_sqrt hpos.le
  calc (Real.sqrt (1 + ε ^ 2))⁻¹ * 1 * ((Real.sqrt (1 + ε ^ 2))⁻¹ * 1) +
        (Real.sqrt (1 + ε ^ 2))⁻¹ * ε * ((Real.sqrt (1 + ε ^ 2))⁻¹ * ε)
      = (Real.sqrt (1 + ε ^ 2) * Real.sqrt (1 + ε ^ 2))⁻¹ * (1 + ε ^ 2) := by ring
    _ = 1 := by rw [hsq, inv_mul_cancel₀ hpos.ne']

private noncomputable def wStatePolyTensor (ε : ℝ) : (Fin 3 → Fin 2) → ℝ :=
  fun i ↦
    let wt := ∑ s : Fin 3, (i s).val
    if wt = 1 then 1 else if wt = 2 then ε else if wt = 3 then ε ^ 2 else 0

private theorem outerProd_unscaled_eq_add_wStatePolyTensor (ε : ℝ) (i : Fin 3 → Fin 2) :
    outerProd (fun _ : Fin 3 ↦ fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else ε) i =
      outerProd wStateApproxFactor1 i + ε * wStatePolyTensor ε i := by
  have h0 : i 0 = 0 ∨ i 0 = 1 := fin_two_eq_zero_or_one (i 0)
  have h1 : i 1 = 0 ∨ i 1 = 1 := fin_two_eq_zero_or_one (i 1)
  have h2 : i 2 = 0 ∨ i 2 = 1 := fin_two_eq_zero_or_one (i 2)
  simp only [outerProd_apply, wStateApproxFactor1, Function.const_apply, wStatePolyTensor,
    Fin.prod_univ_three, Fin.sum_univ_three, Pi.single_apply]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2, sq, mul_assoc]

private noncomputable def wStateApproxBasis (ε : ℝ) : Matrix (Fin (∏ _ : Fin 3, 2)) (Fin 2) ℝ :=
  Matrix.of fun p j ↦
    if j = 0 then
      colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (outerProd wStateApproxFactor1) p
    else
      (Real.sqrt (3 + 3 * ε ^ 2 + ε ^ 4))⁻¹ *
        colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wStatePolyTensor ε) p

private theorem wStateApproxBasis_zero : wStateApproxBasis 0 = wStateBasis := by
  have hpoly0 : wStatePolyTensor 0 = wState (R := ℝ) 3 := by
    ext i
    simp only [wStatePolyTensor, wState_apply, wStateShift_apply]
    set wt := ∑ s : Fin 3, (i s).val
    by_cases h0 : wt = 0
    · simp [h0]
    · by_cases h1 : wt = 1
      · simp [h1]
      · simp [h0, h1]
  ext p j
  dsimp only [wStateApproxBasis, wStateBasis, wStateApproxFactor1, of_apply]
  split_ifs
  · rfl
  · rw [hpoly0]
    norm_num [one_div]

private theorem continuous_wStateApproxBasis : Continuous wStateApproxBasis := by
  refine continuous_pi fun p ↦ continuous_pi fun j ↦ ?_
  dsimp only [wStateApproxBasis, of_apply]
  split_ifs
  · exact continuous_const
  · refine Continuous.mul ?_ ?_
    · refine Continuous.inv₀ (Continuous.sqrt (by continuity)) (fun x ↦ ?_)
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · simp only [colMajorVecEquiv_apply, wStatePolyTensor]
      split_ifs <;> continuity

private theorem wStateApproxBasis_eq_gramSchmidtQ {ε : ℝ} (hε : 0 < ε) :
    wStateApproxBasis ε = gramSchmidtQ wStateApproxFactor1 (wStateApproxFactor2 ε) := by
  let r := Real.sqrt (1 + ε ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
  have hdot : dotProduct (iteratedKroneckerVec wStateApproxFactor1)
      (iteratedKroneckerVec (wStateApproxFactor2 ε)) = (r ^ 3)⁻¹ := by
    rw [dotProduct_iteratedKroneckerVec]
    have hmode : ∀ s : Fin 3, dotProduct (wStateApproxFactor1 s) (wStateApproxFactor2 ε s) = r⁻¹ :=
      fun s ↦ by simp [wStateApproxFactor1, wStateApproxFactor2, dotProduct, r]
    simp [hmode, pow_three]
  have hr6 : r ^ 6 = (1 + ε ^ 2) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ = (1 + ε ^ 2) ^ 3 := by rw [Real.sq_sqrt (by positivity)]
  have h1_sub : 1 - ((r ^ 3)⁻¹) ^ 2 =
      (ε * Real.sqrt (3 + 3 * ε ^ 2 + ε ^ 4) * (r ^ 3)⁻¹) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow, ← pow_mul, hr6]
    have hpos6 : (1 + ε ^ 2) ^ 3 ≠ 0 := by positivity
    field_simp
    ring
  have hs : Real.sqrt (1 - ((r ^ 3)⁻¹) ^ 2) =
      ε * Real.sqrt (3 + 3 * ε ^ 2 + ε ^ 4) * (r ^ 3)⁻¹ := by
    rw [h1_sub, Real.sqrt_sq (by positivity)]
  have hvec2 : ∀ p : Fin (∏ _ : Fin 3, 2),
      iteratedKroneckerVec (wStateApproxFactor2 ε) p =
        (r ^ 3)⁻¹ * (iteratedKroneckerVec wStateApproxFactor1 p +
          ε * colMajorVecEquiv ℝ (fun _ : Fin 3 ↦ 2) (wStatePolyTensor ε) p) := by
    intro p
    rw [← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
      ← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec]
    simp only [colMajorVecEquiv_apply]
    set i := (colMajorEquiv (fun _ : Fin 3 ↦ 2)).symm p
    have hfac : outerProd (wStateApproxFactor2 ε) i =
        (r ^ 3)⁻¹ *
          outerProd (fun _ : Fin 3 ↦ fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else ε) i := by
      simp [outerProd_apply, wStateApproxFactor2, r, Fin.prod_univ_three]
      ring
    rw [hfac, outerProd_unscaled_eq_add_wStatePolyTensor]
  ext p j
  dsimp only [wStateApproxBasis, gramSchmidtQ, of_apply]
  split_ifs
  · rw [colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec]
  · rw [hdot, hs, hvec2 p]
    have hsqrt_ne : Real.sqrt (3 + 3 * ε ^ 2 + ε ^ 4) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    have hr3_ne : r ^ 3 ≠ 0 := hr3_pos.ne'
    field_simp
    ring

/-- The $W$-state basis $\hat{Q}$ (`wStateBasis`, `\label{eq:unboundcond}`) belongs to the closure
$\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$ (`article.tex:241-254`). -/
theorem wStateBasis_mem_q2Set :
    wStateBasis ∈ q2Set (fun _ : Fin 3 ↦ 2) := by
  rw [q2Set_def, ← wStateApproxBasis_zero, mem_closure_iff_nhds]
  intro U hU
  have hpre : wStateApproxBasis ⁻¹' U ∈ nhds (0 : ℝ) :=
    continuous_wStateApproxBasis.continuousAt.preimage_mem_nhds hU
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hball⟩
  let ε := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  have hε_mem : wStateApproxBasis ε ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ
  have hc : dotProduct (iteratedKroneckerVec wStateApproxFactor1)
      (iteratedKroneckerVec (wStateApproxFactor2 ε)) ^ 2 < 1 := by
    have hdot : dotProduct (iteratedKroneckerVec wStateApproxFactor1)
        (iteratedKroneckerVec (wStateApproxFactor2 ε)) =
          (Real.sqrt (1 + ε ^ 2) ^ 3)⁻¹ := by
      rw [dotProduct_iteratedKroneckerVec]
      have hmode : ∀ s : Fin 3,
          dotProduct (wStateApproxFactor1 s) (wStateApproxFactor2 ε s) =
            (Real.sqrt (1 + ε ^ 2))⁻¹ :=
        fun s ↦ by simp [wStateApproxFactor1, wStateApproxFactor2, dotProduct]
      simp [hmode, pow_three]
    rw [hdot, inv_pow, ← pow_mul, show (Real.sqrt (1 + ε ^ 2)) ^ (3 * 2) =
        (Real.sqrt (1 + ε ^ 2) ^ 2) ^ 3 by ring, Real.sq_sqrt (by positivity)]
    refine inv_lt_one_of_one_lt₀ ?_
    have h1 : 1 < 1 + ε ^ 2 := lt_add_of_pos_right 1 (sq_pos_of_pos hε_pos)
    exact one_lt_pow₀ h1 (by decide : 3 ≠ 0)
  have hq2 : wStateApproxBasis ε ∈ q2Infty (fun _ : Fin 3 ↦ 2) := by
    rw [wStateApproxBasis_eq_gramSchmidtQ hε_pos]
    exact (gramSchmidtQ_isOrthonormalCols_and_mem_q2Infty
      isUnitModeFactors_wStateApproxFactor1 (isUnitModeFactors_wStateApproxFactor2 ε) hc).2.2.2
  exact ⟨wStateApproxBasis ε, hε_mem, hq2⟩

/-! #### Lemma 4.1 (Structured orthogonal projection, `\label{lemma:widthtoq}`) -/

private theorem exists_mode_two_le (hM : 2 ≤ ∏ s : Fin d, m s) :
    ∃ s₀ : Fin d, 2 ≤ m s₀ := by
  by_contra! hall
  have hprod : ∏ s : Fin d, m s ≤ ∏ _ : Fin d, 1 :=
    Finset.prod_le_prod fun s _ ↦ Nat.le_of_lt_succ (hall s)
  rw [Finset.prod_const_one] at hprod
  omega

private theorem exists_companion_unitModeFactors (hm : ∀ s : Fin d, 0 < m s)
    (hM : 2 ≤ ∏ s : Fin d, m s) (w₁ : (s : Fin d) → Fin (m s) → ℝ)
    (hw₁ : IsUnitModeFactors w₁) :
    ∃ w₂ : (s : Fin d) → Fin (m s) → ℝ,
      IsUnitModeFactors w₂ ∧
      dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ^ 2 < 1 := by
  obtain ⟨s₀, hs₀⟩ := exists_mode_two_le hM
  let i₀ : Fin (m s₀) := ⟨0, hm s₀⟩
  let i₁ : Fin (m s₀) := ⟨1, hs₀⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h
    dsimp [i₀, i₁] at hval
    omega
  have hsum_le : w₁ s₀ i₀ ^ 2 + w₁ s₀ i₁ ^ 2 ≤ 1 := by
    have hpair : ({i₀, i₁} : Finset (Fin (m s₀))) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun i : Fin (m s₀) ↦ w₁ s₀ i * w₁ s₀ i) (fun i _ _ ↦ mul_self_nonneg _)
    rw [Finset.sum_pair hne, ← sq, ← sq] at hle
    exact hle.trans_eq (hw₁.dotProduct_self s₀)
  have hlt : w₁ s₀ i₀ ^ 2 < 1 ∨ w₁ s₀ i₁ ^ 2 < 1 := by
    by_contra! hge
    linarith
  have hbuild : ∀ idx : Fin (m s₀), w₁ s₀ idx ^ 2 < 1 →
      ∃ w₂ : (s : Fin d) → Fin (m s) → ℝ,
        IsUnitModeFactors w₂ ∧
        dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) ^ 2 < 1 := by
    intro idx hidx
    let w₂ : (s : Fin d) → Fin (m s) → ℝ := Function.update w₁ s₀ (Pi.single idx 1)
    have hw₂ : IsUnitModeFactors w₂ := isUnitModeFactors_iff.mpr fun s ↦ by
      by_cases hs : s = s₀
      · subst hs
        simp [w₂, dotProduct, Pi.single_apply]
      · simpa [w₂, Function.update_of_ne hs] using hw₁.dotProduct_self s
    have hdot : dotProduct (iteratedKroneckerVec w₁) (iteratedKroneckerVec w₂) = w₁ s₀ idx := by
      rw [dotProduct_iteratedKroneckerVec,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest : ∏ s ∈ Finset.univ.erase s₀, dotProduct (w₁ s) (w₂ s) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by
          rw [show w₂ s = w₁ s from Function.update_of_ne (Finset.ne_of_mem_erase hs) ..,
            hw₁.dotProduct_self s]
      rw [hrest, mul_one]
      simp [w₂]
    exact ⟨w₂, hw₂, by rwa [hdot]⟩
  rcases hlt with h0 | h1
  · exact hbuild i₀ h0
  · exact hbuild i₁ h1

/-- When all mode dimensions are positive and $\prod_{s=1}^d m_s \ge 2$, the set
$\mathcal{Q}_{2,\infty}$ of full-rank Kronecker orthonormal bases is nonempty. -/
theorem q2Infty_nonempty (hm : ∀ s : Fin d, 0 < m s) (hM : 2 ≤ ∏ s : Fin d, m s) :
    (q2Infty m).Nonempty := by
  obtain ⟨w₁, hw₁⟩ := exists_isUnitModeFactors hm
  obtain ⟨w₂, hw₂, hc⟩ := exists_companion_unitModeFactors hm hM w₁ hw₁
  exact ⟨gramSchmidtQ w₁ w₂, (gramSchmidtQ_isOrthonormalCols_and_mem_q2Infty hw₁ hw₂ hc).2.2.2⟩

/-- When all mode dimensions are positive and $\prod_{s=1}^d m_s \ge 2$, the closure
$\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$ is nonempty. -/
theorem q2Set_nonempty (hm : ∀ s : Fin d, 0 < m s) (hM : 2 ≤ ∏ s : Fin d, m s) :
    (q2Set m).Nonempty :=
  (q2Infty_nonempty hm hM).mono q2Infty_subset_q2Set

/-- The closed set $\mathcal{Q}_2 = \overline{\mathcal{Q}_{2,\infty}}$ of orthonormal-column
matrices is compact (`\label{lemma:widthtoq}`). -/
theorem isCompact_q2Set : IsCompact (q2Set m) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_q2Set ?_
  refine (Metric.isBounded_closedBall
    (x := (0 : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ))
    (r := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖)).subset ?_
  intro Q hQ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_of_mem_q2Set hQ
  calc ‖Q‖ = ‖Q * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by rw [Matrix.mul_one]
    _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := (hQ_orth.frobenius_norm_mul_left_eq 1).le

private theorem bddAbove_image_projNorm (s : Set (Matrix (Fin (∏ k, m k)) (Fin 2) ℝ))
    (hs : s ⊆ q2Set m) (n : Fin (∏ k, m k) → ℝ) :
    BddAbove ((fun Q ↦ projNorm Q n) '' s) :=
  ((isCompact_q2Set.image (continuous_projNorm n)).bddAbove).mono (Set.image_mono hs)

/-- **First identity of Lemma 4.1** (`\label{lemma:widthtoq}`, `article.tex:270-272`):
for positive mode dimensions with $\prod_{s=1}^d m_s \ge 2$,
$$\sup_{\mathrm{rank}(\mathbf{V}) \le 2, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F =
  \sup_{Q \in \mathcal{Q}_{2,\infty}} \|Q^* n\|_2,$$
where $n = \mathrm{vec}(\mathbf{N})$. -/
theorem rankTwoWidthSup_eq_sSup_q2Infty (hm : ∀ s : Fin d, 0 < m s)
    (hM : 2 ≤ ∏ s : Fin d, m s) (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    rankTwoWidthSup N =
      sSup ((fun Q ↦ projNorm Q (colMajorVecEquiv ℝ m N)) '' q2Infty m) := by
  let n := colMajorVecEquiv ℝ m N
  have hbdd_q2 : BddAbove ((fun Q ↦ projNorm Q n) '' q2Infty m) :=
    bddAbove_image_projNorm (q2Infty m) q2Infty_subset_q2Set n
  have hbdd_V : BddAbove {x : ℝ | ∃ V : ((s : Fin d) → Fin (m s)) → ℝ,
      cpRank V ≤ 2 ∧ frobeniusNorm V = 1 ∧ x = frobeniusInner N V} := by
    refine ⟨frobeniusNorm N, ?_⟩
    rintro x ⟨V, -, hnorm, rfl⟩
    calc frobeniusInner N V ≤ |frobeniusInner N V| := le_abs_self _
      _ ≤ frobeniusNorm N * frobeniusNorm V := abs_frobeniusInner_le_mul_frobeniusNorm N V
      _ = frobeniusNorm N := by rw [hnorm, mul_one]
  obtain ⟨Q₀, hQ₀⟩ := q2Infty_nonempty hm hM
  apply le_antisymm
  · rw [rankTwoWidthSup_def]
    have hV_nonempty : {x : ℝ | ∃ V : ((s : Fin d) → Fin (m s)) → ℝ,
        cpRank V ≤ 2 ∧ frobeniusNorm V = 1 ∧ x = frobeniusInner N V}.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := exists_isUnitModeFactors hm
      exact ⟨frobeniusInner N (outerProd w₀), outerProd w₀,
        (cpRank_outerProd_le_one w₀).trans (by decide), hw₀.frobeniusNorm_outerProd, rfl⟩
    refine csSup_le hV_nonempty ?_
    rintro x ⟨V, hVrank, hVnorm, rfl⟩
    obtain ⟨w₁, w₂, α, hw₁, hw₂, hVvec⟩ :=
      exists_kroneckerFactorMatrix_mulVec_of_cpRank_le_two hm hVrank
    set x₁ := iteratedKroneckerVec w₁
    set x₂ := iteratedKroneckerVec w₂
    set c := dotProduct x₁ x₂
    have hx₁ : dotProduct x₁ x₁ = 1 := hw₁.dotProduct_iteratedKroneckerVec_self
    have hx₂ : dotProduct x₂ x₂ = 1 := hw₂.dotProduct_iteratedKroneckerVec_self
    have hexp_diff : dotProduct (x₂ - c • x₁) (x₂ - c • x₁) = 1 - c ^ 2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, dotProduct_comm x₂ x₁]
      simp only [smul_eq_mul, hx₁, hx₂]
      change 1 - c * c - (c * c - c * (c * 1)) = 1 - c ^ 2
      ring
    have hcs : c ^ 2 ≤ 1 := by
      have hdiff_nn : 0 ≤ dotProduct (x₂ - c • x₁) (x₂ - c • x₁) :=
        Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
      linarith
    have hexQ : ∃ Q ∈ q2Infty m, ∃ u : Fin 2 → ℝ,
        colMajorVecEquiv ℝ m V = Q *ᵥ u ∧ dotProduct u u = 1 := by
      rcases lt_or_eq_of_le hcs with hlt | heq
      · obtain ⟨hQ, hQR, -, hQmem⟩ :=
          gramSchmidtQ_isOrthonormalCols_and_mem_q2Infty hw₁ hw₂ hlt
        let u := gramSchmidtR w₁ w₂ *ᵥ α
        have huv : colMajorVecEquiv ℝ m V = gramSchmidtQ w₁ w₂ *ᵥ u := by
          rw [hVvec, hQR, Matrix.mulVec_mulVec]
        have hunorm : dotProduct u u = 1 := by
          calc dotProduct u u
              = dotProduct u (((gramSchmidtQ w₁ w₂)ᵀ * gramSchmidtQ w₁ w₂) *ᵥ u) := by
                  rw [isOrthonormalCols_iff.mp hQ, Matrix.one_mulVec]
            _ = dotProduct (gramSchmidtQ w₁ w₂ *ᵥ u) (gramSchmidtQ w₁ w₂ *ᵥ u) := by
                  symm
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                    dotProduct_comm]
            _ = frobeniusInner V V := by
                  rw [← huv, dotProduct_colMajorVecEquiv_eq_frobeniusInner]
            _ = 1 := by rw [← sq_frobeniusNorm, hVnorm, one_pow]
        exact ⟨gramSchmidtQ w₁ w₂, hQmem, u, huv, hunorm⟩
      · have hdiff0 : dotProduct (x₂ - c • x₁) (x₂ - c • x₁) = 0 := by linarith
        have hx₂_eq : x₂ = c • x₁ := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdiff0)
        obtain ⟨w₂', hw₂', hc'⟩ := exists_companion_unitModeFactors hm hM w₁ hw₁
        obtain ⟨hQ, hQR, -, hQmem⟩ :=
          gramSchmidtQ_isOrthonormalCols_and_mem_q2Infty hw₁ hw₂' hc'
        let β : Fin 2 → ℝ := ![α 0 + α 1 * c, 0]
        have hWβ : colMajorVecEquiv ℝ m V = kroneckerFactorMatrix w₁ w₂' *ᵥ β := by
          rw [hVvec, kroneckerFactorMatrix_mulVec, kroneckerFactorMatrix_mulVec]
          change α 0 • x₁ + α 1 • x₂ = (α 0 + α 1 * c) • x₁ + (0 : ℝ) • iteratedKroneckerVec w₂'
          rw [hx₂_eq, zero_smul, add_zero, add_smul, mul_smul]
        let u := gramSchmidtR w₁ w₂' *ᵥ β
        have huv : colMajorVecEquiv ℝ m V = gramSchmidtQ w₁ w₂' *ᵥ u := by
          rw [hWβ, hQR, Matrix.mulVec_mulVec]
        have hunorm : dotProduct u u = 1 := by
          calc dotProduct u u
              = dotProduct u (((gramSchmidtQ w₁ w₂')ᵀ * gramSchmidtQ w₁ w₂') *ᵥ u) := by
                  rw [isOrthonormalCols_iff.mp hQ, Matrix.one_mulVec]
            _ = dotProduct (gramSchmidtQ w₁ w₂' *ᵥ u) (gramSchmidtQ w₁ w₂' *ᵥ u) := by
                  symm
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                    dotProduct_comm]
            _ = frobeniusInner V V := by
                  rw [← huv, dotProduct_colMajorVecEquiv_eq_frobeniusInner]
            _ = 1 := by rw [← sq_frobeniusNorm, hVnorm, one_pow]
        exact ⟨gramSchmidtQ w₁ w₂', hQmem, u, huv, hunorm⟩
    rcases hexQ with ⟨Q, hQmem, u, huv, hunorm⟩
    have hinner : frobeniusInner N V ≤ projNorm Q n := by
      rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner m N V, projNorm_def]
      change dotProduct n (colMajorVecEquiv ℝ m V) ≤ ‖WithLp.toLp 2 (Qᵀ *ᵥ n)‖
      rw [huv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      have hcs2 : dotProduct u (Qᵀ *ᵥ n) ≤ ‖WithLp.toLp 2 (Qᵀ *ᵥ n)‖ * ‖WithLp.toLp 2 u‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct] using
          real_inner_le_norm (WithLp.toLp 2 (Qᵀ *ᵥ n)) (WithLp.toLp 2 u)
      have hunorm_lp : ‖WithLp.toLp 2 u‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, hunorm]
      rwa [hunorm_lp, mul_one] at hcs2
    exact hinner.trans (le_csSup hbdd_q2 ⟨Q, hQmem, rfl⟩)
  · refine csSup_le ⟨projNorm Q₀ n, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQmem, rfl⟩
    rcases mem_q2Infty_iff.mp hQmem with ⟨hQ, w₁, w₂, R, -, -, hW, hpos⟩
    have hRpos : 0 < R.singularValue 1 := by
      rwa [hW, hQ.singularValue_mul_left] at hpos
    let u : Fin 2 → ℝ :=
      if projNorm Q n = 0 then ![1, 0] else (projNorm Q n)⁻¹ • (Qᵀ *ᵥ n)
    have hunorm : dotProduct u u = 1 := by
      dsimp only [u]
      split_ifs with h0
      · simp [dotProduct, Fin.sum_univ_two]
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
          inv_pow]
        have hsq : dotProduct (Qᵀ *ᵥ n) (Qᵀ *ᵥ n) = projNorm Q n ^ 2 := by
          rw [sq_projNorm_eq, dotProduct, Fin.sum_univ_two, sq, sq]
        rw [hsq, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    have hproj_eq : dotProduct (Qᵀ *ᵥ n) u = projNorm Q n := by
      dsimp only [u]
      split_ifs with h0
      · have hQn0 : WithLp.toLp 2 (Qᵀ *ᵥ n) = 0 :=
          norm_eq_zero.mp ((projNorm_def Q n).symm.trans h0)
        have hQn0' : Qᵀ *ᵥ n = 0 := congrArg WithLp.ofLp hQn0
        rw [hQn0', zero_dotProduct, h0]
      · rw [dotProduct_smul, smul_eq_mul]
        have hsq : dotProduct (Qᵀ *ᵥ n) (Qᵀ *ᵥ n) = projNorm Q n ^ 2 := by
          rw [sq_projNorm_eq, dotProduct, Fin.sum_univ_two, sq, sq]
        rw [hsq, sq, inv_mul_cancel_left₀ h0]
    obtain ⟨α, hα⟩ := exists_mulVec_eq_of_two_by_two_singularValue_one_pos hRpos u
    let V := (colMajorVecEquiv ℝ m).symm (kroneckerFactorMatrix w₁ w₂ *ᵥ α)
    have hVrank : cpRank V ≤ 2 :=
      cpRank_colMajorVecEquiv_symm_kroneckerFactorMatrix_mulVec_le_two w₁ w₂ α
    have hVvec : colMajorVecEquiv ℝ m V = Q *ᵥ u := by
      dsimp only [V]
      rw [LinearEquiv.apply_symm_apply, hW, ← Matrix.mulVec_mulVec, hα]
    have hVnorm : frobeniusNorm V = 1 := by
      refine (sq_eq_sq₀ (frobeniusNorm_nonneg V) zero_le_one).mp ?_
      rw [one_pow, sq_frobeniusNorm, ← dotProduct_colMajorVecEquiv_eq_frobeniusInner m V V,
        hVvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        isOrthonormalCols_iff.mp hQ, Matrix.one_mulVec, hunorm]
    have hinner : frobeniusInner N V = projNorm Q n := by
      rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner m N V, hVvec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hproj_eq]
    rw [rankTwoWidthSup_def]
    exact le_csSup hbdd_V ⟨V, hVrank, hVnorm, hinner.symm⟩

/-- **Lemma 4.1 (Structured orthogonal projection, supremum form)** (`\label{lemma:widthtoq}`,
`article.tex:257-273`):
$$\sup_{\mathrm{rank}(\mathbf{V}) \le 2, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F =
  \sup_{Q \in \mathcal{Q}_2} \|Q^* n\|_2,$$
where $n = \mathrm{vec}(\mathbf{N})$. -/
theorem rankTwoWidthSup_eq_sSup_q2Set (hm : ∀ s : Fin d, 0 < m s)
    (hM : 2 ≤ ∏ s : Fin d, m s) (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    rankTwoWidthSup N =
      sSup ((fun Q ↦ projNorm Q (colMajorVecEquiv ℝ m N)) '' q2Set m) := by
  let n := colMajorVecEquiv ℝ m N
  rw [rankTwoWidthSup_eq_sSup_q2Infty hm hM N]
  obtain ⟨Q₀, hQ₀⟩ := q2Infty_nonempty hm hM
  have hbdd_infty := bddAbove_image_projNorm (q2Infty m) q2Infty_subset_q2Set n
  have hbdd_q2 := bddAbove_image_projNorm (q2Set m) Set.Subset.rfl n
  apply le_antisymm
  · exact csSup_le_csSup hbdd_q2 ⟨projNorm Q₀ n, Q₀, hQ₀, rfl⟩
      (Set.image_mono q2Infty_subset_q2Set)
  · refine csSup_le ⟨projNorm Q₀ n, Q₀, q2Infty_subset_q2Set hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hclosed : IsClosed {A : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ |
        projNorm A n ≤ sSup ((fun B ↦ projNorm B n) '' q2Infty m)} :=
      isClosed_le (continuous_projNorm n) continuous_const
    have hsub : q2Infty m ⊆ {A : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ |
        projNorm A n ≤ sSup ((fun B ↦ projNorm B n) '' q2Infty m)} :=
      fun A hA ↦ le_csSup hbdd_infty ⟨A, hA, rfl⟩
    rw [q2Set_def] at hQ
    exact closure_minimal hsub hclosed hQ

/-- **Lemma 4.1 (Structured orthogonal projection, attained maximum form)**
(`\label{lemma:widthtoq}`, `article.tex:257-262`): the supremum
$\max_{Q \in \mathcal{Q}_2} \|Q^* n\|_2$ is attained on the compact set $\mathcal{Q}_2$ and equals
$\sup_{\mathrm{rank}(\mathbf{V}) \le 2, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F$. -/
theorem exists_mem_q2Set_projNorm_eq_rankTwoWidthSup (hm : ∀ s : Fin d, 0 < m s)
    (hM : 2 ≤ ∏ s : Fin d, m s) (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    ∃ Q ∈ q2Set m,
      projNorm Q (colMajorVecEquiv ℝ m N) = rankTwoWidthSup N ∧
      ∀ Q' ∈ q2Set m,
        projNorm Q' (colMajorVecEquiv ℝ m N) ≤ projNorm Q (colMajorVecEquiv ℝ m N) := by
  let n := colMajorVecEquiv ℝ m N
  obtain ⟨Q, hQ, hmax⟩ := isCompact_q2Set.exists_isMaxOn (q2Set_nonempty hm hM)
    (continuous_projNorm n).continuousOn
  rw [isMaxOn_iff] at hmax
  refine ⟨Q, hQ, ?_, hmax⟩
  rw [rankTwoWidthSup_eq_sSup_q2Set hm hM N]
  apply le_antisymm
  · exact le_csSup (bddAbove_image_projNorm (q2Set m) Set.Subset.rfl n) ⟨Q, hQ, rfl⟩
  · refine csSup_le ⟨projNorm Q n, Q, hQ, rfl⟩ ?_
    rintro _ ⟨Q', hQ', rfl⟩
    exact hmax Q' hQ'

end RankTwoParametrizationAndProjection

/-! ### 4. Sections 5 & 6: Tucker-to-CP Embedding and Quantized Steering Vectors -/

section TuckerAndSteeringVectors

variable {d : ℕ} {m : Fin d → ℕ}

/-- Every Tucker decomposition of core shape $r = (r_1, \dots, r_d)$ evaluates to a tensor of
canonical polyadic rank at most $\prod_{s=1}^d r_s$. -/
theorem cpRank_tuckerDecomp_eval_le_prod {r : Fin d → ℕ} (T : TuckerDecomp d m r ℝ) :
    cpRank T.eval ≤ ∏ s : Fin d, r s := by
  rw [TuckerDecomp.eval_def]
  exact (cpRank_multilinearContract_le T.factors T.core).trans (cpRank_le_prod T.core)

/-- **Section 5 Tucker-to-CP rank bound** (`article.tex:702`): a rank-$R$ Tucker tensor always
admits a canonical polyadic representation of rank at most $R^d$. -/
theorem cpRank_tuckerDecomp_eval_le (R : ℕ) (T : TuckerDecomp d m (fun _ ↦ R) ℝ) :
    cpRank T.eval ≤ R ^ d := by
  simpa using cpRank_tuckerDecomp_eval_le_prod T

/-- The uniform linear array steering vector
$h(\phi) = \begin{bmatrix} 1 & e^{i \phi} & e^{i 2 \phi} & \dots & e^{i (M - 1) \phi}
\end{bmatrix}^T \in \mathbb{C}^M$ (`article.tex:746-751`). -/
noncomputable def steeringVec (M : ℕ) (ϕ : ℝ) (p : Fin M) : ℂ :=
  Complex.exp (Complex.I * (p : ℂ) * (ϕ : ℂ))

theorem steeringVec_def (M : ℕ) (ϕ : ℝ) (p : Fin M) :
    steeringVec M ϕ p = Complex.exp (Complex.I * (p : ℂ) * (ϕ : ℂ)) := by rfl

@[simp] theorem steeringVec_apply (M : ℕ) (ϕ : ℝ) (p : Fin M) :
    steeringVec M ϕ p = Complex.exp (Complex.I * (p : ℂ) * (ϕ : ℂ)) := by rfl

/-- The quantized mode-$s$ steering factor vectors
$u^{(s)}_{i_s}(\phi) = \exp\left(i \cdot i_s \left(\prod_{j < s} m_j\right) \phi\right)$ for an
integer factorization $M = \prod_{s=1}^d m_s$ (`article.tex:753`). -/
noncomputable def steeringModeFactors (m : Fin d → ℕ) (ϕ : ℝ) (s : Fin d)
    (i_s : Fin (m s)) : ℂ :=
  Complex.exp
    (Complex.I * ((i_s : ℕ) * (∏ j : Fin s, m (Fin.castLE s.is_lt.le j)) : ℂ) * (ϕ : ℂ))

theorem steeringModeFactors_def (m : Fin d → ℕ) (ϕ : ℝ) (s : Fin d) (i_s : Fin (m s)) :
    steeringModeFactors m ϕ s i_s =
      Complex.exp
        (Complex.I * ((i_s : ℕ) * (∏ j : Fin s, m (Fin.castLE s.is_lt.le j)) : ℂ) * (ϕ : ℂ)) := by
  rfl

/-- **Exact rank-one tensorization of steering vectors** (`article.tex:746-753`): for any integer
factorization $M = \prod_{s=1}^d m_s$, the quantized tensorization $\mathbf{H} \in
\mathbb{C}^{m_1 \times \dots \times m_d}$ satisfying $\mathrm{vec}(\mathbf{H}) = h(\phi)$ equals
the rank-one outer product of `steeringModeFactors m ϕ`. -/
theorem colMajorVecEquiv_symm_steeringVec_eq_outerProd (m : Fin d → ℕ) (ϕ : ℝ) :
    (colMajorVecEquiv ℂ m).symm (steeringVec (∏ s, m s) ϕ) =
      outerProd (steeringModeFactors m ϕ) := by
  ext i
  rw [colMajorVecEquiv_symm_apply, steeringVec_apply, outerProd_apply]
  simp only [steeringModeFactors_def]
  rw [← Complex.exp_sum]
  congr 1
  rw [val_colMajorEquiv, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  push_cast
  ring

/-- For positive artificial mode dimensions $m_1, \dots, m_d > 0$, the quantized steering tensor
$\mathbf{H} = \mathrm{vec}^{-1}(h(\phi))$ has exact canonical polyadic rank $1$
(`article.tex:753`). -/
theorem cpRank_colMajorVecEquiv_symm_steeringVec (hm : ∀ s : Fin d, 0 < m s) (ϕ : ℝ) :
    cpRank ((colMajorVecEquiv ℂ m).symm (steeringVec (∏ s, m s) ϕ)) = 1 := by
  rw [colMajorVecEquiv_symm_steeringVec_eq_outerProd]
  refine cpRank_outerProd_eq_one ?_
  intro hzero
  have hval := congr_fun hzero (fun s ↦ ⟨0, hm s⟩)
  rw [outerProd_apply] at hval
  exact Finset.prod_ne_zero_iff.mpr (fun s _ ↦ Complex.exp_ne_zero _) hval

end TuckerAndSteeringVectors

end Papers.arxiv_2312_02088
