module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v2), https://arxiv.org/abs/2309.14958v2. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2309_14958.NearestDiagonal

/-!
# Minimax Duality and Complete Equality Characterization for Nearest-Diagonal Bounds

This module formalizes the minimax duality identities and complete bidirectional equality-case
characterizations of Section 5, Remarks 3 and 4 of Mostafa Einollahzadeh, *Minimum trace norm of
real symmetric and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v2`), stated on the
canonical Frobenius Hilbert spaces `Matrix.SymmFrobenius (Fin n)` and
`Matrix.HermFrobenius (Fin n)`:

- **Real symmetric minimax identity**:
  $\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty =
  \sup_{B \in \mathcal{B}_1 \cap \mathcal{D}_n^\perp} \langle A, B \rangle$ for every
  $A \in \mathcal{S}_n$, with the supremum attained on the compact set
  $\mathcal{B}_1 \cap \mathcal{D}_n^\perp$.
- **Real symmetric equality characterization (Remark 3)**: for $n > 1$ and arbitrary
  $M = \max_{i \neq j} |a_{ij}| \ge 0$, sufficiency, necessity, and equivalence for
  $\min_{D \in \mathcal{D}_n} \|A - D\|_\infty = \frac{n}{2} \max_{i \neq j} |a_{ij}|$ in terms
  of a nonzero primal extremal $B \in \mathcal{S}_n \cap \mathcal{D}_n^\perp$ with
  $a_{ij} = M \,\mathrm{sgn}(b_{ij})$ whenever $i \neq j$ and $b_{ij} \neq 0$.
- **Hermitian minimax identity**:
  $\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty =
  \sup_{B \in \mathcal{B}_1 \cap \mathcal{D}_n^\perp} \langle A, B \rangle$ for every
  $A \in \mathcal{H}_n$, attained on $\mathcal{B}_1 \cap \mathcal{D}_n^\perp$.
- **Hermitian equality characterization (Remark 4)**: for $n > 1$ and arbitrary
  $M = \max_{i \neq j} |a_{ij}| \ge 0$, sufficiency, necessity, and equivalence for
  $\min_{D \in \mathcal{D}_n} \|A - D\|_\infty = \cot(\frac{\pi}{2n})
  \max_{i \neq j} |a_{ij}|$ in terms of a nonzero primal extremal
  $B \in \mathcal{H}_n \cap \mathcal{D}_n^\perp$ with $a_{ij} = M \, b_{ij} / |b_{ij}|$ whenever
  $i \neq j$ and $b_{ij} \neq 0$.

## Main declarations

- `sInf_opNorm_sub_diagonal_eq_sSup_inner_real`,
  `exists_dual_extremal_of_eq_half_card_mul_offDiagMaxNorm`,
  `isLeast_opNorm_sub_diagonal_of_dual_extremal_real`,
  `sInf_opNorm_sub_diagonal_eq_half_card_mul_offDiagMaxNorm_iff`: real symmetric minimax identity
  and complete bidirectional equality characterization for all $M \ge 0$.
- `sInf_opNorm_sub_diagonal_eq_sSup_inner_hermitian`,
  `exists_dual_extremal_of_eq_cot_mul_offDiagMaxNorm`,
  `isLeast_opNorm_sub_diagonal_of_dual_extremal_hermitian`,
  `sInf_opNorm_sub_diagonal_eq_cot_mul_offDiagMaxNorm_iff`: Hermitian minimax identity and
  complete bidirectional equality characterization for all $M \ge 0$.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v2`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- `\label{remrealdual}`, `\label{eqrem}` (Section 5,
  lines 667–705): `sInf_opNorm_sub_diagonal_eq_sSup_inner_real`,
  `exists_dual_extremal_of_eq_half_card_mul_offDiagMaxNorm`,
  `isLeast_opNorm_sub_diagonal_of_dual_extremal_real`,
  `sInf_opNorm_sub_diagonal_eq_half_card_mul_offDiagMaxNorm_iff`.
- `\label{remf}` (Section 5, lines 757–770):
  `sInf_opNorm_sub_diagonal_eq_sSup_inner_hermitian`,
  `exists_dual_extremal_of_eq_cot_mul_offDiagMaxNorm`,
  `isLeast_opNorm_sub_diagonal_of_dual_extremal_hermitian`,
  `sInf_opNorm_sub_diagonal_eq_cot_mul_offDiagMaxNorm_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set InnerProductSpace Matrix
open scoped Topology Matrix.Norms.L2Operator

/-! ### Real Symmetric Minimax Duality and Equality Characterization -/

section RealDuality

private lemma opNorm_smul_real_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (c : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
    ‖c • M‖ = |c| * ‖M‖ := by
  have heq : c • M = (c : 𝕜) • M := by
    ext i j; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [heq, norm_smul, RCLike.norm_ofReal]

private lemma exists_sSup_inner_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} (hK : IsCompact K) (hKne : K.Nonempty) (A₀ : V) :
    ∃ B₀ ∈ K, sSup {r : ℝ | ∃ B : V, B ∈ K ∧ r = inner ℝ A₀ B} = inner ℝ A₀ B₀ := by
  obtain ⟨B₀, hB₀_mem, hB₀_max⟩ :=
    hK.exists_isMaxOn hKne (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
  refine ⟨B₀, hB₀_mem, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨inner ℝ A₀ B₀, ⟨B₀, hB₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨B, hB, rfl⟩; exact hB₀_max hB
  · refine le_csSup ⟨inner ℝ A₀ B₀, ?_⟩ ⟨B₀, hB₀_mem, rfl⟩
    rintro _ ⟨B, hB, rfl⟩; exact hB₀_max hB

private lemma cot_pos_and_mul_tan {n : ℕ} (hn : 1 < n) :
    0 < Real.cot (Real.pi / (2 * (n : ℝ))) ∧
      Real.cot (Real.pi / (2 * (n : ℝ))) * Real.tan (Real.pi / (2 * (n : ℝ))) = 1 := by
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  refine ⟨by rw [Real.cot_eq_cos_div_sin]; exact div_pos hcos_pos hsin_pos, ?_⟩
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]; field_simp [hsin_pos.ne', hcos_pos.ne']

/-- **Real symmetric dual minimax formula**: for every real symmetric matrix $A \in \mathcal{S}_n$,
the infimum spectral-norm distance from $A$ to $\mathcal{D}_n$ equals the supremum of
$\langle A, B \rangle$ over $B \in \mathcal{B}_1 \cap \mathcal{D}_n^\perp$. -/
theorem sInf_opNorm_sub_diagonal_eq_sSup_inner_real {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} =
      sSup {r : ℝ | ∃ B : Matrix.SymmFrobenius (Fin n),
        B ∈ ballOneReal n ∩
          ((realDiagSubspace n)ᗮ : Set (Matrix.SymmFrobenius (Fin n))) ∧
          r = inner ℝ (Matrix.SymmFrobenius.ofIsSymm A hA) B} := by
  let K : Set (Matrix.SymmFrobenius (Fin n)) :=
    ballOneReal n ∩ ((realDiagSubspace n)ᗮ : Set (Matrix.SymmFrobenius (Fin n)))
  let A₀ : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm A hA
  let S_inf : Set ℝ := {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖}
  let S_sup : Set ℝ :=
    {r : ℝ | ∃ B : Matrix.SymmFrobenius (Fin n), B ∈ K ∧ r = inner ℝ A₀ B}
  have hK0 : (0 : Matrix.SymmFrobenius (Fin n)) ∈ K :=
    ⟨zero_mem_ballOneReal n, (realDiagSubspace n)ᗮ.zero_mem⟩
  have hS_sup_ne : S_sup.Nonempty := ⟨0, ⟨0, hK0, (inner_zero_right A₀).symm⟩⟩
  have hS_inf_bdd : BddBelow S_inf := ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have h0_mem_inf : ‖A‖ ∈ S_inf := ⟨0, by simp⟩
  have hle_cross : ∀ r ∈ S_sup, ∀ t ∈ S_inf, r ≤ t := by
    rintro _ ⟨B, ⟨hB1, hBorth⟩, rfl⟩ _ ⟨d, rfl⟩
    rw [mem_ballOneReal_iff] at hB1
    let D₀ : Matrix.SymmFrobenius (Fin n) :=
      Matrix.SymmFrobenius.ofIsSymm (diagonal d) (isSymm_diagonal d)
    have horth : inner ℝ D₀ B = 0 :=
      (Submodule.mem_orthogonal _ _).mp hBorth D₀ (mem_realDiagSubspace_iff.mpr ⟨d, rfl⟩)
    let A_sub : Matrix.SymmFrobenius (Fin n) :=
      Matrix.SymmFrobenius.ofIsSymm (A - diagonal d) (hA.sub (isSymm_diagonal d))
    have hsplit : inner ℝ A₀ B = inner ℝ A_sub B := by
      have heq : A₀ = A_sub + D₀ := by ext i j; simp [A₀, A_sub, D₀]
      rw [heq, inner_add_left, horth, add_zero]
    rw [hsplit, real_inner_comm, Matrix.SymmFrobenius.inner_eq_trace_mul,
      ← B.conjTranspose_toMatrix, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    have hle := re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm
      (Y := A - diagonal d) B.isHermitian_toMatrix
    rw [RCLike.re_to_real] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)).trans (by rw [one_mul]))
  have hS_sup_bdd : BddAbove S_sup := ⟨‖A‖, fun r hr ↦ hle_cross r hr _ h0_mem_inf⟩
  refine le_antisymm ?_ (csSup_le hS_sup_ne fun r hr ↦
    le_csInf ⟨_, h0_mem_inf⟩ fun t ht ↦ hle_cross r hr t ht)
  have hsup_nn : 0 ≤ sSup S_sup := le_csSup hS_sup_bdd ⟨0, hK0, (inner_zero_right A₀).symm⟩
  rcases eq_or_lt_of_le hsup_nn with hsup0 | hsup_pos
  · have hA_orth : A₀ ∈ ((realDiagSubspace n)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro B hB
      have hinner_le (Y : Matrix.SymmFrobenius (Fin n)) (hY : Y ∈ K) : inner ℝ Y A₀ ≤ 0 := by
        rw [real_inner_comm, hsup0]
        exact le_csSup hS_sup_bdd ⟨Y, hY, rfl⟩
      have hinner_eq (Y : Matrix.SymmFrobenius (Fin n)) (hY : Y ∈ K) : inner ℝ Y A₀ = 0 := by
        have hneg_mem : -Y ∈ K := by
          refine ⟨?_, (realDiagSubspace n)ᗮ.neg_mem hY.2⟩
          rw [mem_ballOneReal_iff, map_neg, ← neg_one_smul ℝ Y.toMatrix,
            schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul]
          exact mem_ballOneReal_iff.mp hY.1
        have h1 := hinner_le Y hY
        have h2 := hinner_le (-Y) hneg_mem
        rw [inner_neg_left] at h2; linarith
      rcases eq_or_ne B 0 with rfl | hBne
      · exact inner_zero_left A₀
      · have hB1_ne : B.toMatrix ≠ 0 := by simpa using hBne
        have hs_pos : 0 < schattenNorm 1 B.toMatrix :=
          lt_of_le_of_ne (schattenNorm_nonneg 1 B.toMatrix)
            (Ne.symm ((schattenNorm_eq_zero_iff zero_lt_one).not.mpr hB1_ne))
        have hunit : (schattenNorm 1 B.toMatrix)⁻¹ • B ∈ K := by
          refine ⟨?_, (realDiagSubspace n)ᗮ.smul_mem _ hB⟩
          rw [mem_ballOneReal_iff, map_smul, schattenNorm_smul zero_lt_one,
            Real.norm_of_nonneg (inv_pos.mpr hs_pos).le, inv_mul_cancel₀ hs_pos.ne']
        have h0 := hinner_eq _ hunit
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at h0
        exact h0.resolve_left (inv_ne_zero hs_pos.ne')
    rw [Submodule.orthogonal_orthogonal, mem_realDiagSubspace_iff] at hA_orth
    obtain ⟨d, hd⟩ := hA_orth
    change A = diagonal d at hd
    rw [← hsup0]
    exact (csInf_le hS_inf_bdd ⟨d, rfl⟩).trans (by simp [hd])
  · set r : ℝ := sSup S_sup
    have hpolar_mem : r⁻¹ • A₀ ∈ oneSidedPolar K := by
      rw [mem_oneSidedPolar]
      intro B hB
      rw [real_inner_smul_right, real_inner_comm]
      have hle : inner ℝ A₀ B ≤ r := le_csSup hS_sup_bdd ⟨B, hB, rfl⟩
      exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hsup_pos).le).trans_eq
        (inv_mul_cancel₀ hsup_pos.ne')
    rw [oneSidedPolar_ballOne_inter_orth_real n] at hpolar_mem
    obtain ⟨C, hC, D, hD_mem, hsum⟩ := hpolar_mem
    obtain ⟨d, hD⟩ := mem_realDiagSubspace_iff.mp hD_mem
    change C + D = r⁻¹ • A₀ at hsum
    have hA_eq : A = r • C.toMatrix + diagonal (r • d) := by
      have h1 := congrArg Matrix.SymmFrobenius.toMatrix (congrArg (r • ·) hsum)
      rw [smul_inv_smul₀ hsup_pos.ne', Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
        map_add, hD, smul_add] at h1
      have hdiag_smul : r • diagonal d = diagonal (r • d) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag_smul] at h1
      exact h1.symm
    refine (csInf_le hS_inf_bdd ⟨r • d, rfl⟩).trans ?_
    have hdiff : A - diagonal (r • d) = r • C.toMatrix := by rw [hA_eq, add_sub_cancel_right]
    have hC' : ‖C.toMatrix‖ ≤ 1 := mem_ballOpNormReal_iff.mp hC
    rw [hdiff, opNorm_smul_real_eq, abs_of_pos hsup_pos]
    exact (mul_le_mul_of_nonneg_left hC' hsup_pos.le).trans_eq (mul_one r)

/-- For $1 < n$, if a real symmetric matrix $A \in \mathcal{S}_n$ attains
$\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty = \frac{n}{2} \max_{i \neq j} |a_{ij}|$, then there
exists a nonzero zero-diagonal real symmetric matrix $B$ attaining
$\sum_{i,j} |B_{ij}| = \frac{n}{2} \|B\|_1$ such that $A_{ij} = M \,\mathrm{sgn}(B_{ij})$
whenever $i \neq j$ and $B_{ij} \neq 0$, where $M = \max_{i \neq j} |A_{ij}| \ge 0$. -/
theorem exists_dual_extremal_of_eq_half_card_mul_offDiagMaxNorm {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (heq : sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} =
      ((n : ℝ) / 2) * offDiagMaxNorm A) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B ≠ 0 ∧ B.IsSymm ∧ B.diag = 0 ∧
      (∑ i : Fin n, ∑ j : Fin n, |B i j|) = ((n : ℝ) / 2) * schattenNorm 1 B ∧
      ∀ i j : Fin n, i ≠ j → B i j ≠ 0 → A i j = offDiagMaxNorm A * Real.sign (B i j) := by
  rcases eq_or_lt_of_le (offDiagMaxNorm_nonneg A) with hM0 | hMpos
  · obtain ⟨B, hBne, hBs, hBdiag, hBeq⟩ := exists_ne_zero_isSymm_diag_zero_schattenNorm_one_eq hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hBeq' : (∑ i : Fin n, ∑ j : Fin n, |B i j|) = ((n : ℝ) / 2) * schattenNorm 1 B := by
      rw [hBeq]
      field_simp [hn_ne]
    refine ⟨B, hBne, hBs, hBdiag, hBeq', fun i j hij _ ↦ ?_⟩
    have hle := norm_le_offDiagMaxNorm_of_ne A hij
    rw [← hM0, Real.norm_eq_abs] at hle
    have hAij0 : A i j = 0 := abs_nonpos_iff.mp hle
    rw [hAij0, ← hM0, zero_mul]
  · let K : Set (Matrix.SymmFrobenius (Fin n)) :=
      ballOneReal n ∩ ((realDiagSubspace n)ᗮ : Set (Matrix.SymmFrobenius (Fin n)))
    let A₀ : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm A hA
    obtain ⟨B₀, hB₀_mem, hsup_eq⟩ := exists_sSup_inner_eq
      ((isCompact_ballOneReal n).inter_right (realDiagSubspace n)ᗮ.isClosed_of_finiteDimensional)
      ⟨0, zero_mem_ballOneReal n, (realDiagSubspace n)ᗮ.zero_mem⟩ A₀
    have hinner_eq : inner ℝ A₀ B₀ = ((n : ℝ) / 2) * offDiagMaxNorm A := by
      rw [← hsup_eq, ← sInf_opNorm_sub_diagonal_eq_sSup_inner_real hA, heq]
    have hB₀s : B₀.toMatrix.IsSymm := B₀.isSymm_toMatrix
    have hBdiag : B₀.toMatrix.diag = 0 := mem_orthogonal_realDiagSubspace_iff.mp hB₀_mem.2
    have hB1 : schattenNorm 1 B₀.toMatrix ≤ 1 := mem_ballOneReal_iff.mp hB₀_mem.1
    have hBne : B₀.toMatrix ≠ 0 := by
      intro h0
      have hB₀0 : B₀ = 0 := Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp h0
      rw [hB₀0, inner_zero_right] at hinner_eq
      have hpos : 0 < ((n : ℝ) / 2) * offDiagMaxNorm A := by positivity
      linarith
    have hterm_le (i j : Fin n) :
        A i j * B₀.toMatrix i j ≤ offDiagMaxNorm A * |B₀.toMatrix i j| := by
      by_cases hij : i = j
      · subst hij
        have hBii : B₀.toMatrix i i = 0 := congr_fun hBdiag i
        simp [hBii]
      · calc A i j * B₀.toMatrix i j
            ≤ |A i j| * |B₀.toMatrix i j| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ offDiagMaxNorm A * |B₀.toMatrix i j| :=
              mul_le_mul_of_nonneg_right (norm_le_offDiagMaxNorm_of_ne A hij) (abs_nonneg _)
    have hsum_le1 :
        inner ℝ A₀ B₀ ≤ offDiagMaxNorm A * ∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j| := by
      rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm_le i j
    have hprimal := IsSymm.two_mul_sum_abs_le_mul_schattenNorm_one hB₀s hBdiag
    have hl1_le_half :
        (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|) ≤
          ((n : ℝ) / 2) * schattenNorm 1 B₀.toMatrix := by
      linarith
    have hl1_le_n2 : (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|) ≤ (n : ℝ) / 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|)
          ≤ ((n : ℝ) / 2) * schattenNorm 1 B₀.toMatrix := hl1_le_half
        _ ≤ ((n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hB1 (by positivity)
        _ = (n : ℝ) / 2 := mul_one _
    have hchain2 : offDiagMaxNorm A * (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|) ≤
        ((n : ℝ) / 2) * offDiagMaxNorm A := by
      nlinarith
    have hsum_eq1 :
        inner ℝ A₀ B₀ = offDiagMaxNorm A * ∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j| :=
      le_antisymm hsum_le1 (by linarith)
    have hl1_eq_n2 : (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|) = (n : ℝ) / 2 := by
      nlinarith
    have hB1_eq : schattenNorm 1 B₀.toMatrix = 1 := by
      have hn_rpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      nlinarith
    have hl1_eq :
        (∑ i : Fin n, ∑ j : Fin n, |B₀.toMatrix i j|) =
          ((n : ℝ) / 2) * schattenNorm 1 B₀.toMatrix := by
      rw [hB1_eq, mul_one, hl1_eq_n2]
    have hterm_eq : ∀ i j : Fin n,
        A i j * B₀.toMatrix i j = offDiagMaxNorm A * |B₀.toMatrix i j| := by
      have hdiff0 :
          (∑ i : Fin n, ∑ j : Fin n,
            (offDiagMaxNorm A * |B₀.toMatrix i j| - A i j * B₀.toMatrix i j)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Matrix.SymmFrobenius.inner_eq_sum,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hsum_eq1
        linarith
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_le i j)).mp hdiff0
      intro i j
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sub_nonneg.mpr (hterm_le i k)).mp (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      linarith
    refine ⟨B₀.toMatrix, hBne, hB₀s, hBdiag, hl1_eq, fun i j _ hBij ↦ ?_⟩
    have heq_ij := hterm_eq i j
    rcases lt_trichotomy (B₀.toMatrix i j) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg]
      rw [abs_of_neg hneg] at heq_ij
      have h1 : A i j * B₀.toMatrix i j = (offDiagMaxNorm A * (-1)) * B₀.toMatrix i j := by
        linarith
      exact mul_right_cancel₀ hneg.ne h1
    · exact absurd hzero hBij
    · rw [Real.sign_of_pos hpos, mul_one]
      rw [abs_of_pos hpos] at heq_ij
      exact mul_right_cancel₀ hpos.ne' heq_ij

/-- General real symmetric dual equality construction: if $B \in \mathcal{S}_n$ is nonzero with
zero diagonal and $\sum_{i,j} |B_{ij}| = \frac{n}{2} \|B\|_1$, then for any $M \ge 0$ and any
$A \in \mathcal{S}_n$ with $|A_{ij}| \le M$ off the diagonal and
$A_{ij} = M \,\mathrm{sgn}(B_{ij})$ whenever $i \neq j$ and $B_{ij} \neq 0$, the minimum
spectral-norm distance from $A$ to $\mathcal{D}_n$ equals $\frac{n}{2} \max_{i \neq j} |A_{ij}|$.
-/
theorem isLeast_opNorm_sub_diagonal_of_dual_extremal_real {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) ℝ}
    (hBne : B ≠ 0) (hBs : B.IsSymm) (hBdiag : B.diag = 0)
    (hBeq : (∑ i : Fin n, ∑ j : Fin n, |B i j|) = ((n : ℝ) / 2) * schattenNorm 1 B)
    {M : ℝ} (hM : 0 ≤ M) (hAs : A.IsSymm)
    (hA_le : ∀ i j : Fin n, i ≠ j → |A i j| ≤ M)
    (hA_eq : ∀ i j : Fin n, i ≠ j → B i j ≠ 0 → A i j = M * Real.sign (B i j)) :
    IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖}
      (((n : ℝ) / 2) * offDiagMaxNorm A) := by
  have hex_off : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ B i₀ j₀ ≠ 0 := by
    by_contra! hall
    apply hBne
    ext i j
    by_cases hij : i = j
    · subst hij; exact congr_fun hBdiag i
    · exact hall i j hij
  obtain ⟨i₀, j₀, hij₀, hB0⟩ := hex_off
  have hoff_eq : offDiagMaxNorm A = M := by
    refine le_antisymm ((offDiagMaxNorm_le_iff hM).mpr hA_le) ?_
    have hle := norm_le_offDiagMaxNorm_of_ne A hij₀
    have hs1 : |Real.sign (B i₀ j₀)| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero (B i₀ j₀) hB0 with hs | hs <;> simp [hs]
    rw [hA_eq i₀ j₀ hij₀ hB0, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, hs1, mul_one] at hle
    exact hle
  have hB1_pos : 0 < schattenNorm 1 B :=
    lt_of_le_of_ne (schattenNorm_nonneg 1 B)
      (Ne.symm ((schattenNorm_eq_zero_iff zero_lt_one).not.mpr hBne))
  have hlb : ∀ d : Fin n → ℝ, ((n : ℝ) / 2) * M ≤ ‖A - diagonal d‖ := by
    intro d
    have htr_diag : (Bᵀ * diagonal d).trace = 0 := by
      simp only [trace, diag_apply, mul_diagonal, transpose_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hBii : B i i = 0 := congr_fun hBdiag i
      simp [hBii]
    have htr_A : (Bᵀ * A).trace = M * ∑ i : Fin n, ∑ j : Fin n, |B i j| := by
      simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hBii : B i i = 0 := congr_fun hBdiag i
        simp [hBii]
      · rcases lt_trichotomy (B i j) 0 with hneg | hBij0 | hpos
        · rw [hA_eq i j hij hneg.ne, Real.sign_of_neg hneg, abs_of_neg hneg]; ring
        · simp [hBij0]
        · rw [hA_eq i j hij hpos.ne', Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    have htr_diff : ((A - diagonal d)ᵀ * B).trace = M * (((n : ℝ) / 2) * schattenNorm 1 B) := by
      rw [hBs.eq] at htr_A htr_diag
      rw [Matrix.transpose_sub, diagonal_transpose, hAs.eq, sub_mul, trace_sub,
        trace_mul_comm A B, htr_A, trace_mul_comm (diagonal d) B, htr_diag, sub_zero, hBeq]
    have hle := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (A - diagonal d) B
    rw [htr_diff, ← schattenNorm_one_eq_nuclearNorm, abs_of_nonneg (by positivity)] at hle
    have hmul : (((n : ℝ) / 2) * M) * schattenNorm 1 B ≤ ‖A - diagonal d‖ * schattenNorm 1 B := by
      linarith [show (((n : ℝ) / 2) * M) * schattenNorm 1 B =
        M * (((n : ℝ) / 2) * schattenNorm 1 B) by ring]
    exact le_of_mul_le_mul_right hmul hB1_pos
  obtain ⟨d₀, hd₀⟩ := exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm hAs
  rw [hoff_eq] at hd₀ ⊢
  have heq₀ : ‖A - diagonal d₀‖ = ((n : ℝ) / 2) * M := le_antisymm hd₀ (hlb d₀)
  exact ⟨⟨d₀, heq₀.symm⟩, by rintro _ ⟨d, rfl⟩; exact hlb d⟩

/-- Complete characterization of equality in the real symmetric nearest-diagonal spectral bound for
$1 < n$: $\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty = \frac{n}{2} \max_{i \neq j} |A_{ij}|$ if
and only if there exists a nonzero zero-diagonal real symmetric matrix $B$ satisfying
$\sum_{i,j} |B_{ij}| = \frac{n}{2} \|B\|_1$ and $A_{ij} = (\max_{k \neq l} |A_{kl}|)\,
\mathrm{sgn}(B_{ij})$ whenever $i \neq j$ and $B_{ij} \neq 0$. -/
theorem sInf_opNorm_sub_diagonal_eq_half_card_mul_offDiagMaxNorm_iff {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} =
      ((n : ℝ) / 2) * offDiagMaxNorm A ↔
      ∃ B : Matrix (Fin n) (Fin n) ℝ, B ≠ 0 ∧ B.IsSymm ∧ B.diag = 0 ∧
        (∑ i : Fin n, ∑ j : Fin n, |B i j|) = ((n : ℝ) / 2) * schattenNorm 1 B ∧
        ∀ i j : Fin n, i ≠ j → B i j ≠ 0 → A i j = offDiagMaxNorm A * Real.sign (B i j) := by
  refine ⟨exists_dual_extremal_of_eq_half_card_mul_offDiagMaxNorm hn hA, ?_⟩
  rintro ⟨B, hBne, hBs, hBdiag, hBeq, hA_eq⟩
  exact (isLeast_opNorm_sub_diagonal_of_dual_extremal_real hBne hBs hBdiag hBeq
    (offDiagMaxNorm_nonneg A) hA
    (fun i j hij ↦ by simpa only [Real.norm_eq_abs] using norm_le_offDiagMaxNorm_of_ne A hij)
    hA_eq).csInf_eq

end RealDuality

/-! ### Hermitian Minimax Duality and Equality Characterization -/

section HermitianDuality

/-- **Hermitian dual minimax formula**: for every Hermitian matrix $A \in \mathcal{H}_n$, the
infimum spectral-norm distance from $A$ to $\mathcal{D}_n$ equals the supremum of
$\langle A, B \rangle$ over $B \in \mathcal{B}_1 \cap \mathcal{D}_n^\perp$. -/
theorem sInf_opNorm_sub_diagonal_eq_sSup_inner_hermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} =
      sSup {r : ℝ | ∃ B : Matrix.HermFrobenius (Fin n),
        B ∈ ballOneHermitian n ∩
          ((hermitianDiagSubspace n)ᗮ : Set (Matrix.HermFrobenius (Fin n))) ∧
          r = inner ℝ (Matrix.HermFrobenius.ofIsHermitian A hA) B} := by
  let K : Set (Matrix.HermFrobenius (Fin n)) :=
    ballOneHermitian n ∩ ((hermitianDiagSubspace n)ᗮ : Set (Matrix.HermFrobenius (Fin n)))
  let A₀ : Matrix.HermFrobenius (Fin n) := Matrix.HermFrobenius.ofIsHermitian A hA
  let S_inf : Set ℝ := {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖}
  let S_sup : Set ℝ :=
    {r : ℝ | ∃ B : Matrix.HermFrobenius (Fin n), B ∈ K ∧ r = inner ℝ A₀ B}
  have hK0 : (0 : Matrix.HermFrobenius (Fin n)) ∈ K :=
    ⟨zero_mem_ballOneHermitian n, (hermitianDiagSubspace n)ᗮ.zero_mem⟩
  have hS_sup_ne : S_sup.Nonempty := ⟨0, ⟨0, hK0, (inner_zero_right A₀).symm⟩⟩
  have hS_inf_bdd : BddBelow S_inf := ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have h0_mem_inf : ‖A‖ ∈ S_inf := ⟨0, by simp⟩
  have hle_cross : ∀ r ∈ S_sup, ∀ t ∈ S_inf, r ≤ t := by
    rintro _ ⟨B, ⟨hB1, hBorth⟩, rfl⟩ _ ⟨d, rfl⟩
    rw [mem_ballOneHermitian_iff] at hB1
    let D_mat : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (d i : ℂ)
    have hDh : D_mat.IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [D_mat, conjTranspose_apply, hij, Ne.symm]
    let D₀ : Matrix.HermFrobenius (Fin n) := Matrix.HermFrobenius.ofIsHermitian D_mat hDh
    have horth : inner ℝ D₀ B = 0 :=
      (Submodule.mem_orthogonal _ _).mp hBorth D₀ (mem_hermitianDiagSubspace_iff.mpr ⟨d, rfl⟩)
    let A_sub : Matrix.HermFrobenius (Fin n) :=
      Matrix.HermFrobenius.ofIsHermitian (A - D_mat) (hA.sub hDh)
    have hsplit : inner ℝ A₀ B = inner ℝ A_sub B := by
      have heq : A₀ = A_sub + D₀ := by ext i j; simp [A₀, A_sub, D₀]
      rw [heq, inner_add_left, horth, add_zero]
    rw [hsplit, real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul,
      ← B.conjTranspose_toMatrix, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    have hle := re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm (Y := A - D_mat)
      B.isHermitian_toMatrix
    rw [RCLike.re_to_complex] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)).trans (by rw [one_mul]))
  have hS_sup_bdd : BddAbove S_sup := ⟨‖A‖, fun r hr ↦ hle_cross r hr _ h0_mem_inf⟩
  refine le_antisymm ?_ (csSup_le hS_sup_ne fun r hr ↦
    le_csInf ⟨_, h0_mem_inf⟩ fun t ht ↦ hle_cross r hr t ht)
  have hsup_nn : 0 ≤ sSup S_sup := le_csSup hS_sup_bdd ⟨0, hK0, (inner_zero_right A₀).symm⟩
  rcases eq_or_lt_of_le hsup_nn with hsup0 | hsup_pos
  · have hA_orth : A₀ ∈ ((hermitianDiagSubspace n)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro B hB
      have hinner_le (Y : Matrix.HermFrobenius (Fin n)) (hY : Y ∈ K) : inner ℝ Y A₀ ≤ 0 := by
        rw [real_inner_comm, hsup0]
        exact le_csSup hS_sup_bdd ⟨Y, hY, rfl⟩
      have hinner_eq (Y : Matrix.HermFrobenius (Fin n)) (hY : Y ∈ K) : inner ℝ Y A₀ = 0 := by
        have hneg_mem : -Y ∈ K := by
          refine ⟨?_, (hermitianDiagSubspace n)ᗮ.neg_mem hY.2⟩
          rw [mem_ballOneHermitian_iff, map_neg, ← neg_one_smul ℂ Y.toMatrix,
            schattenNorm_smul zero_lt_one, norm_neg, norm_one, one_mul]
          exact mem_ballOneHermitian_iff.mp hY.1
        have h1 := hinner_le Y hY
        have h2 := hinner_le (-Y) hneg_mem
        rw [inner_neg_left] at h2; linarith
      rcases eq_or_ne B 0 with rfl | hBne
      · exact inner_zero_left A₀
      · have hB1_ne : B.toMatrix ≠ 0 := by simpa using hBne
        have hs_pos : 0 < schattenNorm 1 B.toMatrix :=
          lt_of_le_of_ne (schattenNorm_nonneg 1 B.toMatrix)
            (Ne.symm ((schattenNorm_eq_zero_iff zero_lt_one).not.mpr hB1_ne))
        have hunit : (schattenNorm 1 B.toMatrix)⁻¹ • B ∈ K := by
          refine ⟨?_, (hermitianDiagSubspace n)ᗮ.smul_mem _ hB⟩
          rw [mem_ballOneHermitian_iff, map_smul]
          have heq : (schattenNorm 1 B.toMatrix)⁻¹ • B.toMatrix =
              (((schattenNorm 1 B.toMatrix)⁻¹ : ℝ) : ℂ) • B.toMatrix := by
            ext i j; simp [Complex.real_smul]
          rw [heq, schattenNorm_smul zero_lt_one, Complex.norm_real,
            Real.norm_of_nonneg (inv_pos.mpr hs_pos).le, inv_mul_cancel₀ hs_pos.ne']
        have h0 := hinner_eq _ hunit
        rw [inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at h0
        exact h0.resolve_left (inv_ne_zero hs_pos.ne')
    rw [Submodule.orthogonal_orthogonal, mem_hermitianDiagSubspace_iff] at hA_orth
    obtain ⟨d, hd⟩ := hA_orth
    change A = diagonal (fun i ↦ (d i : ℂ)) at hd
    rw [← hsup0]
    exact (csInf_le hS_inf_bdd ⟨d, rfl⟩).trans (by simp [hd])
  · set r : ℝ := sSup S_sup
    have hpolar_mem : r⁻¹ • A₀ ∈ oneSidedPolar K := by
      rw [mem_oneSidedPolar]
      intro B hB
      rw [real_inner_smul_right, real_inner_comm]
      have hle : inner ℝ A₀ B ≤ r := le_csSup hS_sup_bdd ⟨B, hB, rfl⟩
      exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hsup_pos).le).trans_eq
        (inv_mul_cancel₀ hsup_pos.ne')
    rw [oneSidedPolar_ballOne_inter_orth_hermitian n] at hpolar_mem
    obtain ⟨C, hC, D, hD_mem, hsum⟩ := hpolar_mem
    obtain ⟨d, hD⟩ := mem_hermitianDiagSubspace_iff.mp hD_mem
    change C + D = r⁻¹ • A₀ at hsum
    have hA_eq : A = r • C.toMatrix + diagonal (fun i ↦ ((r • d) i : ℂ)) := by
      have h1 := congrArg Matrix.HermFrobenius.toMatrix (congrArg (r • ·) hsum)
      rw [smul_inv_smul₀ hsup_pos.ne', Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_smul,
        map_add, hD, smul_add] at h1
      have hdiag_smul : r • diagonal (fun i : Fin n ↦ (d i : ℂ)) =
          diagonal (fun i : Fin n ↦ ((r • d) i : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      rw [hdiag_smul] at h1
      exact h1.symm
    refine (csInf_le hS_inf_bdd ⟨r • d, rfl⟩).trans ?_
    have hdiff : A - diagonal (fun i ↦ ((r • d) i : ℂ)) = r • C.toMatrix := by
      rw [hA_eq, add_sub_cancel_right]
    have hC' : ‖C.toMatrix‖ ≤ 1 := mem_ballOpNormHermitian_iff.mp hC
    rw [hdiff, opNorm_smul_real_eq, abs_of_pos hsup_pos]
    exact (mul_le_mul_of_nonneg_left hC' hsup_pos.le).trans_eq (mul_one r)

private lemma complex_eq_mul_div_norm_of_re_conj_mul_eq {z w : ℂ} {M : ℝ}
    (hw : w ≠ 0) (hz : ‖z‖ ≤ M) (heq : (starRingEnd ℂ z * w).re = M * ‖w‖) :
    z = (M : ℂ) * (w / (‖w‖ : ℂ)) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm_eq : ‖starRingEnd ℂ z * w‖ = M * ‖w‖ := by
    refine le_antisymm ?_ ?_
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right hz hw_pos.le
    · exact heq ▸ Complex.re_le_norm _
  have him0 : (starRingEnd ℂ z * w).im = 0 := by
    have hsq : (starRingEnd ℂ z * w).re ^ 2 + (starRingEnd ℂ z * w).im ^ 2 =
        ‖starRingEnd ℂ z * w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [heq, hnorm_eq] at hsq
    nlinarith [sq_nonneg (starRingEnd ℂ z * w).im]
  have hprod : starRingEnd ℂ z * w = ((M * ‖w‖ : ℝ) : ℂ) :=
    Complex.ext heq (by simp [him0])
  have hconj_eq : starRingEnd ℂ z = ((M * ‖w‖ : ℝ) : ℂ) / w :=
    eq_div_of_mul_eq hw hprod
  have hconj_w : starRingEnd ℂ w * w = (‖w‖ ^ 2 : ℝ) := by
    simpa [sq] using Complex.conj_mul' w
  calc z = starRingEnd ℂ (starRingEnd ℂ z) := (Complex.conj_conj z).symm
    _ = ((M * ‖w‖ : ℝ) : ℂ) / starRingEnd ℂ w := by
        rw [hconj_eq, map_div₀, Complex.conj_ofReal]
    _ = ((M * ‖w‖ : ℝ) : ℂ) * w / (starRingEnd ℂ w * w) := by
        rw [mul_div_mul_right _ _ hw]
    _ = (M : ℂ) * (w / (‖w‖ : ℂ)) := by
        rw [hconj_w]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne']

/-- For $1 < n$, if a Hermitian matrix $A \in \mathcal{H}_n$ attains
$\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty = \cot(\frac{\pi}{2n}) \max_{i \neq j} |a_{ij}|$,
then there exists a nonzero zero-diagonal Hermitian matrix $B$ attaining
$\|B\|_1 = \tan(\frac{\pi}{2n}) \sum_{i,j} |B_{ij}|$ such that
$A_{ij} = M \, B_{ij} / |B_{ij}|$ whenever $i \neq j$ and $B_{ij} \neq 0$, where
$M = \max_{i \neq j} |A_{ij}| \ge 0$. -/
theorem exists_dual_extremal_of_eq_cot_mul_offDiagMaxNorm {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (heq : sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} =
      Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm A) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B ≠ 0 ∧ B.IsHermitian ∧ B.diag = 0 ∧
      schattenNorm 1 B =
        Real.tan (Real.pi / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) ∧
      ∀ i j : Fin n, i ≠ j → B i j ≠ 0 →
        A i j = (offDiagMaxNorm A : ℂ) * (B i j / (‖B i j‖ : ℂ)) := by
  rcases eq_or_lt_of_le (offDiagMaxNorm_nonneg A) with hM0 | hMpos
  · obtain ⟨B, hBne, hBh, hBdiag, hBeq⟩ :=
      exists_ne_zero_isHermitian_diag_zero_schattenNorm_one_eq hn
    refine ⟨B, hBne, hBh, hBdiag, hBeq, fun i j hij _ ↦ ?_⟩
    have hle := norm_le_offDiagMaxNorm_of_ne A hij
    rw [← hM0] at hle
    have hAij0 : A i j = 0 := norm_le_zero_iff.mp hle
    rw [hAij0, ← hM0, Complex.ofReal_zero, zero_mul]
  · set θ : ℝ := Real.pi / (2 * (n : ℝ))
    obtain ⟨hcot_pos, hcot_tan⟩ := cot_pos_and_mul_tan hn
    let K : Set (Matrix.HermFrobenius (Fin n)) :=
      ballOneHermitian n ∩ ((hermitianDiagSubspace n)ᗮ : Set (Matrix.HermFrobenius (Fin n)))
    let A₀ : Matrix.HermFrobenius (Fin n) := Matrix.HermFrobenius.ofIsHermitian A hA
    obtain ⟨B₀, hB₀_mem, hsup_eq⟩ := exists_sSup_inner_eq
      ((isCompact_ballOneHermitian n).inter_right
        (hermitianDiagSubspace n)ᗮ.isClosed_of_finiteDimensional)
      ⟨0, zero_mem_ballOneHermitian n, (hermitianDiagSubspace n)ᗮ.zero_mem⟩ A₀
    have hinner_eq : inner ℝ A₀ B₀ = Real.cot θ * offDiagMaxNorm A := by
      rw [← hsup_eq, ← sInf_opNorm_sub_diagonal_eq_sSup_inner_hermitian hA, heq]
    have hB₀h : B₀.toMatrix.IsHermitian := B₀.isHermitian_toMatrix
    have hBdiag : B₀.toMatrix.diag = 0 := mem_orthogonal_hermitianDiagSubspace_iff.mp hB₀_mem.2
    have hB1 : schattenNorm 1 B₀.toMatrix ≤ 1 := mem_ballOneHermitian_iff.mp hB₀_mem.1
    have hBne : B₀.toMatrix ≠ 0 := by
      intro h0
      have hB₀0 : B₀ = 0 := Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp h0
      rw [hB₀0, inner_zero_right] at hinner_eq
      have hpos : 0 < Real.cot θ * offDiagMaxNorm A := mul_pos hcot_pos hMpos
      linarith
    have hterm_le (i j : Fin n) :
        (starRingEnd ℂ (A i j) * B₀.toMatrix i j).re ≤ offDiagMaxNorm A * ‖B₀.toMatrix i j‖ := by
      by_cases hij : i = j
      · subst hij
        have hBii : B₀.toMatrix i i = 0 := congr_fun hBdiag i
        simp [hBii]
      · calc (starRingEnd ℂ (A i j) * B₀.toMatrix i j).re
            ≤ ‖starRingEnd ℂ (A i j) * B₀.toMatrix i j‖ := Complex.re_le_norm _
          _ = ‖A i j‖ * ‖B₀.toMatrix i j‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ offDiagMaxNorm A * ‖B₀.toMatrix i j‖ :=
              mul_le_mul_of_nonneg_right (norm_le_offDiagMaxNorm_of_ne A hij) (norm_nonneg _)
    have hinner_sum :
        inner ℝ A₀ B₀ =
          ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ (A i j) * B₀.toMatrix i j).re := by
      rw [Matrix.HermFrobenius.inner_eq_re_sum, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    have hsum_le1 :
        inner ℝ A₀ B₀ ≤ offDiagMaxNorm A * ∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖ := by
      rw [hinner_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hterm_le i j
    have hprimal := IsHermitian.tan_pi_div_two_mul_sum_norm_le_schattenNorm_one hn hB₀h hBdiag
    have hl1_le_cot :
        (∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖) ≤
          Real.cot θ * schattenNorm 1 B₀.toMatrix := by
      calc (∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖)
          = Real.cot θ * (Real.tan θ * ∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖) := by
            rw [← mul_assoc, hcot_tan, one_mul]
        _ ≤ Real.cot θ * schattenNorm 1 B₀.toMatrix := mul_le_mul_of_nonneg_left hprimal hcot_pos.le
    have hl1_le : (∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖) ≤ Real.cot θ :=
      hl1_le_cot.trans ((mul_le_mul_of_nonneg_left hB1 hcot_pos.le).trans_eq (mul_one _))
    have hchain2 : offDiagMaxNorm A * (∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖) ≤
        Real.cot θ * offDiagMaxNorm A := by
      nlinarith
    have hsum_eq1 :
        inner ℝ A₀ B₀ = offDiagMaxNorm A * ∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖ :=
      le_antisymm hsum_le1 (by linarith)
    have hl1_eq_cot : (∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖) = Real.cot θ := by
      nlinarith
    have hB1_eq : schattenNorm 1 B₀.toMatrix = 1 := by nlinarith
    have hBeq :
        schattenNorm 1 B₀.toMatrix = Real.tan θ * ∑ i : Fin n, ∑ j : Fin n, ‖B₀.toMatrix i j‖ := by
      rw [hB1_eq, hl1_eq_cot, mul_comm, hcot_tan]
    have hterm_eq : ∀ i j : Fin n,
        (starRingEnd ℂ (A i j) * B₀.toMatrix i j).re = offDiagMaxNorm A * ‖B₀.toMatrix i j‖ := by
      have hdiff0 :
          (∑ i : Fin n, ∑ j : Fin n,
            (offDiagMaxNorm A * ‖B₀.toMatrix i j‖ -
              (starRingEnd ℂ (A i j) * B₀.toMatrix i j).re)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hinner_sum] at hsum_eq1
        linarith
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hterm_le i j)).mp hdiff0
      intro i j
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        sub_nonneg.mpr (hterm_le i k)).mp (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      linarith
    refine ⟨B₀.toMatrix, hBne, hB₀h, hBdiag, hBeq, fun i j hij hBij ↦ ?_⟩
    exact complex_eq_mul_div_norm_of_re_conj_mul_eq hBij
      (norm_le_offDiagMaxNorm_of_ne A hij) (hterm_eq i j)

/-- General Hermitian dual equality construction: if $B \in \mathcal{H}_n$ is nonzero with zero
diagonal and $\|B\|_1 = \tan(\frac{\pi}{2n}) \sum_{i,j} |B_{ij}|$, then for any $M \ge 0$ and
any $A \in \mathcal{H}_n$ with $|A_{ij}| \le M$ off the diagonal and
$A_{ij} = M \frac{B_{ij}}{|B_{ij}|}$ whenever $i \neq j$ and $B_{ij} \neq 0$, the minimum
spectral-norm distance from $A$ to $\mathcal{D}_n$ equals
$\cot(\frac{\pi}{2n}) \max_{i \neq j} |A_{ij}|$. -/
theorem isLeast_opNorm_sub_diagonal_of_dual_extremal_hermitian {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) ℂ}
    (hBne : B ≠ 0) (hBh : B.IsHermitian) (hBdiag : B.diag = 0)
    (hBeq : schattenNorm 1 B =
      Real.tan (Real.pi / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖))
    {M : ℝ} (hM : 0 ≤ M) (hAh : A.IsHermitian)
    (hA_le : ∀ i j : Fin n, i ≠ j → ‖A i j‖ ≤ M)
    (hA_eq : ∀ i j : Fin n, i ≠ j → B i j ≠ 0 → A i j = (M : ℂ) * (B i j / (‖B i j‖ : ℂ))) :
    IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖}
      (Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm A) := by
  have hex_off : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ B i₀ j₀ ≠ 0 := by
    by_contra! hall
    apply hBne
    ext i j
    by_cases hij : i = j
    · subst hij; exact congr_fun hBdiag i
    · exact hall i j hij
  obtain ⟨i₀, j₀, hij₀, hB0⟩ := hex_off
  have hn : 1 < n := by
    by_contra! hle
    rcases n with _ | _ | _
    · exact Fin.elim0 i₀
    · rw [Fin.eq_zero i₀, Fin.eq_zero j₀] at hij₀; exact hij₀ rfl
    · omega
  have hoff_eq : offDiagMaxNorm A = M := by
    refine le_antisymm ((offDiagMaxNorm_le_iff hM).mpr hA_le) ?_
    have hle := norm_le_offDiagMaxNorm_of_ne A hij₀
    have hB0_norm : ‖B i₀ j₀‖ ≠ 0 := norm_ne_zero_iff.mpr hB0
    rw [hA_eq i₀ j₀ hij₀ hB0, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hM, Real.norm_of_nonneg (norm_nonneg _), div_self hB0_norm,
      mul_one] at hle
    exact hle
  set θ : ℝ := Real.pi / (2 * (n : ℝ))
  obtain ⟨hcot_pos, hcot_tan⟩ := cot_pos_and_mul_tan hn
  have hl1_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ := by
    refine lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) fun h0 ↦ hBne ?_
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ norm_nonneg (B i j)).mp h0.symm
    ext i j
    exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ norm_nonneg (B i k)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))
  have hlb : ∀ d : Fin n → ℝ, Real.cot θ * M ≤ ‖A - diagonal (fun i ↦ (d i : ℂ))‖ := by
    intro d
    have htr_diag : ((Bᴴ * diagonal (fun i ↦ (d i : ℂ))).trace).re = 0 := by
      simp only [trace, diag_apply, mul_diagonal, conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hBii : B i i = 0 := congr_fun hBdiag i
      simp [hBii]
    have htr_A : ((Bᴴ * A).trace).re = M * ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ := by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Finset.mul_sum, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hBii : B i i = 0 := congr_fun hBdiag i
        simp [hBii]
      · rcases eq_or_ne (B i j) 0 with hBij0 | hBij_ne
        · simp [hBij0]
        · have hBij_norm : ‖B i j‖ ≠ 0 := norm_ne_zero_iff.mpr hBij_ne
          rw [hA_eq i j hij hBij_ne]
          have hprod : starRingEnd ℂ (B i j) * ((M : ℂ) * (B i j / (‖B i j‖ : ℂ))) =
              ((M * ‖B i j‖ : ℝ) : ℂ) := by
            rw [← mul_assoc, mul_comm (starRingEnd ℂ (B i j)) (M : ℂ), mul_assoc,
              ← mul_div_assoc, Complex.conj_mul', sq,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hBij_norm), Complex.ofReal_mul]
          rw [hprod, Complex.ofReal_re]
    have htr_diff :
        ((Bᴴ * (A - diagonal (fun i ↦ (d i : ℂ)))).trace).re =
          M * ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re, htr_A, htr_diag, sub_zero]
    have hholder := re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm
      (Y := A - diagonal (fun i ↦ (d i : ℂ))) hBh
    rw [RCLike.re_to_complex, htr_diff, hBeq] at hholder
    have hmul : (Real.cot θ * M) * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) ≤
        ‖A - diagonal (fun i ↦ (d i : ℂ))‖ * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) := by
      calc (Real.cot θ * M) * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖)
          = Real.cot θ * (M * ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) := by ring
        _ ≤ Real.cot θ * (Real.tan θ * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) *
              ‖A - diagonal (fun i ↦ (d i : ℂ))‖) :=
            mul_le_mul_of_nonneg_left hholder hcot_pos.le
        _ = (Real.cot θ * Real.tan θ) * ‖A - diagonal (fun i ↦ (d i : ℂ))‖ *
              (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) := by ring
        _ = ‖A - diagonal (fun i ↦ (d i : ℂ))‖ *
              (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) := by rw [hcot_tan, one_mul]
    exact le_of_mul_le_mul_right hmul hl1_pos
  obtain ⟨d₀, hd₀⟩ := exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm hn hAh
  rw [hoff_eq] at hd₀ ⊢
  have heq₀ : ‖A - diagonal (fun i ↦ (d₀ i : ℂ))‖ = Real.cot θ * M :=
    le_antisymm hd₀ (hlb d₀)
  exact ⟨⟨d₀, heq₀.symm⟩, by rintro _ ⟨d, rfl⟩; exact hlb d⟩

/-- Complete characterization of equality in the Hermitian nearest-diagonal spectral bound for
$1 < n$: $\inf_{D \in \mathcal{D}_n} \|A - D\|_\infty = \cot(\frac{\pi}{2n})
\max_{i \neq j} |A_{ij}|$ if and only if there exists a nonzero zero-diagonal Hermitian matrix $B$
satisfying $\|B\|_1 = \tan(\frac{\pi}{2n}) \sum_{i,j} |B_{ij}|$ and
$A_{ij} = (\max_{k \neq l} |A_{kl}|)\, B_{ij} / |B_{ij}|$ whenever $i \neq j$ and $B_{ij} \neq 0$.
-/
theorem sInf_opNorm_sub_diagonal_eq_cot_mul_offDiagMaxNorm_iff {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} =
      Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm A ↔
      ∃ B : Matrix (Fin n) (Fin n) ℂ, B ≠ 0 ∧ B.IsHermitian ∧ B.diag = 0 ∧
        schattenNorm 1 B =
          Real.tan (Real.pi / (2 * (n : ℝ))) * (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖) ∧
        ∀ i j : Fin n, i ≠ j → B i j ≠ 0 →
          A i j = (offDiagMaxNorm A : ℂ) * (B i j / (‖B i j‖ : ℂ)) := by
  refine ⟨exists_dual_extremal_of_eq_cot_mul_offDiagMaxNorm hn hA, ?_⟩
  rintro ⟨B, hBne, hBh, hBdiag, hBeq, hA_eq⟩
  exact (isLeast_opNorm_sub_diagonal_of_dual_extremal_hermitian hBne hBh hBdiag hBeq
    (offDiagMaxNorm_nonneg A) hA (fun i j hij ↦ norm_le_offDiagMaxNorm_of_ne A hij) hA_eq).csInf_eq

end HermitianDuality

end Papers.arxiv_2309_14958
