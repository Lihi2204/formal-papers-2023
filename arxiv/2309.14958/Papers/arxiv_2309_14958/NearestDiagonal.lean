module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.DualBounds
public import Papers.arxiv_2309_14958.RealDualExamples
public import Papers.arxiv_2309_14958.HermitianDualExamples

/-!
# Nearest Real Diagonal Matrices in the Spectral Norm

This module formalizes the nearest-diagonal spectral-norm distance theorems, attainment, sharpness,
and repaired even-order block extremality of Mostafa Einollahzadeh, *Minimum trace norm of real
symmetric and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v1`), Section 1 and
Section 5:

- **Real symmetric nearest-diagonal bound (Theorem 3)**:
  $\min_{D \in \mathcal{D}_n} \|A - D\|_\infty \le \frac{n}{2} \max_{i \neq j} |a_{ij}|$
  for every $A \in \mathcal{S}_n$, attained at $J_n$ with value $n / 2$ and sharp for $n > 1$.
- **Hermitian nearest-diagonal bound (Theorem 4)**:
  $\min_{D \in \mathcal{D}_n} \|A - D\|_\infty \le \cot(\frac{\pi}{2n})
  \max_{i \neq j} |a_{ij}|$ for every $A \in \mathcal{H}_n$ and $n > 1$, and sharp for $n > 1$.
- **Repaired even-order off-diagonal all-ones block family (Remark 3)**: for $m \ge 1$, every real
  symmetric $2m \times 2m$ matrix with off-diagonal entries bounded by $1$ and off-diagonal
  $m \times m$ blocks equal to $J_m$ attains $\min_{D \in \mathcal{D}_{2m}} \|A - D\|_\infty = m$.

## Main declarations

- `exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm`,
  `exists_isLeast_opNorm_sub_diagonal_real`,
  `sInf_opNorm_sub_diagonal_le_half_card_mul_offDiagMaxNorm`,
  `isLeast_opNorm_allOnes_sub_diagonal`, `isLeast_const_isSymm_opNorm_sub_diagonal`: real
  symmetric nearest-diagonal upper bound, attainment, $J_n$ extremality, and sharpness.
- `isLeast_opNorm_sub_diagonal_of_offDiagBlocks_eq_one`: even-order off-diagonal all-ones block
  extremality.
- `exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm`,
  `exists_isLeast_opNorm_sub_diagonal_hermitian`,
  `sInf_opNorm_sub_diagonal_le_cot_mul_offDiagMaxNorm`,
  `isLeast_const_isHermitian_opNorm_sub_diagonal`: Hermitian nearest-diagonal upper bound,
  attainment, and sharpness.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v1`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- `\label{realdual}` and `\label{dualreal3}` (Section 1 and Section 5):
  `exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm`,
  `exists_isLeast_opNorm_sub_diagonal_real`,
  `sInf_opNorm_sub_diagonal_le_half_card_mul_offDiagMaxNorm`,
  `isLeast_opNorm_allOnes_sub_diagonal`, `isLeast_const_isSymm_opNorm_sub_diagonal`.
- `\label{remrealdual}` (Section 5, lines 717–721, repaired with $J_{n/2}$):
  `isLeast_opNorm_sub_diagonal_of_offDiagBlocks_eq_one`.
- `\label{complexdual}` and `\label{dualc3}` (Section 1 and Section 5):
  `exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm`,
  `exists_isLeast_opNorm_sub_diagonal_hermitian`,
  `sInf_opNorm_sub_diagonal_le_cot_mul_offDiagMaxNorm`,
  `isLeast_const_isHermitian_opNorm_sub_diagonal`.

## Formalization Notes

See `Papers/arxiv_2309_14958/RealDualExamples.lean` and `README.md#formalization-notes` for
the Section 5, Remark 3 off-diagonal block $I_{n/2}$ vs. $J_{n/2}$ discrepancy.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set InnerProductSpace Matrix
open scoped Topology Matrix.Norms.L2Operator

/-! ### Existence of a Nearest Real Diagonal Matrix -/

section Attainment

private lemma opNorm_smul_real {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (c : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) : ‖c • M‖ = |c| * ‖M‖ := by
  have heq : c • M = (c : 𝕜) • M := by
    ext i j; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [heq, norm_smul, RCLike.norm_ofReal]

private lemma exists_isLeast_opNorm_sub_diagonal_aux {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ t : ℝ, IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : 𝕜))‖} t := by
  let f : (Fin n → ℝ) → ℝ := fun d ↦ ‖A - diagonal (fun i ↦ (d i : 𝕜))‖
  let diagMap : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) 𝕜 :=
    { toFun := fun d ↦ diagonal (fun i ↦ (d i : 𝕜))
      map_add' := fun d₁ d₂ ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun c d ↦ by
        ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_smul (K := 𝕜)] }
  have hf_cont : Continuous f :=
    continuous_norm.comp (continuous_const.sub diagMap.continuous_of_finiteDimensional)
  let R : ℝ := 2 * ‖A‖ + 1
  have h0_mem : (0 : Fin n → ℝ) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    rw [mem_closedBall_zero_iff, norm_zero]
    dsimp [R]; linarith [norm_nonneg A]
  obtain ⟨d₀, -, hd₀_min⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
  refine ⟨f d₀, ⟨d₀, rfl⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  by_cases hd_mem : d ∈ Metric.closedBall (0 : Fin n → ℝ) R
  · exact hd₀_min hd_mem
  · have hd_gt : R < ‖d‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hd_mem)
    have hf0 : f 0 = ‖A‖ := by simp [f]
    have h0_le : f d₀ ≤ ‖A‖ := hf0 ▸ hd₀_min h0_mem
    have hi : ∀ i : Fin n, ‖d i‖ - ‖A‖ ≤ f d := fun i ↦ by
      have h1 : ‖(A - diagonal (fun k ↦ (d k : 𝕜))) i i‖ ≤ f d :=
        Matrix.norm_apply_le_l2_opNorm _ i i
      have h2 : ‖d i‖ - ‖A i i‖ ≤ ‖A i i - (d i : 𝕜)‖ := by
        have hsub := norm_sub_norm_le ((d i : 𝕜)) (A i i)
        rwa [RCLike.norm_ofReal, ← Real.norm_eq_abs, norm_sub_rev] at hsub
      have h3 : ‖A i i‖ ≤ ‖A‖ := Matrix.norm_apply_le_l2_opNorm A i i
      simp only [Matrix.sub_apply, diagonal_apply_eq] at h1
      linarith
    have hd_le : ‖d‖ ≤ f d + ‖A‖ :=
      (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i ↦ by
        linarith [hi i]
    dsimp [R] at hd_gt
    linarith

/-- The minimum spectral-norm distance from any `n × n` real matrix `A` to the real diagonal
subspace is attained. -/
theorem exists_isLeast_opNorm_sub_diagonal_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ t : ℝ, IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} t := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using exists_isLeast_opNorm_sub_diagonal_aux A

/-- The minimum spectral-norm distance from any `n × n` complex matrix `A` to the real diagonal
subspace is attained. -/
theorem exists_isLeast_opNorm_sub_diagonal_hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ t : ℝ, IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} t :=
  exists_isLeast_opNorm_sub_diagonal_aux A

end Attainment

/-! ### Real Symmetric Nearest-Diagonal Bound and Sharpness -/

section RealSymmetricBound

/-- For every `n × n` real symmetric matrix `A`, there exists a real diagonal matrix `diagonal d`
at spectral distance at most `(n / 2) * offDiagMaxNorm A` from `A`. -/
theorem exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ d : Fin n → ℝ, ‖A - diagonal d‖ ≤ ((n : ℝ) / 2) * offDiagMaxNorm A := by
  set M : ℝ := offDiagMaxNorm A
  rcases eq_or_lt_of_le (offDiagMaxNorm_nonneg A) with hM0 | hMpos
  · obtain ⟨d, hd⟩ := offDiagMaxNorm_eq_zero_iff_exists_diagonal.mp hM0.symm
    exact ⟨d, by rw [hd, sub_self, norm_zero]; exact mul_nonneg (by positivity) (by linarith)⟩
  · let B : Matrix (Fin n) (Fin n) ℝ := M⁻¹ • zeroDiag A
    have hBs : B.IsSymm := (IsSymm.zeroDiag hA).smul M⁻¹
    have hB_mem : Matrix.SymmFrobenius.ofIsSymm B hBs ∈ ballEntryMaxReal n := by
      rw [mem_ballEntryMaxReal_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      intro i j
      by_cases hij : i = j
      · subst hij; simp [B]
      · simp only [B, Matrix.smul_apply, smul_eq_mul, zeroDiag_apply_of_ne A hij, abs_mul]
        rw [abs_of_nonneg (inv_pos.mpr hMpos).le]
        exact (mul_le_mul_of_nonneg_left (norm_le_offDiagMaxNorm_of_ne A hij)
          (inv_pos.mpr hMpos).le).trans_eq (inv_mul_cancel₀ hMpos.ne')
    obtain ⟨_, ⟨C, hC, rfl⟩, D, hD_mem, hsum⟩ :=
      ballEntryMaxReal_subset_smul_ballOpNormReal_add_diag n hB_mem
    obtain ⟨d₂, hD⟩ := mem_realDiagSubspace_iff.mp hD_mem
    have hB_eq : B = ((n : ℝ) / 2) • C.toMatrix + diagonal d₂ := by
      have h1 := congrArg Matrix.SymmFrobenius.toMatrix hsum
      simpa only [map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hD] using h1.symm
    refine ⟨A.diag + M • d₂, ?_⟩
    have hdiff : A - diagonal (A.diag + M • d₂) = (M * ((n : ℝ) / 2)) • C.toMatrix := by
      have hA_split : A = M • B + diagonal A.diag := by
        dsimp only [B]
        rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
        exact eq_zeroDiag_add_diagonal A
      ext i j
      by_cases hij : i = j
      · subst hij
        have hBii0 : B i i = 0 := by simp [B]
        have h1 := congrFun (congrFun hB_eq i) i
        have h2 := congrFun (congrFun hA_split i) i
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at h1 h2
        rw [hBii0] at h1 h2
        simp only [Matrix.sub_apply, diagonal_apply_eq, Pi.add_apply, Pi.smul_apply,
          Matrix.smul_apply, smul_eq_mul, diag_apply]
        nlinarith
      · have h1 := congrFun (congrFun hB_eq i) j
        have h2 := congrFun (congrFun hA_split i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hij, add_zero,
          smul_eq_mul] at h1 h2
        simp only [Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero, Matrix.smul_apply,
          smul_eq_mul]
        rw [h2, h1]; ring
    rw [hdiff, opNorm_smul_real, abs_of_nonneg (by positivity)]
    have hC_op : ‖C.toMatrix‖ ≤ 1 := mem_ballOpNormReal_iff.mp hC
    calc M * ((n : ℝ) / 2) * ‖C.toMatrix‖
        ≤ M * ((n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hC_op (by positivity)
      _ = ((n : ℝ) / 2) * M := by ring

/-- For every `n × n` real symmetric matrix `A`, the infimum spectral-norm distance to the real
diagonal subspace is at most `(n / 2) * offDiagMaxNorm A`. -/
theorem sInf_opNorm_sub_diagonal_le_half_card_mul_offDiagMaxNorm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} ≤
      ((n : ℝ) / 2) * offDiagMaxNorm A := by
  obtain ⟨d, hd⟩ := exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm hA
  have hbdd : BddBelow {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal d‖} :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hbdd ⟨d, rfl⟩).trans hd

/-- For $1 < n$, the all-ones matrix $J_n$ has minimum spectral-norm distance $n / 2$ to the
real diagonal subspace, attained at $\frac{n}{2} I_n$. -/
theorem isLeast_opNorm_allOnes_sub_diagonal {n : ℕ} (hn : 1 < n) :
    IsLeast {t : ℝ | ∃ d : Fin n → ℝ, t = ‖Matrix.of (1 : Fin n → Fin n → ℝ) - diagonal d‖}
      ((n : ℝ) / 2) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
  have hJs : J.IsSymm := by ext i j; rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨⟨fun _ ↦ (n : ℝ) / 2, ?_⟩, ?_⟩
  · let P : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • J
    let U : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • P - 1
    have hJJ : J * J = (n : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
    have hPP : P * P = P := by
      dsimp only [P]
      rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
      congr 1; field_simp [hn_pos.ne']
    have hUsymm : U.IsSymm := by
      ext i j; simp [U, P, J, Matrix.one_apply, eq_comm]
    have hUU : Uᵀ * U = 1 := by
      rw [hUsymm.eq]
      dsimp only [U]
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hPP, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij] <;> ring
    have hU_mem : U ∈ unitaryGroup (Fin n) ℝ := by
      rw [mem_unitaryGroup_iff']
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hUU
    have hU_norm : ‖U‖ = 1 := by
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact CStarRing.norm_coe_unitary ⟨U, hU_mem⟩
    have hdiff : J - diagonal (fun _ ↦ (n : ℝ) / 2) = ((n : ℝ) / 2) • U := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, J, of_apply, diagonal_apply_eq, Matrix.smul_apply, U, P,
          Matrix.one_apply_eq, smul_eq_mul]
        field_simp [hn_pos.ne']
      · simp only [Matrix.sub_apply, J, of_apply, diagonal_apply_ne _ hij, sub_zero,
          Matrix.smul_apply, U, P, Matrix.one_apply_ne hij, smul_eq_mul]
        field_simp [hn_pos.ne']
    rw [hdiff, opNorm_smul_real, abs_of_nonneg (by positivity), hU_norm, mul_one]
  · rintro _ ⟨d, rfl⟩
    let B : Matrix (Fin n) (Fin n) ℝ := J - 1
    have hBdiag : B.diag = 0 := by ext i; simp [B, J]
    have htr_diag : (B * diagonal d).trace = 0 := by
      simp only [trace, diag_apply, mul_diagonal]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hBii : B i i = 0 := congr_fun hBdiag i
      simp [hBii]
    have htr_J : (B * J).trace = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [trace]
      have hrow (i : Fin n) : (B * J).diag i = (n : ℝ) - 1 := by
        simp only [diag_apply, Matrix.mul_apply, B, J, Matrix.sub_apply, of_apply,
          Matrix.one_apply, Pi.one_apply, mul_one]
        rw [Finset.sum_sub_distrib]; simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htr_eq : ((J - diagonal d)ᵀ * B).trace = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Matrix.transpose_sub, diagonal_transpose, hJs.eq, sub_mul, trace_sub,
        trace_mul_comm J B, htr_J, trace_mul_comm (diagonal d) B, htr_diag, sub_zero]
    have hle := abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm (J - diagonal d) B
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [htr_eq, ← schattenNorm_one_eq_nuclearNorm, schattenNorm_one_allOnes_sub_one hn.le,
      abs_of_nonneg (by nlinarith)] at hle
    nlinarith

/-- For $1 < n$, the constant $n / 2$ is the least constant $c$ such that every real symmetric
matrix $A \in \mathcal{S}_n$ lies within spectral distance $c \max_{i \neq j} |a_{ij}|$ of
$\mathcal{D}_n$. -/
theorem isLeast_const_isSymm_opNorm_sub_diagonal {n : ℕ} (hn : 1 < n) :
    IsLeast
      {c : ℝ | ∀ A : Matrix (Fin n) (Fin n) ℝ,
        A.IsSymm → ∃ d : Fin n → ℝ, ‖A - diagonal d‖ ≤ c * offDiagMaxNorm A}
      ((n : ℝ) / 2) := by
  refine ⟨fun _ hA ↦ exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm hA, ?_⟩
  intro c hc
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of 1
  have hJs : J.IsSymm := by ext i j; rfl
  obtain ⟨d, hd⟩ := hc J hJs
  have hoff : offDiagMaxNorm J = 1 := by
    refine le_antisymm ((offDiagMaxNorm_le_iff zero_le_one).mpr fun i j _ ↦ by simp [J]) ?_
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by
      intro h; have hv := congrArg Fin.val h; norm_num at hv
    have hle := norm_le_offDiagMaxNorm_of_ne J h01
    simpa [J] using hle
  rw [hoff, mul_one] at hd
  exact ((isLeast_opNorm_allOnes_sub_diagonal hn).2 ⟨d, rfl⟩).trans hd

/-- For $1 \le m$, any real symmetric $2m \times 2m$ matrix $A$ with off-diagonal entries bounded
in absolute value by $1$ and off-diagonal $m \times m$ blocks identically equal to $1$ ($J_m$)
has minimum spectral-norm distance $m$ to the real diagonal subspace. -/
theorem isLeast_opNorm_sub_diagonal_of_offDiagBlocks_eq_one {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hA : A.IsSymm)
    (hoff : ∀ i j : Fin (2 * m), ¬ ((i : ℕ) < m ↔ (j : ℕ) < m) → A i j = 1)
    (hle : ∀ i j : Fin (2 * m), i ≠ j → |A i j| ≤ 1) :
    IsLeast {t : ℝ | ∃ d : Fin (2 * m) → ℝ, t = ‖A - diagonal d‖} (m : ℝ) := by
  have hoff_max : offDiagMaxNorm A = 1 :=
    offDiagMaxNorm_eq_one_of_offDiagBlocks_eq_one hm hoff hle
  obtain ⟨d₀, hd₀⟩ := exists_diagonal_opNorm_sub_le_half_card_mul_offDiagMaxNorm hA
  rw [hoff_max, mul_one, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero] at hd₀
  have hlb : ∀ d : Fin (2 * m) → ℝ, (m : ℝ) ≤ ‖A - diagonal d‖ := fun d ↦
    opNorm_sub_diagonal_ge_of_offDiagBlocks_eq_one hm hA hoff d
  exact ⟨⟨d₀, (le_antisymm hd₀ (hlb d₀)).symm⟩, by rintro _ ⟨d, rfl⟩; exact hlb d⟩

end RealSymmetricBound

/-! ### Hermitian Nearest-Diagonal Bound and Sharpness -/

section HermitianBound

/-- For $1 < n$ and every `n × n` Hermitian matrix `A`, there exists a real diagonal matrix
`diagonal (fun i ↦ (d i : ℂ))` at spectral distance at most
`Real.cot (Real.pi / (2 * n)) * offDiagMaxNorm A` from `A`. -/
theorem exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∃ d : Fin n → ℝ,
      ‖A - diagonal (fun i ↦ (d i : ℂ))‖ ≤
        Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm A := by
  set M : ℝ := offDiagMaxNorm A
  set c : ℝ := Real.cot (Real.pi / (2 * (n : ℝ)))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hθ_lt : Real.pi / (2 * (n : ℝ)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]; rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).le
  rcases eq_or_lt_of_le (offDiagMaxNorm_nonneg A) with hM0 | hMpos
  · obtain ⟨d, hd⟩ := offDiagMaxNorm_eq_zero_iff_exists_diagonal.mp hM0.symm
    refine ⟨fun i ↦ (d i).re, ?_⟩
    have hd_real : diagonal (fun i ↦ ((d i).re : ℂ)) = A := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hconj : starRingEnd ℂ (A i i) = A i i := by
          simpa [conjTranspose_apply] using congrFun (congrFun hA.eq i) i
        have him : (A i i).im = 0 := Complex.conj_eq_iff_im.mp hconj
        have hAii : A i i = d i := by simp [hd]
        simp only [diagonal_apply_eq, ← hAii]
        exact Complex.ext rfl (by simp [him])
      · simp [hd, hij]
    rw [hd_real, sub_self, norm_zero]
    exact mul_nonneg hc_nonneg (offDiagMaxNorm_nonneg A)
  · let B : Matrix (Fin n) (Fin n) ℂ := (M⁻¹ : ℝ) • zeroDiag A
    have hBh : B.IsHermitian := by
      ext i j
      simp only [B, conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, Complex.star_def,
        map_mul, Complex.conj_ofReal]
      congr 1
      simpa [conjTranspose_apply] using congrFun (congrFun (IsHermitian.zeroDiag hA).eq i) j
    have hB_mem : Matrix.HermFrobenius.ofIsHermitian B hBh ∈ ballEntryMaxHermitian n := by
      rw [mem_ballEntryMaxHermitian_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      intro i j
      by_cases hij : i = j
      · subst hij; simp [B]
      · simp only [B, Matrix.smul_apply, Complex.real_smul, zeroDiag_apply_of_ne A hij, norm_mul,
          Complex.norm_real]
        rw [Real.norm_of_nonneg (inv_pos.mpr hMpos).le]
        exact (mul_le_mul_of_nonneg_left (norm_le_offDiagMaxNorm_of_ne A hij)
          (inv_pos.mpr hMpos).le).trans_eq (inv_mul_cancel₀ hMpos.ne')
    obtain ⟨_, ⟨C, hC, rfl⟩, D, hD_mem, hsum⟩ :=
      ballEntryMaxHermitian_subset_smul_ballOpNormHermitian_add_diag hn hB_mem
    obtain ⟨d₂, hD⟩ := mem_hermitianDiagSubspace_iff.mp hD_mem
    have hB_eq : B = c • C.toMatrix + diagonal (fun i ↦ (d₂ i : ℂ)) := by
      have h1 := congrArg Matrix.HermFrobenius.toMatrix hsum
      simpa only [map_add, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian, hD] using h1.symm
    refine ⟨(fun i ↦ (A i i).re) + M • d₂, ?_⟩
    have hdiff : A - diagonal (fun i ↦ ((((fun k ↦ (A k k).re) + M • d₂) i : ℝ) : ℂ)) =
        (M * c) • C.toMatrix := by
      have hA_split : A = (M : ℝ) • B + diagonal A.diag := by
        dsimp only [B]
        rw [smul_smul, mul_inv_cancel₀ hMpos.ne', one_smul]
        exact eq_zeroDiag_add_diagonal A
      ext i j
      by_cases hij : i = j
      · subst hij
        have hconj : starRingEnd ℂ (A i i) = A i i := by
          simpa [conjTranspose_apply] using congrFun (congrFun hA.eq i) i
        have him : (A i i).im = 0 := Complex.conj_eq_iff_im.mp hconj
        have hAii : A i i = ((A i i).re : ℂ) := Complex.ext rfl (by simp [him])
        have hBii0 : B i i = 0 := by simp [B]
        have h1 := congrFun (congrFun hB_eq i) i
        rw [hBii0] at h1
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, Complex.real_smul] at h1
        simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        have hd₂ : (d₂ i : ℂ) = -(↑c * C.toMatrix i i) := eq_neg_of_add_eq_zero_right h1.symm
        calc A i i - ↑((A i i).re + M * d₂ i)
            = ↑(A i i).re - (↑(A i i).re + ↑M * (d₂ i : ℂ)) := by rw [hAii]; push_cast; rfl
          _ = -(↑M * (d₂ i : ℂ)) := by ring
          _ = -(↑M * -(↑c * C.toMatrix i i)) := by rw [hd₂]
          _ = ↑(M * c) * C.toMatrix i i := by push_cast; ring
      · have h1 := congrFun (congrFun hB_eq i) j
        have h2 := congrFun (congrFun hA_split i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hij, add_zero,
          Complex.real_smul] at h1 h2
        simp only [Matrix.sub_apply, diagonal_apply_ne _ hij, sub_zero, Matrix.smul_apply,
          Complex.real_smul]
        rw [h2, h1]; push_cast; ring
    rw [hdiff, opNorm_smul_real, abs_of_nonneg (mul_nonneg hMpos.le hc_nonneg)]
    have hC_op : ‖C.toMatrix‖ ≤ 1 := mem_ballOpNormHermitian_iff.mp hC
    calc M * c * ‖C.toMatrix‖
        ≤ M * c * 1 := mul_le_mul_of_nonneg_left hC_op (mul_nonneg hMpos.le hc_nonneg)
      _ = c * M := by ring

/-- For $1 < n$, the infimum spectral-norm distance to the
real diagonal subspace is at most `Real.cot (Real.pi / (2 * n)) * offDiagMaxNorm A`. -/
theorem sInf_opNorm_sub_diagonal_le_cot_mul_offDiagMaxNorm {n : ℕ} (hn : 1 < n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    sInf {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} ≤
      Real.cot (Real.pi / (2 * (n : ℝ))) * offDiagMaxNorm A := by
  obtain ⟨d, hd⟩ := exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm hn hA
  have hbdd : BddBelow {t : ℝ | ∃ d : Fin n → ℝ, t = ‖A - diagonal (fun i ↦ (d i : ℂ))‖} :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hbdd ⟨d, rfl⟩).trans hd

/-- For $1 < n$, the constant $\cot(\frac{\pi}{2n})$ is the least constant $c$ such that every
Hermitian matrix $A \in \mathcal{H}_n$ lies within spectral distance
$c \max_{i \neq j} |a_{ij}|$ of $\mathcal{D}_n$. -/
theorem isLeast_const_isHermitian_opNorm_sub_diagonal {n : ℕ} (hn : 1 < n) :
    IsLeast
      {c : ℝ | ∀ A : Matrix (Fin n) (Fin n) ℂ,
        A.IsHermitian → ∃ d : Fin n → ℝ,
          ‖A - diagonal (fun i ↦ (d i : ℂ))‖ ≤ c * offDiagMaxNorm A}
      (Real.cot (Real.pi / (2 * (n : ℝ)))) := by
  refine ⟨fun _ hA ↦ exists_diagonal_opNorm_sub_le_cot_mul_offDiagMaxNorm hn hA, ?_⟩
  intro c hc
  obtain ⟨d, hd⟩ := hc (imagSkewSignMatrix n) (isHermitian_imagSkewSignMatrix n)
  rw [offDiagMaxNorm_imagSkewSignMatrix hn, mul_one] at hd
  exact ((isLeast_opNorm_imagSkewSignMatrix_sub_diagonal hn).2 ⟨d, rfl⟩).trans hd

end HermitianBound

end Papers.arxiv_2309_14958
