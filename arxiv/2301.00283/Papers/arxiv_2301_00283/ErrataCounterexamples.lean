module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Papers.arxiv_2301_00283.SzegedySpectrum

/-!
# Concrete Counterexamples to Uncorrected Display Formulas in Section 3

Constructs machine-checked counterexamples on the genuine non-degenerate symmetric birth-and-death
chain `symChainTwo` (`n = 2`, path graph $P_3$ on `Fin 3` with $p^R_0 = 1$, $p^L_2 = 1$, and
$p^L_1 = p^R_1 = 1/2 \in (0, 1)$) disproving the literal unedited display equations and claims in
Section 3 of Yusuke Ide, `arXiv:2301.00283v1`, under standard Lean axioms:

1. **Ambient dimension of the Jacobi eigenbasis (`main.tex` line 315)**:
   - The $n + 1$ orthonormal eigenvectors $\{|v_\ell\rangle\}_{\ell=0}^n$ cannot form an
     orthonormal basis of $\mathbb{C}^n$ (`counterexample_line315_no_orthonormalBasis`,
     instantiated at $n = 2$ as `counterexample_line315_symChainTwo`); the ambient space is
     $\mathbb{C}^{n+1}$.
2. **Spectral decomposition of $U_{\mathrm{DTQW}}(t)$ (`main.tex` lines 241–268, 360–372, 386)**:
   - Omitting the time exponent $t$ on $\mu_0^t, \mu_{\pm\ell}^t, \mu_n^t$ fails already at $t = 2$
     on the initial walk state $|0\rangle \otimes |R\rangle$ (`counterexample_dtqwOp_missing_pow`).
   - Using the subscript $|u_{n-1}\rangle = |\overline{v}_{n-1}\rangle$ written on line 386 instead
     of $|u_n\rangle = |\overline{v}_n\rangle$ fails the $-1$-eigenvector equation for $U = S C$
     (`counterexample_line386_sub_one_not_eigenvector`) and breaks the one-step spectral expansion
     on $|0\rangle \otimes |R\rangle$ (`counterexample_line386_spectral_sum`).
   - On the full $2(n + 1)$-dimensional vertex-coin space, $U_{\mathrm{DTQW}}(t)$ fixes the two
     unused reflecting-boundary basis kets $|0\rangle \otimes |L\rangle$ and
     $|n\rangle \otimes |R\rangle$ whereas all $2n$ active Szegedy projectors annihilate them
     (`counterexample_dtqwOp_zero_ne_arcProj`, `counterexample_dtqwOp_ne_active_sum`). More
     generally, regardless of how $S$ is extended to those two unused directions, no invertible
     operator on $\mathbb{C}^{n+1} \otimes \mathbb{C}^2$ can equal the $2n$-term active spectral
     sum (`counterexample_isUnit_ne_active_sum`).
3. **Simplicity of eigenvalues of $U_{\mathrm{DTQW}}(t)$ (`main.tex` line 401)**:
   - While the one-step walk operator $U = S C$ has simple active eigenvalues,
     $U_{\mathrm{DTQW}}(t)$ does not for general $t$: at $t = 0$, the two nonzero orthogonal active
     eigenvectors $|u_0\rangle$ and $|u_n\rangle$ share eigenvalue $1$
     (`counterexample_line401_dtqwOp_zero_not_simple`).
4. **Projector-weighted expansion of $\bar{p}_D(j)$ (`main.tex` lines 403–450, line 421)**:
   - Writing the single normalization factor $\frac{1}{2(1 - \lambda_\ell^2)}$ on line 421 instead
     of its square $\frac{1}{4(1 - \lambda_\ell^2)^2}$ (`uncorrectedDtqwTimeAvg`) produces weights
     summing to $\frac{3}{2} \neq 1$ (`sum_uncorrectedDtqwTimeAvg_symChainTwo`,
     `counterexample_line421_sum_ne_one`) and disagrees with the true Cesàro limit
     `symChainTwo.dtqwTimeAvg` at every vertex (`symChainTwo_dtqwTimeAvg_zero`,
     `counterexample_line421_timeAvg_zero`, `exists_dtqwTimeAvg_ne_uncorrectedDtqwTimeAvg`).

## Main declarations

- `Papers.arxiv_2301_00283.symChainTwo`: symmetric birth-and-death chain on `Fin 3` (`n = 2`).
- `Papers.arxiv_2301_00283.counterexample_line315_no_orthonormalBasis`,
  `Papers.arxiv_2301_00283.counterexample_line315_symChainTwo`: disproves an $(n + 1)$-element
  orthonormal basis of $\mathbb{C}^n$ (`n = 2` for `symChainTwo`).
- `Papers.arxiv_2301_00283.counterexample_dtqwOp_missing_pow`: disproves the missing `$^t$`
  exponent in the spectral sum of $U_{\mathrm{DTQW}}(t)$ at $t = 2$.
- `Papers.arxiv_2301_00283.counterexample_line386_sub_one_not_eigenvector`,
  `Papers.arxiv_2301_00283.counterexample_line386_spectral_sum`: disproves the
  $|\overline{v}_{n-1}\rangle$ subscript typo for the $\mu_n = -1$ eigenstate.
- `Papers.arxiv_2301_00283.counterexample_dtqwOp_zero_ne_arcProj`,
  `Papers.arxiv_2301_00283.counterexample_dtqwOp_ne_active_sum`,
  `Papers.arxiv_2301_00283.counterexample_isUnit_ne_active_sum`: witnesses the boundary subspace
  difference between full invertible operators on $\mathbb{C}^{n+1} \otimes \mathbb{C}^2$ and the
  $2n$-term active-arc spectral sum.
- `Papers.arxiv_2301_00283.counterexample_line401_dtqwOp_zero_not_simple`: witnesses eigenvalue
  degeneracy of $U_{\mathrm{DTQW}}(0)$ on the orthogonal active eigenstates $|u_0\rangle$ and
  $|u_n\rangle$.
- `Papers.arxiv_2301_00283.uncorrectedDtqwTimeAvg`,
  `Papers.arxiv_2301_00283.sum_uncorrectedDtqwTimeAvg_symChainTwo`,
  `Papers.arxiv_2301_00283.counterexample_line421_sum_ne_one`,
  `Papers.arxiv_2301_00283.symChainTwo_dtqwTimeAvg_zero`,
  `Papers.arxiv_2301_00283.counterexample_line421_timeAvg_zero`,
  `Papers.arxiv_2301_00283.exists_dtqwTimeAvg_ne_uncorrectedDtqwTimeAvg`: disproves the
  unsquared normalization factor in the intermediate $\bar{p}_D(j)$ formula.

## Source correspondence

- `main.tex`: Section 3 (, lines 241–450).
-/

public section

namespace Papers.arxiv_2301_00283

open BirthDeathChain Filter Matrix
open scoped Topology

/-- Concrete non-degenerate symmetric birth-and-death chain on the three-vertex path graph `Fin 3`
(`n = 2`), with reflecting walls `p^R_0 = 1`, `p^L_2 = 1` and uniform interior transition
probabilities `p^L_1 = p^R_1 = 1 / 2`. -/
noncomputable abbrev symChainTwo : BirthDeathChain 2 :=
  biasedChain 2 (by decide) (1 / 2) (by norm_num) (by norm_num)

section SymChainTwoSpectrum

/-- Ground-state Jacobi eigenvalue `λ_0 = 1` of `symChainTwo`. -/
theorem symChainTwo_jacobiEig_zero : symChainTwo.jacobiEig 0 = 1 :=
  symChainTwo.jacobiEig_zero

/-- Interior Jacobi eigenvalue `λ_1 = 0` of `symChainTwo`. -/
theorem symChainTwo_jacobiEig_one : symChainTwo.jacobiEig 1 = 0 := by
  have hrev : Fin.rev (1 : Fin 3) = 1 := by decide
  have h := symChainTwo.jacobiEig_rev 1
  rw [hrev] at h
  linarith

/-- Smallest Jacobi eigenvalue `λ_2 = -1` of `symChainTwo`. -/
theorem symChainTwo_jacobiEig_two : symChainTwo.jacobiEig 2 = -1 := by
  change symChainTwo.jacobiEig (Fin.last 2) = -1
  exact symChainTwo.jacobiEig_last

private theorem symChainTwo_pL_one : symChainTwo.pL 1 = 1 / 2 := by
  rw [biasedChain_pL_interior 2 (by decide) (1 / 2) (by norm_num) (by norm_num)
    (j := (1 : Fin 3)) (by decide) (by decide)]
  norm_num

private theorem symChainTwo_pR_one : symChainTwo.pR 1 = 1 / 2 :=
  biasedChain_pR_interior 2 (by decide) (1 / 2) (by norm_num) (by norm_num)
    (j := (1 : Fin 3)) (by decide) (by decide)

private theorem symChainTwo_piWeight_one : symChainTwo.piWeight 1 = 2 := by
  have h := symChainTwo.piWeight_succ (0 : Fin 2)
  change symChainTwo.piWeight 1 =
    symChainTwo.piWeight 0 * symChainTwo.pR 0 / symChainTwo.pL 1 at h
  rw [h, symChainTwo.piWeight_zero, symChainTwo.right_zero, symChainTwo_pL_one]
  norm_num

private theorem symChainTwo_piWeight_two : symChainTwo.piWeight 2 = 1 := by
  have h := symChainTwo.piWeight_succ (1 : Fin 2)
  change symChainTwo.piWeight 2 =
    symChainTwo.piWeight 1 * symChainTwo.pR 1 / symChainTwo.pL (Fin.last 2) at h
  rw [h, symChainTwo_piWeight_one, symChainTwo_pR_one, symChainTwo.left_last]
  norm_num

private theorem symChainTwo_piConst : symChainTwo.piConst = 4 := by
  rw [symChainTwo.piConst_def, Fin.sum_univ_three, symChainTwo.piWeight_zero,
    symChainTwo_piWeight_one, symChainTwo_piWeight_two]
  norm_num

/-- Stationary probability `π(0) = 1 / 4` of `symChainTwo`. -/
theorem symChainTwo_pi_zero : symChainTwo.pi 0 = 1 / 4 := by
  rw [symChainTwo.pi_apply, symChainTwo.piWeight_zero, symChainTwo_piConst]

/-- Stationary probability `π(1) = 1 / 2` of `symChainTwo`. -/
theorem symChainTwo_pi_one : symChainTwo.pi 1 = 1 / 2 := by
  rw [symChainTwo.pi_apply, symChainTwo_piWeight_one, symChainTwo_piConst]
  norm_num

/-- Stationary probability `π(2) = 1 / 4` of `symChainTwo`. -/
theorem symChainTwo_pi_two : symChainTwo.pi 2 = 1 / 4 := by
  rw [symChainTwo.pi_apply, symChainTwo_piWeight_two, symChainTwo_piConst]

/-- Squared ground-state Jacobi eigenvector entry `v_0(0)^2 = 1 / 4` on `symChainTwo`. -/
theorem symChainTwo_jacobiEigVec_zero_zero_sq : symChainTwo.jacobiEigVec 0 0 ^ 2 = 1 / 4 := by
  rw [symChainTwo.jacobiEigVec_zero_sq_eq_pi, symChainTwo_pi_zero]

/-- Squared anti-ferromagnetic Jacobi eigenvector entry `v_2(0)^2 = 1 / 4` on `symChainTwo`. -/
theorem symChainTwo_jacobiEigVec_two_zero_sq : symChainTwo.jacobiEigVec 2 0 ^ 2 = 1 / 4 := by
  change symChainTwo.jacobiEigVec (Fin.last 2) 0 ^ 2 = 1 / 4
  rw [symChainTwo.jacobiEigVec_last_sq_eq_pi, symChainTwo_pi_zero]

/-- Squared interior Jacobi eigenvector entry `v_1(0)^2 = 1 / 2` on `symChainTwo`. -/
theorem symChainTwo_jacobiEigVec_one_zero_sq : symChainTwo.jacobiEigVec 1 0 ^ 2 = 1 / 2 := by
  have hsum := symChainTwo.sum_jacobiEigVec_mul 0 0
  rw [Fin.sum_univ_three] at hsum
  simp only [↓reduceIte, ← sq] at hsum
  linarith [symChainTwo_jacobiEigVec_zero_zero_sq, symChainTwo_jacobiEigVec_two_zero_sq]

end SymChainTwoSpectrum

section WalkCycle

private def symCyclePos : ℕ → Fin 3 × CoinDir
  | 0 => (0, .R)
  | 1 => (1, .L)
  | 2 => (2, .L)
  | _ => (1, .R)

private theorem symChainTwo_dtqwStep_single_zero_R :
    symChainTwo.dtqwStep *ᵥ Pi.single (0, CoinDir.R) 1 = Pi.single (1, CoinDir.L) 1 := by
  have hc : symChainTwo.coinOp *ᵥ
      (Pi.single (0, CoinDir.R) 1 : Fin 3 × CoinDir → ℂ) = Pi.single (0, CoinDir.R) 1 := by
    ext ⟨j, d⟩
    rw [symChainTwo.coinOp_mulVec_apply]
    by_cases hj : j = 0
    · subst hj; simp [symChainTwo.localCoin_zero]
    · have h0 : (fun e ↦ (Pi.single (0, CoinDir.R) 1 : Fin 3 × CoinDir → ℂ) (j, e)) = 0 := by
        ext e; simp [hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [hj]
  rw [symChainTwo.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single,
    shiftPerm_right_of_lt 2 (by decide)]
  rfl

private theorem vecMulVec_mulVec_apply {ι : Type*} [Fintype ι]
    (u v w : ι → ℂ) (i : ι) :
    (Matrix.vecMulVec u v *ᵥ w) i = u i * (v ⬝ᵥ w) := by
  simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem symChainTwo_localCoin_one_mulVec_L :
    symChainTwo.localCoin 1 *ᵥ (Pi.single CoinDir.L 1 : CoinDir → ℂ) =
      Pi.single CoinDir.R 1 := by
  rw [symChainTwo.localCoin_interior (j := 1) (by decide) (by decide),
    sub_mulVec, smul_mulVec, one_mulVec]
  have hdot : star (symChainTwo.phiVec 1) ⬝ᵥ (Pi.single CoinDir.L 1 : CoinDir → ℂ) =
      (Real.sqrt (1 / 2) : ℂ) := by
    rw [dotProduct_single, mul_one, Pi.star_apply, symChainTwo.phiVec_left, symChainTwo_pL_one,
      Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext d
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply, hdot]
  cases d
  · rw [symChainTwo.phiVec_left, symChainTwo_pL_one, hsq]; simp
  · rw [symChainTwo.phiVec_right, symChainTwo_pR_one, hsq]; simp

private theorem symChainTwo_dtqwStep_single_one_L :
    symChainTwo.dtqwStep *ᵥ Pi.single (1, CoinDir.L) 1 = Pi.single (2, CoinDir.L) 1 := by
  have hc : symChainTwo.coinOp *ᵥ
      (Pi.single (1, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) = Pi.single (1, CoinDir.R) 1 := by
    ext ⟨j, d⟩
    rw [symChainTwo.coinOp_mulVec_apply]
    by_cases hj : j = 1
    · subst hj
      have hslice : (fun e ↦ (Pi.single (1, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) (1, e)) =
          Pi.single CoinDir.L 1 := by
        ext e; cases e <;> simp
      rw [hslice, symChainTwo_localCoin_one_mulVec_L]
      cases d <;> simp
    · have h0 : (fun e ↦ (Pi.single (1, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) (j, e)) = 0 := by
        ext e; simp [hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [hj]
  rw [symChainTwo.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single,
    shiftPerm_right_of_lt 2 (by decide)]
  rfl

private theorem symChainTwo_dtqwStep_single_two_L :
    symChainTwo.dtqwStep *ᵥ Pi.single (2, CoinDir.L) 1 = Pi.single (1, CoinDir.R) 1 := by
  have hc : symChainTwo.coinOp *ᵥ
      (Pi.single (2, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) = Pi.single (2, CoinDir.L) 1 := by
    ext ⟨j, d⟩
    rw [symChainTwo.coinOp_mulVec_apply]
    by_cases hj : j = 2
    · subst hj
      have hlast : (2 : Fin 3) = Fin.last 2 := rfl
      rw [hlast, symChainTwo.localCoin_last, one_mulVec]
    · have h0 : (fun e ↦ (Pi.single (2, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) (j, e)) = 0 := by
        ext e; simp [hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [hj]
  rw [symChainTwo.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single,
    shiftPerm_left_of_pos 2 (j := 2) (by decide)]
  rfl

private theorem symChainTwo_localCoin_one_mulVec_R :
    symChainTwo.localCoin 1 *ᵥ (Pi.single CoinDir.R 1 : CoinDir → ℂ) =
      Pi.single CoinDir.L 1 := by
  rw [symChainTwo.localCoin_interior (j := 1) (by decide) (by decide),
    sub_mulVec, smul_mulVec, one_mulVec]
  have hdot : star (symChainTwo.phiVec 1) ⬝ᵥ (Pi.single CoinDir.R 1 : CoinDir → ℂ) =
      (Real.sqrt (1 / 2) : ℂ) := by
    rw [dotProduct_single, mul_one, Pi.star_apply, symChainTwo.phiVec_right, symChainTwo_pR_one,
      Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext d
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_apply, hdot]
  cases d
  · rw [symChainTwo.phiVec_left, symChainTwo_pL_one, hsq]; simp
  · rw [symChainTwo.phiVec_right, symChainTwo_pR_one, hsq]; simp

private theorem symChainTwo_dtqwStep_single_one_R :
    symChainTwo.dtqwStep *ᵥ Pi.single (1, CoinDir.R) 1 = Pi.single (0, CoinDir.R) 1 := by
  have hc : symChainTwo.coinOp *ᵥ
      (Pi.single (1, CoinDir.R) 1 : Fin 3 × CoinDir → ℂ) = Pi.single (1, CoinDir.L) 1 := by
    ext ⟨j, d⟩
    rw [symChainTwo.coinOp_mulVec_apply]
    by_cases hj : j = 1
    · subst hj
      have hslice : (fun e ↦ (Pi.single (1, CoinDir.R) 1 : Fin 3 × CoinDir → ℂ) (1, e)) =
          Pi.single CoinDir.R 1 := by
        ext e; cases e <;> simp
      rw [hslice, symChainTwo_localCoin_one_mulVec_R]
      cases d <;> simp
    · have h0 : (fun e ↦ (Pi.single (1, CoinDir.R) 1 : Fin 3 × CoinDir → ℂ) (j, e)) = 0 := by
        ext e; simp [hj]
      rw [h0, mulVec_zero, Pi.zero_apply]; simp [hj]
  rw [symChainTwo.dtqwStep_def, ← mulVec_mulVec, hc, shiftOp_mulVec_single,
    shiftPerm_left_of_pos 2 (j := 1) (by decide)]
  rfl

private theorem symChainTwo_dtqwOp_mulVec_init_eq_cycle (t : ℕ) :
    symChainTwo.dtqwOp t *ᵥ Pi.single (0, CoinDir.R) 1 =
      Pi.single (symCyclePos (t % 4)) 1 := by
  rw [symChainTwo.dtqwOp_def]
  induction t with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hs : (k + 1) % 4 = 1 := by omega
      rw [h0, hs]; exact symChainTwo_dtqwStep_single_zero_R
    · have hs : (k + 1) % 4 = 2 := by omega
      rw [h1, hs]; exact symChainTwo_dtqwStep_single_one_L
    · have hs : (k + 1) % 4 = 3 := by omega
      rw [h2, hs]; exact symChainTwo_dtqwStep_single_two_L
    · have hs : (k + 1) % 4 = 0 := by omega
      rw [h3, hs]; exact symChainTwo_dtqwStep_single_one_R

end WalkCycle

section AmbientDimensionCounterexamples

/-- An `(n + 1)`-indexed family of vectors cannot form an orthonormal basis of `ℂ^n`: comparing
`Module.finrank ℂ` via `OrthonormalBasis.toBasis` forces `n = n + 1`. -/
theorem counterexample_line315_no_orthonormalBasis (n : ℕ) :
    ¬ Nonempty (OrthonormalBasis (Fin (n + 1)) ℂ (EuclideanSpace ℂ (Fin n))) := by
  rintro ⟨b⟩
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin (n + 1)) :=
    Module.finrank_eq_card_basis b.toBasis
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at hcard
  omega

/-- Concrete instantiation for `symChainTwo` (`n = 2`): the `3` orthonormal Jacobi eigenvectors
cannot form an orthonormal basis of `ℂ^2`. -/
theorem counterexample_line315_symChainTwo :
    ¬ Nonempty (OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 2))) :=
  counterexample_line315_no_orthonormalBasis 2

end AmbientDimensionCounterexamples

section SpectralFormulaCounterexamples

/-- Disproves the time-independent active spectral sum for `U_DTQW(t)` at `t = 2` on the initial
walk state `|0⟩ ⊗ |R⟩` of `symChainTwo`, witnessing that the `t`-th power exponents on the
Szegedy eigenvalues cannot be omitted. -/
theorem counterexample_dtqwOp_missing_pow :
    symChainTwo.dtqwOp 2 *ᵥ Pi.single (0, CoinDir.R) 1 ≠
      (symChainTwo.szegedyEigZero • symChainTwo.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2),
          (symChainTwo.szegedyEigPos ℓ • symChainTwo.szegedyProjPos ℓ +
            symChainTwo.szegedyEigNeg ℓ • symChainTwo.szegedyProjNeg ℓ)) +
        symChainTwo.szegedyEigLast • symChainTwo.szegedyProjLast) *ᵥ
      Pi.single (0, CoinDir.R) 1 := by
  intro heq
  have hrhs : (symChainTwo.szegedyEigZero • symChainTwo.szegedyProjZero +
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2),
        (symChainTwo.szegedyEigPos ℓ • symChainTwo.szegedyProjPos ℓ +
          symChainTwo.szegedyEigNeg ℓ • symChainTwo.szegedyProjNeg ℓ)) +
      symChainTwo.szegedyEigLast • symChainTwo.szegedyProjLast) *ᵥ
      Pi.single (0, CoinDir.R) 1 =
      symChainTwo.dtqwOp 1 *ᵥ Pi.single (0, CoinDir.R) 1 := by
    rw [symChainTwo.dtqwOp_mulVec_init 1, symChainTwo.szegedyEigZero_eq_one, one_smul,
      symChainTwo.szegedyEigLast_eq_neg_one]
    simp only [pow_one]
  rw [hrhs, symChainTwo_dtqwOp_mulVec_init_eq_cycle 2,
    symChainTwo_dtqwOp_mulVec_init_eq_cycle 1] at heq
  have hval := congr_fun heq (1, CoinDir.L)
  simp [symCyclePos] at hval

/-- On `symChainTwo` (`n = 2`), the lifted interior eigenvector `|v̄_{n-1}⟩ = liftedEigVec 1` is
not a `-1`-eigenvector of `dtqwStep`, disproving the `n - 1` subscript in place of `n`. -/
theorem counterexample_line386_sub_one_not_eigenvector :
    symChainTwo.dtqwStep *ᵥ symChainTwo.liftedEigVec 1 ≠
      (-1 : ℂ) • symChainTwo.liftedEigVec 1 := by
  intro heq
  have hval := congr_fun heq (0, CoinDir.R)
  rw [symChainTwo.dtqwStep_mulVec_liftedEigVec,
    symChainTwo.shiftOp_mulVec_liftedEigVec_zero_right, symChainTwo_jacobiEig_one,
    Complex.ofReal_zero, zero_mul, Pi.smul_apply, smul_eq_mul,
    symChainTwo.liftedEigVec_zero_right] at hval
  have hv0 : (symChainTwo.jacobiEigVec 1 0 : ℂ) = 0 := by linear_combination hval
  have hv0_real : symChainTwo.jacobiEigVec 1 0 = 0 := Complex.ofReal_eq_zero.mp hv0
  have hsq := symChainTwo_jacobiEigVec_one_zero_sq
  rw [hv0_real] at hsq
  norm_num at hsq

/-- Replacing the `-1`-eigenprojector `|u_n⟩⟨u_n|` by `|v̄_{n-1}⟩⟨v̄_{n-1}|` (`ℓ = 1` for `n = 2`)
breaks the one-step spectral identity on the initial state `|0⟩ ⊗ |R⟩`. -/
theorem counterexample_line386_spectral_sum :
    symChainTwo.dtqwOp 1 *ᵥ Pi.single (0, CoinDir.R) 1 ≠
      (symChainTwo.szegedyEigZero • symChainTwo.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2),
          (symChainTwo.szegedyEigPos ℓ • symChainTwo.szegedyProjPos ℓ +
            symChainTwo.szegedyEigNeg ℓ • symChainTwo.szegedyProjNeg ℓ)) +
        symChainTwo.szegedyEigLast •
          Matrix.vecMulVec (symChainTwo.liftedEigVec 1)
            (star (symChainTwo.liftedEigVec 1))) *ᵥ
      Pi.single (0, CoinDir.R) 1 := by
  intro heq
  have htrue := symChainTwo.dtqwOp_mulVec_init 1
  simp only [pow_one] at htrue
  rw [htrue, symChainTwo.szegedyEigZero_eq_one, one_smul,
    symChainTwo.szegedyEigLast_eq_neg_one] at heq
  have hval := congr_fun heq (0, CoinDir.R)
  simp only [add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul] at hval
  have htail :
      ((-1 : ℂ) * (symChainTwo.szegedyProjLast *ᵥ Pi.single (0, CoinDir.R) 1) (0, CoinDir.R)) =
      (-1 : ℂ) * ((Matrix.vecMulVec (symChainTwo.liftedEigVec 1)
        (star (symChainTwo.liftedEigVec 1)) *ᵥ Pi.single (0, CoinDir.R) 1) (0, CoinDir.R)) := by
    linear_combination hval
  have heval : ∀ ℓ : Fin 3,
      (Matrix.vecMulVec (symChainTwo.liftedEigVec ℓ) (star (symChainTwo.liftedEigVec ℓ)) *ᵥ
        Pi.single (0, CoinDir.R) 1) (0, CoinDir.R) =
        ((symChainTwo.jacobiEigVec ℓ 0 ^ 2 : ℝ) : ℂ) := fun ℓ ↦ by
    rw [vecMulVec_mulVec_apply, dotProduct_single, mul_one, Pi.star_apply,
      symChainTwo.liftedEigVec_zero_right, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [symChainTwo.szegedyProjLast_def, symChainTwo.szegedyEigVecLast_def] at htail
  change (-1 : ℂ) * (Matrix.vecMulVec (symChainTwo.liftedEigVec 2)
      (star (symChainTwo.liftedEigVec 2)) *ᵥ Pi.single (0, CoinDir.R) 1) (0, CoinDir.R) = _
    at htail
  rw [heval 2, heval 1, symChainTwo_jacobiEigVec_two_zero_sq,
    symChainTwo_jacobiEigVec_one_zero_sq] at htail
  norm_num at htail

private theorem symChainTwo_arcProj_mulVec_single_zero_left :
    symChainTwo.arcProj *ᵥ (Pi.single (0, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) = 0 := by
  ext p
  rw [symChainTwo.arcProj_def, sub_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply,
    vecMulVec_mulVec_apply, vecMulVec_mulVec_apply, dotProduct_single, dotProduct_single,
    mul_one, mul_one]
  simp

/-- On the full `2(n + 1) × 2(n + 1)` coin-vertex space of `symChainTwo`, `dtqwOp t` differs for
every `t` from the `2n`-term active spectral sum because the unused boundary ket `|0⟩ ⊗ |L⟩` is
fixed with eigenvalue `1` while all active projectors vanish on it. -/
theorem counterexample_dtqwOp_ne_active_sum (t : ℕ) :
    symChainTwo.dtqwOp t ≠
      symChainTwo.szegedyEigZero ^ t • symChainTwo.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2),
          (symChainTwo.szegedyEigPos ℓ ^ t • symChainTwo.szegedyProjPos ℓ +
            symChainTwo.szegedyEigNeg ℓ ^ t • symChainTwo.szegedyProjNeg ℓ)) +
        symChainTwo.szegedyEigLast ^ t • symChainTwo.szegedyProjLast := by
  have h1 : symChainTwo.dtqwOp t *ᵥ
      (Pi.single (0, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ) = Pi.single (0, CoinDir.L) 1 := by
    rw [symChainTwo.dtqwOp_def]
    induction t with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, symChainTwo.dtqwStep_mulVec_single_zero_left]
  rw [← symChainTwo.dtqwOp_mul_arcProj t]
  intro heq
  have hcol := congrArg (fun M ↦ M *ᵥ (Pi.single (0, CoinDir.L) 1 : Fin 3 × CoinDir → ℂ)) heq
  rw [h1, ← mulVec_mulVec, symChainTwo_arcProj_mulVec_single_zero_left, mulVec_zero] at hcol
  have h0 := congr_fun hcol (0, CoinDir.L)
  simp at h0

/-- At `t = 0`, `symChainTwo.dtqwOp 0` is the full `6 × 6` identity matrix and therefore differs
from its restriction `symChainTwo.dtqwOp 0 * symChainTwo.arcProj` to the `4`-dimensional active
arc subspace. -/
theorem counterexample_dtqwOp_zero_ne_arcProj :
    symChainTwo.dtqwOp 0 ≠ symChainTwo.dtqwOp 0 * symChainTwo.arcProj := by
  rw [symChainTwo.dtqwOp_mul_arcProj 0]
  exact counterexample_dtqwOp_ne_active_sum 0

/-- Extension-independent rank obstruction on `symChainTwo`: regardless of how the shift operator
is extended to the two unused boundary directions `(0, L)` and `(n, R)`, no invertible (in
particular, unitary) operator `M` on `ℂ³ ⊗ ℂ²` can equal the `2n`-term active spectral sum,
because the active sum annihilates `|0⟩ ⊗ |L⟩`. -/
theorem counterexample_isUnit_ne_active_sum
    (M : Matrix (Fin 3 × CoinDir) (Fin 3 × CoinDir) ℂ) (hM : IsUnit M) (t : ℕ) :
    M ≠
      symChainTwo.szegedyEigZero ^ t • symChainTwo.szegedyProjZero +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2),
          (symChainTwo.szegedyEigPos ℓ ^ t • symChainTwo.szegedyProjPos ℓ +
            symChainTwo.szegedyEigNeg ℓ ^ t • symChainTwo.szegedyProjNeg ℓ)) +
        symChainTwo.szegedyEigLast ^ t • symChainTwo.szegedyProjLast := by
  rw [← symChainTwo.dtqwOp_mul_arcProj t]
  rcases hM with ⟨u, rfl⟩
  intro heq
  let v : Fin 3 × CoinDir → ℂ := Pi.single (0, CoinDir.L) 1
  have hzero : (u : Matrix (Fin 3 × CoinDir) (Fin 3 × CoinDir) ℂ) *ᵥ v = 0 := by
    rw [heq, ← mulVec_mulVec, symChainTwo_arcProj_mulVec_single_zero_left, mulVec_zero]
  have hv : v = 0 := by
    calc v = (1 : Matrix (Fin 3 × CoinDir) (Fin 3 × CoinDir) ℂ) *ᵥ v := (one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix (Fin 3 × CoinDir) (Fin 3 × CoinDir) ℂ) * ↑u) *ᵥ v := by
          rw [Units.inv_mul]
      _ = (↑u⁻¹ : Matrix (Fin 3 × CoinDir) (Fin 3 × CoinDir) ℂ) *ᵥ ((u : Matrix _ _ ℂ) *ᵥ v) :=
          (mulVec_mulVec v _ _).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  have h0 := congr_fun hv (0, CoinDir.L)
  simp [v] at h0

/-- At `t = 0`, `symChainTwo.dtqwOp 0` has non-simple eigenvalue `1` already on the active arc
subspace: the two nonzero orthogonal active eigenvectors `|u_0⟩` and `|u_n⟩` both satisfy
`dtqwOp 0 *ᵥ u = 1 • u`. -/
theorem counterexample_line401_dtqwOp_zero_not_simple :
    symChainTwo.dtqwOp 0 *ᵥ symChainTwo.szegedyEigVecZero =
      (1 : ℂ) • symChainTwo.szegedyEigVecZero ∧
    symChainTwo.dtqwOp 0 *ᵥ symChainTwo.szegedyEigVecLast =
      (1 : ℂ) • symChainTwo.szegedyEigVecLast ∧
    symChainTwo.szegedyEigVecZero ≠ 0 ∧
    symChainTwo.szegedyEigVecLast ≠ 0 ∧
    star symChainTwo.szegedyEigVecZero ⬝ᵥ symChainTwo.szegedyEigVecLast = 0 := by
  refine ⟨?_, ?_, ?_, ?_, symChainTwo.szegedyEigVecZero_dotProduct_szegedyEigVecLast⟩
  · rw [symChainTwo.dtqwOp_mulVec_szegedyEigVecZero 0, one_smul]
  · rw [symChainTwo.dtqwOp_mulVec_szegedyEigVecLast 0, pow_zero]
  · intro h
    have h1 := symChainTwo.szegedyEigVecZero_dotProduct_self
    rw [h, dotProduct_zero] at h1
    exact zero_ne_one h1
  · intro h
    have h1 := symChainTwo.szegedyEigVecLast_dotProduct_self
    rw [h, dotProduct_zero] at h1
    exact zero_ne_one h1

end SpectralFormulaCounterexamples

section UncorrectedTimeAvgCounterexamples

/-- Literal unedited intermediate projector sum for the DTQW time-averaged distribution, written
with the single factor `1 / (2 (1 - λ_ℓ^2))` rather than its square `1 / (4 (1 - λ_ℓ^2)^2)` on the
interior unnormalized eigenvectors `|u_{±ℓ}⟩` (whose squared norm is `2 (1 - λ_ℓ^2)`). -/
noncomputable def uncorrectedDtqwTimeAvg {n : ℕ} (B : BirthDeathChain n)
    (j : Fin (n + 1)) : ℝ :=
  (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
      ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
    (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
      (1 / (2 * (1 - B.jacobiEig ℓ ^ 2))) *
        ((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2 +
          (‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2)) +
    (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
      ‖B.szegedyEigVecLast (0, .R)‖ ^ 2

/-- Unapplied definitional formula for `uncorrectedDtqwTimeAvg`. -/
theorem uncorrectedDtqwTimeAvg_def {n : ℕ} (B : BirthDeathChain n) :
    uncorrectedDtqwTimeAvg B = fun j ↦
      (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (2 * (1 - B.jacobiEig ℓ ^ 2))) *
            ((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2 +
              (‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2)) +
        (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecLast (0, .R)‖ ^ 2 := by
  funext j
  rw [uncorrectedDtqwTimeAvg]

/-- Pointwise evaluation of `uncorrectedDtqwTimeAvg`. -/
@[simp]
theorem uncorrectedDtqwTimeAvg_apply {n : ℕ} (B : BirthDeathChain n) (j : Fin (n + 1)) :
    uncorrectedDtqwTimeAvg B j =
      (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (2 * (1 - B.jacobiEig ℓ ^ 2))) *
            ((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2 +
              (‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2)) +
        (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecLast (0, .R)‖ ^ 2 := by
  rw [uncorrectedDtqwTimeAvg]

private theorem norm_liftedEigVec_sq_sum {n : ℕ} (B : BirthDeathChain n)
    (ℓ j : Fin (n + 1)) :
    ‖B.liftedEigVec ℓ (j, .L)‖ ^ 2 + ‖B.liftedEigVec ℓ (j, .R)‖ ^ 2 =
      B.jacobiEigVec ℓ j ^ 2 := by
  simp only [B.liftedEigVec_apply, B.phiVec_left, B.phiVec_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (B.left_nonneg j),
    Real.sq_sqrt (B.right_nonneg j)]
  rw [← mul_add, B.add_eq_one j, mul_one]

private theorem filter_interior_fin_three :
    Finset.univ.filter (fun ℓ : Fin (2 + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < 2) = {1} := by
  decide

private theorem symChainTwo_shiftOp_liftedEigVec_one_zero_R :
    (shiftOp 2 *ᵥ symChainTwo.liftedEigVec 1) (0, .R) = 0 := by
  rw [symChainTwo.shiftOp_mulVec_liftedEigVec_zero_right, symChainTwo_jacobiEig_one,
    Complex.ofReal_zero, zero_mul]

private theorem symChainTwo_norm_szegedyEigVecPos_one_zero_R_sq :
    ‖symChainTwo.szegedyEigVecPos 1 (0, .R)‖ ^ 2 = 1 / 2 := by
  rw [symChainTwo.szegedyEigVecPos_apply, symChainTwo_shiftOp_liftedEigVec_one_zero_R,
    mul_zero, sub_zero, symChainTwo.liftedEigVec_zero_right, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, symChainTwo_jacobiEigVec_one_zero_sq]

private theorem symChainTwo_norm_szegedyEigVecNeg_one_zero_R_sq :
    ‖symChainTwo.szegedyEigVecNeg 1 (0, .R)‖ ^ 2 = 1 / 2 := by
  rw [symChainTwo.szegedyEigVecNeg_apply, symChainTwo_shiftOp_liftedEigVec_one_zero_R,
    mul_zero, sub_zero, symChainTwo.liftedEigVec_zero_right, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, symChainTwo_jacobiEigVec_one_zero_sq]

/-- Exact value `3 / 8` of `uncorrectedDtqwTimeAvg symChainTwo 0`. -/
theorem uncorrectedDtqwTimeAvg_symChainTwo_zero :
    uncorrectedDtqwTimeAvg symChainTwo 0 = 3 / 8 := by
  rw [uncorrectedDtqwTimeAvg_apply, filter_interior_fin_three, Finset.sum_singleton]
  have hu0 : (‖symChainTwo.szegedyEigVecZero (0, .L)‖ ^ 2 +
      ‖symChainTwo.szegedyEigVecZero (0, .R)‖ ^ 2) *
      ‖symChainTwo.szegedyEigVecZero (0, .R)‖ ^ 2 = 1 / 16 := by
    rw [symChainTwo.szegedyEigVecZero_def, norm_liftedEigVec_sq_sum,
      symChainTwo.liftedEigVec_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      symChainTwo_jacobiEigVec_zero_zero_sq]
    norm_num
  have hu2 : (‖symChainTwo.szegedyEigVecLast (0, .L)‖ ^ 2 +
      ‖symChainTwo.szegedyEigVecLast (0, .R)‖ ^ 2) *
      ‖symChainTwo.szegedyEigVecLast (0, .R)‖ ^ 2 = 1 / 16 := by
    rw [symChainTwo.szegedyEigVecLast_def, norm_liftedEigVec_sq_sum,
      symChainTwo.liftedEigVec_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change symChainTwo.jacobiEigVec 2 0 ^ 2 * symChainTwo.jacobiEigVec 2 0 ^ 2 = 1 / 16
    rw [symChainTwo_jacobiEigVec_two_zero_sq]
    norm_num
  have hpL : ‖symChainTwo.szegedyEigVecPos 1 (0, .L)‖ ^ 2 = 0 := by
    rw [symChainTwo.szegedyEigVecPos_apply, symChainTwo.liftedEigVec_zero_left,
      symChainTwo.shiftOp_mulVec_liftedEigVec_zero_left, mul_zero, sub_zero, norm_zero]
    norm_num
  have hnL : ‖symChainTwo.szegedyEigVecNeg 1 (0, .L)‖ ^ 2 = 0 := by
    rw [symChainTwo.szegedyEigVecNeg_apply, symChainTwo.liftedEigVec_zero_left,
      symChainTwo.shiftOp_mulVec_liftedEigVec_zero_left, mul_zero, sub_zero, norm_zero]
    norm_num
  rw [hu0, hu2, symChainTwo_jacobiEig_one, hpL, hnL,
    symChainTwo_norm_szegedyEigVecPos_one_zero_R_sq,
    symChainTwo_norm_szegedyEigVecNeg_one_zero_R_sq]
  norm_num

private theorem sum_norm_sq_eq_re_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (∑ p : ι, ‖v p‖ ^ 2) = (star v ⬝ᵥ v).re := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Summing `uncorrectedDtqwTimeAvg symChainTwo` over all three vertices gives `3 / 2` instead of
`1`, proving directly that the unsquared prefactor does not yield a probability distribution. -/
theorem sum_uncorrectedDtqwTimeAvg_symChainTwo :
    ∑ j : Fin 3, uncorrectedDtqwTimeAvg symChainTwo j = 3 / 2 := by
  simp only [uncorrectedDtqwTimeAvg_apply, filter_interior_fin_three, Finset.sum_singleton]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum_norm : ∀ u : Fin 3 × CoinDir → ℂ,
      (∑ j : Fin 3, (‖u (j, .L)‖ ^ 2 + ‖u (j, .R)‖ ^ 2)) = (star u ⬝ᵥ u).re := fun u ↦ by
    rw [← sum_norm_sq_eq_re_dotProduct u, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ (sum_coinDir (fun d ↦ ‖u (j, d)‖ ^ 2)).symm
  have hs0 : (∑ j : Fin 3,
      (‖symChainTwo.szegedyEigVecZero (j, .L)‖ ^ 2 +
        ‖symChainTwo.szegedyEigVecZero (j, .R)‖ ^ 2) *
        ‖symChainTwo.szegedyEigVecZero (0, .R)‖ ^ 2) = 1 / 4 := by
    rw [← Finset.sum_mul, hsum_norm, symChainTwo.szegedyEigVecZero_dotProduct_self,
      Complex.one_re, one_mul, symChainTwo.szegedyEigVecZero_def,
      symChainTwo.liftedEigVec_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      symChainTwo_jacobiEigVec_zero_zero_sq]
  have hs2 : (∑ j : Fin 3,
      (‖symChainTwo.szegedyEigVecLast (j, .L)‖ ^ 2 +
        ‖symChainTwo.szegedyEigVecLast (j, .R)‖ ^ 2) *
        ‖symChainTwo.szegedyEigVecLast (0, .R)‖ ^ 2) = 1 / 4 := by
    rw [← Finset.sum_mul, hsum_norm, symChainTwo.szegedyEigVecLast_dotProduct_self,
      Complex.one_re, one_mul, symChainTwo.szegedyEigVecLast_def,
      symChainTwo.liftedEigVec_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact symChainTwo_jacobiEigVec_two_zero_sq
  have hs1 : (∑ j : Fin 3,
      (1 / (2 * (1 - symChainTwo.jacobiEig 1 ^ 2))) *
        ((‖symChainTwo.szegedyEigVecPos 1 (j, .L)‖ ^ 2 +
            ‖symChainTwo.szegedyEigVecPos 1 (j, .R)‖ ^ 2) *
            ‖symChainTwo.szegedyEigVecPos 1 (0, .R)‖ ^ 2 +
          (‖symChainTwo.szegedyEigVecNeg 1 (j, .L)‖ ^ 2 +
              ‖symChainTwo.szegedyEigVecNeg 1 (j, .R)‖ ^ 2) *
            ‖symChainTwo.szegedyEigVecNeg 1 (0, .R)‖ ^ 2)) = 1 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hsum_norm, hsum_norm, symChainTwo.szegedyEigVecPos_dotProduct_self,
      symChainTwo.szegedyEigVecNeg_dotProduct_self, symChainTwo_jacobiEig_one,
      symChainTwo_norm_szegedyEigVecPos_one_zero_R_sq,
      symChainTwo_norm_szegedyEigVecNeg_one_zero_R_sq]
    norm_num
  rw [hs0, hs1, hs2]
  norm_num

/-- `uncorrectedDtqwTimeAvg symChainTwo` fails total-mass normalization (`3 / 2 ≠ 1`). -/
theorem counterexample_line421_sum_ne_one :
    ∑ j : Fin 3, uncorrectedDtqwTimeAvg symChainTwo j ≠ 1 := by
  rw [sum_uncorrectedDtqwTimeAvg_symChainTwo]
  norm_num

private theorem symChainTwo_dtqwProbAt_zero (t : ℕ) :
    symChainTwo.dtqwProbAt t 0 = if t % 4 = 0 then 1 else 0 := by
  have hcol : ∀ p : Fin 3 × CoinDir,
      symChainTwo.dtqwOp t p (0, CoinDir.R) =
        (Pi.single (symCyclePos (t % 4)) (1 : ℂ) : Fin 3 × CoinDir → ℂ) p := fun p ↦ by
    rw [← symChainTwo_dtqwOp_mulVec_init_eq_cycle t, mulVec, dotProduct,
      Finset.sum_eq_single (0, CoinDir.R)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [symChainTwo.dtqwProbAt_def, hcol (0, .L), hcol (0, .R)]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simp [h0, symCyclePos]
  · simp [h1, symCyclePos]
  · simp [h2, symCyclePos]
  · simp [h3, symCyclePos]

private theorem sum_range_mod_four_eq_zero (T : ℕ) :
    (∑ t ∈ Finset.range T, (if t % 4 = 0 then (1 : ℝ) else 0)) =
      (((T + 3) / 4 : ℕ) : ℝ) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k % 4 = 0
    · have hdiv : (k + 1 + 3) / 4 = (k + 3) / 4 + 1 := by omega
      simp [hk, hdiv]
    · have hdiv : (k + 1 + 3) / 4 = (k + 3) / 4 := by omega
      simp [hk, hdiv]

/-- Exact Cesàro time-averaged probability `symChainTwo.dtqwTimeAvg 0 = 1 / 4`. -/
theorem symChainTwo_dtqwTimeAvg_zero : symChainTwo.dtqwTimeAvg 0 = 1 / 4 := by
  rw [symChainTwo.dtqwTimeAvg_def]
  apply Tendsto.limUnder_eq
  have hlow : Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) atTop (𝓝 (1 / 4)) := tendsto_const_nhds
  have hhigh : Tendsto (fun T : ℕ ↦ (1 / 4 : ℝ) + (3 / 4) * (T : ℝ)⁻¹) atTop (𝓝 (1 / 4)) := by
    have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    simp_rw [symChainTwo_dtqwProbAt_zero]
    rw [sum_range_mod_four_eq_zero]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : T ≤ 4 * ((T + 3) / 4) := by omega
    have hreal : (T : ℝ) ≤ 4 * (((T + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc (1 : ℝ) = (T : ℝ)⁻¹ * (T : ℝ) := (inv_mul_cancel₀ hTpos.ne').symm
      _ ≤ (T : ℝ)⁻¹ * (4 * (((T + 3) / 4 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hTpos.le)
      _ = (T : ℝ)⁻¹ * (((T + 3) / 4 : ℕ) : ℝ) * 4 := by ring
  · filter_upwards [eventually_ge_atTop 1] with T hT
    simp_rw [symChainTwo_dtqwProbAt_zero]
    rw [sum_range_mod_four_eq_zero]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnat : 4 * ((T + 3) / 4) ≤ T + 3 := by omega
    have hreal : 4 * (((T + 3) / 4 : ℕ) : ℝ) ≤ (T : ℝ) + 3 := by exact_mod_cast hnat
    have hnn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ * (T : ℝ)⁻¹ := by positivity
    calc (T : ℝ)⁻¹ * (((T + 3) / 4 : ℕ) : ℝ)
        = ((4 : ℝ)⁻¹ * (T : ℝ)⁻¹) * (4 * (((T + 3) / 4 : ℕ) : ℝ)) := by ring
      _ ≤ ((4 : ℝ)⁻¹ * (T : ℝ)⁻¹) * ((T : ℝ) + 3) := mul_le_mul_of_nonneg_left hreal hnn
      _ = 1 / 4 + 3 / 4 * (T : ℝ)⁻¹ := by field_simp [hTpos.ne']

/-- Pointwise discrepancy `1 / 4 ≠ 3 / 8` at vertex `0` between the true DTQW Cesàro time average
`symChainTwo.dtqwTimeAvg 0` and the unsquared formula `uncorrectedDtqwTimeAvg symChainTwo 0`. -/
theorem counterexample_line421_timeAvg_zero :
    symChainTwo.dtqwTimeAvg 0 ≠ uncorrectedDtqwTimeAvg symChainTwo 0 := by
  rw [symChainTwo_dtqwTimeAvg_zero, uncorrectedDtqwTimeAvg_symChainTwo_zero]
  norm_num

/-- Existence of a vertex on `symChainTwo` where the true DTQW Cesàro time average differs from
`uncorrectedDtqwTimeAvg symChainTwo`. -/
theorem exists_dtqwTimeAvg_ne_uncorrectedDtqwTimeAvg :
    ∃ j : Fin 3, symChainTwo.dtqwTimeAvg j ≠ uncorrectedDtqwTimeAvg symChainTwo j :=
  ⟨0, counterexample_line421_timeAvg_zero⟩

end UncorrectedTimeAvgCounterexamples

end Papers.arxiv_2301_00283
