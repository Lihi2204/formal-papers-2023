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

public import Papers.arxiv_2301_00283.ContinuousWalk
public import Papers.arxiv_2301_00283.SzegedySpectrum

/-!
# Szegedy's Walk Time-Averaged Distribution and Cumulative Distribution Relation

Establishes convergence of the Cesàro time-averaged distribution `B.dtqwTimeAvg` of Szegedy's
discrete-time quantum walk on the path graph $P_{n+1}$ (`Fin (n + 1)`), derives its closed-form
expression in terms of the Jacobi eigenvalues `B.jacobiEig` and eigenvectors `B.jacobiEigVec`,
constructs the probability mass function `B.dtqwPMF` and cumulative distribution function
`B.dtqwCDF`, and proves the telescoping relation expressing `B.dtqwCDF k` in terms of `B.ctqwCDF k`
for all $0 \le k < n$, proved under standard Lean axioms from Section 2 and Section 3 of Yusuke Ide,
`arXiv:2301.00283v1`.

## Main declarations

- `Papers.arxiv_2301_00283.BirthDeathChain.tendsto_dtqwTimeAvg_basis`,
  `Papers.arxiv_2301_00283.BirthDeathChain.tendsto_dtqwTimeAvg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwTimeAvg_eq_eigenvector_sum`: Cesàro convergence
  of $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{P}(X_t^D = j \mid X_0^D = 0)$ as $T \to \infty$ using
  simplicity of the active Szegedy eigenvalues.
- `Papers.arxiv_2301_00283.BirthDeathChain.leftNeighborTerm`,
  `Papers.arxiv_2301_00283.BirthDeathChain.rightNeighborTerm`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwTimeAvg_eq_jacobi_sum`: closed-form spectral
  decomposition of $\bar{p}_D(j)$ in terms of Jacobi eigenvalues and eigenvectors.
- `Papers.arxiv_2301_00283.BirthDeathChain.dtqwTimeAvg_nonneg`,
  `Papers.arxiv_2301_00283.BirthDeathChain.sum_dtqwTimeAvg_eq_one`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwPMF`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwCDF`: probability mass function and cumulative
  distribution function $\bar{F}_n^D(x) = \sum_{j \le x} \bar{p}_D(j)$.
- `Papers.arxiv_2301_00283.BirthDeathChain.dtqwCDF_nat_eq_telescoped_jacobi_sum`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwCDF_nat_eq_spectral_sum_add`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwCDF_nat_eq_ctqwCDF_add`: exact telescoping
  cumulative distribution identities relating $\bar{F}_n^D(k)$ and $\bar{F}_n^C(k)$ for
  $0 \le k < n$.

## Source correspondence

- `main.tex`: Section 2 (lines 290–310) and Section 3
  (, lines 401–666).

## Formalization Notes

- Display equation on lines 403–450 of `main.tex` writes the
  normalization factor $\frac{1}{2(1-\lambda_\ell^2)}$ on line 421 instead of its square
  $\frac{1}{4(1-\lambda_\ell^2)^2}$. Because each rank-one spectral projector for
  $1 \le \ell \le n-1$ is $\frac{1}{2(1-\lambda_\ell^2)}\ket{u_{\pm\ell}}\bra{u_{\pm\ell}}$ where
  $\|\ket{u_{\pm\ell}}\|^2 = 2(1-\lambda_\ell^2)$, taking squared moduli produces
  $\frac{1}{4(1-\lambda_\ell^2)^2}$; one factor of $1-\lambda_\ell^2$ then cancels against
  $|\langle u_{\pm\ell} \mid 0, R \rangle|^2 = (1-\lambda_\ell^2)|v_\ell(0)|^2$ to yield the
  author's downstream Jacobi formula on lines 453–504. Formalized with the exact factor
  `1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)` in `tendsto_dtqwTimeAvg` and
  `dtqwTimeAvg_eq_eigenvector_sum`.
-/

public section

namespace Papers.arxiv_2301_00283

namespace BirthDeathChain

open Filter Matrix MeasureTheory
open scoped ENNReal Topology

private theorem sum_fin_zero_interior_last_aux {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → M) :
    ∑ ℓ : Fin (n + 1), g ℓ =
      g 0 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n), g ℓ) +
        g (Fin.last n) := by
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv : (0 : ℕ) = n := congrArg Fin.val h
    omega
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin (n + 1)))]
  have hmem_last : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨h0last.symm, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add ((Finset.univ : Finset (Fin (n + 1))).erase 0) g hmem_last]
  have hfilter : ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase (Fin.last n) =
      Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n) := by
    ext ℓ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
    · have h1' : (ℓ : ℕ) ≠ n := fun h ↦ h1 (Fin.ext h)
      have h2' : (ℓ : ℕ) ≠ 0 := fun h ↦ h2 (Fin.ext h)
      have hlt := ℓ.isLt
      omega
    · rintro rfl; simp at h2
    · rintro rfl; simp at h1
  rw [hfilter, add_assoc]

private theorem one_sub_mul_sum_range_pow (z : ℂ) (T : ℕ) :
    (1 - z) * ∑ t ∈ Finset.range T, z ^ t = 1 - z ^ T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem tendsto_cesaro_re_mul_pow_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (w : ℂ) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (w * z ^ t).re)
      Filter.atTop (𝓝 0) := by
  have hsub : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hgeom_bound : ∀ T : ℕ, ‖∑ t ∈ Finset.range T, z ^ t‖ ≤ 2 / ‖1 - z‖ := fun T ↦ by
    rw [le_div_iff₀' hsub, ← norm_mul, one_sub_mul_sum_range_pow]
    calc ‖1 - z ^ T‖
        ≤ ‖(1 : ℂ)‖ + ‖z ^ T‖ := norm_sub_le 1 (z ^ T)
      _ = 2 := by rw [norm_one, norm_pow, hz, one_pow]; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hinv : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Filter.Tendsto (fun T : ℕ ↦ (‖w‖ * (2 / ‖1 - z‖)) * (T : ℝ)⁻¹)
      Filter.atTop (𝓝 0) := by
    simpa using hinv.const_mul (‖w‖ * (2 / ‖1 - z‖))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum_re : (∑ t ∈ Finset.range T, (w * z ^ t).re) =
      (w * ∑ t ∈ Finset.range T, z ^ t).re := by
    rw [Finset.mul_sum, Complex.re_sum]
  rw [hsum_re, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
  calc (T : ℝ)⁻¹ * |(w * ∑ t ∈ Finset.range T, z ^ t).re|
      ≤ (T : ℝ)⁻¹ * ‖w * ∑ t ∈ Finset.range T, z ^ t‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hTpos.le)
    _ = (T : ℝ)⁻¹ * (‖w‖ * ‖∑ t ∈ Finset.range T, z ^ t‖) := by rw [norm_mul]
    _ ≤ (T : ℝ)⁻¹ * (‖w‖ * (2 / ‖1 - z‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hgeom_bound T) (norm_nonneg w))
          (inv_nonneg.mpr hTpos.le)
    _ = (‖w‖ * (2 / ‖1 - z‖)) * (T : ℝ)⁻¹ := mul_comm _ _

private theorem tendsto_cesaro_const (c : ℝ) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, c)
      Filter.atTop (𝓝 c) := by
  have heq : (fun _ : ℕ ↦ c) =ᶠ[Filter.atTop]
      fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ _t ∈ Finset.range T, c := by
    filter_upwards [Filter.eventually_ge_atTop 1] with T hT
    have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hTne]
  exact tendsto_const_nhds.congr' heq

section CesaroConvergence

variable {n : ℕ} (B : BirthDeathChain n)

private theorem norm_szegedyBasisEig (p : Fin (n + 1) × CoinDir) :
    ‖B.szegedyBasisEig p‖ = 1 := by
  rw [B.szegedyBasisEig_def]
  split_ifs
  · simp
  · cases p.2 <;> simp
  · cases p.2
    · exact B.norm_szegedyEigPos p.1
    · exact B.norm_szegedyEigNeg p.1

private theorem szegedyBasisEig_mul_star_self (p : Fin (n + 1) × CoinDir) :
    B.szegedyBasisEig p * star (B.szegedyBasisEig p) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.conj_mul', B.norm_szegedyBasisEig p]
  simp

private theorem szegedyBasisVec_init_zero_of_zero_left :
    B.szegedyBasisVec (0, .L) (0, .R) = 0 := by
  rw [B.szegedyBasisVec_def]
  simp

private theorem szegedyBasisVec_init_zero_of_last_right :
    B.szegedyBasisVec (Fin.last n, .R) (0, .R) = 0 := by
  have h0last : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦
    B.ne_zero_n (congrArg Fin.val h).symm
  rw [B.szegedyBasisVec_def]
  simp [B.ne_zero_n, h0last]

private theorem dtqwOp_apply_init (t : ℕ) (q : Fin (n + 1) × CoinDir) :
    B.dtqwOp t q (0, .R) =
      ∑ p : Fin (n + 1) × CoinDir,
        (B.szegedyBasisEig p ^ t) *
          (B.szegedyBasisVec p q * star (B.szegedyBasisVec p (0, .R))) := by
  rw [B.dtqwOp_eq_sum_szegedyBasisVec t, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]

private theorem tendsto_cesaro_norm_sq_dtqwOp (q : Fin (n + 1) × CoinDir) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖B.dtqwOp t q (0, .R)‖ ^ 2)
      Filter.atTop
      (𝓝 (∑ p : Fin (n + 1) × CoinDir,
        ‖B.szegedyBasisVec p q‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2)) := by
  let a : Fin (n + 1) × CoinDir → ℂ := fun p ↦
    B.szegedyBasisVec p q * star (B.szegedyBasisVec p (0, .R))
  let w : (Fin (n + 1) × CoinDir) → (Fin (n + 1) × CoinDir) → ℂ := fun p r ↦ a p * star (a r)
  let z : (Fin (n + 1) × CoinDir) → (Fin (n + 1) × CoinDir) → ℂ := fun p r ↦
    B.szegedyBasisEig p * star (B.szegedyBasisEig r)
  have hterm : ∀ t : ℕ, ‖B.dtqwOp t q (0, .R)‖ ^ 2 =
      ∑ p : Fin (n + 1) × CoinDir, ∑ r : Fin (n + 1) × CoinDir, (w p r * z p r ^ t).re := by
    intro t
    have hnorm : ‖B.dtqwOp t q (0, .R)‖ ^ 2 =
        (B.dtqwOp t q (0, .R) * star (B.dtqwOp t q (0, .R))).re := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, B.dtqwOp_apply_init t q, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    simp only [w, z, a, star_mul', star_pow, mul_pow]
    ring
  have hsum_T : ∀ T : ℕ,
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, ‖B.dtqwOp t q (0, .R)‖ ^ 2) =
        ∑ p : Fin (n + 1) × CoinDir, ∑ r : Fin (n + 1) × CoinDir,
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (w p r * z p r ^ t).re := by
    intro T
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range T), Finset.mul_sum]
  simp_rw [hsum_T]
  have hlim_eq :
      (∑ p : Fin (n + 1) × CoinDir,
        ‖B.szegedyBasisVec p q‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2) =
      ∑ p : Fin (n + 1) × CoinDir, ∑ r : Fin (n + 1) × CoinDir,
        if p = r then ‖B.szegedyBasisVec p q‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hlim_eq]
  refine tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun r _ ↦ ?_
  by_cases hpr : p = r
  · subst hpr
    simp only [↓reduceIte]
    have hz1 : z p p = 1 := B.szegedyBasisEig_mul_star_self p
    have hw_re : (w p p).re =
        ‖B.szegedyBasisVec p q‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2 := by
      have h1 : (w p p).re = ‖a p‖ ^ 2 := by
        change (a p * star (a p)).re = ‖a p‖ ^ 2
        rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1]
      change ‖B.szegedyBasisVec p q * star (B.szegedyBasisVec p (0, .R))‖ ^ 2 = _
      rw [norm_mul, norm_star, mul_pow]
    simp_rw [hz1, one_pow, mul_one, hw_re]
    exact tendsto_cesaro_const _
  · simp only [hpr, ↓reduceIte]
    by_cases hp0 : p = (0, .L)
    · subst hp0
      have hw0 : w (0, .L) r = 0 := by
        simp [w, a, B.szegedyBasisVec_init_zero_of_zero_left]
      simp_rw [hw0, zero_mul, Complex.zero_re, Finset.sum_const_zero, mul_zero]
      exact tendsto_const_nhds
    · by_cases hpn : p = (Fin.last n, .R)
      · subst hpn
        have hw0 : w (Fin.last n, .R) r = 0 := by
          simp [w, a, B.szegedyBasisVec_init_zero_of_last_right]
        simp_rw [hw0, zero_mul, Complex.zero_re, Finset.sum_const_zero, mul_zero]
        exact tendsto_const_nhds
      · by_cases hr0 : r = (0, .L)
        · subst hr0
          have hw0 : w p (0, .L) = 0 := by
            simp [w, a, B.szegedyBasisVec_init_zero_of_zero_left]
          simp_rw [hw0, zero_mul, Complex.zero_re, Finset.sum_const_zero, mul_zero]
          exact tendsto_const_nhds
        · by_cases hrn : r = (Fin.last n, .R)
          · subst hrn
            have hw0 : w p (Fin.last n, .R) = 0 := by
              simp [w, a, B.szegedyBasisVec_init_zero_of_last_right]
            simp_rw [hw0, zero_mul, Complex.zero_re, Finset.sum_const_zero, mul_zero]
            exact tendsto_const_nhds
          · have heig_ne : B.szegedyBasisEig p ≠ B.szegedyBasisEig r := fun h ↦
              hpr (B.szegedyBasisEig_injOn_active ⟨hp0, hpn⟩ ⟨hr0, hrn⟩ h)
            have hznorm : ‖z p r‖ = 1 := by
              simp [z, B.norm_szegedyBasisEig]
            have hzne : z p r ≠ 1 := by
              intro hz1
              apply heig_ne
              have hmul := congrArg (· * B.szegedyBasisEig r) hz1
              change B.szegedyBasisEig p * star (B.szegedyBasisEig r) * B.szegedyBasisEig r =
                1 * B.szegedyBasisEig r at hmul
              have hrr : star (B.szegedyBasisEig r) * B.szegedyBasisEig r = 1 := by
                rw [mul_comm, B.szegedyBasisEig_mul_star_self r]
              rw [mul_assoc, hrr, mul_one, one_mul] at hmul
              exact hmul
            exact tendsto_cesaro_re_mul_pow_of_norm_eq_one hznorm hzne (w p r)

/-- Cesàro time average `(1 / T) ∑_{t=0}^{T-1} P(X^D_t = j | X^D_0 = 0)` converges as `T → ∞`
to the diagonal sum over the orthonormal Szegedy eigenbasis `B.szegedyBasisVec`. -/
theorem tendsto_dtqwTimeAvg_basis (j : Fin (n + 1)) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j)
      Filter.atTop
      (𝓝 (∑ p : Fin (n + 1) × CoinDir,
        (‖B.szegedyBasisVec p (j, .L)‖ ^ 2 + ‖B.szegedyBasisVec p (j, .R)‖ ^ 2) *
          ‖B.szegedyBasisVec p (0, .R)‖ ^ 2)) := by
  have hprob : ∀ T : ℕ,
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, B.dtqwProbAt t j) =
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖B.dtqwOp t (j, .L) (0, .R)‖ ^ 2) +
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖B.dtqwOp t (j, .R) (0, .R)‖ ^ 2) := by
    intro T
    simp_rw [B.dtqwProbAt_def _ j]
    rw [Finset.sum_add_distrib, mul_add]
  simp_rw [hprob]
  have hsum :
      (∑ p : Fin (n + 1) × CoinDir,
        (‖B.szegedyBasisVec p (j, .L)‖ ^ 2 + ‖B.szegedyBasisVec p (j, .R)‖ ^ 2) *
          ‖B.szegedyBasisVec p (0, .R)‖ ^ 2) =
      (∑ p : Fin (n + 1) × CoinDir,
        ‖B.szegedyBasisVec p (j, .L)‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2) +
        (∑ p : Fin (n + 1) × CoinDir,
          ‖B.szegedyBasisVec p (j, .R)‖ ^ 2 * ‖B.szegedyBasisVec p (0, .R)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ add_mul _ _ _
  rw [hsum]
  exact (B.tendsto_cesaro_norm_sq_dtqwOp (j, .L)).add (B.tendsto_cesaro_norm_sq_dtqwOp (j, .R))

private theorem basis_sum_eq_eigenvector_sum (j : Fin (n + 1)) :
    (∑ p : Fin (n + 1) × CoinDir,
      (‖B.szegedyBasisVec p (j, .L)‖ ^ 2 + ‖B.szegedyBasisVec p (j, .R)‖ ^ 2) *
        ‖B.szegedyBasisVec p (0, .R)‖ ^ 2) =
      (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)) *
            (((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 +
                ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
              ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2) +
             ((‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 +
                ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
              ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2))) +
        (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecLast (0, .R)‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_coinDir]
  rw [sum_fin_zero_interior_last_aux B.one_le]
  have h0L : B.szegedyBasisVec (0, .L) (0, .R) = 0 := B.szegedyBasisVec_init_zero_of_zero_left
  have h0R : B.szegedyBasisVec (0, .R) = B.szegedyEigVecZero := by
    rw [B.szegedyBasisVec_def]
    simp
  have hnL : B.szegedyBasisVec (Fin.last n, .L) = B.szegedyEigVecLast := by
    rw [B.szegedyBasisVec_def]
    simp [B.ne_zero_n]
  have hnR : B.szegedyBasisVec (Fin.last n, .R) (0, .R) = 0 :=
    B.szegedyBasisVec_init_zero_of_last_right
  have hint :
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        ((‖B.szegedyBasisVec (ℓ, .L) (j, .L)‖ ^ 2 +
            ‖B.szegedyBasisVec (ℓ, .L) (j, .R)‖ ^ 2) *
          ‖B.szegedyBasisVec (ℓ, .L) (0, .R)‖ ^ 2 +
         (‖B.szegedyBasisVec (ℓ, .R) (j, .L)‖ ^ 2 +
            ‖B.szegedyBasisVec (ℓ, .R) (j, .R)‖ ^ 2) *
          ‖B.szegedyBasisVec (ℓ, .R) (0, .R)‖ ^ 2)) =
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        (1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)) *
          (((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 +
              ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2) +
           ((‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 +
              ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    have h0 : (ℓ : ℕ) ≠ 0 := Nat.ne_of_gt hℓ.2.1
    have hn : (ℓ : ℕ) ≠ n := Nat.ne_of_lt hℓ.2.2
    have h1sub : 0 < 1 - B.jacobiEig ℓ ^ 2 := B.one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2
    have h2pos : 0 < 2 * (1 - B.jacobiEig ℓ ^ 2) := mul_pos two_pos h1sub
    let c : ℝ := Real.sqrt (2 * (1 - B.jacobiEig ℓ ^ 2))
    have hc_sq : c ^ 2 = 2 * (1 - B.jacobiEig ℓ ^ 2) := Real.sq_sqrt h2pos.le
    have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    have hbL : B.szegedyBasisVec (ℓ, .L) = ((c : ℂ))⁻¹ • B.szegedyEigVecPos ℓ := by
      rw [B.szegedyBasisVec_def]
      simp [h0, hn, c]
    have hbR : B.szegedyBasisVec (ℓ, .R) = ((c : ℂ))⁻¹ • B.szegedyEigVecNeg ℓ := by
      rw [B.szegedyBasisVec_def]
      simp [h0, hn, c]
    have hnorm_smul : ∀ (u : Fin (n + 1) × CoinDir → ℂ) (q : Fin (n + 1) × CoinDir),
        ‖(((c : ℂ))⁻¹ • u) q‖ ^ 2 = (c ^ 2)⁻¹ * ‖u q‖ ^ 2 := by
      intro u q
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow]
    rw [hbL, hbR]
    simp_rw [hnorm_smul, hc_sq]
    have h1ne : 1 - B.jacobiEig ℓ ^ 2 ≠ 0 := h1sub.ne'
    field_simp [h1ne]
    ring
  rw [h0L, h0R, hnL, hnR, hint]
  simp

/-- Cesàro time average `(1 / T) ∑_{t=0}^{T-1} P(X^D_t = j | X^D_0 = 0)` converges as `T → ∞`
to the active Szegedy eigenprojector sum with exact normalization factor
`1 / (4 * (1 - λ_ℓ^2)^2)`. -/
theorem tendsto_dtqwTimeAvg (j : Fin (n + 1)) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j)
      Filter.atTop
      (𝓝 ((‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)) *
              (((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 +
                  ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2) +
               ((‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 +
                  ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
                ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2))) +
          (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecLast (0, .R)‖ ^ 2)) := by
  rw [← B.basis_sum_eq_eigenvector_sum j]
  exact B.tendsto_dtqwTimeAvg_basis j

/-- Spectral projector-sum formula for the DTQW time-averaged distribution `p̄_D(j)` in terms of
`|u_0⟩`, `|u_{±ℓ}⟩`, and `|u_n⟩`. -/
theorem dtqwTimeAvg_eq_eigenvector_sum (j : Fin (n + 1)) :
    B.dtqwTimeAvg j =
      (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)) *
            (((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 +
                ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
              ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2) +
             ((‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 +
                ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
              ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2))) +
        (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecLast (0, .R)‖ ^ 2 := by
  rw [B.dtqwTimeAvg_def j, (B.tendsto_dtqwTimeAvg j).limUnder_eq]

/-- Nonnegativity `0 ≤ p̄_D(j)` of the DTQW time-averaged distribution. -/
theorem dtqwTimeAvg_nonneg (j : Fin (n + 1)) : 0 ≤ B.dtqwTimeAvg j := by
  rw [B.dtqwTimeAvg_def j, (B.tendsto_dtqwTimeAvg j).limUnder_eq,
    ← B.basis_sum_eq_eigenvector_sum j]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Normalization `∑ j, p̄_D(j) = 1` of the DTQW time-averaged distribution. -/
@[simp]
theorem sum_dtqwTimeAvg_eq_one : ∑ j : Fin (n + 1), B.dtqwTimeAvg j = 1 := by
  have hsum_tendsto :
      Filter.Tendsto
        (fun T : ℕ ↦ ∑ j : Fin (n + 1), (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j)
        Filter.atTop
        (𝓝 (∑ j : Fin (n + 1), B.dtqwTimeAvg j)) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    rw [B.dtqwTimeAvg_eq_eigenvector_sum j]
    exact B.tendsto_dtqwTimeAvg j
  have hsum_one :
      Filter.Tendsto
        (fun T : ℕ ↦ ∑ j : Fin (n + 1), (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j)
        Filter.atTop (𝓝 1) := by
    have heq : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[Filter.atTop]
        fun T : ℕ ↦ ∑ j : Fin (n + 1), (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j := by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [B.sum_dtqwProbAt_eq_one]
      simp [Finset.sum_const, Finset.card_range, inv_mul_cancel₀ hTne]
    exact tendsto_const_nhds.congr' heq
  exact tendsto_nhds_unique hsum_tendsto hsum_one

/-- Upper bound `p̄_D(j) ≤ 1` for every vertex `j`. -/
theorem dtqwTimeAvg_le_one (j : Fin (n + 1)) : B.dtqwTimeAvg j ≤ 1 := by
  rw [← B.sum_dtqwTimeAvg_eq_one]
  exact Finset.single_le_sum (fun k _ ↦ B.dtqwTimeAvg_nonneg k) (Finset.mem_univ j)

end CesaroConvergence

section JacobiRepresentation

variable {n : ℕ} (B : BirthDeathChain n)

/-- Left neighbor spectral term `p^R_{j-1} * v_ℓ(j - 1)^2`, vanishing at `j = 0` under the
boundary convention `p^R_{-1} = v_ℓ(-1) = 0`. -/
noncomputable def leftNeighborTerm (ℓ j : Fin (n + 1)) : ℝ :=
  if hj : 0 < (j : ℕ) then
    B.pR ⟨(j : ℕ) - 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) - 1, by omega⟩ ^ 2
  else 0

/-- Definitional formula for `leftNeighborTerm`. -/
theorem leftNeighborTerm_def (ℓ j : Fin (n + 1)) :
    B.leftNeighborTerm ℓ j =
      if hj : 0 < (j : ℕ) then
        B.pR ⟨(j : ℕ) - 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) - 1, by omega⟩ ^ 2
      else 0 := by
  rw [leftNeighborTerm]

/-- Boundary evaluation `leftNeighborTerm ℓ 0 = 0`. -/
@[simp]
theorem leftNeighborTerm_zero (ℓ : Fin (n + 1)) : B.leftNeighborTerm ℓ 0 = 0 := by
  simp [leftNeighborTerm_def]

/-- Evaluation of `leftNeighborTerm` at vertices `0 < j`. -/
theorem leftNeighborTerm_of_pos (ℓ : Fin (n + 1)) {j : Fin (n + 1)} (hj : 0 < (j : ℕ)) :
    B.leftNeighborTerm ℓ j =
      B.pR ⟨(j : ℕ) - 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) - 1, by omega⟩ ^ 2 := by
  simp [leftNeighborTerm_def, hj]

/-- Right neighbor spectral term `p^L_{j+1} * v_ℓ(j + 1)^2`, vanishing at `j = Fin.last n` under
the boundary convention `p^L_{n+1} = v_ℓ(n + 1) = 0`. -/
noncomputable def rightNeighborTerm (ℓ j : Fin (n + 1)) : ℝ :=
  if hj : (j : ℕ) < n then
    B.pL ⟨(j : ℕ) + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) + 1, by omega⟩ ^ 2
  else 0

/-- Definitional formula for `rightNeighborTerm`. -/
theorem rightNeighborTerm_def (ℓ j : Fin (n + 1)) :
    B.rightNeighborTerm ℓ j =
      if hj : (j : ℕ) < n then
        B.pL ⟨(j : ℕ) + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) + 1, by omega⟩ ^ 2
      else 0 := by
  rw [rightNeighborTerm]

/-- Boundary evaluation `rightNeighborTerm ℓ (Fin.last n) = 0`. -/
@[simp]
theorem rightNeighborTerm_last (ℓ : Fin (n + 1)) :
    B.rightNeighborTerm ℓ (Fin.last n) = 0 := by
  simp [rightNeighborTerm_def]

/-- Evaluation of `rightNeighborTerm` at vertices `j < n`. -/
theorem rightNeighborTerm_of_lt (ℓ : Fin (n + 1)) {j : Fin (n + 1)} (hj : (j : ℕ) < n) :
    B.rightNeighborTerm ℓ j =
      B.pL ⟨(j : ℕ) + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨(j : ℕ) + 1, by omega⟩ ^ 2 := by
  simp [rightNeighborTerm_def, hj]

/-- Evaluation of `rightNeighborTerm` at vertex `0`. -/
@[simp]
theorem rightNeighborTerm_zero (ℓ : Fin (n + 1)) :
    B.rightNeighborTerm ℓ 0 =
      B.pL ⟨1, by have := B.one_le; omega⟩ *
        B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ ^ 2 := by
  have h0lt : ((0 : Fin (n + 1)) : ℕ) < n := by
    simpa using B.pos_n
  rw [B.rightNeighborTerm_of_lt ℓ h0lt]
  rfl

private noncomputable def liftedReal (ℓ : Fin (n + 1)) (p : Fin (n + 1) × CoinDir) : ℝ :=
  B.jacobiEigVec ℓ p.1 *
    match p.2 with
    | .L => Real.sqrt (B.pL p.1)
    | .R => Real.sqrt (B.pR p.1)

private theorem ofReal_liftedReal (ℓ : Fin (n + 1)) (p : Fin (n + 1) × CoinDir) :
    (B.liftedReal ℓ p : ℂ) = B.liftedEigVec ℓ p := by
  rcases p with ⟨j, d⟩
  cases d <;> simp [liftedReal]

private theorem norm_sq_sub_of_norm_eq_one {a b : ℝ} {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ‖(a : ℂ) - μ * (b : ℂ)‖ ^ 2 = a ^ 2 - 2 * a * b * μ.re + b ^ 2 := by
  have hμ_sq : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have h1 := Complex.sq_norm μ
    rw [hμ, one_pow, Complex.normSq_apply] at h1
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.sub_im, zero_sub, Complex.mul_im]
  linear_combination (b ^ 2) * hμ_sq

private theorem norm_sq_liftedEigVec_sum (ℓ j : Fin (n + 1)) :
    ‖B.liftedEigVec ℓ (j, .L)‖ ^ 2 + ‖B.liftedEigVec ℓ (j, .R)‖ ^ 2 =
      B.jacobiEigVec ℓ j ^ 2 := by
  simp only [B.liftedEigVec_apply, B.phiVec_left, B.phiVec_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (B.left_nonneg j),
    Real.sq_sqrt (B.right_nonneg j)]
  rw [← mul_add, B.add_eq_one j, mul_one]

private theorem norm_sq_liftedEigVec_init (ℓ : Fin (n + 1)) :
    ‖B.liftedEigVec ℓ (0, .R)‖ ^ 2 = B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.liftedEigVec_zero_right, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem norm_sq_szegedyEigVecPos_init (ℓ : Fin (n + 1)) :
    ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2 =
      (1 - B.jacobiEig ℓ ^ 2) * B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.szegedyEigVecPos_apply, B.liftedEigVec_zero_right,
    B.shiftOp_mulVec_liftedEigVec_zero_right, ← Complex.ofReal_mul]
  rw [norm_sq_sub_of_norm_eq_one (B.norm_szegedyEigPos ℓ), B.szegedyEigPos_re]
  ring

private theorem norm_sq_szegedyEigVecNeg_init (ℓ : Fin (n + 1)) :
    ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2 =
      (1 - B.jacobiEig ℓ ^ 2) * B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.szegedyEigVecNeg_apply, B.liftedEigVec_zero_right,
    B.shiftOp_mulVec_liftedEigVec_zero_right, ← Complex.ofReal_mul]
  rw [norm_sq_sub_of_norm_eq_one (B.norm_szegedyEigNeg ℓ), B.szegedyEigNeg_re]
  ring

private theorem liftedReal_sq_sum (ℓ j : Fin (n + 1)) :
    B.liftedReal ℓ (j, .L) ^ 2 + B.liftedReal ℓ (j, .R) ^ 2 = B.jacobiEigVec ℓ j ^ 2 := by
  simp only [liftedReal, mul_pow, Real.sq_sqrt (B.left_nonneg j), Real.sq_sqrt (B.right_nonneg j)]
  rw [← mul_add, B.add_eq_one j, mul_one]

private theorem liftedReal_shiftPerm_left_sq (ℓ j : Fin (n + 1)) :
    B.liftedReal ℓ (shiftPerm n (j, .L)) ^ 2 = B.leftNeighborTerm ℓ j := by
  by_cases hj : 0 < (j : ℕ)
  · rw [shiftPerm_left_of_pos n hj, B.leftNeighborTerm_of_pos ℓ hj]
    simp only [liftedReal, mul_pow, Real.sq_sqrt (B.right_nonneg _)]
    ring
  · have hj0 : (j : ℕ) = 0 := by omega
    have hj0' : j = 0 := Fin.ext hj0
    subst hj0'
    simp [liftedReal]

private theorem liftedReal_shiftPerm_right_sq (ℓ j : Fin (n + 1)) :
    B.liftedReal ℓ (shiftPerm n (j, .R)) ^ 2 = B.rightNeighborTerm ℓ j := by
  by_cases hj : (j : ℕ) < n
  · rw [shiftPerm_right_of_lt n hj, B.rightNeighborTerm_of_lt ℓ hj]
    simp only [liftedReal, mul_pow, Real.sq_sqrt (B.left_nonneg _)]
    ring
  · have hjlast : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hjlast
    simp [liftedReal]

private theorem liftedReal_mul_shiftPerm_sum (ℓ j : Fin (n + 1)) :
    B.liftedReal ℓ (j, .L) * B.liftedReal ℓ (shiftPerm n (j, .L)) +
        B.liftedReal ℓ (j, .R) * B.liftedReal ℓ (shiftPerm n (j, .R)) =
      B.jacobiEig ℓ * B.jacobiEigVec ℓ j ^ 2 := by
  by_cases hj0 : (j : ℕ) = 0
  · have hj : j = 0 := Fin.ext hj0
    subst hj
    rw [shiftPerm_zero_left, shiftPerm_right_of_lt n B.pos_n]
    simp only [liftedReal, B.left_zero, Real.sqrt_zero, mul_zero, zero_add,
      B.right_zero, Real.sqrt_one, mul_one]
    have hrec := B.jacobiEigVec_zero_recurrence ℓ
    calc B.jacobiEigVec ℓ 0 *
          (B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ *
            Real.sqrt (B.pL ⟨1, by have := B.one_le; omega⟩))
        = B.jacobiEigVec ℓ 0 *
            (Real.sqrt (B.pL ⟨1, by have := B.one_le; omega⟩) *
              B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩) := by ring
      _ = B.jacobiEigVec ℓ 0 * (B.jacobiEig ℓ * B.jacobiEigVec ℓ 0) := by rw [hrec]
      _ = B.jacobiEig ℓ * B.jacobiEigVec ℓ 0 ^ 2 := by ring
  · by_cases hjn : (j : ℕ) = n
    · have hj : j = Fin.last n := Fin.ext hjn
      subst hj
      rw [shiftPerm_left_of_pos n B.pos_n, shiftPerm_last_right]
      simp only [Fin.val_last, liftedReal, B.left_last, Real.sqrt_one, mul_one, B.right_last,
        Real.sqrt_zero, mul_zero, add_zero]
      have hrec := B.jacobiEigVec_last_recurrence ℓ
      calc B.jacobiEigVec ℓ (Fin.last n) *
            (B.jacobiEigVec ℓ ⟨n - 1, by have := B.one_le; omega⟩ *
              Real.sqrt (B.pR ⟨n - 1, by have := B.one_le; omega⟩))
          = B.jacobiEigVec ℓ (Fin.last n) *
              (Real.sqrt (B.pR ⟨n - 1, by have := B.one_le; omega⟩) *
                B.jacobiEigVec ℓ ⟨n - 1, by have := B.one_le; omega⟩) := by ring
        _ = B.jacobiEigVec ℓ (Fin.last n) *
              (B.jacobiEig ℓ * B.jacobiEigVec ℓ (Fin.last n)) := by rw [hrec]
        _ = B.jacobiEig ℓ * B.jacobiEigVec ℓ (Fin.last n) ^ 2 := by ring
    · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
      have hj_lt : (j : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      rw [shiftPerm_left_of_pos n hj_pos, shiftPerm_right_of_lt n hj_lt]
      simp only [liftedReal]
      let jm : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
      let jp : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hsqrt1 := Real.sqrt_mul (B.right_nonneg jm) (B.pL j)
      have hsqrt2 := Real.sqrt_mul (B.right_nonneg j) (B.pL jp)
      have hrec := B.jacobiEigVec_interior_recurrence ℓ hj_pos hj_lt
      change Real.sqrt (B.pR jm * B.pL j) * B.jacobiEigVec ℓ jm +
          Real.sqrt (B.pR j * B.pL jp) * B.jacobiEigVec ℓ jp =
          B.jacobiEig ℓ * B.jacobiEigVec ℓ j at hrec
      rw [hsqrt1, hsqrt2] at hrec
      calc B.jacobiEigVec ℓ j * Real.sqrt (B.pL j) *
              (B.jacobiEigVec ℓ jm * Real.sqrt (B.pR jm)) +
            B.jacobiEigVec ℓ j * Real.sqrt (B.pR j) *
              (B.jacobiEigVec ℓ jp * Real.sqrt (B.pL jp))
          = B.jacobiEigVec ℓ j *
              (Real.sqrt (B.pR jm) * Real.sqrt (B.pL j) * B.jacobiEigVec ℓ jm +
                Real.sqrt (B.pR j) * Real.sqrt (B.pL jp) * B.jacobiEigVec ℓ jp) := by ring
        _ = B.jacobiEigVec ℓ j * (B.jacobiEig ℓ * B.jacobiEigVec ℓ j) := by rw [hrec]
        _ = B.jacobiEig ℓ * B.jacobiEigVec ℓ j ^ 2 := by ring

private theorem norm_sq_szegedyEigVecPos_sum (ℓ j : Fin (n + 1)) :
    ‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2 =
      (1 - B.jacobiEig ℓ ^ 2) * B.jacobiEigVec ℓ j ^ 2 +
        (B.leftNeighborTerm ℓ j - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ j ^ 2 +
          B.rightNeighborTerm ℓ j) := by
  have hcoord : ∀ d : CoinDir,
      ‖B.szegedyEigVecPos ℓ (j, d)‖ ^ 2 =
        B.liftedReal ℓ (j, d) ^ 2 -
          2 * B.liftedReal ℓ (j, d) * B.liftedReal ℓ (shiftPerm n (j, d)) * B.jacobiEig ℓ +
          B.liftedReal ℓ (shiftPerm n (j, d)) ^ 2 := by
    intro d
    rw [B.szegedyEigVecPos_apply, shiftOp_mulVec_apply, ← B.ofReal_liftedReal,
      ← B.ofReal_liftedReal, norm_sq_sub_of_norm_eq_one (B.norm_szegedyEigPos ℓ),
      B.szegedyEigPos_re]
  rw [hcoord .L, hcoord .R]
  have h1 := B.liftedReal_sq_sum ℓ j
  have h2 := B.liftedReal_shiftPerm_left_sq ℓ j
  have h3 := B.liftedReal_shiftPerm_right_sq ℓ j
  have h4 := B.liftedReal_mul_shiftPerm_sum ℓ j
  linear_combination h1 + h2 + h3 - 2 * B.jacobiEig ℓ * h4

private theorem norm_sq_szegedyEigVecNeg_sum (ℓ j : Fin (n + 1)) :
    ‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 + ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2 =
      (1 - B.jacobiEig ℓ ^ 2) * B.jacobiEigVec ℓ j ^ 2 +
        (B.leftNeighborTerm ℓ j - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ j ^ 2 +
          B.rightNeighborTerm ℓ j) := by
  have hcoord : ∀ d : CoinDir,
      ‖B.szegedyEigVecNeg ℓ (j, d)‖ ^ 2 =
        B.liftedReal ℓ (j, d) ^ 2 -
          2 * B.liftedReal ℓ (j, d) * B.liftedReal ℓ (shiftPerm n (j, d)) * B.jacobiEig ℓ +
          B.liftedReal ℓ (shiftPerm n (j, d)) ^ 2 := by
    intro d
    rw [B.szegedyEigVecNeg_apply, shiftOp_mulVec_apply, ← B.ofReal_liftedReal,
      ← B.ofReal_liftedReal, norm_sq_sub_of_norm_eq_one (B.norm_szegedyEigNeg ℓ),
      B.szegedyEigNeg_re]
  rw [hcoord .L, hcoord .R]
  have h1 := B.liftedReal_sq_sum ℓ j
  have h2 := B.liftedReal_shiftPerm_left_sq ℓ j
  have h3 := B.liftedReal_shiftPerm_right_sq ℓ j
  have h4 := B.liftedReal_mul_shiftPerm_sum ℓ j
  linear_combination h1 + h2 + h3 - 2 * B.jacobiEig ℓ * h4

/-- Closed-form expression for the DTQW time-averaged distribution `p̄_D(j)` in terms of the
eigenvalues `B.jacobiEig` and orthonormal eigenvectors `B.jacobiEigVec` of the Jacobi matrix `J`. -/
theorem dtqwTimeAvg_eq_jacobi_sum (j : Fin (n + 1)) :
    B.dtqwTimeAvg j =
      (1 / 2 : ℝ) * B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2 +
        (1 / 2 : ℝ) * B.jacobiEigVec (Fin.last n) j ^ 2 *
          B.jacobiEigVec (Fin.last n) 0 ^ 2 +
        (1 / 2 : ℝ) * (∑ ℓ : Fin (n + 1),
          B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (1 / 2 : ℝ) *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (B.leftNeighborTerm ℓ j - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ j ^ 2 +
                B.rightNeighborTerm ℓ j) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.dtqwTimeAvg_eq_eigenvector_sum j]
  have h0 :
      (‖B.szegedyEigVecZero (j, .L)‖ ^ 2 + ‖B.szegedyEigVecZero (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecZero (0, .R)‖ ^ 2 =
        B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2 := by
    simp only [B.szegedyEigVecZero_apply]
    rw [B.norm_sq_liftedEigVec_sum 0 j, B.norm_sq_liftedEigVec_init 0]
  have hlast :
      (‖B.szegedyEigVecLast (j, .L)‖ ^ 2 + ‖B.szegedyEigVecLast (j, .R)‖ ^ 2) *
          ‖B.szegedyEigVecLast (0, .R)‖ ^ 2 =
        B.jacobiEigVec (Fin.last n) j ^ 2 * B.jacobiEigVec (Fin.last n) 0 ^ 2 := by
    simp only [B.szegedyEigVecLast_apply]
    rw [B.norm_sq_liftedEigVec_sum (Fin.last n) j, B.norm_sq_liftedEigVec_init (Fin.last n)]
  have hint :
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        (1 / (4 * (1 - B.jacobiEig ℓ ^ 2) ^ 2)) *
          (((‖B.szegedyEigVecPos ℓ (j, .L)‖ ^ 2 +
              ‖B.szegedyEigVecPos ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecPos ℓ (0, .R)‖ ^ 2) +
           ((‖B.szegedyEigVecNeg ℓ (j, .L)‖ ^ 2 +
              ‖B.szegedyEigVecNeg ℓ (j, .R)‖ ^ 2) *
            ‖B.szegedyEigVecNeg ℓ (0, .R)‖ ^ 2))) =
      (1 / 2 : ℝ) *
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (1 / 2 : ℝ) *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (B.leftNeighborTerm ℓ j - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ j ^ 2 +
                B.rightNeighborTerm ℓ j) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    have hD : 1 - B.jacobiEig ℓ ^ 2 ≠ 0 := (B.one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2).ne'
    rw [B.norm_sq_szegedyEigVecPos_sum ℓ j, B.norm_sq_szegedyEigVecNeg_sum ℓ j,
      B.norm_sq_szegedyEigVecPos_init ℓ, B.norm_sq_szegedyEigVecNeg_init ℓ]
    field_simp [hD]
    ring
  rw [h0, hlast, hint,
    sum_fin_zero_interior_last_aux B.one_le
      (fun ℓ ↦ B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2)]
  ring

end JacobiRepresentation

section DistributionFunction

variable {n : ℕ} (B : BirthDeathChain n)

/-- Normalization of `ENNReal.ofReal (B.dtqwTimeAvg j)` over `Fin (n + 1)`. -/
theorem sum_ofReal_dtqwTimeAvg :
    ∑ j : Fin (n + 1), ENNReal.ofReal (B.dtqwTimeAvg j) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ B.dtqwTimeAvg_nonneg j),
    B.sum_dtqwTimeAvg_eq_one, ENNReal.ofReal_one]

/-- Probability mass function of the time-averaged DTQW random variable `X̄_n^D` on
`Fin (n + 1)`. -/
noncomputable def dtqwPMF : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (B.dtqwTimeAvg j)) B.sum_ofReal_dtqwTimeAvg

/-- Definitional formula for `dtqwPMF`. -/
theorem dtqwPMF_def :
    B.dtqwPMF =
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (B.dtqwTimeAvg j)) B.sum_ofReal_dtqwTimeAvg := by
  rw [dtqwPMF]

/-- Mass assigned to vertex `j` by `dtqwPMF`. -/
@[simp]
theorem dtqwPMF_apply (j : Fin (n + 1)) :
    B.dtqwPMF j = ENNReal.ofReal (B.dtqwTimeAvg j) := by
  rw [dtqwPMF_def, PMF.ofFintype_apply]

/-- Real-valued probability mass `(B.dtqwPMF j).toReal = B.dtqwTimeAvg j`. -/
theorem dtqwPMF_toReal (j : Fin (n + 1)) :
    (B.dtqwPMF j).toReal = B.dtqwTimeAvg j := by
  rw [dtqwPMF_apply, ENNReal.toReal_ofReal (B.dtqwTimeAvg_nonneg j)]

/-- Cumulative distribution function `F̄_n^D(x) = P(X̄_n^D ≤ x)` of the real-valued pushforward of
`dtqwPMF`. -/
noncomputable def dtqwCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (B.dtqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) x

/-- Definitional formula for `dtqwCDF`. -/
theorem dtqwCDF_def (x : ℝ) :
    B.dtqwCDF x =
      ProbabilityTheory.cdf (B.dtqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) x := by
  rw [dtqwCDF]

/-- Explicit finite-sum formula `F̄_n^D(x) = ∑_{j ≤ x} p̄_D(j)` for all `x : ℝ`. -/
theorem dtqwCDF_eq_sum (x : ℝ) :
    B.dtqwCDF x = ∑ j : Fin (n + 1) with (j.1 : ℝ) ≤ x, B.dtqwTimeAvg j := by
  classical
  have hmeas : Measurable (fun j : Fin (n + 1) ↦ (j : ℝ)) := measurable_of_finite _
  have hprob : IsProbabilityMeasure (B.dtqwPMF.toMeasure.map (fun j : Fin (n + 1) ↦ (j : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [B.dtqwCDF_def x, ProbabilityTheory.cdf_eq_real, Measure.real,
    Measure.map_apply hmeas measurableSet_Iic, PMF.toMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_Iic]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact B.dtqwPMF_toReal j
    · exact ENNReal.toReal_zero
  · intro j _
    simp only [Set.indicator_apply]
    split_ifs
    · exact B.dtqwPMF.apply_ne_top j
    · exact ENNReal.zero_ne_top

/-- Vanishing `F̄_n^D(x) = 0` for `x < 0`. -/
theorem dtqwCDF_of_lt_zero {x : ℝ} (hx : x < 0) : B.dtqwCDF x = 0 := by
  rw [B.dtqwCDF_eq_sum x]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  have hnn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  linarith

/-- Saturation `F̄_n^D(x) = 1` for `n ≤ x`. -/
theorem dtqwCDF_of_ge_nat {x : ℝ} (hx : (n : ℝ) ≤ x) : B.dtqwCDF x = 1 := by
  rw [B.dtqwCDF_eq_sum x]
  have hall : (Finset.univ.filter fun j : Fin (n + 1) ↦ (j.1 : ℝ) ≤ x) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hj : (j.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    linarith
  rw [hall, B.sum_dtqwTimeAvg_eq_one]

/-- Floor invariance `F̄_n^D(y) = F̄_n^D(⌊y⌋₊)` for nonnegative `y : ℝ`. -/
theorem dtqwCDF_eq_dtqwCDF_floor {y : ℝ} (hy : 0 ≤ y) :
    B.dtqwCDF y = B.dtqwCDF (Nat.floor y : ℝ) := by
  rw [B.dtqwCDF_eq_sum y, B.dtqwCDF_eq_sum (Nat.floor y : ℝ)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
  exact (Nat.le_floor_iff hy).symm

/-- Cumulative distribution function at integer points `0 ≤ k ≤ n` in terms of `Finset.Iic`:
`F̄_n^D(k) = ∑_{j ≤ ⟨k, _⟩} p̄_D(j)`. -/
theorem dtqwCDF_nat_eq_sum_Iic {k : ℕ} (hk : k ≤ n) :
    B.dtqwCDF k = ∑ j ∈ Finset.Iic ⟨k, Nat.lt_succ_of_le hk⟩, B.dtqwTimeAvg j := by
  rw [B.dtqwCDF_eq_sum k]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Fin.le_def]

/-- Cumulative distribution function at integer points `0 ≤ k ≤ n`:
`F̄_n^D(k) = ∑_{j=0}^k p̄_D(j)`. -/
theorem dtqwCDF_nat_eq_sum {k : ℕ} (hk : k ≤ n) :
    B.dtqwCDF k = ∑ j : Fin (n + 1) with j.1 ≤ k, B.dtqwTimeAvg j := by
  rw [B.dtqwCDF_nat_eq_sum_Iic hk]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Fin.le_def]

private theorem sum_fin_filter_le_zero (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1) with j.1 ≤ 0, f j) = f 0 := by
  have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ 0) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    omega
  rw [hset, Finset.sum_singleton]

private theorem sum_fin_filter_le_succ {k : ℕ} (hk : k + 1 ≤ n) (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1) with j.1 ≤ k + 1, f j) =
      (∑ j : Fin (n + 1) with j.1 ≤ k, f j) + f ⟨k + 1, by omega⟩ := by
  let m : Fin (n + 1) := ⟨k + 1, by omega⟩
  have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k + 1) =
      insert m (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m]
    omega
  have hnotmem : m ∉ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ k) := by
    simp [m]
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Fundamental telescoping relation expressing the DTQW cumulative distribution `F̄_n^D(k)` at
integer points `0 ≤ k < n` in terms of the CTQW cumulative distribution `F̄_n^C(k)` plus a two-point
boundary difference at `k` and `k + 1`. -/
theorem dtqwCDF_nat_eq_ctqwCDF_add {k : ℕ} (hk : k < n) :
    B.dtqwCDF k =
      B.ctqwCDF k +
        (1 / 2 : ℝ) *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (-B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
                B.pL ⟨k + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1, by omega⟩ ^ 2) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
  induction k with
  | zero =>
    rw [B.dtqwCDF_nat_eq_sum hk.le, B.ctqwCDF_nat_eq_sum hk.le,
      sum_fin_filter_le_zero, sum_fin_filter_le_zero,
      B.dtqwTimeAvg_eq_jacobi_sum 0, B.ctqwTimeAvg_eq_sum 0]
    have h0_eq : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0_eq, B.right_zero]
    have hlhs_sum :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - B.jacobiEig ℓ ^ 2)) *
            (B.leftNeighborTerm ℓ 0 - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 +
              B.rightNeighborTerm ℓ 0) *
            B.jacobiEigVec ℓ 0 ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [B.leftNeighborTerm_zero ℓ, B.rightNeighborTerm_zero ℓ,
        B.jacobiEigVec_boundary_zero_sq ℓ]
      ring
    have hrhs_sum :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - B.jacobiEig ℓ ^ 2)) *
            (-1 * B.jacobiEigVec ℓ 0 ^ 2 +
              B.pL ⟨0 + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨0 + 1, by omega⟩ ^ 2) *
            B.jacobiEigVec ℓ 0 ^ 2) =
        -(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter] at hℓ
      have hD : 1 - B.jacobiEig ℓ ^ 2 ≠ 0 := (B.one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2).ne'
      have hsq := B.jacobiEigVec_boundary_zero_sq ℓ
      have h1_eq : (⟨0 + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by have := B.one_le; omega⟩ := rfl
      rw [h1_eq, hsq]
      field_simp [hD]
      ring
    rw [hlhs_sum, hrhs_sum,
      sum_fin_zero_interior_last_aux B.one_le
        (fun ℓ ↦ B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2)]
    ring
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    let m : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hm_pos : 0 < (m : ℕ) := Nat.succ_pos k
    have hm_lt : (m : ℕ) < n := hk
    have hd_step : B.dtqwCDF ((k + 1 : ℕ) : ℝ) = B.dtqwCDF (k : ℝ) + B.dtqwTimeAvg m := by
      rw [B.dtqwCDF_nat_eq_sum hk.le, B.dtqwCDF_nat_eq_sum hk_lt.le,
        sum_fin_filter_le_succ hk.le]
    have hc_step : B.ctqwCDF ((k + 1 : ℕ) : ℝ) = B.ctqwCDF (k : ℝ) + B.ctqwTimeAvg m := by
      rw [B.ctqwCDF_nat_eq_sum hk.le, B.ctqwCDF_nat_eq_sum hk_lt.le,
        sum_fin_filter_le_succ hk.le]
    rw [hd_step, hc_step, ih hk_lt]
    suffices hdiff :
        B.dtqwTimeAvg m =
          B.ctqwTimeAvg m +
            (1 / 2 : ℝ) *
              ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                  (1 / (1 - B.jacobiEig ℓ ^ 2)) *
                    (-B.pR m * B.jacobiEigVec ℓ m ^ 2 +
                      B.pL ⟨k + 1 + 1, by omega⟩ *
                        B.jacobiEigVec ℓ ⟨k + 1 + 1, by omega⟩ ^ 2) *
                    B.jacobiEigVec ℓ 0 ^ 2) -
                (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
                  (1 / (1 - B.jacobiEig ℓ ^ 2)) *
                    (-B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
                      B.pL m * B.jacobiEigVec ℓ m ^ 2) *
                    B.jacobiEigVec ℓ 0 ^ 2)) by
      linarith
    rw [← Finset.sum_sub_distrib, B.dtqwTimeAvg_eq_jacobi_sum m, B.ctqwTimeAvg_eq_sum m]
    have hsum_diff :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          ((1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (-B.pR m * B.jacobiEigVec ℓ m ^ 2 +
                B.pL ⟨k + 1 + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1 + 1, by omega⟩ ^ 2) *
              B.jacobiEigVec ℓ 0 ^ 2 -
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (-B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
                B.pL m * B.jacobiEigVec ℓ m ^ 2) *
              B.jacobiEigVec ℓ 0 ^ 2)) =
        -(∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            B.jacobiEigVec ℓ m ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (B.leftNeighborTerm ℓ m - B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ m ^ 2 +
                B.rightNeighborTerm ℓ m) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_filter] at hℓ
      have hD : 1 - B.jacobiEig ℓ ^ 2 ≠ 0 := (B.one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2).ne'
      have hleft : B.leftNeighborTerm ℓ m =
          B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 := by
        rw [B.leftNeighborTerm_of_pos ℓ hm_pos]
        rfl
      have hright : B.rightNeighborTerm ℓ m =
          B.pL ⟨k + 1 + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1 + 1, by omega⟩ ^ 2 := by
        rw [B.rightNeighborTerm_of_lt ℓ hm_lt]
      rw [hleft, hright, B.right_eq_one_sub m]
      field_simp [hD]
      ring
    rw [hsum_diff,
      sum_fin_zero_interior_last_aux B.one_le
        (fun ℓ ↦ B.jacobiEigVec ℓ m ^ 2 * B.jacobiEigVec ℓ 0 ^ 2)]
    ring

/-- Spectral double-sum expansion of `F̄_n^D(k)` at integer points `0 ≤ k < n`. -/
theorem dtqwCDF_nat_eq_spectral_sum_add {k : ℕ} (hk : k < n) :
    B.dtqwCDF k =
      (∑ j : Fin (n + 1) with j.1 ≤ k,
        ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (1 / 2 : ℝ) *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (-B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
                B.pL ⟨k + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1, by omega⟩ ^ 2) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.dtqwCDF_nat_eq_ctqwCDF_add hk, B.ctqwCDF_nat_eq_spectral_sum hk.le]

/-- Intermediate telescoped Jacobi-sum formula for `F̄_n^D(k)` (`0 ≤ k < n`) prior to cancelling
`p^R_0 * v_ℓ(0)^2 - p^L_1 * v_ℓ(1)^2 = (1 - λ_ℓ^2) * v_ℓ(0)^2`. -/
theorem dtqwCDF_nat_eq_telescoped_jacobi_sum {k : ℕ} (hk : k < n) :
    B.dtqwCDF k =
      (1 / 2 : ℝ) * (∑ j : Fin (n + 1) with j.1 ≤ k,
          B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin (n + 1) with j.1 ≤ k,
          B.jacobiEigVec (Fin.last n) j ^ 2 * B.jacobiEigVec (Fin.last n) 0 ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin (n + 1) with j.1 ≤ k,
          ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin (n + 1) with 1 ≤ j.1 ∧ j.1 ≤ k,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (1 / 2 : ℝ) *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            (1 / (1 - B.jacobiEig ℓ ^ 2)) *
              (B.pR 0 * B.jacobiEigVec ℓ 0 ^ 2 -
                B.pL ⟨1, by have := B.one_le; omega⟩ *
                  B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ ^ 2 -
                B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
                B.pL ⟨k + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1, by omega⟩ ^ 2) *
              B.jacobiEigVec ℓ 0 ^ 2 := by
  rw [B.dtqwCDF_nat_eq_spectral_sum_add hk]
  have hsplit_j :
      (∑ j : Fin (n + 1) with j.1 ≤ k,
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (∑ j : Fin (n + 1) with 1 ≤ j.1 ∧ j.1 ≤ k,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) := by
    have hset : (Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 ≤ k) =
        insert 0 (Finset.univ.filter fun j : Fin (n + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_zero]
      omega
    have hnotmem : (0 : Fin (n + 1)) ∉
        Finset.univ.filter (fun j : Fin (n + 1) ↦ 1 ≤ j.1 ∧ j.1 ≤ k) := by
      simp
    rw [hset, Finset.sum_insert hnotmem]
  have hsplit_ℓ :
      (∑ j : Fin (n + 1) with j.1 ≤ k,
        ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) =
      (∑ j : Fin (n + 1) with j.1 ≤ k,
        B.jacobiEigVec 0 j ^ 2 * B.jacobiEigVec 0 0 ^ 2) +
        (∑ j : Fin (n + 1) with j.1 ≤ k,
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
            B.jacobiEigVec ℓ j ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        (∑ j : Fin (n + 1) with j.1 ≤ k,
          B.jacobiEigVec (Fin.last n) j ^ 2 * B.jacobiEigVec (Fin.last n) 0 ^ 2) := by
    simp_rw [sum_fin_zero_interior_last_aux B.one_le
      (fun ℓ ↦ B.jacobiEigVec ℓ _ ^ 2 * B.jacobiEigVec ℓ 0 ^ 2)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hbound :
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        (1 / (1 - B.jacobiEig ℓ ^ 2)) *
          (B.pR 0 * B.jacobiEigVec ℓ 0 ^ 2 -
            B.pL ⟨1, by have := B.one_le; omega⟩ *
              B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ ^ 2 -
            B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
            B.pL ⟨k + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1, by omega⟩ ^ 2) *
          B.jacobiEigVec ℓ 0 ^ 2) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
        B.jacobiEigVec ℓ 0 ^ 2 * B.jacobiEigVec ℓ 0 ^ 2) +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (n + 1) ↦ 0 < (ℓ : ℕ) ∧ (ℓ : ℕ) < n),
          (1 / (1 - B.jacobiEig ℓ ^ 2)) *
            (-B.pR ⟨k, by omega⟩ * B.jacobiEigVec ℓ ⟨k, by omega⟩ ^ 2 +
              B.pL ⟨k + 1, by omega⟩ * B.jacobiEigVec ℓ ⟨k + 1, by omega⟩ ^ 2) *
            B.jacobiEigVec ℓ 0 ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_filter] at hℓ
    have hD : 1 - B.jacobiEig ℓ ^ 2 ≠ 0 := (B.one_sub_jacobiEig_sq_pos hℓ.2.1 hℓ.2.2).ne'
    rw [B.right_zero, B.jacobiEigVec_boundary_zero_sq ℓ]
    field_simp [hD]
    ring
  rw [hbound]
  linarith [hsplit_ℓ, hsplit_j]

end DistributionFunction

end BirthDeathChain

end Papers.arxiv_2301_00283
