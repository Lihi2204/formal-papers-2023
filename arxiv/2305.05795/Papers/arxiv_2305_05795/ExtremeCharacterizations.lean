module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05795.ChannelSets

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Extreme Point Characterizations for CPT, UCP, and UCPT Maps

Characterization theorems for the extreme points of $CPT(X, Y)$, $UCP(X, Y)$, and $UCPT(X)$
used in `arXiv:2305.05795v1`:

1. **Choi's extreme CPT theorem (Theorem 2.11 / Watrous Theorem 2.31)**: a map
   $\varepsilon \in CPT(X, Y)$ with linearly independent Kraus operators $(E_k)_k$ is an
   extreme point of $CPT(X, Y)$ if and only if $(E_k^\dagger E_{k'})_{k, k'}$ is linearly
   independent (`mem_extremePoints_cptSet_iff`).
2. **Extreme UCP theorem (Theorem 2.15)**: a map $\varepsilon \in UCP(X, Y)$ with linearly
   independent Kraus operators $(E_k)_k$ is an extreme point of $UCP(X, Y)$ if and only if
   $(E_k E_l^\dagger)_{k, l}$ is linearly independent (`mem_extremePoints_ucpSet_iff`), proved via
   Heisenberg duality (`linearDual`) with $CPT(Y, X)$.
3. **Landau–Streater extreme UCPT theorem (Theorem 2.18 / Watrous Theorem 4.21)**: a map
   $\varepsilon \in UCPT(X)$ with linearly independent Kraus operators $(E_k)_k$ is an extreme
   point of $UCPT(X)$ if and only if $(E_k^\dagger E_l \oplus E_l E_k^\dagger)_{k, l}$ is
   linearly independent (`mem_extremePoints_ucptEndSet_iff`).

## Main declarations

- `mem_extremePoints_cptSet_iff`.
- `mem_extremePoints_ucpSet_iff`.
- `mem_extremePoints_ucptEndSet_iff`.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 2.3:
- `\label{theorem: characterization of extreme cpt maps}`: `mem_extremePoints_cptSet_iff`.
- Theorem 2.15 (`UCP(X, Y)` extreme points): `mem_extremePoints_ucpSet_iff`.
- `\label{theorem: characterization of extreme points for ucpt}`:
  `mem_extremePoints_ucptEndSet_iff`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2305_05795

section MatrixHelpers

/-- Every positive semidefinite complex matrix `P` factors as `Bᴴ * B` for some `B`. -/
private lemma exists_conjTranspose_mul_self_of_posSemidef {ι : Type*}
    [Fintype ι] {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, Bᴴ * B = P := by
  classical
  have hH : P.IsHermitian := hP.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hstar_U_mul : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((hH.eigenvalues i : ℝ) : ℂ)
  have hspec : P = U * D * star U := by
    have hs := hH.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have heig_nonneg (i : ι) : 0 ≤ hH.eigenvalues i := by
    let v : ι → ℂ := fun j ↦ U j i
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 v
    have hquad : star v ⬝ᵥ (P *ᵥ v) = ((hH.eigenvalues i : ℝ) : ℂ) := by
      have h1 : (star U * P * U) i i = ((hH.eigenvalues i : ℝ) : ℂ) := by
        calc (star U * P * U) i i
            = (star U * (U * D * star U) * U) i i := by rw [hspec]
          _ = ((star U * U) * D * (star U * U)) i i := by
              simp only [Matrix.mul_assoc]
          _ = D i i := by rw [hstar_U_mul, Matrix.one_mul, Matrix.mul_one]
          _ = ((hH.eigenvalues i : ℝ) : ℂ) := by simp [D]
      rw [← h1]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.star_apply, v,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Pi.star_apply]
      ring
    rw [hquad] at hq
    exact (Complex.nonneg_iff.mp hq).1
  let S : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  refine ⟨S * star U, ?_⟩
  have hS_herm : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S]
    · simp [S, hij, Ne.symm hij]
  have hstar_U_herm : (star U)ᴴ = U := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.star_apply]
  have hSS : S * S = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [S, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (heig_nonneg i)
    · simp [S, D, hij]
  calc (S * star U)ᴴ * (S * star U)
      = (star U)ᴴ * Sᴴ * (S * star U) := by rw [Matrix.conjTranspose_mul]
    _ = U * S * (S * star U) := by rw [hstar_U_herm, hS_herm]
    _ = U * (S * S) * star U := by simp only [Matrix.mul_assoc]
    _ = U * D * star U := by rw [hSS]
    _ = P := hspec.symm

/-- Decompose any square complex matrix `c` into `H + I • K` with `H` and `K` Hermitian. -/
private lemma hermitian_decomp {ι : Type*} (c : Matrix ι ι ℂ) :
    ∃ H K : Matrix ι ι ℂ, H.IsHermitian ∧ K.IsHermitian ∧
      ∀ s t : ι, c s t = H s t + Complex.I * K s t := by
  let H : Matrix ι ι ℂ := Matrix.of fun s t ↦ (1 / 2 : ℂ) * (c s t + star (c t s))
  let K : Matrix ι ι ℂ := Matrix.of fun s t ↦ (-(Complex.I / 2)) * (c s t - star (c t s))
  refine ⟨H, K, ?_, ?_, ?_⟩
  · ext s t
    simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_add, star_star,
      star_div₀, star_one, star_ofNat]
    ring
  · ext s t
    have hstarI : star Complex.I = -Complex.I := Complex.conj_I
    simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_sub, star_star,
      star_neg, star_div₀, hstarI, star_ofNat]
    ring
  · intro s t
    simp only [H, K, Matrix.of_apply]
    calc c s t
        = (1 / 2 : ℂ) * (c s t + star (c t s)) -
            (1 / 2 : ℂ) * (Complex.I * Complex.I) * (c s t - star (c t s)) := by
          rw [Complex.I_mul_I]; ring
      _ = (1 / 2 : ℂ) * (c s t + star (c t s)) +
            Complex.I * (-(Complex.I / 2) * (c s t - star (c t s))) := by ring

/-- For any Hermitian matrix `M`, there exists `δ > 0` such that `1 + δ • M` and `1 - δ • M`
are both positive semidefinite. -/
private lemma exists_posSemidef_perturbation {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧
      (1 + (δ : ℂ) • M).PosSemidef ∧
      (1 - (δ : ℂ) • M).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  let R : ℝ := ∑ s : ι, ∑ t : ι, ‖M s t‖
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let δ : ℝ := (2 * (R + 1))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδR : δ * R ≤ 1 := by
    have h2 : 0 < 2 * (R + 1) := by linarith
    change (2 * (R + 1))⁻¹ * R ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, div_le_one h2]
    linarith
  have hquad_bound (v : ι → ℂ) :
      (star v ⬝ᵥ (M *ᵥ v)).im = 0 ∧
        |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ R * ∑ s : ι, ‖v s‖ ^ 2 := by
    have hstar_self : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul,
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hMst : star (M s t) = M t s := by
        have hh := congrFun (congrFun hM t) s
        simpa [Matrix.conjTranspose_apply] using hh
      rw [← hMst, star_star]
      ring
    have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
      have hconj := congrArg Complex.im hstar_self
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    have hnorm_le : ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤ R * ∑ s : ι, ‖v s‖ ^ 2 := by
      conv_lhs => simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ‖∑ s : ι, ∑ t : ι, star (v s) * (M s t * v t)‖
          ≤ ∑ s : ι, ‖∑ t : ι, star (v s) * (M s t * v t)‖ := norm_sum_le _ _
        _ ≤ ∑ s : ι, ∑ t : ι, ‖star (v s) * (M s t * v t)‖ :=
            Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
        _ ≤ ∑ s : ι, ∑ t : ι, ‖M s t‖ * ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
            simp only [norm_mul, norm_star]
            have hamgm : ‖v s‖ * ‖v t‖ ≤ (‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖v s‖ - ‖v t‖)]
            calc ‖v s‖ * (‖M s t‖ * ‖v t‖)
                = ‖M s t‖ * (‖v s‖ * ‖v t‖) := by ring
              _ ≤ ‖M s t‖ * ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) :=
                  mul_le_mul_of_nonneg_left hamgm (norm_nonneg _)
        _ ≤ R * ∑ s : ι, ‖v s‖ ^ 2 := by
            have h1 : (∑ s : ι, ∑ t : ι, ‖M s t‖ * (‖v s‖ ^ 2 / 2)) ≤
                (R / 2) * ∑ s : ι, ‖v s‖ ^ 2 := by
              calc (∑ s : ι, ∑ t : ι, ‖M s t‖ * (‖v s‖ ^ 2 / 2))
                  = ∑ s : ι, (∑ t : ι, ‖M s t‖) * (‖v s‖ ^ 2 / 2) := by
                    refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
                _ ≤ ∑ s : ι, R * (‖v s‖ ^ 2 / 2) := by
                    refine Finset.sum_le_sum fun s _ ↦ ?_
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact Finset.single_le_sum
                      (fun s' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                      (Finset.mem_univ s)
                _ = (R / 2) * ∑ s : ι, ‖v s‖ ^ 2 := by
                    rw [div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_div]
                    refine Finset.sum_congr rfl fun s _ ↦ ?_
                    ring
            have h2 : (∑ s : ι, ∑ t : ι, ‖M s t‖ * (‖v t‖ ^ 2 / 2)) ≤
                (R / 2) * ∑ s : ι, ‖v s‖ ^ 2 := by
              rw [Finset.sum_comm]
              calc (∑ t : ι, ∑ s : ι, ‖M s t‖ * (‖v t‖ ^ 2 / 2))
                  = ∑ t : ι, (∑ s : ι, ‖M s t‖) * (‖v t‖ ^ 2 / 2) := by
                    refine Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
                _ ≤ ∑ t : ι, R * (‖v t‖ ^ 2 / 2) := by
                    refine Finset.sum_le_sum fun t _ ↦ ?_
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    dsimp only [R]
                    rw [Finset.sum_comm]
                    exact Finset.single_le_sum
                      (fun t' _ ↦ Finset.sum_nonneg fun s' _ ↦ norm_nonneg (M s' t'))
                      (Finset.mem_univ t)
                _ = (R / 2) * ∑ t : ι, ‖v t‖ ^ 2 := by
                    rw [div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_div]
                    refine Finset.sum_congr rfl fun t _ ↦ ?_
                    ring
            have hsplit : (∑ s : ι, ∑ t : ι, ‖M s t‖ * ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2)) =
                (∑ s : ι, ∑ t : ι, ‖M s t‖ * (‖v s‖ ^ 2 / 2)) +
                  (∑ s : ι, ∑ t : ι, ‖M s t‖ * (‖v t‖ ^ 2 / 2)) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              ring
            linarith
    have habs_le : |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ R * ∑ s : ι, ‖v s‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans hnorm_le
    exact ⟨him, habs_le⟩
  have hnorm_sum (v : ι → ℂ) :
      star v ⬝ᵥ v = ((∑ s : ι, ‖v s‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  refine ⟨δ, hδ_pos, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩⟩
  · ext s t
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal]
    rw [show Mᴴ = M from hM]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      hnorm_sum, smul_eq_mul, Complex.nonneg_iff]
    obtain ⟨him, habs⟩ := hquad_bound v
    have hsum_nonneg : 0 ≤ ∑ s : ι, ‖v s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have h1 : -((δ * R) * ∑ s : ι, ‖v s‖ ^ 2) ≤ δ * (star v ⬝ᵥ (M *ᵥ v)).re := by
        nlinarith [abs_le.mp habs]
      nlinarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero,
        mul_zero, him]
  · ext s t
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal]
    rw [show Mᴴ = M from hM]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      hnorm_sum, smul_eq_mul, Complex.nonneg_iff]
    obtain ⟨him, habs⟩ := hquad_bound v
    have hsum_nonneg : 0 ≤ ∑ s : ι, ‖v s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨?_, ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have h1 : δ * (star v ⬝ᵥ (M *ᵥ v)).re ≤ (δ * R) * ∑ s : ι, ‖v s‖ ^ 2 := by
        nlinarith [abs_le.mp habs]
      nlinarith
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero, sub_zero,
        mul_zero, him]

/-- If `(E s)_s` is linearly independent and `∑ s, ∑ t, M s t • (E s * X * (E t).conjTranspose) = 0`
for all `X`, then `M = 0`. -/
private lemma eq_zero_of_sum_smul_kraus_mul_conjTranspose_eq_zero {ι n k : Type*}
    [Fintype ι] [Fintype n]
    {E : ι → CStarMatrix k n ℂ} (hE_li : LinearIndependent ℂ E)
    {M : Matrix ι ι ℂ}
    (hM_zero : ∀ X : CStarMatrix n n ℂ,
      ∑ s : ι, ∑ t : ι, M s t • (E s * X * (E t).conjTranspose) = 0) :
    M = 0 := by
  classical
  let w : (k × n) → (ι → ℂ) := fun p s ↦ E s p.1 p.2
  have hbilin_range : ∀ p q : k × n,
      ∑ s : ι, ∑ t : ι, M s t * w p s * star (w q t) = 0 := by
    intro ⟨a, j⟩ ⟨b, j'⟩
    have hX := congrArg (fun Y : CStarMatrix k k ℂ ↦ Y a b)
      (hM_zero (CStarMatrix.stdBasis j j'))
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.zero_apply] at hX
    rw [← hX]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    have hentry : (E s * CStarMatrix.stdBasis j j' * (E t).conjTranspose) a b =
        E s a j * star (E t b j') := by
      change (CStarMatrix.ofMatrix.symm (E s) *
        CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j') *
        (CStarMatrix.ofMatrix.symm (E t))ᴴ) a b = E s a j * star (E t b j')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
        CStarMatrix.stdBasis_apply]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro r _ hr
        simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ j') h
    rw [hentry]
    simp only [w]
    ring
  let W : Submodule ℂ (EuclideanSpace ℂ ι) :=
    Submodule.span ℂ (Set.range fun p : k × n ↦ WithLp.toLp 2 (w p))
  have hW_orth : Wᗮ = ⊥ := by
    ext z
    simp only [W, Submodule.mem_orthogonal, Submodule.mem_bot]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
    have hz_comb : ∑ s : ι, star (WithLp.ofLp z s) • E s = 0 := by
      ext a b
      have hp := hz (WithLp.toLp 2 (w (a, b))) (Submodule.subset_span ⟨(a, b), rfl⟩)
      simp only [PiLp.inner_apply, RCLike.inner_apply, w] at hp
      have hp' := congrArg star hp
      simp only [star_zero] at hp'
      simpa [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul] using hp'
    have hz_coeff := Fintype.linearIndependent_iff.mp hE_li _ hz_comb
    ext s
    have hs := congrArg star (hz_coeff s)
    simpa using hs
  have hW_top : W = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal W, hW_orth]
    ext x
    simp
  have hspan_top : Submodule.span ℂ (Set.range w) = ⊤ := by
    let toLpEquiv : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
    have hmap := congrArg (Submodule.map toLpEquiv.symm.toLinearMap) hW_top
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at hmap
    exact hmap
  have hbilin_all : ∀ u v : ι → ℂ, ∑ s : ι, ∑ t : ι, M s t * u s * star (v t) = 0 := by
    intro u v
    have hu : u ∈ Submodule.span ℂ (Set.range w) := by rw [hspan_top]; trivial
    have hv : v ∈ Submodule.span ℂ (Set.range w) := by rw [hspan_top]; trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨q, rfl⟩ := hy
        exact hbilin_range p q
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        simp only [Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]
        rw [hy₁, hy₂, add_zero]
      | smul c y _ hy =>
        simp only [Pi.smul_apply, smul_eq_mul, star_mul] at hy ⊢
        calc ∑ s : ι, ∑ t : ι, M s t * w p s * (star (y t) * star c)
            = star c * ∑ s : ι, ∑ t : ι, M s t * w p s * star (y t) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              ring
          _ = 0 := by rw [hy, mul_zero]
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      rw [hx₁, hx₂, add_zero]
    | smul c x _ hx =>
      calc ∑ s : ι, ∑ t : ι, M s t * ((c • x) s) * star (v t)
          = c * ∑ s : ι, ∑ t : ι, M s t * x s * star (v t) := by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            ring
        _ = 0 := by rw [hx, mul_zero]
  ext s₀ t₀
  have hsingle := hbilin_all (Pi.single s₀ 1) (Pi.single t₀ 1)
  rw [Finset.sum_eq_single s₀] at hsingle
  · rw [Finset.sum_eq_single t₀] at hsingle
    · simpa using hsingle
    · intro t _ ht
      simp [Pi.single_eq_of_ne ht]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp [Pi.single_eq_of_ne hs]
  · intro h; exact absurd (Finset.mem_univ s₀) h

/-- Reindexing identity `∑ r, ∑ s, ∑ t, c r s t • f s t = ∑ s, ∑ t, (∑ r, c r s t) • f s t`. -/
private lemma sum_triple_gram_comm {ρ ι α : Type*} [Fintype ρ] [Fintype ι]
    [AddCommMonoid α] [Module ℂ α]
    (c : ρ → ι → ι → ℂ) (f : ι → ι → α) :
    (∑ r : ρ, ∑ s : ι, ∑ t : ι, c r s t • f s t) =
      ∑ s : ι, ∑ t : ι, (∑ r : ρ, c r s t) • f s t := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]

/-- Given a matrix `B` and Kraus family `(E s)_s`, the transformed family `F r = ∑ s, B r s • E s`
has Schrödinger–Kraus action
`∑ r, F r * X * (F r).conjTranspose = ∑ s, ∑ t, (Bᴴ * B) t s • (E s * X * (E t).conjTranspose)`. -/
private lemma schrodingerKraus_matrix_action {ι n k : Type*}
    [Fintype ι] [Fintype n]
    (B : Matrix ι ι ℂ) (E : ι → CStarMatrix k n ℂ) (X : CStarMatrix n n ℂ) :
    let F : ι → CStarMatrix k n ℂ := fun r ↦ ∑ s : ι, B r s • E s
    ∑ r : ι, F r * X * (F r).conjTranspose =
      ∑ s : ι, ∑ t : ι, (Bᴴ * B) t s • (E s * X * (E t).conjTranspose) := by
  intro F
  apply CStarMatrix.ofMatrix.symm.injective
  let Em : ι → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (E s)
  let Xm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm X
  change ∑ r : ι, (∑ s : ι, B r s • Em s) * Xm * (∑ t : ι, B r t • Em t)ᴴ =
    ∑ s : ι, ∑ t : ι, (Bᴴ * B) t s • (Em s * Xm * (Em t)ᴴ)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.smul_sum, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  simpa only [mul_comm] using
    sum_triple_gram_comm (fun r s t ↦ B r t * star (B r s)) (fun s t ↦ Em t * Xm * (Em s)ᴴ)

/-- Dual action `∑ r, (F r).conjTranspose * F r` for `F r = ∑ s, B r s • E s`. -/
private lemma dual_kraus_matrix_action {ι n k : Type*}
    [Fintype ι] [Fintype k]
    (B : Matrix ι ι ℂ) (E : ι → CStarMatrix k n ℂ) :
    let F : ι → CStarMatrix k n ℂ := fun r ↦ ∑ s : ι, B r s • E s
    ∑ r : ι, (F r).conjTranspose * F r =
      ∑ s : ι, ∑ t : ι, (Bᴴ * B) s t • ((E s).conjTranspose * E t) := by
  intro F
  apply CStarMatrix.ofMatrix.symm.injective
  let Em : ι → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (E s)
  change ∑ r : ι, (∑ s : ι, B r s • Em s)ᴴ * (∑ t : ι, B r t • Em t) =
    ∑ s : ι, ∑ t : ι, (Bᴴ * B) s t • ((Em s)ᴴ * Em t)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.smul_sum, smul_smul]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  simpa only [mul_comm] using
    sum_triple_gram_comm (fun r s t ↦ B r t * star (B r s)) (fun s t ↦ (Em s)ᴴ * Em t)

/-- If a linear map `Φ` is a positive convex combination `a • Φ₁ + b • Φ₂` (`a, b > 0`) of two
maps in `cpSet n k` and `Φ.toLinearMap = (schrodingerKrausMap E).toLinearMap`, then `Φ₁` has
Kraus operators in the span of `E`, yielding `A : Matrix ι ι ℂ` with
`Φ₁ X = ∑ s, ∑ t, A t s • (E s * X * (E t).conjTranspose)`,
`linearDual Φ₁ 1 = ∑ s, ∑ t, A s t • ((E s).conjTranspose * E t)`, and
`Φ₁ 1 = ∑ s, ∑ t, A s t • (E t * (E s).conjTranspose)`. -/
private lemma exists_coeff_matrix_of_convex_combo {ι n k : Type*}
    [Fintype ι] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Φ Φ₁ Φ₂ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ}
    (hΦ₁ : Φ₁ ∈ cpSet n k) (hΦ₂ : Φ₂ ∈ cpSet n k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hcomb : a • Φ₁ + b • Φ₂ = Φ)
    {E : ι → CStarMatrix k n ℂ}
    (hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap) :
    ∃ A : Matrix ι ι ℂ,
      (∀ X : CStarMatrix n n ℂ,
        Φ₁ X = ∑ s : ι, ∑ t : ι, A t s • (E s * X * (E t).conjTranspose)) ∧
      (∑ s : ι, ∑ t : ι, A s t • ((E s).conjTranspose * E t) =
        LinearMap.toContinuousLinearMap (linearDual Φ₁.toLinearMap) 1) ∧
      (∑ s : ι, ∑ t : ι, A s t • (E t * (E s).conjTranspose) = Φ₁ 1) := by
  classical
  obtain ⟨φ₁, hφ₁⟩ := hΦ₁
  obtain ⟨φ₂, hφ₂⟩ := hΦ₂
  obtain ⟨F, hF⟩ := φ₁.exists_schrodingerKraus
  obtain ⟨G, hG⟩ := φ₂.exists_schrodingerKraus
  let FG : (n × k) ⊕ (n × k) → CStarMatrix k n ℂ :=
    Sum.elim (fun r ↦ (Real.sqrt a : ℂ) • F r) (fun u ↦ (Real.sqrt b : ℂ) • G u)
  have hFG_eq : CStarMatrix.schrodingerKrausMap E = CStarMatrix.schrodingerKrausMap FG := by
    refine CompletelyPositiveMap.ext fun X ↦ ?_
    have h1 : Φ X = (CStarMatrix.schrodingerKrausMap E) X :=
      congrFun (congrArg DFunLike.coe hE_eq) X
    have h2 : (a • Φ₁ + b • Φ₂) X = Φ X := congrFun (congrArg DFunLike.coe hcomb) X
    have hφ₁X : φ₁ X = Φ₁ X := congrFun (congrArg DFunLike.coe hφ₁) X
    have hφ₂X : φ₂ X = Φ₂ X := congrFun (congrArg DFunLike.coe hφ₂) X
    rw [← h1, ← h2]
    simp only [add_apply, smul_apply, CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_sum_type,
      FG, Sum.elim_inl, Sum.elim_inr]
    rw [← hφ₁X, ← hφ₂X, hF X, hG X]
    simp only [Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
    · apply CStarMatrix.ofMatrix.symm.injective
      ext i j
      change ((a : ℂ) • (CStarMatrix.ofMatrix.symm (F r) * CStarMatrix.ofMatrix.symm X *
          (CStarMatrix.ofMatrix.symm (F r))ᴴ)) i j =
        (((Real.sqrt a : ℂ) • CStarMatrix.ofMatrix.symm (F r)) * CStarMatrix.ofMatrix.symm X *
          ((Real.sqrt a : ℂ) • CStarMatrix.ofMatrix.symm (F r))ᴴ) i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hsq : (Real.sqrt a : ℂ) * star (Real.sqrt a : ℂ) = (a : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt ha.le
      calc (a : ℂ) * (CStarMatrix.ofMatrix.symm (F r) i v * CStarMatrix.ofMatrix.symm X v u *
              star (CStarMatrix.ofMatrix.symm (F r) j u))
          = ((Real.sqrt a : ℂ) * star (Real.sqrt a : ℂ)) *
              (CStarMatrix.ofMatrix.symm (F r) i v * CStarMatrix.ofMatrix.symm X v u *
                star (CStarMatrix.ofMatrix.symm (F r) j u)) := by rw [hsq]
        _ = (Real.sqrt a : ℂ) * CStarMatrix.ofMatrix.symm (F r) i v *
              CStarMatrix.ofMatrix.symm X v u *
              (star (Real.sqrt a : ℂ) * star (CStarMatrix.ofMatrix.symm (F r) j u)) := by ring
    · apply CStarMatrix.ofMatrix.symm.injective
      ext i j
      change ((b : ℂ) • (CStarMatrix.ofMatrix.symm (G r) * CStarMatrix.ofMatrix.symm X *
          (CStarMatrix.ofMatrix.symm (G r))ᴴ)) i j =
        (((Real.sqrt b : ℂ) • CStarMatrix.ofMatrix.symm (G r)) * CStarMatrix.ofMatrix.symm X *
          ((Real.sqrt b : ℂ) • CStarMatrix.ofMatrix.symm (G r))ᴴ) i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.conjTranspose_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      have hsq : (Real.sqrt b : ℂ) * star (Real.sqrt b : ℂ) = (b : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt hb.le
      calc (b : ℂ) * (CStarMatrix.ofMatrix.symm (G r) i v * CStarMatrix.ofMatrix.symm X v u *
              star (CStarMatrix.ofMatrix.symm (G r) j u))
          = ((Real.sqrt b : ℂ) * star (Real.sqrt b : ℂ)) *
              (CStarMatrix.ofMatrix.symm (G r) i v * CStarMatrix.ofMatrix.symm X v u *
                star (CStarMatrix.ofMatrix.symm (G r) j u)) := by rw [hsq]
        _ = (Real.sqrt b : ℂ) * CStarMatrix.ofMatrix.symm (G r) i v *
              CStarMatrix.ofMatrix.symm X v u *
              (star (Real.sqrt b : ℂ) * star (CStarMatrix.ofMatrix.symm (G r) j u)) := by ring
  have hspan := span_range_eq_of_schrodingerKrausMap_eq hFG_eq
  have hF_mem (r : n × k) : F r ∈ Submodule.span ℂ (Set.range E) := by
    rw [hspan]
    have hmem : FG (Sum.inl r) ∈ Submodule.span ℂ (Set.range FG) :=
      Submodule.subset_span ⟨Sum.inl r, rfl⟩
    have hne : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    have hscaled := Submodule.smul_mem _ ((Real.sqrt a : ℂ)⁻¹) hmem
    dsimp only [FG, Sum.elim_inl] at hscaled
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hscaled
    exact hscaled
  have hspan_comb : ∀ y ∈ Submodule.span ℂ (Set.range E), ∃ α : ι → ℂ, y = ∑ s : ι, α s • E s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s₀, rfl⟩ := hx
      refine ⟨Pi.single s₀ 1, ?_⟩
      simp
    | zero =>
      refine ⟨0, by simp⟩
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      obtain ⟨α₁, rfl⟩ := hx₁
      obtain ⟨α₂, rfl⟩ := hx₂
      refine ⟨α₁ + α₂, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    | smul c x _ hx =>
      obtain ⟨α, rfl⟩ := hx
      refine ⟨c • α, ?_⟩
      simp [Finset.smul_sum, smul_smul]
  have hcoeff : ∀ r : n × k, ∃ α : ι → ℂ, F r = ∑ s : ι, α s • E s :=
    fun r ↦ hspan_comb (F r) (hF_mem r)
  choose α hα using hcoeff
  let A : Matrix ι ι ℂ := Matrix.of fun s t ↦ ∑ r : n × k, star (α r s) * α r t
  refine ⟨A, ?_, ?_, ?_⟩
  · intro X
    have hφ₁X : Φ₁ X = ∑ r : n × k, F r * X * (F r).conjTranspose := by
      have h1 : φ₁ X = Φ₁ X := congrFun (congrArg DFunLike.coe hφ₁) X
      rw [← h1]
      exact hF X
    rw [hφ₁X]
    apply CStarMatrix.ofMatrix.symm.injective
    let Em : ι → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (E s)
    let Xm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm X
    change ∑ r : n × k, (CStarMatrix.ofMatrix.symm (F r)) * Xm *
        (CStarMatrix.ofMatrix.symm (F r))ᴴ =
      ∑ s : ι, ∑ t : ι, A t s • (Em s * Xm * (Em t)ᴴ)
    have hFm (r : n × k) : CStarMatrix.ofMatrix.symm (F r) = ∑ s : ι, α r s • Em s :=
      congrArg CStarMatrix.ofMatrix.symm (hα r)
    simp_rw [hFm]
    simp only [A, Matrix.of_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    simpa only [mul_comm] using
      sum_triple_gram_comm (fun r s t ↦ α r t * star (α r s)) (fun s t ↦ Em t * Xm * (Em s)ᴴ)
  · have hdual1 : LinearMap.toContinuousLinearMap (linearDual Φ₁.toLinearMap) 1 =
        ∑ r : n × k, (F r).conjTranspose * F r := by
      have hφ₁_dual : linearDual Φ₁.toLinearMap =
          (CStarMatrix.schrodingerKrausMap fun r ↦ (F r).conjTranspose).toLinearMap := by
        have hF_cp : φ₁ = CStarMatrix.schrodingerKrausMap F := CompletelyPositiveMap.ext hF
        rw [← hφ₁, linearDual_toLinearMap, hF_cp, dual_schrodingerKrausMap]
      have h1 : linearDual Φ₁.toLinearMap 1 =
          (CStarMatrix.schrodingerKrausMap fun r ↦ (F r).conjTranspose) 1 :=
        congrFun (congrArg DFunLike.coe hφ₁_dual) (1 : CStarMatrix k k ℂ)
      change linearDual Φ₁.toLinearMap 1 = _
      rw [h1, CStarMatrix.schrodingerKrausMap_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul1 : (F r).conjTranspose * (1 : CStarMatrix k k ℂ) = (F r).conjTranspose :=
        CStarMatrix.ofMatrix.symm.injective (Matrix.mul_one _)
      have hconj2 : (F r).conjTranspose.conjTranspose = F r :=
        CStarMatrix.ofMatrix.symm.injective (Matrix.conjTranspose_conjTranspose _)
      rw [hmul1, hconj2]
    rw [hdual1]
    apply CStarMatrix.ofMatrix.symm.injective
    let Em : ι → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (E s)
    have hFm (r : n × k) : CStarMatrix.ofMatrix.symm (F r) = ∑ s : ι, α r s • Em s :=
      congrArg CStarMatrix.ofMatrix.symm (hα r)
    change ∑ s : ι, ∑ t : ι, A s t • ((Em s)ᴴ * Em t) =
      ∑ r : n × k, (CStarMatrix.ofMatrix.symm (F r))ᴴ * CStarMatrix.ofMatrix.symm (F r)
    simp_rw [hFm]
    simp only [A, Matrix.of_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    conv_rhs => arg 2; ext r; rw [Finset.sum_comm]
    simpa only [mul_comm] using
      (sum_triple_gram_comm (fun r s t ↦ α r t * star (α r s)) (fun s t ↦ (Em s)ᴴ * Em t)).symm
  · have hΦ₁1 : Φ₁ 1 = ∑ r : n × k, F r * (F r).conjTranspose := by
      have h1 : φ₁ 1 = Φ₁ 1 := congrFun (congrArg DFunLike.coe hφ₁) (1 : CStarMatrix n n ℂ)
      rw [← h1, hF (1 : CStarMatrix n n ℂ)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul1 : F r * (1 : CStarMatrix n n ℂ) = F r :=
        CStarMatrix.ofMatrix.symm.injective (Matrix.mul_one _)
      rw [hmul1]
    rw [hΦ₁1]
    apply CStarMatrix.ofMatrix.symm.injective
    let Em : ι → Matrix k n ℂ := fun s ↦ CStarMatrix.ofMatrix.symm (E s)
    have hFm (r : n × k) : CStarMatrix.ofMatrix.symm (F r) = ∑ s : ι, α r s • Em s :=
      congrArg CStarMatrix.ofMatrix.symm (hα r)
    change ∑ s : ι, ∑ t : ι, A s t • (Em t * (Em s)ᴴ) =
      ∑ r : n × k, CStarMatrix.ofMatrix.symm (F r) * (CStarMatrix.ofMatrix.symm (F r))ᴴ
    simp_rw [hFm]
    simp only [A, Matrix.of_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    simpa only [mul_comm] using
      (sum_triple_gram_comm (fun r s t ↦ α r t * star (α r s)) (fun s t ↦ Em t * (Em s)ᴴ)).symm

end MatrixHelpers

/-! ### Extreme points of `CPT(X, Y)` (Theorem 2.11 / Watrous Theorem 2.31) -/

section ExtremeCPT

/-- Theorem 2.11 (`\label{theorem: characterization of extreme cpt maps}`, Choi 1975 /
Watrous Theorem 2.31): let $\varepsilon \in CPT(X, Y)$ have linearly independent operation
elements $(E_k)_k$. Then $\varepsilon$ is an extreme point of $CPT(X, Y)$ if and only if the
family $(E_k^\dagger E_{k'})_{k, k'}$ is linearly independent. -/
theorem mem_extremePoints_cptSet_iff {ι n k : Type*}
    [Fintype ι] [Fintype n] [Fintype k]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ}
    (hΦ : Φ ∈ cptSet n k)
    {E : ι → CStarMatrix k n ℂ}
    (hE_li : LinearIndependent ℂ E)
    (hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap) :
    Φ ∈ (cptSet n k).extremePoints ℝ ↔
      LinearIndependent ℂ fun p : ι × ι ↦ (E p.1).conjTranspose * E p.2 := by
  classical
  have hsum_id : ∑ s : ι, (E s).conjTranspose * E s = 1 := by
    have htp := (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ).2
    rw [hE_eq] at htp
    exact (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff E).mp htp
  refine ⟨fun hext ↦ ?_, fun hli ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    let C : Matrix ι ι ℂ := Matrix.of fun s t ↦ c (s, t)
    obtain ⟨H, K, hH, hK, hdecomp⟩ := hermitian_decomp C
    have hH_formula (s t : ι) : H s t = (1 / 2 : ℂ) * (C s t + star (C t s)) := by
      have h1 := hdecomp s t
      have h2 := congrArg star (hdecomp t s)
      have hHst : star (H t s) = H s t := congrFun (congrFun hH s) t
      have hKst : star (K t s) = K s t := congrFun (congrFun hK s) t
      rw [star_add, star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def,
        hHst, hKst] at h2
      calc H s t = (1 / 2 : ℂ) * ((H s t + Complex.I * K s t) +
            (H s t + K s t * -Complex.I)) := by ring
        _ = (1 / 2 : ℂ) * (C s t + star (C t s)) := by rw [← h1, ← h2]
    have hc' : ∑ s : ι, ∑ t : ι, c (s, t) • ((E s).conjTranspose * E t) = 0 := by
      simpa [Fintype.sum_prod_type] using hc
    have hc_star : ∑ s : ι, ∑ t : ι, star (c (t, s)) • ((E s).conjTranspose * E t) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      have h1 : ∑ s : ι, ∑ t : ι, c (s, t) •
          ((CStarMatrix.ofMatrix.symm (E s))ᴴ * CStarMatrix.ofMatrix.symm (E t)) = 0 := by
        ext a b
        have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hc'
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.zero_apply] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        exact h
      have hconj := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul] at hconj
      rw [Finset.sum_comm] at hconj
      refine Eq.trans ?_ hconj
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      change star (c (t, s)) • ((CStarMatrix.ofMatrix.symm (E s))ᴴ *
          CStarMatrix.ofMatrix.symm (E t)) =
        star (c (t, s)) • ((CStarMatrix.ofMatrix.symm (E t))ᴴ *
          CStarMatrix.ofMatrix.symm (E s))ᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hH_sum : ∑ s : ι, ∑ t : ι, H s t • ((E s).conjTranspose * E t) = 0 := by
      calc ∑ s : ι, ∑ t : ι, H s t • ((E s).conjTranspose * E t)
          = ∑ s : ι, ∑ t : ι, ((1 / 2 : ℂ) * (c (s, t) + star (c (t, s)))) •
              ((E s).conjTranspose * E t) := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hH_formula s t]; rfl
        _ = (1 / 2 : ℂ) •
              ((∑ s : ι, ∑ t : ι, c (s, t) • ((E s).conjTranspose * E t)) +
               (∑ s : ι, ∑ t : ι, star (c (t, s)) • ((E s).conjTranspose * E t))) := by
            simp only [mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        _ = 0 := by rw [hc', hc_star, add_zero, smul_zero]
    have hK_sum : ∑ s : ι, ∑ t : ι, K s t • ((E s).conjTranspose * E t) = 0 := by
      have hH_expanded :
          ∑ s : ι, ∑ t : ι, (H s t + Complex.I * K s t) • ((E s).conjTranspose * E t) = 0 := by
        refine Eq.trans ?_ hc'
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← hdecomp s t]; rfl
      simp only [add_smul, Finset.sum_add_distrib] at hH_expanded
      rw [hH_sum, zero_add] at hH_expanded
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hsmul : ∑ s : ι, ∑ t : ι, K s t • ((E s).conjTranspose * E t) =
          Complex.I⁻¹ • ∑ s : ι, ∑ t : ι, (Complex.I * K s t) • ((E s).conjTranspose * E t) := by
        simp only [Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ hI]
      rw [hsmul, hH_expanded, smul_zero]
    have hM_zero (M : Matrix ι ι ℂ) (hM : M.IsHermitian)
        (hM_tp : ∑ s : ι, ∑ t : ι, M s t • ((E s).conjTranspose * E t) = 0) : M = 0 := by
      obtain ⟨δ, hδ_pos, hP1, hP2⟩ := exists_posSemidef_perturbation hM
      obtain ⟨B₁, hB₁⟩ := exists_conjTranspose_mul_self_of_posSemidef hP1
      obtain ⟨B₂, hB₂⟩ := exists_conjTranspose_mul_self_of_posSemidef hP2
      let F₁ : ι → CStarMatrix k n ℂ := fun r ↦ ∑ s : ι, B₁ r s • E s
      let F₂ : ι → CStarMatrix k n ℂ := fun r ↦ ∑ s : ι, B₂ r s • E s
      let Φ₁ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ :=
        LinearMap.toContinuousLinearMap (CStarMatrix.schrodingerKrausMap F₁).toLinearMap
      let Φ₂ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ :=
        LinearMap.toContinuousLinearMap (CStarMatrix.schrodingerKrausMap F₂).toLinearMap
      have hΦ₁_eq (X : CStarMatrix n n ℂ) :
          Φ₁ X = Φ X + (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) := by
        change (CStarMatrix.schrodingerKrausMap F₁) X = _
        rw [CStarMatrix.schrodingerKrausMap_apply, schrodingerKraus_matrix_action B₁ E X, hB₁]
        have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
          congrFun (congrArg DFunLike.coe hE_eq) X
        rw [hΦX]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
          mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hΦ₂_eq (X : CStarMatrix n n ℂ) :
          Φ₂ X = Φ X - (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) := by
        change (CStarMatrix.schrodingerKrausMap F₂) X = _
        rw [CStarMatrix.schrodingerKrausMap_apply, schrodingerKraus_matrix_action B₂ E X, hB₂]
        have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
          congrFun (congrArg DFunLike.coe hE_eq) X
        rw [hΦX]
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
          mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hΦ₁_mem : Φ₁ ∈ cptSet n k := by
        rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
        refine ⟨⟨CStarMatrix.schrodingerKrausMap F₁, rfl⟩, ?_⟩
        change QuantumInformation.IsTracePreserving (CStarMatrix.schrodingerKrausMap F₁).toLinearMap
        rw [QuantumInformation.isTracePreserving_schrodingerKrausMap_iff,
          dual_kraus_matrix_action B₁ E, hB₁]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
          mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hM_tp, smul_zero, add_zero]
        have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
            ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; simp [Ne.symm hts]
          · intro h; exact absurd (Finset.mem_univ s) h
        rw [hdiag, hsum_id]
      have hΦ₂_mem : Φ₂ ∈ cptSet n k := by
        rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
        refine ⟨⟨CStarMatrix.schrodingerKrausMap F₂, rfl⟩, ?_⟩
        change QuantumInformation.IsTracePreserving (CStarMatrix.schrodingerKrausMap F₂).toLinearMap
        rw [QuantumInformation.isTracePreserving_schrodingerKrausMap_iff,
          dual_kraus_matrix_action B₂ E, hB₂]
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
          mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hM_tp, smul_zero, sub_zero]
        have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
            ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; simp [Ne.symm hts]
          · intro h; exact absurd (Finset.mem_univ s) h
        rw [hdiag, hsum_id]
      have hmid : (1 / 2 : ℝ) • Φ₁ + (1 / 2 : ℝ) • Φ₂ = Φ := by
        ext X a b
        have h1 := congrArg (fun Y : CStarMatrix k k ℂ ↦ Y a b) (hΦ₁_eq X)
        have h2 := congrArg (fun Y : CStarMatrix k k ℂ ↦ Y a b) (hΦ₂_eq X)
        simp only [add_apply, smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          CStarMatrix.sub_apply, Complex.real_smul] at h1 h2 ⊢
        rw [h1, h2]
        push_cast
        ring
      have hΦ₁_eq_Φ : Φ₁ = Φ :=
        (mem_extremePoints_iff_left.mp hext).2 Φ₁ hΦ₁_mem Φ₂ hΦ₂_mem
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have hMt0 : Mᵀ = 0 := by
        refine eq_zero_of_sum_smul_kraus_mul_conjTranspose_eq_zero hE_li fun X ↦ ?_
        have hX1 := congrFun (congrArg DFunLike.coe hΦ₁_eq_Φ) X
        rw [hΦ₁_eq X] at hX1
        have hX0 : (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) = 0 := by
          have hsub := congrArg (· - Φ X) hX1
          simpa using hsub
        have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
        have hzero := congrArg (fun Y ↦ (δ : ℂ)⁻¹ • Y) hX0
        rw [smul_smul, inv_mul_cancel₀ hδC, one_smul, smul_zero] at hzero
        simpa [Matrix.transpose_apply] using hzero
      ext s t
      exact congrFun (congrFun hMt0 t) s
    have hH0 := hM_zero H hH hH_sum
    have hK0 := hM_zero K hK hK_sum
    rintro ⟨s, t⟩
    have hcst : c (s, t) = C s t := rfl
    rw [hcst, hdecomp s t, hH0, hK0]
    simp
  · have hleft : ∀ Ψ₁ ∈ cptSet n k, ∀ Ψ₂ ∈ cptSet n k,
        ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • Ψ₁ + b • Ψ₂ = Φ → Ψ₁ = Φ := by
      intro Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab hcomb
      obtain ⟨A, hA_act, hA_tp, _⟩ := exists_coeff_matrix_of_convex_combo
        (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ₁).1
        (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ₂).1
        ha hb hcomb hE_eq
      have htp₁ : LinearMap.toContinuousLinearMap (linearDual Φ₁.toLinearMap) 1 = 1 := by
        obtain ⟨ψ, hψ_eq, hψ_one⟩ := (mem_cptSet_iff_linearDual_mem_ucpSet Φ₁).mp hΦ₁
        have h1 := congrFun (congrArg DFunLike.coe hψ_eq) (1 : CStarMatrix k k ℂ)
        change ψ 1 = _ at h1
        rw [hψ_one] at h1
        exact h1.symm
      rw [htp₁] at hA_tp
      have hdiff : ∑ p : ι × ι, (A p.1 p.2 - (if p.1 = p.2 then (1 : ℂ) else 0)) •
          ((E p.1).conjTranspose * E p.2) = 0 := by
        rw [Fintype.sum_prod_type]
        simp only [sub_smul, Finset.sum_sub_distrib, hA_tp, ← hsum_id]
        have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
            ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; simp [Ne.symm hts]
          · intro h; exact absurd (Finset.mem_univ s) h
        rw [hdiag, sub_self]
      have hA_eq : ∀ s t : ι, A s t = if s = t then 1 else 0 := by
        have h0 := Fintype.linearIndependent_iff.mp hli _ hdiff
        intro s t
        exact sub_eq_zero.mp (h0 (s, t))
      ext X a' b'
      rw [hA_act X]
      have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
        congrFun (congrArg DFunLike.coe hE_eq) X
      rw [hΦX]
      simp only [CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp [hA_eq s s]
      · intro t _ hts; simp [hA_eq t s, hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    refine mem_extremePoints.mpr ⟨hΦ, ?_⟩
    rintro Φ₁ hΦ₁ Φ₂ hΦ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨hleft Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab hcomb,
      hleft Φ₂ hΦ₂ Φ₁ hΦ₁ b a hb ha (by linarith) (by rw [add_comm]; exact hcomb)⟩

end ExtremeCPT

/-! ### Extreme points of `UCP(X, Y)` (Theorem 2.15) -/

section ExtremeUCP

/-- Theorem 2.15 (`UCP(X, Y)` extreme-point characterization): let $\varepsilon \in UCP(X, Y)$
have linearly independent operation elements $(E_k)_k$. Then $\varepsilon$ is an extreme point of
$UCP(X, Y)$ if and only if $(E_k E_l^\dagger)_{k, l}$ is linearly independent. -/
theorem mem_extremePoints_ucpSet_iff {ι n k : Type*}
    [Fintype ι] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ}
    (hΦ : Φ ∈ ucpSet n k)
    {E : ι → CStarMatrix k n ℂ}
    (hE_li : LinearIndependent ℂ E)
    (hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap) :
    Φ ∈ (ucpSet n k).extremePoints ℝ ↔
      LinearIndependent ℂ fun p : ι × ι ↦ E p.1 * (E p.2).conjTranspose := by
  let dualEquiv : (CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) ≃ₗ[ℝ]
      (CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ) :=
    { toFun := fun Ψ ↦ LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)
      invFun := fun Ψ ↦ LinearMap.toContinuousLinearMap (linearDual Ψ.toLinearMap)
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        ext X i j
        change linearDual (Ψ₁.toLinearMap + Ψ₂.toLinearMap) X i j =
          linearDual Ψ₁.toLinearMap X i j + linearDual Ψ₂.toLinearMap X i j
        simp [linearDual_apply, CStarMatrix.add_mul]
      map_smul' := fun r Ψ ↦ by
        ext X i j
        change linearDual (r • Ψ.toLinearMap) X i j = (r • linearDual Ψ.toLinearMap) X i j
        simp [linearDual_apply]
      left_inv := fun Ψ ↦ by
        ext X i j
        change linearDual (linearDual Ψ.toLinearMap) X i j = Ψ X i j
        rw [linearDual_linearDual]
        rfl
      right_inv := fun Ψ ↦ by
        ext X i j
        change linearDual (linearDual Ψ.toLinearMap) X i j = Ψ X i j
        rw [linearDual_linearDual]
        rfl }
  have hdual_mem_iff (Ψ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix k k ℂ) :
      dualEquiv Ψ ∈ cptSet k n ↔ Ψ ∈ ucpSet n k :=
    (mem_ucpSet_iff_linearDual_mem_cptSet Ψ).symm
  have hdual_symm_mem_iff (Ψ : CStarMatrix k k ℂ →L[ℂ] CStarMatrix n n ℂ) :
      dualEquiv.symm Ψ ∈ ucpSet n k ↔ Ψ ∈ cptSet k n := by
    rw [← hdual_mem_iff, LinearEquiv.apply_symm_apply]
  have hext_iff : Φ ∈ (ucpSet n k).extremePoints ℝ ↔
      dualEquiv Φ ∈ (cptSet k n).extremePoints ℝ := by
    refine ⟨fun hext ↦ mem_extremePoints.mpr ⟨(hdual_mem_iff Φ).mpr hext.1, ?_⟩,
      fun hext ↦ mem_extremePoints.mpr ⟨(hdual_mem_iff Φ).mp hext.1, ?_⟩⟩
    · rintro Ψ₁ hΨ₁ Ψ₂ hΨ₂ ⟨a, b, ha, hb, hab, hcomb⟩
      have hseg := (mem_extremePoints.mp hext).2
        (dualEquiv.symm Ψ₁) ((hdual_symm_mem_iff Ψ₁).mpr hΨ₁)
        (dualEquiv.symm Ψ₂) ((hdual_symm_mem_iff Ψ₂).mpr hΨ₂)
        ⟨a, b, ha, hb, hab, by
          rw [← map_smul, ← map_smul, ← map_add, hcomb, LinearEquiv.symm_apply_apply]⟩
      exact ⟨dualEquiv.symm.injective
          (hseg.1.trans (LinearEquiv.symm_apply_apply dualEquiv Φ).symm),
        dualEquiv.symm.injective
          (hseg.2.trans (LinearEquiv.symm_apply_apply dualEquiv Φ).symm)⟩
    · rintro Φ₁ hΦ₁ Φ₂ hΦ₂ ⟨a, b, ha, hb, hab, hcomb⟩
      have hseg := (mem_extremePoints.mp hext).2
        (dualEquiv Φ₁) ((hdual_mem_iff Φ₁).mpr hΦ₁)
        (dualEquiv Φ₂) ((hdual_mem_iff Φ₂).mpr hΦ₂)
        ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
      exact ⟨dualEquiv.injective hseg.1, dualEquiv.injective hseg.2⟩
  have hdual_mem : dualEquiv Φ ∈ cptSet k n :=
    (mem_ucpSet_iff_linearDual_mem_cptSet Φ).mp hΦ
  have hdual_eq : (dualEquiv Φ).toLinearMap =
      (CStarMatrix.schrodingerKrausMap fun s ↦ (E s).conjTranspose).toLinearMap := by
    ext X i j
    change linearDual Φ.toLinearMap X i j = _
    rw [hE_eq, linearDual_toLinearMap, dual_schrodingerKrausMap]
  have hE_adj_li : LinearIndependent ℂ fun s ↦ (E s).conjTranspose := by
    rw [Fintype.linearIndependent_iff] at hE_li ⊢
    intro g hg
    have hstar := hE_li (fun s ↦ star (g s)) (by
      apply CStarMatrix.ofMatrix.symm.injective
      have h1 : ∑ s : ι, g s • (CStarMatrix.ofMatrix.symm (E s))ᴴ = 0 := by
        ext a b
        have h := congrArg (fun M : CStarMatrix n k ℂ ↦ M a b) hg
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.zero_apply] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        exact h
      have hconj := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose] at hconj
      exact hconj)
    intro s
    exact star_eq_zero.mp (hstar s)
  rw [hext_iff, mem_extremePoints_cptSet_iff hdual_mem hE_adj_li hdual_eq]
  have hconj_eq :
      (fun p : ι × ι ↦ ((E p.1).conjTranspose).conjTranspose * (E p.2).conjTranspose) =
        (fun p : ι × ι ↦ E p.1 * (E p.2).conjTranspose) := by
    funext p
    have h1 : ((E p.1).conjTranspose).conjTranspose = E p.1 := by
      apply CStarMatrix.ofMatrix.symm.injective
      exact Matrix.conjTranspose_conjTranspose _
    rw [h1]
  rw [hconj_eq]

end ExtremeUCP

/-! ### Extreme points of `UCPT(X)` (Theorem 2.18 / Landau–Streater / Watrous Theorem 4.21) -/

section ExtremeUCPT

/-- Theorem 2.18 (`\label{theorem: characterization of extreme points for ucpt}`,
Landau–Streater 1993 / Watrous Theorem 4.21): let $\varepsilon \in UCPT(X)$ have linearly
independent operation elements $(E_k)_k$. Then $\varepsilon$ is an extreme point of $UCPT(X)$ if
and only if $(E_k^\dagger E_l \oplus E_l E_k^\dagger)_{k, l}$ is linearly independent in
$\End(X) \times \End(X)$. -/
theorem mem_extremePoints_ucptEndSet_iff {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n]
    {Φ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ}
    (hΦ : Φ ∈ ucptEndSet n)
    {E : ι → CStarMatrix n n ℂ}
    (hE_li : LinearIndependent ℂ E)
    (hE_eq : Φ.toLinearMap = (CStarMatrix.schrodingerKrausMap E).toLinearMap) :
    Φ ∈ (ucptEndSet n).extremePoints ℝ ↔
      LinearIndependent ℂ fun p : ι × ι ↦
        ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose) := by
  classical
  have hsum_tp : ∑ s : ι, (E s).conjTranspose * E s = 1 := by
    have htp := (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ.2).2
    rw [hE_eq] at htp
    exact (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff E).mp htp
  have hPhi1 : Φ 1 = 1 := by
    obtain ⟨ψ, hψ_eq, hψ_one⟩ := hΦ.1
    have h := congrFun (congrArg DFunLike.coe hψ_eq) (1 : CStarMatrix n n ℂ)
    change ψ 1 = _ at h
    rw [hψ_one] at h
    exact h.symm
  have hsum_unital : ∑ s : ι, E s * (E s).conjTranspose = 1 := by
    have hE1 : Φ 1 = (CStarMatrix.schrodingerKrausMap E).toLinearMap 1 :=
      congrFun (congrArg DFunLike.coe hE_eq) (1 : CStarMatrix n n ℂ)
    rw [hPhi1] at hE1
    simpa [CStarMatrix.schrodingerKrausMap_apply] using hE1.symm
  refine ⟨fun hext ↦ ?_, fun hli ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc1 : ∑ s : ι, ∑ t : ι, c (s, t) • ((E s).conjTranspose * E t) = 0 := by
      have h := congrArg Prod.fst hc
      simp only [Prod.fst_sum, Prod.fst_zero, Fintype.sum_prod_type] at h
      exact h
    have hc2 : ∑ s : ι, ∑ t : ι, c (s, t) • (E t * (E s).conjTranspose) = 0 := by
      have h := congrArg Prod.snd hc
      simp only [Prod.snd_sum, Prod.snd_zero, Fintype.sum_prod_type] at h
      exact h
    let C : Matrix ι ι ℂ := Matrix.of fun s t ↦ c (s, t)
    obtain ⟨H, K, hH, hK, hdecomp⟩ := hermitian_decomp C
    have hH_formula (s t : ι) : H s t = (1 / 2 : ℂ) * (C s t + star (C t s)) := by
      have h1 := hdecomp s t
      have h2 := congrArg star (hdecomp t s)
      have hHst : star (H t s) = H s t := congrFun (congrFun hH s) t
      have hKst : star (K t s) = K s t := congrFun (congrFun hK s) t
      rw [star_add, star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def,
        hHst, hKst] at h2
      calc H s t = (1 / 2 : ℂ) * ((H s t + Complex.I * K s t) +
            (H s t + K s t * -Complex.I)) := by ring
        _ = (1 / 2 : ℂ) * (C s t + star (C t s)) := by rw [← h1, ← h2]
    have hc1_star : ∑ s : ι, ∑ t : ι, star (c (t, s)) • ((E s).conjTranspose * E t) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      have h1 : ∑ s : ι, ∑ t : ι, c (s, t) •
          ((CStarMatrix.ofMatrix.symm (E s))ᴴ * CStarMatrix.ofMatrix.symm (E t)) = 0 := by
        ext a b
        have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hc1
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.zero_apply] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        exact h
      have hconj := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul] at hconj
      rw [Finset.sum_comm] at hconj
      refine Eq.trans ?_ hconj
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      change star (c (t, s)) • ((CStarMatrix.ofMatrix.symm (E s))ᴴ *
          CStarMatrix.ofMatrix.symm (E t)) =
        star (c (t, s)) • ((CStarMatrix.ofMatrix.symm (E t))ᴴ *
          CStarMatrix.ofMatrix.symm (E s))ᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hc2_star : ∑ s : ι, ∑ t : ι, star (c (t, s)) • (E t * (E s).conjTranspose) = 0 := by
      apply CStarMatrix.ofMatrix.symm.injective
      have h1 : ∑ s : ι, ∑ t : ι, c (s, t) •
          (CStarMatrix.ofMatrix.symm (E t) * (CStarMatrix.ofMatrix.symm (E s))ᴴ) = 0 := by
        ext a b
        have h := congrArg (fun M : CStarMatrix n n ℂ ↦ M a b) hc2
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.zero_apply] at h
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
        exact h
      have hconj := congrArg Matrix.conjTranspose h1
      simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul] at hconj
      rw [Finset.sum_comm] at hconj
      refine Eq.trans ?_ hconj
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      change star (c (t, s)) • (CStarMatrix.ofMatrix.symm (E t) *
          (CStarMatrix.ofMatrix.symm (E s))ᴴ) =
        star (c (t, s)) • (CStarMatrix.ofMatrix.symm (E s) *
          (CStarMatrix.ofMatrix.symm (E t))ᴴ)ᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hH_tp : ∑ s : ι, ∑ t : ι, H s t • ((E s).conjTranspose * E t) = 0 := by
      calc ∑ s : ι, ∑ t : ι, H s t • ((E s).conjTranspose * E t)
          = ∑ s : ι, ∑ t : ι, ((1 / 2 : ℂ) * (c (s, t) + star (c (t, s)))) •
              ((E s).conjTranspose * E t) := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hH_formula s t]; rfl
        _ = (1 / 2 : ℂ) •
              ((∑ s : ι, ∑ t : ι, c (s, t) • ((E s).conjTranspose * E t)) +
               (∑ s : ι, ∑ t : ι, star (c (t, s)) • ((E s).conjTranspose * E t))) := by
            simp only [mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        _ = 0 := by rw [hc1, hc1_star, add_zero, smul_zero]
    have hH_un : ∑ s : ι, ∑ t : ι, H s t • (E t * (E s).conjTranspose) = 0 := by
      calc ∑ s : ι, ∑ t : ι, H s t • (E t * (E s).conjTranspose)
          = ∑ s : ι, ∑ t : ι, ((1 / 2 : ℂ) * (c (s, t) + star (c (t, s)))) •
              (E t * (E s).conjTranspose) := by
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
            rw [hH_formula s t]; rfl
        _ = (1 / 2 : ℂ) •
              ((∑ s : ι, ∑ t : ι, c (s, t) • (E t * (E s).conjTranspose)) +
               (∑ s : ι, ∑ t : ι, star (c (t, s)) • (E t * (E s).conjTranspose))) := by
            simp only [mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        _ = 0 := by rw [hc2, hc2_star, add_zero, smul_zero]
    have hK_tp : ∑ s : ι, ∑ t : ι, K s t • ((E s).conjTranspose * E t) = 0 := by
      have hH_expanded :
          ∑ s : ι, ∑ t : ι, (H s t + Complex.I * K s t) • ((E s).conjTranspose * E t) = 0 := by
        refine Eq.trans ?_ hc1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← hdecomp s t]; rfl
      simp only [add_smul, Finset.sum_add_distrib] at hH_expanded
      rw [hH_tp, zero_add] at hH_expanded
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hsmul : ∑ s : ι, ∑ t : ι, K s t • ((E s).conjTranspose * E t) =
          Complex.I⁻¹ • ∑ s : ι, ∑ t : ι, (Complex.I * K s t) • ((E s).conjTranspose * E t) := by
        simp only [Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ hI]
      rw [hsmul, hH_expanded, smul_zero]
    have hK_un : ∑ s : ι, ∑ t : ι, K s t • (E t * (E s).conjTranspose) = 0 := by
      have hH_expanded :
          ∑ s : ι, ∑ t : ι, (H s t + Complex.I * K s t) • (E t * (E s).conjTranspose) = 0 := by
        refine Eq.trans ?_ hc2
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← hdecomp s t]; rfl
      simp only [add_smul, Finset.sum_add_distrib] at hH_expanded
      rw [hH_un, zero_add] at hH_expanded
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hsmul : ∑ s : ι, ∑ t : ι, K s t • (E t * (E s).conjTranspose) =
          Complex.I⁻¹ • ∑ s : ι, ∑ t : ι, (Complex.I * K s t) • (E t * (E s).conjTranspose) := by
        simp only [Finset.smul_sum, smul_smul, inv_mul_cancel_left₀ hI]
      rw [hsmul, hH_expanded, smul_zero]
    have hM_zero (M : Matrix ι ι ℂ) (hM : M.IsHermitian)
        (hM_tp : ∑ s : ι, ∑ t : ι, M s t • ((E s).conjTranspose * E t) = 0)
        (hM_un : ∑ s : ι, ∑ t : ι, M s t • (E t * (E s).conjTranspose) = 0) : M = 0 := by
      obtain ⟨δ, hδ_pos, hP1, hP2⟩ := exists_posSemidef_perturbation hM
      obtain ⟨B₁, hB₁⟩ := exists_conjTranspose_mul_self_of_posSemidef hP1
      obtain ⟨B₂, hB₂⟩ := exists_conjTranspose_mul_self_of_posSemidef hP2
      let F₁ : ι → CStarMatrix n n ℂ := fun r ↦ ∑ s : ι, B₁ r s • E s
      let F₂ : ι → CStarMatrix n n ℂ := fun r ↦ ∑ s : ι, B₂ r s • E s
      let Φ₁ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ :=
        LinearMap.toContinuousLinearMap (CStarMatrix.schrodingerKrausMap F₁).toLinearMap
      let Φ₂ : CStarMatrix n n ℂ →L[ℂ] CStarMatrix n n ℂ :=
        LinearMap.toContinuousLinearMap (CStarMatrix.schrodingerKrausMap F₂).toLinearMap
      have hΦ₁_eq (X : CStarMatrix n n ℂ) :
          Φ₁ X = Φ X + (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) := by
        change (CStarMatrix.schrodingerKrausMap F₁) X = _
        rw [CStarMatrix.schrodingerKrausMap_apply, schrodingerKraus_matrix_action B₁ E X, hB₁]
        have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
          congrFun (congrArg DFunLike.coe hE_eq) X
        rw [hΦX]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
          mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hΦ₂_eq (X : CStarMatrix n n ℂ) :
          Φ₂ X = Φ X - (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) := by
        change (CStarMatrix.schrodingerKrausMap F₂) X = _
        rw [CStarMatrix.schrodingerKrausMap_apply, schrodingerKraus_matrix_action B₂ E X, hB₂]
        have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
          congrFun (congrArg DFunLike.coe hE_eq) X
        rw [hΦX]
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
          mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts; simp [hts]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hM_un_swap : ∑ s : ι, ∑ t : ι, M t s • (E s * 1 * (E t).conjTranspose) = 0 := by
        simp only [mul_one]
        rw [Finset.sum_comm]
        exact hM_un
      have hΦ₁_mem : Φ₁ ∈ ucptEndSet n := by
        refine ⟨⟨CStarMatrix.schrodingerKrausMap F₁, rfl, ?_⟩, ?_⟩
        · change Φ₁ 1 = 1
          rw [hΦ₁_eq 1, hPhi1, hM_un_swap, smul_zero, add_zero]
        · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
          refine ⟨⟨CStarMatrix.schrodingerKrausMap F₁, rfl⟩, ?_⟩
          change QuantumInformation.IsTracePreserving
            (CStarMatrix.schrodingerKrausMap F₁).toLinearMap
          rw [QuantumInformation.isTracePreserving_schrodingerKrausMap_iff,
            dual_kraus_matrix_action B₁ E, hB₁]
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
            mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hM_tp, smul_zero, add_zero]
          have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
              ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [Ne.symm hts]
            · intro h; exact absurd (Finset.mem_univ s) h
          rw [hdiag, hsum_tp]
      have hΦ₂_mem : Φ₂ ∈ ucptEndSet n := by
        refine ⟨⟨CStarMatrix.schrodingerKrausMap F₂, rfl, ?_⟩, ?_⟩
        · change Φ₂ 1 = 1
          rw [hΦ₂_eq 1, hPhi1, hM_un_swap, smul_zero, sub_zero]
        · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
          refine ⟨⟨CStarMatrix.schrodingerKrausMap F₂, rfl⟩, ?_⟩
          change QuantumInformation.IsTracePreserving
            (CStarMatrix.schrodingerKrausMap F₂).toLinearMap
          rw [QuantumInformation.isTracePreserving_schrodingerKrausMap_iff,
            dual_kraus_matrix_action B₂ E, hB₂]
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_smul,
            mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hM_tp, smul_zero, sub_zero]
          have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
              ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [Ne.symm hts]
            · intro h; exact absurd (Finset.mem_univ s) h
          rw [hdiag, hsum_tp]
      have hmid : (1 / 2 : ℝ) • Φ₁ + (1 / 2 : ℝ) • Φ₂ = Φ := by
        ext X a b
        have h1 := congrArg (fun Y : CStarMatrix n n ℂ ↦ Y a b) (hΦ₁_eq X)
        have h2 := congrArg (fun Y : CStarMatrix n n ℂ ↦ Y a b) (hΦ₂_eq X)
        simp only [add_apply, smul_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          CStarMatrix.sub_apply, Complex.real_smul] at h1 h2 ⊢
        rw [h1, h2]
        push_cast
        ring
      have hΦ₁_eq_Φ : Φ₁ = Φ :=
        (mem_extremePoints_iff_left.mp hext).2 Φ₁ hΦ₁_mem Φ₂ hΦ₂_mem
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have hMt0 : Mᵀ = 0 := by
        refine eq_zero_of_sum_smul_kraus_mul_conjTranspose_eq_zero hE_li fun X ↦ ?_
        have hX1 := congrFun (congrArg DFunLike.coe hΦ₁_eq_Φ) X
        rw [hΦ₁_eq X] at hX1
        have hX0 : (δ : ℂ) • ∑ s : ι, ∑ t : ι, M t s • (E s * X * (E t).conjTranspose) = 0 := by
          have hsub := congrArg (· - Φ X) hX1
          simpa using hsub
        have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
        have hzero := congrArg (fun Y ↦ (δ : ℂ)⁻¹ • Y) hX0
        rw [smul_smul, inv_mul_cancel₀ hδC, one_smul, smul_zero] at hzero
        simpa [Matrix.transpose_apply] using hzero
      ext s t
      exact congrFun (congrFun hMt0 t) s
    have hH0 := hM_zero H hH hH_tp hH_un
    have hK0 := hM_zero K hK hK_tp hK_un
    rintro ⟨s, t⟩
    have hcst : c (s, t) = C s t := rfl
    rw [hcst, hdecomp s t, hH0, hK0]
    simp
  · have hleft : ∀ Ψ₁ ∈ ucptEndSet n, ∀ Ψ₂ ∈ ucptEndSet n,
        ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • Ψ₁ + b • Ψ₂ = Φ → Ψ₁ = Φ := by
      intro Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab hcomb
      obtain ⟨A, hA_act, hA_tp, hA_un⟩ := exists_coeff_matrix_of_convex_combo
        (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ₁.2).1
        (mem_cptSet_iff_mem_cpSet_and_isTracePreserving.mp hΦ₂.2).1
        ha hb hcomb hE_eq
      have htp₁ : LinearMap.toContinuousLinearMap (linearDual Φ₁.toLinearMap) 1 = 1 := by
        obtain ⟨ψ, hψ_eq, hψ_one⟩ := (mem_cptSet_iff_linearDual_mem_ucpSet Φ₁).mp hΦ₁.2
        have h1 := congrFun (congrArg DFunLike.coe hψ_eq) (1 : CStarMatrix n n ℂ)
        change ψ 1 = _ at h1
        rw [hψ_one] at h1
        exact h1.symm
      have hun₁ : Φ₁ 1 = 1 := by
        obtain ⟨ψ, hψ_eq, hψ_one⟩ := hΦ₁.1
        have h1 := congrFun (congrArg DFunLike.coe hψ_eq) (1 : CStarMatrix n n ℂ)
        change ψ 1 = _ at h1
        rw [hψ_one] at h1
        exact h1.symm
      rw [htp₁] at hA_tp
      rw [hun₁] at hA_un
      have hdiff : ∑ p : ι × ι, (A p.1 p.2 - (if p.1 = p.2 then (1 : ℂ) else 0)) •
          ((E p.1).conjTranspose * E p.2, E p.2 * (E p.1).conjTranspose) = 0 := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_sub, Prod.fst_zero,
            Fintype.sum_prod_type, sub_smul, Finset.sum_sub_distrib]
          rw [hA_tp, ← hsum_tp]
          have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
              ((E s).conjTranspose * E t) = ∑ s : ι, (E s).conjTranspose * E s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [Ne.symm hts]
            · intro h; exact absurd (Finset.mem_univ s) h
          rw [hdiag, sub_self]
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero,
            Fintype.sum_prod_type, sub_smul, Finset.sum_sub_distrib]
          rw [hA_un, ← hsum_unital]
          have hdiag : ∑ s : ι, ∑ t : ι, (if s = t then (1 : ℂ) else 0) •
              (E t * (E s).conjTranspose) = ∑ s : ι, E s * (E s).conjTranspose := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts; simp [Ne.symm hts]
            · intro h; exact absurd (Finset.mem_univ s) h
          rw [hdiag, sub_self]
      have hA_eq : ∀ s t : ι, A s t = if s = t then 1 else 0 := by
        have h0 := Fintype.linearIndependent_iff.mp hli _ hdiff
        intro s t
        exact sub_eq_zero.mp (h0 (s, t))
      ext X a' b'
      rw [hA_act X]
      have hΦX : Φ X = ∑ s : ι, E s * X * (E s).conjTranspose :=
        congrFun (congrArg DFunLike.coe hE_eq) X
      rw [hΦX]
      simp only [CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · simp [hA_eq s s]
      · intro t _ hts; simp [hA_eq t s, hts]
      · intro h; exact absurd (Finset.mem_univ s) h
    refine mem_extremePoints.mpr ⟨hΦ, ?_⟩
    rintro Φ₁ hΦ₁ Φ₂ hΦ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨hleft Φ₁ hΦ₁ Φ₂ hΦ₂ a b ha hb hab hcomb,
      hleft Φ₂ hΦ₂ Φ₁ hΦ₁ b a hb ha (by linarith) (by rw [add_comm]; exact hcomb)⟩

end ExtremeUCPT

end Papers.arxiv_2305_05795
