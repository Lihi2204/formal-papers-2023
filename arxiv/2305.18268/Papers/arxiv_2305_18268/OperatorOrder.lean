module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford M. Neal, Jeffrey S. Rosenthal,
   "Efficiency of reversible MCMC methods: elementary derivations and applications to composite
   methods", arXiv:2305.18268, https://arxiv.org/abs/2305.18268, DOI:
   https://doi.org/10.1017/jpr.2024.48. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18268.SpectralCalculus

/-!
# Efficiency Dominance Equivalences and Elementary Operator-Monotone Inverse Proof

Formalization of Sections 8 (`sec-effequivproof`) and 4 (`sec-equiv`) of Neal and Rosenthal
(`arXiv:2305.18268`), establishing the elementary spectral proof of operator-antitone inversion
and the characterizations of efficiency dominance on reversible irreducible Markov chains:

- `Papers.arxiv_2305_18268.Zlemma`: congruence monotonicity
  $\langle f, X f \rangle \le \langle f, Y f \rangle \implies
  \langle f, Z X Z f \rangle \le \langle f, Z Y Z f \rangle$
  for self-adjoint $Z$ (Lemma `\ref{Zlemma}`).
- `Papers.arxiv_2305_18268.IsStrictlyPositiveOp`, `Papers.arxiv_2305_18268.symmSqrt`,
  `Papers.arxiv_2305_18268.symmInvSqrt`: strictly positive self-adjoint operators and their
  spectral square roots $K^{1/2}, K^{-1/2}$.
- `Papers.arxiv_2305_18268.inverselemmaoneway`,
  `Papers.arxiv_2305_18268.not_pointwise_inverselemmaoneway`,
  `Papers.arxiv_2305_18268.inverselemma`: elementary spectral proof that
  $J \le K \iff K^{-1} \le J^{-1}$ for strictly positive self-adjoint operators
  (Lemmas `\ref{inverselemmaoneway}` and `\ref{inverselemma}`), together with the $2 \times 2$
  diagonal counterexample showing the inequality does not hold pointwise for a single vector $f$.
- `Papers.arxiv_2305_18268.pinvprop`: resolvent characterization of efficiency dominance via
  $P(I - P)^{-1} \le Q(I - Q)^{-1}$ on $L^2_0(\pi)$ (Proposition `\ref{pinvprop}`).
- `Papers.arxiv_2305_18268.effequivlemma`: equivalence of
  $\langle f, P(I - P)^{-1} f \rangle_\pi \le \langle f, Q(I - Q)^{-1} f \rangle_\pi$ and
  $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$ on $L^2_0(\pi)$
  (Lemma `\ref{effequivlemma}`).
- `Papers.arxiv_2305_18268.linprop` and `Papers.arxiv_2305_18268.linprop_iff_fullSpace`:
  equivalence of efficiency dominance with covariance dominance
  $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$
  (Theorem `\ref{linprop}` and full-space remark).
- `Papers.arxiv_2305_18268.poslemma`: positive semidefiniteness of a self-adjoint matrix $J$
  in $L^2(\pi)$ iff $J$ (equivalently $D J$) has all non-negative eigenvalues
  (Lemma `\ref{poslemma}`).
- `Papers.arxiv_2305_18268.eigenthm` and `Papers.arxiv_2305_18268.eigenthm_iff_op_eigenvalues`:
  efficiency dominance iff $Q - P$ (equivalently $D(Q - P)$) has all non-negative eigenvalues
  (Theorem `\ref{eigenthm}`).
- `Papers.arxiv_2305_18268.partialord_refl`, `Papers.arxiv_2305_18268.partialord_antisymm`,
  `Papers.arxiv_2305_18268.partialord_trans`, and
  `Papers.arxiv_2305_18268.not_antisymm_without_reversible`: partial-order properties of
  efficiency dominance on reversible irreducible chains (Theorem `\ref{partialord}`) and the
  3-state non-reversible cycle counterexample to antisymmetry.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 8
(lines 1586–1807) and Section 4 (lines 691–869):
- Lemma `\ref{Zlemma}` (lines 1589–1596): `Zlemma`.
- Lemma `\ref{inverselemmaoneway}` (lines 1621–1630): `inverselemmaoneway`.
- Diagonal $2 \times 2$ counterexample (lines 1688–1691): `not_pointwise_inverselemmaoneway`.
- Lemma `\ref{inverselemma}` (lines 1739–1745): `inverselemma`.
- Proposition `\ref{pinvprop}` (lines 697–705): `pinvprop`.
- Lemma `\ref{effequivlemma}` (lines 709–717, proof lines 1781–1807): `effequivlemma`.
- Theorem `\ref{linprop}` (lines 735–743, remark lines 745–750): `linprop`,
  `linprop_iff_fullSpace`.
- Lemma `\ref{poslemma}` (lines 766–772): `poslemma`.
- Theorem `\ref{eigenthm}` (lines 800–806): `eigenthm`, `eigenthm_iff_op_eigenvalues`.
- Theorem `\ref{partialord}` (lines 832–847, remark lines 861–869): `partialord_refl`,
  `partialord_antisymm`, `partialord_trans`, `not_antisymm_without_reversible`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section Section8OperatorInversion

/-- **Lemma (`\label{Zlemma}`, lines 1589–1596)**:
If $X, Y, Z$ are linear operators on a real inner product space $\mathcal{V}$ with $Z$
self-adjoint and $\langle f, X f \rangle \le \langle f, Y f \rangle$ for all $f \in \mathcal{V}$,
then $\langle f, Z X Z f \rangle \le \langle f, Z Y Z f \rangle$ for all $f \in \mathcal{V}$. -/
theorem Zlemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y Z : E →ₗ[ℝ] E} (hZ : Z.IsSymmetric)
    (hXY : ∀ f : E, ⟪f, X f⟫_ℝ ≤ ⟪f, Y f⟫_ℝ) (f : E) :
    ⟪f, (Z.comp (X.comp Z)) f⟫_ℝ ≤ ⟪f, (Z.comp (Y.comp Z)) f⟫_ℝ := by
  calc ⟪f, (Z.comp (X.comp Z)) f⟫_ℝ
      = ⟪f, Z (X (Z f))⟫_ℝ := rfl
    _ = ⟪Z f, X (Z f)⟫_ℝ := (hZ f (X (Z f))).symm
    _ ≤ ⟪Z f, Y (Z f)⟫_ℝ := hXY (Z f)
    _ = ⟪f, Z (Y (Z f))⟫_ℝ := hZ f (Y (Z f))
    _ = ⟪f, (Z.comp (Y.comp Z)) f⟫_ℝ := rfl

/-- A linear operator $J$ on a real inner product space is **strictly positive** if
$\langle f, J f \rangle > 0$ for every nonzero $f$ (Section 8, lines 1613–1615). -/
def IsStrictlyPositiveOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →ₗ[ℝ] E) : Prop :=
  ∀ f : E, f ≠ 0 → 0 < ⟪f, J f⟫_ℝ

/-- On a finite-dimensional real inner product space, a self-adjoint operator $J$ is strictly
positive if and only if all of its eigenvalues are strictly positive
(Section 8, lines 1616–1620). -/
theorem isStrictlyPositiveOp_iff_eigenvalues_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : E →ₗ[ℝ] E} (hJ : J.IsSymmetric) :
    IsStrictlyPositiveOp J ↔
      ∀ i : Fin (Module.finrank ℝ E), 0 < hJ.eigenvalues rfl i := by
  let b := hJ.eigenvectorBasis rfl
  refine ⟨fun hpos i ↦ ?_, fun hev f hf ↦ ?_⟩
  · have hne : b i ≠ 0 := by
      intro h0
      have hnorm := b.orthonormal.1 i
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have h1 := hpos (b i) hne
    rw [hJ.apply_eigenvectorBasis rfl i, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  · rw [isSymmetric_inner_self_eq_sum rfl hJ f]
    have hex : ∃ i : Fin (Module.finrank ℝ E), b.repr f i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hf
      rw [← b.sum_repr f]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hev i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hev i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Spectral square root $K^{1/2}$ of a self-adjoint operator $K$. -/
noncomputable def symmSqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : E →ₗ[ℝ] E} (hK : K.IsSymmetric) : E →ₗ[ℝ] E :=
  symmOpFunc hK Real.sqrt

/-- Spectral inverse square root $K^{-1/2}$ of a self-adjoint operator $K$. -/
noncomputable def symmInvSqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : E →ₗ[ℝ] E} (hK : K.IsSymmetric) : E →ₗ[ℝ] E :=
  symmOpFunc hK (fun x ↦ (Real.sqrt x)⁻¹)

section SpectralSqrtAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : E →ₗ[ℝ] E} (hK : K.IsSymmetric)

theorem isSymmetric_symmSqrt : (symmSqrt hK).IsSymmetric :=
  isSymmetric_symmOpFunc hK Real.sqrt

theorem isSymmetric_symmInvSqrt : (symmInvSqrt hK).IsSymmetric :=
  isSymmetric_symmOpFunc hK _

theorem symmSqrt_comp_symmSqrt (hK_pos : IsStrictlyPositiveOp K) :
    (symmSqrt hK).comp (symmSqrt hK) = K := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  calc (symmSqrt hK).comp (symmSqrt hK)
      = symmOpFunc hK (fun x ↦ Real.sqrt x * Real.sqrt x) :=
        (symmOpFunc_mul hK Real.sqrt Real.sqrt).symm
    _ = symmOpFunc hK id :=
        symmOpFunc_congr hK fun i ↦ Real.mul_self_sqrt (hev i).le
    _ = K := symmOpFunc_id_eq_self hK

theorem symmInvSqrt_comp_symmInvSqrt (hK_pos : IsStrictlyPositiveOp K) :
    (symmInvSqrt hK).comp (symmInvSqrt hK) = symmInv hK := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  calc (symmInvSqrt hK).comp (symmInvSqrt hK)
      = symmOpFunc hK (fun x ↦ (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹) :=
        (symmOpFunc_mul hK _ _).symm
    _ = symmOpFunc hK (fun x ↦ x⁻¹) := by
        refine symmOpFunc_congr hK fun i ↦ ?_
        rw [← mul_inv, Real.mul_self_sqrt (hev i).le]

theorem symmSqrt_comp_symmInvSqrt (hK_pos : IsStrictlyPositiveOp K) :
    (symmSqrt hK).comp (symmInvSqrt hK) = LinearMap.id := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  calc (symmSqrt hK).comp (symmInvSqrt hK)
      = symmOpFunc hK (fun x ↦ Real.sqrt x * (Real.sqrt x)⁻¹) :=
        (symmOpFunc_mul hK _ _).symm
    _ = LinearMap.id :=
        symmOpFunc_eq_id_of_eq_one hK fun i ↦
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev i)).ne'

theorem symmInvSqrt_comp_symmSqrt (hK_pos : IsStrictlyPositiveOp K) :
    (symmInvSqrt hK).comp (symmSqrt hK) = LinearMap.id := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  calc (symmInvSqrt hK).comp (symmSqrt hK)
      = symmOpFunc hK (fun x ↦ (Real.sqrt x)⁻¹ * Real.sqrt x) :=
        (symmOpFunc_mul hK _ _).symm
    _ = LinearMap.id :=
        symmOpFunc_eq_id_of_eq_one hK fun i ↦
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev i)).ne'

theorem isStrictlyPositiveOp_symmInv (hK_pos : IsStrictlyPositiveOp K) :
    IsStrictlyPositiveOp (symmInv hK) := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  rw [isStrictlyPositiveOp_iff_eigenvalues_pos (isSymmetric_symmInv hK)]
  intro i
  let b_inv := (isSymmetric_symmInv hK).eigenvectorBasis rfl i
  let ev_inv := (isSymmetric_symmInv hK).eigenvalues rfl i
  have h1 : symmInv hK b_inv = ev_inv • b_inv :=
    (isSymmetric_symmInv hK).apply_eigenvectorBasis rfl i
  have h2 := congrFun (congrArg DFunLike.coe
    (comp_symmInv_eq_id hK fun j ↦ (hev j).ne')) b_inv
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  change K (symmInv hK b_inv) = b_inv at h2
  rw [h1, map_smul] at h2
  have hne : b_inv ≠ 0 := by
    intro h0
    have hnorm := ((isSymmetric_symmInv hK).eigenvectorBasis rfl).orthonormal.1 i
    change ‖b_inv‖ = 1 at hnorm
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hpos : 0 < ⟪b_inv, K b_inv⟫_ℝ := hK_pos b_inv hne
  have hprod_pos : 0 < ev_inv * ⟪b_inv, K b_inv⟫_ℝ := by
    rw [← inner_smul_right, h2, real_inner_self_eq_norm_sq,
      ((isSymmetric_symmInv hK).eigenvectorBasis rfl).orthonormal.1 i]
    norm_num
  exact pos_of_mul_pos_left hprod_pos hpos.le

theorem symmInv_symmInv (hK_pos : IsStrictlyPositiveOp K) :
    symmInv (isSymmetric_symmInv hK) = K := by
  have hev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  have hev_inv := (isStrictlyPositiveOp_iff_eigenvalues_pos (isSymmetric_symmInv hK)).mp
    (isStrictlyPositiveOp_symmInv hK hK_pos)
  exact right_inv_unique_of_finiteDimensional
    (comp_symmInv_eq_id (isSymmetric_symmInv hK) fun i ↦ (hev_inv i).ne')
    (symmInv_comp_eq_id hK fun i ↦ (hev i).ne')

end SpectralSqrtAPI

/-- **Lemma (`\label{inverselemmaoneway}`, lines 1621–1630)**:
If $J$ and $K$ are strictly positive self-adjoint operators on a finite-dimensional real inner
product space $\mathcal{V}$, and $\langle f, J f \rangle \le \langle f, K f \rangle$ for all
$f \in \mathcal{V}$, then $\langle f, K^{-1} f \rangle \le \langle f, J^{-1} f \rangle$ for all
$f \in \mathcal{V}$. -/
theorem inverselemmaoneway {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J K : E →ₗ[ℝ] E} (hJ : J.IsSymmetric) (hK : K.IsSymmetric)
    (hJ_pos : IsStrictlyPositiveOp J) (hK_pos : IsStrictlyPositiveOp K)
    (hJK : ∀ f : E, ⟪f, J f⟫_ℝ ≤ ⟪f, K f⟫_ℝ) (f : E) :
    ⟪f, (symmInv hK) f⟫_ℝ ≤ ⟪f, (symmInv hJ) f⟫_ℝ := by
  have hJ_ev := (isStrictlyPositiveOp_iff_eigenvalues_pos hJ).mp hJ_pos
  have hK_ev := (isStrictlyPositiveOp_iff_eigenvalues_pos hK).mp hK_pos
  let K_half := symmSqrt hK
  let K_ihalf := symmInvSqrt hK
  let A : E →ₗ[ℝ] E := K_ihalf.comp (J.comp K_ihalf)
  let B : E →ₗ[ℝ] E := K_half.comp ((symmInv hJ).comp K_half)
  have hA_symm : A.IsSymmetric :=
    isSymmetric_comp_comp hJ (isSymmetric_symmInvSqrt hK)
  have hA_pos : IsStrictlyPositiveOp A := by
    intro g hg
    have hKig : K_ihalf g ≠ 0 := by
      intro h0
      have h1 := congrFun (congrArg DFunLike.coe (symmSqrt_comp_symmInvSqrt hK hK_pos)) g
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      change K_half (K_ihalf g) = g at h1
      rw [h0, map_zero] at h1
      exact hg h1.symm
    calc 0 < ⟪K_ihalf g, J (K_ihalf g)⟫_ℝ := hJ_pos (K_ihalf g) hKig
      _ = ⟪g, K_ihalf (J (K_ihalf g))⟫_ℝ := isSymmetric_symmInvSqrt hK g (J (K_ihalf g))
      _ = ⟪g, A g⟫_ℝ := rfl
  have hA_le_one : ∀ g : E, ⟪g, A g⟫_ℝ ≤ ⟪g, g⟫_ℝ := by
    intro g
    have hZ : ⟪g, A g⟫_ℝ ≤ ⟪g, (K_ihalf.comp (K.comp K_ihalf)) g⟫_ℝ :=
      Zlemma (isSymmetric_symmInvSqrt hK) hJK g
    have hK_id : K_ihalf.comp (K.comp K_ihalf) = LinearMap.id := by
      calc K_ihalf.comp (K.comp K_ihalf)
          = K_ihalf.comp (((symmSqrt hK).comp (symmSqrt hK)).comp K_ihalf) := by
            rw [symmSqrt_comp_symmSqrt hK hK_pos]
        _ = (K_ihalf.comp K_half).comp (K_half.comp K_ihalf) := by
            ext x; rfl
        _ = LinearMap.id := by
            rw [symmInvSqrt_comp_symmSqrt hK hK_pos, symmSqrt_comp_symmInvSqrt hK hK_pos]
            ext x; rfl
    rw [hK_id, LinearMap.id_apply] at hZ
    exact hZ
  have hA_ev := (isStrictlyPositiveOp_iff_eigenvalues_pos hA_symm).mp hA_pos
  have hA_inv_ge_one : ∀ g : E, ⟪g, g⟫_ℝ ≤ ⟪g, (symmInv hA_symm) g⟫_ℝ := by
    intro g
    let bA := hA_symm.eigenvectorBasis rfl
    have hev_le_one (i : Fin (Module.finrank ℝ E)) : hA_symm.eigenvalues rfl i ≤ 1 := by
      have h1 := hA_le_one (bA i)
      rw [hA_symm.apply_eigenvectorBasis rfl i, inner_smul_right,
        real_inner_self_eq_norm_sq, bA.orthonormal.1 i, one_pow, mul_one] at h1
      exact h1
    have hgg : ⟪g, g⟫_ℝ = ∑ i, (bA.repr g i) ^ 2 := by
      have h := bA.repr.inner_map_map g g
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hAinv_g : ⟪g, (symmInv hA_symm) g⟫_ℝ =
        ∑ i, (hA_symm.eigenvalues rfl i)⁻¹ * (bA.repr g i) ^ 2 := by
      have hg_exp : g = ∑ i, bA.repr g i • bA i := (bA.sum_repr g).symm
      have hAinv_exp : (symmInv hA_symm) g =
          ∑ i, (bA.repr g i * (hA_symm.eigenvalues rfl i)⁻¹) • bA i := by
        conv_lhs => rw [hg_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        have happly := symmOpFunc_apply_eigenvectorBasis hA_symm (fun x ↦ x⁻¹) i
        change symmInv hA_symm (bA i) = (hA_symm.eigenvalues rfl i)⁻¹ • bA i at happly
        rw [happly, smul_smul]
      nth_rw 1 [hg_exp]
      rw [hAinv_exp]
      simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have horth : ∀ j ∈ Finset.univ, j ≠ i →
          bA.repr g j * (bA.repr g i * (hA_symm.eigenvalues rfl i)⁻¹ * ⟪bA j, bA i⟫_ℝ) = 0 := by
        intro j _ hji
        have h0 := orthonormal_iff_ite.mp bA.orthonormal j i
        simp only [hji, ↓reduceIte] at h0; simp [h0]
      rw [Finset.sum_eq_single i horth (fun h ↦ absurd (Finset.mem_univ i) h)]
      have h1 := orthonormal_iff_ite.mp bA.orthonormal i i
      simp only [↓reduceIte] at h1
      rw [h1]; ring
    rw [hgg, hAinv_g]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv_ge : 1 ≤ (hA_symm.eigenvalues rfl i)⁻¹ :=
      (one_le_inv₀ (hA_ev i)).mpr (hev_le_one i)
    nlinarith [sq_nonneg (bA.repr g i)]
  have hAB : A.comp B = LinearMap.id := by
    have h1 : K_ihalf.comp K_half = LinearMap.id := symmInvSqrt_comp_symmSqrt hK hK_pos
    have h2 : J.comp (symmInv hJ) = LinearMap.id :=
      comp_symmInv_eq_id hJ fun i ↦ (hJ_ev i).ne'
    have h3 : K_half.comp K_ihalf = LinearMap.id := symmSqrt_comp_symmInvSqrt hK hK_pos
    calc A.comp B
        = K_ihalf.comp ((J.comp ((K_ihalf.comp K_half).comp (symmInv hJ))).comp K_half) := by
          ext x; rfl
      _ = K_ihalf.comp ((J.comp (symmInv hJ)).comp K_half) := by
          rw [h1, LinearMap.id_comp]
      _ = K_ihalf.comp K_half := by
          rw [h2, LinearMap.id_comp]
      _ = LinearMap.id := h1
  have hsymmInv_eq_B : symmInv hA_symm = B :=
    right_inv_unique_of_finiteDimensional
      (comp_symmInv_eq_id hA_symm fun i ↦ (hA_ev i).ne') hAB
  rw [hsymmInv_eq_B] at hA_inv_ge_one
  have hA_inv_ge_one' : ∀ g : E, ⟪g, (LinearMap.id : E →ₗ[ℝ] E) g⟫_ℝ ≤ ⟪g, B g⟫_ℝ := hA_inv_ge_one
  have hfinal := Zlemma (isSymmetric_symmInvSqrt hK) hA_inv_ge_one' f
  have hLHS_eq : K_ihalf.comp (LinearMap.id.comp K_ihalf) = symmInv hK := by
    rw [LinearMap.id_comp]
    exact symmInvSqrt_comp_symmInvSqrt hK hK_pos
  have hRHS_eq : K_ihalf.comp (B.comp K_ihalf) = symmInv hJ := by
    have h1 : K_ihalf.comp K_half = LinearMap.id := symmInvSqrt_comp_symmSqrt hK hK_pos
    have h3 : K_half.comp K_ihalf = LinearMap.id := symmSqrt_comp_symmInvSqrt hK hK_pos
    calc K_ihalf.comp (B.comp K_ihalf)
        = (K_ihalf.comp K_half).comp ((symmInv hJ).comp (K_half.comp K_ihalf)) := by
          ext x; rfl
      _ = symmInv hJ := by
          rw [h1, h3, LinearMap.id_comp, LinearMap.comp_id]
  rw [hLHS_eq, hRHS_eq] at hfinal
  exact hfinal

/-- **Counterexample to pointwise inversion** (Section 8, lines 1688–1691):
For $J = I$, $K = \mathrm{diag}(5, 1/5)$, and $f = (1, 1)$, we have
$\langle f, J f \rangle = 2 \le 26/5 = \langle f, K f \rangle$, yet
$\langle f, J^{-1} f \rangle = 2 < 26/5 = \langle f, K^{-1} f \rangle$. -/
theorem not_pointwise_inverselemmaoneway :
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, (1 / 5 : ℝ)]
    let f : Fin 2 → ℝ := ![1, 1]
    dotProduct f (J *ᵥ f) ≤ dotProduct f (K *ᵥ f) ∧
      ¬ (dotProduct f (K⁻¹ *ᵥ f) ≤ dotProduct f (J⁻¹ *ᵥ f)) := by
  intro J K f
  have hKinv : K⁻¹ = Matrix.diagonal ![(1 / 5 : ℝ), 5] := by
    rw [Matrix.inv_eq_right_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hJinv : J⁻¹ = 1 := by
    rw [Matrix.inv_eq_right_inv]
    simp [J]
  rw [hKinv, hJinv]
  simp only [J, K, f, Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- **Lemma (`\label{inverselemma}`, lines 1739–1745)**:
If $J$ and $K$ are strictly positive self-adjoint operators on a finite-dimensional real inner
product space $\mathcal{V}$, then
$\langle f, J f \rangle \le \langle f, K f \rangle$ for all $f \in \mathcal{V}$ if and only if
$\langle f, K^{-1} f \rangle \le \langle f, J^{-1} f \rangle$ for all $f \in \mathcal{V}$. -/
theorem inverselemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J K : E →ₗ[ℝ] E} (hJ : J.IsSymmetric) (hK : K.IsSymmetric)
    (hJ_pos : IsStrictlyPositiveOp J) (hK_pos : IsStrictlyPositiveOp K) :
    (∀ f : E, ⟪f, J f⟫_ℝ ≤ ⟪f, K f⟫_ℝ) ↔
      (∀ f : E, ⟪f, (symmInv hK) f⟫_ℝ ≤ ⟪f, (symmInv hJ) f⟫_ℝ) := by
  refine ⟨fun hJK ↦ inverselemmaoneway hJ hK hJ_pos hK_pos hJK, fun hinv f ↦ ?_⟩
  have hback := inverselemmaoneway (isSymmetric_symmInv hK) (isSymmetric_symmInv hJ)
    (isStrictlyPositiveOp_symmInv hK hK_pos) (isStrictlyPositiveOp_symmInv hJ hJ_pos) hinv f
  rwa [symmInv_symmInv hK hK_pos, symmInv_symmInv hJ hJ_pos] at hback

end Section8OperatorInversion

section Section4EfficiencyEquivalences

variable {S : Type*} [Fintype S]

/-- **Proposition 4 (`\label{pinvprop}`, lines 697–705)**:
For reversible irreducible transition matrices $P$ and $Q$, $P$ efficiency-dominates $Q$ if and
only if $\langle f, P(I - P)^{-1} f \rangle_\pi \le \langle f, Q(I - Q)^{-1} f \rangle_\pi$ for all
$f \in L^2_0(\pi)$. -/
theorem pinvprop {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    EfficiencyDominates π hπ P hP Q hQ ↔
      let hstatP := isStationary_of_isReversible hP hrevP
      let hstatQ := isStationary_of_isReversible hQ hrevQ
      let TP := WeightedL2.matrixOpZero π hπ.pos P hstatP
      let TQ := WeightedL2.matrixOpZero π hπ.pos Q hstatQ
    ∀ f : l2ZeroSubspace π hπ.pos,
        ⟪f, (TP.comp (oneSubInv hπ hstatP hrevP)) f⟫_ℝ ≤
          ⟪f, (TQ.comp (oneSubInv hπ hstatQ hrevQ)) f⟫_ℝ := by
  rw [efficiencyDominates_iff_l2Zero]
  refine forall_congr' fun f ↦ ?_
  rw [(vprop hπ hP hrevP hirrP f).1, (vprop hπ hQ hrevQ hirrQ f).1]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **Lemma (`\label{effequivlemma}`, lines 709–717; proved in Section 8, lines 1781–1807)**:
If $P$ and $Q$ are reversible irreducible transition matrices, then
$\langle f, P(I - P)^{-1} f \rangle_\pi \le \langle f, Q(I - Q)^{-1} f \rangle_\pi$ for all
$f \in L^2_0(\pi)$ if and only if $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$
for all $f \in L^2_0(\pi)$. -/
theorem effequivlemma {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    let hstatP := isStationary_of_isReversible hP hrevP
    let hstatQ := isStationary_of_isReversible hQ hrevQ
    let TP := WeightedL2.matrixOpZero π hπ.pos P hstatP
    let TQ := WeightedL2.matrixOpZero π hπ.pos Q hstatQ
    (∀ f : l2ZeroSubspace π hπ.pos,
      ⟪f, (TP.comp (oneSubInv hπ hstatP hrevP)) f⟫_ℝ ≤
        ⟪f, (TQ.comp (oneSubInv hπ hstatQ hrevQ)) f⟫_ℝ) ↔
    (∀ f : l2ZeroSubspace π hπ.pos, ⟪f, TP f⟫_ℝ ≤ ⟪f, TQ f⟫_ℝ) := by
  classical
  intro hstatP hstatQ TP TQ
  let id₀ : l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos := LinearMap.id
  let JP : l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos := id₀ - TP
  let JQ : l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos := id₀ - TQ
  have hJP_symm : JP.IsSymmetric :=
    LinearMap.IsSymmetric.id.sub (WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstatP hrevP)
  have hJQ_symm : JQ.IsSymmetric :=
    LinearMap.IsSymmetric.id.sub (WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstatQ hrevQ)
  have hJP_pos : IsStrictlyPositiveOp JP := by
    rw [isStrictlyPositiveOp_iff_eigenvalues_pos hJP_symm]
    intro i
    obtain ⟨v, hv_eig, hv_ne⟩ := (hJP_symm.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.id_apply] at hv_eig
    have hTev : Module.End.HasEigenvalue TP (1 - hJP_symm.eigenvalues rfl i) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff, sub_smul, one_smul]
      change v - TP v = hJP_symm.eigenvalues rfl i • v at hv_eig
      have hv_add : v = TP v + hJP_symm.eigenvalues rfl i • v := by
        rw [add_comm]; exact sub_eq_iff_eq_add.mp hv_eig
      exact (sub_eq_of_eq_add hv_add).symm
    have hlt := eigenvalue_lt_one_on_l2Zero hπ.pos hstatP hP hirrP hTev
    linarith
  have hJQ_pos : IsStrictlyPositiveOp JQ := by
    rw [isStrictlyPositiveOp_iff_eigenvalues_pos hJQ_symm]
    intro i
    obtain ⟨v, hv_eig, hv_ne⟩ := (hJQ_symm.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.id_apply] at hv_eig
    have hTev : Module.End.HasEigenvalue TQ (1 - hJQ_symm.eigenvalues rfl i) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff, sub_smul, one_smul]
      change v - TQ v = hJQ_symm.eigenvalues rfl i • v at hv_eig
      have hv_add : v = TQ v + hJQ_symm.eigenvalues rfl i • v := by
        rw [add_comm]; exact sub_eq_iff_eq_add.mp hv_eig
      exact (sub_eq_of_eq_add hv_add).symm
    have hlt := eigenvalue_lt_one_on_l2Zero hπ.pos hstatQ hQ hirrQ hTev
    linarith
  have hstep1 :
      (∀ f : l2ZeroSubspace π hπ.pos, ⟪f, TP f⟫_ℝ ≤ ⟪f, TQ f⟫_ℝ) ↔
      (∀ f : l2ZeroSubspace π hπ.pos, ⟪f, JQ f⟫_ℝ ≤ ⟪f, JP f⟫_ℝ) := by
    refine forall_congr' fun f ↦ ?_
    simp only [JQ, JP, id₀, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
    constructor <;> intro h <;> linarith
  have hstep2 :
      (∀ f : l2ZeroSubspace π hπ.pos, ⟪f, JQ f⟫_ℝ ≤ ⟪f, JP f⟫_ℝ) ↔
      (∀ f : l2ZeroSubspace π hπ.pos,
        ⟪f, (symmInv hJP_symm) f⟫_ℝ ≤ ⟪f, (symmInv hJQ_symm) f⟫_ℝ) :=
    inverselemma hJQ_symm hJP_symm hJQ_pos hJP_pos
  have hinvP_id (f : l2ZeroSubspace π hπ.pos) :
      (symmInv hJP_symm) f = f + (TP.comp (oneSubInv hπ hstatP hrevP)) f := by
    have h1 : symmInv hJP_symm = oneSubInv hπ hstatP hrevP := rfl
    rw [h1]
    have h2 := congrFun (congrArg DFunLike.coe (id_sub_comp_oneSubInv hπ hP hstatP hrevP hirrP)) f
    have h2' : oneSubInv hπ hstatP hrevP f - TP (oneSubInv hπ hstatP hrevP f) = f := h2
    exact eq_add_of_sub_eq h2'
  have hinvQ_id (f : l2ZeroSubspace π hπ.pos) :
      (symmInv hJQ_symm) f = f + (TQ.comp (oneSubInv hπ hstatQ hrevQ)) f := by
    have h1 : symmInv hJQ_symm = oneSubInv hπ hstatQ hrevQ := rfl
    rw [h1]
    have h2 := congrFun (congrArg DFunLike.coe (id_sub_comp_oneSubInv hπ hQ hstatQ hrevQ hirrQ)) f
    have h2' : oneSubInv hπ hstatQ hrevQ f - TQ (oneSubInv hπ hstatQ hrevQ f) = f := h2
    exact eq_add_of_sub_eq h2'
  have hstep3 :
      (∀ f : l2ZeroSubspace π hπ.pos,
        ⟪f, (symmInv hJP_symm) f⟫_ℝ ≤ ⟪f, (symmInv hJQ_symm) f⟫_ℝ) ↔
      (∀ f : l2ZeroSubspace π hπ.pos,
        ⟪f, (TP.comp (oneSubInv hπ hstatP hrevP)) f⟫_ℝ ≤
          ⟪f, (TQ.comp (oneSubInv hπ hstatQ hrevQ)) f⟫_ℝ) := by
    refine forall_congr' fun f ↦ ?_
    rw [hinvP_id f, hinvQ_id f, inner_add_right, inner_add_right]
    constructor <;> intro h <;> linarith
  exact (hstep1.trans (hstep2.trans hstep3)).symm

/-- **Theorem 1 (`\label{linprop}`, lines 735–743)**:
For reversible irreducible transition matrices $P$ and $Q$, $P$ efficiency-dominates $Q$ if and
only if $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$ for all $f \in L^2_0(\pi)$,
equivalently $\langle f, (Q - P) f \rangle_\pi \ge 0$ for all $f \in L^2_0(\pi)$. -/
theorem linprop {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    EfficiencyDominates π hπ P hP Q hQ ↔
      (∀ f : l2ZeroSubspace π hπ.pos,
        ⟪(f : WeightedL2 π hπ.pos),
          WeightedL2.matrixOp π hπ.pos P (f : WeightedL2 π hπ.pos)⟫_ℝ ≤
        ⟪(f : WeightedL2 π hπ.pos),
          WeightedL2.matrixOp π hπ.pos Q (f : WeightedL2 π hπ.pos)⟫_ℝ) ∧
      (∀ f : l2ZeroSubspace π hπ.pos,
        0 ≤ ⟪(f : WeightedL2 π hπ.pos),
          WeightedL2.matrixOp π hπ.pos (Q - P) (f : WeightedL2 π hπ.pos)⟫_ℝ) := by
  have heq := (pinvprop hπ hP hQ hrevP hrevQ hirrP hirrQ).trans
    (effequivlemma hπ hP hQ hrevP hrevQ hirrP hirrQ)
  rw [heq]
  constructor
  · intro h
    refine ⟨h, fun f ↦ ?_⟩
    rw [WeightedL2.matrixOp_sub, LinearMap.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (h f)
  · exact fun h ↦ h.1

/-- **Full-space quadratic form remark** (Section 4, lines 745–750):
For transition matrices $P, Q$, $\langle f, P f \rangle_\pi \le \langle f, Q f \rangle_\pi$ holds
for all $f \in L^2_0(\pi)$ if and only if it holds for all $f \in L^2(\pi)$, since decomposing
$f = f_0 + c \mathbf{1}$ with $f_0 \in L^2_0(\pi)$ adds $c^2$ to both sides. -/
theorem linprop_iff_fullSpace {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    EfficiencyDominates π hπ P hP Q hQ ↔
      ∀ f : WeightedL2 π hπ.pos,
        ⟪f, WeightedL2.matrixOp π hπ.pos P f⟫_ℝ ≤
          ⟪f, WeightedL2.matrixOp π hπ.pos Q f⟫_ℝ := by
  rw [(linprop hπ hP hQ hrevP hrevQ hirrP hirrQ)]
  refine ⟨fun ⟨h0, _⟩ f ↦ ?_, fun hall ↦ ⟨fun f ↦ hall f, fun f ↦ ?_⟩⟩
  · let c : ℝ := ∑ x, f.toFun x * π x
    let f₀ := WeightedL2.center π hπ.pos hπ.sum_eq_one f
    have hf_decomp : f = (f₀ : WeightedL2 π hπ.pos) + c • WeightedL2.constOne π hπ.pos :=
      WeightedL2.eq_center_add_constOne hπ.sum_eq_one f
    have horth_f₀ : ⟪(f₀ : WeightedL2 π hπ.pos), WeightedL2.constOne π hπ.pos⟫_ℝ = 0 := by
      rw [WeightedL2.inner_constOne]
      exact (WeightedL2.mem_l2ZeroSubspace_iff f₀.1).mp f₀.2
    have horth_symm : ⟪WeightedL2.constOne π hπ.pos, (f₀ : WeightedL2 π hπ.pos)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact horth_f₀
    have hquad (R : Matrix S S ℝ) (hR : IsTransitionMatrix R)
        (hsymR : (WeightedL2.matrixOp π hπ.pos R).IsSymmetric) :
        ⟪f, WeightedL2.matrixOp π hπ.pos R f⟫_ℝ =
          ⟪(f₀ : WeightedL2 π hπ.pos),
            WeightedL2.matrixOp π hπ.pos R (f₀ : WeightedL2 π hπ.pos)⟫_ℝ + c ^ 2 := by
      conv_lhs => rw [hf_decomp]
      rw [map_add, map_smul, WeightedL2.matrixOp_constOne hR,
        inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        WeightedL2.inner_constOne_self hπ.sum_eq_one]
      have hcross1 : ⟪(f₀ : WeightedL2 π hπ.pos), WeightedL2.constOne π hπ.pos⟫_ℝ = 0 := horth_f₀
      have hcross2 : ⟪WeightedL2.constOne π hπ.pos,
          WeightedL2.matrixOp π hπ.pos R (f₀ : WeightedL2 π hπ.pos)⟫_ℝ = 0 := by
        rw [← hsymR, WeightedL2.matrixOp_constOne hR, horth_symm]
      rw [hcross1, hcross2]
      simp only [RCLike.conj_to_real]
      ring
    rw [hquad P hP (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP),
      hquad Q hQ (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ)]
    linarith [h0 f₀]
  · rw [WeightedL2.matrixOp_sub, LinearMap.sub_apply, inner_sub_right]
    exact sub_nonneg.mpr (hall f)

/-- **Lemma (`\label{poslemma}`, lines 766–772)**:
Any self-adjoint operator $J$ on $L^2(\pi)$ satisfies $\langle f, J f \rangle_\pi \ge 0$ for all
$f \in L^2(\pi)$ if and only if all eigenvalues of $J$ are non-negative, which is if and only if
all eigenvalues of $D J$ (with $D = \mathrm{diag}(\pi)$) are non-negative. -/
theorem poslemma [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π) {J : Matrix S S ℝ}
    (hJ : (WeightedL2.matrixOp π hπ.pos J).IsSymmetric) :
    (∀ f : WeightedL2 π hπ.pos, 0 ≤ ⟪f, WeightedL2.matrixOp π hπ.pos J f⟫_ℝ) ↔
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' J) μ → 0 ≤ μ) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Matrix.diagonal π * J)) μ → 0 ≤ μ) := by
  let T := WeightedL2.matrixOp π hπ.pos J
  let b := hJ.eigenvectorBasis rfl
  let ev := hJ.eigenvalues rfl
  have hquad_iff_ev :
      (∀ f : WeightedL2 π hπ.pos, 0 ≤ ⟪f, T f⟫_ℝ) ↔
        ∀ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)), 0 ≤ ev i := by
    refine ⟨fun hnonneg i ↦ ?_, fun hev f ↦ ?_⟩
    · have h1 := hnonneg (b i)
      rw [hJ.apply_eigenvectorBasis rfl i, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h1
      exact h1
    · rw [isSymmetric_inner_self_eq_sum rfl hJ f]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) (sq_nonneg _)
  have hev_iff_J :
      (∀ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)), 0 ≤ ev i) ↔
        ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' J) μ → 0 ≤ μ := by
    refine ⟨fun hev μ hμ ↦ ?_, fun hμ i ↦ ?_⟩
    · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
      have hTv : T ⟨v⟩ = μ • (⟨v⟩ : WeightedL2 π hπ.pos) := by
        ext x; exact congrFun hv_eig x
      have h1 := hquad_iff_ev.mpr hev ⟨v⟩
      rw [hTv, inner_smul_right] at h1
      have hpos : 0 < ⟪(⟨v⟩ : WeightedL2 π hπ.pos), (⟨v⟩ : WeightedL2 π hπ.pos)⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero fun h0 ↦ hv_ne (by
          rw [norm_eq_zero] at h0; exact congrArg WeightedL2.toFun h0)
      exact nonneg_of_mul_nonneg_left h1 hpos
    · obtain ⟨v, hv_eig, hv_ne⟩ := (hJ.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hv_eig
      apply hμ
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := v.toFun) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact congrArg WeightedL2.toFun hv_eig
      · intro h0; apply hv_ne; ext x; exact congrFun h0 x
  let DJ : Matrix S S ℝ := Matrix.diagonal π * J
  have hDJ_symm : (Matrix.toEuclideanLin DJ).IsSymmetric := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, DJ, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy := hJ ⟨Pi.single x 1⟩ ⟨Pi.single y 1⟩
    simp only [WeightedL2.inner_eq_sum, WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hxy
    simp only [one_mul] at hxy
    calc v.ofLp y * (π y * J y x * u.ofLp x)
        = v.ofLp y * u.ofLp x * (J y x * π y) := by ring
      _ = v.ofLp y * u.ofLp x * (J x y * π x) := by rw [hxy]
      _ = π x * J x y * v.ofLp y * u.ofLp x := by ring
  have hquad_iff_DJ :
      (∀ f : WeightedL2 π hπ.pos, 0 ≤ ⟪f, T f⟫_ℝ) ↔
        ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' DJ) μ → 0 ≤ μ := by
    refine ⟨fun hnonneg μ hμ ↦ ?_, fun hμ f ↦ ?_⟩
    · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
      have hdot : 0 ≤ v ⬝ᵥ (DJ *ᵥ v) := by
        have h1 := hnonneg ⟨v⟩
        change 0 ≤ l2Inner π v (J *ᵥ v) at h1
        rw [l2Inner_eq_dotProduct_diag, Matrix.mulVec_mulVec] at h1
        exact h1
      rw [hv_eig, dotProduct_smul, smul_eq_mul] at hdot
      have hv_pos : 0 < v ⬝ᵥ v := by
        have h1 : 0 < ⟪(⟨v⟩ : WeightedL2 π hπ.pos), (⟨v⟩ : WeightedL2 π hπ.pos)⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_ne_zero fun h0 ↦ hv_ne (by
            rw [norm_eq_zero] at h0; exact congrArg WeightedL2.toFun h0)
        simp only [WeightedL2.inner_eq_sum, dotProduct] at h1 ⊢
        by_contra hle; push Not at hle
        have h0 : ∀ x, v x = 0 := fun x ↦ by
          have hle_x : v x * v x ≤ 0 := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x})
              fun y _ _ ↦ mul_self_nonneg (v y)
            simp at this; linarith
          nlinarith [mul_self_nonneg (v x)]
        exact hv_ne (funext h0)
      exact nonneg_of_mul_nonneg_left hdot hv_pos
    · change 0 ≤ l2Inner π f.toFun (J *ᵥ f.toFun)
      rw [l2Inner_eq_dotProduct_diag, Matrix.mulVec_mulVec]
      let u : EuclideanSpace ℝ S := WithLp.toLp 2 f.toFun
      have heq_inner : f.toFun ⬝ᵥ (DJ *ᵥ f.toFun) = ⟪u, Matrix.toEuclideanLin DJ u⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [u, Matrix.toLpLin_apply, dotProduct, mul_comm]
      rw [heq_inner, isSymmetric_inner_self_eq_sum rfl hDJ_symm u]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
      apply hμ
      obtain ⟨w, hw_eig, hw_ne⟩ :=
        (hDJ_symm.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hw_eig
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := w.ofLp) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact congrArg WithLp.ofLp hw_eig
      · intro h0; apply hw_ne; ext x; exact congrFun h0 x
  exact ⟨fun h ↦ ⟨(hquad_iff_ev.trans hev_iff_J).mp h, hquad_iff_DJ.mp h⟩,
    fun h ↦ (hquad_iff_ev.trans hev_iff_J).mpr h.1⟩

/-- **Theorem 2 (`\label{eigenthm}`, lines 800–806)**:
If $P$ and $Q$ are reversible irreducible Markov chain transition matrices with stationary
distribution $\pi$, then $P$ efficiency-dominates $Q$ if and only if $Q - P$ has all eigenvalues
non-negative, which is if and only if $D(Q - P)$ (with $D = \mathrm{diag}(\pi)$) has all
eigenvalues non-negative. -/
theorem eigenthm [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    EfficiencyDominates π hπ P hP Q hQ ↔
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Q - P)) μ → 0 ≤ μ) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue
        (Matrix.toLin' (Matrix.diagonal π * (Q - P))) μ → 0 ≤ μ) := by
  have hQP_symm : (WeightedL2.matrixOp π hπ.pos (Q - P)).IsSymmetric := by
    rw [WeightedL2.matrixOp_sub]
    exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
      (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
  rw [linprop_iff_fullSpace hπ hP hQ hrevP hrevQ hirrP hirrQ, ← poslemma hπ hQP_symm]
  refine forall_congr' fun f ↦ ?_
  rw [WeightedL2.matrixOp_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg]

/-- Eigenbasis form of Theorem 2: $P$ efficiency-dominates $Q$ if and only
if all eigenvalues of `WeightedL2.matrixOp π hπ.pos (Q - P)` are non-negative. -/
theorem eigenthm_iff_op_eigenvalues {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible) :
    let hQP : (WeightedL2.matrixOp π hπ.pos (Q - P)).IsSymmetric := by
      rw [WeightedL2.matrixOp_sub]
      exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
        (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
    EfficiencyDominates π hπ P hP Q hQ ↔
      ∀ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)), 0 ≤ hQP.eigenvalues rfl i := by
  classical
  intro hQP
  rw [eigenthm hπ hP hQ hrevP hrevQ hirrP hirrQ]
  refine ⟨fun ⟨hμ, _⟩ i ↦ ?_, fun hev ↦ ⟨fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := (hQP.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    apply hμ
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v.toFun) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact congrArg WeightedL2.toFun hv_eig
    · intro h0; apply hv_ne; ext x; exact congrFun h0 x
  · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
    have hTv : WeightedL2.matrixOp π hπ.pos (Q - P) ⟨v⟩ =
        μ • (⟨v⟩ : WeightedL2 π hπ.pos) := by
      ext x; exact congrFun hv_eig x
    have h1 : 0 ≤ ⟪(⟨v⟩ : WeightedL2 π hπ.pos),
        WeightedL2.matrixOp π hπ.pos (Q - P) ⟨v⟩⟫_ℝ := by
      rw [isSymmetric_inner_self_eq_sum rfl hQP]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) (sq_nonneg _)
    rw [hTv, inner_smul_right] at h1
    have hpos : 0 < ⟪(⟨v⟩ : WeightedL2 π hπ.pos), (⟨v⟩ : WeightedL2 π hπ.pos)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_ne_zero fun h0 ↦ hv_ne (by
        rw [norm_eq_zero] at h0; exact congrArg WeightedL2.toFun h0)
    exact nonneg_of_mul_nonneg_left h1 hpos
  · have hpos := (poslemma hπ hQP).mp fun f ↦ by
      rw [isSymmetric_inner_self_eq_sum rfl hQP]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) (sq_nonneg _)
    exact hpos.2 μ hμ

/-- **Theorem 3(a) (`\label{partialord}`, lines 832–836)**: Reflexivity of efficiency dominance. -/
theorem partialord_refl {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) :
    EfficiencyDominates π hπ P hP P hP :=
  fun _ ↦ le_rfl

/-- **Theorem 3(c) (`\label{partialord}`, lines 842–846)**: Transitivity of efficiency dominance. -/
theorem partialord_trans {π : S → ℝ} (hπ : IsPosProbDist π) {P Q R : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q) (hR : IsTransitionMatrix R)
    (hPQ : EfficiencyDominates π hπ P hP Q hQ) (hQR : EfficiencyDominates π hπ Q hQ R hR) :
    EfficiencyDominates π hπ P hP R hR :=
  fun f ↦ le_trans (hPQ f) (hQR f)

/-- **Theorem 3(b) (`\label{partialord}`, lines 838–841)**:
Antisymmetry of efficiency dominance on reversible irreducible Markov chains: if $P$
efficiency-dominates $Q$ and $Q$ efficiency-dominates $P$, then $P = Q$. -/
theorem partialord_antisymm {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (hPQ : EfficiencyDominates π hπ P hP Q hQ) (hQP : EfficiencyDominates π hπ Q hQ P hP) :
    P = Q := by
  classical
  have h1 := (eigenthm hπ hP hQ hrevP hrevQ hirrP hirrQ).mp hPQ
  have h2 := (eigenthm hπ hQ hP hrevQ hrevP hirrQ hirrP).mp hQP
  let TQP := WeightedL2.matrixOp π hπ.pos (Q - P)
  have hTQP_symm : TQP.IsSymmetric := by
    dsimp only [TQP]
    rw [WeightedL2.matrixOp_sub]
    exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
      (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
  have hTQP_zero : TQP = 0 := by
    refine eq_zero_of_isSymmetric_of_eigenvalues_eq_zero hTQP_symm fun μ hμ ↦ ?_
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_eig
    dsimp only [TQP] at hv_eig
    have hv_ne' : v.toFun ≠ 0 := fun h0 ↦ hv_ne (by ext x; exact congrFun h0 x)
    have hμ_ge : 0 ≤ μ := h1.1 μ (Module.End.hasEigenvalue_of_hasEigenvector (x := v.toFun) ⟨by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact congrArg WeightedL2.toFun hv_eig, hv_ne'⟩)
    have hneg_ge : 0 ≤ -μ :=
      h2.1 (-μ) (Module.End.hasEigenvalue_of_hasEigenvector (x := v.toFun) ⟨by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.sub_mulVec, neg_smul]
      have hsub : (Q - P) *ᵥ v.toFun = μ • v.toFun := congrArg WeightedL2.toFun hv_eig
      rw [Matrix.sub_mulVec] at hsub
      ext x
      have hx := congrFun hsub x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hx ⊢
      linarith, hv_ne'⟩)
    linarith
  ext x y
  have hxy := congrFun (congrArg WeightedL2.toFun
    (congrFun (congrArg DFunLike.coe hTQP_zero)
      (⟨Pi.single y 1⟩ : WeightedL2 π hπ.pos))) x
  simp only [TQP, WeightedL2.matrixOp_toFun, Matrix.sub_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    LinearMap.zero_apply, WeightedL2.zero_toFun, Pi.zero_apply, sub_eq_zero] at hxy
  exact hxy.symm

/-- **Counterexample to antisymmetry without reversibility** (Section 4, lines 861–869):
On $S = \{0, 1, 2\}$ with uniform stationary distribution $\pi(x) = 1/3$, the deterministic
3-cycles $P = 0 \to 1 \to 2 \to 0$ and $Q = 0 \to 2 \to 1 \to 0$ both have zero asymptotic
variance $v(f, P) = v(f, Q) = 0$ for every $f : S \to \mathbb{R}$ (so each efficiency-dominates
the other), yet $P \ne Q$. -/
theorem not_antisymm_without_reversible :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    ∃ (hπ : IsPosProbDist π) (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q),
      IsStationary π P ∧ IsStationary π Q ∧
      EfficiencyDominates π hπ P hP Q hQ ∧
      EfficiencyDominates π hπ Q hQ P hP ∧
      P ≠ Q := by
  intro π P Q
  have hπ : IsPosProbDist π := ⟨fun _ ↦ by norm_num, by simp [π]⟩
  have hP : IsTransitionMatrix P := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P],
    fun i ↦ by fin_cases i <;> simp [P, Fin.sum_univ_three]⟩
  have hQ : IsTransitionMatrix Q := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Q],
    fun i ↦ by fin_cases i <;> simp [Q, Fin.sum_univ_three]⟩
  have hstatP : IsStationary π P := fun j ↦ by
    fin_cases j <;> simp [π, P, Fin.sum_univ_three]
  have hstatQ : IsStationary π Q := fun j ↦ by
    fin_cases j <;> simp [π, Q, Fin.sum_univ_three]
  have hP3 : P ^ 3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ3 : Q ^ 3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
  have hv_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsTransitionMatrix R)
      (hstatR : IsStationary π R) (hR3 : R ^ 3 = 1)
      (hγ12 : ∀ g : Fin 3 → ℝ, ∑ y, g y * π y = 0 →
        lagAutocov π R g 1 = -(1 / 2 : ℝ) * lagAutocov π R g 0 ∧
        lagAutocov π R g 2 = -(1 / 2 : ℝ) * lagAutocov π R g 0)
      (f : Fin 3 → ℝ) :
      asymptoticVariance π hπ R hR f = 0 := by
    rw [asymptoticVariance_eq_center hπ hR f]
    let f₀ : l2ZeroSubspace π hπ.pos :=
      WeightedL2.center π hπ.pos hπ.sum_eq_one ⟨f⟩
    let fn : Fin 3 → ℝ := (f₀ : WeightedL2 π hπ.pos).toFun
    have hfn_eq : (fun x ↦ f x - ∑ y, f y * π y) = fn := by
      ext x; simp [fn, f₀]
    rw [hfn_eq]
    refine asymptoticVariance_eq_of_tendsto hπ hR fn ?_
    have hR_pow (k : ℕ) : R ^ (k + 3) = R ^ k := by
      rw [pow_add, hR3, mul_one]
    have hlag_per (k : ℕ) : lagAutocov π R fn (k + 3) = lagAutocov π R fn k := by
      rw [lagAutocov_def, lagAutocov_def, hR_pow k]
    obtain ⟨hγ1, hγ2⟩ := hγ12 fn ((WeightedL2.mem_l2ZeroSubspace_iff f₀.1).mp f₀.2)
    let S : ℕ → ℝ := fun N ↦
      (N : ℝ) * lagAutocov π R fn 0 +
        2 * ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ)) * lagAutocov π R fn k
    have hS_step (N : ℕ) (hN : 1 ≤ N) : S (N + 3) = S N := by
      dsimp only [S]
      have hsub3 : N + 3 - 1 = N + 2 := by omega
      rw [hsub3]
      have hIcc_split :
          Finset.Icc 1 (N + 2) =
            {1, 2, 3} ∪ (Finset.Icc 1 (N - 1)).image (· + 3) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨hk1, hk2⟩
          by_cases hle : k ≤ 3
          · left; omega
          · right; exact ⟨k - 3, ⟨by omega, by omega⟩, by omega⟩
        · rintro ((rfl | rfl | rfl) | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint ({1, 2, 3} : Finset ℕ)
          ((Finset.Icc 1 (N - 1)).image (· + 3)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_Icc] at hk1 hk2
        omega
      rw [hIcc_split, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hsum123 :
          (∑ k ∈ ({1, 2, 3} : Finset ℕ),
            (((N + 3 : ℕ) : ℝ) - (k : ℝ)) * lagAutocov π R fn k) =
          (((N + 3 : ℕ) : ℝ) - 1) * lagAutocov π R fn 1 +
            (((N + 3 : ℕ) : ℝ) - 2) * lagAutocov π R fn 2 +
            (((N + 3 : ℕ) : ℝ) - 3) * lagAutocov π R fn 3 := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_singleton]
        push_cast; ring
      have hlag3 : lagAutocov π R fn 3 = lagAutocov π R fn 0 := by
        simpa using hlag_per 0
      have hsum_shift :
          (∑ x ∈ Finset.Icc 1 (N - 1),
            (((N + 3 : ℕ) : ℝ) - ((x + 3 : ℕ) : ℝ)) * lagAutocov π R fn (x + 3)) =
          ∑ x ∈ Finset.Icc 1 (N - 1), ((N - x : ℝ)) * lagAutocov π R fn x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hlag_per x]
        push_cast; ring
      rw [hsum123, hlag3, hsum_shift, hγ1, hγ2]
      push_cast; ring
    have hS_add_three_mul (q r : ℕ) (hr : 1 ≤ r) : S (3 * q + r) = S r := by
      induction q with
      | zero => simp
      | succ q ih =>
        have hq : 3 * (q + 1) + r = (3 * q + r) + 3 := by omega
        rw [hq, hS_step _ (by omega), ih]
    have hS_bound (N : ℕ) (hN : 1 ≤ N) : |S N| ≤ |lagAutocov π R fn 0| := by
      have hmod : S N = S 1 ∨ S N = S 2 ∨ S N = S 3 := by
        have hdiv : N = 3 * (N / 3) + (N % 3) := (Nat.div_add_mod N 3).symm
        rcases Nat.eq_zero_or_pos (N % 3) with h0 | hpos
        · right; right
          have hN3 : N = 3 * (N / 3 - 1) + 3 := by omega
          rw [hN3, hS_add_three_mul _ 3 (by omega)]
        · have hlt3 : N % 3 < 3 := Nat.mod_lt N (by omega)
          have h12 : N % 3 = 1 ∨ N % 3 = 2 := by omega
          rcases h12 with h1 | h2
          · left; rw [hdiv, h1, hS_add_three_mul _ 1 (by omega)]
          · right; left; rw [hdiv, h2, hS_add_three_mul _ 2 (by omega)]
      rcases hmod with h1 | h2 | h3
      · rw [h1]; simp [S]
      · rw [h2]
        have hIcc2 : Finset.Icc 1 (2 - 1) = {1} := Finset.Icc_self 1
        simp only [S, hIcc2, Finset.sum_singleton, hγ1]
        push_cast; ring_nf; exact le_rfl
      · rw [h3]
        have hIcc3 : Finset.Icc 1 (3 - 1) = {1, 2} := rfl
        have hS3 : S 3 = 0 := by
          simp only [S, hIcc3, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
            Finset.sum_singleton, hγ1, hγ2]
          push_cast; ring
        rw [hS3, abs_zero]
        exact abs_nonneg _
    have hzero : Filter.Tendsto (fun N : ℕ ↦ |lagAutocov π R fn 0| * (1 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [one_div, mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.const_mul |lagAutocov π R fn 0|
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [finiteSampleVar_eq_sum_lagAutocov hπ hR hstatR f₀ hN, Real.norm_eq_abs]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hdiv_eq :
        lagAutocov π R fn 0 +
          2 * ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * lagAutocov π R fn k =
        S N / (N : ℝ) := by
      dsimp only [S]
      rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
      congr 1
      · field_simp [hN_ne]
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hN_ne]
    rw [hdiv_eq, abs_div, abs_of_pos hN_pos, div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_right (hS_bound N hN) (inv_nonneg.mpr hN_pos.le)
  have hP_γ : ∀ g : Fin 3 → ℝ, ∑ y, g y * π y = 0 →
      lagAutocov π P g 1 = -(1 / 2 : ℝ) * lagAutocov π P g 0 ∧
      lagAutocov π P g 2 = -(1 / 2 : ℝ) * lagAutocov π P g 0 := by
    intro g hg0
    simp [π, Fin.sum_univ_three] at hg0
    rw [lagAutocov_def, lagAutocov_def, lagAutocov_def,
      l2Inner_def, l2Inner_def, l2Inner_def]
    simp [pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, P, π]
    constructor <;> linear_combination (1 / 2 : ℝ) * (g 0 + g 1 + g 2) * hg0
  have hQ_γ : ∀ g : Fin 3 → ℝ, ∑ y, g y * π y = 0 →
      lagAutocov π Q g 1 = -(1 / 2 : ℝ) * lagAutocov π Q g 0 ∧
      lagAutocov π Q g 2 = -(1 / 2 : ℝ) * lagAutocov π Q g 0 := by
    intro g hg0
    simp [π, Fin.sum_univ_three] at hg0
    rw [lagAutocov_def, lagAutocov_def, lagAutocov_def,
      l2Inner_def, l2Inner_def, l2Inner_def]
    simp [pow_two, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Q, π]
    constructor <;> linear_combination (1 / 2 : ℝ) * (g 0 + g 1 + g 2) * hg0
  refine ⟨hπ, hP, hQ, hstatP, hstatQ,
    fun f ↦ by rw [hv_zero P hP hstatP hP3 hP_γ f, hv_zero Q hQ hstatQ hQ3 hQ_γ f],
    fun f ↦ by rw [hv_zero Q hQ hstatQ hQ3 hQ_γ f, hv_zero P hP hstatP hP3 hP_γ f],
    fun hPQ ↦ ?_⟩
  have h01 := congrFun (congrFun hPQ 0) 1
  simp [P, Q] at h01

end Section4EfficiencyEquivalences

end Papers.arxiv_2305_18268
