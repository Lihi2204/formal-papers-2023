module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, "On the equivalence of
geometric and descriptor representations of linear port-Hamiltonian systems", arXiv:2305.08270
(v1), https://arxiv.org/abs/2305.08270. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_08270.DescriptorToGeometric
public import Papers.arxiv_2305_08270.GeometricToDescriptor

/-!
# Positive Realness and Identity Co-Energy Equivalence of Port-Hamiltonian Systems

This module completes Section 4 of Gernandt, Philipp, Preuster, and
Schaller, *On the equivalence of geometric and descriptor representations of linear
port-Hamiltonian systems* (`arXiv:2305.08270v1`), formalizing:

1. Pencil regularity, right-half-plane invertibility, and positive realness of the resolvent and
   transfer function $G(s) = B^* (s E - (J - R))^{-1} B + N$ when $-\mathcal{L}$ is resistive
   (Subsection 4.1, lines 621–631), together with a complex-conjugation separation witness over
   $\mathbb{C}$.
2. The round-trip equivalence (Subsection 4.2, lines 695–697) sending any port-Hamiltonian
   descriptor system with $\ker E \cap \ker Q = \{0\}$ (and positive semi-definite unscaled
   dissipation block $W$) through its geometric port-Hamiltonian system to an equivalent
   port-Hamiltonian descriptor system on an extended state space with identity co-energy matrix
   $Q = I$ (hence invertible $Q$), $P = 0$, and $S = 0$. All declarations live in
   `Papers.arxiv_2305_08270`.

## Main declarations (in `Papers.arxiv_2305_08270`)

- `isUnit_pencil_of_re_pos`, `exists_isUnit_pencil_iff_ker_inf_eq_bot`,
  `posSemidef_pencil_resolvent_add_conj`, `descriptorTransferFunction`,
  `descriptorTransferFunction_def`, `descriptorTransferFunction_add_conjTranspose`,
  `posSemidef_descriptorTransferFunction_add_conjTranspose`: general matrix-pencil regularity
  criterion and right-half-plane positive realness of the resolvent and transfer function.
- `GeometricPHSystem.exists_isUnit_pencil_toDescriptorSystem_iff`,
  `GeometricPHSystem.isUnit_pencil_toDescriptorSystem_of_re_pos`,
  `GeometricPHSystem.posSemidef_resolvent_toDescriptorSystem`,
  `GeometricPHSystem.transferFunction_toDescriptorSystem_add_conjTranspose`,
  `GeometricPHSystem.posSemidef_transferFunction_toDescriptorSystem`,
  `GeometricPHSystem.posSemidef_resolvent_and_transferFunction_real`,
  `exists_unconjugated_resolvent_counterexample`: specializations to `sys.toDescriptorSystem` when
  $-\mathcal{L}$ is resistive and complex-conjugation separation witness at $s = 1 + i$.
- `PHDescriptorSystem.isResistiveRelation_relNeg_lagrangeSubspace_iff`,
  `PHDescriptorSystem.toIdentityQSystem`, `PHDescriptorSystem.toIdentityQSystem_def`,
  `PHDescriptorSystem.Q_toIdentityQSystem`, `PHDescriptorSystem.isUnit_Q_toIdentityQSystem`,
  `PHDescriptorSystem.P_toIdentityQSystem`, `PHDescriptorSystem.S_toIdentityQSystem`,
  `PHDescriptorSystem.herm_E_toIdentityQSystem`,
  `PHDescriptorSystem.posSemidef_R_toIdentityQSystem`,
  `PHDescriptorSystem.posSemidef_E_toIdentityQSystem_of_posSemidef`: composite descriptor
  realization with $Q = I$, $P = 0$, $S = 0$, and positive semi-definite $E$ when $E^* Q \ge 0$.
- `PHDescriptorSystem.IsSolution.exists_toIdentityQSystem_isSolution`,
  `PHDescriptorSystem.exists_initial_of_toIdentityQSystem_isSolution`,
  `PHDescriptorSystem.exists_isSolution_of_toIdentityQSystem_isSolution`,
  `PHDescriptorSystem.exists_isSolution_iff_toIdentityQSystem`,
  `PHDescriptorSystem.exists_identity_Q_phDescriptorSystem`,
  `PHDescriptorSystem.exists_identity_Q_phDescriptorSystem_of_isUnit_Q`,
  `exists_roundTrip_constrainedDescriptorSystem`: forward and converse state-trajectory
  correspondence, input-output behavioral equivalence, existential identity-$Q$ representation,
  and non-degenerate constrained $2 \times 1$ round-trip instantiation.

## Source correspondence

* `GPPS23_arxiv.tex`, Section 4,
  declarations in `Papers.arxiv_2305_08270`:
  - Remark 16 (Subsection 4.1, lines 621–631): `isUnit_pencil_of_re_pos`,
    `exists_isUnit_pencil_iff_ker_inf_eq_bot`, `posSemidef_pencil_resolvent_add_conj`,
    `descriptorTransferFunction`, `descriptorTransferFunction_add_conjTranspose`,
    `posSemidef_descriptorTransferFunction_add_conjTranspose`,
    `GeometricPHSystem.exists_isUnit_pencil_toDescriptorSystem_iff`,
    `GeometricPHSystem.isUnit_pencil_toDescriptorSystem_of_re_pos`,
    `GeometricPHSystem.posSemidef_resolvent_toDescriptorSystem`,
    `GeometricPHSystem.transferFunction_toDescriptorSystem_add_conjTranspose`,
    `GeometricPHSystem.posSemidef_transferFunction_toDescriptorSystem`,
    `GeometricPHSystem.posSemidef_resolvent_and_transferFunction_real`,
    `exists_unconjugated_resolvent_counterexample`.
  - Remark 19 (Subsection 4.2, lines 695–697):
    `PHDescriptorSystem.isResistiveRelation_relNeg_lagrangeSubspace_iff`,
    `PHDescriptorSystem.toIdentityQSystem`, `PHDescriptorSystem.Q_toIdentityQSystem`,
    `PHDescriptorSystem.isUnit_Q_toIdentityQSystem`, `PHDescriptorSystem.P_toIdentityQSystem`,
    `PHDescriptorSystem.S_toIdentityQSystem`, `PHDescriptorSystem.herm_E_toIdentityQSystem`,
    `PHDescriptorSystem.posSemidef_R_toIdentityQSystem`,
    `PHDescriptorSystem.posSemidef_E_toIdentityQSystem_of_posSemidef`,
    `PHDescriptorSystem.IsSolution.exists_toIdentityQSystem_isSolution`,
    `PHDescriptorSystem.exists_initial_of_toIdentityQSystem_isSolution`,
    `PHDescriptorSystem.exists_isSolution_of_toIdentityQSystem_isSolution`,
    `PHDescriptorSystem.exists_isSolution_iff_toIdentityQSystem`,
    `PHDescriptorSystem.exists_identity_Q_phDescriptorSystem`,
    `PHDescriptorSystem.exists_identity_Q_phDescriptorSystem_of_isUnit_Q`,
    `exists_roundTrip_constrainedDescriptorSystem`.

## Formalization notes

* In Remark 16 (`arXiv:2305.08270v1`, lines 624 and 628), while the standing scalar field is
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the resolvent and transfer-function formulas write
  $(s E^* - (J - R)^*)^{-1}$ without complex-conjugating $s$:
  $(s E - (J - R))^{-1} + (s E^* - (J - R)^*)^{-1} \ge 0$ and
  $G(s) + G(s)^* = B^* ((s E - (J - R))^{-1} + (s E^* - (J - R)^*)^{-1}) B \ge 0$. Over
  $\mathbb{K} = \mathbb{R}$ ($\overline{s} = s$), these hold literally
  (`Papers.arxiv_2305_08270.GeometricPHSystem.posSemidef_resolvent_and_transferFunction_real`).
  Over $\mathbb{K} = \mathbb{C}$,
  $((s E - (J - R))^{-1})^* = (\overline{s} E^* - (J - R)^*)^{-1}$ requires `starRingEnd 𝕜 s` in
  the second term (`Papers.arxiv_2305_08270.posSemidef_pencil_resolvent_add_conj`,
  `Papers.arxiv_2305_08270.descriptorTransferFunction_add_conjTranspose`); without conjugating
  $s$, both the positive semi-definiteness and the $G(s) + G(s)^*$ identity fail for $s = 1 + i$
  (`Papers.arxiv_2305_08270.exists_unconjugated_resolvent_counterexample`).
* Because Remark 19 (`arXiv:2305.08270v1`, lines 695–697) composes Theorem 18 with Theorem 15,
  constructing the
  intermediate `GeometricPHSystem` carries the hypothesis `sys.rawW.PosSemidef`
  (`Papers.arxiv_2305_08270.PHDescriptorSystem.toIdentityQSystem`), which holds automatically
  whenever `sys.Q` is invertible
  (`Papers.arxiv_2305_08270.PHDescriptorSystem.exists_identity_Q_phDescriptorSystem_of_isUnit_Q`).
-/

public section

namespace Papers.arxiv_2305_08270

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Pencil regularity, positive realness, and complex-conjugation sharpness -/

section PencilPositiveReal

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnit_iff_ker_toEuclideanLin_eq_bot_local {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) :
    IsUnit A ↔ LinearMap.ker (Matrix.toEuclideanLin A) = ⊥ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, Submodule.eq_bot_iff]
  refine ⟨fun hinj x hx ↦ ?_, fun hker u v huv ↦ ?_⟩
  · have h0 : A *ᵥ x.ofLp = 0 := by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx
    rw [← Matrix.mulVec_zero A] at h0; exact WithLp.ofLp_injective 2 (hinj h0)
  · have hsub : Matrix.toEuclideanLin A (WithLp.toLp 2 (u - v)) = 0 := by
      ext i; simpa [Matrix.ofLp_toLpLin, Matrix.mulVec_sub, sub_eq_zero] using congrFun huv i
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (hker _ hsub))

private lemma re_inner_skew_zero {N : ℕ} {J : Matrix (Fin N) (Fin N) 𝕜} (hJ : J = -Jᴴ)
    (v : EuclideanSpace 𝕜 (Fin N)) : RCLike.re ⟪v, Matrix.toEuclideanLin J v⟫_𝕜 = 0 := by
  have hskew : ⟪v, Matrix.toEuclideanLin J v⟫_𝕜 = -⟪Matrix.toEuclideanLin J v, v⟫_𝕜 := by
    conv_lhs => rw [hJ]
    rw [map_neg, LinearMap.neg_apply, inner_neg_right,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hre := congrArg RCLike.re hskew
  rw [map_neg, inner_re_symm (Matrix.toEuclideanLin J v) v] at hre; linarith

private lemma conjTranspose_pencil {N : ℕ} (E J R : Matrix (Fin N) (Fin N) 𝕜) (s : 𝕜) :
    (s • E - (J - R))ᴴ = starRingEnd 𝕜 s • Eᴴ - (J - R)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma posSemidef_pencil_add_conjTranspose {N : ℕ} {E J R : Matrix (Fin N) (Fin N) 𝕜}
    (hE : E.PosSemidef) (hJ : J = -Jᴴ) (hR : R.PosSemidef) {s : 𝕜} (hs : 0 < RCLike.re s) :
    ((s • E - (J - R)) + (s • E - (J - R))ᴴ).PosSemidef := by
  let M := s • E - (J - R)
  have hHerm : (M + Mᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hJ_sum : J + Jᴴ = 0 := (congrArg (· + Jᴴ) hJ).trans (neg_add_cancel Jᴴ)
  have hM_sum : M + Mᴴ = (s + star s) • E + (2 : 𝕜) • R := by
    dsimp only [M]; rw [conjTranspose_pencil, Matrix.conjTranspose_sub,
      hE.isHermitian.eq, hR.isHermitian.eq, RCLike.star_def]
    ext i j; have hJij := congrFun (congrFun hJ_sum i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply] at hJij ⊢
    linear_combination -hJij
  obtain ⟨hev_re, hev_im⟩ := RCLike.le_iff_re_im.mp (hE.dotProduct_mulVec_nonneg v)
  obtain ⟨hrv_re, hrv_im⟩ := RCLike.le_iff_re_im.mp (hR.dotProduct_mulVec_nonneg v)
  rw [map_zero] at hev_re hev_im hrv_re hrv_im
  rw [hM_sum, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, RCLike.le_iff_re_im, map_zero, map_zero]
  have hs_im : RCLike.im (s + star s) = 0 := by simp
  have hs_re : RCLike.re (s + star s) = 2 * RCLike.re s := by simp [two_mul]
  refine ⟨?_, ?_⟩
  · rw [map_add, smul_eq_mul, smul_eq_mul, RCLike.mul_re, RCLike.mul_re, hs_re, hs_im,
      ← hev_im, ← hrv_im]
    have h2_im : RCLike.im (2 : 𝕜) = 0 := by simp
    have h2_re : RCLike.re (2 : 𝕜) = 2 := by simp
    rw [h2_re, h2_im]; nlinarith
  · rw [map_add, smul_eq_mul, smul_eq_mul, RCLike.mul_im, RCLike.mul_im, hs_im, ← hev_im, ← hrv_im]
    have h2_im : RCLike.im (2 : 𝕜) = 0 := by simp
    rw [h2_im]; ring

/-- If $E \ge 0$, $J = -J^*$, $R \ge 0$, and $\ker E \cap \ker(J - R) = \{0\}$, then the matrix
pencil $s E - (J - R)$ is invertible for every $s \in \mathbb{K}$ with $\mathrm{Re}(s) > 0$. -/
theorem isUnit_pencil_of_re_pos {N : ℕ} {E J R : Matrix (Fin N) (Fin N) 𝕜}
    (hE : E.PosSemidef) (hJ : J = -Jᴴ) (hR : R.PosSemidef)
    (hker : LinearMap.ker (Matrix.toEuclideanLin E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin (J - R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) : IsUnit (s • E - (J - R)) := by
  rw [isUnit_iff_ker_toEuclideanLin_eq_bot_local, Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker] at hv
  have hre0 := congrArg RCLike.re
    (show ⟪v, Matrix.toEuclideanLin (s • E - (J - R)) v⟫_𝕜 = 0 by rw [hv, inner_zero_right])
  rw [map_sub, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_sub_right, inner_smul_right, map_zero, map_sub, map_sub,
    re_inner_skew_zero hJ v, zero_sub, sub_neg_eq_add] at hre0
  have he_dot : ⟪v, Matrix.toEuclideanLin E v⟫_𝕜 = star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp) := by
    rw [inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  have hr_dot : ⟪v, Matrix.toEuclideanLin R v⟫_𝕜 = star v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) := by
    rw [inner_eq_star_dotProduct_left, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  obtain ⟨he_re, he_im⟩ := RCLike.le_iff_re_im.mp (hE.dotProduct_mulVec_nonneg v.ofLp)
  obtain ⟨hr_re, _⟩ := RCLike.le_iff_re_im.mp (hR.dotProduct_mulVec_nonneg v.ofLp)
  rw [map_zero] at he_re he_im hr_re
  rw [he_dot, hr_dot, RCLike.mul_re, ← he_im, mul_zero, sub_zero] at hre0
  have he_zero : star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp) = 0 :=
    RCLike.ext (by simpa using (by nlinarith : RCLike.re (star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp)) = 0))
      (by simpa using he_im.symm)
  have hEv : Matrix.toEuclideanLin E v = 0 := by
    ext i; simpa [Matrix.ofLp_toLpLin] using congrFun ((hE.dotProduct_mulVec_zero_iff).mp he_zero) i
  have hJRv : Matrix.toEuclideanLin (J - R) v = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hEv, smul_zero, zero_sub,
      neg_eq_zero] at hv; exact hv
  exact (Submodule.mem_bot 𝕜).mp (hker ▸ ⟨LinearMap.mem_ker.mpr hEv, LinearMap.mem_ker.mpr hJRv⟩)

/-- For $E \ge 0$, $J = -J^*$, and $R \ge 0$, the matrix pencil $(E, J - R)$ is regular over
$\mathbb{K}$ if and only if $\ker E \cap \ker(J - R) = \{0\}$. -/
theorem exists_isUnit_pencil_iff_ker_inf_eq_bot {N : ℕ} {E J R : Matrix (Fin N) (Fin N) 𝕜}
    (hE : E.PosSemidef) (hJ : J = -Jᴴ) (hR : R.PosSemidef) :
    (∃ s : 𝕜, IsUnit (s • E - (J - R))) ↔
      LinearMap.ker (Matrix.toEuclideanLin E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin (J - R)) = ⊥ := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hker ↦ ⟨1, isUnit_pencil_of_re_pos hE hJ hR hker (by simp)⟩⟩
  rw [Submodule.eq_bot_iff]; rintro v ⟨hvE, hvJR⟩
  have hker_s := (isUnit_iff_ker_toEuclideanLin_eq_bot_local _).mp hs
  have hv0 : v ∈ LinearMap.ker (Matrix.toEuclideanLin (s • E - (J - R))) := by
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      LinearMap.mem_ker.mp hvE, LinearMap.mem_ker.mp hvJR, smul_zero, sub_self]
  exact (Submodule.mem_bot 𝕜).mp (hker_s ▸ hv0)

/-- Positive semi-definiteness of the Hermitian part of the resolvent
$(s E - (J - R))^{-1} + (\overline{s} E^* - (J - R)^*)^{-1}$ for $\mathrm{Re}(s) > 0$. -/
theorem posSemidef_pencil_resolvent_add_conj {N : ℕ} {E J R : Matrix (Fin N) (Fin N) 𝕜}
    (hE : E.PosSemidef) (hJ : J = -Jᴴ) (hR : R.PosSemidef)
    (hker : LinearMap.ker (Matrix.toEuclideanLin E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin (J - R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) :
    ((s • E - (J - R))⁻¹ + (starRingEnd 𝕜 s • Eᴴ - (J - R)ᴴ)⁻¹).PosSemidef := by
  let M := s • E - (J - R)
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_pencil_of_re_pos hE hJ hR hker hs)
  have hinv_sum : M⁻¹ + (Mᴴ)⁻¹ = (M⁻¹ᴴ)ᴴ * (M + Mᴴ) * M⁻¹ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul M⁻¹ M, Matrix.nonsing_inv_mul _ hdet, Matrix.conjTranspose_one,
      Matrix.mul_one, add_comm, Matrix.conjTranspose_nonsing_inv]
  rw [← conjTranspose_pencil E J R s, hinv_sum]
  exact (posSemidef_pencil_add_conjTranspose hE hJ hR hs).conjTranspose_mul_mul_same M⁻¹ᴴ

/-- Transfer function $G(s) = B^* (s E - (J - R))^{-1} B + N$ of a descriptor system with
$Q = I$, $P = 0$, and $S = 0$. -/
noncomputable def descriptorTransferFunction {N m : ℕ}
    (E J R : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin N) (Fin m) 𝕜)
    (N_mat : Matrix (Fin m) (Fin m) 𝕜) (s : 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  Bᴴ * (s • E - (J - R))⁻¹ * B + N_mat

/-- Definitional unfolding of `Papers.arxiv_2305_08270.descriptorTransferFunction`. -/
theorem descriptorTransferFunction_def {N m : ℕ}
    (E J R : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin N) (Fin m) 𝕜)
    (N_mat : Matrix (Fin m) (Fin m) 𝕜) (s : 𝕜) :
    descriptorTransferFunction E J R B N_mat s = Bᴴ * (s • E - (J - R))⁻¹ * B + N_mat := by rfl

/-- Hermitian-part identity for `Papers.arxiv_2305_08270.descriptorTransferFunction` when
$N = -N^*$. -/
theorem descriptorTransferFunction_add_conjTranspose {N m : ℕ}
    (E J R : Matrix (Fin N) (Fin N) 𝕜) (B : Matrix (Fin N) (Fin m) 𝕜)
    {N_mat : Matrix (Fin m) (Fin m) 𝕜} (hN : N_mat = -N_matᴴ) (s : 𝕜) :
    descriptorTransferFunction E J R B N_mat s +
      (descriptorTransferFunction E J R B N_mat s)ᴴ =
      Bᴴ * ((s • E - (J - R))⁻¹ + (starRingEnd 𝕜 s • Eᴴ - (J - R)ᴴ)⁻¹) * B := by
  have hN_sum : N_mat + N_matᴴ = 0 := (congrArg (· + N_matᴴ) hN).trans (neg_add_cancel N_matᴴ)
  rw [descriptorTransferFunction_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    conjTranspose_pencil, ← Matrix.mul_assoc, add_add_add_comm, hN_sum, add_zero, Matrix.mul_add,
    Matrix.add_mul]

/-- Positive realness $G(s) + G(s)^* \ge 0$ of
`Papers.arxiv_2305_08270.descriptorTransferFunction` for $\mathrm{Re}(s) > 0$ when $E \ge 0$,
$J = -J^*$, $R \ge 0$, $N = -N^*$, and $\ker E \cap \ker(J - R) = \{0\}$. -/
theorem posSemidef_descriptorTransferFunction_add_conjTranspose {N m : ℕ}
    {E J R : Matrix (Fin N) (Fin N) 𝕜} (B : Matrix (Fin N) (Fin m) 𝕜)
    {N_mat : Matrix (Fin m) (Fin m) 𝕜}
    (hE : E.PosSemidef) (hJ : J = -Jᴴ) (hR : R.PosSemidef) (hN : N_mat = -N_matᴴ)
    (hker : LinearMap.ker (Matrix.toEuclideanLin E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin (J - R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) :
    (descriptorTransferFunction E J R B N_mat s +
      (descriptorTransferFunction E J R B N_mat s)ᴴ).PosSemidef := by
  rw [descriptorTransferFunction_add_conjTranspose E J R B hN s]
  exact (posSemidef_pencil_resolvent_add_conj hE hJ hR hker hs).conjTranspose_mul_mul_same B

end PencilPositiveReal

namespace GeometricPHSystem

section ToDescriptorPositiveReal

variable {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}

/-- When `sys.lagrange.relNeg` is resistive, the pencil `(E, J - R)` of `sys.toDescriptorSystem` is
regular if and only if `ker E ⊓ ker (J - R) = ⊥`. -/
theorem exists_isUnit_pencil_toDescriptorSystem_iff
    {sys : GeometricPHSystem 𝕜 n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation) :
    (∃ s : 𝕜, IsUnit (s • sys.toDescriptorSystem.E -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))) ↔
      LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin
          (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥ :=
  exists_isUnit_pencil_iff_ker_inf_eq_bot
    (posSemidef_E_toDescriptorSystem_of_relNeg_resistive hres).2
    sys.toDescriptorSystem.skew_J_eq sys.posSemidef_R_toDescriptorSystem

/-- Right-half-plane invertibility of the pencil of `sys.toDescriptorSystem` when
`sys.lagrange.relNeg` is resistive and `ker E ⊓ ker (J - R) = ⊥`. -/
theorem isUnit_pencil_toDescriptorSystem_of_re_pos
    {sys : GeometricPHSystem 𝕜 n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) :
    IsUnit (s • sys.toDescriptorSystem.E -
      (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) :=
  isUnit_pencil_of_re_pos (posSemidef_E_toDescriptorSystem_of_relNeg_resistive hres).2
    sys.toDescriptorSystem.skew_J_eq sys.posSemidef_R_toDescriptorSystem hker hs

/-- Positive semi-definiteness of the Hermitian part of the resolvent of `sys.toDescriptorSystem`
for $\mathrm{Re}(s) > 0$. -/
theorem posSemidef_resolvent_toDescriptorSystem
    {sys : GeometricPHSystem 𝕜 n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) :
    ((s • sys.toDescriptorSystem.E -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
      (starRingEnd 𝕜 s • sys.toDescriptorSystem.Eᴴ -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹).PosSemidef :=
  posSemidef_pencil_resolvent_add_conj
    (posSemidef_E_toDescriptorSystem_of_relNeg_resistive hres).2
    sys.toDescriptorSystem.skew_J_eq sys.posSemidef_R_toDescriptorSystem hker hs

/-- Hermitian-part identity for the transfer function of `sys.toDescriptorSystem`. -/
theorem transferFunction_toDescriptorSystem_add_conjTranspose
    (sys : GeometricPHSystem 𝕜 n r m) (s : 𝕜) :
    descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s +
      (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s)ᴴ =
      sys.toDescriptorSystem.Bᴴ *
        ((s • sys.toDescriptorSystem.E -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
          (starRingEnd 𝕜 s • sys.toDescriptorSystem.Eᴴ -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹) *
        sys.toDescriptorSystem.B :=
  descriptorTransferFunction_add_conjTranspose _ _ _ _ sys.toDescriptorSystem.skew_N_eq s

/-- Positive realness of the transfer function of `sys.toDescriptorSystem` for
$\mathrm{Re}(s) > 0$. -/
theorem posSemidef_transferFunction_toDescriptorSystem
    {sys : GeometricPHSystem 𝕜 n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥)
    {s : 𝕜} (hs : 0 < RCLike.re s) :
    (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s +
      (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B
        sys.toDescriptorSystem.N s)ᴴ).PosSemidef :=
  posSemidef_descriptorTransferFunction_add_conjTranspose sys.toDescriptorSystem.B
    (posSemidef_E_toDescriptorSystem_of_relNeg_resistive hres).2
    sys.toDescriptorSystem.skew_J_eq sys.posSemidef_R_toDescriptorSystem
    sys.toDescriptorSystem.skew_N_eq hker hs

/-- Over `ℝ`, where `starRingEnd ℝ s = s`, the resolvent and transfer-function positive-realness
formulas hold literally with `s • Eᴴ` for all `s > 0`. -/
theorem posSemidef_resolvent_and_transferFunction_real
    {sys : GeometricPHSystem ℝ n r m} (hres : sys.lagrange.relNeg.IsResistiveRelation)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥)
    {s : ℝ} (hs : 0 < s) :
    ((s • sys.toDescriptorSystem.E -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
      (s • sys.toDescriptorSystem.Eᴴ -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹).PosSemidef ∧
    descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s +
      (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s)ᴴ =
      sys.toDescriptorSystem.Bᴴ *
        ((s • sys.toDescriptorSystem.E -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
          (s • sys.toDescriptorSystem.Eᴴ -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹) *
        sys.toDescriptorSystem.B := by
  have hs' : 0 < RCLike.re s := by simpa using hs
  exact ⟨by simpa using sys.posSemidef_resolvent_toDescriptorSystem hres hker hs',
    by simpa using sys.transferFunction_toDescriptorSystem_add_conjTranspose s⟩

end ToDescriptorPositiveReal

end GeometricPHSystem

/-! ### Discrepancy witness over `ℂ` for unconjugated `s` in the resolvent formula -/

section ResolventCounterexample

private lemma relNeg_euclidInvGraph {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) :
    (euclidInvGraph A).relNeg = euclidInvGraph (-A) := by
  ext ⟨f, e⟩; simp [neg_eq_iff_eq_neg]

private def counterexampleDiracMat : Matrix (Fin (1 + 1 + 1)) (Fin (1 + 1 + 1)) ℂ :=
  let B₀ : Matrix (Fin (1 + 1)) (Fin 1) ℂ :=
    stackRows (-1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ)
  fromBlocksFin (0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) B₀ (-B₀ᴴ) 0

private noncomputable def unconjugatedCounterexampleSys : GeometricPHSystem ℂ 1 1 1 where
  dirac := euclidInvGraph counterexampleDiracMat
  lagrange := euclidInvGraph (1 : Matrix (Fin 1) (Fin 1) ℂ)
  resistive := euclidInvGraph (-(1 : Matrix (Fin 1) (Fin 1) ℂ))
  is_dirac := by
    have hskew : counterexampleDiracMat = -counterexampleDiracMatᴴ := by
      dsimp only [counterexampleDiracMat]
      rw [conjTranspose_fromBlocksFin, fromBlocksFin_neg, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_conjTranspose, neg_neg]
      simp only [Matrix.conjTranspose_zero, neg_zero]
    rw [Submodule.isDiracRelation_iff, relAdj_euclidInvGraph, relNeg_euclidInvGraph]
    exact congrArg euclidInvGraph hskew
  is_lagrange := by
    rw [Submodule.isLagrangeRelation_iff, relAdj_euclidInvGraph, Matrix.conjTranspose_one]
  is_maximal_resistive := by
    rw [← rangeRelation_one_right (-(1 : Matrix (Fin 1) (Fin 1) ℂ)),
      isMaximalResistiveRelation_rangeRelation_iff,
      rank_stackRows_eq_iff_ker_inf_eq_bot]
    refine ⟨by simp,
      by simpa using (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef),
      (Submodule.eq_bot_iff _).mpr fun v ⟨_, hv1⟩ ↦ by simpa using LinearMap.mem_ker.mp hv1⟩

private lemma exists_counterexample_descriptor_entries :
    ∃ (sys : GeometricPHSystem ℂ 1 1 1) (i₀ i₁ : Fin (1 + 1 + sys.auxDim)),
      sys.lagrange.relNeg.IsResistiveRelation ∧
      (∀ i : Fin (1 + 1 + sys.auxDim), i = i₀ ∨ i = i₁) ∧
      i₀ ≠ i₁ ∧
      (Finset.univ : Finset (Fin (1 + 1 + sys.auxDim))) = {i₀, i₁} ∧
      (∀ i j, sys.toDescriptorSystem.E i j = if i = i₀ ∧ j = i₀ then 1 else 0) ∧
      sys.toDescriptorSystem.J = 0 ∧
      (∀ i j, sys.toDescriptorSystem.R i j = if i = i₁ ∧ j = i₁ then 1 else 0) ∧
      (∀ i (j : Fin 1), sys.toDescriptorSystem.B i j = if i = i₀ then 1 else 0) ∧
      sys.toDescriptorSystem.N = 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin
          (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥ := by
  let sys := unconjugatedCounterexampleSys
  let i₀ : Fin (1 + 1 + sys.auxDim) := Fin.castAdd sys.auxDim (Fin.castAdd 1 0)
  let i₁ : Fin (1 + 1 + sys.auxDim) := Fin.castAdd sys.auxDim (Fin.natAdd 1 0)
  obtain ⟨hp0, hE_eq, hJ_eq, hR_eq, hB_eq, hN_eq⟩ :=
    sys.toDescriptorSystem_of_euclidInvGraph
      (J₀ := counterexampleDiracMat) (L₀ := 1) (R₀ := 1) rfl rfl rfl
  have hL_res : sys.lagrange.relNeg.IsResistiveRelation := by
    change (euclidInvGraph (1 : Matrix (Fin 1) (Fin 1) ℂ)).relNeg.IsResistiveRelation
    rw [relNeg_euclidInvGraph]
    exact (Submodule.isMaximalResistiveRelation_iff.mp sys.is_maximal_resistive).1
  have hi_cases : ∀ i : Fin (1 + 1 + sys.auxDim), i = i₀ ∨ i = i₁ := fun i ↦ by
    have hlt : i.val < 2 := by have := i.isLt; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · left; ext; simpa [i₀] using Nat.lt_one_iff.mp h0
    · right; ext; simpa [i₁] using h1
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have huniv : (Finset.univ : Finset (Fin (1 + 1 + sys.auxDim))) = {i₀, i₁} := by
    ext k; simp [hi_cases k]
  have hE_entries : ∀ i j, sys.toDescriptorSystem.E i j = if i = i₀ ∧ j = i₀ then 1 else 0 := by
    intro i j; rcases hi_cases i with rfl | rfl <;> rcases hi_cases j with rfl | rfl
    · simp only [and_self, ↓reduceIte]; rw [hE_eq]; dsimp only [i₀]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_castAdd_castAdd]; rfl
    · simp only [hi₀₁.symm, and_false, ↓reduceIte]; rw [hE_eq]; dsimp only [i₀, i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_castAdd_natAdd]; rfl
    · simp only [hi₀₁.symm, false_and, ↓reduceIte]; rw [hE_eq]; dsimp only [i₀, i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_natAdd_castAdd]; rfl
    · simp only [hi₀₁.symm, and_self, ↓reduceIte]; rw [hE_eq]; dsimp only [i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_natAdd_natAdd]; rfl
  have hJ_zero : sys.toDescriptorSystem.J = 0 := by
    have hJsr0 : -counterexampleDiracMat.submatrix (Fin.castAdd 1) (Fin.castAdd 1) = 0 := by
      ext a b; simp [counterexampleDiracMat]
    rw [hJ_eq, hJsr0, fromBlocksFin_zero]
  have hR_entries : ∀ i j, sys.toDescriptorSystem.R i j = if i = i₁ ∧ j = i₁ then 1 else 0 := by
    intro i j; rcases hi_cases i with rfl | rfl <;> rcases hi_cases j with rfl | rfl
    · simp only [hi₀₁, and_self, ↓reduceIte]; rw [hR_eq]; dsimp only [i₀]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_castAdd_castAdd]; rfl
    · simp only [hi₀₁, false_and, ↓reduceIte]; rw [hR_eq]; dsimp only [i₀, i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_castAdd_natAdd]; rfl
    · simp only [hi₀₁, and_false, ↓reduceIte]; rw [hR_eq]; dsimp only [i₀, i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_natAdd_castAdd]; rfl
    · simp only [and_self, ↓reduceIte]; rw [hR_eq]; dsimp only [i₁]
      rw [fromBlocksFin_apply_castAdd_castAdd,
        fromBlocksFin_apply_natAdd_natAdd]; rfl
  have hB_entries : ∀ i (j : Fin 1), sys.toDescriptorSystem.B i j = if i = i₀ then 1 else 0 := by
    intro i j; fin_cases j
    have hJsp : counterexampleDiracMat.submatrix (Fin.castAdd 1) (Fin.natAdd (1 + 1)) =
        stackRows (-1 : Matrix (Fin 1) (Fin 1) ℂ) (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b; simp [counterexampleDiracMat]
    rcases hi_cases i with rfl | rfl
    · simp only [↓reduceIte]; rw [hB_eq, hJsp]; dsimp only [i₀]
      rw [stackRows_castAdd, Matrix.neg_apply, stackRows_castAdd]; simp
    · simp only [hi₀₁.symm, ↓reduceIte]; rw [hB_eq, hJsp]; dsimp only [i₁]
      rw [stackRows_castAdd, Matrix.neg_apply, stackRows_natAdd]; simp
  have hN_zero : sys.toDescriptorSystem.N = 0 := by
    rw [hN_eq]; ext a b; simp [counterexampleDiracMat]
  have hker_disj : LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro v ⟨hvE, hvJR⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hvE hvJR
    rw [hJ_zero, zero_sub, map_neg, LinearMap.neg_apply, neg_eq_zero] at hvJR
    ext i; rcases hi_cases i with rfl | rfl
    · simpa [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hi₀₁,
        hE_entries, hi₀₁.symm] using congrArg (fun w ↦ w.ofLp i₀) hvE
    · simpa [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hi₀₁,
        hR_entries, hi₀₁] using congrArg (fun w ↦ w.ofLp i₁) hvJR
  exact ⟨sys, i₀, i₁, hL_res, hi_cases, hi₀₁, huniv, hE_entries, hJ_zero, hR_entries, hB_entries,
    hN_zero, hker_disj⟩

/-- Concrete `GeometricPHSystem ℂ 1 1 1` and $s = 1 + i$ ($\mathrm{Re}(s) = 1 > 0$) satisfying
all hypotheses of the resolvent and transfer-function positive-realness claims
($-\mathcal{L}$ resistive and $\ker E \cap \ker(J - R) = \{0\}$), with both $s E - (J - R)$ and
$s E^* - (J - R)^*$ invertible, for which $(s E - (J - R))^{-1} + (s E^* - (J - R)^*)^{-1}$ is not
positive semi-definite and
$B^* ((s E - (J - R))^{-1} + (s E^* - (J - R)^*)^{-1}) B \ne G(s) + G(s)^*$. -/
theorem exists_unconjugated_resolvent_counterexample :
    ∃ (sys : GeometricPHSystem ℂ 1 1 1) (s : ℂ),
      sys.lagrange.relNeg.IsResistiveRelation ∧
      LinearMap.ker (Matrix.toEuclideanLin sys.toDescriptorSystem.E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin
          (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) = ⊥ ∧
      0 < RCLike.re s ∧
      IsUnit (s • sys.toDescriptorSystem.E -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)) ∧
      IsUnit (s • sys.toDescriptorSystem.Eᴴ -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ) ∧
      ¬ ((s • sys.toDescriptorSystem.E -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
          (s • sys.toDescriptorSystem.Eᴴ -
            (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹).PosSemidef ∧
      sys.toDescriptorSystem.Bᴴ *
          ((s • sys.toDescriptorSystem.E -
              (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R))⁻¹ +
            (s • sys.toDescriptorSystem.Eᴴ -
              (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹) *
          sys.toDescriptorSystem.B ≠
        descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
            sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s +
          (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
            sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s)ᴴ := by
  obtain ⟨sys, i₀, i₁, hL_res, hi_cases, hi₀₁, huniv, hE_entries, hJ_zero, hR_entries, hB_entries,
    hN_zero, hker_disj⟩ := exists_counterexample_descriptor_entries
  let s : ℂ := 1 + Complex.I
  have hs_re : 0 < RCLike.re s := by simp [s]
  have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hunit1 := sys.isUnit_pencil_toDescriptorSystem_of_re_pos hL_res hker_disj hs_re
  have hsame : s • sys.toDescriptorSystem.Eᴴ -
      (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ =
      s • sys.toDescriptorSystem.E - (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R) := by
    rw [← sys.herm_E_toDescriptorSystem, hJ_zero, zero_sub, Matrix.conjTranspose_neg,
      sys.toDescriptorSystem.herm_R.eq]
  let P_mat := s • sys.toDescriptorSystem.E - (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)
  have hP_diag : P_mat = Matrix.diagonal (fun i ↦ if i = i₀ then s else 1) := by
    ext i j; dsimp only [P_mat]; rw [hJ_zero, zero_sub, sub_neg_eq_add]
    rcases hi_cases i with rfl | rfl <;> rcases hi_cases j with rfl | rfl <;>
      simp [Matrix.diagonal, hE_entries, hR_entries, hi₀₁, hi₀₁.symm]
  have hP_inv : P_mat⁻¹ = Matrix.diagonal (fun i ↦ if i = i₀ then s⁻¹ else 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hP_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    rcases hi_cases i with rfl | rfl <;> simp [hs_ne, hi₀₁.symm]
  have hs_inv_im : Complex.im (s⁻¹ + s⁻¹) ≠ 0 := by
    have hcalc : s⁻¹ + s⁻¹ = 1 - Complex.I := by
      have hprod : s * (1 - Complex.I) = (2 : ℂ) := by
        dsimp only [s]; calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I ^ 2 := by ring
          _ = 2 := by rw [Complex.I_sq]; norm_num
      apply mul_left_cancel₀ hs_ne
      rw [mul_add, mul_inv_cancel₀ hs_ne, hprod]; norm_num
    rw [hcalc]; simp
  have hnot_psd : ¬ (P_mat⁻¹ + (s • sys.toDescriptorSystem.Eᴴ -
      (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹).PosSemidef := by
    rw [hsame]; intro hpsd
    have hherm := hpsd.isHermitian.apply i₀ i₀
    rw [hP_inv] at hherm
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ↓reduceIte, RCLike.star_def] at hherm
    have him := congrArg Complex.im hherm; rw [Complex.conj_im] at him
    exact hs_inv_im (by linarith)
  have htf_ne : sys.toDescriptorSystem.Bᴴ * (P_mat⁻¹ + (s • sys.toDescriptorSystem.Eᴴ -
        (sys.toDescriptorSystem.J - sys.toDescriptorSystem.R)ᴴ)⁻¹) * sys.toDescriptorSystem.B ≠
      descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
          sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s +
        (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
          sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s)ᴴ := by
    rw [hsame]; intro heq
    have hBM : ∀ D : Matrix (Fin (1 + 1 + sys.auxDim)) (Fin (1 + 1 + sys.auxDim)) ℂ,
        (sys.toDescriptorSystem.Bᴴ * D * sys.toDescriptorSystem.B) 0 0 = D i₀ i₀ := fun D ↦ by
      simp [Matrix.mul_apply, huniv, Finset.sum_pair hi₀₁, hB_entries, hi₀₁.symm]
    have hlhs : (sys.toDescriptorSystem.Bᴴ * (P_mat⁻¹ + P_mat⁻¹) *
        sys.toDescriptorSystem.B) 0 0 = s⁻¹ + s⁻¹ := by rw [hBM, hP_inv]; simp
    have hGs : (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
        sys.toDescriptorSystem.R sys.toDescriptorSystem.B
        sys.toDescriptorSystem.N s) 0 0 = s⁻¹ := by
      rw [descriptorTransferFunction_def, hN_zero, add_zero]
      change (sys.toDescriptorSystem.Bᴴ * P_mat⁻¹ * sys.toDescriptorSystem.B) 0 0 = s⁻¹
      rw [hBM, hP_inv]; simp
    have hrhs_im : Complex.im ((descriptorTransferFunction sys.toDescriptorSystem.E
          sys.toDescriptorSystem.J sys.toDescriptorSystem.R sys.toDescriptorSystem.B
          sys.toDescriptorSystem.N s +
        (descriptorTransferFunction sys.toDescriptorSystem.E sys.toDescriptorSystem.J
          sys.toDescriptorSystem.R sys.toDescriptorSystem.B sys.toDescriptorSystem.N s)ᴴ) 0 0) =
        0 := by
      rw [Matrix.add_apply, Matrix.conjTranspose_apply, hGs, RCLike.star_def, Complex.add_im,
        Complex.conj_im]
      ring
    have hlhs_im := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.im (M 0 0)) heq
    rw [hlhs, hrhs_im] at hlhs_im; exact hs_inv_im hlhs_im
  exact ⟨sys, s, hL_res, hker_disj, hs_re, hunit1, hsame ▸ hunit1, hnot_psd, htf_ne⟩

end ResolventCounterexample

/-! ### Round-trip equivalence to descriptor systems with identity `Q` -/

namespace PHDescriptorSystem

section IdentityQEquivalence

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

private lemma relNeg_rangeRelation {P S : Matrix (Fin n) (Fin n) 𝕜} :
    (rangeRelation P S).relNeg = rangeRelation P (-S) := by
  ext ⟨x, e⟩; simp only [Submodule.mem_relNeg, mem_rangeRelation]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg]

/-- The negated Lagrange subspace `-sys.lagrangeSubspace` is resistive if and only if
`sys.Eᴴ * sys.Q` is positive semi-definite. -/
theorem isResistiveRelation_relNeg_lagrangeSubspace_iff (sys : PHDescriptorSystem 𝕜 n m) :
    sys.lagrangeSubspace.relNeg.IsResistiveRelation ↔ (sys.Eᴴ * sys.Q).PosSemidef := by
  rw [sys.lagrangeSubspace_def, relNeg_rangeRelation, isResistiveRelation_rangeRelation_iff,
    Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj,
    and_iff_right sys.conjTranspose_E_mul_Q.symm, ← sys.conjTranspose_E_mul_Q]

/-- Equivalent port-Hamiltonian descriptor realization on
$\mathbb{K}^{n + (n + m) + p}$ ($p = \mathrm{auxDim}$) with identity co-energy matrix $Q = I$,
$P = 0$, and $S = 0$, obtained by composing `PHDescriptorSystem.toGeometricSystem` with
`GeometricPHSystem.toDescriptorSystem`. -/
noncomputable def toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    PHDescriptorSystem 𝕜 (n + (n + m) + (sys.toGeometricSystem hker hW).auxDim) m :=
  (sys.toGeometricSystem hker hW).toDescriptorSystem

/-- Definitional unfolding of
`Papers.arxiv_2305_08270.PHDescriptorSystem.toIdentityQSystem`. -/
theorem toIdentityQSystem_def (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    sys.toIdentityQSystem hker hW = (sys.toGeometricSystem hker hW).toDescriptorSystem := by rfl

/-- The co-energy matrix of `sys.toIdentityQSystem hker hW` is the identity matrix. -/
@[simp] theorem Q_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    (sys.toIdentityQSystem hker hW).Q = 1 :=
  (sys.toGeometricSystem hker hW).Q_toDescriptorSystem

/-- The co-energy matrix `(sys.toIdentityQSystem hker hW).Q` is invertible. -/
theorem isUnit_Q_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    IsUnit (sys.toIdentityQSystem hker hW).Q :=
  (sys.toGeometricSystem hker hW).isUnit_Q_toDescriptorSystem

/-- The input-dissipation coupling matrix `P` of `sys.toIdentityQSystem hker hW` vanishes. -/
@[simp] theorem P_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    (sys.toIdentityQSystem hker hW).P = 0 :=
  (sys.toGeometricSystem hker hW).P_toDescriptorSystem

/-- The feedthrough dissipation matrix `S` of `sys.toIdentityQSystem hker hW` vanishes. -/
@[simp] theorem S_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    (sys.toIdentityQSystem hker hW).S = 0 :=
  (sys.toGeometricSystem hker hW).S_toDescriptorSystem

/-- The descriptor matrix `(sys.toIdentityQSystem hker hW).E` is Hermitian. -/
theorem herm_E_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    (sys.toIdentityQSystem hker hW).E = (sys.toIdentityQSystem hker hW).Eᴴ :=
  (sys.toGeometricSystem hker hW).herm_E_toDescriptorSystem

/-- The state-dissipation matrix `(sys.toIdentityQSystem hker hW).R` is positive semi-definite. -/
@[simp] theorem posSemidef_R_toIdentityQSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    (sys.toIdentityQSystem hker hW).R.PosSemidef :=
  (sys.toGeometricSystem hker hW).posSemidef_R_toDescriptorSystem

/-- Whenever `sys.Eᴴ * sys.Q` is positive semi-definite, `(sys.toIdentityQSystem hker hW).E` is
Hermitian and positive semi-definite. -/
theorem posSemidef_E_toIdentityQSystem_of_posSemidef
    {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) (hEQ : (sys.Eᴴ * sys.Q).PosSemidef) :
    (sys.toIdentityQSystem hker hW).E = (sys.toIdentityQSystem hker hW).Eᴴ ∧
      (sys.toIdentityQSystem hker hW).E.PosSemidef := by
  rw [sys.toIdentityQSystem_def]
  refine GeometricPHSystem.posSemidef_E_toDescriptorSystem_of_relNeg_resistive ?_
  rwa [sys.toGeometricSystem_lagrange, sys.isResistiveRelation_relNeg_lagrangeSubspace_iff]

/-- Every solution `(u, z, y)` of `sys` lifts to an extended solution `(u, z_hat, y)` of
`sys.toIdentityQSystem hker hW` whose leading Lagrangian effort block equals `Q (z t)` on
$[0, \infty)$. -/
theorem IsSolution.exists_toIdentityQSystem_isSolution
    {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hsol : sys.IsSolution u z y)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    ∃ z_hat : ℝ → EuclideanSpace 𝕜 (Fin (n + (n + m) + (sys.toGeometricSystem hker hW).auxDim)),
      (sys.toIdentityQSystem hker hW).IsSolution u z_hat y ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        effortLOfDescriptorState (z_hat t) = Matrix.toEuclideanLin sys.Q (z t) := by
  rw [sys.toIdentityQSystem_def]
  exact (hsol.toGeometricSystem_isSolutionWith hker hW).exists_toDescriptorSystem_isSolution

/-- For every solution `(u, z_hat, y)` of `sys.toIdentityQSystem hker hW`, the initial leading
effort block `effortLOfDescriptorState (z_hat 0)` lies in the range of `Q`. -/
theorem exists_initial_of_toIdentityQSystem_isSolution
    {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥}
    {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)}
    {z_hat : ℝ → EuclideanSpace 𝕜 (Fin (n + (n + m) + (sys.toGeometricSystem hker hW).auxDim))}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : (sys.toIdentityQSystem hker hW).IsSolution u z_hat y) :
    ∃ z₀ : EuclideanSpace 𝕜 (Fin n),
      Matrix.toEuclideanLin sys.Q z₀ = effortLOfDescriptorState (z_hat 0) := by
  rw [sys.toIdentityQSystem_def] at hsol
  obtain ⟨x₀, hx₀⟩ :=
    GeometricPHSystem.exists_lagrange_initial_of_toDescriptorSystem_isSolution hsol
  rw [sys.toGeometricSystem_lagrange, sys.mem_lagrangeSubspace] at hx₀
  obtain ⟨z₀, _, hz₀⟩ := hx₀
  exact ⟨z₀, hz₀⟩

/-- Converse trajectory reconstruction from `sys.toIdentityQSystem hker hW` to `sys`: for every
solution `(u, z_hat, y)` of `sys.toIdentityQSystem hker hW`, `effortLOfDescriptorState (z_hat 0)`
lies in the range of `Q`, and for every compatible initial vector `z₀` satisfying
`Q z₀ = effortLOfDescriptorState (z_hat 0)` there exists a trajectory `z` solving `sys` with exact
initial value `z 0 = z₀` and `Q (z t) = effortLOfDescriptorState (z_hat t)` on $[0, \infty)$. -/
theorem exists_isSolution_of_toIdentityQSystem_isSolution
    {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥}
    {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)}
    {z_hat : ℝ → EuclideanSpace 𝕜 (Fin (n + (n + m) + (sys.toGeometricSystem hker hW).auxDim))}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : (sys.toIdentityQSystem hker hW).IsSolution u z_hat y) :
    (∃ z₀ : EuclideanSpace 𝕜 (Fin n),
      Matrix.toEuclideanLin sys.Q z₀ = effortLOfDescriptorState (z_hat 0)) ∧
    ∀ z₀ : EuclideanSpace 𝕜 (Fin n),
      Matrix.toEuclideanLin sys.Q z₀ = effortLOfDescriptorState (z_hat 0) →
      ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
        sys.IsSolution u z y ∧ z 0 = z₀ ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          Matrix.toEuclideanLin sys.Q (z t) = effortLOfDescriptorState (z_hat t) := by
  refine ⟨exists_initial_of_toIdentityQSystem_isSolution hsol, fun z₀ hz₀ ↦ ?_⟩
  rw [sys.toIdentityQSystem_def] at hsol
  have hx₀ : (Matrix.toEuclideanLin sys.E z₀, effortLOfDescriptorState (z_hat 0)) ∈
      (sys.toGeometricSystem hker hW).lagrange := by
    rw [sys.toGeometricSystem_lagrange, sys.mem_lagrangeSubspace]
    exact ⟨z₀, rfl, hz₀⟩
  obtain ⟨x, fR, eR, hgeomW, hx0⟩ :=
    GeometricPHSystem.exists_isSolutionWith_of_toDescriptorSystem_isSolution hsol hx₀
  obtain ⟨z, hzEQ, hzSol, _⟩ := sys.exists_unique_z_of_toGeometricSystem_isSolutionWith hgeomW
  obtain ⟨hz0E, hz0Q⟩ := hzEQ 0 (Set.mem_Ici.mpr le_rfl)
  have hsubE : z 0 - z₀ ∈ LinearMap.ker (Matrix.toEuclideanLin sys.E) := by
    rw [LinearMap.mem_ker, map_sub, hz0E, hx0, sub_self]
  have hsubQ : z 0 - z₀ ∈ LinearMap.ker (Matrix.toEuclideanLin sys.Q) := by
    rw [LinearMap.mem_ker, map_sub, hz0Q, hz₀, sub_self]
  have hz0_eq : z 0 = z₀ :=
    sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp (hker ▸ ⟨hsubE, hsubQ⟩))
  exact ⟨z, hzSol, hz0_eq, fun t ht ↦ (hzEQ t ht).2⟩

/-- Input-output behavioral equivalence between `sys` and `sys.toIdentityQSystem hker hW` on
$[0, \infty)$: an input-output pair `(u, y)` admits a state trajectory solving `sys` if and only if
it admits an extended state trajectory solving `sys.toIdentityQSystem hker hW`. -/
theorem exists_isSolution_iff_toIdentityQSystem
    (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef)
    (u y : ℝ → EuclideanSpace 𝕜 (Fin m)) :
    (∃ z, sys.IsSolution u z y) ↔
      (∃ z_hat, (sys.toIdentityQSystem hker hW).IsSolution u z_hat y) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨z_hat, hz_hat⟩ ↦ ?_⟩
  · obtain ⟨z_hat, hsol, _⟩ := hz.exists_toIdentityQSystem_isSolution hker hW
    exact ⟨z_hat, hsol⟩
  · obtain ⟨⟨z₀, hz₀⟩, hrec⟩ := exists_isSolution_of_toIdentityQSystem_isSolution hz_hat
    obtain ⟨z, hsol, _, _⟩ := hrec z₀ hz₀
    exact ⟨z, hsol⟩

/-- Every port-Hamiltonian descriptor system on $\mathbb{K}^n$ satisfying
$\ker E \cap \ker Q = \{0\}$ and `sys.rawW.PosSemidef` admits an input-output equivalent
port-Hamiltonian descriptor system on an extended state space $\mathbb{K}^{N'}$
($N' \ge n + (n + m)$) with $Q = I$ (hence invertible $Q$), $P = 0$, and $S = 0$, whose descriptor
matrix $E$ is Hermitian and positive semi-definite whenever $E^* Q \ge 0$. -/
theorem exists_identity_Q_phDescriptorSystem
    (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) :
    ∃ (N' : ℕ) (desc : PHDescriptorSystem 𝕜 N' m),
      n + (n + m) ≤ N' ∧
      desc.Q = 1 ∧ IsUnit desc.Q ∧ desc.P = 0 ∧ desc.S = 0 ∧
      (∀ u y, (∃ z, sys.IsSolution u z y) ↔ (∃ z_hat, desc.IsSolution u z_hat y)) ∧
      ((sys.Eᴴ * sys.Q).PosSemidef → desc.E = desc.Eᴴ ∧ desc.E.PosSemidef) :=
  ⟨_, sys.toIdentityQSystem hker hW, Nat.le_add_right _ _,
    sys.Q_toIdentityQSystem hker hW, sys.isUnit_Q_toIdentityQSystem hker hW,
    sys.P_toIdentityQSystem hker hW, sys.S_toIdentityQSystem hker hW,
    sys.exists_isSolution_iff_toIdentityQSystem hker hW,
    sys.posSemidef_E_toIdentityQSystem_of_posSemidef hker hW⟩

/-- Specialization of `exists_identity_Q_phDescriptorSystem` when `sys.Q` is invertible, requiring
no extra kernel or dissipation hypotheses on `sys` while normalizing `Q` to `1` and `P, S` to
`0`. -/
theorem exists_identity_Q_phDescriptorSystem_of_isUnit_Q
    (sys : PHDescriptorSystem 𝕜 n m) (hQ : IsUnit sys.Q) :
    ∃ (N' : ℕ) (desc : PHDescriptorSystem 𝕜 N' m),
      n + (n + m) ≤ N' ∧
      desc.Q = 1 ∧ IsUnit desc.Q ∧ desc.P = 0 ∧ desc.S = 0 ∧
      (∀ u y, (∃ z, sys.IsSolution u z y) ↔ (∃ z_hat, desc.IsSolution u z_hat y)) ∧
      ((sys.Eᴴ * sys.Q).PosSemidef → desc.E = desc.Eᴴ ∧ desc.E.PosSemidef) :=
  sys.exists_identity_Q_phDescriptorSystem
    (sys.ker_E_inf_ker_Q_eq_bot_of_isUnit_Q hQ) (sys.posSemidef_rawW_of_isUnit_Q hQ)

end IdentityQEquivalence

end PHDescriptorSystem

/-! ### Non-degenerate round-trip witness on `constrainedDescriptorSystem` -/

section RoundTripWitness

/-- Concrete round-trip verification on
`Papers.arxiv_2305_08270.constrainedDescriptorSystem 𝕜` ($n = 2$, $m = 1$, singular
$E = \mathrm{diag}(1, 0)$, non-identity $Q = \mathrm{diag}(2, 1) \ne I$): its composite descriptor
realization `toIdentityQSystem` satisfies $Q = I$, $P = 0$, $S = 0$ and admits an explicit nonzero
steady-state quadruple `(u, z, z_hat, y)` simultaneously solving `constrainedDescriptorSystem 𝕜`
and `toIdentityQSystem` with matching effort `Q z(t)` on $[0, \infty)$. -/
theorem exists_roundTrip_constrainedDescriptorSystem (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsUnit (constrainedDescriptorSystem 𝕜).E ∧ (constrainedDescriptorSystem 𝕜).Q ≠ 1 ∧
    ∃ (hker : LinearMap.ker (Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).E) ⊓
          LinearMap.ker (Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).Q) = ⊥)
      (hW : (constrainedDescriptorSystem 𝕜).rawW.PosSemidef)
      (u y : ℝ → EuclideanSpace 𝕜 (Fin 1))
      (z : ℝ → EuclideanSpace 𝕜 (Fin 2))
      (z_hat : ℝ → EuclideanSpace 𝕜
        (Fin (2 + (2 + 1) + ((constrainedDescriptorSystem 𝕜).toGeometricSystem hker hW).auxDim))),
      ((constrainedDescriptorSystem 𝕜).toIdentityQSystem hker hW).Q = 1 ∧
      IsUnit ((constrainedDescriptorSystem 𝕜).toIdentityQSystem hker hW).Q ∧
      ((constrainedDescriptorSystem 𝕜).toIdentityQSystem hker hW).P = 0 ∧
      ((constrainedDescriptorSystem 𝕜).toIdentityQSystem hker hW).S = 0 ∧
      z 0 ≠ 0 ∧ z_hat 0 ≠ 0 ∧ u 0 ≠ 0 ∧ y 0 ≠ 0 ∧
      (constrainedDescriptorSystem 𝕜).IsSolution u z y ∧
      ((constrainedDescriptorSystem 𝕜).toIdentityQSystem hker hW).IsSolution u z_hat y ∧
      ∀ t ∈ Set.Ici (0 : ℝ), effortLOfDescriptorState (z_hat t) =
        Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).Q (z t) := by
  obtain ⟨hnotE, hQne1, _, _, _, hker, hW, u, y, z, _, hz0, _, hu0, hy0, hsol, _⟩ :=
    exists_isSolution_constrainedDescriptorSystem 𝕜
  obtain ⟨z_hat, hsol_hat, heff⟩ := hsol.exists_toIdentityQSystem_isSolution hker hW
  have hzhat0 : z_hat 0 ≠ 0 := by
    intro h0
    have hkerQ : LinearMap.ker (Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).Q) = ⊥ :=
      (isUnit_iff_ker_toEuclideanLin_eq_bot_local _).mp (isUnit_Q_constrainedDescriptorSystem 𝕜)
    have hQz0 : Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).Q (z 0) = 0 := by
      rw [← heff 0 (Set.mem_Ici.mpr le_rfl), h0, effortLOfDescriptorState_zero]
    exact hz0 ((Submodule.mem_bot 𝕜).mp (hkerQ ▸ LinearMap.mem_ker.mpr hQz0))
  exact ⟨hnotE, hQne1, hker, hW, u, y, z, z_hat,
    (constrainedDescriptorSystem 𝕜).Q_toIdentityQSystem hker hW,
    (constrainedDescriptorSystem 𝕜).isUnit_Q_toIdentityQSystem hker hW,
    (constrainedDescriptorSystem 𝕜).P_toIdentityQSystem hker hW,
    (constrainedDescriptorSystem 𝕜).S_toIdentityQSystem hker hW,
    hz0, hzhat0, hu0, hy0, hsol, hsol_hat, heff⟩

end RoundTripWitness

end Papers.arxiv_2305_08270
