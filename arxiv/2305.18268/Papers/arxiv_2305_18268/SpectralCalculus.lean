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

public import Papers.arxiv_2305_18268.SpectralVariance

/-!
# Spectral Functional Calculus and Resolvent Formula (`arXiv:2305.18268`, Section 3)

Formalization of the self-adjoint spectral functional calculus and Proposition 3 from Section 3 of
Neal and Rosenthal (`arXiv:2305.18268`):

- `Papers.arxiv_2305_18268.symmOpFunc` and `Papers.arxiv_2305_18268.symmInv`: spectral
  functional calculus $g(T) = \sum_i g(\lambda_i) \langle v_i, \cdot \rangle v_i$ and spectral
  inverse $T^{-1}$ for self-adjoint operators on finite-dimensional real inner product spaces.
- `Papers.arxiv_2305_18268.oneSubInv`: the restricted resolvent $(I - P)^{-1}$ on the zero-mean
  subspace $L^2_0(\pi)$.
- `Papers.arxiv_2305_18268.vprop`: Proposition 3, establishing
  $v(f, P) = \langle f, f \rangle_\pi + 2 \langle f, P(I - P)^{-1} f \rangle_\pi
  = \langle f, (I + P)(I - P)^{-1} f \rangle_\pi$ for $f \in L^2_0(\pi)$.
- `Papers.arxiv_2305_18268.not_injective_id_sub_matrixOp`: non-invertibility of $I - P$ on the
  full space $L^2(\pi)$ since $(I - P)\mathbf{1} = 0$.

## Main declarations

- `Papers.arxiv_2305_18268.symmOpFunc`,
  `Papers.arxiv_2305_18268.symmOpFunc_apply_eigenvectorBasis`,
  `Papers.arxiv_2305_18268.isSymmetric_symmOpFunc`,
  `Papers.arxiv_2305_18268.symmOpFunc_congr`,
  `Papers.arxiv_2305_18268.symmOpFunc_eq_id_of_eq_one`,
  `Papers.arxiv_2305_18268.symmOpFunc_id_eq_self`,
  `Papers.arxiv_2305_18268.symmOpFunc_mul`,
  `Papers.arxiv_2305_18268.symmOpFunc_add`,
  `Papers.arxiv_2305_18268.symmOpFunc_sub`,
  `Papers.arxiv_2305_18268.symmInv`,
  `Papers.arxiv_2305_18268.isSymmetric_symmInv`,
  `Papers.arxiv_2305_18268.comp_symmInv_eq_id`,
  `Papers.arxiv_2305_18268.symmInv_comp_eq_id`,
  `Papers.arxiv_2305_18268.left_inv_eq_right_inv_of_finiteDimensional`,
  `Papers.arxiv_2305_18268.right_inv_unique_of_finiteDimensional`,
  `Papers.arxiv_2305_18268.oneSubInv`,
  `Papers.arxiv_2305_18268.isSymmetric_oneSubInv`,
  `Papers.arxiv_2305_18268.id_sub_comp_oneSubInv`,
  `Papers.arxiv_2305_18268.oneSubInv_comp_id_sub`,
  `Papers.arxiv_2305_18268.oneSubInv_apply_eigenbasis`,
  `Papers.arxiv_2305_18268.vprop`,
  `Papers.arxiv_2305_18268.not_injective_id_sub_matrixOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 2
(lines 334–345) and Section 3 (`sec-varform`, lines 633–690):
- Spectral functional calculus $h(A)$ (Section 2, lines 337–345): `symmOpFunc`, `symmInv`.
- Proposition 3 (`\label{vprop}`, lines 636–648): `oneSubInv`, `vprop`.
- Non-invertibility of $I - P$ on $L^2(\pi)$ (lines 678–689): `not_injective_id_sub_matrixOp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section SpectralCalculusAndVProp

/-- Spectral functional calculus $g(T) = \sum_i g(\lambda_i) \langle v_i, \cdot \rangle v_i$ for a
self-adjoint operator $T$ on a finite-dimensional real inner product space
(Section 2, lines 337–345). -/
noncomputable def symmOpFunc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (g : ℝ → ℝ) : E →ₗ[ℝ] E where
  toFun f :=
    let hn : Module.finrank ℝ E = Module.finrank ℝ E := rfl
    let b := hT.eigenvectorBasis hn
    let ev := hT.eigenvalues hn
    ∑ i, (g (ev i) * ⟪b i, f⟫_ℝ) • b i
  map_add' f₁ f₂ := by
    dsimp only; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_right, mul_add, add_smul]
  map_smul' r f := by
    dsimp only; rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, smul_smul]; congr 1; ring

section SymmOpFuncAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

theorem symmOpFunc_apply_eigenvectorBasis (g : ℝ → ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    symmOpFunc hT g (hT.eigenvectorBasis rfl i) =
      g (hT.eigenvalues rfl i) • hT.eigenvectorBasis rfl i := by
  dsimp only [symmOpFunc, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · have h1 := orthonormal_iff_ite.mp (hT.eigenvectorBasis rfl).orthonormal i i
    simp only [↓reduceIte] at h1; simp
  · intro j _ hji
    have h0 := orthonormal_iff_ite.mp (hT.eigenvectorBasis rfl).orthonormal j i
    simp only [hji, ↓reduceIte] at h0; simp [h0]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem isSymmetric_symmOpFunc (g : ℝ → ℝ) : (symmOpFunc hT g).IsSymmetric := by
  intro f₁ f₂
  dsimp only [symmOpFunc, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (hT.eigenvectorBasis rfl i) f₁]
  ring

theorem symmOpFunc_congr {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ i : Fin (Module.finrank ℝ E), g₁ (hT.eigenvalues rfl i) = g₂ (hT.eigenvalues rfl i)) :
    symmOpFunc hT g₁ = symmOpFunc hT g₂ := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, hg i]

theorem symmOpFunc_eq_id_of_eq_one {g : ℝ → ℝ}
    (hg : ∀ i : Fin (Module.finrank ℝ E), g (hT.eigenvalues rfl i) = 1) :
    symmOpFunc hT g = LinearMap.id := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, hg i, one_smul]

theorem symmOpFunc_id_eq_self : symmOpFunc hT id = T := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, hT.apply_eigenvectorBasis rfl i, id_eq]
  rfl

theorem symmOpFunc_mul (g₁ g₂ : ℝ → ℝ) :
    symmOpFunc hT (fun x ↦ g₁ x * g₂ x) = (symmOpFunc hT g₁).comp (symmOpFunc hT g₂) := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, LinearMap.comp_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, smul_smul]
  rw [mul_left_comm, mul_comm (g₁ _)]

theorem symmOpFunc_add (g₁ g₂ : ℝ → ℝ) :
    symmOpFunc hT (fun x ↦ g₁ x + g₂ x) = symmOpFunc hT g₁ + symmOpFunc hT g₂ := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, LinearMap.add_apply, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, add_smul, smul_add]

theorem symmOpFunc_sub (g₁ g₂ : ℝ → ℝ) :
    symmOpFunc hT (fun x ↦ g₁ x - g₂ x) = symmOpFunc hT g₁ - symmOpFunc hT g₂ := by
  ext f
  rw [← (hT.eigenvectorBasis rfl).sum_repr f, map_sum, LinearMap.sub_apply, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, symmOpFunc_apply_eigenvectorBasis, sub_smul, smul_sub]

/-- Spectral inverse $T^{-1}$ of a self-adjoint operator $T$ with nonzero eigenvalues. -/
noncomputable def symmInv : E →ₗ[ℝ] E := symmOpFunc hT (fun x ↦ x⁻¹)

theorem isSymmetric_symmInv : (symmInv hT).IsSymmetric :=
  isSymmetric_symmOpFunc hT _

theorem comp_symmInv_eq_id (hne : ∀ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i ≠ 0) :
    T.comp (symmInv hT) = LinearMap.id := by
  calc T.comp (symmInv hT)
      = (symmOpFunc hT id).comp (symmOpFunc hT (fun x ↦ x⁻¹)) := by
        rw [symmOpFunc_id_eq_self hT]; rfl
    _ = symmOpFunc hT (fun x ↦ id x * x⁻¹) := (symmOpFunc_mul hT id (fun x ↦ x⁻¹)).symm
    _ = LinearMap.id := symmOpFunc_eq_id_of_eq_one hT fun i ↦ mul_inv_cancel₀ (hne i)

theorem symmInv_comp_eq_id (hne : ∀ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i ≠ 0) :
    (symmInv hT).comp T = LinearMap.id := by
  calc (symmInv hT).comp T
      = (symmOpFunc hT (fun x ↦ x⁻¹)).comp (symmOpFunc hT id) := by
        rw [symmOpFunc_id_eq_self hT]; rfl
    _ = symmOpFunc hT (fun x ↦ x⁻¹ * id x) := (symmOpFunc_mul hT (fun x ↦ x⁻¹) id).symm
    _ = LinearMap.id := symmOpFunc_eq_id_of_eq_one hT fun i ↦ inv_mul_cancel₀ (hne i)

omit [FiniteDimensional ℝ E] in
/-- Any right inverse of a linear endomorphism on a finite-dimensional vector space is also its
unique left inverse. -/
theorem left_inv_eq_right_inv_of_finiteDimensional {A B₁ B₂ : E →ₗ[ℝ] E}
    (h1 : B₁.comp A = LinearMap.id) (h2 : A.comp B₂ = LinearMap.id) :
    B₁ = B₂ := by
  ext x
  have h2x := congrFun (congrArg DFunLike.coe h2) x
  have h1x := congrFun (congrArg DFunLike.coe h1) (B₂ x)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1x h2x
  rw [← h1x, h2x]

theorem right_inv_unique_of_finiteDimensional {A B₁ B₂ : E →ₗ[ℝ] E}
    (h1 : A.comp B₁ = LinearMap.id) (h2 : A.comp B₂ = LinearMap.id) :
    B₁ = B₂ := by
  have hsurj : Function.Surjective A := fun y ↦ ⟨B₁ y, congrFun (congrArg DFunLike.coe h1) y⟩
  have hinj : Function.Injective A := LinearMap.injective_iff_surjective.mpr hsurj
  ext x; apply hinj
  exact (congrFun (congrArg DFunLike.coe h1) x).trans
    (congrFun (congrArg DFunLike.coe h2) x).symm

end SymmOpFuncAPI

section VPropSection

variable {S : Type*} [Fintype S]

/-- The operator $(I - P)^{-1}$ on the zero-mean subspace $L^2_0(\pi)$, constructed via the
spectral inverse of `LinearMap.id - WeightedL2.matrixOpZero π hπ.pos P hstat`. -/
noncomputable def oneSubInv {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hrev : IsReversible π P) :
    l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos :=
  symmInv (LinearMap.IsSymmetric.id.sub
    (WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev))

theorem isSymmetric_oneSubInv {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hstat : IsStationary π P) (hrev : IsReversible π P) :
    (oneSubInv hπ hstat hrev).IsSymmetric :=
  isSymmetric_symmInv _

private theorem oneSub_eigenvalue_ne_zero {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) :
    let hJ := LinearMap.IsSymmetric.id.sub
      (WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev)
    ∀ i, hJ.eigenvalues rfl i ≠ 0 := by
  classical
  intro hJ i
  let T₀ := WeightedL2.matrixOpZero π hπ.pos P hstat
  have hTev : Module.End.HasEigenvalue T₀ (1 - hJ.eigenvalues rfl i) := by
    obtain ⟨v, hv_eig, hv_ne⟩ := (hJ.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, LinearMap.sub_apply, LinearMap.id_apply] at hv_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, sub_smul, one_smul]
    change v - T₀ v = hJ.eigenvalues rfl i • v at hv_eig
    have hv_add : v = T₀ v + hJ.eigenvalues rfl i • v := by
      rw [add_comm]; exact sub_eq_iff_eq_add.mp hv_eig
    exact (sub_eq_of_eq_add hv_add).symm
  have hlt := eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hirr hTev
  linarith

theorem id_sub_comp_oneSubInv {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) :
    (LinearMap.id - WeightedL2.matrixOpZero π hπ.pos P hstat).comp (oneSubInv hπ hstat hrev) =
      LinearMap.id :=
  comp_symmInv_eq_id _ (oneSub_eigenvalue_ne_zero hπ hP hstat hrev hirr)

theorem oneSubInv_comp_id_sub {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) :
    (oneSubInv hπ hstat hrev).comp (LinearMap.id - WeightedL2.matrixOpZero π hπ.pos P hstat) =
      LinearMap.id :=
  symmInv_comp_eq_id _ (oneSub_eigenvalue_ne_zero hπ hP hstat hrev hirr)

theorem oneSubInv_apply_eigenbasis {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) {m : ℕ}
    (hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m) (i : Fin m) :
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    oneSubInv hπ hstat hrev (hT.eigenvectorBasis hm i) =
      (1 - hT.eigenvalues hm i)⁻¹ • (hT.eigenvectorBasis hm i) := by
  intro hT
  let id₀ : l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos := LinearMap.id
  let T₀ : l2ZeroSubspace π hπ.pos →ₗ[ℝ] l2ZeroSubspace π hπ.pos :=
    WeightedL2.matrixOpZero π hπ.pos P hstat
  let v := hT.eigenvectorBasis hm i
  let ev := hT.eigenvalues hm i
  have hne : 1 - ev ≠ 0 := sub_ne_zero.mpr
    (eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hirr (hT.hasEigenvalue_eigenvalues hm i)).ne'
  have hJv : (id₀ - T₀) v = (1 - ev) • v := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, hT.apply_eigenvectorBasis hm i, sub_smul, one_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; rfl
  have hcomp := congrFun (congrArg DFunLike.coe (oneSubInv_comp_id_sub hπ hP hstat hrev hirr)) v
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
  change oneSubInv hπ hstat hrev ((id₀ - T₀) v) = v at hcomp
  rw [hJv, map_smul] at hcomp
  have hsmul := congrArg ((1 - ev)⁻¹ • ·) hcomp
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  exact hsmul

/-- **Proposition 3** (`\label{vprop}`, lines 636–648):
For an irreducible Markov chain $P$ reversible with respect to $\pi$ and any $f \in L^2_0(\pi)$,
$$v(f, P) = \langle f, f \rangle_\pi + 2 \langle f, P(I - P)^{-1} f \rangle_\pi
  = \langle f, (I + P)(I - P)^{-1} f \rangle_\pi.$$ -/
theorem vprop {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hrev : IsReversible π P) (hirr : P.IsIrreducible)
    (f : l2ZeroSubspace π hπ.pos) :
    let hstat := isStationary_of_isReversible hP hrev
    let T₀ := WeightedL2.matrixOpZero π hπ.pos P hstat
    let inv := oneSubInv hπ hstat hrev
    asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ⟪f, f⟫_ℝ + 2 * ⟪f, (T₀.comp inv) f⟫_ℝ ∧
    asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ⟪f, ((LinearMap.id + T₀).comp inv) f⟫_ℝ := by
  classical
  intro hstat T₀ inv
  have hm := WeightedL2.finrank_l2ZeroSubspace hπ
  let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
  let b := hT.eigenvectorBasis hm
  let ev := hT.eigenvalues hm
  have hff : ⟪f, f⟫_ℝ = ∑ i, (b.repr f i) ^ 2 := by
    have h := b.repr.inner_map_map f f
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hTinv : ⟪f, (T₀.comp inv) f⟫_ℝ = ∑ i, (b.repr f i) ^ 2 * (ev i / (1 - ev i)) := by
    have hf_exp : f = ∑ i, b.repr f i • b i := (b.sum_repr f).symm
    have hcomp_f : (T₀.comp inv) f = ∑ i, (b.repr f i * (ev i / (1 - ev i))) • b i := by
      conv_lhs => rw [hf_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.comp_apply,
        oneSubInv_apply_eigenbasis hπ hP hstat hrev hirr hm i, map_smul]
      change b.repr f i • (1 - ev i)⁻¹ • T₀ (b i) = _
      rw [hT.apply_eigenvectorBasis hm i, smul_smul, smul_smul, div_eq_mul_inv]
      dsimp only [ev, b]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      congr 1; ring
    change ⟪f, (T₀.comp inv) f⟫_ℝ = _
    nth_rw 1 [hf_exp]
    rw [hcomp_f]
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : ∀ j ∈ Finset.univ, j ≠ i →
        b.repr f j * (b.repr f i * (ev i / (1 - ev i)) * ⟪b j, b i⟫_ℝ) = 0 := by
      intro j _ hji
      have h0 := orthonormal_iff_ite.mp b.orthonormal j i
      simp only [hji, ↓reduceIte] at h0; simp [h0]
    rw [Finset.sum_eq_single i horth (fun h ↦ absurd (Finset.mem_univ i) h)]
    have h1 := orthonormal_iff_ite.mp b.orthonormal i i
    simp only [↓reduceIte] at h1
    rw [h1]; ring
  have hv1 : asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ⟪f, f⟫_ℝ + 2 * ⟪f, (T₀.comp inv) f⟫_ℝ := by
    rw [asymptoticVariance_eq_add_two_mul_sum_l2Zero hπ hP hstat hrev hirr hm f, hff, hTinv]
  have hv2 : asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ⟪f, ((LinearMap.id + T₀).comp inv) f⟫_ℝ := by
    rw [hv1]
    have hid_inv : ((LinearMap.id + T₀).comp inv) f = f + (2 : ℝ) • ((T₀.comp inv) f) := by
      have h1 := id_sub_comp_oneSubInv hπ hP hstat hrev hirr
      have h1f : inv f - T₀ (inv f) = f := congrFun (congrArg DFunLike.coe h1) f
      calc ((LinearMap.id + T₀).comp inv) f
          = inv f + T₀ (inv f) := rfl
        _ = (f + T₀ (inv f)) + T₀ (inv f) := by rw [← eq_add_of_sub_eq h1f]
        _ = f + (2 : ℝ) • ((T₀.comp inv) f) := by rw [two_smul, add_assoc]; rfl
    rw [hid_inv, inner_add_right, inner_smul_right]
  exact ⟨hv1, hv2⟩

/-- **Non-invertibility of $I - P$ on the full space $L^2(\pi)$** (Section 3, lines 678–689):
$(I - P)\mathbf{1} = 0$, so `LinearMap.id - WeightedL2.matrixOp π hπ.pos P` is never injective on
`WeightedL2 π hπ.pos`. -/
theorem not_injective_id_sub_matrixOp {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) :
    ¬ Function.Injective ((LinearMap.id : WeightedL2 π hπ.pos →ₗ[ℝ] WeightedL2 π hπ.pos) -
      WeightedL2.matrixOp π hπ.pos P) := by
  intro hinj
  let L : WeightedL2 π hπ.pos →ₗ[ℝ] WeightedL2 π hπ.pos :=
    LinearMap.id - WeightedL2.matrixOp π hπ.pos P
  have h1 : L (WeightedL2.constOne π hπ.pos) = L 0 := by
    simp [L, WeightedL2.matrixOp_constOne hP]
  have h0 := hinj h1
  have hnorm := WeightedL2.norm_constOne hπ.sum_eq_one (hπ := hπ.pos)
  rw [h0, norm_zero] at hnorm
  linarith

end VPropSection

end SpectralCalculusAndVProp

end Papers.arxiv_2305_18268
