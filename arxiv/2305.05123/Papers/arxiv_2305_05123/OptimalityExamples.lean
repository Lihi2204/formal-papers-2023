module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.Defs
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Optimality Counterexamples for Noncontractive and Nonexpansive Pure-State Maps

Formalization of Section 4 (*Optimality of results*) of Michiya Mori and Peter Šemrl,
*"Nonexpansive and noncontractive mappings on the set of quantum pure states"*
(`arXiv:2305.05123v1`), together with joint non-vacuity checks for the finite-dimensional and
separable infinite-dimensional Hilbert space hypotheses.

## Main declarations

- `Papers.arxiv_2305_05123.example_noncontractive_not_isometry_of_infiniteDim`: Example 4.1,
  constructing on any infinite-dimensional complex Hilbert space a noncontractive
  map on pure states that is induced by no linear or conjugate-linear isometry and is not a Wigner
  symmetry.
- `Papers.arxiv_2305_05123.example_injective_nonexpansive_not_isometry_of_separable_infiniteDim`:
  Example 4.2, constructing on any separable infinite-dimensional complex Hilbert
  space an injective nonexpansive map on pure states that is induced by no linear or
  conjugate-linear isometry and is not a Wigner symmetry.
- `Papers.arxiv_2305_05123.subspaceEmbed`,
  `Papers.arxiv_2305_05123.example_proper_subspace_diagAbsMap_extension`: the final example
  (`main.tex:848-872`), constructing a nonexpansive map on `PureState H` mapping an OSP spanning a
  proper closed subspace `K ⊂ H` onto a COSP and restricting on `PureState K` to
  `P ↦ diagAbsMap b_e (unitaryConjPureState U P)`.
- `Papers.arxiv_2305_05123.nonvacuity_euclideanSpace_three`,
  `Papers.arxiv_2305_05123.nonvacuity_lp_nat_two`,
  `Papers.arxiv_2305_05123.nonvacuity_optimalityExamples_lp_nat_two`: joint non-vacuity
  witnesses on `EuclideanSpace ℂ (Fin 3)` and `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Section 4 (Example 4.1 at
  `\label{ce1}`, Example 4.2 at `\label{ef}`, and the final example at lines 848-872).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexConjugate ENNReal
open InnerProductSpace (rankOne rankOne_apply)
open ContinuousLinearMap PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv

namespace Papers.arxiv_2305_05123

/-! ### Shared Helpers -/

section SharedHelpers

private lemma infinite_basis_of_not_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hinf : ¬ FiniteDimensional ℂ H)
    {ι : Type*} (b : HilbertBasis ι ℂ H) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hfd : FiniteDimensional ℂ H := by
    have hspan : Submodule.span ℂ (Set.range b) = ⊤ := by
      have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
      have hcl : IsClosed ((Submodule.span ℂ (Set.range b) : Submodule ℂ H) : Set H) :=
        (Submodule.span ℂ (Set.range b)).isClosed_of_finiteDimensional
      rw [← hcl.submodule_topologicalClosure_eq, b.dense_span]
    have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by
      rw [← hspan]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H))
  exact hinf hfd

private lemma inner_anti_map_map {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ⋆[ℂ] H) (x y : H) : ⟪U x, U y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [← inner_conj_symm y x]
  have hI1 : U x - (RCLike.I : ℂ) • U y = U (x + (RCLike.I : ℂ) • y) := by
    rw [map_add, map_smulₛₗ, RCLike.conj_I, neg_smul, sub_eq_add_neg]
  have hI2 : U x + (RCLike.I : ℂ) • U y = U (x - (RCLike.I : ℂ) • y) := by
    rw [map_sub, map_smulₛₗ, RCLike.conj_I, neg_smul, sub_neg_eq_add]
  apply RCLike.ext
  · rw [RCLike.conj_re, re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← map_add, ← map_sub,
      U.norm_map, U.norm_map]
  · rw [RCLike.conj_im, im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four, hI1, hI2,
      U.norm_map, U.norm_map]
    ring

private lemma norm_inv_rt2_smul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0) :
    ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)‖ = 1 := by
  have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)‖ ^ 2 = 1 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ h01
    rw [he₀, he₁] at hadd
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), sq]
    nlinarith
  nlinarith [norm_nonneg ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁))]

private lemma not_isometry_family_of_dist_ne {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {φ : PureState H → PureState H} {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : dist (φ (pureStateVec x hx)) (φ (pureStateVec y hy)) ≠
      dist (pureStateVec x hx) (pureStateVec y hy)) :
    (¬ ∃ U : H →ₗᵢ[ℂ] H, ∀ (z : H) (hz : ‖z‖ = 1),
      φ (pureStateVec z hz) = pureStateVec (U z) ((U.norm_map z).trans hz)) ∧
    (¬ ∃ U : H →ₗᵢ⋆[ℂ] H, ∀ (z : H) (hz : ‖z‖ = 1),
      φ (pureStateVec z hz) = pureStateVec (U z) ((U.norm_map z).trans hz)) ∧
    ¬ IsWignerSymmetry φ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨U, hU⟩
    apply hne
    rw [hU x hx, hU y hy, dist_pureStateVec, dist_pureStateVec, U.inner_map_map]
  · rintro ⟨U, hU⟩
    apply hne
    rw [hU x hx, hU y hy, dist_pureStateVec, dist_pureStateVec, inner_anti_map_map,
      ← inner_conj_symm x y, Complex.norm_conj]
  · intro hwig
    exact hne (hwig.isometry.dist_eq (pureStateVec x hx) (pureStateVec y hy))

private noncomputable def isometryConjPureState {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) (P : PureState H) : PureState K :=
  ⟨ι.toContinuousLinearMap ∘L P.1 ∘L ι.toContinuousLinearMap.adjoint, by
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    have hrank : ι.toContinuousLinearMap ∘L (pureStateVec v hv).1 ∘L
        ι.toContinuousLinearMap.adjoint = rankOne ℂ (ι v) (ι v) := by
      ext y
      simp only [coe_comp, Function.comp_apply, coe_pureStateVec, rankOne_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_smul]
      congr 1
      rw [ContinuousLinearMap.adjoint_inner_right]; rfl
    rw [hrank]
    exact isRankOneProjection_rankOne_self ((ι.norm_map v).trans hv)⟩

private lemma isometryConjPureState_pureStateVec {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ι : H →ₗᵢ[ℂ] K) {v : H} (hv : ‖v‖ = 1) :
    isometryConjPureState ι (pureStateVec v hv) =
      pureStateVec (ι v) ((ι.norm_map v).trans hv) := by
  refine Subtype.ext ?_
  ext y
  rw [coe_pureStateVec]
  change (ι.toContinuousLinearMap ∘L (pureStateVec v hv).1 ∘L
    ι.toContinuousLinearMap.adjoint) y = rankOne ℂ (ι v) (ι v) y
  simp only [coe_comp, Function.comp_apply, coe_pureStateVec, rankOne_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]; rfl

private lemma summable_inv_two_pow_succ : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) := by
  simpa [pow_succ'] using (summable_geometric_two.mul_left (2⁻¹ : ℝ))

private lemma tsum_inv_two_pow_succ : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = 1 := by
  have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = (2⁻¹ : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ by rw [one_div, pow_succ']
  rw [hgeom, tsum_geometric_two]
  norm_num

end SharedHelpers

/-! ### Example 4.1: Noncontractive Map Not Induced by an Isometry -/

section Example41

private lemma memℓp_sum_elim {ι : Type*} (e : ι ⊕ ι ≃ ι) (g₁ g₂ : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun j ↦ Sum.elim (fun i ↦ g₁ i) (fun i ↦ g₂ i) (e.symm j)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hsum : Summable (fun k : ι ⊕ ι ↦
      ‖Sum.elim (fun i ↦ g₁ i) (fun i ↦ g₂ i) k‖ ^ (2 : ℝ≥0∞).toReal) := by
    refine Summable.sum (fun k ↦
        ‖Sum.elim (fun i ↦ g₁ i) (fun i ↦ g₂ i) k‖ ^ (2 : ℝ≥0∞).toReal) ?_ ?_
    · simpa [Function.comp_def] using (memℓp_gen_iff h2).mp (lp.memℓp g₁)
    · simpa [Function.comp_def] using (memℓp_gen_iff h2).mp (lp.memℓp g₂)
  exact (e.symm.summable_iff (f := fun k ↦
    ‖Sum.elim (fun i ↦ g₁ i) (fun i ↦ g₂ i) k‖ ^ (2 : ℝ≥0∞).toReal)).mpr hsum

private noncomputable def lpInl {ι : Type*} (e : ι ⊕ ι ≃ ι) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun j ↦ Sum.elim (fun i ↦ f i) (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (e.symm j),
    memℓp_sum_elim e f 0⟩
  map_add' f g := by ext j; simp only [lp.coeFn_add, Pi.add_apply]; cases e.symm j <;> simp
  map_smul' c f := by
    ext j; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases e.symm j <;> simp
  norm_map' f := by
    let g : lp (fun _ : ι ↦ ℂ) 2 :=
      ⟨fun j ↦ Sum.elim (fun i ↦ f i) (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (e.symm j),
        memℓp_sum_elim e f 0⟩
    have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      have hl : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hr : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [lp.inner_eq_tsum] at hl hr
      have hsumm_f := lp.summable_inner (𝕜 := ℂ) f f
      have h1 : (∑' j : ι, ⟪g j, g j⟫_ℂ) = ∑' k : ι ⊕ ι, ⟪g (e k), g (e k)⟫_ℂ :=
        (Equiv.tsum_eq e (fun j ↦ ⟪g j, g j⟫_ℂ)).symm
      have h2 : (∑' k : ι ⊕ ι, ⟪g (e k), g (e k)⟫_ℂ) =
          (∑' i : ι, ⟪f i, f i⟫_ℂ) + ∑' _ : ι, (0 : ℂ) := by
        rw [Summable.tsum_sum]
        · congr 1
          · refine tsum_congr fun i ↦ ?_; simp [g]
          · refine tsum_congr fun i ↦ ?_; simp [g]
        · simpa [g, Function.comp_def] using hsumm_f
        · simp [g, Function.comp_def]
      rw [h1, h2, tsum_zero, add_zero, ← hr] at hl
      exact Complex.ofReal_injective hl
    change ‖g‖ = ‖f‖
    nlinarith [norm_nonneg g, norm_nonneg f]

private noncomputable def lpInr {ι : Type*} (e : ι ⊕ ι ≃ ι) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun j ↦ Sum.elim (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (fun i ↦ f i) (e.symm j),
    memℓp_sum_elim e 0 f⟩
  map_add' f g := by ext j; simp only [lp.coeFn_add, Pi.add_apply]; cases e.symm j <;> simp
  map_smul' c f := by
    ext j; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases e.symm j <;> simp
  norm_map' f := by
    let g : lp (fun _ : ι ↦ ℂ) 2 :=
      ⟨fun j ↦ Sum.elim (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (fun i ↦ f i) (e.symm j),
        memℓp_sum_elim e 0 f⟩
    have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      have hl : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hr : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      rw [lp.inner_eq_tsum] at hl hr
      have hsumm_f := lp.summable_inner (𝕜 := ℂ) f f
      have h1 : (∑' j : ι, ⟪g j, g j⟫_ℂ) = ∑' k : ι ⊕ ι, ⟪g (e k), g (e k)⟫_ℂ :=
        (Equiv.tsum_eq e (fun j ↦ ⟪g j, g j⟫_ℂ)).symm
      have h2 : (∑' k : ι ⊕ ι, ⟪g (e k), g (e k)⟫_ℂ) =
          (∑' _ : ι, (0 : ℂ)) + ∑' i : ι, ⟪f i, f i⟫_ℂ := by
        rw [Summable.tsum_sum]
        · congr 1
          · refine tsum_congr fun i ↦ ?_; simp [g]
          · refine tsum_congr fun i ↦ ?_; simp [g]
        · simp [g, Function.comp_def]
        · simpa [g, Function.comp_def] using hsumm_f
      rw [h1, h2, tsum_zero, zero_add, ← hr] at hl
      exact Complex.ofReal_injective hl
    change ‖g‖ = ‖f‖
    nlinarith [norm_nonneg g, norm_nonneg f]

private lemma inner_lpInl_lpInr {ι : Type*} (e : ι ⊕ ι ≃ ι) (f g : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪lpInl e f, lpInr e g⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have hz : ∀ j : ι, ⟪lpInl e f j, lpInr e g j⟫_ℂ = 0 := fun j ↦ by
    have h1 : lpInl e f j =
        Sum.elim (fun i ↦ f i) (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (e.symm j) := rfl
    have h2 : lpInr e g j =
        Sum.elim (fun i ↦ (0 : lp (fun _ : ι ↦ ℂ) 2) i) (fun i ↦ g i) (e.symm j) := rfl
    rw [h1, h2]
    cases e.symm j <;> simp
  simp_rw [hz, tsum_zero]

/-- On any infinite-dimensional complex Hilbert space `H`, there exists a noncontractive map
`φ : PureState H → PureState H` that is not induced by any linear or conjugate-linear isometry
`H → H` and is not a Wigner symmetry. -/
theorem example_noncontractive_not_isometry_of_infiniteDim
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ φ : PureState H → PureState H,
      IsNoncontractive φ ∧
        (¬ ∃ U : H →ₗᵢ[ℂ] H, ∀ (x : H) (hx : ‖x‖ = 1),
          φ (pureStateVec x hx) = pureStateVec (U x) ((U.norm_map x).trans hx)) ∧
        (¬ ∃ U : H →ₗᵢ⋆[ℂ] H, ∀ (x : H) (hx : ‖x‖ = 1),
          φ (pureStateVec x hx) = pureStateVec (U x) ((U.norm_map x).trans hx)) ∧
        ¬ IsWignerSymmetry φ := by
  classical
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ H
  have hinf_s : Infinite ↥s := infinite_basis_of_not_finiteDimensional hinf b
  have hcard : Cardinal.mk (↥s ⊕ ↥s) = Cardinal.mk ↥s := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk_iff.mpr hinf_s)
  obtain ⟨e⟩ : Nonempty (↥s ⊕ ↥s ≃ ↥s) := Cardinal.eq.mp hcard
  let ι₁ : H →ₗᵢ[ℂ] H :=
    (b.repr.symm.toLinearIsometry.comp (lpInl e)).comp b.repr.toLinearIsometry
  let ι₂ : H →ₗᵢ[ℂ] H :=
    (b.repr.symm.toLinearIsometry.comp (lpInr e)).comp b.repr.toLinearIsometry
  have h_orth_range : ∀ x y : H, ⟪ι₁ x, ι₂ y⟫_ℂ = 0 := fun x y ↦ by
    change ⟪b.repr.symm (lpInl e (b.repr x)), b.repr.symm (lpInr e (b.repr y))⟫_ℂ = 0
    rw [b.repr.symm.inner_map_map]
    exact inner_lpInl_lpInr e (b.repr x) (b.repr y)
  let natEmb := Infinite.natEmbedding ↥s
  let i₀ : ↥s := natEmb 0
  let i₁ : ↥s := natEmb 1
  have hi01 : i₀ ≠ i₁ := fun h ↦ absurd (natEmb.injective h) (by decide)
  let P₀ : PureState H := pureStateVec (b i₀) (b.orthonormal.1 i₀)
  let φ : PureState H → PureState H :=
    fun P ↦ if P = P₀ then isometryConjPureState ι₂ P else isometryConjPureState ι₁ P
  have hnoncontr : IsNoncontractive φ := by
    rw [isNoncontractive_iff]
    intro P Q
    dsimp only [φ]
    split_ifs with hP hQ
    · subst hP hQ; simp
    · rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
      rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
      have hdist_one : dist (isometryConjPureState ι₂ (pureStateVec v hv))
          (isometryConjPureState ι₁ (pureStateVec w hw)) = 1 := by
        rw [isometryConjPureState_pureStateVec, isometryConjPureState_pureStateVec,
          dist_pureStateVec, ← inner_conj_symm (ι₂ v) (ι₁ w), h_orth_range, map_zero, norm_zero]
        norm_num
      rw [hdist_one, Subtype.dist_eq, dist_eq_norm]
      exact (pureStateVec v hv).2.norm_sub_le_one (pureStateVec w hw).2
    · rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
      rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
      have hdist_one : dist (isometryConjPureState ι₁ (pureStateVec v hv))
          (isometryConjPureState ι₂ (pureStateVec w hw)) = 1 := by
        rw [isometryConjPureState_pureStateVec, isometryConjPureState_pureStateVec,
          dist_pureStateVec, h_orth_range, norm_zero]
        norm_num
      rw [hdist_one, Subtype.dist_eq, dist_eq_norm]
      exact (pureStateVec v hv).2.norm_sub_le_one (pureStateVec w hw).2
    · rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
      rcases exists_pureStateVec Q with ⟨w, hw, rfl⟩
      rw [isometryConjPureState_pureStateVec, isometryConjPureState_pureStateVec,
        dist_pureStateVec, dist_pureStateVec, ι₁.inner_map_map]
  let x₀ : H := b i₀
  have hx₀ : ‖x₀‖ = 1 := b.orthonormal.1 i₀
  let zPlus : H := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b i₀ + b i₁)
  have h01 : ⟪b i₀, b i₁⟫_ℂ = 0 := b.orthonormal.2 hi01
  have hzPlus : ‖zPlus‖ = 1 := norm_inv_rt2_smul_add (b.orthonormal.1 i₀) (b.orthonormal.1 i₁) h01
  have hPPlus_ne : pureStateVec zPlus hzPlus ≠ P₀ := by
    intro heq
    rw [pureStateVec_eq_iff] at heq
    rcases heq with ⟨c, hc_norm, hc⟩
    have hinner := congrArg (fun u ↦ ⟪b i₁, u⟫_ℂ) hc
    have h10 : ⟪b i₁, b i₀⟫_ℂ = 0 := b.orthonormal.2 hi01.symm
    have h11 : ⟪b i₁, b i₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i₁, RCLike.ofReal_one, one_pow]
    have h1z : ⟪b i₁, zPlus⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [show zPlus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (b i₀ + b i₁) from rfl,
        inner_smul_right, inner_add_right, h10, h11, zero_add, mul_one]
    rw [h10, inner_smul_right, h1z] at hinner
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    exact absurd hinner.symm (mul_ne_zero hc0 hinv)
  have hdist_ne : dist (φ (pureStateVec x₀ hx₀)) (φ (pureStateVec zPlus hzPlus)) ≠
      dist (pureStateVec x₀ hx₀) (pureStateVec zPlus hzPlus) := by
    have hlhs : dist (φ (pureStateVec x₀ hx₀)) (φ (pureStateVec zPlus hzPlus)) = 1 := by
      have hx₀P : pureStateVec x₀ hx₀ = P₀ := rfl
      have hφ1 : φ (pureStateVec x₀ hx₀) = isometryConjPureState ι₂ (pureStateVec x₀ hx₀) := by
        simp [φ, hx₀P]
      have hφ2 : φ (pureStateVec zPlus hzPlus) =
          isometryConjPureState ι₁ (pureStateVec zPlus hzPlus) := by
        simp [φ, hPPlus_ne]
      rw [hφ1, hφ2, isometryConjPureState_pureStateVec, isometryConjPureState_pureStateVec,
        dist_pureStateVec, ← inner_conj_symm (ι₂ x₀) (ι₁ zPlus), h_orth_range, map_zero, norm_zero]
      norm_num
    have hrhs : dist (pureStateVec x₀ hx₀) (pureStateVec zPlus hzPlus) = √(1 / 2 : ℝ) := by
      rw [dist_pureStateVec]
      have hin : ⟪x₀, zPlus⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [x₀, zPlus, inner_smul_right, inner_add_right, h01, inner_self_eq_norm_sq_to_K, hx₀]
      rw [hin, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hlhs, hrhs]
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨φ, hnoncontr, not_isometry_family_of_dist_ne hx₀ hzPlus hdist_ne⟩

end Example41

/-! ### Example 4.2: Injective Nonexpansive Map Not Induced by an Isometry -/

section Example42

private lemma countable_of_orthonormal_separable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have hd : Pairwise (Function.onFun Disjoint fun i : ι ↦ Metric.ball (v i) (1 / 2)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      have horth : ⟪v i, -v j⟫_ℂ = 0 := by rw [inner_neg_right, hv.2 hij, neg_zero]
      have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v i) (-v j) horth
      rw [← sub_eq_add_neg, norm_neg, hv.1 i, hv.1 j] at hadd
      rw [sq]
      linarith
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hdist]
    have h12 : (1 : ℝ) < √2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  exact hd.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

private lemma exists_hilbertBasis_nat_of_separable_infiniteDim {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (HilbertBasis ℕ ℂ H) := by
  obtain ⟨s, b₀, _⟩ := exists_hilbertBasis ℂ H
  have hinf_s : Infinite ↥s := infinite_basis_of_not_finiteDimensional hinf b₀
  have hcnt_s : Countable ↥s := countable_of_orthonormal_separable b₀.orthonormal
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ ↥s) := nonempty_equiv_of_countable
  refine ⟨HilbertBasis.mk (b₀.orthonormal.comp σ σ.injective) ?_⟩
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
  exact b₀.dense_span.ge

private lemma exists_dense_unit_seq_of_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H] (hnt : Nontrivial H) :
    ∃ (xseq : ℕ → H) (hxseq : ∀ n, ‖xseq n‖ = 1),
      DenseRange (fun n ↦ pureStateVec (xseq n) (hxseq n)) := by
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : H)
  let u₀ : H := ((‖z₀‖⁻¹ : ℝ) : ℂ) • z₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀)]
  let S := Metric.sphere (0 : H) 1
  have hS_ne : Nonempty S := ⟨⟨u₀, mem_sphere_zero_iff_norm.mpr hu₀⟩⟩
  have hsep_S : TopologicalSpace.SeparableSpace S :=
    Topology.IsEmbedding.subtypeVal.separableSpace
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S
  have hD_ne : D.Nonempty := by
    obtain ⟨s0⟩ := hS_ne
    exact hD_dense.inter_open_nonempty Set.univ isOpen_univ ⟨s0, trivial⟩ |>.imp fun x hx ↦ hx.2
  obtain ⟨g, hg_surj⟩ := hD_cnt.exists_surjective hD_ne
  let xseq : ℕ → H := fun n ↦ (g n : H)
  have hxseq : ∀ n, ‖xseq n‖ = 1 := fun n ↦ mem_sphere_zero_iff_norm.mp (g n).1.2
  let π : S → PureState H := fun v ↦ pureStateVec v.1 (mem_sphere_zero_iff_norm.mp v.2)
  have hπ_cont : Continuous π := by
    rw [Metric.continuous_iff]
    intro v ε hε
    refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, coe_pureStateVec, coe_pureStateVec]
    have hdiff : rankOne ℂ w.1 w.1 - rankOne ℂ v.1 v.1 =
        rankOne ℂ (w.1 - v.1) w.1 + rankOne ℂ v.1 (w.1 - v.1) := by
      ext y
      simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left]
      module
    have hle_rank : ∀ a b : H, ‖rankOne ℂ a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
      refine opNorm_le_bound _ (by positivity) fun y ↦ ?_
      rw [rankOne_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm b y) (norm_nonneg a)).trans_eq
        (by ring)
    have hvw : ‖w.1 - v.1‖ < ε / 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hw
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    calc ‖rankOne ℂ w.1 w.1 - rankOne ℂ v.1 v.1‖
        = ‖rankOne ℂ (w.1 - v.1) w.1 + rankOne ℂ v.1 (w.1 - v.1)‖ := by rw [hdiff]
      _ ≤ ‖rankOne ℂ (w.1 - v.1) w.1‖ + ‖rankOne ℂ v.1 (w.1 - v.1)‖ := norm_add_le _ _
      _ ≤ ‖w.1 - v.1‖ * ‖w.1‖ + ‖v.1‖ * ‖w.1 - v.1‖ :=
          add_le_add (hle_rank _ _) (hle_rank _ _)
      _ = 2 * ‖w.1 - v.1‖ := by rw [hv1, hw1]; ring
      _ < 2 * (ε / 2) := by gcongr
      _ = ε := by ring
  have hπ_surj : Function.Surjective π := fun P ↦ by
    rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, rfl⟩
  have hrange_S : DenseRange (fun n ↦ (⟨xseq n, mem_sphere_zero_iff_norm.mpr (hxseq n)⟩ : S)) := by
    rw [DenseRange]
    have heq : Set.range (fun n ↦ (⟨xseq n, mem_sphere_zero_iff_norm.mpr (hxseq n)⟩ : S)) = D := by
      ext s
      simp only [Set.mem_range, xseq]
      constructor
      · rintro ⟨n, rfl⟩
        exact (g n).2
      · intro hs
        obtain ⟨n, hn⟩ := hg_surj ⟨s, hs⟩
        exact ⟨n, congrArg Subtype.val hn⟩
    rw [heq]
    exact hD_dense
  refine ⟨xseq, hxseq, ?_⟩
  change DenseRange (π ∘ fun n ↦ ⟨xseq n, mem_sphere_zero_iff_norm.mpr (hxseq n)⟩)
  exact (Function.Surjective.denseRange hπ_surj).comp hrange_S hπ_cont

private def evenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
  invFun n := if n % 2 = 0 then .inl (n / 2) else .inr (n / 2)
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      have hm : (2 * n + 1) % 2 = 1 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [hm, hd]
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, Sum.elim_inl]; omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]; omega

private lemma one_step_inner_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ≤ ‖⟪x, z⟫_ℂ‖ * ‖⟪y, z⟫_ℂ‖ +
      √(1 - ‖⟪x, z⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, z⟫_ℂ‖ ^ 2) := by
  let w₁ : H := x - ⟪z, x⟫_ℂ • z
  let w₂ : H := y - ⟪z, y⟫_ℂ • z
  have hw₁_orth : ⟪z, w₁⟫_ℂ = 0 := by
    simp [w₁, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
  have hw₂_orth : ⟪z, w₂⟫_ℂ = 0 := by
    simp [w₂, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hz]
  have hw₁_norm : ‖w₁‖ = √(1 - ‖⟪x, z⟫_ℂ‖ ^ 2) := by
    have hsplit : x = ⟪z, x⟫_ℂ • z + w₁ := by simp [w₁]
    have horth : ⟪⟪z, x⟫_ℂ • z, w₁⟫_ℂ = 0 := by rw [inner_smul_left, hw₁_orth, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← hsplit, hx, norm_smul, hz, mul_one, ← inner_conj_symm z x, Complex.norm_conj] at hpy
    rw [← Real.sqrt_sq (norm_nonneg w₁)]
    congr 1
    linarith [sq ‖w₁‖, sq ‖⟪x, z⟫_ℂ‖]
  have hw₂_norm : ‖w₂‖ = √(1 - ‖⟪y, z⟫_ℂ‖ ^ 2) := by
    have hsplit : y = ⟪z, y⟫_ℂ • z + w₂ := by simp [w₂]
    have horth : ⟪⟪z, y⟫_ℂ • z, w₂⟫_ℂ = 0 := by rw [inner_smul_left, hw₂_orth, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [← hsplit, hy, norm_smul, hz, mul_one, ← inner_conj_symm z y, Complex.norm_conj] at hpy
    rw [← Real.sqrt_sq (norm_nonneg w₂)]
    congr 1
    linarith [sq ‖w₂‖, sq ‖⟪y, z⟫_ℂ‖]
  have hxy : ⟪x, y⟫_ℂ = ⟪x, z⟫_ℂ * ⟪z, y⟫_ℂ + ⟪w₁, w₂⟫_ℂ := by
    have hx_eq : x = ⟪z, x⟫_ℂ • z + w₁ := by simp [w₁]
    have hy_eq : y = ⟪z, y⟫_ℂ • z + w₂ := by simp [w₂]
    conv_lhs => rw [hx_eq, hy_eq]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hz, RCLike.ofReal_one,
      one_pow, mul_one, hw₂_orth, mul_zero, inner_eq_zero_symm.mpr hw₁_orth, mul_zero,
      inner_conj_symm x z]
    ring
  calc ‖⟪x, y⟫_ℂ‖
      = ‖⟪x, z⟫_ℂ * ⟪z, y⟫_ℂ + ⟪w₁, w₂⟫_ℂ‖ := by rw [hxy]
    _ ≤ ‖⟪x, z⟫_ℂ * ⟪z, y⟫_ℂ‖ + ‖⟪w₁, w₂⟫_ℂ‖ := norm_add_le _ _
    _ = ‖⟪x, z⟫_ℂ‖ * ‖⟪y, z⟫_ℂ‖ + ‖⟪w₁, w₂⟫_ℂ‖ := by
        rw [norm_mul, ← inner_conj_symm y z, Complex.norm_conj]
    _ ≤ ‖⟪x, z⟫_ℂ‖ * ‖⟪y, z⟫_ℂ‖ + ‖w₁‖ * ‖w₂‖ := by gcongr; exact norm_inner_le_norm w₁ w₂
    _ = ‖⟪x, z⟫_ℂ‖ * ‖⟪y, z⟫_ℂ‖ +
        √(1 - ‖⟪x, z⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, z⟫_ℂ‖ ^ 2) := by rw [hw₁_norm, hw₂_norm]

private noncomputable def ex42T {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (P : PureState H) (n : ℕ) : ℝ :=
  √(max 0 (min 1 (⟪xseq n, P.1 (xseq n)⟫_ℂ).re))

private lemma ex42T_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (P : PureState H) (n : ℕ) : 0 ≤ ex42T xseq P n :=
  Real.sqrt_nonneg _

private lemma ex42T_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (P : PureState H) (n : ℕ) : ex42T xseq P n ≤ 1 :=
  Real.sqrt_le_one.mpr (max_le zero_le_one (min_le_left _ _))

private lemma ex42T_pureStateVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (hxseq : ∀ n, ‖xseq n‖ = 1) {x : H} (hx : ‖x‖ = 1) (n : ℕ) :
    ex42T xseq (pureStateVec x hx) n = ‖⟪x, xseq n⟫_ℂ‖ := by
  have hin : (⟪xseq n, (pureStateVec x hx).1 (xseq n)⟫_ℂ).re = ‖⟪x, xseq n⟫_ℂ‖ ^ 2 := by
    rw [coe_pureStateVec, rankOne_apply, inner_smul_right, ← inner_conj_symm (xseq n) x,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖⟪x, xseq n⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hcs : ‖⟪x, xseq n⟫_ℂ‖ ≤ 1 := by
      simpa [hx, hxseq n] using norm_inner_le_norm x (xseq n)
    nlinarith [norm_nonneg ⟪x, xseq n⟫_ℂ]
  rw [ex42T, hin, min_eq_right hle, max_eq_right (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma summable_ex42_weighted {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    (hb0 : ∀ n, 0 ≤ b n) (hb1 : ∀ n, b n ≤ 1) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (a n * b n) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (mul_nonneg (ha0 n) (hb0 n)))
    (fun n ↦ mul_le_of_le_one_right (by positivity)
      (by nlinarith [ha0 n, ha1 n, hb0 n, hb1 n]))
    summable_inv_two_pow_succ

private noncomputable def ex42Coeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (P : PureState H) (k : ℕ) : ℂ :=
  if k % 2 = 0 then
    ((ex42T xseq P (k / 2) / √((2 : ℝ) ^ (k / 2 + 1)) : ℝ) : ℂ)
  else
    ((√(1 - ex42T xseq P (k / 2) ^ 2) / √((2 : ℝ) ^ (k / 2 + 1)) : ℝ) : ℂ)

private lemma ex42Coeff_memℓp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xseq : ℕ → H) (P : PureState H) : Memℓp (ex42Coeff xseq P) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2, ENNReal.toReal_ofNat]
  have heven : ∀ n : ℕ, ‖ex42Coeff xseq P (evenOddEquiv (.inl n))‖ ^ (2 : ℝ) ≤
      (2⁻¹ : ℝ) ^ (n + 1) := fun n ↦ by
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, ex42Coeff, Nat.mul_mod_right,
      ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2), Real.rpow_two, Complex.norm_real,
      norm_div, div_pow]
    rw [Real.norm_of_nonneg (ex42T_nonneg _ _ _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), div_eq_mul_inv, ← inv_pow]
    exact mul_le_of_le_one_left (by positivity)
      (by nlinarith [ex42T_nonneg xseq P n, ex42T_le_one xseq P n])
  have hodd : ∀ n : ℕ, ‖ex42Coeff xseq P (evenOddEquiv (.inr n))‖ ^ (2 : ℝ) ≤
      (2⁻¹ : ℝ) ^ (n + 1) := fun n ↦ by
    have hm : (2 * n + 1) % 2 = 1 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr, ex42Coeff, hm, one_ne_zero,
      ↓reduceIte, hd, Real.rpow_two, Complex.norm_real, norm_div, div_pow]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith [ex42T_nonneg xseq P n, ex42T_le_one xseq P n]),
      Real.sq_sqrt (by positivity), div_eq_mul_inv, ← inv_pow]
    exact mul_le_of_le_one_left (by positivity)
      (by nlinarith [ex42T_nonneg xseq P n, ex42T_le_one xseq P n])
  refine (evenOddEquiv.summable_iff (f := fun k ↦ ‖ex42Coeff xseq P k‖ ^ (2 : ℝ))).mp ?_
  refine Summable.sum (fun k ↦ ‖ex42Coeff xseq P (evenOddEquiv k)‖ ^ (2 : ℝ)) ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) heven
      summable_inv_two_pow_succ
  · exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hodd
      summable_inv_two_pow_succ

private noncomputable def ex42Vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (xseq : ℕ → H) (P : PureState H) : H :=
  b.repr.symm ⟨ex42Coeff xseq P, ex42Coeff_memℓp xseq P⟩

private lemma inner_ex42Vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (xseq : ℕ → H) (P Q : PureState H) :
    ⟪ex42Vec b xseq P, ex42Vec b xseq Q⟫_ℂ =
      ((∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (ex42T xseq P n * ex42T xseq Q n +
        √(1 - ex42T xseq P n ^ 2) * √(1 - ex42T xseq Q n ^ 2)) : ℝ) : ℂ) := by
  rw [ex42Vec, ex42Vec, b.repr.symm.inner_map_map, lp.inner_eq_tsum]
  change (∑' k : ℕ, ⟪ex42Coeff xseq P k, ex42Coeff xseq Q k⟫_ℂ) = _
  rw [(Equiv.tsum_eq evenOddEquiv (fun k ↦ ⟪ex42Coeff xseq P k, ex42Coeff xseq Q k⟫_ℂ)).symm]
  have hs1 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (ex42T xseq P n * ex42T xseq Q n) :=
    summable_ex42_weighted (ex42T_nonneg xseq P) (ex42T_le_one xseq P)
      (ex42T_nonneg xseq Q) (ex42T_le_one xseq Q)
  have hs2 : Summable fun n : ℕ ↦
      (2⁻¹ : ℝ) ^ (n + 1) * (√(1 - ex42T xseq P n ^ 2) * √(1 - ex42T xseq Q n ^ 2)) :=
    summable_ex42_weighted (fun n ↦ Real.sqrt_nonneg _)
      (fun n ↦ Real.sqrt_le_one.mpr (by have := ex42T_nonneg xseq P n; nlinarith))
      (fun n ↦ Real.sqrt_nonneg _)
      (fun n ↦ Real.sqrt_le_one.mpr (by have := ex42T_nonneg xseq Q n; nlinarith))
  have heven_c : (fun n : ℕ ↦
      ⟪ex42Coeff xseq P (evenOddEquiv (.inl n)), ex42Coeff xseq Q (evenOddEquiv (.inl n))⟫_ℂ) =
      fun n ↦ (((2⁻¹ : ℝ) ^ (n + 1) * (ex42T xseq P n * ex42T xseq Q n) : ℝ) : ℂ) := by
    ext n
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, ex42Coeff, Nat.mul_mod_right,
      ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2), RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_eq_mul_inv, ← inv_pow]
    ring
  have hodd_c : (fun n : ℕ ↦
      ⟪ex42Coeff xseq P (evenOddEquiv (.inr n)), ex42Coeff xseq Q (evenOddEquiv (.inr n))⟫_ℂ) =
      fun n ↦ (((2⁻¹ : ℝ) ^ (n + 1) *
        (√(1 - ex42T xseq P n ^ 2) * √(1 - ex42T xseq Q n ^ 2)) : ℝ) : ℂ) := by
    ext n
    have hm : (2 * n + 1) % 2 = 1 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr, ex42Coeff, hm, one_ne_zero, ↓reduceIte,
      hd, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), div_eq_mul_inv, ← inv_pow]
    ring
  have hs_even : Summable (fun n : ℕ ↦
      ⟪ex42Coeff xseq P (evenOddEquiv (.inl n)), ex42Coeff xseq Q (evenOddEquiv (.inl n))⟫_ℂ) := by
    rw [heven_c]
    exact Complex.summable_ofReal.mpr hs1
  have hs_odd : Summable (fun n : ℕ ↦
      ⟪ex42Coeff xseq P (evenOddEquiv (.inr n)), ex42Coeff xseq Q (evenOddEquiv (.inr n))⟫_ℂ) := by
    rw [hodd_c]
    exact Complex.summable_ofReal.mpr hs2
  rw [Summable.tsum_sum (f := fun c : ℕ ⊕ ℕ ↦
    ⟪ex42Coeff xseq P (evenOddEquiv c), ex42Coeff xseq Q (evenOddEquiv c)⟫_ℂ) hs_even hs_odd,
    heven_c, hodd_c, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_add,
    ← hs1.tsum_add hs2]
  congr 1
  exact tsum_congr fun n ↦ by ring

private lemma norm_ex42Vec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (xseq : ℕ → H) (P : PureState H) :
    ‖ex42Vec b xseq P‖ = 1 := by
  have hsq : ‖ex42Vec b xseq P‖ ^ 2 = 1 := by
    have h1 : ((‖ex42Vec b xseq P‖ ^ 2 : ℝ) : ℂ) =
        ⟪ex42Vec b xseq P, ex42Vec b xseq P⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [inner_ex42Vec] at h1
    have hterm : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (ex42T xseq P n * ex42T xseq P n +
        √(1 - ex42T xseq P n ^ 2) * √(1 - ex42T xseq P n ^ 2))) =
        fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) := by
      ext n
      have h0 := ex42T_nonneg xseq P n
      have h1' := ex42T_le_one xseq P n
      rw [Real.mul_self_sqrt (by nlinarith)]
      ring
    rw [hterm, tsum_inv_two_pow_succ, Complex.ofReal_one] at h1
    exact Complex.ofReal_injective h1
  nlinarith [norm_nonneg (ex42Vec b xseq P)]

/-- On any separable infinite-dimensional complex Hilbert space `H`, there exists an injective
nonexpansive map `φ : PureState H → PureState H` that is not induced by any linear or
conjugate-linear isometry `H → H` and is not a Wigner symmetry. -/
theorem example_injective_nonexpansive_not_isometry_of_separable_infiniteDim
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ φ : PureState H → PureState H,
      Function.Injective φ ∧
        IsNonexpansive φ ∧
        (¬ ∃ U : H →ₗᵢ[ℂ] H, ∀ (x : H) (hx : ‖x‖ = 1),
          φ (pureStateVec x hx) = pureStateVec (U x) ((U.norm_map x).trans hx)) ∧
        (¬ ∃ U : H →ₗᵢ⋆[ℂ] H, ∀ (x : H) (hx : ‖x‖ = 1),
          φ (pureStateVec x hx) = pureStateVec (U x) ((U.norm_map x).trans hx)) ∧
        ¬ IsWignerSymmetry φ := by
  obtain ⟨b⟩ := exists_hilbertBasis_nat_of_separable_infiniteDim hinf
  have hnt : Nontrivial H := ⟨⟨b 0, 0, fun h ↦ by
    have := b.orthonormal.1 0
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩⟩
  obtain ⟨xseq, hxseq, hdense⟩ := exists_dense_unit_seq_of_separable hnt
  let φ : PureState H → PureState H :=
    fun P ↦ pureStateVec (ex42Vec b xseq P) (norm_ex42Vec b xseq P)
  have hs_pair : ∀ {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1),
      Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (‖⟪x, xseq n⟫_ℂ‖ * ‖⟪y, xseq n⟫_ℂ‖ +
        √(1 - ‖⟪x, xseq n⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, xseq n⟫_ℂ‖ ^ 2)) := fun {x y} hx hy ↦ by
    have hcs1 : ∀ n, ‖⟪x, xseq n⟫_ℂ‖ ≤ 1 := fun n ↦ by
      simpa [hx, hxseq n] using norm_inner_le_norm x (xseq n)
    have hcs2 : ∀ n, ‖⟪y, xseq n⟫_ℂ‖ ≤ 1 := fun n ↦ by
      simpa [hy, hxseq n] using norm_inner_le_norm y (xseq n)
    have hs1 := summable_ex42_weighted (fun _ ↦ norm_nonneg _) hcs1 (fun _ ↦ norm_nonneg _) hcs2
    have hs2 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) *
        (√(1 - ‖⟪x, xseq n⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, xseq n⟫_ℂ‖ ^ 2)) :=
      summable_ex42_weighted (fun _ ↦ Real.sqrt_nonneg _)
        (fun n ↦ Real.sqrt_le_one.mpr (by nlinarith [hcs1 n, norm_nonneg ⟪x, xseq n⟫_ℂ]))
        (fun _ ↦ Real.sqrt_nonneg _)
        (fun n ↦ Real.sqrt_le_one.mpr (by nlinarith [hcs2 n, norm_nonneg ⟪y, xseq n⟫_ℂ]))
    exact (hs1.add hs2).congr fun n ↦ by ring
  have hnonexp : IsNonexpansive φ := by
    rw [isNonexpansive_iff]
    intro P Q
    rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
    rcases exists_pureStateVec Q with ⟨y, hy, rfl⟩
    simp only [φ, dist_pureStateVec]
    refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
    have hinner : ⟪ex42Vec b xseq (pureStateVec x hx), ex42Vec b xseq (pureStateVec y hy)⟫_ℂ =
        ((∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (‖⟪x, xseq n⟫_ℂ‖ * ‖⟪y, xseq n⟫_ℂ‖ +
          √(1 - ‖⟪x, xseq n⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, xseq n⟫_ℂ‖ ^ 2)) : ℝ) : ℂ) := by
      rw [inner_ex42Vec]
      simp_rw [ex42T_pureStateVec xseq hxseq]
    rw [hinner]
    have hle : ‖⟪x, y⟫_ℂ‖ ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (‖⟪x, xseq n⟫_ℂ‖ * ‖⟪y, xseq n⟫_ℂ‖ +
        √(1 - ‖⟪x, xseq n⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y, xseq n⟫_ℂ‖ ^ 2)) := by
      have hgeom1 : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ‖⟪x, y⟫_ℂ‖) = ‖⟪x, y⟫_ℂ‖ := by
        rw [tsum_mul_right, tsum_inv_two_pow_succ, one_mul]
      rw [← hgeom1]
      exact (summable_inv_two_pow_succ.mul_right _).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (one_step_inner_ineq hx hy (hxseq n)) (by positivity))
        (hs_pair hx hy)
    rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans hle)]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    dsimp only [φ] at hPQ
    rw [pureStateVec_eq_iff] at hPQ
    rcases hPQ with ⟨c, hc, hce⟩
    have hT : ∀ n : ℕ, ex42T xseq P n = ex42T xseq Q n := fun n ↦ by
      have hcoord := congrArg (fun v ↦ ‖b.repr v (2 * n)‖) hce
      simp only [ex42Vec, LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul] at hcoord
      simp only [ex42Coeff, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by decide : 0 < 2), Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (ex42T_nonneg _ _ _) (Real.sqrt_nonneg _))] at hcoord
      exact (div_left_inj₀ (Real.sqrt_ne_zero'.mpr (by positivity))).mp hcoord.symm
    have hdist_eq : ∀ n : ℕ, dist P (pureStateVec (xseq n) (hxseq n)) =
        dist Q (pureStateVec (xseq n) (hxseq n)) := fun n ↦ by
      rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
      rcases exists_pureStateVec Q with ⟨y, hy, rfl⟩
      have hn := hT n
      rw [ex42T_pureStateVec xseq hxseq hx n, ex42T_pureStateVec xseq hxseq hy n] at hn
      rw [dist_pureStateVec, dist_pureStateVec, hn]
    have hfun_eq : (fun R : PureState H ↦ dist P R) = (fun R : PureState H ↦ dist Q R) :=
      hdense.equalizer (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
        (funext hdist_eq)
    have h0 : dist P P = dist Q P := congrFun hfun_eq P
    rw [dist_self] at h0
    exact (dist_eq_zero.mp h0.symm).symm
  let x₀ : H := b 0
  let y₀ : H := b 1
  have hx₀ : ‖x₀‖ = 1 := b.orthonormal.1 0
  have hy₀ : ‖y₀‖ = 1 := b.orthonormal.1 1
  have h01 : ⟪x₀, y₀⟫_ℂ = 0 := b.orthonormal.2 (by decide)
  let zPlus : H := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (x₀ + y₀)
  have hzPlus : ‖zPlus‖ = 1 := norm_inv_rt2_smul_add hx₀ hy₀ h01
  let PPlus : PureState H := pureStateVec zPlus hzPlus
  have hball_ne : ∃ n : ℕ, pureStateVec (xseq n) (hxseq n) ∈ Metric.ball PPlus (1 / 2) := by
    have hmem : PPlus ∈ closure (Set.range fun n ↦ pureStateVec (xseq n) (hxseq n)) :=
      hdense PPlus
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem (1 / 2) (by norm_num)
    exact ⟨n, by simpa [Metric.mem_ball, dist_comm] using hn⟩
  obtain ⟨n₀, hn₀⟩ := hball_ne
  have hPPlus_dist_x : dist PPlus (pureStateVec x₀ hx₀) = √(1 / 2 : ℝ) := by
    rw [dist_pureStateVec]
    have hin : ⟪zPlus, x₀⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [zPlus, inner_smul_left, inner_add_left, inner_self_eq_norm_sq_to_K, hx₀,
        inner_eq_zero_symm.mpr h01]
    rw [hin, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hPPlus_dist_y : dist PPlus (pureStateVec y₀ hy₀) = √(1 / 2 : ℝ) := by
    rw [dist_pureStateVec]
    have hin : ⟪zPlus, y₀⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [zPlus, inner_smul_left, inner_add_left, inner_self_eq_norm_sq_to_K, hy₀, h01]
    rw [hin, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hrt_gt : (1 / 2 : ℝ) < √(1 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_nonneg (1 / 2)]
  have hlt_of_ne : ∀ {u : H} (hu : ‖u‖ = 1),
      pureStateVec (xseq n₀) (hxseq n₀) ≠ pureStateVec u hu → ‖⟪u, xseq n₀⟫_ℂ‖ < 1 := by
    intro u hu hne_u
    have hle : ‖⟪u, xseq n₀⟫_ℂ‖ ≤ 1 := by
      simpa [hu, hxseq n₀] using norm_inner_le_norm u (xseq n₀)
    refine lt_of_le_of_ne hle fun heq ↦ hne_u ?_
    have hmul : ‖⟪u, xseq n₀⟫_ℂ‖ = ‖u‖ * ‖xseq n₀‖ := by rw [heq, hu, hxseq n₀, mul_one]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have hxn_ne : xseq n₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hxseq n₀]; exact one_ne_zero)
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hu_ne hxn_ne).mp hmul
    have hrn : ‖r‖ = 1 := by
      have h1 := congrArg norm hr
      rw [hxseq n₀, norm_smul, hu, mul_one] at h1
      exact h1.symm
    exact ((pureStateVec_eq_iff hu (hxseq n₀)).mpr ⟨r, hrn, hr⟩).symm
  have ht_lt : ‖⟪x₀, xseq n₀⟫_ℂ‖ < 1 := hlt_of_ne hx₀ fun heq ↦ by
    rw [heq, Metric.mem_ball, dist_comm, hPPlus_dist_x] at hn₀
    linarith
  have hs_lt : ‖⟪y₀, xseq n₀⟫_ℂ‖ < 1 := hlt_of_ne hy₀ fun heq ↦ by
    rw [heq, Metric.mem_ball, dist_comm, hPPlus_dist_y] at hn₀
    linarith
  have hdist_ne : dist (φ (pureStateVec x₀ hx₀)) (φ (pureStateVec y₀ hy₀)) ≠
      dist (pureStateVec x₀ hx₀) (pureStateVec y₀ hy₀) := by
    have hpos_term : 0 < (2⁻¹ : ℝ) ^ (n₀ + 1) * (‖⟪x₀, xseq n₀⟫_ℂ‖ * ‖⟪y₀, xseq n₀⟫_ℂ‖ +
        √(1 - ‖⟪x₀, xseq n₀⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y₀, xseq n₀⟫_ℂ‖ ^ 2)) := by
      have h1 : 0 < 1 - ‖⟪x₀, xseq n₀⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪x₀, xseq n₀⟫_ℂ]
      have h2 : 0 < 1 - ‖⟪y₀, xseq n₀⟫_ℂ‖ ^ 2 := by nlinarith [norm_nonneg ⟪y₀, xseq n₀⟫_ℂ]
      have h3 : 0 < √(1 - ‖⟪x₀, xseq n₀⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y₀, xseq n₀⟫_ℂ‖ ^ 2) :=
        mul_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)
      have h4 : 0 ≤ ‖⟪x₀, xseq n₀⟫_ℂ‖ * ‖⟪y₀, xseq n₀⟫_ℂ‖ := by positivity
      positivity
    have hsum_pos : 0 < ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (‖⟪x₀, xseq n⟫_ℂ‖ * ‖⟪y₀, xseq n⟫_ℂ‖ +
        √(1 - ‖⟪x₀, xseq n⟫_ℂ‖ ^ 2) * √(1 - ‖⟪y₀, xseq n⟫_ℂ‖ ^ 2)) :=
      lt_of_lt_of_le hpos_term ((hs_pair hx₀ hy₀).le_tsum n₀ fun _ _ ↦ by positivity)
    have hinner_pos : 0 < ‖⟪ex42Vec b xseq (pureStateVec x₀ hx₀),
        ex42Vec b xseq (pureStateVec y₀ hy₀)⟫_ℂ‖ := by
      rw [inner_ex42Vec]
      simp_rw [ex42T_pureStateVec xseq hxseq]
      rwa [Complex.norm_real, Real.norm_of_nonneg hsum_pos.le]
    have hrhs : dist (pureStateVec x₀ hx₀) (pureStateVec y₀ hy₀) = 1 := by
      rw [dist_pureStateVec, h01, norm_zero]
      norm_num
    have hlhs : dist (φ (pureStateVec x₀ hx₀)) (φ (pureStateVec y₀ hy₀)) < 1 := by
      simp only [φ, dist_pureStateVec]
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      nlinarith [sq_pos_iff.mpr hinner_pos.ne']
    linarith
  exact ⟨φ, hinj, hnonexp, not_isometry_family_of_dist_ne hx₀ hy₀ hdist_ne⟩

end Example42

/-! ### Final Example (`main.tex:848-872`): Proper Subspace Extension of `Φ` -/

section ProperSubspaceExample

/-- Natural embedding of a pure state on a closed subspace `K ⊆ H` into `PureState H`. -/
noncomputable def subspaceEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (P : PureState K) :
    PureState H :=
  have : CompleteSpace K := hK.completeSpace_coe
  isometryConjPureState K.subtypeₗᵢ P

@[simp]
theorem coe_subspaceEmbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (P : PureState K) :
    ((subspaceEmbed K hK P : PureState H) : H →L[ℂ] H) =
      have : CompleteSpace K := hK.completeSpace_coe
      K.subtypeₗᵢ.toContinuousLinearMap ∘L P.1 ∘L K.subtypeₗᵢ.toContinuousLinearMap.adjoint := by
  have : CompleteSpace K := hK.completeSpace_coe
  rfl

@[simp]
theorem subspaceEmbed_pureStateVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) {x : K}
    (hx : ‖x‖ = 1) :
    subspaceEmbed K hK (pureStateVec x hx) =
      pureStateVec (x : H) (show ‖(x : H)‖ = 1 from hx) := by
  have : CompleteSpace K := hK.completeSpace_coe
  refine Subtype.ext ?_
  rw [coe_subspaceEmbed]
  ext y
  simp only [coe_comp, Function.comp_apply, coe_pureStateVec, rankOne_apply,
    LinearIsometry.coe_toContinuousLinearMap, Submodule.coe_subtypeₗᵢ,
    Submodule.subtype_apply, map_smul]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

private noncomputable def shiftEmb {ι : Type*} [Infinite ι] : ι ↪ ι := by
  classical
  let natEmb := Infinite.natEmbedding ι
  refine ⟨fun i ↦ if h : i ∈ Set.range natEmb then natEmb (Classical.choose h + 1) else i, ?_⟩
  intro a b hab
  by_cases ha : a ∈ Set.range natEmb <;> by_cases hb : b ∈ Set.range natEmb
  · simp only [ha, hb, ↓reduceDIte] at hab
    have hinj := natEmb.injective hab
    have heq : Classical.choose ha = Classical.choose hb := by omega
    rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, heq]
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact absurd ⟨Classical.choose ha + 1, hab⟩ hb
  · simp only [ha, hb, ↓reduceDIte] at hab
    exact absurd ⟨Classical.choose hb + 1, hab.symm⟩ ha
  · simpa only [ha, hb, ↓reduceDIte] using hab

private lemma zero_notMem_range_shiftEmb {ι : Type*} [Infinite ι] :
    Infinite.natEmbedding ι 0 ∉ Set.range (shiftEmb (ι := ι)) := by
  classical
  rintro ⟨i, hi⟩
  change (if h : i ∈ Set.range (Infinite.natEmbedding ι) then
    Infinite.natEmbedding ι (Classical.choose h + 1) else i) = Infinite.natEmbedding ι 0 at hi
  split_ifs at hi with h
  · have h0 := (Infinite.natEmbedding ι).injective hi
    omega
  · exact h ⟨0, hi.symm⟩

private lemma finalEx_memℓp {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (f : ι → H) (hf : Orthonormal ℂ f) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (α₀ : ι) (w : H) :
    Memℓp (fun i ↦
      if i = α₀ then ((√(‖w - K.starProjection w‖ ^ 2 + ‖⟪f α₀, w⟫_ℂ‖ ^ 2) : ℝ) : ℂ)
      else ((‖⟪f i, w⟫_ℂ‖ : ℝ) : ℂ)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hs_K : Summable fun i ↦ ‖⟪f i, w⟫_ℂ‖ ^ 2 := hf.inner_products_summable w
  have hs_fin : Summable fun i : ι ↦
      (if i = α₀ then ‖w - K.starProjection w‖ ^ 2 + ‖⟪f α₀, w⟫_ℂ‖ ^ 2
        else ‖⟪f i, w⟫_ℂ‖ ^ 2) := by
    have hdiff : (fun i : ι ↦ if i = α₀ then ‖w - K.starProjection w‖ ^ 2 + ‖⟪f α₀, w⟫_ℂ‖ ^ 2
        else ‖⟪f i, w⟫_ℂ‖ ^ 2) =
        fun i ↦ ‖⟪f i, w⟫_ℂ‖ ^ 2 + (if i = α₀ then ‖w - K.starProjection w‖ ^ 2 else 0) := by
      ext i
      split_ifs with h <;> simp [h, add_comm]
    rw [hdiff]
    exact hs_K.add (hasSum_ite_eq α₀ (‖w - K.starProjection w‖ ^ 2)).summable
  refine hs_fin.congr fun i ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  · rw [Complex.norm_real, norm_norm]

private noncomputable def finalExVec {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H) (hf : Orthonormal ℂ f)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (α₀ : ι) (w : H) : H :=
  b_e.repr.symm ⟨fun i ↦
    if i = α₀ then ((√(‖w - K.starProjection w‖ ^ 2 + ‖⟪f α₀, w⟫_ℂ‖ ^ 2) : ℝ) : ℂ)
    else ((‖⟪f i, w⟫_ℂ‖ : ℝ) : ℂ), finalEx_memℓp f hf K α₀ w⟩

private lemma finalExVec_repr {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H) (hf : Orthonormal ℂ f)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (α₀ : ι) (w : H) (i : ι) :
    b_e.repr (finalExVec b_e f hf K α₀ w) i =
      if i = α₀ then ((√(‖w - K.starProjection w‖ ^ 2 + ‖⟪f α₀, w⟫_ℂ‖ ^ 2) : ℝ) : ℂ)
      else ((‖⟪f i, w⟫_ℂ‖ : ℝ) : ℂ) := by
  rw [finalExVec, b_e.repr.apply_symm_apply]

private lemma norm_finalExVec {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H)
    (hf : Orthonormal ℂ f) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (b_f : HilbertBasis ι ℂ K) (hb_f : ∀ i, (b_f i : H) = f i)
    (α₀ : ι) (w : H) :
    ‖finalExVec b_e f hf K α₀ w‖ = ‖w‖ := by
  have hnorm_K : ‖K.orthogonalProjectionOnto w‖ ^ 2 = ∑' i : ι, ‖⟪f i, w⟫_ℂ‖ ^ 2 := by
    have h1 : ((‖K.orthogonalProjectionOnto w‖ ^ 2 : ℝ) : ℂ) =
        ⟪b_f.repr (K.orthogonalProjectionOnto w), b_f.repr (K.orthogonalProjectionOnto w)⟫_ℂ := by
      rw [b_f.repr.inner_map_map, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [lp.inner_eq_tsum] at h1
    have h2 : (∑' i : ι, ⟪b_f.repr (K.orthogonalProjectionOnto w) i,
        b_f.repr (K.orthogonalProjectionOnto w) i⟫_ℂ) =
        ((∑' i : ι, ‖⟪f i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun i ↦ ?_
      rw [b_f.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hb_f i,
        RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h2] at h1
    exact Complex.ofReal_injective h1
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection w K
  have hnorm_lhs : ‖finalExVec b_e f hf K α₀ w‖ ^ 2 =
      ‖w - K.starProjection w‖ ^ 2 + ∑' i : ι, ‖⟪f i, w⟫_ℂ‖ ^ 2 := by
    have h1 : ((‖finalExVec b_e f hf K α₀ w‖ ^ 2 : ℝ) : ℂ) =
        ⟪b_e.repr (finalExVec b_e f hf K α₀ w),
          b_e.repr (finalExVec b_e f hf K α₀ w)⟫_ℂ := by
      rw [b_e.repr.inner_map_map, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [lp.inner_eq_tsum] at h1
    have hs_K : Summable fun i : ι ↦ ‖⟪f i, w⟫_ℂ‖ ^ 2 := hf.inner_products_summable w
    have h2 : (∑' i : ι, ⟪b_e.repr (finalExVec b_e f hf K α₀ w) i,
        b_e.repr (finalExVec b_e f hf K α₀ w) i⟫_ℂ) =
        ((‖w - K.starProjection w‖ ^ 2 + ∑' i : ι, ‖⟪f i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have hadd : (∑' i : ι, ((if i = α₀ then ‖w - K.starProjection w‖ ^ 2 else (0 : ℝ)) +
          ‖⟪f i, w⟫_ℂ‖ ^ 2)) =
          ‖w - K.starProjection w‖ ^ 2 + ∑' i : ι, ‖⟪f i, w⟫_ℂ‖ ^ 2 := by
        rw [Summable.tsum_add (hasSum_ite_eq α₀ _).summable hs_K, tsum_ite_eq]
      rw [← hadd, Complex.ofReal_tsum]
      refine tsum_congr fun i ↦ ?_
      rw [finalExVec_repr]
      split_ifs with hi
      · rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          Real.sq_sqrt (by positivity), Complex.ofReal_add]
        simp [hi]
      · rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
        simp
    rw [h2] at h1
    exact Complex.ofReal_injective h1
  have hsq : ‖finalExVec b_e f hf K α₀ w‖ ^ 2 = ‖w‖ ^ 2 := by
    have hK_perp : ‖Kᗮ.orthogonalProjectionOnto w‖ = ‖w - K.starProjection w‖ := by
      change ‖(Kᗮ.orthogonalProjectionOnto w : H)‖ = _
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val]
    rw [hnorm_lhs, ← hnorm_K, hpy, hK_perp, add_comm]
  nlinarith [norm_nonneg (finalExVec b_e f hf K α₀ w), norm_nonneg w]

private lemma finalExVec_smul_unit {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H) (hf : Orthonormal ℂ f)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (α₀ : ι)
    {c : ℂ} (hc : ‖c‖ = 1) (w : H) :
    finalExVec b_e f hf K α₀ (c • w) = finalExVec b_e f hf K α₀ w := by
  apply b_e.repr.injective
  ext i
  rw [finalExVec_repr, finalExVec_repr]
  have hproj : c • w - K.starProjection (c • w) = c • (w - K.starProjection w) := by
    rw [map_smul, smul_sub]
  have hnorm_v : ‖c • w - K.starProjection (c • w)‖ = ‖w - K.starProjection w‖ := by
    rw [hproj, norm_smul, hc, one_mul]
  have hinner : ∀ j : ι, ‖⟪f j, c • w⟫_ℂ‖ = ‖⟪f j, w⟫_ℂ‖ := fun j ↦ by
    rw [inner_smul_right, norm_mul, hc, one_mul]
  simp only [hnorm_v, hinner]

private noncomputable def finalExMap {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H)
    (hf : Orthonormal ℂ f) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (b_f : HilbertBasis ι ℂ K) (hb_f : ∀ i, (b_f i : H) = f i)
    (α₀ : ι) (P : PureState H) : PureState H :=
  let w := Classical.choose ((isRankOneProjection_iff P.1).mp P.2)
  let hw := (Classical.choose_spec ((isRankOneProjection_iff P.1).mp P.2)).1
  pureStateVec (finalExVec b_e f hf K α₀ w)
    ((norm_finalExVec b_e f hf K b_f hb_f α₀ w).trans hw)

private lemma finalExMap_pureStateVec {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq ι] (b_e : HilbertBasis ι ℂ H) (f : ι → H)
    (hf : Orthonormal ℂ f) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (b_f : HilbertBasis ι ℂ K) (hb_f : ∀ i, (b_f i : H) = f i)
    (α₀ : ι) {w : H} (hw : ‖w‖ = 1) :
    finalExMap b_e f hf K b_f hb_f α₀ (pureStateVec w hw) =
      pureStateVec (finalExVec b_e f hf K α₀ w)
        ((norm_finalExVec b_e f hf K b_f hb_f α₀ w).trans hw) := by
  unfold finalExMap
  dsimp only
  let hP := (isRankOneProjection_iff (pureStateVec w hw).1).mp (pureStateVec w hw).2
  let w' := Classical.choose hP
  have hw'1 : ‖w'‖ = 1 := (Classical.choose_spec hP).1
  have hw'_eq : (pureStateVec w hw : H →L[ℂ] H) = rankOne ℂ w' w' := (Classical.choose_spec hP).2
  rw [coe_pureStateVec] at hw'_eq
  obtain ⟨c, hc, hw'c⟩ := (rankOne_self_eq_rankOne_self_iff hw hw'1).mp hw'_eq
  have hd : finalExVec b_e f hf K α₀ w' = finalExVec b_e f hf K α₀ w := by
    rw [hw'c]
    exact finalExVec_smul_unit b_e f hf K α₀ hc w
  refine Subtype.ext ?_
  change (pureStateVec (finalExVec b_e f hf K α₀ w') _ : H →L[ℂ] H) =
    (pureStateVec (finalExVec b_e f hf K α₀ w) _ : H →L[ℂ] H)
  rw [coe_pureStateVec, coe_pureStateVec, hd]

/-- On any infinite-dimensional complex Hilbert space `H`, there exist an orthonormal basis `b_e`
of `H`, a proper closed subspace `K ≠ ⊤`, an OSP `Q` spanning `K`, a unitary `U : K ≃ₗᵢ[ℂ] H`,
and a nonexpansive map `φ : PureState H → PureState H` mapping `Q` onto the COSP associated to
`b_e` and agreeing on `PureState K` with `P ↦ diagAbsMap b_e (unitaryConjPureState U P)`. -/
theorem example_proper_subspace_diagAbsMap_extension.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (ι : Type u) (b_e : HilbertBasis ι ℂ H) (K : Submodule ℂ H)
      (hKc : IsClosed (K : Set H)) (v : ι → H) (hv : Orthonormal ℂ v)
      (Q : ι → PureState H) (U : K ≃ₗᵢ[ℂ] H) (φ : PureState H → PureState H),
      K ≠ ⊤ ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = K ∧
      (∀ i, Q i = pureStateVec (v i) (hv.1 i)) ∧
      IsOSP Q ∧
      IsNonexpansive φ ∧
      (∀ i, φ (Q i) = pureStateVec (b_e i) (b_e.orthonormal.1 i)) ∧
      IsCOSP (φ ∘ Q) ∧
      (∀ (i : ι) (hvi : v i ∈ K), U ⟨v i, hvi⟩ = b_e i) ∧
      ∀ P : PureState K,
        φ (subspaceEmbed K hKc P) = diagAbsMap b_e (unitaryConjPureState U P) := by
  classical
  obtain ⟨s, b_e, _⟩ := exists_hilbertBasis ℂ H
  have hinf_s : Infinite ↥s := infinite_basis_of_not_finiteDimensional hinf b_e
  let σ : ↥s ↪ ↥s := shiftEmb
  let α₀ : ↥s := Infinite.natEmbedding ↥s 0
  have hα₀ : α₀ ∉ Set.range σ := zero_notMem_range_shiftEmb
  let v : ↥s → H := fun i ↦ b_e (σ i)
  have hv : Orthonormal ℂ v := b_e.orthonormal.comp σ σ.injective
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hKc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hK_comp : CompleteSpace K := hKc.completeSpace_coe
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hmem : b_e α₀ ∈ K := by rw [htop]; trivial
    have horth : b_e α₀ ∈ Kᗮ := by
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        exact b_e.orthonormal.2 fun h ↦ hα₀ ⟨i, h⟩
      | zero => simp
      | add _ _ _ _ hx1 hx2 => rw [inner_add_left, hx1, hx2, add_zero]
      | smul c _ _ hx1 => rw [inner_smul_left, hx1, mul_zero]
    have hbot_pt : b_e α₀ ∈ (K ⊓ Kᗮ : Submodule ℂ H) := ⟨hmem, horth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot_pt
    have h1 := b_e.orthonormal.1 α₀
    rw [hbot_pt, norm_zero] at h1
    exact zero_ne_one h1
  let fK : ↥s → K := fun i ↦ ⟨v i,
    (Submodule.span ℂ (Set.range v)).le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hfK : Orthonormal ℂ fK := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp hv i j
  have hbot : (Submodule.span ℂ (Set.range fK))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_orth : (y : H) ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        exact (Submodule.mem_orthogonal _ y).mp hy (fK i) (Submodule.subset_span ⟨i, rfl⟩)
      | zero => simp
      | add _ _ _ _ hx1 hx2 => rw [inner_add_left, hx1, hx2, add_zero]
      | smul c _ _ hx1 => rw [inner_smul_left, hx1, mul_zero]
    rw [← Submodule.orthogonal_closure] at hy_orth
    have hbot_pt : (y : H) ∈ (K ⊓ Kᗮ : Submodule ℂ H) := ⟨y.2, hy_orth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot_pt
    exact Subtype.ext hbot_pt
  let b_f : HilbertBasis ↥s ℂ K := HilbertBasis.mkOfOrthogonalEqBot hfK hbot
  have hb_f_apply : ∀ i : ↥s, (b_f i : H) = v i := fun i ↦ by
    change (HilbertBasis.mkOfOrthogonalEqBot hfK hbot i : H) = v i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  let Q : ↥s → PureState H := fun i ↦ pureStateVec (v i) (hv.1 i)
  have hQ_osp : IsOSP Q := (isOSP_pureStateVec_iff hv.1).mpr hv
  let U : K ≃ₗᵢ[ℂ] H := unitaryBasisEquiv b_f b_e (Equiv.refl ↥s)
  have hU_basis : ∀ (i : ↥s) (hvi : v i ∈ K), U ⟨v i, hvi⟩ = b_e i := fun i hvi ↦ by
    have hbf : (⟨v i, hvi⟩ : K) = b_f i := Subtype.ext (hb_f_apply i).symm
    rw [hbf]
    simp [U]
  let φ : PureState H → PureState H := finalExMap b_e v hv K b_f hb_f_apply α₀
  have hφ_nonexp : IsNonexpansive φ := by
    rw [isNonexpansive_iff]
    intro P R
    rcases exists_pureStateVec P with ⟨w, hw, rfl⟩
    rcases exists_pureStateVec R with ⟨z, hz, rfl⟩
    simp only [φ, finalExMap_pureStateVec, dist_pureStateVec]
    refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ 1)
    let v_w : H := w - K.starProjection w
    let v_z : H := z - K.starProjection z
    let wK : K := K.orthogonalProjectionOnto w
    let zK : K := K.orthogonalProjectionOnto z
    have hw_split : w = (wK : H) + v_w := by
      simp [wK, v_w, Submodule.coe_orthogonalProjectionOnto_apply]
    have hz_split : z = (zK : H) + v_z := by
      simp [zK, v_z, Submodule.coe_orthogonalProjectionOnto_apply]
    have hv_w_mem : v_w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hv_z_mem : v_z ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal z
    have hinner_split : ⟪w, z⟫_ℂ = ⟪wK, zK⟫_ℂ + ⟪v_w, v_z⟫_ℂ := by
      conv_lhs => rw [hw_split, hz_split]
      rw [inner_add_left, inner_add_right, inner_add_right]
      have h1 : ⟪(wK : H), v_z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ v_z).mp hv_z_mem (wK : H) wK.2
      have h2 : ⟪v_w, (zK : H)⟫_ℂ = 0 :=
        inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal _ v_w).mp hv_w_mem (zK : H) zK.2)
      rw [h1, h2, add_zero, zero_add]
      rfl
    have hK_tsum : ⟪wK, zK⟫_ℂ = ∑' i : ↥s, ⟪w, v i⟫_ℂ * ⟪v i, z⟫_ℂ := by
      rw [← b_f.tsum_inner_mul_inner wK zK]
      refine tsum_congr fun i ↦ ?_
      have h1 : ⟪wK, b_f i⟫_ℂ = ⟪w, v i⟫_ℂ := by
        rw [← inner_conj_symm wK (b_f i), Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
          hb_f_apply i, inner_conj_symm]
      have h2 : ⟪b_f i, zK⟫_ℂ = ⟪v i, z⟫_ℂ := by
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hb_f_apply i]
      rw [h1, h2]
    have hs_prod : Summable fun i : ↥s ↦ ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖ := by
      have hs := lp.summable_inner (𝕜 := ℂ) (b_f.repr wK) (b_f.repr zK)
      refine hs.norm.congr fun i ↦ ?_
      rw [b_f.repr_apply_apply, b_f.repr_apply_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hb_f_apply i, RCLike.inner_apply,
        norm_mul, Complex.norm_conj, mul_comm]
    have hcs_2d : ‖⟪v α₀, w⟫_ℂ‖ * ‖⟪v α₀, z⟫_ℂ‖ + ‖v_w‖ * ‖v_z‖ ≤
        √(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) * √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2) := by
      have hsq : (‖⟪v α₀, w⟫_ℂ‖ * ‖⟪v α₀, z⟫_ℂ‖ + ‖v_w‖ * ‖v_z‖) ^ 2 ≤
          (√(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) * √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (‖⟪v α₀, w⟫_ℂ‖ * ‖v_z‖ - ‖⟪v α₀, z⟫_ℂ‖ * ‖v_w‖)]
      have h_lhs_nn : 0 ≤ ‖⟪v α₀, w⟫_ℂ‖ * ‖⟪v α₀, z⟫_ℂ‖ + ‖v_w‖ * ‖v_z‖ := by positivity
      have h_rhs_nn : 0 ≤ √(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) *
          √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2) := by positivity
      nlinarith
    have hs_tail : Summable fun i : ↥s ↦
        if i = α₀ then (0 : ℝ) else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖ :=
      hs_prod.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> [exact mul_nonneg (norm_nonneg _) (norm_nonneg _); exact le_rfl])
    have hinner_psi : ⟪finalExVec b_e v hv K α₀ w, finalExVec b_e v hv K α₀ z⟫_ℂ =
        ((√(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) * √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2) +
          ∑' i : ↥s, (if i = α₀ then (0 : ℝ) else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) : ℝ) : ℂ) := by
      rw [← b_e.repr.inner_map_map, lp.inner_eq_tsum]
      have hdecomp : (∑' i : ↥s, ⟪b_e.repr (finalExVec b_e v hv K α₀ w) i,
          b_e.repr (finalExVec b_e v hv K α₀ z) i⟫_ℂ) =
          ((∑' i : ↥s, ((if i = α₀ then
            √(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) * √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2) else 0) +
            (if i = α₀ then 0 else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun i ↦ ?_
        rw [finalExVec_repr, finalExVec_repr]
        split_ifs with hi
        · simp only [v_w, v_z, RCLike.inner_apply, Complex.conj_ofReal, add_zero]
          rw [← Complex.ofReal_mul, mul_comm (√(‖w - K.starProjection w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2))]
        · simp only [RCLike.inner_apply, Complex.conj_ofReal, zero_add]
          rw [← Complex.ofReal_mul, mul_comm]
      rw [hdecomp, Summable.tsum_add (hasSum_ite_eq α₀ _).summable hs_tail, tsum_ite_eq]
    have hsplit_sum : (∑' i : ↥s, ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) =
        ‖⟪v α₀, w⟫_ℂ‖ * ‖⟪v α₀, z⟫_ℂ‖ +
          ∑' i : ↥s, (if i = α₀ then (0 : ℝ) else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) := by
      have heq : (fun i : ↥s ↦ ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) =
          fun i ↦ (if i = α₀ then ‖⟪v α₀, w⟫_ℂ‖ * ‖⟪v α₀, z⟫_ℂ‖ else 0) +
            (if i = α₀ then 0 else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) := by
        ext i; split_ifs with h <;> simp [h]
      rw [heq, Summable.tsum_add (hasSum_ite_eq α₀ _).summable hs_tail, tsum_ite_eq]
    have hle_inner : ‖⟪w, z⟫_ℂ‖ ≤
        ‖⟪finalExVec b_e v hv K α₀ w, finalExVec b_e v hv K α₀ z⟫_ℂ‖ := by
      have h1 : ‖⟪w, z⟫_ℂ‖ ≤ ‖⟪wK, zK⟫_ℂ‖ + ‖⟪v_w, v_z⟫_ℂ‖ := by
        rw [hinner_split]
        exact norm_add_le _ _
      have h2 : ‖⟪wK, zK⟫_ℂ‖ ≤ ∑' i : ↥s, ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖ := by
        rw [hK_tsum]
        have hs_c : Summable fun i : ↥s ↦ ‖⟪w, v i⟫_ℂ * ⟪v i, z⟫_ℂ‖ := by
          refine hs_prod.congr fun i ↦ ?_
          rw [norm_mul, ← inner_conj_symm (v i) w, Complex.norm_conj]
        refine (norm_tsum_le_tsum_norm hs_c).trans_eq (tsum_congr fun i ↦ ?_)
        rw [norm_mul, ← inner_conj_symm (v i) w, Complex.norm_conj]
      have h3 : ‖⟪v_w, v_z⟫_ℂ‖ ≤ ‖v_w‖ * ‖v_z‖ := norm_inner_le_norm v_w v_z
      have hrhs_nonneg : 0 ≤ √(‖v_w‖ ^ 2 + ‖⟪v α₀, w⟫_ℂ‖ ^ 2) *
          √(‖v_z‖ ^ 2 + ‖⟪v α₀, z⟫_ℂ‖ ^ 2) +
          ∑' i : ↥s, (if i = α₀ then (0 : ℝ) else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) := by
        have hts : 0 ≤ ∑' i : ↥s, (if i = α₀ then (0 : ℝ) else ‖⟪v i, w⟫_ℂ‖ * ‖⟪v i, z⟫_ℂ‖) :=
          tsum_nonneg fun i ↦ by split_ifs <;> positivity
        positivity
      rw [hinner_psi, Complex.norm_real, Real.norm_of_nonneg hrhs_nonneg]
      linarith [h1, h2, h3, hsplit_sum, hcs_2d]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_inner 2
  have hφ_Q : ∀ i : ↥s, φ (Q i) = pureStateVec (b_e i) (b_e.orthonormal.1 i) := by
    intro i
    simp only [φ, Q, finalExMap_pureStateVec]
    refine Subtype.ext ?_
    have hvec : finalExVec b_e v hv K α₀ (v i) = b_e i := by
      apply b_e.repr.injective
      ext j
      have hvi_mem : v i ∈ K :=
        (Submodule.span ℂ (Set.range v)).le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩)
      have hproj : v i - K.starProjection (v i) = 0 := by
        rw [Submodule.eq_starProjection_of_mem_orthogonal hvi_mem (by simp)]
        simp
      rw [finalExVec_repr, b_e.repr_self, lp.single_apply, Pi.single_apply, hproj, norm_zero]
      by_cases hj : j = α₀
      · subst hj
        simp only [↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), zero_add,
          Real.sqrt_sq (norm_nonneg _)]
        by_cases hij : i = α₀
        · subst hij; simp [hv.1 α₀]
        · have hin : ⟪v α₀, v i⟫_ℂ = 0 := hv.2 (Ne.symm hij)
          simp [hin, Ne.symm hij]
      · simp only [hj, ↓reduceIte]
        by_cases hij : j = i
        · subst hij; simp [hv.1 j]
        · have hin : ⟪v j, v i⟫_ℂ = 0 := hv.2 hij
          simp [hin, hij]
    simp [hvec]
  have hφQ_cosp : IsCOSP (φ ∘ Q) := by
    have heq : φ ∘ Q = fun i ↦ pureStateVec (b_e i) (b_e.orthonormal.1 i) := funext hφ_Q
    rw [heq]
    exact isCOSP_hilbertBasis b_e
  have hφ_ext : ∀ P : PureState K,
      φ (subspaceEmbed K hKc P) = diagAbsMap b_e (unitaryConjPureState U P) := by
    intro P
    rcases exists_pureStateVec P with ⟨x, hx, rfl⟩
    have hx_norm : ‖(x : H)‖ = 1 := hx
    have h1 : unitaryConjPureState U (pureStateVec x hx) =
        pureStateVec (U x) ((U.norm_map x).trans hx) :=
      Subtype.ext (by simp)
    rw [subspaceEmbed_pureStateVec, h1, diagAbsMap_pureStateVec]
    dsimp only [φ]
    rw [finalExMap_pureStateVec b_e v hv K b_f hb_f_apply α₀ hx_norm]
    refine Subtype.ext ?_
    have hvec : finalExVec b_e v hv K α₀ (x : H) = diagAbsVec b_e (U x) := by
      apply b_e.repr.injective
      ext j
      have hproj : (x : H) - K.starProjection (x : H) = 0 := by
        rw [Submodule.eq_starProjection_of_mem_orthogonal x.2 (by simp)]
        simp
      have hU_repr : b_e.repr (U x) j = ⟪v j, (x : H)⟫_ℂ := by
        dsimp only [U]
        rw [unitaryBasisEquiv_repr_apply, Equiv.refl_symm, Equiv.refl_apply,
          b_f.repr_apply_apply, ← hb_f_apply j]
        rfl
      rw [finalExVec_repr, diagAbsVec_repr, hU_repr, hproj, norm_zero]
      split_ifs with hj
      · subst hj
        simp [Real.sqrt_sq (norm_nonneg _)]
      · rfl
    simp [hvec]
  exact ⟨↥s, b_e, K, hKc, v, hv, Q, U, φ, hK_ne_top, rfl, fun _ ↦ rfl, hQ_osp, hφ_nonexp,
    hφ_Q, hφQ_cosp, hU_basis, hφ_ext⟩

end ProperSubspaceExample

/-! ### Joint Non-Vacuity Checks -/

section JointNonVacuity

/-- Joint non-vacuity witness for finite-dimensional Hilbert space hypotheses:
`EuclideanSpace ℂ (Fin 3)` is complete, finite-dimensional, and satisfies `3 ≤ Module.rank ℂ _`.
-/
theorem nonvacuity_euclideanSpace_three :
    CompleteSpace (EuclideanSpace ℂ (Fin 3)) ∧
      FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      3 ≤ Module.rank ℂ (EuclideanSpace ℂ (Fin 3)) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by simp
  rw [← Module.finrank_eq_rank, hfin]
  exact le_rfl

/-- Joint non-vacuity witness for separable infinite-dimensional Hilbert space hypotheses:
`lp (fun _ : ℕ ↦ ℂ) 2` is complete, separable, infinite-dimensional, and satisfies
`3 ≤ Module.rank ℂ _`. -/
theorem nonvacuity_lp_nat_two :
    CompleteSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have hrank_aleph0 : Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa using b.orthonormal.linearIndependent.cardinal_le_rank
  have hnotfin : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
    (Module.rank_lt_aleph0 (R := ℂ) (M := lp (fun _ : ℕ ↦ ℂ) 2)).not_ge hrank_aleph0
  have h3 : 3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (Cardinal.natCast_le_aleph0 (n := 3)).trans hrank_aleph0
  exact ⟨inferInstance, hsep, hnotfin, h3⟩

/-- Joint non-vacuity instantiation of the three infinite-dimensional counterexamples on the
concrete separable infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem nonvacuity_optimalityExamples_lp_nat_two :
    (∃ φ : PureState (lp (fun _ : ℕ ↦ ℂ) 2) → PureState (lp (fun _ : ℕ ↦ ℂ) 2),
      IsNoncontractive φ ∧ ¬ IsWignerSymmetry φ) ∧
    (∃ φ : PureState (lp (fun _ : ℕ ↦ ℂ) 2) → PureState (lp (fun _ : ℕ ↦ ℂ) 2),
      Function.Injective φ ∧ IsNonexpansive φ ∧ ¬ IsWignerSymmetry φ) ∧
    (∃ (ι : Type) (b_e : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (K : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (hKc : IsClosed (K : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
      (Q : ι → PureState (lp (fun _ : ℕ ↦ ℂ) 2))
      (U : K ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (φ : PureState (lp (fun _ : ℕ ↦ ℂ) 2) → PureState (lp (fun _ : ℕ ↦ ℂ) 2)),
      K ≠ ⊤ ∧ IsOSP Q ∧ IsNonexpansive φ ∧ IsCOSP (φ ∘ Q) ∧
        ∀ P : PureState K,
          φ (subspaceEmbed K hKc P) = diagAbsMap b_e (unitaryConjPureState U P)) := by
  obtain ⟨_, _, hnotfin, _⟩ := nonvacuity_lp_nat_two
  obtain ⟨φ₁, h1, _, _, hw1⟩ := example_noncontractive_not_isometry_of_infiniteDim hnotfin
  obtain ⟨φ₂, hinj, hne, _, _, hw2⟩ :=
    example_injective_nonexpansive_not_isometry_of_separable_infiniteDim hnotfin
  obtain ⟨ι, b_e, K, hKc, _, _, Q, U, φ₃, hKne, _, _, hQosp, hφ3ne, _, hφ3cosp, _, hφ3ext⟩ :=
    example_proper_subspace_diagAbsMap_extension hnotfin
  exact ⟨⟨φ₁, h1, hw1⟩, ⟨φ₂, hinj, hne, hw2⟩,
    ⟨ι, b_e, K, hKc, Q, U, φ₃, hKne, hQosp, hφ3ne, hφ3cosp, hφ3ext⟩⟩

end JointNonVacuity

end Papers.arxiv_2305_05123
