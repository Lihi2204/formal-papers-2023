module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2303_13693.ToeplitzOperator

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Finite Toeplitz Sections, Galerkin Projection, and $\ell^2$ Stability (Section 2.1)

This module formalizes the finite-section and stability-converse half of Section 2.1
(, Eqs. `\eqref{E:Res1D}`, `\eqref{E:discfin}`, `\eqref{E:discinf}`,
Proposition 2.1 ) of Martin Costabel's *Convergence of a simple
discretization of the finite Hilbert transformation* (`arXiv:2303.13693v2`):

1. **Finite sections $T^N$ on $\ell^2(\mathrm{Fin}\,M)$ and $\ell^2(S)$ (`\eqref{E:Res1D}`)**:
   `discreteHilbertOp M` and `discreteHilbertSubOp S` are isometric compressions of
   `toeplitzHilbertOp`, hence self-adjoint with numerical range and eigenvalues in $[-1, 1]$ and
   uniform resolvent bound `‖(lam • 1 - T^N)⁻¹‖ ≤ dist(lam, [-1, 1])⁻¹` for `lam ∉ [-1, 1]`.
2. **Galerkin projection, Céa's identity, and stability converse (`\eqref{E:discfin}`,
   `\eqref{E:discinf}`, Proposition 2.1 )**:
   for a fixed grid origin $a_0 \in (a, b)$, the coordinate projections `gridProj a b a0 N` converge
   strongly to the identity on $\ell^2(\mathbb{Z})$, satisfy Céa's quasi-optimality identity
   $U - U^N = (\mathrm{Id} - R_N^{-1} P_N (\lambda\mathrm{Id} - T))(U - P_N U)$, and yield that
   uniform resolvent boundedness `‖(lam • 1 - T^N)⁻¹‖ ≤ C_S` implies invertibility of
   `lam • 1 - toeplitzHilbertOp`, `lam ∉ [-1, 1]`, and `C_S⁻¹ ≤ dist(lam, [-1, 1])`.

## Main declarations

- `Papers.arxiv_2303_13693.extendLpOfEmbedding`,
  `Papers.arxiv_2303_13693.restrictLpOfEmbedding`,
  `Papers.arxiv_2303_13693.toeplitzSectionOp`,
  `Papers.arxiv_2303_13693.discreteHilbertOp`,
  `Papers.arxiv_2303_13693.discreteHilbertSubOp`,
  `Papers.arxiv_2303_13693.eigenvalues_discreteHilbertMatrix_mem_Icc`,
  `Papers.arxiv_2303_13693.spectrum_discreteHilbertMatrix_subset`,
  `Papers.arxiv_2303_13693.norm_resolvent_discreteHilbertOp_le`,
  `Papers.arxiv_2303_13693.norm_resolvent_discreteHilbertSubOp_le`.
- `Papers.arxiv_2303_13693.gridProj`,
  `Papers.arxiv_2303_13693.tendsto_gridProj_of_mem_Ioo`,
  `Papers.arxiv_2303_13693.cea_galerkin_error_eq`,
  `Papers.arxiv_2303_13693.cea_galerkin_error_norm_le`,
  `Papers.arxiv_2303_13693.isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound`,
  `Papers.arxiv_2303_13693.notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1
  (, Eqs. `\eqref{E:Res1D}`, `\eqref{E:discfin}`, `\eqref{E:discinf}`,
  Proposition 2.1 ):
  `extendLpOfEmbedding`, `restrictLpOfEmbedding`, `toeplitzSectionOp`, `discreteHilbertOp`,
  `discreteHilbertSubOp`, `eigenvalues_discreteHilbertMatrix_mem_Icc`,
  `norm_resolvent_discreteHilbertOp_le`, `norm_resolvent_discreteHilbertSubOp_le`, `gridProj`,
  `tendsto_gridProj_of_mem_Ioo`, `cea_galerkin_error_eq`,
  `isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound`,
  `notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- Canonical embedding of `Fin M` into `ℤ` mapping `i` to `(i : ℤ)`. -/
def finIntEmbedding (M : ℕ) : Fin M ↪ ℤ :=
  ⟨fun i ↦ (i : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩

private def coordEvalCLM {α : Type*} (i : α) : lp (fun _ : α ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i)

private lemma lp_single_eq_smul_one {α : Type*} [DecidableEq α] (i : α) (c : ℂ) :
    lp.single (E := fun _ : α ↦ ℂ) 2 i c = c • lp.single (E := fun _ : α ↦ ℂ) 2 i 1 := by
  ext j
  simp [lp.single_apply, Pi.single_apply]

/-! ### 1. Finite Sections $T^N$ on $\ell^2(\mathrm{Fin}\,M)$ and $\ell^2(S)$ -/

/-- Extension by zero of an $\ell^2(\alpha)$ sequence along an injection `ι : α ↪ ℤ`. -/
def extendLpOfEmbedding {α : Type*} (ι : α ↪ ℤ) :
    lp (fun _ : α ↦ ℂ) 2 →ₗᵢ[ℂ] l2Int where
  toFun u :=
    ⟨Function.extend ι (fun i : α ↦ u i) 0,
      show Memℓp (Function.extend ι (fun i : α ↦ u i) 0) 2 from by
      rw [memℓp_gen_iff (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hterm : (fun m : ℤ ↦ ‖Function.extend ι (fun i : α ↦ u i) 0 m‖ ^ 2) =
          Function.extend ι (fun i : α ↦ ‖u i‖ ^ 2) 0 := by
        ext m
        by_cases hm : m ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hm
          simp [ι.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hm]
      have hu2 : Summable (fun i : α ↦ ‖u i‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (by norm_num)).mp u.2
      rw [hterm]
      exact (summable_extend_zero ι.injective).mpr hu2⟩
  map_add' u v := by
    ext m
    change Function.extend ι (fun i : α ↦ (u + v) i) 0 m =
      Function.extend ι (fun i : α ↦ u i) 0 m + Function.extend ι (fun i : α ↦ v i) 0 m
    by_cases hm : m ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hm
      rw [ι.injective.extend_apply, ι.injective.extend_apply, ι.injective.extend_apply,
        lp.coeFn_add, Pi.add_apply]
    · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm,
        Function.extend_apply' _ _ _ hm, Pi.zero_apply, add_zero]
  map_smul' c u := by
    ext m
    change Function.extend ι (fun i : α ↦ (c • u) i) 0 m =
      c * Function.extend ι (fun i : α ↦ u i) 0 m
    by_cases hm : m ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hm
      rw [ι.injective.extend_apply, ι.injective.extend_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
    · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm, Pi.zero_apply,
        mul_zero]
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    congr 1
    have hterm : (fun m : ℤ ↦ ‖Function.extend ι (fun i : α ↦ u i) 0 m‖ ^ 2) =
        Function.extend ι (fun i : α ↦ ‖u i‖ ^ 2) 0 := by
      ext m
      by_cases hm : m ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := hm
        simp [ι.injective.extend_apply]
      · simp [Function.extend_apply' _ _ _ hm]
    change ∑' (i : ℤ), ‖Function.extend ι (fun k : α ↦ u k) 0 i‖ ^ 2 = ∑' (i : α), ‖u i‖ ^ 2
    rw [hterm]
    exact tsum_extend_zero ι.injective _

/-- Evaluating `extendLpOfEmbedding ι u` at `ι i` recovers `u i`. -/
@[simp]
theorem extendLpOfEmbedding_apply_self {α : Type*} (ι : α ↪ ℤ)
    (u : lp (fun _ : α ↦ ℂ) 2) (i : α) :
    extendLpOfEmbedding ι u (ι i) = u i :=
  ι.injective.extend_apply (fun k : α ↦ u k) 0 i

/-- Evaluating `extendLpOfEmbedding ι u` outside `Set.range ι` yields `0`. -/
theorem extendLpOfEmbedding_apply_of_notMem_range {α : Type*} (ι : α ↪ ℤ)
    (u : lp (fun _ : α ↦ ℂ) 2) {m : ℤ} (hm : m ∉ Set.range ι) :
    extendLpOfEmbedding ι u m = 0 :=
  Function.extend_apply' (fun k : α ↦ u k) (0 : ℤ → ℂ) m hm

/-- Extending a standard basis vector `lp.single 2 j c` along `ι` yields
`lp.single 2 (ι j) c`. -/
@[simp]
theorem extendLpOfEmbedding_single {α : Type*} [DecidableEq α] (ι : α ↪ ℤ) (j : α) (c : ℂ) :
    extendLpOfEmbedding ι (lp.single 2 j c) = lp.single 2 (ι j) c := by
  ext m
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hm
    rw [extendLpOfEmbedding_apply_self]
    simp only [lp.single_apply, Pi.single_apply, ι.injective.eq_iff]
  · rw [extendLpOfEmbedding_apply_of_notMem_range ι _ hm]
    have hne : m ≠ ι j := fun h ↦ hm ⟨j, h.symm⟩
    simp [lp.single_apply, hne]

/-- Orthogonal coordinate restriction from $\ell^2(\mathbb{Z})$ to $\ell^2(\alpha)$ along an
injection `ι : α ↪ ℤ`. -/
def restrictLpOfEmbedding {α : Type*} (ι : α ↪ ℤ) :
    l2Int →L[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun i ↦ x (ι i), show Memℓp (fun i ↦ x (ι i)) 2 from by
          rw [memℓp_gen_iff (by norm_num)]
          exact ((memℓp_gen_iff (by norm_num)).mp x.2).comp_injective ι.injective⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
      have hx2 := (memℓp_gen_iff (by norm_num)).mp x.2
      exact (hx2.comp_injective ι.injective).tsum_le_tsum_of_inj ι ι.injective
        (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hx2)

/-- Pointwise coordinate formula for `restrictLpOfEmbedding ι x` at `i : α`. -/
@[simp]
theorem restrictLpOfEmbedding_apply {α : Type*} (ι : α ↪ ℤ) (x : l2Int) (i : α) :
    restrictLpOfEmbedding ι x i = x (ι i) :=
  rfl

/-- Restricting `extendLpOfEmbedding ι u` back along `ι` recovers `u`. -/
@[simp]
theorem restrictLpOfEmbedding_extendLpOfEmbedding {α : Type*} (ι : α ↪ ℤ)
    (u : lp (fun _ : α ↦ ℂ) 2) :
    restrictLpOfEmbedding ι (extendLpOfEmbedding ι u) = u := by
  ext i
  exact extendLpOfEmbedding_apply_self ι u i

/-- Adjoint identity `⟪extendLpOfEmbedding ι u, x⟫ = ⟪u, restrictLpOfEmbedding ι x⟫`. -/
theorem inner_extendLpOfEmbedding_left {α : Type*} (ι : α ↪ ℤ)
    (u : lp (fun _ : α ↦ ℂ) 2) (x : l2Int) :
    ⟪extendLpOfEmbedding ι u, x⟫_ℂ = ⟪u, restrictLpOfEmbedding ι x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hterm : (fun m : ℤ ↦ inner ℂ (extendLpOfEmbedding ι u m) (x m)) =
      Function.extend ι (fun i : α ↦ inner ℂ (u i) (x (ι i))) 0 := by
    ext m
    by_cases hm : m ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hm
      simp [ι.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm, extendLpOfEmbedding_apply_of_notMem_range ι _ hm]
  rw [hterm]
  exact tsum_extend_zero ι.injective _

/-- The Hilbert-space adjoint of `extendLpOfEmbedding ι` is `restrictLpOfEmbedding ι`. -/
theorem adjoint_extendLpOfEmbedding {α : Type*} (ι : α ↪ ℤ) :
    (extendLpOfEmbedding ι).toContinuousLinearMap.adjoint = restrictLpOfEmbedding ι := by
  refine ((eq_adjoint_iff (restrictLpOfEmbedding ι)
    (extendLpOfEmbedding ι).toContinuousLinearMap).2 fun x u ↦ ?_).symm
  calc ⟪restrictLpOfEmbedding ι x, u⟫_ℂ
      = starRingEnd ℂ ⟪u, restrictLpOfEmbedding ι x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪extendLpOfEmbedding ι u, x⟫_ℂ := by rw [inner_extendLpOfEmbedding_left]
    _ = ⟪x, extendLpOfEmbedding ι u⟫_ℂ := inner_conj_symm _ _

/-- Compression of `toeplitzHilbertOp` along an index embedding `ι : α ↪ ℤ`. -/
def toeplitzSectionOp {α : Type*} (ι : α ↪ ℤ) :
    lp (fun _ : α ↦ ℂ) 2 →L[ℂ] lp (fun _ : α ↦ ℂ) 2 :=
  restrictLpOfEmbedding ι ∘L toeplitzHilbertOp ∘L
    (extendLpOfEmbedding ι).toContinuousLinearMap

/-- Unfolding lemma for `toeplitzSectionOp`. -/
theorem toeplitzSectionOp_def {α : Type*} (ι : α ↪ ℤ) :
    toeplitzSectionOp ι =
      restrictLpOfEmbedding ι ∘L toeplitzHilbertOp ∘L
        (extendLpOfEmbedding ι).toContinuousLinearMap :=
  rfl

/-- Expresses `toeplitzSectionOp ι` as the compression of `toeplitzHilbertOp` by
`extendLpOfEmbedding ι` and its Hilbert-space adjoint. -/
theorem toeplitzSectionOp_eq_compression {α : Type*} (ι : α ↪ ℤ) :
    toeplitzSectionOp ι =
      (extendLpOfEmbedding ι).toContinuousLinearMap.adjoint ∘L toeplitzHilbertOp ∘L
        (extendLpOfEmbedding ι).toContinuousLinearMap := by
  rw [adjoint_extendLpOfEmbedding, toeplitzSectionOp_def]

/-- Matrix-entry action of `toeplitzSectionOp ι` on `lp.single 2 j 1`. -/
@[simp]
theorem toeplitzSectionOp_single_apply {α : Type*} [DecidableEq α] (ι : α ↪ ℤ) (i j : α) :
    (toeplitzSectionOp ι (lp.single 2 j 1)) i = discreteHilbertEntry (ι i) (ι j) := by
  rw [toeplitzSectionOp_def, comp_apply, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, extendLpOfEmbedding_single,
    restrictLpOfEmbedding_apply, toeplitzHilbertOp_single_apply]

/-- `toeplitzSectionOp ι` is self-adjoint on $\ell^2(\alpha)$. -/
theorem isSelfAdjoint_toeplitzSectionOp {α : Type*} (ι : α ↪ ℤ) :
    IsSelfAdjoint (toeplitzSectionOp ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_toeplitzHilbertOp
  calc ⟪toeplitzSectionOp ι u, v⟫_ℂ
      = star ⟪v, restrictLpOfEmbedding ι
          (toeplitzHilbertOp (extendLpOfEmbedding ι u))⟫_ℂ := by
          rw [toeplitzSectionOp_def, comp_apply, comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, RCLike.star_def, inner_conj_symm]
    _ = star ⟪extendLpOfEmbedding ι v, toeplitzHilbertOp (extendLpOfEmbedding ι u)⟫_ℂ := by
          rw [inner_extendLpOfEmbedding_left]
    _ = ⟪toeplitzHilbertOp (extendLpOfEmbedding ι u), extendLpOfEmbedding ι v⟫_ℂ := by
          rw [RCLike.star_def, inner_conj_symm]
    _ = ⟪extendLpOfEmbedding ι u, toeplitzHilbertOp (extendLpOfEmbedding ι v)⟫_ℂ :=
          hsym _ _
    _ = ⟪u, toeplitzSectionOp ι v⟫_ℂ := by
          rw [inner_extendLpOfEmbedding_left, toeplitzSectionOp_def, comp_apply, comp_apply,
            LinearIsometry.coe_toContinuousLinearMap]

/-- The numerical range of `toeplitzSectionOp ι` is contained in `[-1, 1]`
(`Complex.ofReal '' Icc (-1 : ℝ) 1`). -/
theorem numericalRange_toeplitzSectionOp_subset {α : Type*} (ι : α ↪ ℤ) :
    (toeplitzSectionOp ι).numericalRange ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_numericalRange_iff.mp hz
  have hmem : ⟪extendLpOfEmbedding ι u, toeplitzHilbertOp (extendLpOfEmbedding ι u)⟫_ℂ ∈
      toeplitzHilbertOp.numericalRange :=
    toeplitzHilbertOp.inner_apply_self_mem_numericalRange
      ((extendLpOfEmbedding ι).norm_map u |>.trans hu)
  have heq : ⟪u, toeplitzSectionOp ι u⟫_ℂ =
      ⟪extendLpOfEmbedding ι u, toeplitzHilbertOp (extendLpOfEmbedding ι u)⟫_ℂ := by
    rw [toeplitzSectionOp_def, comp_apply, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ← inner_extendLpOfEmbedding_left]
  rw [heq]
  exact numericalRange_toeplitzHilbertOp_subset hmem

private lemma resolvent_bound_of_numericalRange_subset_Icc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} (hsub : B.numericalRange ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1)
    {lam : ℂ} (hlam : lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    ∃ hunit : IsUnit (lam • (1 : H →L[ℂ] H) - B),
      ‖(hunit.unit.inv : H →L[ℂ] H)‖ ≤
        (Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1))⁻¹ := by
  set S : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hS_ne : S.Nonempty := ⟨0, 0, by norm_num, by simp⟩
  have hS_closed : IsClosed S := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hlam_cl : lam ∉ closure S := by rwa [hS_closed.closure_eq]
  have hnot_spec : lam ∉ spectrum ℂ B := fun hm ↦
    hlam_cl (closure_mono hsub (B.spectrum_subset_closure_numericalRange hm))
  have hunit : IsUnit (lam • (1 : H →L[ℂ] H) - B) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot_spec
  refine ⟨hunit, ?_⟩
  rcases subsingleton_or_nontrivial H with hsubH | _
  · have hz : (hunit.unit.inv : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    exact inv_nonneg.mpr Metric.infDist_nonneg
  · have hδS : 0 < Metric.infDist lam S := (Metric.infDist_pos_iff_notMem_closure hS_ne).mp hlam_cl
    refine opNorm_le_bound _ (inv_nonneg.mpr hδS.le) fun y ↦ ?_
    set x := (hunit.unit.inv : H →L[ℂ] H) y
    have hx : (lam • (1 : H →L[ℂ] H) - B) x = y :=
      DFunLike.congr_fun hunit.unit.val_inv y
    have hcoerc : Metric.infDist lam S * ‖x‖ ≤ ‖y‖ := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        set u : H := ((‖x‖ : ℝ)⁻¹ : ℂ) • x
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hpos.ne']
        have hmemS : ⟪u, B u⟫_ℂ ∈ S := hsub (B.inner_apply_self_mem_numericalRange hu)
        have h1 : Metric.infDist lam S ≤ ‖(lam • (1 : H →L[ℂ] H) - B) u‖ := by
          calc Metric.infDist lam S ≤ dist lam ⟪u, B u⟫_ℂ := Metric.infDist_le_dist_of_mem hmemS
            _ = ‖lam - ⟪u, B u⟫_ℂ‖ := dist_eq_norm _ _
            _ = ‖⟪u, (lam • (1 : H →L[ℂ] H) - B) u⟫_ℂ‖ := by
                congr 1
                simp only [sub_apply, smul_apply, one_def, id_apply, inner_sub_right,
                  inner_smul_right]
                rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one]
            _ ≤ ‖u‖ * ‖(lam • (1 : H →L[ℂ] H) - B) u‖ := norm_inner_le_norm _ _
            _ = ‖(lam • (1 : H →L[ℂ] H) - B) u‖ := by rw [hu, one_mul]
        have hscale : (lam • (1 : H →L[ℂ] H) - B) u = ((‖x‖ : ℝ)⁻¹ : ℂ) • y := by
          rw [← hx]
          simp [u, map_smul]
        rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)] at h1
        calc Metric.infDist lam S * ‖x‖ ≤ (‖x‖⁻¹ * ‖y‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right h1 hpos.le
          _ = ‖y‖ := by rw [mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    calc ‖x‖ = (Metric.infDist lam S)⁻¹ * (Metric.infDist lam S * ‖x‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hδS.ne', one_mul]
      _ ≤ (Metric.infDist lam S)⁻¹ * ‖y‖ :=
          mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hδS.le)

/-- The finite discrete Hilbert operator $T^N : \ell^2(\mathrm{Fin}\,M) \to \ell^2(\mathrm{Fin}\,M)$
defined by compressing `toeplitzHilbertOp` along `i ↦ (i : ℤ)`. -/
def discreteHilbertOp (M : ℕ) : l2Fin M →L[ℂ] l2Fin M :=
  toeplitzSectionOp (finIntEmbedding M)

/-- Unfolding lemma for `discreteHilbertOp`. -/
theorem discreteHilbertOp_def (M : ℕ) :
    discreteHilbertOp M = toeplitzSectionOp (finIntEmbedding M) :=
  rfl

/-- The discrete Hilbert operator $T^N : \ell^2(S) \to \ell^2(S)$ on a grid index set
$S \subseteq \mathbb{Z}$ defined by compressing `toeplitzHilbertOp` along
`Function.Embedding.subtype (· ∈ S)`. -/
def discreteHilbertSubOp (S : Set ℤ) : l2Sub S →L[ℂ] l2Sub S :=
  toeplitzSectionOp (Function.Embedding.subtype (· ∈ S))

/-- Unfolding lemma for `discreteHilbertSubOp`. -/
theorem discreteHilbertSubOp_def (S : Set ℤ) :
    discreteHilbertSubOp S = toeplitzSectionOp (Function.Embedding.subtype (· ∈ S)) :=
  rfl

/-- Action of `discreteHilbertOp M` on `lp.single 2 j 1` gives `discreteHilbertMatrix M i j`. -/
@[simp]
theorem discreteHilbertOp_single_apply (M : ℕ) (i j : Fin M) :
    (discreteHilbertOp M (lp.single 2 j 1)) i = discreteHilbertMatrix M i j :=
  toeplitzSectionOp_single_apply (finIntEmbedding M) i j

/-- Matrix-vector product formula
`(discreteHilbertOp M u) i = ∑ j, discreteHilbertMatrix M i j * u j`
showing that `discreteHilbertOp M` represents `discreteHilbertMatrix M`. -/
theorem discreteHilbertOp_apply (M : ℕ) (u : l2Fin M) (i : Fin M) :
    (discreteHilbertOp M u) i = ∑ j : Fin M, discreteHilbertMatrix M i j * u j := by
  have hsum := ((coordEvalCLM i ∘L discreteHilbertOp M).hasSum
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u))
  have ht := hsum.tsum_eq
  change (coordEvalCLM i ∘L discreteHilbertOp M) u = _
  rw [← ht, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change coordEvalCLM i (discreteHilbertOp M (lp.single 2 j (u j))) =
    discreteHilbertMatrix M i j * u j
  rw [lp_single_eq_smul_one, map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  exact discreteHilbertOp_single_apply M i j

/-- Action of `discreteHilbertSubOp S` on `lp.single 2 j 1` gives
`discreteHilbertEntry (i : ℤ) (j : ℤ)`. -/
@[simp]
theorem discreteHilbertSubOp_single_apply (S : Set ℤ) (i j : S) :
    (discreteHilbertSubOp S (lp.single 2 j 1)) i = discreteHilbertEntry (i : ℤ) (j : ℤ) :=
  toeplitzSectionOp_single_apply (Function.Embedding.subtype (· ∈ S)) i j

/-- `discreteHilbertOp M` is self-adjoint on $\ell^2(\mathrm{Fin}\,M)$. -/
theorem isSelfAdjoint_discreteHilbertOp (M : ℕ) : IsSelfAdjoint (discreteHilbertOp M) :=
  isSelfAdjoint_toeplitzSectionOp (finIntEmbedding M)

/-- `discreteHilbertSubOp S` is self-adjoint on $\ell^2(S)$. -/
theorem isSelfAdjoint_discreteHilbertSubOp (S : Set ℤ) : IsSelfAdjoint (discreteHilbertSubOp S) :=
  isSelfAdjoint_toeplitzSectionOp (Function.Embedding.subtype (· ∈ S))

/-- The numerical range of `discreteHilbertOp M` is contained in `[-1, 1]`
(`Complex.ofReal '' Icc (-1 : ℝ) 1`). -/
theorem numericalRange_discreteHilbertOp_subset (M : ℕ) :
    (discreteHilbertOp M).numericalRange ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1 :=
  numericalRange_toeplitzSectionOp_subset (finIntEmbedding M)

/-- The numerical range of `discreteHilbertSubOp S` is contained in `[-1, 1]`
(`Complex.ofReal '' Icc (-1 : ℝ) 1`). -/
theorem numericalRange_discreteHilbertSubOp_subset (S : Set ℤ) :
    (discreteHilbertSubOp S).numericalRange ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1 :=
  numericalRange_toeplitzSectionOp_subset (Function.Embedding.subtype (· ∈ S))

/-- Uniform resolvent estimate \eqref{E:Res1D} for `discreteHilbertOp M`. -/
theorem isUnit_sub_discreteHilbertOp (M : ℕ) {lam : ℂ}
    (hlam : lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    IsUnit (lam • (1 : l2Fin M →L[ℂ] l2Fin M) - discreteHilbertOp M) :=
  (resolvent_bound_of_numericalRange_subset_Icc
    (numericalRange_discreteHilbertOp_subset M) hlam).choose

/-- Uniform resolvent norm bound for `discreteHilbertOp M`: for `lam ∉ [-1, 1]`,
`‖(lam • 1 - discreteHilbertOp M)⁻¹‖` is bounded by
`(Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1))⁻¹`. -/
theorem norm_resolvent_discreteHilbertOp_le (M : ℕ) {lam : ℂ}
    (hlam : lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    ‖((isUnit_sub_discreteHilbertOp M hlam).unit.inv : l2Fin M →L[ℂ] l2Fin M)‖ ≤
      (Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1))⁻¹ := by
  obtain ⟨hunit, hbound⟩ := resolvent_bound_of_numericalRange_subset_Icc
    (numericalRange_discreteHilbertOp_subset M) hlam
  have hu_eq : (isUnit_sub_discreteHilbertOp M hlam).unit = hunit.unit :=
    Units.ext ((IsUnit.unit_spec _).trans (IsUnit.unit_spec _).symm)
  rw [hu_eq]
  exact hbound

/-- Uniform resolvent estimate \eqref{E:Res1D} for `discreteHilbertSubOp S`. -/
theorem isUnit_sub_discreteHilbertSubOp (S : Set ℤ) {lam : ℂ}
    (hlam : lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    IsUnit (lam • (1 : l2Sub S →L[ℂ] l2Sub S) - discreteHilbertSubOp S) :=
  (resolvent_bound_of_numericalRange_subset_Icc
    (numericalRange_discreteHilbertSubOp_subset S) hlam).choose

/-- Uniform resolvent norm bound for `discreteHilbertSubOp S`: for `lam ∉ [-1, 1]`,
`‖(lam • 1 - discreteHilbertSubOp S)⁻¹‖` is bounded by
`(Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1))⁻¹`. -/
theorem norm_resolvent_discreteHilbertSubOp_le (S : Set ℤ) {lam : ℂ}
    (hlam : lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1) :
    ‖((isUnit_sub_discreteHilbertSubOp S hlam).unit.inv : l2Sub S →L[ℂ] l2Sub S)‖ ≤
      (Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1))⁻¹ := by
  obtain ⟨hunit, hbound⟩ := resolvent_bound_of_numericalRange_subset_Icc
    (numericalRange_discreteHilbertSubOp_subset S) hlam
  have hu_eq : (isUnit_sub_discreteHilbertSubOp S hlam).unit = hunit.unit :=
    Units.ext ((IsUnit.unit_spec _).trans (IsUnit.unit_spec _).symm)
  rw [hu_eq]
  exact hbound

private def euclideanToL2Fin (M : ℕ) : EuclideanSpace ℂ (Fin M) →ₗᵢ[ℂ] l2Fin M where
  toFun v := ⟨v.ofLp, memℓp_gen Summable.of_finite⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), EuclideanSpace.norm_eq, tsum_fintype]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
    rfl

/-- Every eigenvalue of `discreteHilbertMatrix M` lies in `[-1, 1]` (Proposition 2.1). -/
theorem eigenvalues_discreteHilbertMatrix_mem_Icc (M : ℕ) (i : Fin M) :
    (isHermitian_discreteHilbertMatrix M).eigenvalues i ∈ Icc (-1 : ℝ) 1 := by
  set hHerm := isHermitian_discreteHilbertMatrix M
  set v : EuclideanSpace ℂ (Fin M) := hHerm.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
  have hv_eig : (discreteHilbertMatrix M).mulVec v.ofLp =
      hHerm.eigenvalues i • v.ofLp :=
    hHerm.mulVec_eigenvectorBasis i
  set w : l2Fin M := euclideanToL2Fin M v
  have hw_norm : ‖w‖ = 1 := (euclideanToL2Fin M).norm_map v |>.trans hv_norm
  have hw_eig : discreteHilbertOp M w = (hHerm.eigenvalues i : ℂ) • w := by
    ext k
    rw [discreteHilbertOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hw_apply : ∀ j : Fin M, w j = v.ofLp j := fun _ ↦ rfl
    simp_rw [hw_apply]
    have hk := congrArg (fun z : Fin M → ℂ ↦ z k) hv_eig
    change ∑ j : Fin M, discreteHilbertMatrix M k j * v.ofLp j =
      ((hHerm.eigenvalues i • v.ofLp) k) at hk
    rw [Pi.smul_apply, Complex.real_smul] at hk
    exact hk
  have hmem : (hHerm.eigenvalues i : ℂ) ∈ (discreteHilbertOp M).numericalRange := by
    refine mem_numericalRange_iff.mpr ⟨w, hw_norm, ?_⟩
    rw [hw_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm, RCLike.ofReal_one,
      one_pow, mul_one]
  obtain ⟨r, hr, hreq⟩ := numericalRange_discreteHilbertOp_subset M hmem
  have hr_eq : r = hHerm.eigenvalues i := Complex.ofReal_injective hreq
  rwa [← hr_eq]

/-- The spectrum of `discreteHilbertMatrix M` is contained in `[-1, 1]`. -/
theorem spectrum_discreteHilbertMatrix_subset (M : ℕ) :
    spectrum ℂ (discreteHilbertMatrix M) ⊆ Complex.ofReal '' Icc (-1 : ℝ) 1 := by
  rw [(isHermitian_discreteHilbertMatrix M).spectrum_eq_image_range]
  rintro z ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨(isHermitian_discreteHilbertMatrix M).eigenvalues i,
    eigenvalues_discreteHilbertMatrix_mem_Icc M i, rfl⟩

/-! ### 2. Galerkin Projection, Céa's Lemma, and Stability Converse -/

/-- Orthogonal coordinate projection $P_N : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$ onto the
subspace supported on `gridIndexSet a b a0 N`. -/
def gridProj (a b a0 : ℝ) (N : ℕ) : l2Int →L[ℂ] l2Int :=
  (extendLpOfEmbedding
    (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N))).toContinuousLinearMap ∘L
      restrictLpOfEmbedding (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N))

/-- Unfolding lemma for `gridProj`. -/
theorem gridProj_def (a b a0 : ℝ) (N : ℕ) :
    gridProj a b a0 N =
      (extendLpOfEmbedding
        (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N))).toContinuousLinearMap ∘L
        restrictLpOfEmbedding (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) :=
  rfl

/-- Pointwise coordinate formula for `gridProj a b a0 N` on indices in `gridIndexSet a b a0 N`. -/
@[simp]
theorem gridProj_apply_of_mem {a b a0 : ℝ} {N : ℕ} (U : l2Int) {m : ℤ}
    (hm : m ∈ gridIndexSet a b a0 N) :
    gridProj a b a0 N U m = U m := by
  simp only [gridProj_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact extendLpOfEmbedding_apply_self
    (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) _ ⟨m, hm⟩

/-- Pointwise coordinate formula for `gridProj a b a0 N` outside `gridIndexSet a b a0 N`. -/
@[simp]
theorem gridProj_apply_of_notMem {a b a0 : ℝ} {N : ℕ} (U : l2Int) {m : ℤ}
    (hm : m ∉ gridIndexSet a b a0 N) :
    gridProj a b a0 N U m = 0 := by
  simp only [gridProj_def, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  refine extendLpOfEmbedding_apply_of_notMem_range
    (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) _ ?_
  rintro ⟨⟨k, hk⟩, rfl⟩
  exact hm hk

/-- Idempotence of the orthogonal coordinate projection `gridProj a b a0 N`. -/
@[simp]
theorem gridProj_comp_gridProj (a b a0 : ℝ) (N : ℕ) :
    gridProj a b a0 N ∘L gridProj a b a0 N = gridProj a b a0 N := by
  ext U m
  simp only [comp_apply]
  by_cases hm : m ∈ gridIndexSet a b a0 N
  · rw [gridProj_apply_of_mem _ hm, gridProj_apply_of_mem _ hm]
  · rw [gridProj_apply_of_notMem _ hm, gridProj_apply_of_notMem _ hm]

/-- `gridProj a b a0 N` is self-adjoint on $\ell^2(\mathbb{Z})$. -/
theorem isSelfAdjoint_gridProj (a b a0 : ℝ) (N : ℕ) : IsSelfAdjoint (gridProj a b a0 N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro U V
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ gridIndexSet a b a0 N
  · simp [coe_coe, gridProj_apply_of_mem _ hm]
  · simp [coe_coe, gridProj_apply_of_notMem _ hm]

/-- Operator norm bound `‖gridProj a b a0 N‖ ≤ 1`. -/
theorem norm_gridProj_le (a b a0 : ℝ) (N : ℕ) : ‖gridProj a b a0 N‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun U ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
  refine Summable.tsum_le_tsum (fun m ↦ ?_) ?_ ((memℓp_gen_iff (by norm_num)).mp U.2)
  · by_cases hm : m ∈ gridIndexSet a b a0 N
    · simp [gridProj_apply_of_mem _ hm]
    · simp [gridProj_apply_of_notMem _ hm]
  · refine ((memℓp_gen_iff (by norm_num)).mp U.2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    by_cases hm : m ∈ gridIndexSet a b a0 N
    · simp [gridProj_apply_of_mem _ hm]
    · simp [gridProj_apply_of_notMem _ hm]

/-- Galerkin restriction identity:
`(lam • 1 - T_N) ∘L R_N = R_N ∘L (lam • 1 - T) ∘L P_N`. -/
theorem galerkin_sub_discreteHilbertSubOp_comp_restrict (a b a0 : ℝ) (N : ℕ) (lam : ℂ) :
    (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
        discreteHilbertSubOp (gridIndexSet a b a0 N)) ∘L
      restrictLpOfEmbedding (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) =
    restrictLpOfEmbedding (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) ∘L
      (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) ∘L gridProj a b a0 N := by
  ext U i
  simp [discreteHilbertSubOp_def, toeplitzSectionOp_def, gridProj_def]

/-- Galerkin projection identity \eqref{E:discfin}–\eqref{E:discinf}:
`E_N ∘L (lam • 1 - T_N) ∘L R_N = P_N ∘L (lam • 1 - T) ∘L P_N`. -/
theorem galerkin_projection_identity (a b a0 : ℝ) (N : ℕ) (lam : ℂ) :
    (extendLpOfEmbedding
        (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N))).toContinuousLinearMap ∘L
      (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
        discreteHilbertSubOp (gridIndexSet a b a0 N)) ∘L
      restrictLpOfEmbedding (Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)) =
    gridProj a b a0 N ∘L (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) ∘L
      gridProj a b a0 N := by
  rw [galerkin_sub_discreteHilbertSubOp_comp_restrict, ← comp_assoc, ← gridProj_def]

/-- Strong convergence `gridProj a b a0 N U → U` as `N → ∞` when `a0 ∈ (a, b)`. -/
theorem tendsto_gridProj_of_mem_Ioo {a b a0 : ℝ} (ha0 : a0 ∈ Ioo a b) (U : l2Int) :
    Tendsto (fun N : ℕ ↦ gridProj a b a0 N U) atTop (𝓝 U) := by
  classical
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ ↦ ‖gridProj a b a0 N U - U‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ‖gridProj a b a0 N U - U‖ ^ 2) =
        fun N : ℕ ↦ ∑' m : ℤ, if m ∈ gridIndexSet a b a0 N then (0 : ℝ) else ‖U m‖ ^ 2 := by
      ext N
      have h0 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (gridProj a b a0 N U - U)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h0
      rw [h0]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m ∈ gridIndexSet a b a0 N
      · simp [gridProj_apply_of_mem _ hm, hm]
      · simp [gridProj_apply_of_notMem _ hm, hm]
    rw [heq]
    have hsum : Summable (fun m : ℤ ↦ ‖U m‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num)).mp U.2
    have hzero : (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) ?_
    · have hev : ∀ᶠ N : ℕ in atTop, m ∈ gridIndexSet a b a0 N := by
        have htend_m : Tendsto (fun N : ℕ ↦ a0 + (m : ℝ) * meshWidth N) atTop (𝓝 a0) := by
          have hw : Tendsto meshWidth atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hw)
        filter_upwards [htend_m.eventually (Ioo_mem_nhds ha0.1 ha0.2)] with N hN
        simpa [mem_gridIndexSet_iff, gridPoint_def] using hN
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with N hN
      simp [hN]
    · filter_upwards with N m
      split_ifs <;> simp
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (‖gridProj a b a0 N U - U‖ ^ 2)) atTop
      (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Céa's quasi-optimality error identity \eqref{E:discfin}–\eqref{E:discinf}: if
`(lam • 1 - toeplitzHilbertOp) U = F` and `(lam • 1 - discreteHilbertSubOp ω_N) U_N = R_N F`,
then
`U - E_N U_N = (1 - (E_N ∘L R_N⁻¹ ∘L R_N) ∘L P_N ∘L (lam • 1 - toeplitzHilbertOp)) (U - P_N U)`. -/
theorem cea_galerkin_error_eq (a b a0 : ℝ) (N : ℕ) (lam : ℂ)
    (hunit : IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
      discreteHilbertSubOp (gridIndexSet a b a0 N)))
    (U F : l2Int) (hU : (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) U = F) :
    let ι := Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)
    let E_N := (extendLpOfEmbedding ι).toContinuousLinearMap
    let R_N := restrictLpOfEmbedding ι
    let U_N := hunit.unit.inv (R_N F)
    U - E_N U_N =
      ((1 : l2Int →L[ℂ] l2Int) -
        (E_N ∘L hunit.unit.inv ∘L R_N) ∘L gridProj a b a0 N ∘L
          (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp))
        (U - gridProj a b a0 N U) := by
  intro ι E_N R_N U_N
  set A := lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp
  set A_N := lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
    discreteHilbertSubOp (gridIndexSet a b a0 N)
  have hR_P : R_N ∘L gridProj a b a0 N = R_N := by
    ext x i
    simp [R_N, ι, gridProj_def]
  have hAN_diff : A_N (R_N U - U_N) = -(R_N (A (U - gridProj a b a0 N U))) := by
    have h1 : A_N (R_N U) = R_N (A (gridProj a b a0 N U)) :=
      DFunLike.congr_fun
        (galerkin_sub_discreteHilbertSubOp_comp_restrict a b a0 N lam) U
    have h2 : A_N U_N = R_N (A U) := by
      rw [hU]
      exact DFunLike.congr_fun hunit.unit.val_inv (R_N F)
    rw [map_sub, h1, h2, map_sub, map_sub, neg_sub]
  have hinv_diff : R_N U - U_N = -(hunit.unit.inv (R_N (A (U - gridProj a b a0 N U)))) := by
    have h := congrArg hunit.unit.inv hAN_diff
    have hleft : hunit.unit.inv (A_N (R_N U - U_N)) = R_N U - U_N :=
      DFunLike.congr_fun hunit.unit.inv_val (R_N U - U_N)
    rw [hleft, map_neg] at h
    exact h
  have hPN : gridProj a b a0 N U = E_N (R_N U) := rfl
  have hR_P_apply : R_N (gridProj a b a0 N (A (U - gridProj a b a0 N U))) =
      R_N (A (U - gridProj a b a0 N U)) :=
    DFunLike.congr_fun hR_P (A (U - gridProj a b a0 N U))
  calc U - E_N U_N
      = (U - E_N (R_N U)) + E_N (R_N U - U_N) := by
          rw [map_sub]
          abel
    _ = (U - gridProj a b a0 N U) -
          E_N (hunit.unit.inv (R_N (A (U - gridProj a b a0 N U)))) := by
          rw [← hPN, hinv_diff, map_neg, ← sub_eq_add_neg]
    _ = ((1 : l2Int →L[ℂ] l2Int) -
          (E_N ∘L hunit.unit.inv ∘L R_N) ∘L gridProj a b a0 N ∘L A)
          (U - gridProj a b a0 N U) := by
          simp only [sub_apply, one_def, id_apply, comp_apply, hR_P_apply]

/-- Céa's quasi-optimality norm bound:
`‖U - E_N U_N‖ ≤ (1 + C_S * ‖lam • 1 - toeplitzHilbertOp‖) * ‖U - gridProj a b a0 N U‖`. -/
theorem cea_galerkin_error_norm_le (a b a0 : ℝ) (N : ℕ) (lam : ℂ) {C_S : ℝ} (hCS : 0 ≤ C_S)
    (hunit : IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
      discreteHilbertSubOp (gridIndexSet a b a0 N)))
    (hres : ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S)
    (U F : l2Int) (hU : (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) U = F) :
    let ι := Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)
    let E_N := (extendLpOfEmbedding ι).toContinuousLinearMap
    let R_N := restrictLpOfEmbedding ι
    let U_N := hunit.unit.inv (R_N F)
    ‖U - E_N U_N‖ ≤
      (1 + C_S * ‖lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp‖) *
        ‖U - gridProj a b a0 N U‖ := by
  intro ι E_N R_N U_N
  have heq := cea_galerkin_error_eq a b a0 N lam hunit U F hU
  dsimp only at heq
  set A := lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp
  set e := U - gridProj a b a0 N U
  have hnorm_eq : ‖U - E_N U_N‖ =
      ‖e - E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ := by
    rw [heq]
    simp only [sub_apply, one_def, id_apply, comp_apply]
    rfl
  rw [hnorm_eq]
  have h1 : ‖e - E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ ≤
      ‖e‖ + ‖E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ := norm_sub_le _ _
  have h2 : ‖E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ ≤
      C_S * ‖A‖ * ‖e‖ := by
    have hE : ‖E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ =
        ‖hunit.unit.inv (R_N (gridProj a b a0 N (A e)))‖ :=
      (extendLpOfEmbedding ι).norm_map _
    have hRN_le : ‖restrictLpOfEmbedding ι‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    rw [hE]
    calc ‖hunit.unit.inv (R_N (gridProj a b a0 N (A e)))‖
        ≤ ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ *
            ‖R_N (gridProj a b a0 N (A e))‖ := hunit.unit.inv.le_opNorm _
      _ ≤ C_S * ‖R_N (gridProj a b a0 N (A e))‖ :=
            mul_le_mul_of_nonneg_right hres (norm_nonneg _)
      _ ≤ C_S * ‖gridProj a b a0 N (A e)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hCS
            exact ((restrictLpOfEmbedding ι).le_opNorm _).trans
              (by simpa [one_mul] using mul_le_mul_of_nonneg_right hRN_le (norm_nonneg _))
      _ ≤ C_S * ‖A e‖ := by
            refine mul_le_mul_of_nonneg_left ?_ hCS
            exact ((gridProj a b a0 N).le_opNorm _).trans
              (by simpa [one_mul] using
                mul_le_mul_of_nonneg_right (norm_gridProj_le a b a0 N) (norm_nonneg _))
      _ ≤ C_S * (‖A‖ * ‖e‖) := mul_le_mul_of_nonneg_left (A.le_opNorm e) hCS
      _ = C_S * ‖A‖ * ‖e‖ := by ring
  have h3 : ‖e‖ + ‖E_N (hunit.unit.inv (R_N (gridProj a b a0 N (A e))))‖ ≤
      (1 + C_S * ‖A‖) * ‖e‖ := by
    nlinarith
  exact h1.trans h3

private lemma norm_sub_adjoint_eq_norm_sub_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (lam : ℂ) (v : H) :
    ‖(lam • (1 : H →L[ℂ] H) - T).adjoint v‖ = ‖(lam • (1 : H →L[ℂ] H) - T) v‖ := by
  have hadj : (lam • (1 : H →L[ℂ] H) - T).adjoint =
      star lam • (1 : H →L[ℂ] H) - T := by
    rw [← star_eq_adjoint, star_sub, star_smul, star_one, hT.star_eq]
  rw [hadj]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hinner : ⟪(star lam • (1 : H →L[ℂ] H) - T) v,
      (star lam • (1 : H →L[ℂ] H) - T) v⟫_ℂ =
      ⟪(lam • (1 : H →L[ℂ] H) - T) v, (lam • (1 : H →L[ℂ] H) - T) v⟫_ℂ := by
    simp only [sub_apply, smul_apply, one_def, id_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.star_def, starRingEnd_self_apply]
    have h1 : ⟪v, T v⟫_ℂ = ⟪T v, v⟫_ℂ := (hsym v v).symm
    rw [h1]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]

/-- Stability converse (Proposition 2.1, first half): if for a fixed origin `a0 ∈ (a, b)` the
discrete operators `lam • 1 - discreteHilbertSubOp (gridIndexSet a b a0 N)` are uniformly
invertible with `‖(lam • 1 - T_N)⁻¹‖ ≤ C_S` for all `N ≥ N₀`, then `lam • 1 - toeplitzHilbertOp`
is invertible on $\ell^2(\mathbb{Z})$ with `‖(lam • 1 - toeplitzHilbertOp)⁻¹‖ ≤ C_S`. -/
theorem isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound {a b a0 : ℝ}
    (ha0 : a0 ∈ Ioo a b) (lam : ℂ) (N₀ : ℕ) {C_S : ℝ} (hCS : 0 ≤ C_S)
    (hstab : ∀ N ≥ N₀, ∃ hunit :
      IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
        discreteHilbertSubOp (gridIndexSet a b a0 N)),
      ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S) :
    ∃ hunit : IsUnit (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp),
      ‖(hunit.unit.inv : l2Int →L[ℂ] l2Int)‖ ≤ C_S := by
  set A := lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp
  -- Step 1: a priori bound `‖U‖ ≤ C_S * ‖A U‖` for all `U : l2Int` via Céa's lemma
  have hapriori : ∀ U : l2Int, ‖U‖ ≤ C_S * ‖A U‖ := fun U ↦ by
    set F := A U
    set ι : (N : ℕ) → gridIndexSet a b a0 N ↪ ℤ :=
      fun N ↦ Function.Embedding.subtype (· ∈ gridIndexSet a b a0 N)
    set approx : ℕ → l2Int := fun N ↦
      if h : N ≥ N₀ then
        (extendLpOfEmbedding (ι N)) ((hstab N h).choose.unit.inv (restrictLpOfEmbedding (ι N) F))
      else 0
    have happrox_tendsto : Tendsto approx atTop (𝓝 U) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hcea : ∀ᶠ N in atTop,
          ‖approx N - U‖ ≤ (1 + C_S * ‖A‖) * ‖U - gridProj a b a0 N U‖ := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have happrox_eq : approx N =
            (extendLpOfEmbedding (ι N))
              ((hstab N hN).choose.unit.inv (restrictLpOfEmbedding (ι N) F)) := by
          simp only [approx, hN, ↓reduceDIte]
        rw [happrox_eq, norm_sub_rev]
        exact cea_galerkin_error_norm_le a b a0 N lam hCS (hstab N hN).choose
          (hstab N hN).choose_spec U F rfl
      have hproj_zero : Tendsto (fun N ↦ (1 + C_S * ‖A‖) * ‖U - gridProj a b a0 N U‖)
          atTop (𝓝 0) := by
        have ht := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_gridProj_of_mem_Ioo ha0 U)
        have ht' : Tendsto (fun N ↦ ‖U - gridProj a b a0 N U‖) atTop (𝓝 0) := by
          simpa only [norm_sub_rev] using ht
        simpa using tendsto_const_nhds.mul ht'
      exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hcea hproj_zero
    have happrox_bound : ∀ᶠ N in atTop, ‖approx N‖ ≤ C_S * ‖F‖ := by
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have happrox_eq : approx N =
          (extendLpOfEmbedding (ι N))
            ((hstab N hN).choose.unit.inv (restrictLpOfEmbedding (ι N) F)) := by
        simp only [approx, hN, ↓reduceDIte]
      have hRN_le : ‖restrictLpOfEmbedding (ι N)‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      rw [happrox_eq, (extendLpOfEmbedding (ι N)).norm_map]
      calc ‖(hstab N hN).choose.unit.inv (restrictLpOfEmbedding (ι N) F)‖
          ≤ ‖((hstab N hN).choose.unit.inv :
                l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ *
              ‖restrictLpOfEmbedding (ι N) F‖ := (hstab N hN).choose.unit.inv.le_opNorm _
        _ ≤ C_S * ‖restrictLpOfEmbedding (ι N) F‖ :=
              mul_le_mul_of_nonneg_right (hstab N hN).choose_spec (norm_nonneg _)
        _ ≤ C_S * ‖F‖ := by
              refine mul_le_mul_of_nonneg_left ?_ hCS
              exact ((restrictLpOfEmbedding (ι N)).le_opNorm F).trans
                (by simpa [one_mul] using mul_le_mul_of_nonneg_right hRN_le (norm_nonneg _))
    exact le_of_tendsto happrox_tendsto.norm happrox_bound
  -- Step 2: deduce `0 < C_S` from a unit coordinate vector at `0 ∈ gridIndexSet a b a0 N₀`
  have hCS_pos : 0 < C_S := by
    by_contra hle
    have hCS0 : C_S = 0 := le_antisymm (not_lt.mp hle) hCS
    have h0mem : (0 : ℤ) ∈ gridIndexSet a b a0 N₀ := by
      simpa [mem_gridIndexSet_iff, gridPoint_def] using ha0
    set e0 : l2Sub (gridIndexSet a b a0 N₀) := lp.single 2 ⟨0, h0mem⟩ 1
    have he0_norm : ‖e0‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have he0_eq : e0 = (hstab N₀ le_rfl).choose.unit.inv
        ((lam • (1 : l2Sub (gridIndexSet a b a0 N₀) →L[ℂ]
            l2Sub (gridIndexSet a b a0 N₀)) -
          discreteHilbertSubOp (gridIndexSet a b a0 N₀)) e0) :=
      (DFunLike.congr_fun (hstab N₀ le_rfl).choose.unit.inv_val e0).symm
    have hstep : ‖e0‖ ≤ ‖((hstab N₀ le_rfl).choose.unit.inv :
            l2Sub (gridIndexSet a b a0 N₀) →L[ℂ] _)‖ *
          ‖(lam • (1 : l2Sub (gridIndexSet a b a0 N₀) →L[ℂ]
              l2Sub (gridIndexSet a b a0 N₀)) -
            discreteHilbertSubOp (gridIndexSet a b a0 N₀)) e0‖ := by
      conv_lhs => rw [he0_eq]
      exact (hstab N₀ le_rfl).choose.unit.inv.le_opNorm _
    have h1 : (1 : ℝ) ≤ 0 := by
      calc (1 : ℝ) = ‖e0‖ := he0_norm.symm
        _ ≤ ‖((hstab N₀ le_rfl).choose.unit.inv :
              l2Sub (gridIndexSet a b a0 N₀) →L[ℂ] _)‖ *
              ‖(lam • (1 : l2Sub (gridIndexSet a b a0 N₀) →L[ℂ]
                  l2Sub (gridIndexSet a b a0 N₀)) -
                discreteHilbertSubOp (gridIndexSet a b a0 N₀)) e0‖ := hstep
        _ ≤ C_S * _ := mul_le_mul_of_nonneg_right (hstab N₀ le_rfl).choose_spec (norm_nonneg _)
        _ = 0 := by rw [hCS0, zero_mul]
    norm_num at h1
  -- Step 3: injectivity of `A` and `A.adjoint`, plus closedness of `A.range`
  have hapriori_adj : ∀ V : l2Int, ‖V‖ ≤ C_S * ‖A.adjoint V‖ := fun V ↦ by
    rw [norm_sub_adjoint_eq_norm_sub_of_isSelfAdjoint isSelfAdjoint_toeplitzHilbertOp lam V]
    exact hapriori V
  have hker : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro U hU
    rw [LinearMap.mem_ker] at hU
    have h0 : ‖U‖ ≤ 0 := by
      have h := hapriori U
      change ‖U‖ ≤ C_S * ‖(A : l2Int →ₗ[ℂ] l2Int) U‖ at h
      rw [hU, norm_zero, mul_zero] at h
      exact h
    exact norm_le_zero_iff.mp h0
  have hker_adj : A.adjoint.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro V hV
    rw [LinearMap.mem_ker] at hV
    have h0 : ‖V‖ ≤ 0 := by
      have h := hapriori_adj V
      change ‖V‖ ≤ C_S * ‖(A.adjoint : l2Int →ₗ[ℂ] l2Int) V‖ at h
      rw [hV, norm_zero, mul_zero] at h
      exact h
    exact norm_le_zero_iff.mp h0
  have hclosed : IsClosed (A.range : Set l2Int) := by
    rw [← isSeqClosed_iff_isClosed]
    intro y z hy htend
    choose u hu using hy
    have hu' : ∀ n, A (u n) = y n := hu
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq (ε / C_S) (div_pos hε hCS_pos)
      refine ⟨N₁, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hdiff : ‖u m - u n‖ ≤ C_S * ‖y m - y n‖ := by
        have h := hapriori (u m - u n)
        rw [map_sub, hu' m, hu' n] at h
        exact h
      have hy_dist : ‖y m - y n‖ < ε / C_S := by
        simpa [dist_eq_norm] using hN₁ m hm n hn
      calc ‖u m - u n‖ ≤ C_S * ‖y m - y n‖ := hdiff
        _ < C_S * (ε / C_S) := mul_lt_mul_of_pos_left hy_dist hCS_pos
        _ = ε := mul_div_cancel₀ ε hCS_pos.ne'
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hAu₀ : Tendsto y atTop (𝓝 (A u₀)) :=
      (A.continuous.tendsto u₀ |>.comp hu₀).congr (fun n ↦ hu' n)
    exact ⟨u₀, tendsto_nhds_unique hAu₀ htend⟩
  have horth : A.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hw_adj : w ∈ A.adjoint.ker := by
      rw [LinearMap.mem_ker]
      refine ext_inner_left ℂ fun u ↦ ?_
      change ⟪u, A.adjoint w⟫_ℂ = ⟪u, 0⟫_ℂ
      rw [adjoint_inner_right, inner_zero_right]
      exact hw (A u) (LinearMap.mem_range_self _ u)
    rwa [hker_adj, Submodule.mem_bot] at hw_adj
  have hrange : A.range = ⊤ := by
    have hcl : A.range.topologicalClosure = A.range :=
      hclosed.submodule_topologicalClosure_eq
    rw [← hcl, ← Submodule.orthogonal_orthogonal A.range.topologicalClosure,
      hcl, horth, Submodule.bot_orthogonal_eq_top]
  -- Step 4: construct the two-sided inverse and bound its operator norm
  set e : l2Int ≃L[ℂ] l2Int := ContinuousLinearEquiv.ofBijective A hker hrange
  have hunit : IsUnit A :=
    ⟨{ val := A
       inv := e.symm.toContinuousLinearMap
       val_inv := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
       inv_val := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x }, rfl⟩
  refine ⟨hunit, opNorm_le_bound _ hCS fun F ↦ ?_⟩
  have hinv_eq : (hunit.unit.inv : l2Int →L[ℂ] l2Int) = e.symm.toContinuousLinearMap := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Classical.choose_spec hunit]
    exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  have hcoerc := hapriori (e.symm F)
  have hAe : A (e.symm F) = F := e.apply_symm_apply F
  rw [hAe] at hcoerc
  rw [hinv_eq, ContinuousLinearEquiv.coe_coe]
  exact hcoerc

/-- Converse stability conclusion of Proposition 2.1: uniform $\ell^2$
resolvent boundedness `‖(lam • 1 - T_N)⁻¹‖ ≤ C_S` for a fixed grid origin `a0 ∈ (a, b)` implies
`lam ∉ [-1, 1]` and `C_S⁻¹ ≤ dist(lam, [-1, 1])`. -/
theorem notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound {a b a0 : ℝ}
    (ha0 : a0 ∈ Ioo a b) (lam : ℂ) (N₀ : ℕ) {C_S : ℝ} (hCS : 0 ≤ C_S)
    (hstab : ∀ N ≥ N₀, ∃ hunit :
      IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
        discreteHilbertSubOp (gridIndexSet a b a0 N)),
      ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S) :
    lam ∉ Complex.ofReal '' Icc (-1 : ℝ) 1 ∧
      C_S⁻¹ ≤ Metric.infDist lam (Complex.ofReal '' Icc (-1 : ℝ) 1) := by
  obtain ⟨hunit, hinv_le⟩ :=
    isUnit_sub_toeplitzHilbertOp_of_uniform_resolvent_bound ha0 lam N₀ hCS hstab
  set S : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hnot_spec : lam ∉ spectrum ℂ toeplitzHilbertOp := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]
    exact hunit
  have hlam : lam ∉ S := by
    simpa only [S, ← spectrum_toeplitzHilbertOp] using hnot_spec
  refine ⟨hlam, ?_⟩
  have hSc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hSne : S.Nonempty := ⟨0, 0, by norm_num, by simp⟩
  obtain ⟨μ, hμS, hdist⟩ := hSc.exists_infDist_eq_dist hSne lam
  have hμ_spec : μ ∈ spectrum ℂ toeplitzHilbertOp := by
    rwa [spectrum_toeplitzHilbertOp]
  have hsub_spec : lam - μ ∈ spectrum ℂ (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) := by
    intro hinv
    apply hμ_spec
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hinv ⊢
    have heq : -(μ • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) =
        (lam - μ) • (1 : l2Int →L[ℂ] l2Int) -
          (lam • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp) := by
      rw [sub_smul]
      abel
    have hneg : IsUnit (-(μ • (1 : l2Int →L[ℂ] l2Int) - toeplitzHilbertOp)) := heq ▸ hinv
    simpa using hneg.neg
  have hinv_spec : (lam - μ)⁻¹ ∈ spectrum ℂ (hunit.unit.inv : l2Int →L[ℂ] l2Int) :=
    spectrum.inv₀_mem_inv (a := hunit.unit) hsub_spec
  have hle_inv : (Metric.infDist lam S)⁻¹ ≤ C_S := by
    have h1_le : ‖(1 : l2Int →L[ℂ] l2Int)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul]; rfl
    have h1 : ‖(lam - μ)⁻¹‖ ≤ ‖(hunit.unit.inv : l2Int →L[ℂ] l2Int)‖ :=
      (spectrum.norm_le_norm_mul_of_mem hinv_spec).trans
        ((mul_le_mul_of_nonneg_left h1_le (norm_nonneg _)).trans_eq (mul_one _))
    rw [norm_inv, ← dist_eq_norm, ← hdist] at h1
    exact h1.trans hinv_le
  have hδ_pos : 0 < Metric.infDist lam S :=
    (Metric.infDist_pos_iff_notMem_closure hSne).mp (by rwa [hSc.isClosed.closure_eq])
  have hCS_pos : 0 < C_S := lt_of_lt_of_le (inv_pos.mpr hδ_pos) hle_inv
  rw [inv_le_comm₀ hCS_pos hδ_pos]
  exact hle_inv

end Papers.arxiv_2303_13693
