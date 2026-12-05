module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.AdmissibleMeshes
public import Papers.arxiv_2311_06511.LagrangeVandermonde

/-!
# Continuum and Discrete Fekete Points and Lebesgue Constant Bounds

This module formalizes continuum and discrete Fekete interpolation point sets and their
Lebesgue constant upper bounds for `main.tex`
(`arXiv:2311.06511v1`, Section 2, `main.tex:301-308`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Continuum Fekete tuples `IsFeketeTuple K p ξ` on compact polynomially determining sets
  `K ⊆ ℂ`, existence via compactness and determinant nonvanishing, pointwise and uniform Lagrange
  basis bounds (`Set.supNormOn K (ℓ_j).eval = 1`), and the Lebesgue constant bound
  `‖L_n‖ ≤ n + 1`.
* Discrete Fekete tuples on finite meshes of cardinality `≥ n + 1` and on `ℙ_n(ℂ)`-norming
  meshes, yielding `‖L_n‖ ≤ c * (n + 1)` and specialization `\label{lebfek}` to piecewise
  Chebyshev-like admissible meshes (`‖L_n‖ ≤ chebyshevMeshConst m * (n + 1)`).
* Concrete positive and negative witnesses: exact Fekete optimality and unit Lebesgue constant
  `‖L_1‖ = 1` at the endpoints `{-1, 1}` of `[-1, 1] ⊂ ℂ`, and vanishing of every degree-`1`
  Vandermonde-like determinant on a singleton mesh `Z = {0}`.

## Main declarations

* `Papers.arxiv_2311_06511.IsFeketeTuple`, `Papers.arxiv_2311_06511.isFeketeTuple_def`,
  `Papers.arxiv_2311_06511.isFeketeTuple_iff`,
  `Papers.arxiv_2311_06511.exists_isFeketeTuple`,
  `Papers.arxiv_2311_06511.norm_lagrangeBasis_le_one_of_isFeketeTuple`,
  `Papers.arxiv_2311_06511.supNormOn_lagrangeBasis_eq_one_of_isFeketeTuple`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_isFeketeTuple_le`,
  `Papers.arxiv_2311_06511.continuumFekete_exists_and_lebesgue_le`
* `Papers.arxiv_2311_06511.exists_isFeketeTuple_finset_of_card_le`,
  `Papers.arxiv_2311_06511.exists_isFeketeTuple_finset`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_discreteFekete_le`,
  `Papers.arxiv_2311_06511.discreteFekete_piecewiseChebyshevMesh_le`
* `Papers.arxiv_2311_06511.isFeketeTuple_and_norm_eq_one_endpoints_interval`,
  `Papers.arxiv_2311_06511.det_vandermondeLike_eq_zero_on_singleton_finset`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`), Section 2:
* `\label{lebfek}` (`main.tex:301-308`): `IsFeketeTuple`, `exists_isFeketeTuple`,
  `norm_lagrangeBasis_le_one_of_isFeketeTuple`, `supNormOn_lagrangeBasis_eq_one_of_isFeketeTuple`,
  `norm_nodalProjCLM_isFeketeTuple_le`, `continuumFekete_exists_and_lebesgue_le`,
  `exists_isFeketeTuple_finset_of_card_le`, `exists_isFeketeTuple_finset`,
  `norm_nodalProjCLM_discreteFekete_le`, `discreteFekete_piecewiseChebyshevMesh_le`,
  `isFeketeTuple_and_norm_eq_one_endpoints_interval`,
  `det_vandermondeLike_eq_zero_on_singleton_finset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### 1. Continuum Fekete Points and `‖L_n‖ ≤ n + 1` -/

section ContinuumFekete

/-- A tuple `ξ : Fin (n + 1) → K` is a **Fekete tuple** on `K : Set ℂ` with respect to
`p : Fin (n + 1) → ℂ[X]` if it maximizes `‖(vandermondeLike p (Subtype.val ∘ η)).det‖` over
`K`. -/
def IsFeketeTuple {n : ℕ} (K : Set ℂ) (p : Fin (n + 1) → ℂ[X]) (ξ : Fin (n + 1) → K) :
    Prop :=
  ∀ η : Fin (n + 1) → K,
    ‖(vandermondeLike p (Subtype.val ∘ η)).det‖ ≤ ‖(vandermondeLike p (Subtype.val ∘ ξ)).det‖

/-- Definitional characterization of `IsFeketeTuple`. -/
theorem isFeketeTuple_def {n : ℕ} (K : Set ℂ) (p : Fin (n + 1) → ℂ[X]) (ξ : Fin (n + 1) → K) :
    IsFeketeTuple K p ξ ↔ ∀ η : Fin (n + 1) → K,
      ‖(vandermondeLike p (Subtype.val ∘ η)).det‖ ≤
        ‖(vandermondeLike p (Subtype.val ∘ ξ)).det‖ :=
  Iff.rfl

@[simp, grind =]
theorem isFeketeTuple_iff {n : ℕ} {K : Set ℂ} {p : Fin (n + 1) → ℂ[X]} {ξ : Fin (n + 1) → K} :
    IsFeketeTuple K p ξ ↔ ∀ η : Fin (n + 1) → K,
      ‖(vandermondeLike p (Subtype.val ∘ η)).det‖ ≤
        ‖(vandermondeLike p (Subtype.val ∘ ξ)).det‖ :=
  Iff.rfl

private lemma injective_subtype_of_det_vandermondeLike_ne_zero {n : ℕ} {K : Set ℂ}
    {p : Fin (n + 1) → ℂ[X]} {ξ : Fin (n + 1) → K}
    (hdet : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0) : Function.Injective ξ :=
  Function.Injective.of_comp (injective_of_det_vandermondeLike_ne_zero hdet)

private lemma exists_isFeketeTuple_of_injective_witness {n : ℕ} {K : Set ℂ} [CompactSpace K]
    (hη : ∃ η₀ : Fin (n + 1) → K, Function.Injective η₀)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    ∃ ξ : Fin (n + 1) → K, IsFeketeTuple K p ξ ∧ Function.Injective ξ ∧
      (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 := by
  obtain ⟨η₀, hη₀_inj⟩ := hη
  have hη₀_det : (vandermondeLike p (Subtype.val ∘ η₀)).det ≠ 0 :=
    (isUnit_det_vandermondeLike hli hdeg (Subtype.val_injective.comp hη₀_inj)).ne_zero
  have hcont : Continuous (fun η : Fin (n + 1) → K ↦
      ‖(vandermondeLike p (Subtype.val ∘ η)).det‖) := by
    refine continuous_norm.comp (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))
    simp_rw [vandermondeLike_apply, Function.comp_apply]
    fun_prop
  obtain ⟨ξ, -, hξ_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨η₀, Set.mem_univ η₀⟩ hcont.continuousOn
  have hξ_fek : IsFeketeTuple K p ξ := fun η ↦ hξ_max (Set.mem_univ η)
  have hξ_det : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hη₀_det).trans_le (hξ_fek η₀))
  exact ⟨ξ, hξ_fek, injective_subtype_of_det_vandermondeLike_ne_zero hξ_det, hξ_det⟩

private lemma exists_injective_fin_of_infinite {K : Set ℂ} (hK : K.Infinite) :
    ∀ m : ℕ, ∃ η : Fin m → K, Function.Injective η
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | m + 1 => by
    obtain ⟨η₀, hη₀⟩ := exists_injective_fin_of_infinite hK m
    obtain ⟨z, hzK, hz_not⟩ := (hK.sdiff (Set.finite_range (Subtype.val ∘ η₀))).nonempty
    refine ⟨Fin.snoc η₀ ⟨z, hzK⟩, fun i j hij ↦ ?_⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (hz_not ⟨_, (congrArg Subtype.val hij).symm⟩)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (hz_not ⟨_, congrArg Subtype.val hij⟩)
    · simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hη₀ hij)

/-- **Existence of continuum Fekete points**: on any compact polynomially determining set
`K : Set ℂ` and for any linearly independent family `p : Fin (n + 1) → ℂ[X]` in
`Polynomial.degreeLE ℂ n`, there exists an injective Fekete tuple `ξ : Fin (n + 1) → K` with
`(vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0`. -/
theorem exists_isFeketeTuple {n : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (hdet : IsPolynomiallyDetermining K) {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    ∃ ξ : Fin (n + 1) → K, IsFeketeTuple K p ξ ∧ Function.Injective ξ ∧
      (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact exists_isFeketeTuple_of_injective_witness
    (exists_injective_fin_of_infinite hdet.infinite (n + 1)) hli hdeg

/-- **Pointwise Fekete Lagrange bound**: for a Fekete tuple `ξ : Fin (n + 1) → K` with nonzero
Vandermonde-like determinant, every Lagrange fundamental polynomial satisfies `‖ℓ_j(z)‖ ≤ 1` for
all `z ∈ K`. -/
theorem norm_lagrangeBasis_le_one_of_isFeketeTuple {n : ℕ} {K : Set ℂ}
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin (n + 1) → K}
    (hFek : IsFeketeTuple K p ξ) (hdet : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0)
    (j : Fin (n + 1)) {z : ℂ} (hz : z ∈ K) :
    ‖(Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval z‖ ≤ 1 := by
  have hξ_inj : Function.Injective (Subtype.val ∘ ξ) :=
    injective_of_det_vandermondeLike_ne_zero hdet
  rw [eval_lagrangeBasis_eq_det_div_vandermondeLike hli hdeg hξ_inj j z, norm_div]
  have hupd : Function.update (Subtype.val ∘ ξ) j z =
      Subtype.val ∘ Function.update ξ j ⟨z, hz⟩ := by
    ext i; by_cases hij : i = j <;> simp [hij]
  rw [hupd, div_le_one (norm_pos_iff.mpr hdet)]
  exact hFek (Function.update ξ j ⟨z, hz⟩)

/-- **Uniform norm of Fekete Lagrange basis polynomials**: for any Fekete tuple `ξ` on `K` with
nonzero Vandermonde-like determinant, `Set.supNormOn K (Lagrange.basis ... j).eval = 1`. -/
theorem supNormOn_lagrangeBasis_eq_one_of_isFeketeTuple {n : ℕ} {K : Set ℂ}
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin (n + 1) → K}
    (hFek : IsFeketeTuple K p ξ) (hdet : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0)
    (j : Fin (n + 1)) :
    Set.supNormOn K (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval = 1 := by
  have hξ_inj : Function.Injective (Subtype.val ∘ ξ) :=
    injective_of_det_vandermondeLike_ne_zero hdet
  have hle : ∀ z ∈ K, ‖(Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval z‖ ≤ 1 :=
    fun _ hz ↦ norm_lagrangeBasis_le_one_of_isFeketeTuple hli hdeg hFek hdet j hz
  have hbdd : BddAbove
      ((fun z ↦ ‖(Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval z‖) '' K) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩
  refine le_antisymm (Set.supNormOn_le ⟨(ξ j).1, (ξ j).2⟩ hle) ?_
  have hj_eval : ‖(Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval (ξ j).1‖ = 1 := by
    simpa using congrArg norm
      (Lagrange.eval_basis_self (v := Subtype.val ∘ ξ) hξ_inj.injOn (Finset.mem_univ j))
  exact hj_eval ▸ Set.le_supNormOn hbdd (ξ j).2

/-- **Continuum Fekete Lebesgue constant bound (`‖L_n‖ ≤ n + 1`)**: for compact `K : Set ℂ` and a
Fekete tuple `ξ : Fin (n + 1) → K` with nonzero Vandermonde-like determinant, the Lagrange
interpolation operator `nodalProjCLM` has operator norm at most `n + 1`. -/
theorem norm_nodalProjCLM_isFeketeTuple_le {n : ℕ} {K : Set ℂ} [CompactSpace K]
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin (n + 1) → K}
    (hFek : IsFeketeTuple K p ξ) (hdet : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0) :
    ‖nodalProjCLM Finset.univ ξ
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j)‖ ≤ (n : ℝ) + 1 := by
  have hξ_inj : Function.Injective ξ := injective_subtype_of_det_vandermondeLike_ne_zero hdet
  let φ : Fin (n + 1) → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j
  rw [norm_nodalProjCLM_eq_supNormOn Finset.univ hξ_inj.injOn φ]
  refine Set.supNormOn_le ⟨(ξ 0).1, (ξ 0).2⟩ fun z hz ↦ ?_
  rw [Real.norm_of_nonneg (lebesgueFunction_nonneg Finset.univ φ z), lebesgueFunction_def]
  calc ∑ j : Fin (n + 1), ‖(φ j).eval z‖
      ≤ ∑ _j : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
        norm_lagrangeBasis_le_one_of_isFeketeTuple hli hdeg hFek hdet j hz
    _ = (n : ℝ) + 1 := by simp

/-- **Continuum Fekete existence and Lebesgue constant estimate**: on any compact polynomially
determining set `K ⊆ ℂ`, continuum Fekete tuples exist, and every continuum Fekete tuple is
injective, defines a nodal polynomial projection, has Lagrange basis uniform norms `1` on `K`, and
satisfies `‖L_n‖ ≤ n + 1`. -/
theorem continuumFekete_exists_and_lebesgue_le {K : Set ℂ} [CompactSpace K]
    (hdet : IsPolynomiallyDetermining K) (n : ℕ) {p : Fin (n + 1) → ℂ[X]}
    (hli : LinearIndependent ℂ p) (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    (∃ ξ : Fin (n + 1) → K, IsFeketeTuple K p ξ) ∧
    ∀ ξ : Fin (n + 1) → K, IsFeketeTuple K p ξ →
      let ℓ := Lagrange.basis Finset.univ (Subtype.val ∘ ξ)
      Function.Injective ξ ∧ IsNodalPolyProjection K n Finset.univ ξ ℓ ∧
      (∀ j, Set.supNormOn K (ℓ j).eval = 1) ∧
      ‖nodalProjCLM Finset.univ ξ ℓ‖ ≤ (n : ℝ) + 1 := by
  obtain ⟨ξ₀, hFek₀, _, hdet₀⟩ :=
    exists_isFeketeTuple (isCompact_iff_compactSpace.mpr ‹_›) hdet hli hdeg
  refine ⟨⟨ξ₀, hFek₀⟩, fun ξ hFek ↦ ?_⟩
  intro ℓ
  have hdet_ξ : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hdet₀).trans_le (isFeketeTuple_iff.mp hFek ξ₀))
  have hξ_inj : Function.Injective ξ := injective_subtype_of_det_vandermondeLike_ne_zero hdet_ξ
  exact ⟨hξ_inj, isNodalPolyProjection_lagrange hξ_inj,
    supNormOn_lagrangeBasis_eq_one_of_isFeketeTuple hli hdeg hFek hdet_ξ,
    norm_nodalProjCLM_isFeketeTuple_le hli hdeg hFek hdet_ξ⟩

end ContinuumFekete

/-! ### 2. Discrete Fekete Points on Finite Norming Meshes (`‖L_n‖ ≤ c_m (n + 1)`) -/

section DiscreteFekete

/-- **Existence of discrete Fekete points on a finite mesh of cardinality `≥ n + 1`**: for any
`Z : Finset ℂ` with `n + 1 ≤ Z.card` and linearly independent `p : Fin (n + 1) → ℂ[X]` in
`Polynomial.degreeLE ℂ n`, there exists `ξ : Fin (n + 1) → Z` satisfying
`IsFeketeTuple (Z : Set ℂ) p ξ`, `Function.Injective ξ`, and
`(vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0`. -/
theorem exists_isFeketeTuple_finset_of_card_le {n : ℕ} {Z : Finset ℂ} (hcard : n + 1 ≤ Z.card)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    ∃ ξ : Fin (n + 1) → Z, IsFeketeTuple (Z : Set ℂ) p ξ ∧ Function.Injective ξ ∧
      (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 := by
  have : CompactSpace (Z : Set ℂ) := isCompact_iff_compactSpace.mp Z.finite_toSet.isCompact
  let e : Fin Z.card ≃ Z := Z.equivFin.symm
  exact exists_isFeketeTuple_of_injective_witness
    ⟨fun i ↦ e (Fin.castLE hcard i), e.injective.comp (Fin.castLE_injective hcard)⟩ hli hdeg

/-- **Existence of discrete Fekete points on any `Polynomial.degreeLE ℂ n`-norming finite mesh**:
for compact polynomially determining `K : Set ℂ` and any finite `Z : Finset ℂ` satisfying a
`degreeLE ℂ n` norming inequality on `K`, there exists an injective discrete Fekete tuple
`ξ : Fin (n + 1) → Z` with `(vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0`. -/
theorem exists_isFeketeTuple_finset {n : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (hdet : IsPolynomiallyDetermining K) {Z : Finset ℂ} {c : ℝ}
    (hZ_mesh : ∀ q ∈ Polynomial.degreeLE ℂ n,
      Set.supNormOn K q.eval ≤ c * Set.supNormOn (Z : Set ℂ) q.eval)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    ∃ ξ : Fin (n + 1) → Z, IsFeketeTuple (Z : Set ℂ) p ξ ∧ Function.Injective ξ ∧
      (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 :=
  exists_isFeketeTuple_finset_of_card_le (card_le_of_degreeLE_norming hK hdet hZ_mesh) hli hdeg

/-- **Discrete Fekete Lagrange basis and Lebesgue constant bounds (`‖L_n‖ ≤ c * (n + 1)`)**:
if `(Z : Set ℂ) ⊆ K`, `Z` satisfies
`Set.supNormOn K q.eval ≤ c * Set.supNormOn (Z : Set ℂ) q.eval` for all
`q ∈ Polynomial.degreeLE ℂ n`, and `ξ : Fin (n + 1) → Z` is a discrete Fekete tuple with nonzero
Vandermonde-like determinant, then `Set.supNormOn (Z : Set ℂ) (ℓ j).eval = 1`,
`Set.supNormOn K (ℓ j).eval ≤ c`, and the lifted Lagrange nodal operator on `C(K, ℂ)` has norm at
most `c * ((n : ℝ) + 1)`. -/
theorem norm_nodalProjCLM_discreteFekete_le {n : ℕ} {K : Set ℂ} [CompactSpace K]
    {Z : Finset ℂ} (hZ_sub : (Z : Set ℂ) ⊆ K) {c : ℝ}
    (hZ_mesh : ∀ q ∈ Polynomial.degreeLE ℂ n,
      Set.supNormOn K q.eval ≤ c * Set.supNormOn (Z : Set ℂ) q.eval)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) {ξ : Fin (n + 1) → Z}
    (hFek : IsFeketeTuple (Z : Set ℂ) p ξ)
    (hdet : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0) :
    let ξK : Fin (n + 1) → K := fun j ↦ ⟨(ξ j).1, hZ_sub (ξ j).2⟩
    (∀ j : Fin (n + 1),
      Set.supNormOn (Z : Set ℂ) (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval = 1) ∧
    (∀ j : Fin (n + 1),
      Set.supNormOn K (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval ≤ c) ∧
    ‖nodalProjCLM Finset.univ ξK
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξK) j)‖ ≤ c * ((n : ℝ) + 1) := by
  intro ξK
  have hξ_inj : Function.Injective ξ := injective_subtype_of_det_vandermondeLike_ne_zero hdet
  have hξ_val_inj : Function.Injective (Subtype.val ∘ ξ) := Subtype.val_injective.comp hξ_inj
  have hξK_inj : Function.Injective ξK := fun i j hij ↦
    hξ_inj (Subtype.ext (congrArg (Subtype.val : K → ℂ) hij))
  have hZ_one : ∀ j : Fin (n + 1),
      Set.supNormOn (Z : Set ℂ) (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval = 1 :=
    fun j ↦ supNormOn_lagrangeBasis_eq_one_of_isFeketeTuple hli hdeg hFek hdet j
  have hℓ_deg : ∀ j : Fin (n + 1),
      Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j ∈ Polynomial.degreeLE ℂ n :=
    fun j ↦ lagrangeBasis_mem_degreeLE hξ_val_inj j
  have hK_le_c : ∀ j : Fin (n + 1),
      Set.supNormOn K (Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j).eval ≤ c :=
    fun j ↦ by simpa [hZ_one j] using hZ_mesh _ (hℓ_deg j)
  refine ⟨hZ_one, hK_le_c, ?_⟩
  let φ : Fin (n + 1) → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξK) j
  rw [norm_nodalProjCLM_eq_supNormOn Finset.univ hξK_inj.injOn φ]
  have hK_comp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  refine Set.supNormOn_le ⟨(ξK 0).1, (ξK 0).2⟩ fun z hz ↦ ?_
  rw [Real.norm_of_nonneg (lebesgueFunction_nonneg Finset.univ φ z), lebesgueFunction_def]
  calc ∑ j : Fin (n + 1), ‖(φ j).eval z‖
      ≤ ∑ j : Fin (n + 1), Set.supNormOn K (φ j).eval := Finset.sum_le_sum fun j _ ↦
        Set.le_supNormOn
          (Set.bddAbove_norm_image_of_isCompact hK_comp (φ j).continuous.continuousOn) hz
    _ ≤ ∑ _j : Fin (n + 1), c := Finset.sum_le_sum fun j _ ↦ hK_le_c j
    _ = c * ((n : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

/-- **Discrete Fekete Lebesgue bound on piecewise Chebyshev meshes**: discrete
Fekete tuples extracted from `piecewiseChebyshevMesh J arcs m n` on compact `K` with
`outerBoundary K ⊆ piecewiseCurveImage J arcs ⊆ K` (`1 ≤ n`, `1 < m`) exist and satisfy
`‖L_n‖ ≤ chebyshevMeshConst m * (n + 1)`. -/
theorem discreteFekete_piecewiseChebyshevMesh_le {ι : Type*} {K : Set ℂ} [CompactSpace K]
    {J : Finset ι} {arcs : ι → ParametricArc} (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hnc : ∃ j₀ ∈ J, IsNonconstantOnInterval (arcs j₀))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    {p : Fin (n + 1) → ℂ[X]} (hli : LinearIndependent ℂ p)
    (hdeg : ∀ j, p j ∈ Polynomial.degreeLE ℂ n) :
    let Z := piecewiseChebyshevMesh J arcs m n
    have hZ_sub : (Z : Set ℂ) ⊆ K := (isDegreeLENorming_iff.mp
      (isDegreeLENorming_piecewiseChebyshevMesh harcs hn hm)).1.trans hsub
    (∃ ξ : Fin (n + 1) → Z, IsFeketeTuple (Z : Set ℂ) p ξ) ∧
    ∀ ξ : Fin (n + 1) → Z, IsFeketeTuple (Z : Set ℂ) p ξ →
      let ξK : Fin (n + 1) → K := fun i ↦ ⟨(ξ i).1, hZ_sub (ξ i).2⟩
      let ℓ := Lagrange.basis Finset.univ (Subtype.val ∘ ξK)
      Function.Injective ξK ∧ IsNodalPolyProjection K n Finset.univ ξK ℓ ∧
      (∀ j, Set.supNormOn K (ℓ j).eval ≤ chebyshevMeshConst m) ∧
      ‖nodalProjCLM Finset.univ ξK ℓ‖ ≤ chebyshevMeshConst m * ((n : ℝ) + 1) := by
  intro Z hZ_sub
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hnorm := isAdmissibleMesh_iff.mp (isOptimalAdmissibleMesh_iff.mp
    (isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve hK harcs hnc hout hsub hm))
  obtain ⟨ξ₀, hFek₀, _, hdet₀⟩ := exists_isFeketeTuple_finset hK hnorm.2.1
    (isDegreeLENorming_iff.mp (hnorm.2.2.2.2.1 n hn)).2 hli hdeg
  refine ⟨⟨ξ₀, hFek₀⟩, fun ξ hFek ↦ ?_⟩
  intro ξK ℓ
  have hdet_ξ : (vandermondeLike p (Subtype.val ∘ ξ)).det ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hdet₀).trans_le (isFeketeTuple_iff.mp hFek ξ₀))
  have hξK_inj : Function.Injective ξK := fun i j hij ↦
    injective_subtype_of_det_vandermondeLike_ne_zero hdet_ξ
      (Subtype.ext (congrArg (Subtype.val : K → ℂ) hij))
  obtain ⟨_, hK_le, hnorm_le⟩ := norm_nodalProjCLM_discreteFekete_le
    hZ_sub (isDegreeLENorming_iff.mp (hnorm.2.2.2.2.1 n hn)).2 hli hdeg hFek hdet_ξ
  exact ⟨hξK_inj, isNodalPolyProjection_lagrange hξK_inj, hK_le, hnorm_le⟩

end DiscreteFekete

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

private lemma lagrange_lebesgue_endpoints_eval :
    let ξ : Fin 2 → ℂ := ![(-1 : ℂ), 1]
    let φ : Fin 2 → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ ξ j
    ∀ z : ℂ, lebesgueFunction Finset.univ φ z = (‖1 - z‖ + ‖1 + z‖) / 2 := by
  intro ξ φ z
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hφ0 : φ 0 = Polynomial.C (-(2⁻¹ : ℂ)) * (Polynomial.X - 1) := by
    dsimp [φ]
    rw [huniv, Lagrange.basis_pair_left h01, Lagrange.basisDivisor]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
    congr 1
    congr 1
    norm_num
  have hφ1 : φ 1 = Polynomial.C (2⁻¹ : ℂ) * (Polynomial.X + 1) := by
    dsimp [φ]
    rw [huniv, Lagrange.basis_pair_right h01, Lagrange.basisDivisor]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, sub_neg_eq_add]
    congr 1
    congr 1
    norm_num
  rw [lebesgueFunction_def, Fin.sum_univ_two, hφ0, hφ1]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, norm_mul, norm_neg, norm_inv, Complex.norm_ofNat]
  rw [norm_sub_rev z 1, add_comm z 1]
  ring

/-- Positive witness: on `K = (↑) '' Set.Icc (-1 : ℝ) 1 ⊆ ℂ` for `n = 1` with `p = ![1, X]`, the
endpoints `![-1, 1]` form a continuum Fekete tuple with `det V_1(-1, 1) = 2` and `‖L_1‖ = 1`. -/
theorem isFeketeTuple_and_norm_eq_one_endpoints_interval :
    let K : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 1
    have hK_comp : CompactSpace K :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.image Complex.continuous_ofReal)
    let p : Fin 2 → ℂ[X] := ![1, Polynomial.X]
    let ξ : Fin 2 → K := fun j ↦
      if j = 0 then ⟨-1, ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩⟩
      else ⟨1, ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩⟩
    IsFeketeTuple K p ξ ∧ (vandermondeLike p (Subtype.val ∘ ξ)).det = 2 ∧
    ‖nodalProjCLM Finset.univ ξ
      (fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j)‖ = 1 := by
  intro K hK_comp p ξ
  have hdet_formula : ∀ a b : ℂ, (vandermondeLike p ![a, b]).det = b - a := fun a b ↦ by
    rw [Matrix.det_fin_two]
    simp [vandermondeLike_apply, p]
  have hval_ξ : Subtype.val ∘ ξ = ![(-1 : ℂ), 1] := by
    ext j
    fin_cases j <;> simp [ξ]
  have hdet_ξ : (vandermondeLike p (Subtype.val ∘ ξ)).det = 2 := by
    rw [hval_ξ, hdet_formula]
    norm_num
  have hFek : IsFeketeTuple K p ξ := fun η ↦ by
    have hη_eq : Subtype.val ∘ η = ![(η 0).1, (η 1).1] := by
      ext j
      fin_cases j <;> simp
    rw [hη_eq, hdet_formula, hdet_ξ]
    obtain ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, hx₀_eq⟩ := (η 0).2
    obtain ⟨x₁, ⟨hx₁_lo, hx₁_hi⟩, hx₁_eq⟩ := (η 1).2
    rw [← hx₀_eq, ← hx₁_eq, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hξ_inj : Function.Injective ξ :=
    injective_subtype_of_det_vandermondeLike_ne_zero (by rw [hdet_ξ]; norm_num)
  refine ⟨hFek, hdet_ξ, ?_⟩
  have hK_ne : K.Nonempty := ⟨-1, -1, ⟨le_rfl, by norm_num⟩, by simp⟩
  refine le_antisymm ?_
    (one_le_norm_of_polyProjection hK_ne (isPolyProjectionOn_lagrange hξ_inj))
  let φ : Fin 2 → ℂ[X] := fun j ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j
  rw [norm_nodalProjCLM_eq_supNormOn Finset.univ hξ_inj.injOn φ]
  refine Set.supNormOn_le hK_ne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hleb : lebesgueFunction Finset.univ φ (x : ℂ) = (‖1 - (x : ℂ)‖ + ‖1 + (x : ℂ)‖) / 2 := by
    simpa [φ, hval_ξ] using lagrange_lebesgue_endpoints_eval (x : ℂ)
  rw [Real.norm_of_nonneg (lebesgueFunction_nonneg Finset.univ φ _), hleb]
  have h1 : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx.2])]
  have h2 : ‖(1 : ℂ) + (x : ℂ)‖ = 1 + x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hx.1])]
  rw [h1, h2]
  linarith

/-- Negative witness (`Z.card < n + 1` in discrete Fekete): on `Z = {0}` with `n = 1` and
`p = ![1, X]`, every tuple `ξ : Fin 2 → Z` has `(vandermondeLike p (Subtype.val ∘ ξ)).det = 0`. -/
theorem det_vandermondeLike_eq_zero_on_singleton_finset :
    let Z : Finset ℂ := {0}
    let p : Fin 2 → ℂ[X] := ![1, Polynomial.X]
    ∀ ξ : Fin 2 → (Z : Set ℂ), (vandermondeLike p (Subtype.val ∘ ξ)).det = 0 := by
  intro Z p ξ
  have h0 : (ξ 0).1 = 0 := Finset.mem_singleton.mp (ξ 0).2
  have h1 : (ξ 1).1 = 0 := Finset.mem_singleton.mp (ξ 1).2
  refine Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) (funext fun k ↦ ?_)
  simp [vandermondeLike_apply, h0, h1]

end Witnesses

end Papers.arxiv_2311_06511
end
