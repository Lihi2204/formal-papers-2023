module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.SumOfDilates.Conjectures
public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_09399.DenseBox
public import Papers.arxiv_2311_09399.LinearReductions

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-!
# Preliminary Observations, Theorem 2 Reduction, and Convex Lattice Counting

Formalization of Section 2 (`sec:preliminary`), Remark 1.1, and Remark 4.2 of Krachun and Petrov
(`arXiv:2311.09399v1`), covering:

1. Proposition 1 (`prop:h-h-0-relation`), Remark 1.1, and Remark 2.1
   (`rem:smallest-invariant-subspace`) relating `H^\circ(T)` and `H(T)` for lattice endomorphisms.
2. The deduction of the algebraic-integer theorem (`thm:main-number`) from the lattice-operator
   theorem (`thm:main-operator`), together with the product-over-conjugates formula for monic
   minimal polynomials.
3. Lattice-point counting in dilates of compact convex bodies with `0 ∈ interior Ω` via unit-cube
   sandwiches, yielding finite lattice witness families for the upper bound in `thm:main-operator`.
4. Remark 4.2 on discarding sparse cells in the structural dense-cube decomposition.

## Main declarations

* `proposition_h_circ_eq_iInf`, `remark_h_circ_ne_dilateExpansion`,
  `remark_h_circ_eq_dilateExpansion_of_simple`, `remark_smallest_invariant_subspace`
* `intDilateFactor_eq_prod_roots_of_monic`, `intDilateFactor_eq_prod_roots_of_isIntegral`,
  `intMinpolyFactor_eq_prod_conjugates`, `theorem_main_number_of_main_operator`
* `finite_latticeDilate`, `latticeDilateFinset`, `mem_latticeDilateFinset`,
  `card_latticeDilateFinset_sandwich`, `exists_large_int_sumDilate_le_of_convex_body`
* `subcubeCellFinset`, `mem_subcubeCellFinset`, `remark_structural_density_refinement`

## Source correspondence

`arXiv:2311.09399v1`: Remark 1.1 (ll. 131–133), Proposition 1 (`prop:h-h-0-relation`,
ll. 210–228), Remark 2.1 (`rem:smallest-invariant-subspace`, ll. 229–231), deduction of Theorem 2
from Theorem 1 (ll. 232–242), lattice-point counting for the upper bound in Theorem 1
(ll. 256–259), and Remark 4.2 (ll. 835–837).

## Formalization Notes

None.

## Verification

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_09399

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Polynomial Topology

/-! ### 1. Proposition 1, Remark 1.1, and Remark 2.1 -/

section ExpansionFactorRelations

/-- For `1 ≤ d` and `T_ℤ : Module.End ℤ (Fin d → ℤ)`, the minimal arithmetic-progression expansion
factor `H^\circ(T_ℤ)` equals the infimum of `H(T_ℚ|_α)` over all nontrivial `T_ℚ`-invariant
subspaces `α ≤ ℚ^d`. -/
theorem proposition_h_circ_eq_iInf {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    (intEndToReal T_ℤ).circDilateExpansion =
      ⨅ (α : Submodule ℚ (Fin d → ℚ)) (_ : α ≠ ⊥)
        (hα : ∀ v ∈ α, intEndToRat T_ℤ v ∈ α),
        (((intEndToRat T_ℤ).restrict hα).ratDilateExpansion : WithTop ℝ) :=
  LinearMap.circDilateExpansion_eq_iInf_ratDilateExpansion hd T_ℤ
    (intEndToRat T_ℤ) (intEndToReal T_ℤ)
    (intEndToRat_apply_int T_ℤ) (intEndToReal_apply_int T_ℤ)

/-- In general `H^\circ(T)` differs from `H(T)` for lattice endomorphisms `T : End ℤ (Fin 2 → ℤ)`.
-/
theorem remark_h_circ_ne_dilateExpansion :
    ∃ T_ℤ : Module.End ℤ (Fin 2 → ℤ),
      (intEndToReal T_ℤ).circDilateExpansion ≠
        ((intEndToReal T_ℤ).dilateExpansion : WithTop ℝ) := by
  obtain ⟨T_ℤ, _, T_ℝ, _, hℝ, _, _, hlt⟩ :=
    LinearMap.exists_extends_circDilateExpansion_lt_dilateExpansion
  refine ⟨T_ℤ, ?_⟩
  rw [← circDilateExpansion_eq_intEndToReal T_ℤ T_ℝ hℝ,
    ← dilateExpansion_eq_intEndToReal T_ℤ T_ℝ hℝ]
  exact ne_of_lt hlt

/-- When `intEndToRat T_ℤ` has no proper nontrivial invariant subspaces, `H^\circ(T) = H(T)`. -/
theorem remark_h_circ_eq_dilateExpansion_of_simple {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hsimple : ∀ α : Submodule ℚ (Fin d → ℚ),
      α ≠ ⊥ → (∀ v ∈ α, intEndToRat T_ℤ v ∈ α) → α = ⊤) :
    (intEndToReal T_ℤ).circDilateExpansion =
      ((intEndToReal T_ℤ).dilateExpansion : WithTop ℝ) :=
  LinearMap.circDilateExpansion_eq_dilateExpansion_of_simple hd T_ℤ
    (intEndToRat T_ℤ) (intEndToReal T_ℤ)
    (intEndToRat_apply_int T_ℤ) (intEndToReal_apply_int T_ℤ) hsimple

/-- There exists a nontrivial `T_ℚ`-invariant subspace `α ≤ ℚ^d` attaining `H^\circ(T)` that
contains no proper nontrivial `T_ℚ`-invariant subspaces. -/
theorem remark_smallest_invariant_subspace {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    ∃ (α : Submodule ℚ (Fin d → ℚ)) (_ : α ≠ ⊥)
      (hα : ∀ v ∈ α, intEndToRat T_ℤ v ∈ α),
      (intEndToReal T_ℤ).circDilateExpansion =
        (((intEndToRat T_ℤ).restrict hα).ratDilateExpansion : WithTop ℝ) ∧
      ∀ β ≤ α, β ≠ ⊥ → (∀ v ∈ β, intEndToRat T_ℤ v ∈ β) → β = α :=
  LinearMap.exists_minimal_invariant_submodule_circDilateExpansion hd T_ℤ
    (intEndToRat T_ℤ) (intEndToReal T_ℤ)
    (intEndToRat_apply_int T_ℤ) (intEndToReal_apply_int T_ℤ)

end ExpansionFactorRelations

/-! ### 2. Deduction of the algebraic-integer theorem from the operator theorem -/

section AlgebraicIntegerDeduction

/-- For a monic integer polynomial `f : ℤ[X]`, `f.intDilateFactor` is the product of `1 + ‖z‖`
over its complex roots `z`. -/
theorem intDilateFactor_eq_prod_roots_of_monic {f : ℤ[X]} (hf : f.Monic) :
    f.intDilateFactor =
      ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ 1 + ‖z‖)).prod := by
  rw [Polynomial.intDilateFactor_def, hf.leadingCoeff]
  simp

private lemma one_le_natDegree_of_irreducible_aeval_zero {μ : ℂ} {f : ℤ[X]}
    (hf_irred : Irreducible f) (hf_root : Polynomial.aeval μ f = 0) :
    1 ≤ f.natDegree := by
  by_contra hlt
  have hdeg0 : f.natDegree = 0 := by omega
  have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : f.coeff 0 = 0 := by
    rw [hfC, Polynomial.aeval_C] at hf_root
    exact FaithfulSMul.algebraMap_injective ℤ ℂ (by simpa using hf_root)
  exact hf_irred.ne_zero (by rw [hfC, hc0, Polynomial.C_0])

private lemma associated_minpoly_of_isIntegral {μ : ℂ} (hμ : IsIntegral ℤ μ)
    {f : ℤ[X]} (hf_irred : Irreducible f) (hf_root : Polynomial.aeval μ f = 0) :
    Associated (minpoly ℤ μ) f :=
  (minpoly.irreducible hμ).associated_of_dvd hf_irred
    (minpoly.isIntegrallyClosed_dvd hμ hf_root)

/-- For an algebraic integer `μ : ℂ` and any irreducible `f : ℤ[X]` vanishing at `μ`, `f` is monic
up to sign `±1` and `f.intDilateFactor = ∏ z, (1 + ‖z‖)` over the complex conjugates of `μ`. -/
theorem intDilateFactor_eq_prod_roots_of_isIntegral {μ : ℂ} (hμ : IsIntegral ℤ μ)
    {f : ℤ[X]} (hf_irred : Irreducible f) (hf_root : Polynomial.aeval μ f = 0) :
    f.intDilateFactor =
      ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ 1 + ‖z‖)).prod := by
  obtain ⟨u, hu⟩ := associated_minpoly_of_isIntegral hμ hf_irred hf_root
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hlc : |((f.leadingCoeff : ℤ) : ℝ)| = 1 := by
    rw [← hu, ← hru]
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · simp [(minpoly.monic hμ).leadingCoeff]
    · simp [(minpoly.monic hμ).leadingCoeff]
  rw [Polynomial.intDilateFactor_def, hlc, one_mul]

/-- For an algebraic integer `μ : ℂ`, `Complex.intMinpolyFactor μ` equals the product of
`1 + ‖z‖` over the complex roots of `minpoly ℤ μ`. -/
theorem intMinpolyFactor_eq_prod_conjugates {μ : ℂ} (hμ : IsIntegral ℤ μ) :
    Complex.intMinpolyFactor μ =
      (((minpoly ℤ μ).map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ 1 + ‖z‖)).prod := by
  rw [Complex.intMinpolyFactor_eq_intDilateFactor (minpoly.irreducible hμ)
      (minpoly.natDegree_pos hμ) (minpoly.aeval ℤ μ),
    intDilateFactor_eq_prod_roots_of_monic (minpoly.monic hμ)]

private lemma card_sumDilate_int_eq_real_image {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (B : Finset (Fin d → ℤ)) :
    let embed : (Fin d → ℤ) → (Fin d → ℝ) := fun x i ↦ (x i : ℝ)
    (B.image embed).card = B.card ∧
      (Finset.sumDilate (intEndToReal T_ℤ) (B.image embed)).card =
        (Finset.sumDilate T_ℤ B).card := by
  classical
  intro embed
  have hinj : Function.Injective embed := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  have himage : Finset.sumDilate (intEndToReal T_ℤ) (B.image embed) =
      (Finset.sumDilate T_ℤ B).image embed := by
    ext z
    simp only [Finset.mem_sumDilate, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x + T_ℤ y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
      ext i
      simp [embed, intEndToReal_apply_int]
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      refine ⟨embed x, ⟨x, hx, rfl⟩, embed y, ⟨y, hy, rfl⟩, ?_⟩
      ext i
      simp [embed, intEndToReal_apply_int]
  exact ⟨Finset.card_image_of_injective B hinj,
    by rw [himage, Finset.card_image_of_injective _ hinj]⟩

/-- Deduction of the algebraic-integer theorem from the lattice-operator theorem: assuming
`LinearMap.SumDilateOperatorConjecture` holds for every integer lattice endomorphism on `ℤ^d`
(`1 ≤ d`), every algebraic integer `μ : ℂ` satisfies `Complex.SumDilateAlgebraicConjecture μ`,
and for every irreducible `f : ℤ[X]` with `f(μ) = 0`, the asymptotic dilation ratio equals
`f.intDilateFactor = ∏ z, (1 + ‖z‖)`. -/
theorem theorem_main_number_of_main_operator
    (hOp : ∀ {d : ℕ}, 1 ≤ d → ∀ (T_ℤ : Module.End ℤ (Fin d → ℤ)),
      LinearMap.SumDilateOperatorConjecture (intEndToReal T_ℤ))
    {μ : ℂ} (hμ : IsIntegral ℤ μ) :
    Complex.SumDilateAlgebraicConjecture μ ∧
      ∀ {f : ℤ[X]}, Irreducible f → Polynomial.aeval μ f = 0 →
        LinearMap.asympDilateRatio (fun x : ℂ ↦ μ * x) = (f.intDilateFactor : EReal) ∧
        f.intDilateFactor =
          ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ ↦ 1 + ‖z‖)).prod := by
  let d : ℕ := (minpoly ℤ μ).natDegree
  have hd : 1 ≤ d := minpoly.natDegree_pos hμ
  let T_ℤ : Module.End ℤ (Fin d → ℤ) := intMulLinearMap μ hμ
  have hchar : T_ℤ.charpoly = minpoly ℤ μ := charpoly_intMulLinearMap μ hμ
  have hirr : Irreducible T_ℤ.charpoly := hchar ▸ minpoly.irreducible hμ
  have hOp_eq : LinearMap.asympDilateRatio (intEndToReal T_ℤ) =
      ((minpoly ℤ μ).intDilateFactor : EReal) := by
    have h1 := (LinearMap.sumDilateOperatorConjecture_iff_of_extends_irreducible hd T_ℤ
      (intEndToReal T_ℤ) (intEndToReal_apply_int T_ℤ) hirr).mp (hOp hd T_ℤ)
    rwa [hchar] at h1
  obtain ⟨hlow, hup⟩ := (LinearMap.asympDilateRatio_eq_coe_iff (intEndToReal T_ℤ)
    (minpoly ℤ μ).intDilateFactor).mp hOp_eq
  have hratio_min : LinearMap.asympDilateRatio (fun x : ℂ ↦ μ * x) =
      ((minpoly ℤ μ).intDilateFactor : EReal) := by
    rw [LinearMap.asympDilateRatio_eq_coe_iff]
    refine ⟨fun ε hε ↦ ?_, fun ε hε N ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hlow ε hε
      refine ⟨N, fun A hA ↦ ?_⟩
      obtain ⟨B, hB_card, hB_le⟩ := complex_to_intBasis_sumDilate_reduction μ hμ A
      let embed : (Fin d → ℤ) → (Fin d → ℝ) := fun x i ↦ (x i : ℝ)
      obtain ⟨hcard_eq, hsum_eq⟩ := card_sumDilate_int_eq_real_image T_ℤ B
      have hBℝ_card : N ≤ (B.image embed).card := by rwa [hcard_eq, hB_card]
      have hbound := hN (B.image embed) hBℝ_card
      rw [hcard_eq, hB_card, hsum_eq] at hbound
      exact hbound.trans (by exact_mod_cast hB_le)
    · obtain ⟨B_ℝ, hBℝ_card, hBℝ_le⟩ := hup ε hε N
      obtain ⟨B, hB_card, hB_le⟩ := real_to_int_sumDilate_reduction T_ℤ (intEndToReal T_ℤ)
        (intEndToReal_apply_int T_ℤ) B_ℝ
      obtain ⟨hA_card, hA_sum⟩ := intBasis_to_complex_sumDilate μ hμ B
      refine ⟨evalImage μ B, by omega, ?_⟩
      rw [hA_sum, hA_card, hB_card]
      exact (by exact_mod_cast hB_le :
        ((Finset.sumDilate T_ℤ B).card : ℝ) ≤
          ((Finset.sumDilate (intEndToReal T_ℤ) B_ℝ).card : ℝ)).trans hBℝ_le
  have hconj : Complex.SumDilateAlgebraicConjecture μ :=
    (Complex.sumDilateAlgebraicConjecture_iff_of_irreducible (minpoly.irreducible hμ)
      hd (minpoly.aeval ℤ μ)).mpr hratio_min
  refine ⟨hconj, fun {f} hf_irred hf_root ↦ ?_⟩
  have hf_deg : 1 ≤ f.natDegree := one_le_natDegree_of_irreducible_aeval_zero hf_irred hf_root
  exact ⟨(Complex.sumDilateAlgebraicConjecture_iff_of_irreducible hf_irred hf_deg hf_root).mp hconj,
    intDilateFactor_eq_prod_roots_of_isIntegral hμ hf_irred hf_root⟩

end AlgebraicIntegerDeduction

/-! ### 3. Lattice-point counting in dilates of compact convex bodies -/

section ConvexLatticeCounting

/-- The integer lattice points landing in `M • Ω` form a finite set whenever `Ω` is compact. -/
theorem finite_latticeDilate {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω) (M : ℝ) :
    {z : Fin d → ℤ | (fun i ↦ (z i : ℝ)) ∈ M • Ω}.Finite := by
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let B : ℤ := ⌈|M| * max R 0⌉
  refine ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-B) B).finite_toSet).subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  obtain ⟨x, hxΩ, hxz⟩ := Set.mem_smul_set.mp hz
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hxΩ)).trans (le_max_left R 0)
  intro i
  have hxi : |x i| ≤ max R 0 := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hxR
  have hzi : |(z i : ℝ)| ≤ |M| * max R 0 := by
    have heq : (z i : ℝ) = M * x i := (congrFun hxz i).symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left hxi (abs_nonneg M)
  have hleB : |(z i : ℝ)| ≤ (B : ℝ) := hzi.trans (Int.le_ceil _)
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast (abs_le.mp hleB).1, by exact_mod_cast (abs_le.mp hleB).2⟩

/-- The finite set of integer lattice points `z ∈ ℤ^d` whose real embedding lies in `M • Ω`. -/
noncomputable def latticeDilateFinset {d : ℕ} (Ω : Set (Fin d → ℝ)) (hΩ : IsCompact Ω)
    (M : ℝ) : Finset (Fin d → ℤ) :=
  (finite_latticeDilate hΩ M).toFinset

/-- Definitional expansion of `latticeDilateFinset`. -/
theorem latticeDilateFinset_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (hΩ : IsCompact Ω) (M : ℝ) :
    latticeDilateFinset Ω hΩ M = (finite_latticeDilate hΩ M).toFinset := by
  rfl

@[simp, grind =]
theorem mem_latticeDilateFinset {d : ℕ} {Ω : Set (Fin d → ℝ)} {hΩ : IsCompact Ω} {M : ℝ}
    {z : Fin d → ℤ} :
    z ∈ latticeDilateFinset Ω hΩ M ↔ (fun i ↦ (z i : ℝ)) ∈ M • Ω :=
  Set.Finite.mem_toFinset _

private def unitCube {d : ℕ} (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (z i : ℝ) ((z i : ℝ) + 1)

private lemma measurableSet_unitCube {d : ℕ} (z : Fin d → ℤ) : MeasurableSet (unitCube z) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_unitCube {d : ℕ} (z : Fin d → ℤ) :
    MeasureTheory.volume (unitCube z) = 1 := by
  simp [unitCube, MeasureTheory.volume_pi_pi, Real.volume_Ico]

private lemma pairwiseDisjoint_unitCube {d : ℕ} :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) unitCube := by
  intro z₁ _ z₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  have hlt1 : z₁ i < z₂ i + 1 := by exact_mod_cast h1.1.trans_lt h2.2
  have hlt2 : z₂ i < z₁ i + 1 := by exact_mod_cast h2.1.trans_lt h1.2
  omega

private lemma volume_biUnion_unitCube {d : ℕ} (S : Finset (Fin d → ℤ)) :
    MeasureTheory.volume (⋃ z ∈ S, unitCube z) = (S.card : ℝ≥0∞) := by
  rw [MeasureTheory.measure_biUnion_finset
      (fun z₁ _ z₂ _ hne ↦ pairwiseDisjoint_unitCube (Set.mem_univ z₁) (Set.mem_univ z₂) hne)
      (fun z _ ↦ measurableSet_unitCube z)]
  simp [volume_unitCube]

private lemma volume_real_smul_nonneg {d : ℕ} {Ω : Set (Fin d → ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    MeasureTheory.volume.real (c • Ω) = c ^ d * MeasureTheory.volume.real Ω := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.addHaar_smul,
    Module.finrank_pi, Fintype.card_fin, abs_of_nonneg (pow_nonneg hc d), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc d)]
  rfl

private lemma volume_smul_ne_top {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω) (c : ℝ) :
    MeasureTheory.volume (c • Ω) ≠ ⊤ := by
  rw [MeasureTheory.Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ.measure_lt_top.ne

/-- Unit-cube sandwich theorem for lattice points in dilates of a compact convex body `Ω ⊆ ℝ^d`
containing `Metric.closedBall 0 r`: for every `M > 1 / r`,
`((1 - 1 / (r * M)) * M)^d * vol(Ω) ≤ |ℤ^d ∩ M • Ω| ≤ ((1 + 1 / (r * M)) * M)^d * vol(Ω)`. -/
theorem card_latticeDilateFinset_sandwich {d : ℕ}
    {Ω : Set (Fin d → ℝ)} (hconv : Convex ℝ Ω) (hΩ : IsCompact Ω)
    {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : Fin d → ℝ) r ⊆ Ω)
    {M : ℝ} (hM : 1 / r < M) :
    ((1 - 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω ≤
        ((latticeDilateFinset Ω hΩ M).card : ℝ) ∧
      ((latticeDilateFinset Ω hΩ M).card : ℝ) ≤
        ((1 + 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω := by
  have hM_pos : 0 < M := lt_trans (div_pos one_pos hr) hM
  have hrM_gt : 1 < r * M := by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hM
  have hc₁_pos : 0 < (1 - 1 / (r * M)) * M := by
    have : (1 : ℝ) / (r * M) < 1 := (div_lt_one (by positivity)).mpr hrM_gt
    nlinarith
  have hc₂_pos : 0 < (1 + 1 / (r * M)) * M := by positivity
  let S : Finset (Fin d → ℤ) := latticeDilateFinset Ω hΩ M
  let U : Set (Fin d → ℝ) := ⋃ z ∈ S, unitCube z
  have hU_vol : MeasureTheory.volume U = (S.card : ℝ≥0∞) := volume_biUnion_unitCube S
  have hU_real : MeasureTheory.volume.real U = (S.card : ℝ) := by
    rw [MeasureTheory.measureReal_def, hU_vol, ENNReal.toReal_natCast]
  have hsub_low : ((1 - 1 / (r * M)) * M) • Ω ⊆ U := by
    intro x hx
    obtain ⟨ω, hωΩ, rfl⟩ := Set.mem_smul_set.mp hx
    let z : Fin d → ℤ := fun i ↦ ⌊((1 - 1 / (r * M)) * M) * ω i⌋
    have hx_cube : ((1 - 1 / (r * M)) * M) • ω ∈ unitCube z := fun i _ ↦
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hz_mem : z ∈ S := by
      rw [mem_latticeDilateFinset]
      let v : Fin d → ℝ := (fun i ↦ (z i : ℝ)) - ((1 - 1 / (r * M)) * M) • ω
      have hv_norm : ‖v‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have h1 : (z i : ℝ) ≤ ((1 - 1 / (r * M)) * M) * ω i := Int.floor_le _
        have h2 : ((1 - 1 / (r * M)) * M) * ω i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
      have hrv_mem : r • v ∈ Ω := hball <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith
      let s₁ : ℝ := 1 - 1 / (r * M)
      let s₂ : ℝ := 1 / (r * M)
      have hs₁_nn : 0 ≤ s₁ := by
        have : 1 / (r * M) < 1 := (div_lt_one (by positivity)).mpr hrM_gt
        linarith
      have hs₂_nn : 0 ≤ s₂ := by positivity
      have hs_sum : s₁ + s₂ = 1 := by dsimp [s₁, s₂]; ring
      refine ⟨s₁ • ω + s₂ • (r • v), hconv hωΩ hrv_mem hs₁_nn hs₂_nn hs_sum, ?_⟩
      ext i
      have hfac : M * (s₂ * r) = 1 := by dsimp [s₂]; field_simp
      dsimp [s₁, v]
      calc M * ((1 - 1 / (r * M)) * ω i + s₂ * (r * ((z i : ℝ) -
              (1 - 1 / (r * M)) * M * ω i)))
          = (1 - 1 / (r * M)) * M * ω i +
              (M * (s₂ * r)) * ((z i : ℝ) - (1 - 1 / (r * M)) * M * ω i) := by ring
        _ = (z i : ℝ) := by rw [hfac]; ring
    exact Set.mem_biUnion hz_mem hx_cube
  have hsub_up : U ⊆ ((1 + 1 / (r * M)) * M) • Ω := by
    intro x hx
    obtain ⟨z, hzS, hx_cube⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨ω, hωΩ, hω_eq⟩ := Set.mem_smul_set.mp (mem_latticeDilateFinset.mp hzS)
    let u : Fin d → ℝ := x - (fun i ↦ (z i : ℝ))
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi := hx_cube i (Set.mem_univ i)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp [u]; linarith [hi.1], by dsimp [u]; linarith [hi.2]⟩
    have hru_mem : r • u ∈ Ω := hball <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    let C : ℝ := (1 + 1 / (r * M)) * M
    have hC_pos : 0 < C := hc₂_pos
    let t₁ : ℝ := M / C
    let t₂ : ℝ := (1 / r) / C
    have ht₁_nn : 0 ≤ t₁ := by positivity
    have ht₂_nn : 0 ≤ t₂ := by positivity
    have ht_sum : t₁ + t₂ = 1 := by
      have hC_eq : C = M + 1 / r := by dsimp [C]; field_simp
      dsimp [t₁, t₂]
      rw [← add_div, ← hC_eq, div_self hC_pos.ne']
    refine ⟨t₁ • ω + t₂ • (r • u), hconv hωΩ hru_mem ht₁_nn ht₂_nn ht_sum, ?_⟩
    ext i
    have hz_i : (z i : ℝ) = M * ω i := (congrFun hω_eq i).symm
    have h1 : C * t₁ = M := mul_div_cancel₀ M hC_pos.ne'
    have h2 : C * (t₂ * r) = 1 := by
      have : C * t₂ = 1 / r := mul_div_cancel₀ (1 / r) hC_pos.ne'
      calc C * (t₂ * r) = (C * t₂) * r := by ring
        _ = (1 / r) * r := by rw [this]
        _ = 1 := one_div_mul_cancel hr.ne'
    dsimp [u]
    calc C * (t₁ * ω i + t₂ * (r * (x i - (z i : ℝ))))
        = (C * t₁) * ω i + (C * (t₂ * r)) * (x i - (z i : ℝ)) := by ring
      _ = M * ω i + 1 * (x i - (z i : ℝ)) := by rw [h1, h2]
      _ = x i := by rw [← hz_i]; ring
  have hlow_vol : MeasureTheory.volume.real (((1 - 1 / (r * M)) * M) • Ω) ≤
      MeasureTheory.volume.real U :=
    MeasureTheory.measureReal_mono hsub_low (by rw [hU_vol]; exact ENNReal.natCast_ne_top _)
  have hup_vol : MeasureTheory.volume.real U ≤
      MeasureTheory.volume.real (((1 + 1 / (r * M)) * M) • Ω) :=
    MeasureTheory.measureReal_mono hsub_up (volume_smul_ne_top hΩ _)
  rw [volume_real_smul_nonneg hc₁_pos.le, hU_real] at hlow_vol
  rw [volume_real_smul_nonneg hc₂_pos.le, hU_real] at hup_vol
  exact ⟨hlow_vol, hup_vol⟩

/-- Given a compact convex body `Ω ⊆ ℝ^d` with `0 ∈ interior Ω`, positive volume, and
`vol(Ω + T Ω) ≤ c * vol(Ω)`, the lattice dilates `ℤ^d ∩ M • Ω` yield arbitrarily large finite
subsets `A ⊆ ℤ^d` with `|A + T A| ≤ (c + η) |A|` for every `η > 0`. -/
theorem exists_large_int_sumDilate_le_of_convex_body {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) {Ω : Set (Fin d → ℝ)}
    (hconv : Convex ℝ Ω) (hΩ : IsCompact Ω)
    (h0 : (0 : Fin d → ℝ) ∈ interior Ω)
    (hvol : 0 < MeasureTheory.volume.real Ω) {c : ℝ}
    (hc : MeasureTheory.volume.real (Ω + (intEndToReal T_ℤ) '' Ω) ≤
      c * MeasureTheory.volume.real Ω) :
    ∀ η > 0, ∀ N₀ : ℕ, ∃ A : Finset (Fin d → ℤ),
      N₀ ≤ A.card ∧ ((Finset.sumDilate T_ℤ A).card : ℝ) ≤ (c + η) * (A.card : ℝ) := by
  intro η hη N₀
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hball : Metric.closedBall (0 : Fin d → ℝ) r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let T_ℝ := intEndToReal T_ℤ
  let Ω' : Set (Fin d → ℝ) := Ω + T_ℝ '' Ω
  have hΩ'_comp : IsCompact Ω' := hΩ.add (hΩ.image T_ℝ.continuous_of_finiteDimensional)
  have hΩ'_conv : Convex ℝ Ω' := hconv.add (hconv.linear_image T_ℝ)
  have h0_mem : (0 : Fin d → ℝ) ∈ Ω := interior_subset h0
  have hΩ_sub : Ω ⊆ Ω' := fun x hx ↦
    ⟨x, hx, 0, ⟨0, h0_mem, map_zero T_ℝ⟩, add_zero x⟩
  have h0' : (0 : Fin d → ℝ) ∈ interior Ω' := interior_mono hΩ_sub h0
  have hball' : Metric.closedBall (0 : Fin d → ℝ) r ⊆ Ω' := hball.trans hΩ_sub
  have hc_nn : 0 ≤ c := by
    have hnn : 0 ≤ MeasureTheory.volume.real Ω' := MeasureTheory.measureReal_nonneg
    nlinarith
  have htend_inv : Tendsto (fun M : ℝ ↦ 1 / (r * M)) atTop (𝓝 0) := by
    have hrm : Tendsto (fun M : ℝ ↦ r * M) atTop atTop :=
      Tendsto.const_mul_atTop hr tendsto_id
    have hfun : (fun M : ℝ ↦ 1 / (r * M)) = (fun x : ℝ ↦ x⁻¹) ∘ (fun M : ℝ ↦ r * M) := by
      ext M
      simp [one_div]
    rw [hfun]
    exact tendsto_inv_atTop_zero.comp hrm
  have htend_ratio :
      Tendsto (fun M : ℝ ↦ ((1 + 1 / (r * M)) / (1 - 1 / (r * M))) ^ d * c) atTop (𝓝 c) := by
    have h1 : Tendsto (fun M : ℝ ↦ 1 + 1 / (r * M)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add htend_inv
    have h2 : Tendsto (fun M : ℝ ↦ 1 - 1 / (r * M)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htend_inv
    have h3 : Tendsto (fun M : ℝ ↦ ((1 + 1 / (r * M)) / (1 - 1 / (r * M))) ^ d) atTop (𝓝 1) := by
      simpa using (h1.div h2 one_ne_zero).pow d
    simpa using h3.mul_const c
  have hev_ratio : ∀ᶠ M : ℝ in atTop,
      ((1 + 1 / (r * M)) / (1 - 1 / (r * M))) ^ d * c < c + η :=
    htend_ratio.eventually (gt_mem_nhds (by linarith))
  have hev_M : ∀ᶠ M : ℝ in atTop,
      max (2 / r) (max 2 (2 * (N₀ : ℝ) / MeasureTheory.volume.real Ω)) < M :=
    eventually_gt_atTop _
  obtain ⟨M, hM_ratio, hM_big⟩ := (hev_ratio.and hev_M).exists
  have hM_2r : 2 / r < M := lt_of_le_of_lt (le_max_left _ _) hM_big
  have hM_2 : (2 : ℝ) < M :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM_big
  have hM_N : 2 * (N₀ : ℝ) / MeasureTheory.volume.real Ω < M :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM_big
  have hM_1r : 1 / r < M := lt_trans (div_lt_div_of_pos_right (by norm_num) hr) hM_2r
  have hM_pos : 0 < M := by linarith
  have h1m_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (r * M) := by
    have hrM2 : 2 < r * M := by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hM_2r
    have : 1 / (r * M) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hrM2.le
    linarith
  have h1m_pos : 0 < 1 - 1 / (r * M) := by linarith
  let A : Finset (Fin d → ℤ) := latticeDilateFinset Ω hΩ M
  let A' : Finset (Fin d → ℤ) := latticeDilateFinset Ω' hΩ'_comp M
  have hsand_low := (card_latticeDilateFinset_sandwich hconv hΩ hr hball hM_1r).1
  have hsand_up := (card_latticeDilateFinset_sandwich hΩ'_conv hΩ'_comp hr hball' hM_1r).2
  have hsub : Finset.sumDilate T_ℤ A ⊆ A' := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := (Finset.mem_sumDilate T_ℤ A z).mp hz
    obtain ⟨x, hxΩ, hx_eq⟩ := Set.mem_smul_set.mp (mem_latticeDilateFinset.mp ha)
    obtain ⟨y, hyΩ, hy_eq⟩ := Set.mem_smul_set.mp (mem_latticeDilateFinset.mp hb)
    rw [mem_latticeDilateFinset]
    refine ⟨x + T_ℝ y, ⟨x, hxΩ, T_ℝ y, ⟨y, hyΩ, rfl⟩, rfl⟩, ?_⟩
    have hTb : (fun i ↦ (T_ℤ b i : ℝ)) = M • T_ℝ y := by
      rw [← intEndToReal_apply_int T_ℤ b, ← hy_eq, map_smul]
    ext i
    have h1 : (a i : ℝ) = M * x i := (congrFun hx_eq i).symm
    have h2 : (T_ℤ b i : ℝ) = M * T_ℝ y i := congrFun hTb i
    simp only [Pi.add_apply, Pi.smul_apply, Int.cast_add, smul_eq_mul, h1, h2]
    ring
  have hcard_ge : (N₀ : ℝ) ≤ (A.card : ℝ) := by
    have hbase_ge : (1 : ℝ) ≤ (1 - 1 / (r * M)) * M := by nlinarith
    have hpow_ge : M / 2 ≤ ((1 - 1 / (r * M)) * M) ^ d := by
      calc M / 2 ≤ (1 - 1 / (r * M)) * M := by nlinarith
        _ = ((1 - 1 / (r * M)) * M) ^ 1 := (pow_one _).symm
        _ ≤ ((1 - 1 / (r * M)) * M) ^ d := pow_le_pow_right₀ hbase_ge hd
    have hN_le : (N₀ : ℝ) ≤ (M / 2) * MeasureTheory.volume.real Ω := by
      have := (div_lt_iff₀ hvol).mp hM_N
      linarith
    exact hN_le.trans ((mul_le_mul_of_nonneg_right hpow_ge hvol.le).trans hsand_low)
  refine ⟨A, by exact_mod_cast hcard_ge, ?_⟩
  have hsum_le : ((Finset.sumDilate T_ℤ A).card : ℝ) ≤ (A'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hup_c : ((Finset.sumDilate T_ℤ A).card : ℝ) ≤
      ((1 + 1 / (r * M)) * M) ^ d * (c * MeasureTheory.volume.real Ω) :=
    hsum_le.trans (hsand_up.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
  have hfactor : ((1 + 1 / (r * M)) * M) ^ d * (c * MeasureTheory.volume.real Ω) =
      (((1 + 1 / (r * M)) / (1 - 1 / (r * M))) ^ d * c) *
        (((1 - 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω) := by
    rw [mul_pow, mul_pow, div_pow]
    have hne : (1 - 1 / (r * M)) ^ d ≠ 0 := pow_ne_zero d h1m_pos.ne'
    calc (1 + 1 / (r * M)) ^ d * M ^ d * (c * MeasureTheory.volume.real Ω)
        = ((1 + 1 / (r * M)) ^ d / (1 - 1 / (r * M)) ^ d * (1 - 1 / (r * M)) ^ d) *
            M ^ d * (c * MeasureTheory.volume.real Ω) := by rw [div_mul_cancel₀ _ hne]
      _ = ((1 + 1 / (r * M)) ^ d / (1 - 1 / (r * M)) ^ d * c) *
            ((1 - 1 / (r * M)) ^ d * M ^ d * MeasureTheory.volume.real Ω) := by ring
  have hprod_pos : 0 ≤ ((1 - 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω := by
    positivity
  calc ((Finset.sumDilate T_ℤ A).card : ℝ)
      ≤ ((1 + 1 / (r * M)) * M) ^ d * (c * MeasureTheory.volume.real Ω) := hup_c
    _ = (((1 + 1 / (r * M)) / (1 - 1 / (r * M))) ^ d * c) *
          (((1 - 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω) := hfactor
    _ ≤ (c + η) * (((1 - 1 / (r * M)) * M) ^ d * MeasureTheory.volume.real Ω) :=
        mul_le_mul_of_nonneg_right hM_ratio.le hprod_pos
    _ ≤ (c + η) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hsand_low (by linarith)

end ConvexLatticeCounting

/-! ### 5. Remark 4.2: Sparse-cell density refinement -/

section StructuralDensityRefinement

/-- Finite set of lattice points in `latticeCube d N` belonging to `subcubeCell N B m`. -/
noncomputable def subcubeCellFinset {d : ℕ} (N B : ℕ) (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  @Finset.filter _ (· ∈ subcubeCell N B m) (Classical.decPred _) (latticeCube d N)

/-- Definitional expansion of `subcubeCellFinset`. -/
theorem subcubeCellFinset_def {d : ℕ} (N B : ℕ) (m : Fin d → ℕ) :
    subcubeCellFinset N B m =
      @Finset.filter _ (· ∈ subcubeCell N B m) (Classical.decPred _) (latticeCube d N) := by
  rfl

@[simp, grind =]
theorem mem_subcubeCellFinset {d N B : ℕ} {m : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ subcubeCellFinset N B m ↔ x ∈ latticeCube d N ∧ x ∈ subcubeCell N B m := by
  classical
  rw [subcubeCellFinset, @Finset.mem_filter]

/-- When `∀ j, m j < B` and `1 ≤ N`, `1 ≤ B`, every integer point in `subcubeCell N B m` already
lies in `latticeCube d N`. -/
theorem mem_subcubeCellFinset_iff_of_lt {d N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    {m : Fin d → ℕ} (hm : ∀ j, m j < B) {x : Fin d → ℤ} :
    x ∈ subcubeCellFinset N B m ↔ x ∈ subcubeCell N B m := by
  rw [mem_subcubeCellFinset, and_iff_right_iff_imp]
  intro hx
  rw [mem_latticeCube]
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hstep_nn : 0 ≤ (N : ℝ) / B := by positivity
  intro j
  have hxj := (mem_subcubeCell.mp hx) j
  have h0 : (0 : ℝ) ≤ (x j : ℝ) :=
    (mul_nonneg (Nat.cast_nonneg (m j)) hstep_nn).trans hxj.1
  have hm1 : (m j : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hm j
  have hN_lt : (x j : ℝ) < (N : ℝ) := hxj.2.trans_le <|
    (mul_le_mul_of_nonneg_right hm1 hstep_nn).trans_eq (mul_div_cancel₀ (N : ℝ) hB_pos.ne')
  exact ⟨by exact_mod_cast h0, by exact_mod_cast hN_lt⟩

/-- **Remark 4.2**: Given a dense subset `A ⊆ [0, N)^d` (`|A| ≥ ε N^d`) and cells `M` with
`A' = cellFilter N B M A` satisfying `|A'| ≥ (1 - δ) |A|`, discarding cells `m ∈ M` in which
`A'` has density strictly below `ε^2 / 2` removes at most `ε |A|` (in fact `(ε / 2) |A|`) points
while preserving all points of `A'` in every retained cell `m ∈ M'`. -/
theorem remark_structural_density_refinement {d N B : ℕ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    {ε δ : ℝ} (hε : 0 < ε)
    {A : Finset (Fin d → ℤ)} (hA_sub : A ⊆ latticeCube d N)
    (hA_card : ε * (N : ℝ) ^ d ≤ (A.card : ℝ))
    {M : Finset (Fin d → ℕ)}
    (hA'_card : (1 - δ) * (A.card : ℝ) ≤ ((cellFilter N B M A).card : ℝ)) :
    ∃ M' : Finset (Fin d → ℕ),
      M' ⊆ M ∧
      cellFilter N B M' A ⊆ cellFilter N B M A ∧
      (((cellFilter N B M A) \ (cellFilter N B M' A)).card : ℝ) ≤ ε * (A.card : ℝ) ∧
      (1 - δ - ε) * (A.card : ℝ) ≤ ((cellFilter N B M' A).card : ℝ) ∧
      (∀ m ∈ M',
        (ε ^ 2 / 2) * ((subcubeCellFinset N B m).card : ℝ) ≤
          ((cellFilter N B M' A ∩ subcubeCellFinset N B m).card : ℝ)) ∧
      (∀ m ∈ M', ∀ y ∈ cellFilter N B M A, y ∈ subcubeCell N B m →
        y ∈ cellFilter N B M' A) := by
  classical
  let A' := cellFilter N B M A
  let M' : Finset (Fin d → ℕ) := M.filter fun m ↦
    (ε ^ 2 / 2) * ((subcubeCellFinset N B m).card : ℝ) ≤
      ((A' ∩ subcubeCellFinset N B m).card : ℝ)
  have hM'_sub : M' ⊆ M := Finset.filter_subset _ _
  let A'' := cellFilter N B M' A
  have hA''_sub : A'' ⊆ A' := fun a ha ↦ by
    obtain ⟨haA, m, hmM', ham⟩ := mem_cellFilter.mp ha
    exact mem_cellFilter.mpr ⟨haA, m, hM'_sub hmM', ham⟩
  have hpres : ∀ m ∈ M', ∀ y ∈ A', y ∈ subcubeCell N B m → y ∈ A'' := fun m hmM' y hy hym ↦
    mem_cellFilter.mpr ⟨(mem_cellFilter.mp hy).1, m, hmM', hym⟩
  have hinter_eq : ∀ m ∈ M',
      A'' ∩ subcubeCellFinset N B m = A' ∩ subcubeCellFinset N B m := fun m hmM' ↦ by
    ext a
    simp only [Finset.mem_inter, mem_subcubeCellFinset]
    exact ⟨fun ⟨ha'', h⟩ ↦ ⟨hA''_sub ha'', h⟩,
      fun ⟨ha', hcube, hcell⟩ ↦ ⟨hpres m hmM' a ha' hcell, hcube, hcell⟩⟩
  have hdiff_sub : A' \ A'' ⊆ (M \ M').biUnion fun m ↦ A' ∩ subcubeCellFinset N B m := by
    intro a ha
    have haA' : a ∈ A' := (Finset.mem_sdiff.mp ha).1
    have ha_not : a ∉ A'' := (Finset.mem_sdiff.mp ha).2
    obtain ⟨haA, m, hmM, ham⟩ := mem_cellFilter.mp haA'
    have hm_not : m ∉ M' := fun hmM' ↦ ha_not (mem_cellFilter.mpr ⟨haA, m, hmM', ham⟩)
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hmM, hm_not⟩,
      Finset.mem_inter.mpr ⟨haA', mem_subcubeCellFinset.mpr ⟨hA_sub haA, ham⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint ((M \ M' : Finset (Fin d → ℕ)) : Set (Fin d → ℕ))
      (subcubeCellFinset N B) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hpd := subcubeCell_pairwiseDisjoint N B (by omega) (by omega)
      (Set.mem_univ m₁) (Set.mem_univ m₂) hne
    exact Set.disjoint_left.mp hpd (mem_subcubeCellFinset.mp hx₁).2 (mem_subcubeCellFinset.mp hx₂).2
  have hsum_cells : ∑ m ∈ M \ M', (subcubeCellFinset N B m).card ≤ N ^ d := by
    rw [← Finset.card_biUnion hdisj, ← card_latticeCube d N]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hx
    exact (mem_subcubeCellFinset.mp hxm).1
  have hdiff_le : ((A' \ A'').card : ℝ) ≤ ε * (A.card : ℝ) := by
    have h1 : ((A' \ A'').card : ℝ) ≤
        ∑ m ∈ M \ M', ((A' ∩ subcubeCellFinset N B m).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    have h2 : ∑ m ∈ M \ M', ((A' ∩ subcubeCellFinset N B m).card : ℝ) ≤
        ∑ m ∈ M \ M', (ε ^ 2 / 2) * ((subcubeCellFinset N B m).card : ℝ) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmM : m ∈ M := (Finset.mem_sdiff.mp hm).1
      have hm_not : m ∉ M' := (Finset.mem_sdiff.mp hm).2
      have hlt : ¬ (ε ^ 2 / 2) * ((subcubeCellFinset N B m).card : ℝ) ≤
          ((A' ∩ subcubeCellFinset N B m).card : ℝ) :=
        fun hge ↦ hm_not (Finset.mem_filter.mpr ⟨hmM, hge⟩)
      exact le_of_lt (lt_of_not_ge hlt)
    have hsum_cells_real :
        (∑ m ∈ M \ M', ((subcubeCellFinset N B m).card : ℝ)) ≤ (N : ℝ) ^ d := by
      exact_mod_cast hsum_cells
    calc ((A' \ A'').card : ℝ)
        ≤ ∑ m ∈ M \ M', (ε ^ 2 / 2) * ((subcubeCellFinset N B m).card : ℝ) := h1.trans h2
      _ = (ε ^ 2 / 2) * ∑ m ∈ M \ M', ((subcubeCellFinset N B m).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (ε ^ 2 / 2) * (N : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hsum_cells_real (by positivity)
      _ = (ε / 2) * (ε * (N : ℝ) ^ d) := by ring
      _ ≤ (ε / 2) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA_card (by positivity)
      _ ≤ ε * (A.card : ℝ) := by nlinarith [show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _]
  have hA''_card : (1 - δ - ε) * (A.card : ℝ) ≤ (A''.card : ℝ) := by
    have hsp : ((A' \ A'').card : ℝ) + (A''.card : ℝ) = (A'.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hA''_sub
    linarith
  refine ⟨M', hM'_sub, hA''_sub, hdiff_le, hA''_card, fun m hmM' ↦ ?_, hpres⟩
  rw [hinter_eq m hmM']
  exact (Finset.mem_filter.mp hmM').2

end StructuralDensityRefinement

end Papers.arxiv_2311_09399
