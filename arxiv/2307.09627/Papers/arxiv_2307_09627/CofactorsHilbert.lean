module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maritza Sirvent, Tatyana Sorokina, Nelly
   Villamizar, Beihui Yuan, "Multivariate polynomial splines on generalized oranges",
   arXiv:2307.09627, https://arxiv.org/abs/2307.09627v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SimplexSpline.PiecewiseSpline
public import PaperLib.RingTheory.PowerSeries.FiltrationHilbert
public import Papers.arxiv_2307_09627.ProjectedOrange

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tensor Product Structure, Hilbert Series, and Spline Dimensions on Generalized Oranges

This module formalizes Sections 1, 3, and 4 of Maritza Sirvent, Tatyana Sorokina, Nelly
Villamizar, and Beihui
Yuan, *Multivariate polynomial splines on generalized oranges* (`arXiv:2307.09627v1`), proved under
standard Lean axioms.

We equip `Δ.totalSplineSpace r` with its ascending degree filtration `totalSplineFiltration Δ r`. On
a medial-aligned `(k, i)`-orange `O` in `EuclideanSpace ℝ (Fin k)` with projected `(i, i)`-orange
`C := halign.projectedOrange`, we prove the filtered vector space isomorphism
`O.totalSplineSpace r ≃ₗ[ℝ] C.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ` and graded step
isomorphisms on `O.splineSpace r d`, deduce invariance across `(k, i)`-oranges sharing a
`(k - i)`-dimensional medial subspace and projected orange, establish the formal Hilbert series
identities, and prove the main spline dimension theorem together with its extremal and
coordinate-free forms.

## Main declarations

- `Papers.arxiv_2307_09627.totalSplineFiltration`,
  `Papers.arxiv_2307_09627.totalSplineFiltrationEquiv`,
  `Papers.arxiv_2307_09627.filtrationHilbertSeries_totalSplineFiltration`
- `Papers.arxiv_2307_09627.IsMedialAligned.splineTensorToTotalLM`,
  `Papers.arxiv_2307_09627.IsMedialAligned.totalSplineTensorEquiv`,
  `Papers.arxiv_2307_09627.IsMedialAligned.splineSpaceTensorFiltrationEquiv`
- `Papers.arxiv_2307_09627.IsMedialAligned.splineSpaceEquivOfProjectedOrangeEq`,
  `Papers.arxiv_2307_09627.splineSpaceEquivOfSameMedialSubspace`,
  `Papers.arxiv_2307_09627.finrank_splineSpace_eq_of_same_medial_subspace`
- `Papers.arxiv_2307_09627.IsMedialAligned.one_sub_X_pow_mul_hilbertSeries_splineSpace`,
  `Papers.arxiv_2307_09627.IsMedialAligned.hilbertSeries_splineSpace_eq`
- `Papers.arxiv_2307_09627.IsMedialAligned.finrank_splineSpace_eq_sum_multichoose`,
  `Papers.arxiv_2307_09627.IsMedialAligned.finrank_splineSpace_eq_sum_choose`,
  `Papers.arxiv_2307_09627.IsOrange.finrank_splineSpace_of_zero`,
  `Papers.arxiv_2307_09627.IsMedialAligned.finrank_splineSpace_of_eq`,
  `Papers.arxiv_2307_09627.IsOrange.exists_projected_orange_finrank_splineSpace_eq`

## Source correspondence

- `\label{eq:def_total_spline_space}` (`arXiv:2307.09627v1`, Eq. (10)) — `totalSplineFiltration`,
  `totalSplineFiltration_mono`, `iSup_totalSplineFiltration`, `totalSplineFiltrationEquiv`,
  `filtrationHilbertSeries_totalSplineFiltration`
- `\label{Prop:tensor_product_structure_on_oranges}`, `\label{eq:sumSplinef}` (`arXiv:2307.09627v1`,
  Prop. 3.1 & Eqs. (11)–(12)) — `IsMedialAligned.splineTensorToTotalLM`,
  `IsMedialAligned.totalSplineTensorEquiv`,
  `IsMedialAligned.map_totalSplineFiltration_totalSplineTensorEquiv`,
  `IsMedialAligned.splineSpaceTensorFiltrationEquiv`
- `\label{standard_orange}` (`arXiv:2307.09627v1`, Cor. 3.2) —
  `IsMedialAligned.splineSpaceEquivOfProjectedOrangeEq`,
  `IsMedialAligned.finrank_splineSpace_eq_of_projectedOrange_eq`,
  `splineSpaceEquivOfSameMedialSubspace`, `finrank_splineSpace_eq_of_same_medial_subspace`
- `\label{Prop:Prop_Hilbert_series}`, `\label{eqn:Hilb_series}` (`arXiv:2307.09627v1`, Cor. 4.1 &
  Eq. (13)) — `IsMedialAligned.one_sub_X_pow_mul_hilbertSeries_splineSpace`,
  `IsMedialAligned.hilbertSeries_splineSpace_eq`
- `\label{theor:sumdim}`, `\label{eq:main_result_formula}` (`arXiv:2307.09627v1`, Thm. 1.1 &
  Eq. (1)) — `IsMedialAligned.finrank_splineSpace_eq_sum_multichoose`,
  `IsMedialAligned.finrank_splineSpace_eq_sum_choose`, `IsOrange.finrank_splineSpace_of_zero`,
  `IsMedialAligned.finrank_splineSpace_of_eq`,
  `IsOrange.exists_projected_orange_finrank_splineSpace_eq`,
  `IsOrange.exists_projected_orange_finrank_splineSpace_eq_choose`

## Formalization Notes

In Theorem 1.1 (`arXiv:2307.09627v1`, Eq. (1), `oranges.tex:252`), the summand is printed with
typographical subscript `\dim S^r_i(\mathcal{C})` instead of the summation index
`\dim S^r_j(\mathcal{C})` proved in Section 4 (`oranges.tex:592`). At `i = k`,
`(k - i).multichoose (d - j)` evaluates to `1` for `j = d` and `0` for `j < d` across all
`0 ≤ i ≤ k`, whereas in `ℕ` the truncated-subtraction binomial `(d + k - i - j - 1).choose
(k - i - 1)` requires `i < k` (since `k - k - 1 = 0` in `ℕ` makes `choose _ 0 = 1` for every
`j ≤ d`). Both forms are proved below; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_09627

open Finset Set Geometry Geometry.SimplicialComplex
open scoped TensorProduct Topology

/-! ### 1. Ascending Degree Filtration on `totalSplineSpace` -/

section TotalSplineFiltration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The degree-`d` subspace of `Δ.totalSplineSpace r`, induced by pulling back `Δ.splineSpace r d`
along `(Δ.totalSplineSpace r).subtype`. -/
noncomputable def totalSplineFiltration (Δ : SimplicialComplex ℝ E) (r d : ℕ) :
    Submodule ℝ (Δ.totalSplineSpace r) :=
  (Δ.splineSpace r d).comap (Δ.totalSplineSpace r).subtype

theorem totalSplineFiltration_def (Δ : SimplicialComplex ℝ E) (r d : ℕ) :
    totalSplineFiltration Δ r d = (Δ.splineSpace r d).comap (Δ.totalSplineSpace r).subtype := by rfl

@[simp, grind =]
theorem mem_totalSplineFiltration_iff {Δ : SimplicialComplex ℝ E} {r d : ℕ}
    {f : Δ.totalSplineSpace r} :
    f ∈ totalSplineFiltration Δ r d ↔ f.1 ∈ Δ.splineSpace r d := Submodule.mem_comap

/-- The degree filtration `totalSplineFiltration Δ r` is ascending. -/
theorem totalSplineFiltration_mono (Δ : SimplicialComplex ℝ E) (r : ℕ) :
    Monotone (totalSplineFiltration Δ r) :=
  fun _ _ hd ↦ Submodule.comap_mono (Δ.splineSpace_mono_degree r hd)

/-- The ascending filtration `totalSplineFiltration Δ r` exhausts `Δ.totalSplineSpace r`. -/
theorem iSup_totalSplineFiltration (Δ : SimplicialComplex ℝ E) (r : ℕ) :
    ⨆ d : ℕ, totalSplineFiltration Δ r d = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ by
    obtain ⟨d, hd⟩ := Δ.mem_totalSplineSpace_iff.mp f.2
    exact Submodule.mem_iSup_of_mem d (mem_totalSplineFiltration_iff.mpr hd)

/-- Canonical `ℝ`-linear isomorphism `totalSplineFiltration Δ r d ≃ₗ[ℝ] Δ.splineSpace r d`. -/
noncomputable def totalSplineFiltrationEquiv (Δ : SimplicialComplex ℝ E) (r d : ℕ) :
    totalSplineFiltration Δ r d ≃ₗ[ℝ] Δ.splineSpace r d :=
  Submodule.comapSubtypeEquivOfLe (Δ.le_totalSplineSpace r d)

theorem coe_totalSplineFiltrationEquiv_apply_def (Δ : SimplicialComplex ℝ E) (r d : ℕ)
    (f : totalSplineFiltration Δ r d) :
    (totalSplineFiltrationEquiv Δ r d f : Δ.space → ℝ) = f.1.1 := by rfl

@[simp, grind =]
theorem coe_totalSplineFiltrationEquiv_apply (Δ : SimplicialComplex ℝ E) (r d : ℕ)
    (f : totalSplineFiltration Δ r d) :
    (totalSplineFiltrationEquiv Δ r d f : Δ.space → ℝ) = f.1.1 := by rfl

@[simp, grind =]
theorem coe_totalSplineFiltrationEquiv_symm_apply (Δ : SimplicialComplex ℝ E) (r d : ℕ)
    (f : Δ.splineSpace r d) :
    (((totalSplineFiltrationEquiv Δ r d).symm f : totalSplineFiltration Δ r d) :
      Δ.totalSplineSpace r).1 = f.1 := by rfl

/-- Each filtered step `totalSplineFiltration Δ r d` on a finite pure `k`-dimensional complex in a
`k`-dimensional space is finite-dimensional over `ℝ`. -/
theorem moduleFinite_totalSplineFiltration {Δ : SimplicialComplex ℝ E} {k : ℕ}
    (hfin : Δ.faces.Finite) (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k)
    (hdim : Module.finrank ℝ E = k) (r d : ℕ) :
    Module.Finite ℝ (totalSplineFiltration Δ r d) := by
  have := Δ.moduleFinite_splineSpace hfin hpure hdim r d
  exact Module.Finite.equiv (totalSplineFiltrationEquiv Δ r d).symm

/-- The formal Hilbert series of `totalSplineFiltration Δ r` coincides with that of
`Δ.splineSpace r`. -/
theorem filtrationHilbertSeries_totalSplineFiltration (R : Type*) [Semiring R]
    (Δ : SimplicialComplex ℝ E) (r : ℕ) :
    Submodule.filtrationHilbertSeries R (totalSplineFiltration Δ r) =
      Submodule.filtrationHilbertSeries R (Δ.splineSpace r) :=
  Submodule.filtrationHilbertSeries_congr R (totalSplineFiltrationEquiv Δ r)

end TotalSplineFiltration

/-! ### 2. Coordinate-Split Polynomials and Filtered Tensor Product Isomorphism (Prop. 3.1) -/

section PolynomialSplittingHelpers

private theorem submodule_sum_apply {α ι : Type*} {S : Submodule ℝ (α → ℝ)} (B : Finset ι)
    (f : ι → S) (x : α) : (∑ b ∈ B, f b).1 x = ∑ b ∈ B, (f b).1 x := by simp

private noncomputable def splitCoordLinearEquiv {k i : ℕ} (hik : i ≤ k) :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] (Fin i ⊕ Fin (k - i) → ℝ) where
  toFun z := Sum.elim (orangeProj hik z).ofLp (medialProj hik z).ofLp
  map_add' _ _ := funext fun s ↦ by cases s <;> simp [map_add]
  map_smul' _ _ := funext fun s ↦ by cases s <;> simp [map_smul]
  invFun w := (orangeSplitEquiv hik).symm (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr))
  left_inv z := by
    change (orangeSplitEquiv hik).symm (orangeProj hik z, medialProj hik z) = z
    rw [← orangeSplitEquiv_apply]; exact (orangeSplitEquiv hik).symm_apply_apply z
  right_inv w := funext fun s ↦ by
    cases s with
    | inl a =>
      exact congrFun (congrArg WithLp.ofLp (orangeProj_orangeSplitEquiv_symm hik
        (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)))) a
    | inr b =>
      exact congrFun (congrArg WithLp.ofLp (medialProj_orangeSplitEquiv_symm hik
        (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)))) b

private theorem mul_eval_mem_polyFunSubmodule {k i j m d : ℕ} (hik : i ≤ k) (hdeg : j + m ≤ d)
    {q : EuclideanSpace ℝ (Fin i) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin i)) j)
    {P : MvPolynomial (Fin (k - i)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ m) :
    (fun z : EuclideanSpace ℝ (Fin k) ↦
      q (orangeProj hik z) * MvPolynomial.eval (medialProj hik z).ofLp P) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin k)) d := by
  obtain ⟨Q, hQ, hqQ⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv (splitCoordLinearEquiv hik)]
  refine ⟨MvPolynomial.rename Sum.inl Q * MvPolynomial.rename Sum.inr P, ?_, fun z ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hQ hP ⊢
    exact (MvPolynomial.totalDegree_mul _ _).trans <|
      (Nat.add_le_add (MvPolynomial.totalDegree_rename_le Sum.inl Q)
        (MvPolynomial.totalDegree_rename_le Sum.inr P)).trans ((Nat.add_le_add hQ hP).trans hdeg)
  · rw [hqQ (orangeProj hik z), MvPolynomial.eval_mul, MvPolynomial.eval_rename,
      MvPolynomial.eval_rename]; rfl

private theorem eq_zero_of_sum_monomial_eval_eq_zero_on_open {n : ℕ}
    {B : Finset (Fin n →₀ ℕ)} {c : (Fin n →₀ ℕ) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hne : V.Nonempty)
    (hzero : ∀ y ∈ V, ∑ β ∈ B,
      c β * MvPolynomial.eval y.ofLp (MvPolynomial.monomial β (1 : ℝ)) = 0) :
    ∀ β ∈ B, c β = 0 := by
  let P : MvPolynomial (Fin n) ℝ := ∑ β ∈ B, MvPolynomial.monomial β (c β)
  have hf_mem : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp P) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin n)) P.totalDegree :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl, fun _ ↦ rfl⟩
  have hf_eval : ∀ y : EuclideanSpace ℝ (Fin n), MvPolynomial.eval y.ofLp P =
      ∑ β ∈ B, c β * MvPolynomial.eval y.ofLp (MvPolynomial.monomial β (1 : ℝ)) := fun y ↦ by
    simp only [P, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show MvPolynomial.monomial β (c β) =
      MvPolynomial.C (c β) * MvPolynomial.monomial β (1 : ℝ) by ext; simp,
      MvPolynomial.eval_mul, MvPolynomial.eval_C]
  have hf_eq0 := Module.eq_zero_of_mem_polyFunSubmodule_of_eqOn_open hV hne hf_mem
    fun y hy ↦ (hf_eval y).trans (hzero y hy)
  let e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toAffineEquiv
  have hP0 : P = 0 := MvPolynomial.evalFunLM_injective e
    (funext fun y ↦ (congrFun hf_eq0 y).trans (by simp))
  intro β hβ
  simpa [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hβ] using
    congrArg (fun q : MvPolynomial (Fin n) ℝ ↦ q.coeff β) hP0

private noncomputable def boundedMonomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion fun m ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag m

private theorem mem_boundedMonomials_iff {n d : ℕ} {β : Fin n →₀ ℕ} :
    β ∈ boundedMonomials n d ↔ β.sum (fun _ e ↦ e) ≤ d := by
  simp only [boundedMonomials, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
    Finset.subset_univ, and_true, Nat.lt_succ_iff]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact ⟨fun ⟨m, hm, hsum⟩ ↦ hsum ▸ hm, fun h ↦ ⟨_, h, rfl⟩⟩

private theorem sum_finsupp_split {i m : ℕ} (γ : Fin i ⊕ Fin m →₀ ℕ) :
    γ = (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1.mapDomain Sum.inl +
      (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2.mapDomain Sum.inr := by
  ext (a | b)
  · rw [Finsupp.add_apply,
      Finsupp.mapDomain_apply' Set.univ (f := (Sum.inl : Fin i → Fin i ⊕ Fin m))
        _ (Set.subset_univ _) Sum.inl_injective.injOn (Set.mem_univ a),
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero,
      Finsupp.fst_sumFinsuppAddEquivProdFinsupp]
  · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add,
      Finsupp.mapDomain_apply' Set.univ (f := (Sum.inr : Fin m → Fin i ⊕ Fin m))
        _ (Set.subset_univ _) Sum.inr_injective.injOn (Set.mem_univ b),
      Finsupp.snd_sumFinsuppAddEquivProdFinsupp]

private theorem sum_exp_split {i m : ℕ} (γ : Fin i ⊕ Fin m →₀ ℕ) :
    γ.sum (fun _ e ↦ e) = (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1.sum (fun _ e ↦ e) +
      (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2.sum (fun _ e ↦ e) := by
  conv_lhs => rw [sum_finsupp_split γ]
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective,
    Finsupp.sum_mapDomain_index_inj Sum.inr_injective]

private noncomputable def slicePoly {i m : ℕ} (P : MvPolynomial (Fin i ⊕ Fin m) ℝ)
    (β : Fin m →₀ ℕ) : MvPolynomial (Fin i) ℝ :=
  ∑ γ ∈ P.support with (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2 = β,
    MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1 (P.coeff γ)

private theorem slicePoly_mem_restrictTotalDegree {i m d : ℕ}
    {P : MvPolynomial (Fin i ⊕ Fin m) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin i ⊕ Fin m) ℝ d) (β : Fin m →₀ ℕ) :
    slicePoly P β ∈ MvPolynomial.restrictTotalDegree (Fin i) ℝ (d - β.sum (fun _ e ↦ e)) := by
  refine Submodule.sum_mem _ fun γ hγ ↦ ?_
  obtain ⟨hγ_supp, rfl⟩ := Finset.mem_filter.mp hγ
  have hγ_le : γ.sum (fun _ e ↦ e) ≤ d :=
    (Finset.le_sup (f := fun s : Fin i ⊕ Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hγ_supp).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP)
  rw [sum_exp_split γ] at hγ_le; rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_monomial_le _ (P.coeff γ)).trans (Nat.le_sub_of_add_le hγ_le)

private theorem eval_eq_sum_slicePoly {i m d : ℕ} {P : MvPolynomial (Fin i ⊕ Fin m) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin i ⊕ Fin m) ℝ d)
    (x : Fin i → ℝ) (y : Fin m → ℝ) :
    MvPolynomial.eval (Sum.elim x y) P =
      ∑ β ∈ boundedMonomials m d, MvPolynomial.eval x (slicePoly P β) *
        MvPolynomial.eval y (MvPolynomial.monomial β (1 : ℝ)) := by
  have hmaps : ∀ γ ∈ P.support,
      (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2 ∈ boundedMonomials m d := fun γ hγ ↦ by
    rw [mem_boundedMonomials_iff]
    have hγ_le : γ.sum (fun _ e ↦ e) ≤ d :=
      (Finset.le_sup (f := fun s : Fin i ⊕ Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hγ).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP)
    rw [sum_exp_split γ] at hγ_le; omega
  have hterm : ∀ γ : Fin i ⊕ Fin m →₀ ℕ,
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.monomial γ (P.coeff γ)) =
        MvPolynomial.eval x
          (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1 (P.coeff γ)) *
        MvPolynomial.eval y
          (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2 (1 : ℝ)) := fun γ ↦ by
    have hmon : MvPolynomial.monomial γ (P.coeff γ) =
        MvPolynomial.rename Sum.inl
          (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1 (P.coeff γ)) *
        MvPolynomial.rename Sum.inr
          (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).2 (1 : ℝ)) := by
      rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, ← sum_finsupp_split γ]
    rw [hmon, MvPolynomial.eval_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]; rfl
  conv_lhs => rw [P.as_sum, map_sum, Finset.sum_congr rfl fun γ _ ↦ hterm γ,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun γ ↦ MvPolynomial.eval x
      (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp γ).1 (P.coeff γ)) *
      MvPolynomial.eval y (MvPolynomial.monomial β (1 : ℝ)))
    (fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]), ← Finset.sum_mul, ← map_sum]; rfl

private theorem iteratedFDeriv_finset_sum_const_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (B : Finset ι) (c : ι → ℝ) (a : ι → E → ℝ)
    (ha : ∀ b ∈ B, ContDiff ℝ (⊤ : WithTop ℕ∞) (a b)) (m : ℕ) (x : E) (u : Fin m → E) :
    iteratedFDeriv ℝ m (fun z ↦ ∑ b ∈ B, c b * a b z) x u =
      ∑ b ∈ B, c b * iteratedFDeriv ℝ m (a b) x u := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert b₀ s hb₀ ih =>
    have hb₀_cd : ContDiffAt ℝ (m : WithTop ℕ∞) (fun z ↦ c b₀ * a b₀ z) x :=
      ((contDiff_const.mul (ha b₀ (Finset.mem_insert_self b₀ s))).contDiffAt).of_le le_top
    have hs_cd : ContDiffAt ℝ (m : WithTop ℕ∞) (fun z ↦ ∑ b ∈ s, c b * a b z) x :=
      (ContDiff.sum fun b hb ↦ contDiff_const.mul
        (ha b (Finset.mem_insert_of_mem hb))).contDiffAt.of_le le_top
    have hsmul : iteratedFDeriv ℝ m (fun z ↦ c b₀ * a b₀ z) x u =
        c b₀ * iteratedFDeriv ℝ m (a b₀) x u := by
      change iteratedFDeriv ℝ m (c b₀ • a b₀) x u = _
      rw [iteratedFDeriv_const_smul_apply
        (((ha b₀ (Finset.mem_insert_self b₀ s)).contDiffAt).of_le le_top)]
      simp [smul_eq_mul]
    rw [show (fun z ↦ ∑ b ∈ insert b₀ s, c b * a b z) =
        (fun z ↦ c b₀ * a b₀ z) + (fun z ↦ ∑ b ∈ s, c b * a b z) from
          funext fun _ ↦ Finset.sum_insert hb₀,
      iteratedFDeriv_add_apply hb₀_cd hs_cd, add_apply, Finset.sum_insert hb₀, hsmul,
      ih (fun b hb ↦ ha b (Finset.mem_insert_of_mem hb))]

end PolynomialSplittingHelpers

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

/-- Coordinate projection `orangeProj hO.le` carries `O.space` into `halign.projectedOrange.space`.
-/
theorem orangeProj_mem_projectedOrange_space (halign : IsMedialAligned hO)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ O.space) :
    orangeProj hO.le x ∈ halign.projectedOrange.space := by
  rw [halign.space_projectedOrange]; exact Set.mem_image_of_mem _ hx

/-- Product of a spline `g ∈ C.splineSpace r j` pulled back along `orangeProj` and a polynomial
`P ∈ MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ m` evaluated along `medialProj` belongs to
`O.splineSpace r d` whenever `j + m ≤ d`. -/
theorem mul_eval_mem_splineSpace (halign : IsMedialAligned hO) {r j m d : ℕ} (hdeg : j + m ≤ d)
    {g : halign.projectedOrange.space → ℝ} (hg : g ∈ halign.projectedOrange.splineSpace r j)
    {P : MvPolynomial (Fin (k - i)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ m) :
    (fun x : O.space ↦ g ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
      MvPolynomial.eval (medialProj hO.le x.1).ofLp P) ∈ O.splineSpace r d := by
  obtain ⟨⟨G, hG, hgG⟩, hp⟩ := mem_splineSpace_iff.mp hg
  have hP_poly : (fun y : EuclideanSpace ℝ (Fin (k - i)) ↦ MvPolynomial.eval y.ofLp P) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin (k - i))) m :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨P, hP, fun _ ↦ rfl⟩
  have hP_cd : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin k) ↦ MvPolynomial.eval (medialProj hO.le x).ofLp P) :=
    (Module.contDiff_of_mem_polyFunSubmodule hP_poly).comp (medialProj hO.le).contDiff
  have hG_cd : ContDiffOn ℝ r (fun x ↦ G (orangeProj hO.le x)) O.space :=
    hG.comp ((orangeProj hO.le).contDiff.contDiffOn.of_le le_top)
      fun _ hx ↦ halign.orangeProj_mem_projectedOrange_space hx
  refine mem_splineSpace_iff.mpr ⟨⟨fun x ↦
    G (orangeProj hO.le x) * MvPolynomial.eval (medialProj hO.le x).ofLp P,
    hG_cd.mul (hP_cd.contDiffOn.of_le le_top), fun x ↦ by
      simp [hgG ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩]⟩,
    fun σ hσ ↦ ?_⟩
  obtain ⟨q, hq_mem, hgq⟩ := hp (projFace hO.le σ) (halign.projFace_mem_projectedOrange_facets hσ)
  refine ⟨fun z ↦ q (orangeProj hO.le z) * MvPolynomial.eval (medialProj hO.le z).ofLp P,
    mul_eval_mem_polyFunSubmodule hO.le hdeg hq_mem hP, fun x hx ↦ ?_⟩
  rw [hgq ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩
    (convexHull_projFace hO.le σ ▸ Set.mem_image_of_mem _ hx)]

private noncomputable def splineMulEvalBilinear (halign : IsMedialAligned hO) (r : ℕ) :
    halign.projectedOrange.totalSplineSpace r →ₗ[ℝ]
      MvPolynomial (Fin (k - i)) ℝ →ₗ[ℝ] O.totalSplineSpace r where
  toFun g :=
    { toFun := fun P ↦ ⟨fun x ↦
          g.1 ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
            MvPolynomial.eval (medialProj hO.le x.1).ofLp P, by
        obtain ⟨j, hj⟩ := halign.projectedOrange.mem_totalSplineSpace_iff.mp g.2
        exact O.le_totalSplineSpace r (j + P.totalDegree) (halign.mul_eval_mem_splineSpace le_rfl
          hj ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
        simp [Algebra.smul_def, mul_left_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp [add_mul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ by simp [mul_assoc]

/-- The natural `ℝ`-linear evaluation map
`S^r(C) ⊗[ℝ] ℝ[x_{i+1}, …, x_k] →ₗ[ℝ] S^r(O)` sending `g ⊗ₜ P` to
`x ↦ g(orangeProj x) * P(medialProj x)`. -/
noncomputable def splineTensorToTotalLM (halign : IsMedialAligned hO) (r : ℕ) :
    halign.projectedOrange.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ →ₗ[ℝ]
      O.totalSplineSpace r :=
  TensorProduct.lift (halign.splineMulEvalBilinear r)

theorem splineTensorToTotalLM_tmul_apply_def (halign : IsMedialAligned hO) (r : ℕ)
    (g : halign.projectedOrange.totalSplineSpace r) (P : MvPolynomial (Fin (k - i)) ℝ)
    (x : O.space) :
    (halign.splineTensorToTotalLM r (g ⊗ₜ[ℝ] P)).1 x =
      g.1 ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
        MvPolynomial.eval (medialProj hO.le x.1).ofLp P := by rfl

@[simp, grind =]
theorem splineTensorToTotalLM_tmul_apply (halign : IsMedialAligned hO) (r : ℕ)
    (g : halign.projectedOrange.totalSplineSpace r) (P : MvPolynomial (Fin (k - i)) ℝ)
    (x : O.space) :
    (halign.splineTensorToTotalLM r (g ⊗ₜ[ℝ] P)).1 x =
      g.1 ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
        MvPolynomial.eval (medialProj hO.le x.1).ofLp P := by rfl

private theorem splineTensorToTotalLM_apply_eq_finsuppSum (halign : IsMedialAligned hO) (r : ℕ)
    (z : halign.projectedOrange.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ)
    (x : O.space) :
    (halign.splineTensorToTotalLM r z).1 x =
      (Submodule.tensorMvPolynomialRepr (Fin (k - i)) ℝ
        (halign.projectedOrange.totalSplineSpace r) z).sum fun β g ↦
          g.1 ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
            MvPolynomial.eval (medialProj hO.le x.1).ofLp (MvPolynomial.monomial β (1 : ℝ)) := by
  classical
  let repr := Submodule.tensorMvPolynomialRepr (Fin (k - i)) ℝ
    (halign.projectedOrange.totalSplineSpace r)
  have hz : z = (repr z).sum fun β g ↦ g ⊗ₜ[ℝ] MvPolynomial.monomial β (1 : ℝ) := by
    conv_lhs => rw [← repr.symm_apply_apply z, ← Finsupp.sum_single (repr z), map_finsuppSum]
    exact Finsupp.sum_congr fun β _ ↦ Submodule.tensorMvPolynomialRepr_symm_single β _
  conv_lhs => rw [hz, map_finsuppSum]
  rw [Finsupp.sum, Finsupp.sum, submodule_sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The evaluation map `splineTensorToTotalLM` is injective on
`S^r(C) ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ`. -/
theorem splineTensorToTotalLM_injective (halign : IsMedialAligned hO) (r : ℕ) :
    Function.Injective (halign.splineTensorToTotalLM r) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
  let repr := Submodule.tensorMvPolynomialRepr (Fin (k - i)) ℝ
    (halign.projectedOrange.totalSplineSpace r)
  suffices hsupp : (repr z).support = ∅ from
    repr.injective (by rw [Finsupp.support_eq_empty.mp hsupp, map_zero])
  rw [Finset.eq_empty_iff_forall_notMem]; intro β₀ hβ₀
  obtain ⟨d₀, hd₀⟩ := halign.projectedOrange.mem_totalSplineSpace_iff.mp ((repr z) β₀).2
  let g₀ : halign.projectedOrange.splineSpace r d₀ := ⟨((repr z) β₀).1, hd₀⟩
  have hdim_i : Module.finrank ℝ (EuclideanSpace ℝ (Fin i)) = i := by simp
  have hdim_k : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp
  have hg₀_zero : g₀ = 0 := by
    apply halign.projectedOrange.facetPolyLM_injective halign.isPure_projectedOrange hdim_i r d₀
    ext ω x'; simp only [facetPolyLM_apply, facetPoly_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
    let σ := halign.facetsEquiv.symm ω
    obtain ⟨z₀, hz₀⟩ := O.interior_convexHull_facet_nonempty hO.isPure hdim_k σ.2
    let W := (orangeSplitEquiv hO.le).symm ⁻¹' interior (convexHull ℝ (σ.1 : Set _))
    have hW_open : IsOpen W := isOpen_interior.preimage (orangeSplitEquiv hO.le).symm.continuous
    have hz₀_W : (orangeProj hO.le z₀, medialProj hO.le z₀) ∈ W := by
      change (orangeSplitEquiv hO.le).symm (orangeProj hO.le z₀, medialProj hO.le z₀) ∈
        interior (convexHull ℝ (σ.1 : Set _))
      rwa [← orangeSplitEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
    obtain ⟨U, V, hU, hV, hx₀U, hy₀V, hUV⟩ :=
      isOpen_prod_iff.mp hW_open (orangeProj hO.le z₀) (medialProj hO.le z₀) hz₀_W
    have hg₀_U : ∀ x ∈ U,
        (halign.projectedOrange.facetPoly halign.isPure_projectedOrange hdim_i g₀ ω).1 x = 0 := by
      intro x hxU
      have hx_conv : x ∈ convexHull ℝ (ω.1 : Set _) := by
        rw [← halign.projFace_facetsEquiv_symm ω, convexHull_projFace]
        exact ⟨_, interior_subset (hUV (Set.mk_mem_prod hxU hy₀V)),
          orangeProj_orangeSplitEquiv_symm hO.le _⟩
      have hx_space := halign.projectedOrange.convexHull_subset_space ω.2.1 hx_conv
      rw [halign.projectedOrange.facetPoly_apply_of_mem_convexHull
        halign.isPure_projectedOrange hdim_i g₀ ω ⟨x, hx_space⟩ hx_conv]
      have hvanish : ∀ y ∈ V, ∑ β ∈ (repr z).support,
          ((repr z) β).1 ⟨x, hx_space⟩ *
            MvPolynomial.eval y.ofLp (MvPolynomial.monomial β (1 : ℝ)) = 0 := fun y hyV ↦ by
        let pt := (orangeSplitEquiv hO.le).symm (x, y)
        have hpt_space :=
          O.convexHull_subset_space σ.2.1 (interior_subset (hUV (Set.mk_mem_prod hxU hyV)))
        have heval := halign.splineTensorToTotalLM_apply_eq_finsuppSum r z ⟨pt, hpt_space⟩
        rw [hz] at heval; simpa [Finsupp.sum, pt, repr] using heval.symm
      exact eq_zero_of_sum_monomial_eval_eq_zero_on_open hV ⟨_, hy₀V⟩ hvanish β₀ hβ₀
    exact congrFun (Module.eq_zero_of_mem_polyFunSubmodule_of_eqOn_open hU ⟨_, hx₀U⟩
      (halign.projectedOrange.facetPoly halign.isPure_projectedOrange hdim_i g₀ ω).2 hg₀_U) x'
  have hval : ((repr z) β₀).1 = 0 := congrArg Subtype.val hg₀_zero
  exact (Finsupp.mem_support_iff.mp hβ₀) (Subtype.ext hval)

/-- `splineTensorToTotalLM` carries the degree-`d` tensor filtration step into
`totalSplineFiltration O r d`. -/
theorem map_tensorFiltration_le_totalSplineFiltration (halign : IsMedialAligned hO) (r d : ℕ) :
    Submodule.map (halign.splineTensorToTotalLM r)
        (TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
          (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) ≤
      totalSplineFiltration O r d := by
  rw [Submodule.map_le_iff_le_comap, TauCeti.tensorFiltration_le_iff]
  intro j m hjm g hg P hP
  exact mem_totalSplineFiltration_iff.mpr
    (halign.mul_eval_mem_splineSpace hjm (mem_totalSplineFiltration_iff.mp hg) hP)

private theorem totalSplineFiltration_le_map_tensorFiltration (halign : IsMedialAligned hO)
    (r d : ℕ) :
    totalSplineFiltration O r d ≤
      Submodule.map (halign.splineTensorToTotalLM r)
        (TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
          (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) := by
  classical
  let C := halign.projectedOrange
  have hdim_i : Module.finrank ℝ (EuclideanSpace ℝ (Fin i)) = i := by simp
  have hdim_k : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp
  rintro f_tot hf_tot
  let f : O.splineSpace r d := ⟨f_tot.1, mem_totalSplineFiltration_iff.mp hf_tot⟩
  choose P hP_deg hP_eval using fun σ : O.facets ↦
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv (splitCoordLinearEquiv hO.le)).mp
      (O.facetPoly hO.isPure hdim_k f σ).2
  let B := boundedMonomials (k - i) d
  let a : O.facets → ∀ β : Fin (k - i) →₀ ℕ,
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin i)) (d - β.sum fun _ e ↦ e) :=
    fun σ β ↦ ⟨fun x ↦ MvPolynomial.eval x.ofLp (slicePoly (P σ) β),
      Module.mem_polyFunSubmodule_euclidean_iff.mpr
        ⟨slicePoly (P σ) β, slicePoly_mem_restrictTotalDegree (hP_deg σ) β, fun _ ↦ rfl⟩⟩
  have hp_decomp : ∀ (σ : O.facets) (x : EuclideanSpace ℝ (Fin i))
      (y : EuclideanSpace ℝ (Fin (k - i))),
      (O.facetPoly hO.isPure hdim_k f σ).1 ((orangeSplitEquiv hO.le).symm (x, y)) =
        ∑ β ∈ B, (a σ β).1 x * MvPolynomial.eval y.ofLp (MvPolynomial.monomial β (1 : ℝ)) := by
    intro σ x y
    have hsplit : splitCoordLinearEquiv hO.le ((orangeSplitEquiv hO.le).symm (x, y)) =
        Sum.elim x.ofLp y.ofLp := by
      change Sum.elim (orangeProj hO.le ((orangeSplitEquiv hO.le).symm (x, y))).ofLp
        (medialProj hO.le ((orangeSplitEquiv hO.le).symm (x, y))).ofLp = Sum.elim x.ofLp y.ofLp
      rw [orangeProj_orangeSplitEquiv_symm, medialProj_orangeSplitEquiv_symm]
    rw [hP_eval σ, hsplit, eval_eq_sum_slicePoly (hP_deg σ)]
  let L₀ : EuclideanSpace ℝ (Fin i) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (orangeSplitEquiv hO.le).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin (k - i))))
  have h_jet : ∀ β ∈ B, (fun ω : C.facets ↦ a (halign.facetsEquiv.symm ω) β) ∈
      LinearMap.range (C.facetPolyLM halign.isPure_projectedOrange hdim_i r
        (d - β.sum fun _ e ↦ e)) := by
    intro β₀ hβ₀
    rw [C.mem_range_facetPolyLM_iff halign.isOrange_projectedOrange.faces_finite
      halign.isPure_projectedOrange hdim_i r (d - β₀.sum fun _ e ↦ e)]
    intro ω₁ ω₂ x₀ hx₀ m hm
    let σ₁ := halign.facetsEquiv.symm ω₁; let σ₂ := halign.facetsEquiv.symm ω₂
    have hx₀_img : x₀ ∈ (orangeProj hO.le '' convexHull ℝ (σ₁.1 : Set _)) ∩
        (orangeProj hO.le '' convexHull ℝ (σ₂.1 : Set _)) := by
      rwa [← convexHull_projFace, ← convexHull_projFace, halign.projFace_facetsEquiv_symm ω₁,
        halign.projFace_facetsEquiv_symm ω₂]
    rw [halign.image_orangeProj_convexHull_inter_of_medialSimplex_subset σ₁.2.1 σ₂.2.1
      (halign.medialSimplex_subset_facetsEquiv_symm ω₁)
      (halign.medialSimplex_subset_facetsEquiv_symm ω₂)] at hx₀_img
    obtain ⟨w, hw_inter, hw_proj⟩ := hx₀_img
    have hw₁ := convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left) hw_inter
    have hw₂ := convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) hw_inter
    ext u
    have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        iteratedFDeriv ℝ m (a σ₁ β₀).1 ((1 - t) • x₀) u =
          iteratedFDeriv ℝ m (a σ₂ β₀).1 ((1 - t) • x₀) u := fun t ht ↦ by
      let x' := (1 - t) • x₀
      let U_med := interior (convexHull ℝ (medialProj hO.le '' (hO.medialSimplex : Set _)))
      let dil : EuclideanSpace ℝ (Fin (k - i)) ≃ₜ EuclideanSpace ℝ (Fin (k - i)) :=
        (Homeomorph.smulOfNeZero t ht.1.ne').trans
          (Homeomorph.addLeft ((1 - t) • medialProj hO.le w))
      let V_t := dil '' U_med
      have hderiv_decomp : ∀ (σ : O.facets) (y' : EuclideanSpace ℝ (Fin (k - i))),
          ((iteratedFDeriv ℝ m (O.facetPoly hO.isPure hdim_k f σ).1
            ((orangeSplitEquiv hO.le).symm (x', y'))).compContinuousLinearMap fun _ ↦ L₀) u =
            ∑ β ∈ B, iteratedFDeriv ℝ m (a σ β).1 x' u *
              MvPolynomial.eval y'.ofLp (MvPolynomial.monomial β (1 : ℝ)) := fun σ y' ↦ by
        let c_y' := (orangeSplitEquiv hO.le).symm (0, y')
        have hpt_add : ∀ x, L₀ x + c_y' = (orangeSplitEquiv hO.le).symm (x, y') := fun x ↦ by
          change (orangeSplitEquiv hO.le).symm (x, 0) + (orangeSplitEquiv hO.le).symm (0, y') = _
          rw [← map_add]; simp
        have hshift_cd : ContDiff ℝ (⊤ : WithTop ℕ∞)
            (fun z ↦ (O.facetPoly hO.isPure hdim_k f σ).1 (z + c_y')) :=
          (Module.contDiff_of_mem_polyFunSubmodule (O.facetPoly hO.isPure hdim_k f σ).2).comp
            (contDiff_id.add contDiff_const)
        have hlhs : iteratedFDeriv ℝ m
            (fun x ↦ (O.facetPoly hO.isPure hdim_k f σ).1 ((orangeSplitEquiv hO.le).symm (x, y')))
            x' u = ((iteratedFDeriv ℝ m (O.facetPoly hO.isPure hdim_k f σ).1
              ((orangeSplitEquiv hO.le).symm (x', y'))).compContinuousLinearMap fun _ ↦ L₀) u := by
          rw [show (fun x ↦ (O.facetPoly hO.isPure hdim_k f σ).1
              ((orangeSplitEquiv hO.le).symm (x, y'))) =
              (fun z ↦ (O.facetPoly hO.isPure hdim_k f σ).1 (z + c_y')) ∘ L₀ from
                funext fun x ↦ by rw [Function.comp_apply, hpt_add x],
            L₀.iteratedFDeriv_comp_right hshift_cd x' (le_top : (m : WithTop ℕ∞) ≤ ⊤),
            iteratedFDeriv_comp_add_right m c_y' (L₀ x'), hpt_add x']
        rw [← hlhs, funext (fun x ↦ hp_decomp σ x y'),
          show (fun z ↦ ∑ β ∈ B, (a σ β).1 z *
              MvPolynomial.eval y'.ofLp (MvPolynomial.monomial β (1 : ℝ))) =
            fun z ↦ ∑ β ∈ B, MvPolynomial.eval y'.ofLp (MvPolynomial.monomial β (1 : ℝ)) *
              (a σ β).1 z from funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
          iteratedFDeriv_finset_sum_const_mul B _ (fun β ↦ (a σ β).1)
            (fun β _ ↦ Module.contDiff_of_mem_polyFunSubmodule (a σ β).2)]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hvanish : ∀ y' ∈ V_t, ∑ β ∈ B,
          (iteratedFDeriv ℝ m (a σ₁ β).1 x' u - iteratedFDeriv ℝ m (a σ₂ β).1 x' u) *
            MvPolynomial.eval y'.ofLp (MvPolynomial.monomial β (1 : ℝ)) = 0 := by
        rintro _ ⟨y, hy_int, rfl⟩
        obtain ⟨z, hz_conv, rfl⟩ :
            y ∈ medialProj hO.le '' convexHull ℝ (hO.medialSimplex : Set _) :=
          ((medialProj hO.le).toLinearMap.image_convexHull _).symm ▸ interior_subset hy_int
        have hz_proj : orangeProj hO.le z = 0 := by
          have hz_im := Set.mem_image_of_mem (orangeProj hO.le) hz_conv
          rwa [halign.image_orangeProj_convexHull_of_subset_medialSimplex
            hO.medialSimplex_nonempty Finset.Subset.rfl, Set.mem_singleton_iff] at hz_im
        let pt := (1 - t) • w + t • z
        have hpt_eq : (orangeSplitEquiv hO.le).symm (x', dil (medialProj hO.le z)) = pt := by
          have h1 : orangeProj hO.le pt = x' := by
            simp [pt, x', map_add, map_smul, hw_proj, hz_proj]
          have h2 : medialProj hO.le pt = dil (medialProj hO.le z) := by
            simp [pt, dil, map_add, map_smul, add_comm]
          rw [← h1, ← h2, ← orangeSplitEquiv_apply]
          exact (orangeSplitEquiv hO.le).symm_apply_apply pt
        have hpt_inter : pt ∈ convexHull ℝ (σ₁.1 : Set _) ∩ convexHull ℝ (σ₂.1 : Set _) :=
          ⟨convex_convexHull ℝ _ hw₁
              (convexHull_mono (halign.medialSimplex_subset_facetsEquiv_symm ω₁) hz_conv)
              (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t),
            convex_convexHull ℝ _ hw₂
              (convexHull_mono (halign.medialSimplex_subset_facetsEquiv_symm ω₂) hz_conv)
              (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)⟩
        have heq_sums : ∑ β ∈ B, iteratedFDeriv ℝ m (a σ₁ β).1 x' u *
            MvPolynomial.eval (dil (medialProj hO.le z)).ofLp (MvPolynomial.monomial β (1 : ℝ)) =
          ∑ β ∈ B, iteratedFDeriv ℝ m (a σ₂ β).1 x' u *
            MvPolynomial.eval (dil (medialProj hO.le z)).ofLp
              (MvPolynomial.monomial β (1 : ℝ)) := by
          rw [← hderiv_decomp σ₁, ← hderiv_decomp σ₂, hpt_eq,
            O.iteratedFDeriv_facetPoly_eq hO.isPure hdim_k f σ₁ σ₂ hpt_inter hm]
        simpa [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr heq_sums
      exact sub_eq_zero.mp (eq_zero_of_sum_monomial_eval_eq_zero_on_open
        (dil.isOpenMap U_med isOpen_interior)
        (halign.interior_convexHull_image_medialProj_medialSimplex_nonempty.image dil)
        hvanish β₀ hβ₀)
    have hcont : ∀ σ : O.facets, Continuous
        (fun t : ℝ ↦ iteratedFDeriv ℝ m (a σ β₀).1 ((1 - t) • x₀) u) := fun σ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin i))
        ℝ u).continuous.comp
        (((Module.contDiff_of_mem_polyFunSubmodule (a σ β₀).2).continuous_iteratedFDeriv
          (le_top : (m : WithTop ℕ∞) ≤ ⊤)).comp
            ((continuous_const.sub continuous_id).smul continuous_const))
    have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one' ℝ)]; exact Set.left_mem_Icc.mpr zero_le_one
    simpa using Set.EqOn.closure hIoo (hcont σ₁) (hcont σ₂) h0_mem
  choose g hg_facet using fun β : B ↦ h_jet β.1 β.2
  let gTot : B → C.totalSplineSpace r := fun β ↦
    ⟨(g β).1, C.le_totalSplineSpace r (d - β.1.sum fun _ e ↦ e) (g β).2⟩
  let z : C.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ :=
    ∑ β : B, gTot β ⊗ₜ[ℝ] MvPolynomial.monomial β.1 (1 : ℝ)
  refine ⟨z, Submodule.sum_mem _ fun β _ ↦ ?_, ?_⟩
  · have hβ_le := mem_boundedMonomials_iff.mp β.2
    have hmon_mem : MvPolynomial.monomial β.1 (1 : ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ (β.1.sum fun _ e ↦ e) :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        ((MvPolynomial.totalDegree_monomial_le β.1 (1 : ℝ)).trans le_rfl)
    exact TauCeti.tmul_mem_tensorFiltration (by omega)
      (mem_totalSplineFiltration_iff.mpr (g β).2) hmon_mem
  · apply Subtype.ext; ext pt
    obtain ⟨σ_set, hσ_mem, hpt_σ⟩ :=
      Set.mem_iUnion₂.mp ((O.space_eq_biUnion_facets hO.isPure).subset pt.2)
    let σ : O.facets := ⟨σ_set, hσ_mem⟩; let ω : C.facets := halign.facetsEquiv σ
    have hproj_conv : orangeProj hO.le pt.1 ∈ convexHull ℝ (ω.1 : Set _) := by
      rw [halign.coe_facetsEquiv_apply σ, convexHull_projFace]; exact Set.mem_image_of_mem _ hpt_σ
    have hpt_split : (orangeSplitEquiv hO.le).symm (orangeProj hO.le pt.1, medialProj hO.le pt.1) =
        pt.1 := by rw [← orangeSplitEquiv_apply]; exact (orangeSplitEquiv hO.le).symm_apply_apply _
    change (halign.splineTensorToTotalLM r z).1 pt = f.1 pt
    rw [show halign.splineTensorToTotalLM r z =
        ∑ β ∈ B.attach, halign.splineTensorToTotalLM r
          (gTot β ⊗ₜ[ℝ] MvPolynomial.monomial β.1 (1 : ℝ)) by simp [z, Finset.univ_eq_attach],
      submodule_sum_apply, ← O.facetPoly_apply_of_mem_convexHull hO.isPure hdim_k f σ pt hpt_σ,
      ← hpt_split, hp_decomp σ (orangeProj hO.le pt.1) (medialProj hO.le pt.1),
      ← Finset.sum_attach B]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [splineTensorToTotalLM_tmul_apply]; congr 1
    have hgf := congrFun (hg_facet β) ω
    rw [facetPolyLM_apply, halign.facetsEquiv.symm_apply_apply σ] at hgf
    have heval := C.facetPoly_apply_of_mem_convexHull halign.isPure_projectedOrange hdim_i (g β) ω
      ⟨orangeProj hO.le pt.1, halign.orangeProj_mem_projectedOrange_space pt.2⟩ hproj_conv
    rw [hgf] at heval; exact heval.symm

/-- For every degree `d`, `splineTensorToTotalLM` maps the degree-`d` filtered tensor product step
onto `totalSplineFiltration O r d`. -/
theorem map_tensorFiltration_eq_totalSplineFiltration (halign : IsMedialAligned hO) (r d : ℕ) :
    Submodule.map (halign.splineTensorToTotalLM r)
        (TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
          (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) =
      totalSplineFiltration O r d :=
  le_antisymm (halign.map_tensorFiltration_le_totalSplineFiltration r d)
    (halign.totalSplineFiltration_le_map_tensorFiltration r d)

/-- The evaluation map `splineTensorToTotalLM` is surjective onto `O.totalSplineSpace r`. -/
theorem splineTensorToTotalLM_surjective (halign : IsMedialAligned hO) (r : ℕ) :
    Function.Surjective (halign.splineTensorToTotalLM r) := fun f ↦ by
  obtain ⟨d, hd⟩ := O.mem_totalSplineSpace_iff.mp f.2
  have hf_mem : f ∈ totalSplineFiltration O r d := mem_totalSplineFiltration_iff.mpr hd
  rw [← halign.map_tensorFiltration_eq_totalSplineFiltration r d] at hf_mem
  obtain ⟨z, -, hzf⟩ := hf_mem; exact ⟨z, hzf⟩

/-- **Filtered Total Spline Space Isomorphism** (Prop. 3.1, ungraded total form): for a
medial-aligned `(k, i)`-orange `O` with projected `(i, i)`-orange `C`,
`S^r(O) ≃ₗ[ℝ] S^r(C) ⊗[ℝ] ℝ[x_{i+1}, …, x_k]`. -/
noncomputable def totalSplineTensorEquiv (halign : IsMedialAligned hO) (r : ℕ) :
    O.totalSplineSpace r ≃ₗ[ℝ]
      halign.projectedOrange.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ :=
  (LinearEquiv.ofBijective (halign.splineTensorToTotalLM r)
    ⟨halign.splineTensorToTotalLM_injective r, halign.splineTensorToTotalLM_surjective r⟩).symm

theorem totalSplineTensorEquiv_symm_def (halign : IsMedialAligned hO) (r : ℕ) :
    (halign.totalSplineTensorEquiv r).symm.toLinearMap = halign.splineTensorToTotalLM r := by
  ext z; rfl

@[simp, grind =]
theorem totalSplineTensorEquiv_symm_tmul_apply (halign : IsMedialAligned hO) (r : ℕ)
    (g : halign.projectedOrange.totalSplineSpace r) (P : MvPolynomial (Fin (k - i)) ℝ)
    (x : O.space) :
    ((halign.totalSplineTensorEquiv r).symm (g ⊗ₜ[ℝ] P)).1 x =
      g.1 ⟨orangeProj hO.le x.1, halign.orangeProj_mem_projectedOrange_space x.2⟩ *
        MvPolynomial.eval (medialProj hO.le x.1).ofLp P := by rfl

/-- Under `totalSplineTensorEquiv`, `totalSplineFiltration O r d` corresponds to the degree-`d`
step of `TauCeti.tensorFiltration` on `totalSplineFiltration C r` and
`MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ`. -/
@[simp]
theorem map_totalSplineFiltration_totalSplineTensorEquiv (halign : IsMedialAligned hO) (r d : ℕ) :
    Submodule.map (halign.totalSplineTensorEquiv r).toLinearMap (totalSplineFiltration O r d) =
      TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
        (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d := by
  apply Submodule.map_injective_of_injective (halign.splineTensorToTotalLM_injective r)
  rw [← Submodule.map_comp, halign.map_tensorFiltration_eq_totalSplineFiltration r d]; ext f
  simp only [Submodule.mem_map, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ ?_,
    fun hf ↦ ⟨f, hf, (halign.totalSplineTensorEquiv r).symm_apply_apply f⟩⟩
  have heq : halign.splineTensorToTotalLM r (halign.totalSplineTensorEquiv r g) = g :=
    (halign.totalSplineTensorEquiv r).symm_apply_apply g
  rwa [← hgf, heq]

/-- **Graded Spline Space Tensor Filtration Isomorphism** (Prop. 3.1, degree-`d` form): for every
`r, d : ℕ`, `S^r_d(O)` is `ℝ`-linearly isomorphic to the degree-`d` step of
`S^r(C) ⊗[ℝ] ℝ[x_{i+1}, …, x_k]`. -/
noncomputable def splineSpaceTensorFiltrationEquiv (halign : IsMedialAligned hO) (r d : ℕ) :
    O.splineSpace r d ≃ₗ[ℝ]
      TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
        (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d :=
  (totalSplineFiltrationEquiv O r d).symm.trans <|
    ((Submodule.equivMapOfInjective (halign.splineTensorToTotalLM r)
      (halign.splineTensorToTotalLM_injective r) _).trans
      (LinearEquiv.ofEq _ _ (halign.map_tensorFiltration_eq_totalSplineFiltration r d))).symm

@[simp, grind =]
theorem coe_splineSpaceTensorFiltrationEquiv_apply (halign : IsMedialAligned hO) (r d : ℕ)
    (f : O.splineSpace r d) :
    ((halign.splineSpaceTensorFiltrationEquiv r d f :
      TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
        (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) :
      halign.projectedOrange.totalSplineSpace r ⊗[ℝ] MvPolynomial (Fin (k - i)) ℝ) =
      halign.totalSplineTensorEquiv r ⟨f.1, O.le_totalSplineSpace r d f.2⟩ := by
  apply halign.splineTensorToTotalLM_injective r
  let e := (Submodule.equivMapOfInjective (halign.splineTensorToTotalLM r)
    (halign.splineTensorToTotalLM_injective r)
    (TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
      (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d)).trans
    (LinearEquiv.ofEq _ _ (halign.map_tensorFiltration_eq_totalSplineFiltration r d))
  have h1 : halign.splineTensorToTotalLM r (e.symm ((totalSplineFiltrationEquiv O r d).symm f)).1 =
      ((totalSplineFiltrationEquiv O r d).symm f).1 :=
    congrArg Subtype.val (e.apply_symm_apply ((totalSplineFiltrationEquiv O r d).symm f))
  have h2 : ((totalSplineFiltrationEquiv O r d).symm f).1 = ⟨f.1, O.le_totalSplineSpace r d f.2⟩ :=
    Subtype.ext (coe_totalSplineFiltrationEquiv_symm_apply O r d f)
  exact (h1.trans h2).trans ((halign.totalSplineTensorEquiv r).symm_apply_apply _).symm

@[simp, grind =]
theorem coe_splineSpaceTensorFiltrationEquiv_symm_apply (halign : IsMedialAligned hO) (r d : ℕ)
    (z : TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
      (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) :
    (halign.splineSpaceTensorFiltrationEquiv r d).symm z =
      totalSplineFiltrationEquiv O r d ⟨halign.splineTensorToTotalLM r z.1,
        halign.map_tensorFiltration_le_totalSplineFiltration r d ⟨z.1, z.2, rfl⟩⟩ := by
  apply (halign.splineSpaceTensorFiltrationEquiv r d).injective; apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, coe_splineSpaceTensorFiltrationEquiv_apply]
  exact ((halign.totalSplineTensorEquiv r).apply_symm_apply z.1).symm

/-! ### 3. Invariance Across Oranges Sharing a Medial Subspace and Projection (Cor. 3.2) -/

/-- Two medial-aligned `(k, i)`-oranges `O, O'` with identical projected orange have `ℝ`-linearly
isomorphic graded spline spaces `S^r_d(O) ≃ₗ[ℝ] S^r_d(O')` for every `r, d : ℕ`. -/
noncomputable def splineSpaceEquivOfProjectedOrangeEq
    {O' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO' : IsOrange O' k i}
    (halign : IsMedialAligned hO) (halign' : IsMedialAligned hO')
    (hproj : halign.projectedOrange = halign'.projectedOrange) (r d : ℕ) :
    O.splineSpace r d ≃ₗ[ℝ] O'.splineSpace r d := by
  have hEq : ∀ C : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin i)),
      halign.projectedOrange = C →
      (TauCeti.tensorFiltration (totalSplineFiltration halign.projectedOrange r)
        (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d ≃ₗ[ℝ]
      TauCeti.tensorFiltration (totalSplineFiltration C r)
        (MvPolynomial.restrictTotalDegree (Fin (k - i)) ℝ) d) := by
    rintro _ rfl; exact LinearEquiv.refl ℝ _
  exact (halign.splineSpaceTensorFiltrationEquiv r d).trans
    ((hEq halign'.projectedOrange hproj).trans (halign'.splineSpaceTensorFiltrationEquiv r d).symm)

/-- Two medial-aligned `(k, i)`-oranges `O, O'` with identical projected orange have equal spline
space dimensions `dim S^r_d(O) = dim S^r_d(O')` for every `r, d : ℕ`. -/
theorem finrank_splineSpace_eq_of_projectedOrange_eq
    {O' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO' : IsOrange O' k i}
    (halign : IsMedialAligned hO) (halign' : IsMedialAligned hO')
    (hproj : halign.projectedOrange = halign'.projectedOrange) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) = Module.finrank ℝ (O'.splineSpace r d) :=
  (halign.splineSpaceEquivOfProjectedOrangeEq halign' hproj r d).finrank_eq

end IsMedialAligned

section SameMedialSubspace

private theorem exists_linearEquiv_orangeProj_comp_eq {k i : ℕ} (hik : i ≤ k)
    {π : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin i)} (hπ : Function.Surjective π) :
    ∃ L : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ x : EuclideanSpace ℝ (Fin k), orangeProj hik (L x) = π x := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hs_app : ∀ u, π (s u) = u := fun u ↦ LinearMap.congr_fun hs u
  have hdim_ker : Module.finrank ℝ (LinearMap.ker π) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (k - i))) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ, finrank_top] at hrn
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hrn ⊢; omega
  let eK := LinearEquiv.ofFinrankEq _ _ hdim_ker
  let pK : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] LinearMap.ker π :=
    (LinearMap.id - s.comp π).codRestrict (LinearMap.ker π) fun x ↦ by
      simp [LinearMap.mem_ker, hs_app (π x)]
  let splitπ : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin i) × EuclideanSpace ℝ (Fin (k - i)) :=
    { toFun := fun x ↦ (π x, eK (pK x))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul]
      invFun := fun p ↦ s p.1 + (eK.symm p.2).1
      left_inv := fun x ↦ by
        simp only [LinearEquiv.symm_apply_apply]; change s (π x) + (x - s (π x)) = x; abel
      right_inv := fun p ↦ Prod.ext
        (by dsimp only; rw [map_add, hs_app p.1, LinearMap.mem_ker.mp (eK.symm p.2).2, add_zero])
        (by
          dsimp only
          have hpK : pK (s p.1 + (eK.symm p.2).1) = eK.symm p.2 := Subtype.ext <| by
            change (s p.1 + (eK.symm p.2).1) - s (π (s p.1 + (eK.symm p.2).1)) = (eK.symm p.2).1
            rw [map_add, hs_app p.1, LinearMap.mem_ker.mp (eK.symm p.2).2, add_zero]; abel
          rw [hpK, eK.apply_symm_apply]) }
  exact ⟨splitπ.trans (orangeSplitEquiv hik).symm.toLinearEquiv,
    fun x ↦ orangeProj_orangeSplitEquiv_symm hik (splitπ x)⟩

/-- **Coordinate-Free Invariance of Orange Spline Spaces** (Cor. 3.2): if two `(k, i)`-oranges
`O, O'` in `EuclideanSpace ℝ (Fin k)` have medial simplices lying in the same `(k - i)`-dimensional
subspace `ker π` of a surjective linear projection `π : ℝ^k →ₗ[ℝ] ℝ^i` and have equal projected
face families under `π`, then `O.splineSpace r d ≃ₗ[ℝ] O'.splineSpace r d` for all `r, d : ℕ`. -/
noncomputable def splineSpaceEquivOfSameMedialSubspace {k i : ℕ}
    {O O' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    (hO : IsOrange O k i) (hO' : IsOrange O' k i)
    {π : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin i)} (hπ : Function.Surjective π)
    (hτ : (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) ⊆ LinearMap.ker π)
    (hτ' : (hO'.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) ⊆ LinearMap.ker π)
    (hproj : (fun σ : Finset (EuclideanSpace ℝ (Fin k)) ↦ π '' (σ : Set _)) '' O.faces =
      (fun σ : Finset (EuclideanSpace ℝ (Fin k)) ↦ π '' (σ : Set _)) '' O'.faces)
    (r d : ℕ) : O.splineSpace r d ≃ₗ[ℝ] O'.splineSpace r d := by
  have hex := exists_linearEquiv_orangeProj_comp_eq hO.le hπ
  let L := Classical.choose hex
  have hL : ∀ x, orangeProj hO.le (L x) = π x := Classical.choose_spec hex
  let Φ : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k) := L.toAffineEquiv
  have hO₁ := hO.map_affineEquiv Φ; have hO'₁ := hO'.map_affineEquiv Φ
  have halign₁ : IsMedialAligned hO₁ := isMedialAligned_iff.mpr fun w hw ↦ by
    have hw' : w ∈ (hO₁.medialSimplex : Set _) := hw
    rw [hO.coe_medialSimplex_map_affineEquiv Φ] at hw'; obtain ⟨z, hz, rfl⟩ := hw'
    exact (hL z).trans (LinearMap.mem_ker.mp (hτ hz))
  have halign'₁ : IsMedialAligned hO'₁ := isMedialAligned_iff.mpr fun w hw ↦ by
    have hw' : w ∈ (hO'₁.medialSimplex : Set _) := hw
    rw [hO'.coe_medialSimplex_map_affineEquiv Φ] at hw'; obtain ⟨z, hz, rfl⟩ := hw'
    exact (hL z).trans (LinearMap.mem_ker.mp (hτ' hz))
  have hfaces_img : ∀ Δ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k)),
      ((↑) : Finset (EuclideanSpace ℝ (Fin i)) → Set (EuclideanSpace ℝ (Fin i))) ''
        (projFace hO.le '' (Δ.map Φ Φ.injective.injOn
          (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).faces) =
      (fun σ : Finset (EuclideanSpace ℝ (Fin k)) ↦ π '' (σ : Set _)) '' Δ.faces := fun Δ ↦ by
    ext S; simp only [Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨τ, hτ_map, rfl⟩, rfl⟩
      obtain ⟨σ, hσ, hΦσ⟩ := mem_map_faces.mp hτ_map
      refine ⟨σ, hσ, ?_⟩
      rw [coe_projFace, ← hΦσ, ← Set.image_comp]
      exact congrArg (· '' (σ : Set _)) (funext hL).symm
    · rintro ⟨σ, hσ, rfl⟩; classical
      refine ⟨projFace hO.le (σ.image Φ), ⟨σ.image Φ, image_mem_map_faces hσ, rfl⟩, ?_⟩
      rw [coe_projFace, Finset.coe_image, ← Set.image_comp]
      exact congrArg (· '' (σ : Set _)) (funext hL)
  have hproj₁ : halign₁.projectedOrange = halign'₁.projectedOrange := by
    ext ω
    have heq : ((↑) : Finset (EuclideanSpace ℝ (Fin i)) → Set (EuclideanSpace ℝ (Fin i))) ''
          halign₁.projectedOrange.faces =
        ((↑) : Finset (EuclideanSpace ℝ (Fin i)) → Set (EuclideanSpace ℝ (Fin i))) ''
          halign'₁.projectedOrange.faces := by
      rw [halign₁.faces_projectedOrange_def, halign'₁.faces_projectedOrange_def,
        hfaces_img O, hproj, ← hfaces_img O']
    exact Finset.coe_injective.mem_set_image.symm.trans
      ((Set.ext_iff.mp heq (ω : Set _)).trans Finset.coe_injective.mem_set_image)
  exact (O.splineSpaceAffineEquiv Φ r d).symm.trans <|
    (halign₁.splineSpaceEquivOfProjectedOrangeEq halign'₁ hproj₁ r d).trans
      (O'.splineSpaceAffineEquiv Φ r d)

/-- Coordinate-free dimension equality `dim S^r_d(O) = dim S^r_d(O')` for two `(k, i)`-oranges
sharing the same `(k - i)`-dimensional medial subspace and projected face family (Cor. 3.2). -/
theorem finrank_splineSpace_eq_of_same_medial_subspace {k i : ℕ}
    {O O' : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    (hO : IsOrange O k i) (hO' : IsOrange O' k i)
    {π : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin i)} (hπ : Function.Surjective π)
    (hτ : (hO.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) ⊆ LinearMap.ker π)
    (hτ' : (hO'.medialSimplex : Set (EuclideanSpace ℝ (Fin k))) ⊆ LinearMap.ker π)
    (hproj : (fun σ : Finset (EuclideanSpace ℝ (Fin k)) ↦ π '' (σ : Set _)) '' O.faces =
      (fun σ : Finset (EuclideanSpace ℝ (Fin k)) ↦ π '' (σ : Set _)) '' O'.faces)
    (r d : ℕ) : Module.finrank ℝ (O.splineSpace r d) = Module.finrank ℝ (O'.splineSpace r d) :=
  (splineSpaceEquivOfSameMedialSubspace hO hO' hπ hτ hτ' hproj r d).finrank_eq

end SameMedialSubspace

/-! ### 4. Formal Hilbert Series Identities on Generalized Oranges (Cor. 4.1) -/

namespace IsMedialAligned

variable {k i : ℕ} {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} {hO : IsOrange O k i}

private theorem moduleFinite_totalSplineFiltration_projectedOrange (halign : IsMedialAligned hO)
    (r j : ℕ) : Module.Finite ℝ (totalSplineFiltration halign.projectedOrange r j) :=
  moduleFinite_totalSplineFiltration halign.isOrange_projectedOrange.faces_finite
    halign.isPure_projectedOrange (by simp) r j

/-- **Denominator-Cleared Hilbert Series Identity** (Cor. 4.1): over any commutative ring `R`,
`(1 - X)^(k - i) * Hilb(S^r(O), X) = Hilb(S^r(C), X)` in `PowerSeries R`. -/
theorem one_sub_X_pow_mul_hilbertSeries_splineSpace (R : Type*) [CommRing R]
    (halign : IsMedialAligned hO) (r : ℕ) :
    (1 - PowerSeries.X : PowerSeries R) ^ (k - i) *
        Submodule.filtrationHilbertSeries R (O.splineSpace r) =
      Submodule.filtrationHilbertSeries R (halign.projectedOrange.splineSpace r) := by
  rw [Submodule.filtrationHilbertSeries_congr R (halign.splineSpaceTensorFiltrationEquiv r),
    Submodule.one_sub_X_pow_mul_filtrationHilbertSeries_tensorFiltration R
      (totalSplineFiltration_mono halign.projectedOrange r)
      (halign.moduleFinite_totalSplineFiltration_projectedOrange r) (k - i),
    filtrationHilbertSeries_totalSplineFiltration]

/-- **Formal Hilbert Series Rational Identity** (Cor. 4.1, Eq. (13)): over any coefficient field
`R`, `Hilb(S^r(O), X) = ((1 - X)^(k - i))⁻¹ * Hilb(S^r(C), X)`. -/
theorem hilbertSeries_splineSpace_eq (R : Type*) [Field R] (halign : IsMedialAligned hO) (r : ℕ) :
    Submodule.filtrationHilbertSeries R (O.splineSpace r) =
      ((1 - PowerSeries.X : PowerSeries R) ^ (k - i))⁻¹ *
        Submodule.filtrationHilbertSeries R (halign.projectedOrange.splineSpace r) := by
  rw [Submodule.filtrationHilbertSeries_congr R (halign.splineSpaceTensorFiltrationEquiv r),
    Submodule.filtrationHilbertSeries_tensorFiltration R
      (totalSplineFiltration_mono halign.projectedOrange r)
      (halign.moduleFinite_totalSplineFiltration_projectedOrange r) (k - i),
    filtrationHilbertSeries_totalSplineFiltration]

/-! ### 5. Main Spline Dimension Theorem and Extremal Regimes (Thm. 1.1) -/

/-- **Main Dimension Formula on Generalized Oranges** (Thm. 1.1, unconditional multichoose form for
all `0 ≤ i ≤ k`):
`dim S^r_d(O) = ∑_{j = 0}^d (k - i).multichoose (d - j) * dim S^r_j(C)`. -/
theorem finrank_splineSpace_eq_sum_multichoose (halign : IsMedialAligned hO) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1),
        (k - i).multichoose (d - j) *
          Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  rw [(halign.splineSpaceTensorFiltrationEquiv r d).finrank_eq,
    Submodule.finrank_tensorFiltration_restrictTotalDegree
      (totalSplineFiltration_mono halign.projectedOrange r)
      (halign.moduleFinite_totalSplineFiltration_projectedOrange r) (k - i) d]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg ((k - i).multichoose (d - j) * ·)
      (totalSplineFiltrationEquiv halign.projectedOrange r j).finrank_eq

/-- **Main Dimension Formula on Generalized Oranges** (Thm. 1.1, literal binomial form for `i < k`):
`dim S^r_d(O) = ∑_{j = 0}^d (d + k - i - j - 1).choose (k - i - 1) * dim S^r_j(C)`. -/
theorem finrank_splineSpace_eq_sum_choose (halign : IsMedialAligned hO) (hik : i < k) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) =
      ∑ j ∈ Finset.range (d + 1),
        (d + k - i - j - 1).choose (k - i - 1) *
          Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  rw [(halign.splineSpaceTensorFiltrationEquiv r d).finrank_eq,
    Submodule.finrank_tensorFiltration_restrictTotalDegree_choose
      (totalSplineFiltration_mono halign.projectedOrange r)
      (halign.moduleFinite_totalSplineFiltration_projectedOrange r) (Nat.sub_pos_of_lt hik) d]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : d + (k - i) - j - 1 = d + k - i - j - 1 := by omega
  rw [hidx, (totalSplineFiltrationEquiv halign.projectedOrange r j).finrank_eq]

/-- In the extremal case `i = 0`, every graded spline space `S^r_j(C)` on the projected `(0, 0)`-
orange `C` has dimension `1`. -/
theorem finrank_projectedOrange_splineSpace_of_zero
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    {hO : IsOrange O k 0} (halign : IsMedialAligned hO) (r j : ℕ) :
    Module.finrank ℝ (halign.projectedOrange.splineSpace r j) = 1 := by
  rw [halign.projectedOrange.finrank_splineSpace_of_facets_eq_singleton
    halign.isPure_projectedOrange (by simp)
    halign.isOrange_projectedOrange.facets_eq_singleton_of_zero r j, Nat.choose_zero_right]

/-- In the extremal case `i = k`, the spline dimension formula collapses to the identity
`dim S^r_d(O) = dim S^r_d(C)`. -/
theorem finrank_splineSpace_of_eq {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))}
    {hO : IsOrange O k k} (halign : IsMedialAligned hO) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) =
      Module.finrank ℝ (halign.projectedOrange.splineSpace r d) := by
  rw [halign.finrank_splineSpace_eq_sum_multichoose r d, Nat.sub_self]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      Nat.multichoose 0 (d - j) * Module.finrank ℝ (halign.projectedOrange.splineSpace r j) =
        if j = d then Module.finrank ℝ (halign.projectedOrange.splineSpace r d) else 0 := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h : j = d
    · subst h; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hjd h))
      simp [h, hm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim]

end IsMedialAligned

/-- In the extremal case `i = 0`, any `(k, 0)`-orange `O` in `EuclideanSpace ℝ (Fin k)` consists of
a single `k`-simplex and satisfies `dim S^r_d(O) = (d + k).choose k` unconditionally. -/
theorem IsOrange.finrank_splineSpace_of_zero {k : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k 0) (r d : ℕ) :
    Module.finrank ℝ (O.splineSpace r d) = (d + k).choose k :=
  O.finrank_splineSpace_of_facets_eq_singleton hO.isPure (by simp)
    hO.facets_eq_singleton_of_zero r d

/-- **Coordinate-Free Main Dimension Theorem** (Thm. 1.1, multichoose form): for any `(k, i)`-orange
`O` in `EuclideanSpace ℝ (Fin k)`, there exists an affine coordinate equivalence `Φ` aligning `O` so
that `O.splineSpace r d` has dimension given by the convolution sum over `halign.projectedOrange`
for all `r, d : ℕ`. -/
theorem IsOrange.exists_projected_orange_finrank_splineSpace_eq {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i) :
    ∃ (Φ : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k))
      (hO₁ : IsOrange (O.map Φ Φ.injective.injOn
        (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)) k i)
      (halign : IsMedialAligned hO₁),
      (0 : EuclideanSpace ℝ (Fin k)) ∈ hO₁.medialSimplex ∧
      ∀ r d : ℕ, Module.finrank ℝ (O.splineSpace r d) =
        ∑ j ∈ Finset.range (d + 1),
          (k - i).multichoose (d - j) *
            Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  obtain ⟨Φ, hO₁, halign, h0⟩ := hO.exists_affineEquiv_isMedialAligned
  exact ⟨Φ, hO₁, halign, h0, fun r d ↦
    (O.finrank_splineSpace_map Φ r d).symm.trans
      (halign.finrank_splineSpace_eq_sum_multichoose r d)⟩

/-- **Coordinate-Free Main Dimension Theorem** (Thm. 1.1, binomial form for `i < k`): for any
`(k, i)`-orange `O` in `EuclideanSpace ℝ (Fin k)` with `i < k`, there exists an affine coordinate
equivalence `Φ` aligning `O` so that `dim S^r_d(O)` equals the binomial convolution over
`halign.projectedOrange` for all `r, d : ℕ`. -/
theorem IsOrange.exists_projected_orange_finrank_splineSpace_eq_choose {k i : ℕ}
    {O : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin k))} (hO : IsOrange O k i) (hik : i < k) :
    ∃ (Φ : EuclideanSpace ℝ (Fin k) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin k))
      (hO₁ : IsOrange (O.map Φ Φ.injective.injOn
        (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)) k i)
      (halign : IsMedialAligned hO₁),
      (0 : EuclideanSpace ℝ (Fin k)) ∈ hO₁.medialSimplex ∧
      ∀ r d : ℕ, Module.finrank ℝ (O.splineSpace r d) =
        ∑ j ∈ Finset.range (d + 1),
          (d + k - i - j - 1).choose (k - i - 1) *
            Module.finrank ℝ (halign.projectedOrange.splineSpace r j) := by
  obtain ⟨Φ, hO₁, halign, h0⟩ := hO.exists_affineEquiv_isMedialAligned
  exact ⟨Φ, hO₁, halign, h0, fun r d ↦
    (O.finrank_splineSpace_map Φ r d).symm.trans
      (halign.finrank_splineSpace_eq_sum_choose hik r d)⟩

end Papers.arxiv_2307_09627
