module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2302_05156.GenericityDefs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.Lemmas
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Genericity, Relative Genericity, and Convex Reference Sets

Algebraic, topological, measure-theoretic, and coordinate-free properties of Wonham genericity and
Kirchhoff-Ilchmann relative genericity from Subsection 2.3 of `arXiv:2302.05156v2`.

## Main declarations

* `Papers.arxiv_2302_05156.IsZariskiOpen.dense_of_nonempty`, `IsGeneric.isTopoGeneric`,
  `IsAlgebraicSet.volume_eq_zero_of_ne_univ`, `isAlgebraicSet_iff_exists_ideal`,
  `isGeneric_iff_exists_zariskiOpen_nonempty`, `isRelGeneric_iff_exists_relZariskiOpen`.
* `Papers.arxiv_2302_05156.IsRelGeneric.inter`, `IsRelGeneric.mono`, `IsRelGeneric.isRelDense`,
  `IsRelGeneric.prod_appendEquiv`, `isRelGeneric_iff_of_isRelGeneric_subset`,
  `IsRelGeneric.mono_relOpen`, `isRelGenericComplex_iff_isRelGenericVS`,
  `isRelGeneric_iff_exists_zariskiOpen_of_convex`,
  `isRelGenericVS_iff_exists_zariskiOpenVS_of_convex`.

## Source correspondence

* Subsection 2.3 (`def:gen_topo`, `def:gen`, `lem:Zariski_und_ideale`, `lem:gen_characterisation`,
  `def:rel_gen`, `lem:rel_gen_char`, `prop:properties_rel_gen`, `lem:rel_open_reference_set`,
  `def:complex`, `lem:convex_reference_sets`)

## Formalization Notes

* In Proposition 2.10(g) (`prop:properties_rel_gen` (g) of `arXiv:2302.05156v2`), a proper
  non-empty Euclidean-open `V ⊊ ℝⁿ` is relative generic in itself without being Wonham-generic in
  `ℝⁿ` (`exists_isOpen_nonempty_isRelGeneric_not_isGeneric`). The backward implication holds for
  every Euclidean-open `V` (`IsGeneric.isRelGeneric_of_isOpen`), with sharp equivalences
  `IsRelGeneric S₁ V ↔ IsGeneric (S₁ ∪ Vᶜ)` (Euclidean-open) and `IsRelGeneric S₁ V ↔ IsGeneric S₁`
  (Zariski-open).
-/

public section
namespace Papers.arxiv_2302_05156
open MeasureTheory Set Topology

private lemma biInter_of_univ_inter {α ι : Type*} {P : Set α → Prop} (hu : P Set.univ)
    (hi : ∀ {A B}, P A → P B → P (A ∩ B)) (s : Finset ι) {f : ι → Set α}
    (h : ∀ i ∈ s, P (f i)) : P (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hu
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact hi (h a (Finset.mem_insert_self a s)) (ih fun i hi' ↦ h i (Finset.mem_insert_of_mem hi'))

/-- Every topologically generic subset of a Baire space is dense. -/
theorem IsTopoGeneric.dense {X : Type*} [TopologicalSpace X] [BaireSpace X] {S : Set X}
    (hS : IsTopoGeneric S) : Dense S := by
  rcases isTopoGeneric_iff.mp hS with ⟨O, hO, hsub⟩
  exact (dense_iInter_of_isOpen_nat (fun k ↦ (hO k).1) (fun k ↦ (hO k).2)).mono hsub

section RealCoord
variable {n : ℕ} {S S₁ S₂ V V' V₁ V₂ O O₁ O₂ : Set (Fin n → ℝ)}

/-- The empty set in `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.empty : IsAlgebraicSet (∅ : Set (Fin n → ℝ)) :=
  isAlgebraicSet_iff.mpr ⟨1, fun _ ↦ 1, by ext; simp⟩
/-- The ambient space `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.univ : IsAlgebraicSet (Set.univ : Set (Fin n → ℝ)) :=
  isAlgebraicSet_iff.mpr ⟨0, Fin.elim0, by simp⟩
/-- The intersection of two algebraic sets in `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.inter (h₁ : IsAlgebraicSet V₁) (h₂ : IsAlgebraicSet V₂) :
    IsAlgebraicSet (V₁ ∩ V₂) := by
  rcases isAlgebraicSet_iff.mp h₁ with ⟨k₁, p₁, rfl⟩
  rcases isAlgebraicSet_iff.mp h₂ with ⟨k₂, p₂, rfl⟩
  exact isAlgebraicSet_iff.mpr ⟨k₁ + k₂, Fin.addCases p₁ p₂, by ext; simp [Fin.forall_fin_add]⟩
/-- A finite `Finset`-indexed intersection of algebraic sets in `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.biInter {ι : Type*} (s : Finset ι) {f : ι → Set (Fin n → ℝ)}
    (h : ∀ i ∈ s, IsAlgebraicSet (f i)) : IsAlgebraicSet (⋂ i ∈ s, f i) :=
  biInter_of_univ_inter IsAlgebraicSet.univ (fun h₁ h₂ ↦ h₁.inter h₂) s h
/-- A finite-type indexed intersection of algebraic sets in `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.iInter {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℝ)}
    (h : ∀ i, IsAlgebraicSet (f i)) : IsAlgebraicSet (⋂ i, f i) := by
  cases nonempty_fintype ι; simpa using IsAlgebraicSet.biInter Finset.univ fun i _ ↦ h i
/-- The union of two algebraic sets in `ℝⁿ` is an algebraic set. -/
theorem IsAlgebraicSet.union (h₁ : IsAlgebraicSet V₁) (h₂ : IsAlgebraicSet V₂) :
    IsAlgebraicSet (V₁ ∪ V₂) := by
  rcases isAlgebraicSet_iff.mp h₁ with ⟨k₁, p₁, rfl⟩
  rcases isAlgebraicSet_iff.mp h₂ with ⟨k₂, p₂, rfl⟩
  refine isAlgebraicSet_iff.mpr
    ⟨k₁ * k₂, fun ij ↦ p₁ (finProdFinEquiv.symm ij).1 * p₂ (finProdFinEquiv.symm ij).2, ?_⟩
  ext x; simp only [mem_union, mem_iInter, mem_ofPred_eq, map_mul, mul_eq_zero]
  refine ⟨fun hx ij ↦ hx.imp (fun h ↦ h _) (fun h ↦ h _), fun hx ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hij := hx (finProdFinEquiv (i, j)); simp [hi, hj] at hij
/-- Every algebraic set in `ℝⁿ` is closed in the Euclidean topology. -/
theorem IsAlgebraicSet.isClosed (hV : IsAlgebraicSet V) : IsClosed V := by
  rcases isAlgebraicSet_iff.mp hV with ⟨k, p, rfl⟩
  exact isClosed_iInter fun i ↦ isClosed_eq (MvPolynomial.continuous_eval (p i)) continuous_const
/-- The ambient space `ℝⁿ` is Zariski-open. -/
theorem IsZariskiOpen.univ : IsZariskiOpen (Set.univ : Set (Fin n → ℝ)) := by
  simpa [isZariskiOpen_iff] using (IsAlgebraicSet.empty : IsAlgebraicSet (∅ : Set (Fin n → ℝ)))
/-- Every Zariski-open subset of `ℝⁿ` is open in the Euclidean topology. -/
theorem IsZariskiOpen.isOpen (hO : IsZariskiOpen O) : IsOpen O :=
  isClosed_compl_iff.mp (isZariskiOpen_iff.mp hO).isClosed
/-- The intersection of two Zariski-open subsets of `ℝⁿ` is Zariski-open. -/
theorem IsZariskiOpen.inter (h₁ : IsZariskiOpen O₁) (h₂ : IsZariskiOpen O₂) :
    IsZariskiOpen (O₁ ∩ O₂) := by
  rw [isZariskiOpen_iff, compl_inter]
  exact (isZariskiOpen_iff.mp h₁).union (isZariskiOpen_iff.mp h₂)
/-- A finite `Finset`-indexed intersection of Zariski-open subsets of `ℝⁿ` is Zariski-open. -/
theorem IsZariskiOpen.biInter {ι : Type*} (s : Finset ι) {f : ι → Set (Fin n → ℝ)}
    (h : ∀ i ∈ s, IsZariskiOpen (f i)) : IsZariskiOpen (⋂ i ∈ s, f i) :=
  biInter_of_univ_inter IsZariskiOpen.univ (fun h₁ h₂ ↦ h₁.inter h₂) s h

private noncomputable def lineSegmentPoly (p : MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
private lemma eval_lineSegmentPoly (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Polynomial.eval t (lineSegmentPoly p x y) = MvPolynomial.eval ((1 - t) • x + t • y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineSegmentPoly]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [lineSegmentPoly, map_add, Polynomial.eval_add] at *; rw [ih₁, ih₂]
  | mul_X p₁ i ih =>
    simp only [lineSegmentPoly, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X] at *
    rw [ih]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- If `p(y) ≠ 0`, then `t ↦ p((1 - t) x + t y)` has only finitely many real roots. -/
theorem finite_setOf_eval_lineSegment_eq_zero {p : MvPolynomial (Fin n) ℝ} {y : Fin n → ℝ}
    (hy : MvPolynomial.eval y p ≠ 0) (x : Fin n → ℝ) :
    { t : ℝ | MvPolynomial.eval ((1 - t) • x + t • y) p = 0 }.Finite := by
  have hq : lineSegmentPoly p x y ≠ 0 := fun h0 ↦
    hy (by simpa [h0] using (eval_lineSegmentPoly p x y 1).symm)
  convert Polynomial.finite_setOfPred_isRoot hq using 1
  ext t; simp [Polynomial.IsRoot, eval_lineSegmentPoly]
private lemma subset_closure_inter_of_convex_of_isZariskiOpen
    (hO : IsZariskiOpen O) (hV : Convex ℝ V) (hne : (O ∩ V).Nonempty) : V ⊆ closure (O ∩ V) := by
  rcases hne with ⟨y, hyO, hyV⟩
  rcases isAlgebraicSet_iff.mp (isZariskiOpen_iff.mp hO) with ⟨k, p, hOc⟩
  have hyOc : y ∉ Oᶜ := not_not.mpr hyO
  rw [hOc, mem_iInter] at hyOc; push Not at hyOc; rcases hyOc with ⟨i, hyi⟩
  intro x hxV; rw [Metric.mem_closure_iff]; intro ε hε
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  rcases Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 0)) ε hε with ⟨δ, hδ, hdist⟩
  have hdiff : (Set.Ioo 0 (min δ 1) \ { t : ℝ | MvPolynomial.eval (γ t) (p i) = 0 }).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact Set.Ioo_infinite (lt_min hδ zero_lt_one)
      ((finite_setOf_eval_lineSegment_eq_zero hyi x).subset hemp)
  rcases hdiff with ⟨t, ⟨ht0, htδ⟩, htnz⟩; refine ⟨γ t, ⟨?_, ?_⟩, ?_⟩
  · by_contra hnotO; have hc : γ t ∈ Oᶜ := hnotO; rw [hOc, mem_iInter] at hc; exact htnz (hc i)
  · have hγ_eq : γ t = x + t • (y - x) := by ext j; simp [γ]; ring
    exact hγ_eq ▸ hV.add_smul_sub_mem hxV hyV ⟨ht0.le, htδ.le.trans (min_le_right δ 1)⟩
  · have htlt : dist t 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos ht0] using htδ.trans_le (min_le_left δ 1)
    have hγ0 : γ 0 = x := by simp [γ]
    simpa [hγ0, dist_comm] using hdist htlt
/-- Every non-empty Zariski-open subset of `ℝⁿ` is dense in the Euclidean topology. -/
theorem IsZariskiOpen.dense_of_nonempty (hO : IsZariskiOpen O) (hne : O.Nonempty) : Dense O := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  have h := subset_closure_inter_of_convex_of_isZariskiOpen hO convex_univ (by simpa using hne)
  exact fun x ↦ by simpa using h (mem_univ x)
/-- Every Wonham-generic subset of `ℝⁿ` is topologically generic. -/
theorem IsGeneric.isTopoGeneric (hS : IsGeneric S) : IsTopoGeneric S := by
  rcases isGeneric_iff.mp hS with ⟨W, hW, hWne, hsub⟩
  have hO : IsZariskiOpen Wᶜ := by simpa [isZariskiOpen_iff] using hW
  refine isTopoGeneric_iff.mpr
    ⟨fun _ ↦ Wᶜ, fun _ ↦ ⟨hO.isOpen, hO.dense_of_nonempty (nonempty_compl.mpr hWne)⟩, ?_⟩
  rw [iInter_const]; exact compl_subset_comm.mp hsub
/-- Every proper algebraic subset `V ≠ ℝⁿ` has Lebesgue measure zero. -/
theorem IsAlgebraicSet.volume_eq_zero_of_ne_univ (hV : IsAlgebraicSet V) (hne : V ≠ Set.univ) :
    MeasureTheory.volume V = 0 := by
  rcases isAlgebraicSet_iff.mp hV with ⟨k, p, rfl⟩
  have hex : ∃ (y : Fin n → ℝ) (i : Fin k), MvPolynomial.eval y (p i) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext y; simp [hall y])
  rcases hex with ⟨y, i, hyi⟩
  exact measure_mono_null (iInter_subset _ i)
    (MvPolynomial.volume_setOfPred_eval_eq_zero (p i) fun h0 ↦ hyi (by simp [h0]))
/-- Every Wonham-generic subset of `ℝⁿ` contains Lebesgue-almost-every point. -/
theorem IsGeneric.ae_volume (hS : IsGeneric S) : ∀ᵐ x ∂MeasureTheory.volume, x ∈ S := by
  rcases isGeneric_iff.mp hS with ⟨W, hW, hWne, hsub⟩
  exact ae_iff.mpr (measure_mono_null hsub (hW.volume_eq_zero_of_ne_univ hWne))
/-- Every measurable Wonham-generic subset of `ℝⁿ` is measure-theoretically generic for `volume`. -/
theorem IsGeneric.isMeasureGeneric_volume (hS : IsGeneric S) (hSm : MeasurableSet S) :
    IsMeasureGeneric MeasureTheory.volume S :=
  isMeasureGeneric_iff.mpr ⟨hSm.compl, ae_iff.mp hS.ae_volume⟩
/-- Every Wonham-generic subset of `ℝⁿ` is `μ`-generic for any complete measure `μ ≪ volume`. -/
theorem IsGeneric.isMeasureGeneric_of_complete {μ : Measure (Fin n → ℝ)} [μ.IsComplete]
    (hμ : μ ≪ MeasureTheory.volume) (hS : IsGeneric S) : IsMeasureGeneric μ S := by
  have hnull : μ Sᶜ = 0 := hμ (ae_iff.mp hS.ae_volume)
  exact isMeasureGeneric_iff.mpr ⟨Measure.IsComplete.out ‹_› Sᶜ hnull, hnull⟩
/-- `V ⊆ ℝⁿ` is algebraic iff it is the zero locus of an ideal (`lem:Zariski_und_ideale`). -/
theorem isAlgebraicSet_iff_exists_ideal :
    IsAlgebraicSet V ↔
      ∃ I : Ideal (MvPolynomial (Fin n) ℝ),
        V = { x : Fin n → ℝ | ∀ p ∈ I, MvPolynomial.eval x p = 0 } := by
  refine ⟨fun hV ↦ ?_, fun ⟨I, hI⟩ ↦ ?_⟩
  · rcases isAlgebraicSet_iff.mp hV with ⟨k, p, rfl⟩
    refine ⟨Ideal.span (Set.range p), ?_⟩; ext x; simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun hx q hq ↦ (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hx i :
      Ideal.span (Set.range p) ≤ RingHom.ker (MvPolynomial.eval x)) hq,
      fun hx i ↦ hx (p i) (Ideal.subset_span ⟨i, rfl⟩)⟩
  · have : IsNoetherianRing (MvPolynomial (Fin n) ℝ) := MvPolynomial.isNoetherianRing_fin
    rcases IsNoetherian.noetherian I with ⟨s, hs⟩; classical
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine isAlgebraicSet_iff.mpr ⟨s.card, fun i ↦ (e i).1, ?_⟩
    rw [hI]; ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx i ↦ hx (e i).1 (hs ▸ Ideal.subset_span (e i).2), fun hx q hq ↦ ?_⟩
    rw [← hs] at hq
    exact (Ideal.span_le.mpr fun r hr ↦ by simpa using hx (e.symm ⟨r, hr⟩) :
      Ideal.span (s : Set (MvPolynomial (Fin n) ℝ)) ≤ RingHom.ker (MvPolynomial.eval x)) hq
/-- Equivalence between `IsAlgebraicSet` and `MvPolynomial.zeroLocus` of an ideal. -/
theorem isAlgebraicSet_iff_exists_zeroLocus :
    IsAlgebraicSet V ↔ ∃ I : Ideal (MvPolynomial (Fin n) ℝ), V = MvPolynomial.zeroLocus ℝ I := by
  rw [isAlgebraicSet_iff_exists_ideal]; refine exists_congr fun I ↦ ?_
  have hzero : MvPolynomial.zeroLocus ℝ I = { x | ∀ p ∈ I, MvPolynomial.eval x p = 0 } := by
    ext x; simp [MvPolynomial.mem_zeroLocus_iff]
  rw [hzero]
private lemma isAlgebraicSet_iff_zariskiClosure_isClosed :
    IsAlgebraicSet V ↔ (MvPolynomial.zariskiClosure ℝ).IsClosed V := by
  rw [isAlgebraicSet_iff_exists_zeroLocus, MvPolynomial.zariskiClosure_isClosed_iff]
  exact exists_congr fun _ ↦ eq_comm
/-- Non-empty Zariski-open characterization of Wonham genericity (`lem:gen_characterisation`). -/
theorem isGeneric_iff_exists_zariskiOpen_nonempty :
    IsGeneric S ↔ ∃ O : Set (Fin n → ℝ), IsZariskiOpen O ∧ O.Nonempty ∧ O ⊆ S := by
  rw [isGeneric_iff]
  exact ⟨fun ⟨W, hW, hWne, hsub⟩ ↦ ⟨Wᶜ, by simpa [isZariskiOpen_iff] using hW,
    nonempty_compl.mpr hWne, compl_subset_comm.mp hsub⟩,
    fun ⟨O, hO, hOne, hsub⟩ ↦ ⟨Oᶜ, isZariskiOpen_iff.mp hO,
      fun h ↦ hOne.ne_empty (compl_univ_iff.mp h), compl_subset_compl.mpr hsub⟩⟩
/-- Relative Zariski-open characterization of relative genericity (`lem:rel_gen_char`). -/
theorem isRelGeneric_iff_exists_relZariskiOpen :
    IsRelGeneric S V ↔
      ∃ O : Set (Fin n → ℝ), IsRelZariskiOpen O V ∧ IsRelDense O V ∧ O ⊆ S := by
  rw [isRelGeneric_iff]
  refine ⟨fun ⟨W, hW, hsub, hdense⟩ ↦ ⟨Wᶜ ∩ V,
    isRelZariskiOpen_iff.mpr ⟨Wᶜ, by simpa [isZariskiOpen_iff] using hW, rfl⟩,
    isRelDense_iff_subset_closure.mpr (by simpa [inter_assoc] using hdense),
    fun x ⟨hxW, hxV⟩ ↦ by by_contra hxS; exact hxW (hsub ⟨hxS, hxV⟩).1⟩,
    fun ⟨O, hO, hdense, hsub⟩ ↦ ?_⟩
  rcases isRelZariskiOpen_iff.mp hO with ⟨U, hU, rfl⟩
  exact ⟨Uᶜ, isZariskiOpen_iff.mp hU, fun x ⟨hxS, hxV⟩ ↦ ⟨fun hxU ↦ hxS (hsub ⟨hxU, hxV⟩), hxV⟩,
    by simpa [inter_assoc] using isRelDense_iff_subset_closure.mp hdense⟩
private lemma isRelGeneric_univ (V : Set (Fin n → ℝ)) : IsRelGeneric Set.univ V :=
  isRelGeneric_iff.mpr ⟨∅, IsAlgebraicSet.empty, by simp, by simpa using subset_closure⟩
/-- Relative generic sets contain an open dense subset of `V` (`prop:properties_rel_gen` (a)). -/
theorem IsRelGeneric.exists_isOpen_dense_subspace (hS₁ : IsRelGeneric S₁ V) :
    ∃ U : Set V, IsOpen U ∧ Dense U ∧ Subtype.val '' U ⊆ S₁ ∩ V := by
  rcases isRelGeneric_iff.mp hS₁ with ⟨W, hW, hsub, hdense⟩
  have hd : IsRelDense Wᶜ V := isRelDense_iff_subset_closure.mpr hdense
  refine ⟨(Subtype.val : V → Fin n → ℝ) ⁻¹' Wᶜ,
    hW.isClosed.isOpen_compl.preimage continuous_subtype_val, isRelDense_def Wᶜ V ▸ hd, ?_⟩
  rintro _ ⟨⟨x, hxV⟩, hxW, rfl⟩
  exact ⟨by by_contra hxS₁; exact hxW (hsub ⟨hxS₁, hxV⟩).1, hxV⟩
/-- Complements of relative generic sets are nowhere dense in `V` (`prop:properties_rel_gen`). -/
theorem IsRelGeneric.isNowhereDense_compl_subspace (hS₁ : IsRelGeneric S₁ V) :
    IsNowhereDense ((Subtype.val : V → Fin n → ℝ) ⁻¹' S₁ᶜ) := by
  rcases hS₁.exists_isOpen_dense_subspace with ⟨U, hUo, hUd, hUsub⟩
  have hUc : IsNowhereDense Uᶜ := by
    rw [hUo.isClosed_compl.isNowhereDense_iff, interior_compl, hUd.closure_eq, compl_univ]
  refine hUc.mono ?_; intro x hxS₁ hxU; exact hxS₁ (hUsub ⟨x, hxU, rfl⟩).1
/-- Relative genericity is upward closed (`prop:properties_rel_gen` (b)). -/
theorem IsRelGeneric.mono (h₁ : IsRelGeneric S₁ V) (hsub : S₁ ⊆ S₂) : IsRelGeneric S₂ V := by
  rcases isRelGeneric_iff.mp h₁ with ⟨W, hW, hWsub, hdense⟩
  exact isRelGeneric_iff.mpr
    ⟨W, hW, (inter_subset_inter_left V (compl_subset_compl.mpr hsub)).trans hWsub, hdense⟩
/-- Binary intersections preserve relative genericity (`prop:properties_rel_gen` (c)). -/
theorem IsRelGeneric.inter (h₁ : IsRelGeneric S₁ V) (h₂ : IsRelGeneric S₂ V) :
    IsRelGeneric (S₁ ∩ S₂) V := by
  rcases isRelGeneric_iff.mp h₁ with ⟨W₁, hW₁, hsub₁, hdense₁⟩
  rcases isRelGeneric_iff.mp h₂ with ⟨W₂, hW₂, hsub₂, hdense₂⟩
  refine isRelGeneric_iff.mpr ⟨W₁ ∪ W₂, hW₁.union hW₂, fun x ⟨hx, hxV⟩ ↦ ⟨(compl_inter S₁ S₂ ▸
    hx).elim (fun h ↦ Or.inl (hsub₁ ⟨h, hxV⟩).1) (fun h ↦ Or.inr (hsub₂ ⟨h, hxV⟩).1), hxV⟩, ?_⟩
  have hd12 : IsRelDense (W₁ ∪ W₂)ᶜ V := by
    rw [isRelDense_def, compl_union]
    exact (isRelDense_def W₁ᶜ V ▸ isRelDense_iff_subset_closure.mpr hdense₁).inter_of_isOpen_left
      (isRelDense_def W₂ᶜ V ▸ isRelDense_iff_subset_closure.mpr hdense₂)
      (hW₁.isClosed.isOpen_compl.preimage continuous_subtype_val)
  exact isRelDense_iff_subset_closure.mp hd12
/-- A finite `Finset`-indexed intersection of relative generic sets in `V` is relative generic. -/
theorem IsRelGeneric.biInter {ι : Type*} (s : Finset ι) {f : ι → Set (Fin n → ℝ)}
    (h : ∀ i ∈ s, IsRelGeneric (f i) V) : IsRelGeneric (⋂ i ∈ s, f i) V :=
  biInter_of_univ_inter (P := fun A ↦ IsRelGeneric A V) (isRelGeneric_univ V)
    (fun h₁ h₂ ↦ h₁.inter h₂) s h
/-- Binary unions preserve relative genericity (`prop:properties_rel_gen` (c)). -/
theorem IsRelGeneric.union (h₁ : IsRelGeneric S₁ V) : IsRelGeneric (S₁ ∪ S₂) V :=
  h₁.mono subset_union_left
/-- Relative genericity in `V` depends only on the intersection with `V`. -/
theorem isRelGeneric_inter_self_iff : IsRelGeneric S₁ V ↔ IsRelGeneric (S₁ ∩ V) V := by
  simp only [isRelGeneric_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have heq : (S₁ ∩ V)ᶜ ∩ V = S₁ᶜ ∩ V := by ext x; simp; tauto
  rw [heq]
/-- Every set relative generic in `V` is relative Euclidean dense in `V`. -/
theorem IsRelGeneric.isRelDense (h : IsRelGeneric S₁ V) : IsRelDense S₁ V := by
  rcases isRelGeneric_iff.mp h with ⟨W, _, hsub, hdense⟩
  exact isRelDense_iff_subset_closure.mpr (hdense.trans (closure_mono fun x ⟨hxW, hxV⟩ ↦
    ⟨by by_contra hxS₁; exact hxW (hsub ⟨hxS₁, hxV⟩).1, hxV⟩))
/-- If `S₁` is relative generic in `V`, then `S₁ ∩ V` is relative Euclidean dense in `V`. -/
theorem IsRelGeneric.isRelDense_inter_self (h : IsRelGeneric S₁ V) : IsRelDense (S₁ ∩ V) V := by
  simpa [isRelDense_iff_subset_closure] using h.isRelDense
/-- Extending a set relative generic in a dense `V' ⊆ V` by `V \ V'` is relative generic in `V`. -/
theorem IsRelGeneric.union_diff_of_isRelDense (hVV' : V' ⊆ V) (hdense : IsRelDense V' V)
    (hS₁ : IsRelGeneric S₁ V') : IsRelGeneric (S₁ ∪ (V \ V')) V := by
  rcases isRelGeneric_iff.mp hS₁ with ⟨W, hW, hsub, hdense'⟩
  refine isRelGeneric_iff.mpr ⟨W, hW, fun x ⟨hx, hxV⟩ ↦ ⟨(hsub ⟨(compl_union S₁ (V \ V') ▸ hx).1,
    by by_contra hnv; exact (compl_union S₁ (V \ V') ▸ hx).2 ⟨hxV, hnv⟩⟩).1, hxV⟩, ?_⟩
  have hdV : V ⊆ closure V' := by
    simpa [inter_eq_self_of_subset_left hVV'] using isRelDense_iff_subset_closure.mp hdense
  exact hdV.trans ((closure_mono hdense').trans
    (closure_closure.subset.trans (closure_mono (inter_subset_inter_right _ hVV'))))
/-- Transitivity along relative generic subsets `V' ⊆ V` (`prop:properties_rel_gen` (e)). -/
theorem isRelGeneric_iff_of_isRelGeneric_subset (hVV' : V' ⊆ V) (hV' : IsRelGeneric V' V) :
    IsRelGeneric S₁ V ↔ IsRelGeneric S₁ V' := by
  refine ⟨fun hS₁ ↦ ?_, fun hS₁ ↦ ?_⟩
  · rcases isRelGeneric_iff.mp (hV'.inter hS₁) with ⟨W, hW, hsub, hdense⟩
    refine isRelGeneric_iff.mpr ⟨W, hW, fun x ⟨hxS₁, hxV'⟩ ↦
      ⟨(hsub ⟨fun h ↦ hxS₁ h.2, hVV' hxV'⟩).1, hxV'⟩, hVV'.trans (hdense.trans (closure_mono ?_))⟩
    exact fun x ⟨hxW, hxV⟩ ↦ ⟨hxW, by by_contra hxV'; exact hxW (hsub ⟨fun h ↦ hxV' h.1, hxV⟩).1⟩
  · refine ((hS₁.union_diff_of_isRelDense hVV' hV'.isRelDense).inter hV').mono ?_
    rintro x ⟨hx | ⟨_, hnv⟩, hxV'⟩; exacts [hx, (hnv hxV').elim]
/-- Every set relative generic in a non-empty `V` meets `V` non-emptily. -/
theorem IsRelGeneric.nonempty_inter (hV : V.Nonempty) (hS₁ : IsRelGeneric S₁ V) :
    (S₁ ∩ V).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hsub := isRelDense_iff_subset_closure.mp hS₁.isRelDense
  rw [hemp, closure_empty] at hsub; exact hV.ne_empty (subset_empty_iff.mp hsub)
/-- Every set relative generic in a non-empty `V` is non-empty. -/
theorem IsRelGeneric.nonempty (hV : V.Nonempty) (hS₁ : IsRelGeneric S₁ V) : S₁.Nonempty :=
  (hS₁.nonempty_inter hV).left
/-- Non-contradiction of relative genericity on non-empty `V` (`prop:properties_rel_gen` (f)). -/
theorem IsRelGeneric.not_isRelGeneric_compl (hV : V.Nonempty) (hS₁ : IsRelGeneric S₁ V) :
    ¬ IsRelGeneric S₁ᶜ V := fun hcompl ↦ by
  have hinter := (hS₁.inter hcompl).nonempty_inter hV; simp at hinter
/-- Every Wonham-generic set in `ℝⁿ` is relative generic in every Euclidean-open `V ⊆ ℝⁿ`. -/
theorem IsGeneric.isRelGeneric_of_isOpen (hV : IsOpen V) (hS₁ : IsGeneric S₁) :
    IsRelGeneric S₁ V := by
  rcases isGeneric_iff.mp hS₁ with ⟨W, hW, hWne, hsub⟩
  have hWc : IsZariskiOpen Wᶜ := by simpa [isZariskiOpen_iff] using hW
  have hd : Dense Wᶜ := hWc.dense_of_nonempty (nonempty_compl.mpr hWne)
  exact isRelGeneric_iff.mpr ⟨W, hW, inter_subset_inter_left V hsub,
    fun x hxV ↦ by simpa [inter_comm] using hV.inter_closure (t := Wᶜ) ⟨hxV, hd x⟩⟩
/-- For non-empty Euclidean-open `V ⊆ ℝⁿ`, `IsRelGeneric S₁ V ↔ IsGeneric (S₁ ∪ Vᶜ)`. -/
theorem isRelGeneric_iff_isGeneric_union_compl_of_isOpen (hV : IsOpen V) (hVne : V.Nonempty) :
    IsRelGeneric S₁ V ↔ IsGeneric (S₁ ∪ Vᶜ) := by
  refine ⟨fun hrel ↦ ?_, fun hgen ↦ ?_⟩
  · rcases isRelGeneric_iff.mp hrel with ⟨W, hW, hsub, hdense⟩
    refine isGeneric_iff.mpr ⟨W, hW, fun hWu ↦ hVne.ne_empty
      (subset_empty_iff.mp (by simpa [hWu] using hdense)), ?_⟩
    rw [compl_union, compl_compl]; exact fun x hx ↦ (hsub hx).1
  · have h := isRelGeneric_inter_self_iff.mp (hgen.isRelGeneric_of_isOpen hV)
    have heq : (S₁ ∪ Vᶜ) ∩ V = S₁ ∩ V := by ext x; simp; tauto
    exact isRelGeneric_inter_self_iff.mpr (heq ▸ h)
/-- For non-empty Zariski-open `V ⊆ ℝⁿ`, `IsRelGeneric S₁ V ↔ IsGeneric S₁`. -/
theorem isRelGeneric_iff_isGeneric_of_isZariskiOpen (hV : IsZariskiOpen V) (hVne : V.Nonempty) :
    IsRelGeneric S₁ V ↔ IsGeneric S₁ := by
  refine ⟨fun hrel ↦ ?_, fun hgen ↦ hgen.isRelGeneric_of_isOpen hV.isOpen⟩
  rcases isRelGeneric_iff.mp hrel with ⟨W, hW, hsub, hdense⟩
  have hWc : IsZariskiOpen Wᶜ := by simpa [isZariskiOpen_iff] using hW
  refine isGeneric_iff_exists_zariskiOpen_nonempty.mpr ⟨Wᶜ ∩ V, hWc.inter hV, ?_,
    fun x ⟨hxW, hxV⟩ ↦ by by_contra hxS₁; exact hxW (hsub ⟨hxS₁, hxV⟩).1⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  exact hVne.ne_empty (subset_empty_iff.mp (by simpa [hemp] using hdense))
/-- Relative genericity in `ℝⁿ` coincides unconditionally with Wonham genericity in `ℝⁿ`. -/
theorem isRelGeneric_univ_iff_isGeneric : IsRelGeneric S₁ Set.univ ↔ IsGeneric S₁ :=
  isRelGeneric_iff_isGeneric_of_isZariskiOpen IsZariskiOpen.univ Set.univ_nonempty
/-- Relative genericity restricts to relative open subsets (`lem:rel_open_reference_set`). -/
theorem IsRelGeneric.mono_relOpen (hopen : ∃ U : Set (Fin n → ℝ), IsOpen U ∧ V' = U ∩ V)
    (hS : IsRelGeneric S V) : IsRelGeneric S V' := by
  rcases hopen with ⟨U, hUo, rfl⟩; rcases isRelGeneric_iff.mp hS with ⟨W, hW, hsub, hdense⟩
  refine isRelGeneric_iff.mpr ⟨W, hW, fun x ⟨hxS, hxUV⟩ ↦ ⟨(hsub ⟨hxS, hxUV.2⟩).1, hxUV⟩, ?_⟩
  rintro x ⟨hxU, hxV⟩
  refine closure_mono ?_ (hUo.inter_closure (t := Wᶜ ∩ V) ⟨hxU, hdense hxV⟩)
  rintro y ⟨hyU, hyW, hyV⟩; exact ⟨hyW, hyU, hyV⟩
/-- Zariski-open criterion for convex reference sets (`lem:convex_reference_sets`). -/
theorem isRelGeneric_iff_exists_zariskiOpen_of_convex (hV : Convex ℝ V) (hVne : V.Nonempty) :
    IsRelGeneric S V ↔
      ∃ O : Set (Fin n → ℝ), IsZariskiOpen O ∧ (O ∩ V).Nonempty ∧ O ∩ V ⊆ S := by
  refine ⟨fun hrel ↦ ?_, fun ⟨O, hO, hne, hsub⟩ ↦ ?_⟩
  · rcases isRelGeneric_iff.mp hrel with ⟨W, hW, hWsub, hdense⟩
    refine ⟨Wᶜ, by simpa [isZariskiOpen_iff] using hW, ?_,
      fun x ⟨hxW, hxV⟩ ↦ by by_contra hxS; exact hxW (hWsub ⟨hxS, hxV⟩).1⟩
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hVne.ne_empty (subset_empty_iff.mp (by simpa [hemp] using hdense))
  · exact isRelGeneric_iff.mpr ⟨Oᶜ, isZariskiOpen_iff.mp hO,
      fun x ⟨hxS, hxV⟩ ↦ ⟨fun hxO ↦ hxS (hsub ⟨hxO, hxV⟩), hxV⟩,
      by simpa using subset_closure_inter_of_convex_of_isZariskiOpen hO hV hne⟩
end RealCoord

private def appendLinearEquiv (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (n + m) → ℝ) :=
  { Fin.appendEquiv n m with
    map_add' := fun (_, _) (_, _) ↦ by
      ext idx; refine idx.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) <;> simp [Fin.appendEquiv]
    map_smul' := fun _ (_, _) ↦ by
      ext idx; refine idx.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) <;> simp [Fin.appendEquiv] }
private lemma IsAlgebraicSet.preimage_comp {n m : ℕ} {W : Set (Fin n → ℝ)} (hW : IsAlgebraicSet W)
    (g : Fin n → Fin m) : IsAlgebraicSet { z : Fin m → ℝ | (fun i ↦ z (g i)) ∈ W } := by
  rcases isAlgebraicSet_iff.mp hW with ⟨k, p, rfl⟩
  exact isAlgebraicSet_iff.mpr ⟨k, fun i ↦ MvPolynomial.rename g (p i),
    by ext z; simp [MvPolynomial.eval_rename, Function.comp_def]⟩
/-- Cartesian products preserve relative genericity (`prop:properties_rel_gen` (d)). -/
theorem IsRelGeneric.prod_appendEquiv {n m : ℕ} {S₁ V : Set (Fin n → ℝ)} {S₃ U : Set (Fin m → ℝ)}
    (h₁ : IsRelGeneric S₁ V) (h₃ : IsRelGeneric S₃ U) :
    IsRelGeneric (Fin.appendEquiv n m '' (S₁ ×ˢ S₃)) (Fin.appendEquiv n m '' (V ×ˢ U)) := by
  rcases isRelGeneric_iff.mp h₁ with ⟨W₁, hW₁, hsub₁, hdense₁⟩
  rcases isRelGeneric_iff.mp h₃ with ⟨W₃, hW₃, hsub₃, hdense₃⟩
  let A₁ : Set (Fin (n + m) → ℝ) := { z | (fun i ↦ z (Fin.castAdd m i)) ∈ W₁ }
  let A₃ : Set (Fin (n + m) → ℝ) := { z | (fun j ↦ z (Fin.natAdd n j)) ∈ W₃ }
  refine isRelGeneric_iff.mpr ⟨A₁ ∪ A₃, (hW₁.preimage_comp _).union (hW₃.preimage_comp _), ?_, ?_⟩
  · rintro _ ⟨hzS, ⟨⟨x, y⟩, ⟨hxV, hyU⟩, rfl⟩⟩; refine ⟨?_, ⟨⟨x, y⟩, ⟨hxV, hyU⟩, rfl⟩⟩
    by_cases hxS₁ : x ∈ S₁
    · exact Or.inr (by simpa [A₃, Fin.appendEquiv] using
        (hsub₃ ⟨fun hy ↦ hzS ⟨⟨x, y⟩, ⟨hxS₁, hy⟩, rfl⟩, hyU⟩).1)
    · exact Or.inl (by simpa [A₁, Fin.appendEquiv] using (hsub₁ ⟨hxS₁, hxV⟩).1)
  · have hcont : Continuous (Fin.appendEquiv n m) :=
      (appendLinearEquiv n m).toContinuousLinearEquiv.continuous
    rintro _ ⟨⟨x, y⟩, ⟨hxV, hyU⟩, rfl⟩
    have hmem : (x, y) ∈ closure ((W₁ᶜ ∩ V) ×ˢ (W₃ᶜ ∩ U)) := by
      rw [closure_prod_eq]; exact ⟨hdense₁ hxV, hdense₃ hyU⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨⟨x, y⟩, hmem, rfl⟩)
    rintro _ ⟨⟨u, v⟩, ⟨⟨huW, huV⟩, ⟨hvW, hvU⟩⟩, rfl⟩
    exact ⟨fun h ↦ h.elim (fun huA ↦ huW (by simpa [A₁, Fin.appendEquiv] using huA))
      (fun hvA ↦ hvW (by simpa [A₃, Fin.appendEquiv] using hvA)), ⟨⟨u, v⟩, ⟨huV, hvU⟩, rfl⟩⟩

private lemma not_isGeneric_of_infinite_compl {S : Set (Fin 1 → ℝ)} (hinf : Sᶜ.Infinite) :
    ¬ IsGeneric S := by
  rintro hgen; rcases isGeneric_iff.mp hgen with ⟨W, hW, hWne, hsub⟩
  rcases isAlgebraicSet_iff.mp hW with ⟨k, p, rfl⟩
  have hex : ∃ (y : Fin 1 → ℝ) (i : Fin k), MvPolynomial.eval y (p i) ≠ 0 := by
    by_contra hall; push Not at hall; exact hWne (by ext y; simp [hall y])
  rcases hex with ⟨y, i, hyi⟩
  have h1 : ∀ x : Fin 1 → ℝ, ((1 - x 0) • (0 : Fin 1 → ℝ) + x 0 • fun _ ↦ (1 : ℝ)) = x :=
    fun x ↦ by ext j; fin_cases j; simp
  have hq : lineSegmentPoly (p i) 0 (fun _ ↦ 1) ≠ 0 := fun h0 ↦ hyi <| by
    have h := eval_lineSegmentPoly (p i) 0 (fun _ ↦ 1) (y 0)
    rwa [h0, Polynomial.eval_zero, eq_comm, h1 y] at h
  have hinj : Function.Injective (fun x : Fin 1 → ℝ ↦ x 0) := fun a b hab ↦ by
    ext j; fin_cases j; exact hab
  refine (hinf.image hinj.injOn) ((Polynomial.finite_setOfPred_isRoot hq).subset ?_)
  rintro _ ⟨x, hxS, rfl⟩; simp only [mem_ofPred_eq, Polynomial.IsRoot, eval_lineSegmentPoly, h1 x]
  exact mem_iInter.mp (hsub hxS) i
/-- Converse failure in `prop:properties_rel_gen` (a): `ℝ¹ \ ℤ` is open and dense, not generic. -/
theorem exists_open_dense_not_isRelGeneric :
    ∃ S₁ : Set (Fin 1 → ℝ), IsOpen S₁ ∧ Dense S₁ ∧ ¬ IsRelGeneric S₁ Set.univ := by
  let S₁ : Set (Fin 1 → ℝ) := ⋃ z : ℤ, { x | (z : ℝ) < x 0 ∧ x 0 < (z : ℝ) + 1 }
  refine ⟨S₁, isOpen_iUnion fun z ↦ (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const), Metric.dense_iff.mpr fun x ε hε ↦ ?_, ?_⟩
  · let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) one_half_pos
    by_cases hxz : x 0 = (⌊x 0⌋ : ℝ)
    · refine ⟨fun _ ↦ x 0 + δ, ?_, mem_iUnion.mpr ⟨⌊x 0⌋, ?_⟩⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i; simp
        linarith [min_le_left (ε / 2) (1 / 2), abs_of_pos hδ]
      · refine ⟨by linarith, ?_⟩; linarith [min_le_right (ε / 2) (1 / 2)]
    · exact ⟨x, Metric.mem_ball_self hε, mem_iUnion.mpr
        ⟨⌊x 0⌋, lt_of_le_of_ne (Int.floor_le (x 0)) (Ne.symm hxz), Int.lt_floor_add_one (x 0)⟩⟩
  · rw [isRelGeneric_univ_iff_isGeneric]
    refine not_isGeneric_of_infinite_compl ((Set.infinite_range_of_injective
      (f := fun m : ℤ ↦ (fun _ : Fin 1 ↦ (m : ℝ))) fun a b h ↦
        Int.cast_injective (congrFun h 0)).mono ?_)
    rintro _ ⟨m, rfl⟩ h; rcases mem_iUnion.mp h with ⟨z, h1, h2⟩
    have h1' : z < m := Int.cast_lt.mp h1
    have h2' : m < z + 1 := Int.cast_lt.mp (by simpa only [Int.cast_add, Int.cast_one] using h2)
    omega
/-- Counterexample to the literal forward direction of `prop:properties_rel_gen` (g). -/
theorem exists_isOpen_nonempty_isRelGeneric_not_isGeneric :
    ∃ V S₁ : Set (Fin 1 → ℝ), IsOpen V ∧ V.Nonempty ∧ IsRelGeneric S₁ V ∧ ¬ IsGeneric S₁ := by
  let V : Set (Fin 1 → ℝ) := { x | ‖x 0‖ < 1 }
  refine ⟨V, V, isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const,
    ⟨0, by simp [V]⟩, isRelGeneric_iff.mpr ⟨∅, IsAlgebraicSet.empty, by simp,
      by simpa using subset_closure⟩, not_isGeneric_of_infinite_compl ?_⟩
  refine ((Set.Ioo_infinite one_lt_two).image (f := fun t : ℝ ↦ fun _ : Fin 1 ↦ t)
    (fun a _ b _ h ↦ congrFun h 0)).mono ?_
  rintro _ ⟨t, ⟨ht1, _⟩, rfl⟩ hV
  have habs : |t| < 1 := by simpa [V] using hV
  linarith [le_abs_self t]
/-- Without relative openness of `V' ⊆ V`, relative genericity need not restrict to `V'`. -/
theorem exists_subset_not_isRelGeneric_without_relOpen :
    ∃ V V' S : Set (Fin 2 → ℝ),
      V' ⊆ V ∧ V'.Nonempty ∧ IsRelGeneric S V ∧ ¬ IsRelGeneric S V' := by
  let V : Set (Fin 2 → ℝ) := { x | 0 ≤ x 1 }
  let V' : Set (Fin 2 → ℝ) := { x | x 1 = 0 }
  refine ⟨V, V', { x | 0 < x 1 }, fun x hx ↦ le_of_eq hx.symm, ⟨0, rfl⟩, ?_, fun hrel ↦ ?_⟩
  · refine isRelGeneric_iff.mpr ⟨V', isAlgebraicSet_iff.mpr ⟨1, fun _ ↦ MvPolynomial.X 1,
      by ext; simp [V']⟩, fun x ⟨hxS, hxV⟩ ↦ ⟨le_antisymm (not_lt.mp hxS) hxV, hxV⟩, fun x hxV ↦ ?_⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    have hp : 0 < x 1 + ε / 2 := add_pos_of_nonneg_of_pos hxV (half_pos hε)
    refine ⟨Function.update x 1 (x 1 + ε / 2), ⟨by simp [V', ne_of_gt hp], by simp [V, hp.le]⟩, ?_⟩
    rw [dist_pi_lt_iff hε]; intro j; fin_cases j <;> (simp; linarith [abs_of_pos hε])
  · rcases hrel.nonempty_inter ⟨0, rfl⟩ with ⟨x, hxS, hxV'⟩; exact (ne_of_gt hxS) hxV'
/-- Converse failure in `lem:rel_open_reference_set` on `V = B(0, 1) ∪ (ℝ × {0}) ⊆ ℝ²`. -/
theorem exists_relOpen_isRelGeneric_not_isRelGeneric :
    ∃ V V' S : Set (Fin 2 → ℝ),
      (∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ V' = U ∩ V) ∧ V'.Nonempty ∧
        IsRelGeneric S V' ∧ ¬ IsRelGeneric S V := by
  let V : Set (Fin 2 → ℝ) := Metric.ball 0 1 ∪ { x | x 1 = 0 }
  refine ⟨V, Metric.ball 0 1, { x | x 1 ≠ 0 },
    ⟨Metric.ball 0 1, Metric.isOpen_ball, by ext; simp [V]⟩,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_, fun hrel ↦ ?_⟩
  · exact IsGeneric.isRelGeneric_of_isOpen Metric.isOpen_ball (isGeneric_iff.mpr
      ⟨{ x | x 1 = 0 }, isAlgebraicSet_iff.mpr ⟨1, fun _ ↦ MvPolynomial.X 1, by ext; simp⟩,
       fun hu ↦ by have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ ({ x | x 1 = 0 } : Set _) :=
         hu.symm ▸ trivial; norm_num at h1, fun x hx ↦ not_not.mp hx⟩)
  · let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    have hpV : p ∈ V := Or.inr (by simp [p])
    rcases Metric.mem_closure_iff.mp ((isRelDense_iff_subset_closure.mp hrel.isRelDense) hpV)
      1 zero_lt_one with ⟨z, ⟨hzS, hzV⟩, hdist⟩
    have hz0 : |z 0| < 1 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff zero_lt_one).mp (hzV.resolve_right hzS) 0
    have hdist0 : |2 - z 0| < 1 := by
      simpa [p, Real.dist_eq] using (dist_pi_lt_iff zero_lt_one).mp hdist 0
    linarith [abs_lt.mp hz0, abs_lt.mp hdist0]

private lemma isRelDense_image_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {A V : Set X} :
    IsRelDense (h '' A) (h '' V) ↔ IsRelDense A V := by
  rw [isRelDense_iff_subset_closure, isRelDense_iff_subset_closure,
    ← Set.image_inter h.injective, ← h.image_closure, Set.image_subset_image_iff h.injective]

section LinearEquiv
variable {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) {S V O : Set (Fin n → ℝ)}
/-- Algebraic sets in `ℝⁿ` are invariant under real linear isomorphisms. -/
theorem isAlgebraicSet_image_linearEquiv_iff : IsAlgebraicSet (e '' V) ↔ IsAlgebraicSet V := by
  rw [isAlgebraicSet_iff_zariskiClosure_isClosed, isAlgebraicSet_iff_zariskiClosure_isClosed,
    MvPolynomial.zariskiClosure_isClosed_image_linearEquiv_iff e]
/-- Zariski-open sets in `ℝⁿ` are invariant under real linear isomorphisms. -/
theorem isZariskiOpen_image_linearEquiv_iff : IsZariskiOpen (e '' O) ↔ IsZariskiOpen O := by
  rw [isZariskiOpen_iff, isZariskiOpen_iff, ← Set.image_compl_eq e.bijective,
    isAlgebraicSet_image_linearEquiv_iff e]
/-- Wonham genericity in `ℝⁿ` is invariant under real linear isomorphisms. -/
theorem isGeneric_image_linearEquiv_iff : IsGeneric (e '' S) ↔ IsGeneric S := by
  rw [isGeneric_iff_exists_zariskiOpen_nonempty, isGeneric_iff_exists_zariskiOpen_nonempty]
  refine ⟨fun ⟨U, hU, hUne, hsub⟩ ↦ ⟨e.symm '' U, (isZariskiOpen_image_linearEquiv_iff e.symm).mpr
    hU, hUne.image _, ?_⟩, fun ⟨U, hU, hUne, hsub⟩ ↦ ⟨e '' U,
    (isZariskiOpen_image_linearEquiv_iff e).mpr hU, hUne.image _, Set.image_mono hsub⟩⟩
  rintro _ ⟨y, hyU, rfl⟩; rcases hsub hyU with ⟨x, hxS, rfl⟩; simpa using hxS
private lemma IsRelGeneric.image_linearEquiv (hrel : IsRelGeneric S V) :
    IsRelGeneric (e '' S) (e '' V) := by
  let h : (Fin n → ℝ) ≃ₜ (Fin m → ℝ) := e.toContinuousLinearEquiv.toHomeomorph
  have hcoe : (h : (Fin n → ℝ) → (Fin m → ℝ)) = e := rfl
  rcases isRelGeneric_iff.mp hrel with ⟨W, hW, hsub, hdense⟩
  refine isRelGeneric_iff.mpr ⟨e '' W, (isAlgebraicSet_image_linearEquiv_iff e).mpr hW, ?_, ?_⟩
  · rw [← Set.image_compl_eq e.bijective, ← Set.image_inter e.injective,
      ← Set.image_inter e.injective]; exact Set.image_mono hsub
  · have hd : IsRelDense (h '' Wᶜ) (h '' V) :=
      (isRelDense_image_homeomorph_iff h).mpr (isRelDense_iff_subset_closure.mpr hdense)
    rw [hcoe, Set.image_compl_eq e.bijective] at hd; exact isRelDense_iff_subset_closure.mp hd
end LinearEquiv

/-- Relative genericity in `ℝⁿ` is invariant under real linear isomorphisms. -/
theorem isRelGeneric_image_linearEquiv_iff {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    {S V : Set (Fin n → ℝ)} : IsRelGeneric (e '' S) (e '' V) ↔ IsRelGeneric S V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearEquiv e⟩
  have hsymm := h.image_linearEquiv e.symm
  have heS : e.symm '' (e '' S) = S := by ext; simp
  have heV : e.symm '' (e '' V) = V := by ext; simp
  rwa [heS, heV] at hsymm

section ModuleVS
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S S₁ S₂ V V₁ V₂ O O₁ O₂ : Set E}
private lemma image_symm_trans {n m : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) (ψ : E ≃ₗ[ℝ] (Fin m → ℝ))
    (A : Set E) : (ψ.symm.trans φ) '' (ψ '' A) = φ '' A := by ext; simp
/-- `IsAlgebraicSetVS V` agrees with `IsAlgebraicSet (φ '' V)` for every `φ : E ≃ₗ[ℝ] ℝⁿ`. -/
theorem isAlgebraicSetVS_iff_of_linearEquiv {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsAlgebraicSetVS V ↔ IsAlgebraicSet (φ '' V) := by
  rw [isAlgebraicSetVS_iff]; refine ⟨fun ⟨m, ψ, hψ⟩ ↦ ?_, fun hφ ↦ ⟨n, φ, hφ⟩⟩
  rwa [← image_symm_trans φ ψ V, isAlgebraicSet_image_linearEquiv_iff (ψ.symm.trans φ)]
/-- `IsZariskiOpenVS O` agrees with `IsZariskiOpen (φ '' O)` for every `φ : E ≃ₗ[ℝ] ℝⁿ`. -/
theorem isZariskiOpenVS_iff_of_linearEquiv {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsZariskiOpenVS O ↔ IsZariskiOpen (φ '' O) := by
  rw [isZariskiOpenVS_iff, isAlgebraicSetVS_iff_of_linearEquiv φ, isZariskiOpen_iff,
    Set.image_compl_eq φ.bijective]
/-- `IsGenericVS S` agrees with `IsGeneric (φ '' S)` for every `φ : E ≃ₗ[ℝ] ℝⁿ`. -/
theorem isGenericVS_iff_of_linearEquiv {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsGenericVS S ↔ IsGeneric (φ '' S) := by
  rw [isGenericVS_iff]; refine ⟨fun ⟨m, ψ, hψ⟩ ↦ ?_, fun hφ ↦ ⟨n, φ, hφ⟩⟩
  rwa [← image_symm_trans φ ψ S, isGeneric_image_linearEquiv_iff (ψ.symm.trans φ)]
/-- `IsRelGenericVS S V` agrees with `IsRelGeneric (φ '' S) (φ '' V)` for every `φ : E ≃ₗ[ℝ] ℝⁿ`. -/
theorem isRelGenericVS_iff_of_linearEquiv {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsRelGenericVS S V ↔ IsRelGeneric (φ '' S) (φ '' V) := by
  rw [isRelGenericVS_iff]; refine ⟨fun ⟨m, ψ, hψ⟩ ↦ ?_, fun hφ ↦ ⟨n, φ, hφ⟩⟩
  rwa [← image_symm_trans φ ψ S, ← image_symm_trans φ ψ V,
    isRelGeneric_image_linearEquiv_iff (ψ.symm.trans φ)]
/-- The intersection of two algebraic subsets of `E` is algebraic. -/
theorem IsAlgebraicSetVS.inter (h₁ : IsAlgebraicSetVS V₁) (h₂ : IsAlgebraicSetVS V₂) :
    IsAlgebraicSetVS (V₁ ∩ V₂) := by
  rcases isAlgebraicSetVS_iff.mp h₁ with ⟨n, φ, hφ₁⟩
  rw [isAlgebraicSetVS_iff_of_linearEquiv φ, Set.image_inter φ.injective]
  exact hφ₁.inter ((isAlgebraicSetVS_iff_of_linearEquiv φ).mp h₂)
/-- The union of two algebraic subsets of `E` is algebraic. -/
theorem IsAlgebraicSetVS.union (h₁ : IsAlgebraicSetVS V₁) (h₂ : IsAlgebraicSetVS V₂) :
    IsAlgebraicSetVS (V₁ ∪ V₂) := by
  rcases isAlgebraicSetVS_iff.mp h₁ with ⟨n, φ, hφ₁⟩
  rw [isAlgebraicSetVS_iff_of_linearEquiv φ, Set.image_union]
  exact hφ₁.union ((isAlgebraicSetVS_iff_of_linearEquiv φ).mp h₂)
/-- The intersection of two Zariski-open subsets of `E` is Zariski-open. -/
theorem IsZariskiOpenVS.inter (h₁ : IsZariskiOpenVS O₁) (h₂ : IsZariskiOpenVS O₂) :
    IsZariskiOpenVS (O₁ ∩ O₂) := by
  rw [isZariskiOpenVS_iff, compl_inter]
  exact (isZariskiOpenVS_iff.mp h₁).union (isZariskiOpenVS_iff.mp h₂)
/-- Coordinate-free Wonham genericity is characterized by non-empty Zariski-open subsets. -/
theorem isGenericVS_iff_exists_zariskiOpenVS_nonempty :
    IsGenericVS S ↔ ∃ O : Set E, IsZariskiOpenVS O ∧ O.Nonempty ∧ O ⊆ S := by
  refine ⟨fun hS ↦ ?_, fun ⟨O, hO, hOne, hsub⟩ ↦ ?_⟩
  · rcases isGenericVS_iff.mp hS with ⟨n, φ, hφ⟩
    rcases isGeneric_iff_exists_zariskiOpen_nonempty.mp hφ with ⟨U, hU, hUne, hUsub⟩
    have heq : φ '' (φ.symm '' U) = U := by ext; simp
    refine ⟨φ.symm '' U, (isZariskiOpenVS_iff_of_linearEquiv φ).mpr (heq.symm ▸ hU),
      hUne.image _, ?_⟩
    rintro _ ⟨y, hyU, rfl⟩; rcases hUsub hyU with ⟨x, hxS, rfl⟩; simpa using hxS
  · rcases isAlgebraicSetVS_iff.mp (isZariskiOpenVS_iff.mp hO) with ⟨n, φ, _⟩
    rw [isGenericVS_iff_of_linearEquiv φ, isGeneric_iff_exists_zariskiOpen_nonempty]
    exact ⟨φ '' O, (isZariskiOpenVS_iff_of_linearEquiv φ).mp hO, hOne.image _, Set.image_mono hsub⟩
/-- The intersection of two coordinate-free relative generic sets in `V` is relative generic. -/
theorem IsRelGenericVS.inter (h₁ : IsRelGenericVS S₁ V) (h₂ : IsRelGenericVS S₂ V) :
    IsRelGenericVS (S₁ ∩ S₂) V := by
  rcases isRelGenericVS_iff.mp h₁ with ⟨n, φ, hφ₁⟩
  rw [isRelGenericVS_iff_of_linearEquiv φ, Set.image_inter φ.injective]
  exact hφ₁.inter ((isRelGenericVS_iff_of_linearEquiv φ).mp h₂)
/-- Coordinate-free relative genericity is upward closed. -/
theorem IsRelGenericVS.mono (h₁ : IsRelGenericVS S₁ V) (hsub : S₁ ⊆ S₂) : IsRelGenericVS S₂ V := by
  rcases isRelGenericVS_iff.mp h₁ with ⟨n, φ, hφ₁⟩
  exact isRelGenericVS_iff.mpr ⟨n, φ, hφ₁.mono (Set.image_mono hsub)⟩
/-- Coordinate-free relative genericity in `V` depends only on the intersection with `V`. -/
theorem isRelGenericVS_inter_self_iff : IsRelGenericVS S₁ V ↔ IsRelGenericVS (S₁ ∩ V) V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono inter_subset_left⟩
  rcases isRelGenericVS_iff.mp h with ⟨n, φ, hφ⟩
  rwa [isRelGenericVS_iff_of_linearEquiv φ, Set.image_inter φ.injective,
    ← isRelGeneric_inter_self_iff]
/-- Every coordinate-free relative generic set in a non-empty `V` meets `V` non-emptily. -/
theorem IsRelGenericVS.nonempty_inter (hV : V.Nonempty) (hS₁ : IsRelGenericVS S₁ V) :
    (S₁ ∩ V).Nonempty := by
  rcases isRelGenericVS_iff.mp hS₁ with ⟨n, φ, hφ⟩
  rcases hφ.nonempty_inter (hV.image φ) with ⟨_, ⟨x, hxS₁, rfl⟩, ⟨y, hyV, hyx⟩⟩
  exact ⟨x, hxS₁, φ.injective hyx ▸ hyV⟩
end ModuleVS

/-- Complex relative genericity (`def:complex`) agrees with `IsRelGenericVS` on `ℂⁿ`. -/
theorem isRelGenericComplex_iff_isRelGenericVS {n : ℕ}
    (φ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ)) {S V : Set (Fin n → ℂ)} :
    IsRelGenericComplex φ S V ↔ IsRelGenericVS S V := by
  rw [isRelGenericComplex_iff, isRelGenericVS_iff_of_linearEquiv φ]
/-- Complex relative genericity (`def:complex`) is independent of `φ : ℂⁿ ≃ₗ[ℝ] ℝ²ⁿ`. -/
theorem isRelGenericComplex_iff_of_linearEquiv {n : ℕ}
    (φ ψ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ)) {S V : Set (Fin n → ℂ)} :
    IsRelGenericComplex φ S V ↔ IsRelGenericComplex ψ S V := by
  rw [isRelGenericComplex_iff_isRelGenericVS, isRelGenericComplex_iff_isRelGenericVS]
/-- Cartesian products of coordinate-free relative generic sets are relative generic. -/
theorem IsRelGenericVS.prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {S₁ V : Set E₁} {S₂ U : Set E₂}
    (h₁ : IsRelGenericVS S₁ V) (h₂ : IsRelGenericVS S₂ U) :
    IsRelGenericVS (S₁ ×ˢ S₂) (V ×ˢ U) := by
  rcases isRelGenericVS_iff.mp h₁ with ⟨n, φ₁, hφ₁⟩
  rcases isRelGenericVS_iff.mp h₂ with ⟨m, φ₂, hφ₂⟩
  let φ : (E₁ × E₂) ≃ₗ[ℝ] (Fin (n + m) → ℝ) := (φ₁.prodCongr φ₂).trans (appendLinearEquiv n m)
  have himg : ∀ (A : Set E₁) (B : Set E₂),
      φ '' (A ×ˢ B) = Fin.appendEquiv n m '' ((φ₁ '' A) ×ˢ (φ₂ '' B)) := fun A B ↦ by
    ext z; exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hz⟩ ↦ ⟨(φ₁ a, φ₂ b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hz⟩,
      fun ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hz⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, hz⟩⟩
  rw [isRelGenericVS_iff_of_linearEquiv φ, himg, himg]
  exact hφ₁.prod_appendEquiv hφ₂

section FinDimVS
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {S V : Set E}
/-- The empty set in a finite-dimensional real vector space is algebraic. -/
theorem IsAlgebraicSetVS.empty : IsAlgebraicSetVS (∅ : Set E) := by
  rw [isAlgebraicSetVS_iff_of_linearEquiv (Module.finBasis ℝ E).equivFun]
  simpa using IsAlgebraicSet.empty
/-- Every finite-dimensional real vector space is an algebraic subset of itself. -/
theorem IsAlgebraicSetVS.univ : IsAlgebraicSetVS (Set.univ : Set E) := by
  let φ := (Module.finBasis ℝ E).equivFun
  rw [isAlgebraicSetVS_iff_of_linearEquiv φ, Set.image_univ, φ.surjective.range_eq]
  exact IsAlgebraicSet.univ
/-- A finite `Finset`-indexed intersection of algebraic subsets of `E` is algebraic. -/
theorem IsAlgebraicSetVS.biInter {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (h : ∀ i ∈ s, IsAlgebraicSetVS (f i)) : IsAlgebraicSetVS (⋂ i ∈ s, f i) :=
  biInter_of_univ_inter IsAlgebraicSetVS.univ (fun h₁ h₂ ↦ h₁.inter h₂) s h
/-- Every finite-dimensional real vector space is Zariski-open in itself. -/
theorem IsZariskiOpenVS.univ : IsZariskiOpenVS (Set.univ : Set E) := by
  simpa [isZariskiOpenVS_iff] using (IsAlgebraicSetVS.empty : IsAlgebraicSetVS (∅ : Set E))
/-- A finite `Finset`-indexed intersection of Zariski-open subsets of `E` is Zariski-open. -/
theorem IsZariskiOpenVS.biInter {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (h : ∀ i ∈ s, IsZariskiOpenVS (f i)) : IsZariskiOpenVS (⋂ i ∈ s, f i) :=
  biInter_of_univ_inter IsZariskiOpenVS.univ (fun h₁ h₂ ↦ h₁.inter h₂) s h
/-- A finite `Finset`-indexed intersection of coordinate-free relative generic sets is generic. -/
theorem IsRelGenericVS.biInter {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (h : ∀ i ∈ s, IsRelGenericVS (f i) V) : IsRelGenericVS (⋂ i ∈ s, f i) V := by
  let φ := (Module.finBasis ℝ E).equivFun
  have hu : IsRelGenericVS (Set.univ : Set E) V := by
    rw [isRelGenericVS_iff_of_linearEquiv φ, Set.image_univ, φ.surjective.range_eq]
    exact isRelGeneric_univ (φ '' V)
  exact biInter_of_univ_inter (P := fun A ↦ IsRelGenericVS A V) hu (fun h₁ h₂ ↦ h₁.inter h₂) s h
/-- Coordinate-free relative genericity in `Set.univ` coincides with `IsGenericVS`. -/
theorem isRelGenericVS_univ_iff_isGenericVS : IsRelGenericVS S Set.univ ↔ IsGenericVS S := by
  let φ := (Module.finBasis ℝ E).equivFun
  rw [isRelGenericVS_iff_of_linearEquiv φ, isGenericVS_iff_of_linearEquiv φ, Set.image_univ,
    φ.surjective.range_eq, isRelGeneric_univ_iff_isGeneric]
/-- Coordinate-free convex reference set characterization (`lem:convex_reference_sets`). -/
theorem isRelGenericVS_iff_exists_zariskiOpenVS_of_convex (hV : Convex ℝ V) (hVne : V.Nonempty) :
    IsRelGenericVS S V ↔ ∃ O : Set E, IsZariskiOpenVS O ∧ (O ∩ V).Nonempty ∧ O ∩ V ⊆ S := by
  let φ := (Module.finBasis ℝ E).equivFun
  have hconv : Convex ℝ (φ '' V) := by simpa using hV.linear_image φ.toLinearMap
  rw [isRelGenericVS_iff_of_linearEquiv φ,
    isRelGeneric_iff_exists_zariskiOpen_of_convex hconv (hVne.image φ)]
  refine ⟨fun ⟨U, hU, hUne, hUsub⟩ ↦ ?_, fun ⟨O, hO, hOne, hOsub⟩ ↦ ?_⟩
  · have heq : φ '' (φ.symm '' U) = U := by ext; simp
    refine ⟨φ.symm '' U, (isZariskiOpenVS_iff_of_linearEquiv φ).mpr (heq.symm ▸ hU), ?_, ?_⟩
    · rwa [← Set.image_nonempty (f := φ), Set.image_inter φ.injective, heq]
    · rwa [← Set.image_subset_image_iff φ.injective, Set.image_inter φ.injective, heq]
  · exact ⟨φ '' O, (isZariskiOpenVS_iff_of_linearEquiv φ).mp hO,
      Set.image_inter φ.injective ▸ hOne.image φ,
      Set.image_inter φ.injective ▸ Set.image_mono hOsub⟩
end FinDimVS

section TopologicalVS
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {S S₁ V V' O : Set E}
/-- Every Zariski-open subset of a Hausdorff topological real vector space is open. -/
theorem IsZariskiOpenVS.isOpen (hO : IsZariskiOpenVS O) : IsOpen O := by
  rcases isAlgebraicSetVS_iff.mp (isZariskiOpenVS_iff.mp hO) with ⟨n, φ, hφ⟩
  have : FiniteDimensional ℝ E := φ.symm.finiteDimensional
  let h : E ≃ₜ (Fin n → ℝ) := φ.toContinuousLinearEquiv.toHomeomorph
  have hpre : h ⁻¹' (φ '' Oᶜ) = Oᶜ := Set.preimage_image_eq Oᶜ φ.injective
  rw [← isClosed_compl_iff, ← hpre]; exact hφ.isClosed.preimage h.continuous
/-- Every coordinate-free relative generic set in `V` is relative Euclidean dense in `V`. -/
theorem IsRelGenericVS.isRelDense (h : IsRelGenericVS S₁ V) : IsRelDense S₁ V := by
  rcases isRelGenericVS_iff.mp h with ⟨n, φ, hφ⟩
  have : FiniteDimensional ℝ E := φ.symm.finiteDimensional
  exact (isRelDense_image_homeomorph_iff φ.toContinuousLinearEquiv.toHomeomorph).mp hφ.isRelDense
/-- Extending a coordinate-free relative generic set in a dense `V' ⊆ V` by `V \ V'` is generic. -/
theorem IsRelGenericVS.union_diff_of_isRelDense (hVV' : V' ⊆ V) (hdense : IsRelDense V' V)
    (hS₁ : IsRelGenericVS S₁ V') : IsRelGenericVS (S₁ ∪ (V \ V')) V := by
  rcases isRelGenericVS_iff.mp hS₁ with ⟨n, φ, hφ⟩
  have : FiniteDimensional ℝ E := φ.symm.finiteDimensional
  have hd : IsRelDense (φ '' V') (φ '' V) :=
    (isRelDense_image_homeomorph_iff φ.toContinuousLinearEquiv.toHomeomorph).mpr hdense
  rw [isRelGenericVS_iff_of_linearEquiv φ, Set.image_union, image_sdiff φ.injective]
  exact hφ.union_diff_of_isRelDense (Set.image_mono hVV') hd
/-- Coordinate-free relative genericity restricts to relative open subsets of `V`. -/
theorem IsRelGenericVS.mono_relOpen (hopen : ∃ U : Set E, IsOpen U ∧ V' = U ∩ V)
    (hS : IsRelGenericVS S V) : IsRelGenericVS S V' := by
  rcases hopen with ⟨U, hUo, rfl⟩; rcases isRelGenericVS_iff.mp hS with ⟨n, φ, hφ⟩
  have : FiniteDimensional ℝ E := φ.symm.finiteDimensional
  let e : E ≃ₜ (Fin n → ℝ) := φ.toContinuousLinearEquiv.toHomeomorph
  rw [isRelGenericVS_iff_of_linearEquiv φ]
  exact hφ.mono_relOpen ⟨e '' U, e.isOpenMap U hUo, Set.image_inter φ.injective⟩
end TopologicalVS

end Papers.arxiv_2302_05156
