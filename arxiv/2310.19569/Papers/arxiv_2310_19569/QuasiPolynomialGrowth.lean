/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.PeriodicGraph
public import Papers.arxiv_2310_19569.QuasiPolynomialThreshold

import PaperLib.Algebra.AffineMonoid.Gordan
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.MonoidAlgebra.Grading
import TauCeti.LinearAlgebra.Exact

/-!
# Quasi-Polynomial Growth and Rational Growth Series of Arbitrary Periodic Graphs

Establishes under standard Lean axioms that for every `n`-dimensional periodic weighted directed
multigraph `(G, L)` (`[G.IsPeriodicGraph L n]`, without any strong-connectivity hypothesis) and
every starting vertex `x₀ : V`, both the cumulative growth sequence `b_{G, x₀, i}` and the growth
sequence `s_{G, x₀, i}` are eventually quasi-polynomial (over `ℚ` and `ℂ`, and of integer
quasi-polynomial type under `intExtend`), and their generating series `G.cumulativeGrowthSeries x₀`
and `G.growthSeries x₀` admit common cyclotomic denominators `(1 - X ^ N) ^ m` over `ℤ[X]` and are
rational formal power series. Also constructs the directed integer ray `directedIntLine` as a
non-strongly-connected `1`-dimensional periodic graph witnessing applicability strictly beyond the
strongly connected class.

## Main declarations

- `WeightedDirectedGraph.exists_common_one_sub_X_pow_mul_growthSeries_eq_coe`,
  `WeightedDirectedGraph.exists_one_sub_X_pow_mul_cumulativeGrowthSeries_eq_coe`,
  `WeightedDirectedGraph.exists_one_sub_X_pow_mul_growthSeries_eq_coe`
- `WeightedDirectedGraph.eventuallyIsQuasiPolynomial_rat_cumulativeGrowth`,
  `WeightedDirectedGraph.eventuallyIsQuasiPolynomial_rat_growthSeq`,
  `WeightedDirectedGraph.eventuallyIsQuasiPolynomial_complex_cumulativeGrowth`,
  `WeightedDirectedGraph.eventuallyIsQuasiPolynomial_complex_growthSeq`
- `WeightedDirectedGraph.isOfIntQuasiPolynomialType_cumulativeGrowth`,
  `WeightedDirectedGraph.isOfIntQuasiPolynomialType_growthSeq`
- `WeightedDirectedGraph.isRational_cumulativeGrowthSeries`,
  `WeightedDirectedGraph.isRational_growthSeries`,
  `WeightedDirectedGraph.isRational_rat_cumulativeGrowthSeries`,
  `WeightedDirectedGraph.isRational_rat_growthSeries`,
  `WeightedDirectedGraph.isRational_complex_cumulativeGrowthSeries`,
  `WeightedDirectedGraph.isRational_complex_growthSeries`
- `WeightedDirectedGraph.directedIntLine`,
  `WeightedDirectedGraph.instIsPeriodicGraphDirectedIntLine`,
  `WeightedDirectedGraph.not_isStronglyConnected_directedIntLine`,
  `WeightedDirectedGraph.exists_nonStronglyConnected_periodicGraph_quasiPolynomialGrowth`

## Source correspondence

- `bound_v12.tex` Section 3.3 (`\label{subsection:CS}`, lines 566–614), `\label{thm:NSMN}`
  ([NSMN21, Theorem 2.2], lines 584–588) and `\label{defi:qp}` (lines 590–614).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open scoped BigOperators
open Finset Polynomial

/-! ### Cyclotomic-Denominator Power Series Closure -/

section CyclotomicDenom

private def HasCyclotomicDenom (F : PowerSeries ℤ) : Prop :=
  ∃ (N m : ℕ) (Q : ℤ[X]), 0 < N ∧
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * F = (Q : PowerSeries ℤ)

private lemma hasCyclotomicDenom_coe (Q : ℤ[X]) : HasCyclotomicDenom (Q : PowerSeries ℤ) :=
  ⟨1, 0, Q, Nat.zero_lt_one, by simp⟩

private lemma hasCyclotomicDenom_zero : HasCyclotomicDenom 0 := by
  simpa using hasCyclotomicDenom_coe 0

private lemma one_sub_X_pow_mul_geom_sum (w k : ℕ) :
    (1 - Polynomial.X ^ w : ℤ[X]) * (∑ j ∈ range k, (Polynomial.X ^ w) ^ j) =
      1 - Polynomial.X ^ (w * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, ← pow_mul, Nat.mul_succ, pow_add, pow_mul]; ring

private lemma hasCyclotomicDenom_upgrade {F : PowerSeries ℤ} {N m : ℕ} {Q : ℤ[X]}
    (hEq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * F = (Q : PowerSeries ℤ))
    (k r : ℕ) :
    ∃ Q' : ℤ[X],
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N * k)) ^ (m + r) * F = (Q' : PowerSeries ℤ) := by
  let geom : ℤ[X] := ∑ j ∈ range k, (Polynomial.X ^ N) ^ j
  have h1 : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N * k)) =
      (1 - PowerSeries.X ^ N) * (geom : PowerSeries ℤ) := by
    simpa [geom] using
      congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ)) (one_sub_X_pow_mul_geom_sum N k).symm
  refine ⟨(1 - Polynomial.X ^ (N * k)) ^ r * geom ^ m * Q, ?_⟩
  calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ (N * k)) ^ (m + r) * F
      = (1 - PowerSeries.X ^ (N * k)) ^ r *
          ((1 - PowerSeries.X ^ N) * (geom : PowerSeries ℤ)) ^ m * F := by
        rw [pow_add, mul_comm ((1 - PowerSeries.X ^ (N * k)) ^ m), h1]
    _ = (1 - PowerSeries.X ^ (N * k)) ^ r * (geom : PowerSeries ℤ) ^ m *
          ((1 - PowerSeries.X ^ N) ^ m * F) := by rw [mul_pow]; ring
    _ = (((1 - Polynomial.X ^ (N * k)) ^ r * geom ^ m * Q : ℤ[X]) : PowerSeries ℤ) := by
        rw [hEq]; push_cast; rfl

private lemma HasCyclotomicDenom.zsmul (c : ℤ) {F : PowerSeries ℤ} (hF : HasCyclotomicDenom F) :
    HasCyclotomicDenom (c • F) := by
  obtain ⟨N, m, Q, hN, hEq⟩ := hF
  refine ⟨N, m, Polynomial.C c * Q, hN, ?_⟩
  rw [mul_smul_comm, hEq]
  ext k
  rw [map_zsmul, smul_eq_mul, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_C_mul]

private lemma HasCyclotomicDenom.add {F₁ F₂ : PowerSeries ℤ}
    (h₁ : HasCyclotomicDenom F₁) (h₂ : HasCyclotomicDenom F₂) :
    HasCyclotomicDenom (F₁ + F₂) := by
  obtain ⟨N₁, m₁, Q₁, hN₁, hEq₁⟩ := h₁
  obtain ⟨N₂, m₂, Q₂, hN₂, hEq₂⟩ := h₂
  obtain ⟨Q₁', hQ₁'⟩ := hasCyclotomicDenom_upgrade hEq₁ N₂ m₂
  obtain ⟨Q₂', hQ₂'⟩ := hasCyclotomicDenom_upgrade hEq₂ N₁ m₁
  rw [Nat.mul_comm N₂ N₁, Nat.add_comm m₂ m₁] at hQ₂'
  exact ⟨N₁ * N₂, m₁ + m₂, Q₁' + Q₂', Nat.mul_pos hN₁ hN₂, by
    rw [mul_add, hQ₁', hQ₂', Polynomial.coe_add]⟩

private lemma hasCyclotomicDenom_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, HasCyclotomicDenom (f i)) :
    HasCyclotomicDenom (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCyclotomicDenom_zero
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coe_finset_prod_poly {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ i ∈ s, (f i : PowerSeries ℤ)) = ((∏ i ∈ s, f i : ℤ[X]) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, ih, Polynomial.coe_mul]

private lemma hasCyclotomicDenom_of_prod_one_sub_X_pow_mul {q : ℕ} {w : Fin q → ℕ}
    (hw : ∀ i : Fin q, 0 < w i) {F : PowerSeries ℤ} {Q : ℤ[X]}
    (hEq : (∏ i : Fin q, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * F =
      (Q : PowerSeries ℤ)) :
    HasCyclotomicDenom F := by
  let N : ℕ := ∏ i : Fin q, w i
  have hN : 0 < N := Finset.prod_pos fun i _ ↦ hw i
  have hdvd : ∀ i : Fin q, ∃ k : ℕ, N = w i * k := fun i ↦
    dvd_iff_exists_eq_mul_right.mp (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
  choose k hk using hdvd
  let geom : Fin q → ℤ[X] := fun i ↦ ∑ j ∈ range (k i), (Polynomial.X ^ w i) ^ j
  have hfactor : ∀ i : Fin q,
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i) * (geom i : PowerSeries ℤ) =
        1 - (PowerSeries.X : PowerSeries ℤ) ^ N := fun i ↦ by
    have h := congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ)) (one_sub_X_pow_mul_geom_sum (w i) (k i))
    simpa [geom, ← hk i] using h
  refine ⟨N, q, (∏ i : Fin q, geom i) * Q, hN, ?_⟩
  have hprod : (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ q =
      (∏ i : Fin q, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) *
        ∏ i : Fin q, (geom i : PowerSeries ℤ) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ q * F
      = (∏ i : Fin q, (geom i : PowerSeries ℤ)) *
          ((∏ i : Fin q, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * F) := by
        rw [hprod]; ring
    _ = (((∏ i : Fin q, geom i) * Q : ℤ[X]) : PowerSeries ℤ) := by
        rw [hEq, Polynomial.coe_mul, coe_finset_prod_poly]

end CyclotomicDenom

/-! ### Positively-Weighted Polynomial Module Hilbert–Serre Induction -/

section HilbertSerre

private lemma smul_eq_constantCoeff_smul_of_X_smul_zero {q : ℕ} {M : Type*} [AddCommGroup M]
    [Module ℚ M] [Module (MvPolynomial (Fin q) ℚ) M]
    [IsScalarTower ℚ (MvPolynomial (Fin q) ℚ) M]
    (hzero : ∀ (i : Fin q) (x : M), (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x = 0)
    (f : MvPolynomial (Fin q) ℚ) (x : M) :
    f • x = MvPolynomial.constantCoeff f • x := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C r =>
    rw [MvPolynomial.constantCoeff_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_smul, map_add, add_smul, ih₁ x, ih₂ x]
  | mul_X f₁ i _ =>
    rw [mul_smul, hzero i x, smul_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, zero_smul]

private lemma moduleFinite_rat_of_all_X_smul_zero {q : ℕ} {M : Type*} [AddCommGroup M]
    [Module ℚ M] [Module (MvPolynomial (Fin q) ℚ) M]
    [IsScalarTower ℚ (MvPolynomial (Fin q) ℚ) M]
    [Module.Finite (MvPolynomial (Fin q) ℚ) M]
    (hzero : ∀ (i : Fin q) (x : M), (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x = 0) :
    Module.Finite ℚ M := by
  have hfg : (⊤ : Submodule (MvPolynomial (Fin q) ℚ) M).FG := Module.Finite.fg_top
  obtain ⟨s, hs⟩ := hfg
  refine ⟨⟨s, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
  have hx : x ∈ Submodule.span (MvPolynomial (Fin q) ℚ) (s : Set M) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact (Submodule.span ℚ (s : Set M)).zero_mem
  | add _ _ _ _ ih₁ ih₂ => exact (Submodule.span ℚ (s : Set M)).add_mem ih₁ ih₂
  | smul f z _ ih =>
    rw [smul_eq_constantCoeff_smul_of_X_smul_zero hzero f z]
    exact (Submodule.span ℚ (s : Set M)).smul_mem _ ih

private lemma decompose_eq_zero_of_lt_shift {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : TauCeti.InternalGrading ℚ M ℕ) {f : M →ₗ[ℚ] M} {w₀ : ℕ}
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece G.piece w₀)
    {d : ℕ} (hd : d < w₀) (y : M) :
    (DirectSum.decompose G.piece (f y) d : M) = 0 := by
  induction y using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous p z =>
    rw [DirectSum.decompose_of_mem_ne G.piece (hf.map_mem z.2) (by omega)]
  | add y₁ y₂ ih₁ ih₂ =>
    rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂,
      add_zero]

private lemma hilbert_serre_step {q : ℕ} {w : Fin q → ℕ} (hw : ∀ i : Fin q, 0 < w i) :
    ∀ (k : ℕ) (_hk : k ≤ q) {M : Type*} [AddCommGroup M] [Module ℚ M]
      [Module (MvPolynomial (Fin q) ℚ) M] [IsScalarTower ℚ (MvPolynomial (Fin q) ℚ) M]
      [Module.Finite (MvPolynomial (Fin q) ℚ) M] (G : TauCeti.InternalGrading ℚ M ℕ),
      (∀ (i : Fin q) (d : ℕ) (x : M), x ∈ G.piece d →
        (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x ∈ G.piece (d + w i)) →
      (∀ (i : Fin q), k ≤ i.val → ∀ x : M,
        (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x = 0) →
      (∀ d : ℕ, Module.Finite ℚ (G.piece d)) ∧
        ∃ Q : ℤ[X],
          (∏ i ∈ (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < k),
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) *
            PowerSeries.mk (fun d ↦ (Module.finrank ℚ (G.piece d) : ℤ)) = (Q : PowerSeries ℤ) := by
  intro k
  induction k with
  | zero =>
    intro _ M _ _ _ _ _ G _ hzero
    have _ : Module.Finite ℚ M :=
      moduleFinite_rat_of_all_X_smul_zero fun i x ↦ hzero i (Nat.zero_le _) x
    have hfin_pieces : ∀ d : ℕ, Module.Finite ℚ (G.piece d) := fun _ ↦ inferInstance
    have hsupp := G.finite_piece_ne_bot
    set D : ℕ := hsupp.toFinset.sup id + 1
    let H : PowerSeries ℤ := PowerSeries.mk fun d ↦ (Module.finrank ℚ (G.piece d) : ℤ)
    refine ⟨hfin_pieces, PowerSeries.trunc D H, ?_⟩
    have hemp : (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < 0) = ∅ := by ext i; simp
    rw [hemp, Finset.prod_empty, one_mul]
    ext d
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hlt
    · rfl
    · have hbot : G.piece d = ⊥ := by
        by_contra hne
        have hle : d ≤ hsupp.toFinset.sup id :=
          Finset.le_sup (f := id) (hsupp.mem_toFinset.mpr hne)
        omega
      simp [hbot]
  | succ k ih =>
    intro hk1 M _ _ _ _ _ G hX hzero
    let R := MvPolynomial (Fin q) ℚ
    let j₀ : Fin q := ⟨k, hk1⟩; let w₀ : ℕ := w j₀; have hw₀ : 0 < w₀ := hw j₀
    let f : M →ₗ[R] M := LinearMap.lsmul R M (MvPolynomial.X j₀)
    have hf : TauCeti.LinearMap.IsHomogeneous f G.piece G.piece w₀ :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun d x hx ↦ hX j₀ d x hx
    have hfQ : TauCeti.LinearMap.IsHomogeneous (f.restrictScalars ℚ) G.piece G.piece w₀ :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun d x hx ↦ hX j₀ d x hx
    let K := LinearMap.ker f; let C := M ⧸ LinearMap.range f
    have _ : Module.Finite R K := .of_fg (IsNoetherian.noetherian K)
    have _ : Module.Finite R C := inferInstance
    let GK := G.ker hf; let GC := G.quotient (LinearMap.range f) hf.isHomogeneous_range
    have hXK : ∀ (i : Fin q) (d : ℕ) (z : K), z ∈ GK.piece d →
        (MvPolynomial.X i : R) • z ∈ GK.piece (d + w i) := fun i d z hz ↦ by
      rw [TauCeti.InternalGrading.mem_ker_piece] at hz ⊢; exact hX i d z.1 hz
    have hXC : ∀ (i : Fin q) (d : ℕ) (y : C), y ∈ GC.piece d →
        (MvPolynomial.X i : R) • y ∈ GC.piece (d + w i) := fun i d y hy ↦ by
      rw [TauCeti.InternalGrading.quotient_piece] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy; exact ⟨(MvPolynomial.X i : R) • x, hX i d x hx, rfl⟩
    have hzeroK : ∀ (i : Fin q), k ≤ i.val → ∀ z : K, (MvPolynomial.X i : R) • z = 0 := by
      intro i hi z; apply Subtype.ext
      rcases eq_or_lt_of_le hi with heq | hlt
      · rw [show i = j₀ from Fin.ext heq.symm]; exact z.2
      · exact hzero i hlt z.1
    have hzeroC : ∀ (i : Fin q), k ≤ i.val → ∀ y : C, (MvPolynomial.X i : R) • y = 0 := by
      intro i hi y; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rcases eq_or_lt_of_le hi with heq | hlt
      · rw [show i = j₀ from Fin.ext heq.symm]; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      · change Submodule.Quotient.mk ((MvPolynomial.X i : R) • x) = 0
        rw [hzero i hlt x, Submodule.Quotient.mk_zero]
    obtain ⟨_, QK, hQK⟩ := ih (Nat.le_of_succ_le hk1) GK hXK hzeroK
    obtain ⟨hfinC, QC, hQC⟩ := ih (Nat.le_of_succ_le hk1) GC hXC hzeroC
    let qmk : M →ₗ[ℚ] C := (LinearMap.range f).mkQ.restrictScalars ℚ
    have hfinC_map : ∀ d : ℕ, Module.Finite ℚ ((G.piece d).map qmk) := fun d ↦ by
      rw [← TauCeti.InternalGrading.quotient_piece G (LinearMap.range f) hf.isHomogeneous_range d]
      exact hfinC d
    have hdimC_map : ∀ d : ℕ,
        Module.finrank ℚ ((G.piece d).map qmk) = Module.finrank ℚ (GC.piece d) := fun d ↦ by
      rw [TauCeti.InternalGrading.quotient_piece]
    have hlt_bij : ∀ d < w₀, Function.Bijective (qmk.submoduleMap (G.piece d)) := by
      intro d hd; refine ⟨fun x₁ x₂ h12 ↦ ?_, LinearMap.submoduleMap_surjective _ _⟩
      have hmk : (LinearMap.range f).mkQ (x₁.1 - x₂.1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h12
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hmk
      apply Subtype.ext; apply sub_eq_zero.mp
      rw [← DirectSum.decompose_of_mem_same G.piece ((G.piece d).sub_mem x₁.2 x₂.2), ← hy]
      exact decompose_eq_zero_of_lt_shift G hfQ hd y
    have hstep_exact : ∀ d' : ℕ, Module.Finite ℚ (G.piece d') →
        Module.Finite ℚ (G.piece (d' + w₀)) ∧
        Module.finrank ℚ (G.piece (d' + w₀)) + Module.finrank ℚ (GK.piece d') =
          Module.finrank ℚ (G.piece d') + Module.finrank ℚ (GC.piece (d' + w₀)) := by
      intro d' hfd'
      let incK : GK.piece d' →ₗ[ℚ] G.piece d' :=
        ⟨⟨fun z ↦ ⟨z.1.1, (TauCeti.InternalGrading.mem_ker_piece G hf).mp z.2⟩, fun _ _ ↦ rfl⟩,
          fun _ _ ↦ rfl⟩
      let fd' : G.piece d' →ₗ[ℚ] G.piece (d' + w₀) :=
        ⟨⟨fun x ↦ ⟨f x.1, hf.map_mem x.2⟩, fun x y ↦ Subtype.ext (map_add f x.1 y.1)⟩,
          fun r x ↦ Subtype.ext ((f.restrictScalars ℚ).map_smul r x.1)⟩
      let qmap : G.piece (d' + w₀) →ₗ[ℚ] (G.piece (d' + w₀)).map qmk :=
        qmk.submoduleMap (G.piece (d' + w₀))
      have hinc_inj : Function.Injective incK := fun z₁ z₂ hz ↦
        Subtype.ext (Subtype.ext (congrArg (fun u : G.piece d' ↦ u.1) hz))
      have hex1 : Function.Exact incK fd' := fun x ↦
        ⟨fun hx ↦ ⟨⟨⟨x.1, congrArg Subtype.val hx⟩,
            (TauCeti.InternalGrading.mem_ker_piece G hf).mpr x.2⟩, rfl⟩,
         fun ⟨z, hz⟩ ↦ Subtype.ext (hz ▸ z.1.2)⟩
      have _ : FiniteDimensional ℚ (G.piece d') := hfd'
      have hdim1 := hex1.rangeRestrict.finrank_eq_add hinc_inj fd'.surjective_rangeRestrict
      have hex2 : Function.Exact (LinearMap.range fd').subtype qmap := fun z ↦ by
        refine ⟨fun hz ↦ ?_, fun ⟨⟨_, x, rfl⟩, hzx⟩ ↦
          hzx ▸ Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x.1, rfl⟩)⟩
        have hmk0 : (LinearMap.range f).mkQ z.1 = 0 := congrArg Subtype.val hz
        obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hmk0
        let yd' : G.piece d' := DirectSum.decompose G.piece y d'
        have hfyd' : f yd'.1 = z.1 := by
          rw [hf.map_decompose d' y, hy, DirectSum.decompose_of_mem_same G.piece z.2]
        exact ⟨⟨fd' yd', LinearMap.mem_range_self fd' yd'⟩, Subtype.ext hfyd'⟩
      have _ : FiniteDimensional ℚ (LinearMap.range fd') := inferInstance
      have _ : FiniteDimensional ℚ ((G.piece (d' + w₀)).map qmk) := hfinC_map (d' + w₀)
      have hfin_next : FiniteDimensional ℚ (G.piece (d' + w₀)) :=
        TauCeti.finiteDimensional_of_exact hex2
      have hdim2 := hex2.finrank_eq_add Subtype.val_injective
        (LinearMap.submoduleMap_surjective _ _)
      rw [hdimC_map (d' + w₀)] at hdim2
      exact ⟨hfin_next, by omega⟩
    have hfinM : ∀ d : ℕ, Module.Finite ℚ (G.piece d) := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        by_cases hlt : d < w₀
        · have _ : Module.Finite ℚ ((G.piece d).map qmk) := hfinC_map d
          exact Module.Finite.equiv (LinearEquiv.ofBijective _ (hlt_bij d hlt)).symm
        · have hd_ge : w₀ ≤ d := Nat.le_of_not_lt hlt
          have hnext := (hstep_exact (d - w₀) (ihd (d - w₀) (by omega))).1
          rwa [Nat.sub_add_cancel hd_ge] at hnext
    let HM : PowerSeries ℤ := PowerSeries.mk fun d ↦ (Module.finrank ℚ (G.piece d) : ℤ)
    let HK : PowerSeries ℤ := PowerSeries.mk fun d ↦ (Module.finrank ℚ (GK.piece d) : ℤ)
    let HC : PowerSeries ℤ := PowerSeries.mk fun d ↦ (Module.finrank ℚ (GC.piece d) : ℤ)
    have hrel : (1 - (PowerSeries.X : PowerSeries ℤ) ^ w₀) * HM =
        HC - (PowerSeries.X : PowerSeries ℤ) ^ w₀ * HK := by
      ext d
      rw [sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hdim := (hstep_exact (d - w₀) (hfinM (d - w₀))).2
        rw [Nat.sub_add_cancel hle] at hdim; omega
      · have hbij_dim := (LinearEquiv.ofBijective _ (hlt_bij d (Nat.lt_of_not_ge hle))).finrank_eq
        rw [hdimC_map d] at hbij_dim; rw [sub_zero, sub_zero, hbij_dim]
    refine ⟨hfinM, QC - Polynomial.X ^ w₀ * QK, ?_⟩
    have hfilt : (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < k + 1) =
        insert j₀ ((Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun h ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inr
        (fun heq ↦ Or.inl (Fin.ext heq)),
        fun h ↦ h.elim (fun hi ↦ hi ▸ Nat.lt_succ_self k) Nat.lt_succ_of_lt⟩
    have hj₀_not : j₀ ∉ (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < k) := by simp [j₀]
    rw [hfilt, Finset.prod_insert hj₀_not]
    set Pk := ∏ i ∈ (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < k),
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)
    calc ((1 - (PowerSeries.X : PowerSeries ℤ) ^ w₀) * Pk) * HM
        = Pk * ((1 - PowerSeries.X ^ w₀) * HM) := by ring
      _ = Pk * HC - PowerSeries.X ^ w₀ * (Pk * HK) := by rw [hrel]; ring
      _ = ((QC - Polynomial.X ^ w₀ * QK : ℤ[X]) : PowerSeries ℤ) := by
          rw [hQC, hQK]; push_cast; rfl

private lemma hilbert_serre_induction {q : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Module (MvPolynomial (Fin q) ℚ) M] [IsScalarTower ℚ (MvPolynomial (Fin q) ℚ) M]
    [Module.Finite (MvPolynomial (Fin q) ℚ) M] (G : TauCeti.InternalGrading ℚ M ℕ)
    (w : Fin q → ℕ) (hw : ∀ i : Fin q, 0 < w i)
    (hX : ∀ (i : Fin q) (d : ℕ) (x : M), x ∈ G.piece d →
      (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x ∈ G.piece (d + w i)) :
    ∃ Q : ℤ[X],
      (∏ i : Fin q, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) *
        PowerSeries.mk (fun d ↦ (Module.finrank ℚ (G.piece d) : ℤ)) = (Q : PowerSeries ℤ) := by
  obtain ⟨_, Q, hQ⟩ :=
    hilbert_serre_step hw q le_rfl G hX fun i hi ↦ absurd hi (not_le_of_gt i.isLt)
  have hfilt : (Finset.univ : Finset (Fin q)).filter (fun i ↦ i.val < q) = Finset.univ := by
    ext i; simp
  rw [hfilt] at hQ
  exact ⟨Q, hQ⟩

end HilbertSerre

/-! ### Gordan Intersection Reduction and Inclusion–Exclusion on `ℕ × L` -/

section GordanAndInclusionExclusion

@[ext]
private structure MonoidMod {L : Type*} [AddCommGroup L] {q : ℕ} (_g : Fin q → ℕ × L)
    (W : Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × L))) where
  val : W

private noncomputable instance instAddCommGroupMonoidMod {L : Type*} [AddCommGroup L] {q : ℕ}
    (g : Fin q → ℕ × L) (W : Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × L))) :
    AddCommGroup (MonoidMod g W) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := MonoidMod.ext (add_assoc _ _ _); zero_add _ := MonoidMod.ext (zero_add _)
  add_zero _ := MonoidMod.ext (add_zero _); nsmul_zero _ := MonoidMod.ext (zero_smul ℕ _)
  nsmul_succ n x := MonoidMod.ext (succ_nsmul x.val n)
  sub_eq_add_neg _ _ := MonoidMod.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := MonoidMod.ext (zero_smul ℤ _)
  zsmul_succ' n x := MonoidMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := MonoidMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := MonoidMod.ext (neg_add_cancel _); add_comm _ _ := MonoidMod.ext (add_comm _ _)

private noncomputable instance instModuleRatMonoidMod {L : Type*} [AddCommGroup L] {q : ℕ}
    (g : Fin q → ℕ × L) (W : Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × L))) :
    Module ℚ (MonoidMod g W) where
  smul r x := ⟨r • x.val⟩; one_smul _ := MonoidMod.ext (one_smul ℚ _)
  mul_smul _ _ _ := MonoidMod.ext (mul_smul _ _ _); smul_zero _ := MonoidMod.ext (smul_zero _)
  smul_add _ _ _ := MonoidMod.ext (smul_add _ _ _); add_smul _ _ _ := MonoidMod.ext (add_smul _ _ _)
  zero_smul _ := MonoidMod.ext (zero_smul ℚ _)

private noncomputable def toMonoidModEquiv {L : Type*} [AddCommGroup L] {q : ℕ} (g : Fin q → ℕ × L)
    (W : Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × L))) : W ≃ₗ[ℚ] MonoidMod g W :=
  ⟨⟨⟨fun x ↦ ⟨x⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma eq_zero_of_mem_closure_of_fst_eq_zero {L : Type*} [AddCommGroup L]
    {S : Finset (ℕ × L)} (hpos : ∀ g ∈ S, 0 < g.1) {m : ℕ × L}
    (hm : m ∈ AddSubmonoid.closure (S : Set (ℕ × L))) (hm0 : m.1 = 0) : m = 0 := by
  induction hm using AddSubmonoid.closure_induction with
  | mem g hg => exact absurd hm0 (hpos g hg).ne'
  | zero => rfl
  | add x y _ _ ihx ihy =>
    change x.1 + y.1 = 0 at hm0
    rw [ihx (by omega), ihy (by omega), add_zero]

private lemma fst_nsmul_prod {L : Type*} [AddCommGroup L] (k : ℕ) (x : ℕ × L) :
    (k • x).1 = k * x.1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Prod.fst_add, ih, Nat.succ_mul]

private lemma fst_sum_prod {ι L : Type*} [AddCommGroup L] (s : Finset ι) (f : ι → ℕ × L) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih => rw [Finset.sum_insert has, Prod.fst_add, ih, Finset.sum_insert has]

private lemma finite_slice_translate_closure {L : Type*} [AddCommGroup L]
    {S : Finset (ℕ × L)} (hpos : ∀ g ∈ S, 0 < g.1) (a : ℕ × L) (d : ℕ) :
    {u : L | ∃ m ∈ AddSubmonoid.closure (S : Set (ℕ × L)), a + m = (d, u)}.Finite := by
  classical
  let box : Finset (S → ℕ) := Fintype.piFinset fun _ : S ↦ Finset.Iic d
  let evalFn : (S → ℕ) → L := fun c ↦ (a + ∑ g : S, c g • g.1).2
  refine (box.finite_toSet.image evalFn).subset fun u ⟨m, hm, ham⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := AddSubmonoid.mem_closure_finset'.mp hm
  have hc_le : ∀ g : S, c g ≤ d := fun g ↦ by
    have h1 := congrArg Prod.fst ham
    rw [Prod.fst_add, fst_sum_prod] at h1
    have hle_sum : (c g • g.1).1 ≤ ∑ x : S, (c x • x.1).1 :=
      Finset.single_le_sum (f := fun x : S ↦ (c x • x.1).1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ g)
    rw [fst_nsmul_prod] at hle_sum
    have hcg : c g ≤ c g * g.1.1 := Nat.le_mul_of_pos_right _ (hpos g.1 g.2)
    omega
  refine ⟨c, Fintype.mem_piFinset.mpr fun g ↦ Finset.mem_Iic.mpr (hc_le g), ?_⟩
  simpa [evalFn] using congrArg Prod.snd ham

private lemma exists_finset_translates_inter_of_nonempty {ι L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] {K : Finset ι} (hK : K.Nonempty)
    (a : ι → ℕ × L) (gen : ι → Finset (ℕ × L))
    (hpos : ∀ j ∈ K, ∀ g ∈ gen j, 0 < g.1) :
    ∃ (B G₀ : Finset (ℕ × L)), (∀ g ∈ G₀, 0 < g.1) ∧
      {z : ℕ × L | ∀ j ∈ K, ∃ m ∈ AddSubmonoid.closure (gen j : Set (ℕ × L)), a j + m = z} =
        {z : ℕ × L | ∃ b ∈ B, ∃ m ∈ AddSubmonoid.closure (G₀ : Set (ℕ × L)), b + m = z} := by
  classical
  let j₀ : K := ⟨hK.choose, hK.choose_spec⟩
  let Idx := Option (Σ j : K, gen j.1)
  let F := Idx → ℕ
  let emb : (ℕ × L) →+ (ℤ × L) :=
    { toFun := fun p ↦ ((p.1 : ℤ), p.2)
      map_zero' := rfl
      map_add' := fun p q ↦ Prod.ext (Nat.cast_add p.1 q.1) rfl }
  have hemb_inj : Function.Injective emb := fun p q hpq ↦ by
    have h1 : (p.1 : ℤ) = (q.1 : ℤ) := congrArg (fun r : ℤ × L ↦ r.1) hpq
    have h2 : p.2 = q.2 := congrArg (fun r : ℤ × L ↦ r.2) hpq
    exact Prod.ext (Nat.cast_injective h1) h2
  let evalNat : K → F →+ (ℕ × L) := fun j ↦
    { toFun := fun x ↦ x none • a j.1 + ∑ g : gen j.1, x (some ⟨j, g⟩) • g.1
      map_zero' := by
        change (0 : ℕ) • a j.1 + ∑ g : gen j.1, (0 : ℕ) • g.1 = 0; simp
      map_add' := fun x y ↦ by
        change (x none + y none) • a j.1 +
            ∑ g : gen j.1, (x (some ⟨j, g⟩) + y (some ⟨j, g⟩)) • g.1 =
          (x none • a j.1 + ∑ g : gen j.1, x (some ⟨j, g⟩) • g.1) +
            (y none • a j.1 + ∑ g : gen j.1, y (some ⟨j, g⟩) • g.1)
        simp only [add_nsmul, Finset.sum_add_distrib]; abel }
  let bL := Module.Free.chooseBasis ℤ L
  let BIdx := Module.Free.ChooseBasisIndex ℤ L
  have _ : Finite BIdx := Module.Finite.finite_basis bL
  let coord : (ℤ × L) →+ (Option BIdx → ℤ) :=
    { toFun := fun p o ↦ o.elim p.1 (fun i ↦ bL.repr p.2 i)
      map_zero' := by ext o; cases o <;> simp
      map_add' := fun p q ↦ by ext o; cases o <;> simp }
  have hcoord_inj : Function.Injective coord := fun p q hpq ↦ by
    refine Prod.ext (congrFun hpq none) (bL.repr.injective ?_)
    ext i; exact congrFun hpq (some i)
  let ψ : (K × Option BIdx) → (F →+ ℤ) := fun jc ↦
    (Pi.evalAddMonoidHom (fun _ ↦ ℤ) jc.2).comp
      (coord.comp (emb.comp (evalNat jc.1) - emb.comp (evalNat j₀)))
  let S_hom : AddSubmonoid F :=
    AddMonoidHom.linearSystemSubmonoid ψ (Empty.elim : Empty → (F →+ ℤ))
  have hmem_Shom : ∀ x : F, x ∈ S_hom ↔ ∀ j : K, evalNat j x = evalNat j₀ x := fun x ↦ by
    rw [AddMonoidHom.mem_linearSystemSubmonoid_iff]
    refine ⟨fun ⟨h, _⟩ j ↦ hemb_inj <| sub_eq_zero.mp <| hcoord_inj ?_,
      fun h ↦ ⟨fun jc ↦ ?_, fun e ↦ Empty.elim e⟩⟩
    · ext o; simpa [ψ] using h (j, o)
    · have hj : emb (evalNat jc.1 x) - emb (evalNat j₀ x) = 0 := by rw [h jc.1, sub_self]
      change coord (emb (evalNat jc.1 x) - emb (evalNat j₀ x)) jc.2 = 0
      rw [hj, map_zero, Pi.zero_apply]
  have hFG_Shom : S_hom.FG := AddMonoidHom.fg_linearSystemSubmonoid ψ _
  let Φ : F →+ (ℕ × (ℕ × L)) :=
    { toFun := fun x ↦ (x none, evalNat j₀ x)
      map_zero' := Prod.ext rfl (map_zero (evalNat j₀))
      map_add' := fun x y ↦ Prod.ext rfl (map_add (evalNat j₀) x y) }
  let P : AddSubmonoid (ℕ × (ℕ × L)) := S_hom.map Φ
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (ℕ × (ℕ × L)),
      AddSubmonoid.closure (Γ : Set (ℕ × (ℕ × L))) = P :=
    AddSubmonoid.isAddFG_iff.mp (hFG_Shom.map Φ)
  let G₀ : Finset (ℕ × L) := (Γ.filter fun p ↦ p.1 = 0 ∧ p.2 ≠ 0).image Prod.snd
  let B : Finset (ℕ × L) := (Γ.filter fun p ↦ p.1 = 1).image Prod.snd
  let M' : AddSubmonoid (ℕ × L) := AddSubmonoid.closure (G₀ : Set (ℕ × L))
  have hP0_mem : ∀ z : ℕ × L, (0, z) ∈ P → ∀ j : K,
      z ∈ AddSubmonoid.closure (gen j.1 : Set (ℕ × L)) := by
    rintro z ⟨x, hxS, hxΦ⟩ j
    have hx0 : x none = 0 := congrArg Prod.fst hxΦ
    have hxz : evalNat j₀ x = z := congrArg Prod.snd hxΦ
    rw [← hxz, ← (hmem_Shom x).mp hxS j]
    dsimp only [evalNat, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hx0, zero_nsmul, zero_add]
    exact sum_mem fun g _ ↦ nsmul_mem (AddSubmonoid.subset_closure g.2) _
  have hG₀_pos : ∀ g ∈ G₀, 0 < g.1 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hpΓ, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpP : (0, p.2) ∈ P := by rw [← hΓ, ← hp1]; exact AddSubmonoid.subset_closure hpΓ
    exact Nat.pos_of_ne_zero fun h0 ↦
      hp2 (eq_zero_of_mem_closure_of_fst_eq_zero (hpos j₀.1 j₀.2) (hP0_mem p.2 hpP j₀) h0)
  have hM'_in_P : ∀ m ∈ M', (0, m) ∈ P := fun m hm ↦
    AddSubmonoid.closure_induction (fun g hg ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hpΓ, hp1, _⟩ := Finset.mem_filter.mp hp
      rw [← hΓ, ← hp1]; exact AddSubmonoid.subset_closure hpΓ)
      P.zero_mem (fun _ _ _ _ ihx ihy ↦ by simpa [Prod.mk_add_mk] using P.add_mem ihx ihy) hm
  have hB_in_P : ∀ b ∈ B, (1, b) ∈ P := fun b hb ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hpΓ, hp1⟩ := Finset.mem_filter.mp hp
    rw [← hΓ, ← hp1]; exact AddSubmonoid.subset_closure hpΓ
  let IK : Set (ℕ × L) :=
    {z : ℕ × L | ∀ j ∈ K, ∃ m ∈ AddSubmonoid.closure (gen j : Set (ℕ × L)), a j + m = z}
  have hP1_iff : ∀ z : ℕ × L, (1, z) ∈ P ↔ z ∈ IK := fun z ↦ by
    constructor
    · rintro ⟨x, hxS, hxΦ⟩ j hj
      have hx1 : x none = 1 := congrArg Prod.fst hxΦ
      have hxz : evalNat ⟨j, hj⟩ x = z :=
        ((hmem_Shom x).mp hxS ⟨j, hj⟩).trans (congrArg Prod.snd hxΦ)
      refine ⟨∑ g : gen j, x (some ⟨⟨j, hj⟩, g⟩) • g.1,
        sum_mem fun g _ ↦ nsmul_mem (AddSubmonoid.subset_closure g.2) _, ?_⟩
      simpa [evalNat, hx1] using hxz
    · intro hz
      have hex : ∀ j : K, ∃ c : gen j.1 → ℕ, a j.1 + ∑ g : gen j.1, c g • g.1 = z := fun j ↦ by
        obtain ⟨m, hm, ham⟩ := hz j.1 j.2
        obtain ⟨c, rfl⟩ := AddSubmonoid.mem_closure_finset'.mp hm
        exact ⟨c, ham⟩
      choose c hc using hex
      let x : F := fun o ↦ o.elim 1 (fun jg ↦ c jg.1 jg.2)
      have hx_eval : ∀ j : K, evalNat j x = z := fun j ↦ by simpa [evalNat, x] using hc j
      exact ⟨x, (hmem_Shom x).mpr fun j ↦ (hx_eval j).trans (hx_eval j₀).symm,
        Prod.ext rfl (hx_eval j₀)⟩
  refine ⟨B, G₀, hG₀_pos, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun ⟨b, hb, m, hm, hbm⟩ ↦ ?_⟩⟩
  · have hpP : (1, z) ∈ AddSubmonoid.closure (Γ : Set (ℕ × (ℕ × L))) :=
      hΓ.symm ▸ (hP1_iff z).mpr hz
    have hdecomp : ∀ p ∈ AddSubmonoid.closure (Γ : Set (ℕ × (ℕ × L))),
        (p.1 = 0 → p.2 ∈ M') ∧ (p.1 = 1 → ∃ b ∈ B, ∃ m ∈ M', b + m = p.2) := by
      intro p hp
      induction hp using AddSubmonoid.closure_induction with
      | mem p hpΓ =>
        refine ⟨fun hp0 ↦ ?_, fun hp1 ↦ ?_⟩
        · by_cases hp2 : p.2 = 0
          · rw [hp2]; exact M'.zero_mem
          · exact AddSubmonoid.subset_closure
              (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpΓ, hp0, hp2⟩, rfl⟩)
        · exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpΓ, hp1⟩, rfl⟩,
            0, M'.zero_mem, add_zero p.2⟩
      | zero => exact ⟨fun _ ↦ M'.zero_mem, fun h ↦ absurd h Nat.zero_ne_one⟩
      | add p₁ p₂ _ _ ih₁ ih₂ =>
        refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
        · change p₁.1 + p₂.1 = 0 at h0
          exact M'.add_mem (ih₁.1 (by omega)) (ih₂.1 (by omega))
        · change p₁.1 + p₂.1 = 1 at h1
          rcases (show (p₁.1 = 1 ∧ p₂.1 = 0) ∨ (p₁.1 = 0 ∧ p₂.1 = 1) by omega) with
            ⟨h10, h01⟩ | ⟨h01, h10⟩
          · obtain ⟨b, hb, m, hm, hbm⟩ := ih₁.2 h10
            exact ⟨b, hb, m + p₂.2, M'.add_mem hm (ih₂.1 h01), by rw [← add_assoc, hbm]; rfl⟩
          · obtain ⟨b, hb, m, hm, hbm⟩ := ih₂.2 h10
            exact ⟨b, hb, p₁.2 + m, M'.add_mem (ih₁.1 h01) hm,
              by change b + (p₁.2 + m) = p₁.2 + p₂.2; rw [← hbm]; abel⟩
    exact (hdecomp (1, z) hpP).2 rfl
  · rw [← hbm, ← hP1_iff]
    simpa [Prod.mk_add_mk] using P.add_mem (hB_in_P b hb) (hM'_in_P m hm)

private lemma aeval_single_monomial {M : Type*} [AddCommMonoid M] {q : ℕ} (g : Fin q → M)
    (e : Fin q →₀ ℕ) :
    MvPolynomial.aeval (fun i : Fin q ↦ AddMonoidAlgebra.single (g i) (1 : ℚ))
      (MvPolynomial.monomial e (1 : ℚ)) =
        AddMonoidAlgebra.single (e.sum fun i c ↦ c • g i) 1 := by
  have hpow : ∀ (i : Fin q) (m : ℕ),
      (AddMonoidAlgebra.single (g i) (1 : ℚ)) ^ m = AddMonoidAlgebra.single (m • g i) 1 := by
    intro i m
    induction m with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ m ihm =>
      rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, add_nsmul, one_nsmul, mul_one]
  induction e using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      one_smul, Finsupp.sum_zero_index, AddMonoidAlgebra.one_def]
  | single_add i c e hie hc0 ih =>
    have hmon : MvPolynomial.monomial (Finsupp.single i c + e) (1 : ℚ) =
        MvPolynomial.X i ^ c * MvPolynomial.monomial e (1 : ℚ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, map_pow, MvPolynomial.aeval_X, hpow i c, ih,
      AddMonoidAlgebra.single_mul_single, mul_one,
      Finsupp.sum_add_index' (fun a ↦ zero_nsmul (g a)) (fun a b₁ b₂ ↦ add_nsmul (g a) b₁ b₂),
      Finsupp.sum_single_index (zero_nsmul (g i))]

private lemma hasCyclotomicDenom_finset_translates {L : Type*} [AddCommGroup L]
    (B G₀ : Finset (ℕ × L)) (hG₀ : ∀ g ∈ G₀, 0 < g.1) :
    HasCyclotomicDenom (PowerSeries.mk fun d ↦
      ({u : L | ∃ b ∈ B, ∃ m ∈ AddSubmonoid.closure (G₀ : Set (ℕ × L)),
        b + m = (d, u)}.ncard : ℤ)) := by
  classical
  let q := G₀.card; let eG : Fin q ≃ G₀ := G₀.equivFin.symm
  let g : Fin q → ℕ × L := fun i ↦ (eG i).1; let w : Fin q → ℕ := fun i ↦ (g i).1
  have hw : ∀ i : Fin q, 0 < w i := fun i ↦ hG₀ (g i) (eG i).2
  have hrange_g : Set.range g = (G₀ : Set (ℕ × L)) := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eG i).2, fun hx ↦ ⟨eG.symm ⟨x, hx⟩, by simp [g]⟩⟩
  let M' : AddSubmonoid (ℕ × L) := AddSubmonoid.closure (G₀ : Set (ℕ × L))
  let I : Set (ℕ × L) := {z : ℕ × L | ∃ b ∈ B, ∃ m ∈ M', b + m = z}
  have hI_add : ∀ (i : Fin q) {z : ℕ × L}, z ∈ I → g i + z ∈ I := by
    rintro i z ⟨b, hb, m, hm, rfl⟩
    exact ⟨b, hb, g i + m, M'.add_mem (AddSubmonoid.subset_closure (eG i).2) hm, by abel⟩
  let A := AddMonoidAlgebra ℚ (ℕ × L); let fstHom : (ℕ × L) →+ ℕ := AddMonoidHom.fst ℕ L
  let 𝒜 : ℕ → Submodule ℚ A := AddMonoidAlgebra.gradeBy ℚ fstHom
  let GA : TauCeti.InternalGrading ℚ A ℕ := TauCeti.InternalGrading.ofDecomposition 𝒜
  let W : Submodule ℚ A := AddMonoidAlgebra.supported ℚ ℚ I
  have hW_span : W = Submodule.span ℚ ((fun z ↦ AddMonoidAlgebra.single z (1 : ℚ)) '' I) :=
    AddMonoidAlgebra.supported_eq_span_single ℚ I
  have hW_hom : DirectSum.SetLike.IsHomogeneous GA.piece W := by
    rw [hW_span]; refine GA.isHomogeneous_span _ fun _ ⟨z, _, hz⟩ ↦ ⟨z.1, ?_⟩
    rw [← hz, TauCeti.InternalGrading.ofDecomposition_piece]
    exact AddMonoidAlgebra.single_mem_gradeBy fstHom z (1 : ℚ)
  let φ : MvPolynomial (Fin q) ℚ →ₐ[ℚ] A :=
    MvPolynomial.aeval (fun i : Fin q ↦ AddMonoidAlgebra.single (g i) (1 : ℚ))
  have hmul_X_mem : ∀ (i : Fin q) {x : A}, x ∈ W →
      AddMonoidAlgebra.single (g i) (1 : ℚ) * x ∈ W := by
    intro i x hx; rw [hW_span] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨z, hz, rfl⟩; rw [AddMonoidAlgebra.single_mul_single, one_mul]
      exact Submodule.subset_span ⟨g i + z, hI_add i hz, rfl⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  have hφ_mem : ∀ (f : MvPolynomial (Fin q) ℚ) {x : A}, x ∈ W → φ f * x ∈ W := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C r =>
      intro x hx; have hCr : φ (MvPolynomial.C r) * x = r • x := by
        dsimp only [φ]; rw [MvPolynomial.aeval_C, ← Algebra.smul_def]
      exact hCr ▸ W.smul_mem r hx
    | add _ _ ih₁ ih₂ => intro x hx; rw [map_add, add_mul]; exact W.add_mem (ih₁ hx) (ih₂ hx)
    | mul_X f₁ i ih =>
      intro x hx; rw [map_mul, show φ (MvPolynomial.X i) = AddMonoidAlgebra.single (g i) (1 : ℚ)
        from MvPolynomial.aeval_X _ i, mul_comm (φ f₁), mul_assoc]
      exact hmul_X_mem i (ih hx)
  let _ : Module (MvPolynomial (Fin q) ℚ) (MonoidMod g W) :=
    { smul := fun f x ↦ ⟨⟨φ f * x.val.1, hφ_mem f x.val.2⟩⟩
      one_smul := fun x ↦ MonoidMod.ext (Subtype.ext (by
        change φ 1 * x.val.1 = x.val.1; rw [map_one, one_mul]))
      mul_smul := fun f₁ f₂ x ↦ MonoidMod.ext (Subtype.ext (by
        change φ (f₁ * f₂) * x.val.1 = φ f₁ * (φ f₂ * x.val.1); rw [map_mul, mul_assoc]))
      smul_zero := fun f ↦ MonoidMod.ext (Subtype.ext (mul_zero (φ f)))
      smul_add := fun f x y ↦ MonoidMod.ext (Subtype.ext (mul_add (φ f) x.val.1 y.val.1))
      add_smul := fun f₁ f₂ x ↦ MonoidMod.ext (Subtype.ext (by
        change φ (f₁ + f₂) * x.val.1 = φ f₁ * x.val.1 + φ f₂ * x.val.1; rw [map_add, add_mul]))
      zero_smul := fun x ↦ MonoidMod.ext (Subtype.ext (by
        change φ 0 * x.val.1 = 0; rw [map_zero, zero_mul])) }
  have _ : IsScalarTower ℚ (MvPolynomial (Fin q) ℚ) (MonoidMod g W) :=
    ⟨fun r f x ↦ MonoidMod.ext (Subtype.ext <| by
      change φ (r • f) * x.val.1 = r • (φ f * x.val.1); rw [map_smul, smul_mul_assoc])⟩
  have _ : Module.Finite (MvPolynomial (Fin q) ℚ) (MonoidMod g W) := by
    let genB : Finset (MonoidMod g W) := B.attach.image fun b ↦
      ⟨⟨AddMonoidAlgebra.single b.1 1, by
        rw [hW_span]
        exact Submodule.subset_span ⟨b.1, ⟨b.1, b.2, 0, M'.zero_mem, add_zero _⟩, rfl⟩⟩⟩
    refine ⟨⟨genB, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
    suffices hspan : ∀ y : A,
        y ∈ Submodule.span ℚ ((fun z ↦ AddMonoidAlgebra.single z (1 : ℚ)) '' I) →
        ∀ hy : y ∈ W, (⟨⟨y, hy⟩⟩ : MonoidMod g W) ∈
          Submodule.span (MvPolynomial (Fin q) ℚ) (genB : Set (MonoidMod g W)) from
      hspan x.val.1 (hW_span ▸ x.val.2) x.val.2
    intro y hy; induction hy using Submodule.span_induction with
    | mem _ hyI =>
      rcases hyI with ⟨z, ⟨b, hbB, m, hmM', hbm⟩, rfl⟩; intro hzW
      have hm_range : m ∈ AddSubmonoid.closure (Set.range g) :=
        hrange_g.symm ▸ (hmM' : m ∈ AddSubmonoid.closure (G₀ : Set (ℕ × L)))
      obtain ⟨e, rfl⟩ := AddSubmonoid.mem_closure_range_iff.mp hm_range
      let bElem : MonoidMod g W := ⟨⟨AddMonoidAlgebra.single b 1, by
        rw [hW_span]; exact Submodule.subset_span ⟨b, ⟨b, hbB, 0, M'.zero_mem, add_zero b⟩, rfl⟩⟩⟩
      have hb_mem : bElem ∈ genB := Finset.mem_image.mpr ⟨⟨b, hbB⟩, Finset.mem_attach _ _, rfl⟩
      have hsmul : (MvPolynomial.monomial e (1 : ℚ)) • bElem =
          ⟨⟨AddMonoidAlgebra.single z 1, hzW⟩⟩ := MonoidMod.ext <| Subtype.ext <| by
        change φ (MvPolynomial.monomial e 1) * AddMonoidAlgebra.single b 1 = _
        rw [aeval_single_monomial, AddMonoidAlgebra.single_mul_single, one_mul, add_comm, hbm]
      exact hsmul ▸ Submodule.smul_mem _ _ (Submodule.subset_span hb_mem)
    | zero => intro _; exact Submodule.zero_mem _
    | add _ _ hy₁ hy₂ ih₁ ih₂ =>
      intro _; exact Submodule.add_mem _ (ih₁ (hW_span ▸ hy₁)) (ih₂ (hW_span ▸ hy₂))
    | smul r y hy ih =>
      intro hry; have hyW : y ∈ W := hW_span ▸ hy
      have hr : (⟨⟨r • y, hry⟩⟩ : MonoidMod g W) =
          (MvPolynomial.C r : MvPolynomial (Fin q) ℚ) • (⟨⟨y, hyW⟩⟩ : MonoidMod g W) :=
        MonoidMod.ext <| Subtype.ext <| by
          change r • y = φ (MvPolynomial.C r) * y
          dsimp only [φ]; rw [MvPolynomial.aeval_C, Algebra.smul_def]
      rw [hr]; exact Submodule.smul_mem _ _ (ih hyW)
  let GW₀ := GA.submodule W hW_hom; let eMod := toMonoidModEquiv g W; let GW := GW₀.map eMod
  have hX_hom : ∀ (i : Fin q) (d : ℕ) (x : MonoidMod g W), x ∈ GW.piece d →
      (MvPolynomial.X i : MvPolynomial (Fin q) ℚ) • x ∈ GW.piece (d + w i) := by
    intro i d x hx
    rw [TauCeti.InternalGrading.mem_map_piece_iff, TauCeti.InternalGrading.mem_submodule_piece,
      TauCeti.InternalGrading.ofDecomposition_piece] at hx ⊢
    have hprod : AddMonoidAlgebra.single (g i) (1 : ℚ) * x.val.1 ∈ 𝒜 (d + w i) := by
      rw [Nat.add_comm]
      exact SetLike.mul_mem_graded (AddMonoidAlgebra.single_mem_gradeBy fstHom (g i) (1 : ℚ)) hx
    change φ (MvPolynomial.X i) * x.val.1 ∈ 𝒜 (d + w i)
    rwa [show φ (MvPolynomial.X i) = AddMonoidAlgebra.single (g i) (1 : ℚ) from
      MvPolynomial.aeval_X _ i]
  obtain ⟨Q, hQ⟩ := hilbert_serre_induction GW w hw hX_hom
  have hdim_eq : ∀ d : ℕ, Module.finrank ℚ (GW.piece d) = {u : L | (d, u) ∈ I}.ncard := fun d ↦ by
    have hmap0 : (GW₀.piece d).map W.subtype =
        AddMonoidAlgebra.supported ℚ ℚ (I ∩ {z : ℕ × L | z.1 = d}) := by
      ext y; simp only [GW₀, GA, TauCeti.InternalGrading.submodule_piece,
        TauCeti.InternalGrading.ofDecomposition_piece, Submodule.mem_map, Submodule.mem_comap,
        LinearMap.coe_restrictScalars, Submodule.coe_subtype, 𝒜,
        AddMonoidAlgebra.gradeBy_eq_supported, W]
      exact ⟨fun ⟨⟨_, hy'I⟩, hy'd, hy'eq⟩ ↦ hy'eq ▸ Set.subset_inter hy'I hy'd,
        fun hy ↦ ⟨⟨y, hy.trans Set.inter_subset_left⟩, hy.trans Set.inter_subset_right, rfl⟩⟩
    have h01 : Module.finrank ℚ (GW.piece d) = Module.finrank ℚ (GW₀.piece d) := by
      rw [TauCeti.InternalGrading.map_piece]
      exact (Submodule.equivMapOfInjective eMod.toLinearMap eMod.injective
        (GW₀.piece d)).finrank_eq.symm
    have h1 : Module.finrank ℚ (GW₀.piece d) =
        Module.finrank ℚ (AddMonoidAlgebra.supported ℚ ℚ (I ∩ {z : ℕ × L | z.1 = d})) := by
      rw [← hmap0]
      exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (GW₀.piece d)).finrank_eq
    rw [h01, h1, (AddMonoidAlgebra.supportedEquivFinsupp (I ∩ {z : ℕ × L | z.1 = d})).finrank_eq,
      Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne, Set.ncard_def]
    refine Nat.card_congr
      { toFun := fun z ↦ ⟨z.1.2, (Prod.ext z.2.2.symm rfl : (d, z.1.2) = z.1) ▸ z.2.1⟩
        invFun := fun u ↦ ⟨(d, u.1), u.2, rfl⟩
        left_inv := fun z ↦ Subtype.ext (Prod.ext z.2.2.symm rfl)
        right_inv := fun _ ↦ rfl }
  simp_rw [hdim_eq] at hQ
  exact hasCyclotomicDenom_of_prod_one_sub_X_pow_mul hw hQ

private lemma hasCyclotomicDenom_biUnion_translates {ι L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] (J : Finset ι) (a : ι → ℕ × L)
    (gen : ι → Finset (ℕ × L)) (hpos : ∀ j ∈ J, ∀ g ∈ gen j, 0 < g.1) :
    HasCyclotomicDenom (PowerSeries.mk fun d ↦
      ({u : L | ∃ j ∈ J, ∃ m ∈ AddSubmonoid.closure (gen j : Set (ℕ × L)),
        a j + m = (d, u)}.ncard : ℤ)) := by
  classical
  let U : ι → Set (ℕ × L) := fun j ↦
    {z : ℕ × L | ∃ m ∈ AddSubmonoid.closure (gen j : Set (ℕ × L)), a j + m = z}
  have hfinU : ∀ j ∈ J, ∀ d : ℕ, {u : L | (d, u) ∈ U j}.Finite :=
    fun j hj d ↦ finite_slice_translate_closure (hpos j hj) (a j) d
  let Fd : ℕ → ι → Finset L := fun d j ↦
    if hj : j ∈ J then (hfinU j hj d).toFinset else ∅
  have hFd_mem : ∀ {d : ℕ} {j : ι} (hj : j ∈ J) {u : L}, u ∈ Fd d j ↔ (d, u) ∈ U j := by
    intro d j hj u; dsimp only [Fd]; split_ifs; simp
  have hpie : PowerSeries.mk (fun d ↦
      ({u : L | ∃ j ∈ J, (d, u) ∈ U j}.ncard : ℤ)) =
      ∑ K : J.powerset.filter (·.Nonempty),
        ((-1 : ℤ) ^ (#K.1 + 1)) • PowerSeries.mk (fun d ↦
          ({u : L | ∀ j ∈ K.1, (d, u) ∈ U j}.ncard : ℤ)) := by
    ext d
    rw [PowerSeries.coeff_mk, map_sum]
    have hbiU_set : ((J.biUnion (Fd d) : Finset L) : Set L) = {u : L | ∃ j ∈ J, (d, u) ∈ U j} := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj, hu⟩ ↦ ⟨j, hj, (hFd_mem hj).mp hu⟩,
        fun ⟨j, hj, hu⟩ ↦ ⟨j, hj, (hFd_mem hj).mpr hu⟩⟩
    have hcard_union : ({u : L | ∃ j ∈ J, (d, u) ∈ U j}.ncard : ℤ) = #(J.biUnion (Fd d)) := by
      rw [← hbiU_set, Set.ncard_coe_finset]
    rw [hcard_union, Finset.inclusion_exclusion_card_biUnion J (Fd d)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hKsub : K.1 ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp K.2).1
    have hKne : K.1.Nonempty := (Finset.mem_filter.mp K.2).2
    have hinf_set : ((K.1.inf' hKne (Fd d) : Finset L) : Set L) =
        {u : L | ∀ j ∈ K.1, (d, u) ∈ U j} := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_inf', Set.mem_ofPred_eq]
      exact ⟨fun h j hj ↦ (hFd_mem (hKsub hj)).mp (h j hj),
        fun h j hj ↦ (hFd_mem (hKsub hj)).mpr (h j hj)⟩
    have hcard_inter : ({u : L | ∀ j ∈ K.1, (d, u) ∈ U j}.ncard : ℤ) =
        #(K.1.inf' hKne (Fd d)) := by
      rw [← hinf_set, Set.ncard_coe_finset]
    rw [map_zsmul, PowerSeries.coeff_mk, hcard_inter, smul_eq_mul]
  change HasCyclotomicDenom (PowerSeries.mk fun d ↦ ({u : L | ∃ j ∈ J, (d, u) ∈ U j}.ncard : ℤ))
  rw [hpie]
  refine hasCyclotomicDenom_sum _ _ fun K _ ↦ ?_
  have hKsub : K.1 ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp K.2).1
  have hKne : K.1.Nonempty := (Finset.mem_filter.mp K.2).2
  obtain ⟨B, G₀, hG₀, hIK_eq⟩ := exists_finset_translates_inter_of_nonempty hKne a gen
    (fun j hj ↦ hpos j (hKsub hj))
  refine HasCyclotomicDenom.zsmul _ ?_
  have hseries_eq : (PowerSeries.mk fun d ↦ ({u : L | ∀ j ∈ K.1, (d, u) ∈ U j}.ncard : ℤ)) =
      PowerSeries.mk fun d ↦
        ({u : L | ∃ b ∈ B, ∃ m ∈ AddSubmonoid.closure (G₀ : Set (ℕ × L)),
          b + m = (d, u)}.ncard : ℤ) := by
    congr 1; ext d; congr 1; congr 1; ext u; exact Set.ext_iff.mp hIK_eq (d, u)
  rw [hseries_eq]
  exact hasCyclotomicDenom_finset_translates B G₀ hG₀

end GordanAndInclusionExclusion

/-! ### Walkable-Pair Semilinear Decomposition of Periodic Graph Orbit Balls -/

namespace WeightedDirectedGraph

section OrbitWalkDecomposition

private lemma finset_sum_single_apply {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (x : α) : (∑ c ∈ S, Finsupp.single c (f c)) x = if x ∈ S then f x else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hxa : x = a
    · subst hxa; simp [has]
    · simp [hxa]

private lemma support_sum_single_one {α : Type*} (S : Finset α) :
    (∑ c ∈ S, Finsupp.single c (1 : ℕ)).support = S := by
  classical
  ext x; rw [Finsupp.mem_support_iff, finset_sum_single_apply S (fun _ ↦ 1) x]
  by_cases hx : x ∈ S <;> simp [hx]

private lemma support_sum_single_succ {α : Type*} (S : Finset α) (b : α → ℕ) :
    (∑ c ∈ S, Finsupp.single c (1 + b c)).support = S := by
  classical
  ext x; rw [Finsupp.mem_support_iff, finset_sum_single_apply S (fun c ↦ 1 + b c) x]
  by_cases hx : x ∈ S <;> simp [hx]

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}

private lemma chainWeight_finsupp_cycles [G.IsPeriodicGraph L n]
    (a : (G.quotientGraph L).cycles →₀ ℕ) :
    (G.quotientGraph L).chainWeight (a.sum fun c k ↦ (k : ℤ) • c.1.toChain) =
      ∑ c ∈ a.support, ((a c * c.1.weight : ℕ) : ℤ) := by
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_zsmul, chainWeight_toChain, smul_eq_mul, Nat.cast_mul]

private lemma homologyMap_finsupp_cycles [G.IsPeriodicGraph L n]
    (a : (G.quotientGraph L).cycles →₀ ℕ) :
    G.homologyMap L ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain,
      (G.quotientGraph L).cycle_sum_mem_homology1 a⟩ =
      ∑ c ∈ a.support, a c • G.cycleDisplacement L c.1
        (((G.quotientGraph L).mem_cycles c.1).mp c.2) := by
  have hsub : (⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain,
      (G.quotientGraph L).cycle_sum_mem_homology1 a⟩ : (G.quotientGraph L).homology1) =
      ∑ c ∈ a.support, a c •
        (⟨c.1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle
          (((G.quotientGraph L).mem_cycles c.1).mp c.2)⟩ :
          (G.quotientGraph L).homology1) := by
    apply Subtype.ext
    change a.sum (fun c k ↦ (k : ℤ) • c.1.toChain) =
      (G.quotientGraph L).homology1.subtype (∑ c ∈ a.support, _)
    rw [map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_nsmul, natCast_zsmul]; rfl
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_nsmul, G.cycleDisplacement_def]

private lemma mem_closure_insert_one_zero {α : Type*} (S : Finset α) (w : α → ℕ) (v : α → L)
    {m : ℕ × L}
    (hm : m ∈ AddSubmonoid.closure
      (insert ((1, 0) : ℕ × L) ((fun c ↦ (w c, v c)) '' (S : Set α)))) :
    ∃ (k₀ : ℕ) (b : α → ℕ), m = (k₀ + ∑ c ∈ S, b c * w c, ∑ c ∈ S, b c • v c) := by
  classical
  induction hm using AddSubmonoid.closure_induction with
  | mem g hg =>
    rcases Set.mem_insert_iff.mp hg with rfl | ⟨c₀, hc₀, rfl⟩
    · exact ⟨1, fun _ ↦ 0, by simp⟩
    · have hcS : c₀ ∈ S := Finset.mem_coe.mp hc₀
      exact ⟨0, fun c ↦ if c = c₀ then 1 else 0, Prod.ext (by simp [hcS]) (by simp [hcS])⟩
  | zero => exact ⟨0, fun _ ↦ 0, Prod.ext (by simp) (by simp)⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, b₁, rfl⟩ := ih₁; obtain ⟨k₂, b₂, rfl⟩ := ih₂
    refine ⟨k₁ + k₂, fun c ↦ b₁ c + b₂ c, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, add_mul, Finset.sum_add_distrib]; ring
    · simp only [Prod.snd_add, add_nsmul, Finset.sum_add_distrib]

private lemma hasCyclotomicDenom_orbit_ball_series [hG : G.IsPeriodicGraph L n] (x₀ v_r : V) :
    HasCyclotomicDenom (PowerSeries.mk fun d ↦
      ({u : L | G.edist x₀ (u +ᵥ v_r) ≤ (d : ℕ∞)}.ncard : ℤ)) := by
  classical
  have _ : Module.Free ℤ L := hG.free_lattice; have _ : Module.Finite ℤ L := hG.finite_lattice
  have _ : Finite (QuotVertex L V) := hG.finite_quotient_vertex
  have _ : Finite (QuotEdge L E) := hG.finite_quotient_edge
  let Q := G.quotientGraph L
  let PathSub := {q₀ : Q.Walk //
    q₀.IsPath ∧ q₀.src = quotVertexMk L x₀ ∧ q₀.tgt = quotVertexMk L v_r}
  have hfin_paths : {q₀ : Q.Walk |
      q₀.IsPath ∧ q₀.src = quotVertexMk L x₀ ∧ q₀.tgt = quotVertexMk L v_r}.Finite :=
    Q.finite_setOf_isPath.subset fun _ h ↦ h.1
  have _ : Finite PathSub := hfin_paths.to_subtype; let _ : Fintype PathSub := Fintype.ofFinite _
  have _ : Finite Q.cycles := Q.finite_cycles.to_subtype
  let _ : Fintype Q.cycles := Fintype.ofFinite Q.cycles
  let J := ((Finset.univ : Finset PathSub) ×ˢ (Finset.univ : Finset (Finset Q.cycles))).filter
    fun p ↦ Q.IsWalkablePair p.1.1 (∑ c ∈ p.2, Finsupp.single c 1)
  let cDisp : Q.cycles → L := fun c ↦ G.cycleDisplacement L c.1 ((Q.mem_cycles c.1).mp c.2)
  have horb_lift : ∀ q₀ : PathSub,
      quotVertexMk L v_r = quotVertexMk L (G.liftWalk L q₀.1 x₀ q₀.2.2.1).tgt := fun q₀ ↦ by
    have htgt := congrArg Walk.tgt (G.toQuotient_liftWalk q₀.1 x₀ q₀.2.2.1)
    rw [Walk.toQuotient_tgt] at htgt; exact q₀.2.2.2.symm.trans htgt.symm
  let uBase : PathSub → L := fun q₀ ↦ orbitSub L (horb_lift q₀)
  have huBase_vadd : ∀ q₀ : PathSub, uBase q₀ +ᵥ v_r = (G.liftWalk L q₀.1 x₀ q₀.2.2.1).tgt :=
    fun q₀ ↦ orbitSub_vadd (horb_lift q₀)
  let basePt : PathSub × Finset Q.cycles → ℕ × L := fun p ↦
    (p.1.1.weight + ∑ c ∈ p.2, c.1.weight, uBase p.1 + ∑ c ∈ p.2, cDisp c)
  let genSet : PathSub × Finset Q.cycles → Finset (ℕ × L) := fun p ↦
    insert (1, 0) (p.2.image fun c ↦ (c.1.weight, cDisp c))
  have hgen_pos : ∀ j ∈ J, ∀ g ∈ genSet j, 0 < g.1 := by
    intro j _ g hg; rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact Nat.zero_lt_one
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hg'; exact ((Q.mem_cycles c.1).mp c.2).weight_pos
  have hiff : ∀ (d : ℕ) (u : L), G.edist x₀ (u +ᵥ v_r) ≤ (d : ℕ∞) ↔
      ∃ j ∈ J, ∃ m ∈ AddSubmonoid.closure (genSet j : Set (ℕ × L)),
        basePt j + m = (d, u) := by
    intro d u; constructor
    · intro hed
      obtain ⟨w₀, hw₀⟩ :=
        ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hed)
      have hw₀_le : w₀ ≤ d := Nat.cast_le.mp (hw₀ ▸ hed)
      obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe hw₀.symm
      let q' : Q.Walk := p.toQuotient L
      have hq'_src : q'.src = quotVertexMk L x₀ := by simp [q', hps]
      have hq'_tgt : q'.tgt = quotVertexMk L v_r := by simp [q', hpt]
      obtain ⟨q₀, a, hwalk, hq₀_src, hq₀_tgt, -, -, hq'_chain, -⟩ :=
        Q.exists_walkablePair_of_walk q'
      let q₀Sub : PathSub := ⟨q₀, hwalk.1, hq₀_src.trans hq'_src, hq₀_tgt.trans hq'_tgt⟩
      let S : Finset Q.cycles := a.support
      have hwalkS : Q.IsWalkablePair q₀ (∑ c ∈ S, Finsupp.single c 1) :=
        hwalk.of_support_eq (support_sum_single_one S).symm
      have hjJ : (q₀Sub, S) ∈ J :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hwalkS⟩
      let p₀ := G.liftWalk L q₀ x₀ q₀Sub.2.2.1
      let zHom : Q.homology1 :=
        ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain, Q.cycle_sum_mem_homology1 a⟩
      obtain ⟨hp_tgt, hp_w⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add
        (p := p₀) (p' := p) ((G.src_liftWalk q₀ x₀ q₀Sub.2.2.1).trans hps.symm)
        (by rw [G.toQuotient_liftWalk, hq'_tgt, q₀Sub.2.2.2]) zHom
        (by rw [G.toQuotient_liftWalk]; exact hq'_chain)
      rw [G.weight_liftWalk, G.chainWeight_finsupp_cycles L a] at hp_w
      have hp_w_nat : p.weight = q₀.weight + ∑ c ∈ S, a c * c.1.weight := by exact_mod_cast hp_w
      rw [G.homologyMap_finsupp_cycles L a, ← huBase_vadd q₀Sub, ← add_vadd, hpt] at hp_tgt
      have hu_eq : u = uBase q₀Sub + ∑ c ∈ S, a c • cDisp c := by
        have hfix : ((∑ c ∈ S, a c • cDisp c + uBase q₀Sub) - u) +ᵥ (u +ᵥ v_r) = u +ᵥ v_r := by
          rw [sub_eq_add_neg, add_vadd, neg_vadd_vadd, ← hp_tgt]
        rw [← sub_eq_zero.mp (hG.free_vadd_vertex _ _ hfix), add_comm]
      let m : ℕ × L := (d - p.weight) • ((1, 0) : ℕ × L) +
        ∑ c ∈ S, (a c - 1) • (c.1.weight, cDisp c)
      have hm_mem : m ∈ AddSubmonoid.closure (genSet (q₀Sub, S) : Set (ℕ × L)) :=
        AddSubmonoid.add_mem _
          (nsmul_mem (AddSubmonoid.subset_closure (Finset.mem_insert_self _ _)) _)
          (sum_mem fun c hc ↦ nsmul_mem (AddSubmonoid.subset_closure <| Finset.mem_insert_of_mem <|
            Finset.mem_image.mpr ⟨c, hc, rfl⟩) _)
      refine ⟨(q₀Sub, S), hjJ, m, hm_mem, Prod.ext ?_ ?_⟩
      · have hsplit_w : ∑ c ∈ S, c.1.weight + ∑ c ∈ S, (a c - 1) * c.1.weight =
            ∑ c ∈ S, a c * c.1.weight := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hac : 1 ≤ a c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
          calc c.1.weight + (a c - 1) * c.1.weight = (1 + (a c - 1)) * c.1.weight := by ring
            _ = a c * c.1.weight := by rw [Nat.add_sub_cancel' hac]
        have hm1 : m.1 = (d - p.weight) + ∑ c ∈ S, (a c - 1) * c.1.weight := by
          dsimp only [m]; rw [Prod.fst_add, fst_nsmul_prod, mul_one, fst_sum_prod]; rfl
        have hle_d : p.weight ≤ d := hpw ▸ hw₀_le
        dsimp only [basePt]; change (q₀.weight + ∑ c ∈ S, c.1.weight) + m.1 = d
        rw [hm1]; omega
      · have hsplit_u : ∑ c ∈ S, cDisp c + ∑ c ∈ S, (a c - 1) • cDisp c =
            ∑ c ∈ S, a c • cDisp c := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hac : 1 ≤ a c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
          conv_lhs => arg 1; rw [← one_nsmul (cDisp c)]
          rw [← add_nsmul, Nat.add_sub_cancel' hac]
        have hm2 : m.2 = ∑ c ∈ S, (a c - 1) • cDisp c := by dsimp only [m]; simp [Prod.snd_sum]
        dsimp only [basePt]; rw [Prod.snd_add, hm2, add_assoc, hsplit_u, hu_eq]
    · rintro ⟨j, hjJ, m, hm, hjm⟩
      have hwalkS : Q.IsWalkablePair j.1.1 (∑ c ∈ j.2, Finsupp.single c 1) :=
        (Finset.mem_filter.mp hjJ).2
      obtain ⟨k₀, b, rfl⟩ := mem_closure_insert_one_zero (L := L) j.2 (fun c ↦ c.1.weight) cDisp
        (by simpa [genSet] using hm)
      let a : Q.cycles →₀ ℕ := ∑ c ∈ j.2, Finsupp.single c (1 + b c)
      have ha_supp : a.support = j.2 := support_sum_single_succ j.2 b
      have ha_apply : ∀ c ∈ j.2, a c = 1 + b c := fun c hc ↦ by
        dsimp only [a]; rw [finset_sum_single_apply j.2 (fun x ↦ 1 + b x) c]; simp [hc]
      have hwalk_a : Q.IsWalkablePair j.1.1 a :=
        hwalkS.of_support_eq ((support_sum_single_one j.2).trans ha_supp.symm)
      obtain ⟨_, q', hq'_src, hq'_tgt, hq'_chain⟩ := hwalk_a
      have hq'x₀ : q'.src = quotVertexMk L x₀ := hq'_src.trans j.1.2.2.1
      let p₀ := G.liftWalk L j.1.1 x₀ j.1.2.2.1
      let p' := G.liftWalk L q' x₀ hq'x₀
      let zHom : Q.homology1 :=
        ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain, Q.cycle_sum_mem_homology1 a⟩
      obtain ⟨hp'_tgt, hp'_w⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add
        (p := p₀) (p' := p') ((G.src_liftWalk _ x₀ _).trans (G.src_liftWalk _ x₀ _).symm)
        (by rw [G.toQuotient_liftWalk, G.toQuotient_liftWalk, hq'_tgt]) zHom
        (by rw [G.toQuotient_liftWalk, G.toQuotient_liftWalk]; exact hq'_chain)
      rw [G.weight_liftWalk j.1.1 x₀ j.1.2.2.1, G.chainWeight_finsupp_cycles L a, ha_supp] at hp'_w
      rw [G.homologyMap_finsupp_cycles L a, ha_supp, ← huBase_vadd j.1, ← add_vadd] at hp'_tgt
      have hp'_tgt_u : p'.tgt = u +ᵥ v_r := by
        have hu_eq := (congrArg Prod.snd hjm).symm
        dsimp only [basePt] at hu_eq; rw [Prod.snd_add] at hu_eq
        have hsum_u : ∑ c ∈ j.2, a c • cDisp c =
            ∑ c ∈ j.2, cDisp c + ∑ c ∈ j.2, b c • cDisp c := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [ha_apply c hc, add_nsmul, one_nsmul]
        rw [hp'_tgt]; change (∑ c ∈ j.2, a c • cDisp c + uBase j.1) +ᵥ v_r = u +ᵥ v_r
        rw [hsum_u, add_comm _ (uBase j.1), ← add_assoc, ← hu_eq]
      have hp'_w_le : p'.weight ≤ d := by
        have hd_eq := (congrArg Prod.fst hjm).symm
        dsimp only [basePt] at hd_eq; rw [Prod.fst_add] at hd_eq
        have hp'_w_nat : p'.weight = j.1.1.weight + ∑ c ∈ j.2, a c * c.1.weight := by
          exact_mod_cast hp'_w
        have hsum_w : ∑ c ∈ j.2, a c * c.1.weight =
            ∑ c ∈ j.2, c.1.weight + ∑ c ∈ j.2, b c * c.1.weight := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [ha_apply c hc, add_mul, one_mul]
        rw [hp'_w_nat, hsum_w, hd_eq]; omega
      exact (G.edist_le_walk_weight p' (G.src_liftWalk _ x₀ _) hp'_tgt_u).trans
        (Nat.cast_le.mpr hp'_w_le)
  have hseries : (PowerSeries.mk fun d ↦
      ({u : L | G.edist x₀ (u +ᵥ v_r) ≤ (d : ℕ∞)}.ncard : ℤ)) =
      PowerSeries.mk fun d ↦
        ({u : L | ∃ j ∈ J, ∃ m ∈ AddSubmonoid.closure (genSet j : Set (ℕ × L)),
          basePt j + m = (d, u)}.ncard : ℤ) := by
    congr 1; ext d; congr 1; congr 1; ext u; exact hiff d u
  rw [hseries]
  exact hasCyclotomicDenom_biUnion_translates J basePt genSet hgen_pos

private lemma hasCyclotomicDenom_cumulativeGrowthSeries [hG : G.IsPeriodicGraph L n] (x₀ : V) :
    HasCyclotomicDenom (G.cumulativeGrowthSeries x₀) := by
  classical
  have _ : Finite (QuotVertex L V) := hG.finite_quotient_vertex
  let _ : Fintype (QuotVertex L V) := Fintype.ofFinite (QuotVertex L V)
  let rep : QuotVertex L V → V := fun q ↦ Classical.choose (quotVertexMk_surjective L q)
  have hrep : ∀ q : QuotVertex L V, quotVertexMk L (rep q) = q :=
    fun q ↦ Classical.choose_spec (quotVertexMk_surjective L q)
  have hball_decomp : ∀ d : ℕ, G.cumulativeGrowth x₀ d =
      ∑ q : QuotVertex L V, {u : L | G.edist x₀ (u +ᵥ rep q) ≤ (d : ℕ∞)}.ncard := by
    intro d
    let Bfin : Finset V := (G.finite_ball L x₀ d).toFinset
    have hcardB : G.cumulativeGrowth x₀ d = #Bfin := by
      rw [G.cumulativeGrowth_def, ← Set.ncard_coe_finset Bfin]
      dsimp only [Bfin]; rw [Set.Finite.coe_toFinset]
    rw [hcardB, Finset.card_eq_sum_card_fiberwise
      (f := quotVertexMk L) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let S_q : Set L := {u : L | G.edist x₀ (u +ᵥ rep q) ≤ (d : ℕ∞)}
    have hinj : Function.Injective (fun u : L ↦ u +ᵥ rep q) := fun u₁ u₂ hu ↦ by
      dsimp only at hu
      have hfix : (u₁ - u₂) +ᵥ (u₂ +ᵥ rep q) = u₂ +ᵥ rep q := by
        rw [sub_eq_add_neg, add_vadd, neg_vadd_vadd, hu]
      exact sub_eq_zero.mp (hG.free_vadd_vertex _ _ hfix)
    have himg : (fun u : L ↦ u +ᵥ rep q) '' S_q =
        ((Bfin.filter fun y ↦ quotVertexMk L y = q : Finset V) : Set V) := by
      ext y
      simp only [Set.mem_image, S_q, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Bfin,
        Set.Finite.mem_toFinset, G.mem_ball_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, by rw [quotVertexMk_vadd, hrep]⟩
      · rintro ⟨hyb, hyq⟩
        have horb : quotVertexMk L (rep q) = quotVertexMk L y := (hrep q).trans hyq.symm
        exact ⟨orbitSub L horb, by rwa [orbitSub_vadd], orbitSub_vadd horb⟩
    rw [← Set.ncard_coe_finset (Bfin.filter fun y ↦ quotVertexMk L y = q), ← himg,
      Set.ncard_image_of_injective S_q hinj]
  have hseries_eq : G.cumulativeGrowthSeries x₀ =
      ∑ q : QuotVertex L V, PowerSeries.mk (fun d ↦
        ({u : L | G.edist x₀ (u +ᵥ rep q) ≤ (d : ℕ∞)}.ncard : ℤ)) := by
    ext d
    rw [G.coeff_cumulativeGrowthSeries, hball_decomp d, Nat.cast_sum, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦
      (PowerSeries.coeff_mk d (fun d' ↦
        ({u : L | G.edist x₀ (u +ᵥ rep q) ≤ (d' : ℕ∞)}.ncard : ℤ))).symm
  rw [hseries_eq]
  exact hasCyclotomicDenom_sum Finset.univ _ fun q _ ↦
    G.hasCyclotomicDenom_orbit_ball_series L x₀ (rep q)

end OrbitWalkDecomposition

/-! ### Main Theorems: Quasi-Polynomial Growth and Rational Growth Series -/

section MainTheorems
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, there exist a common positive
exponent `N > 0`, multiplicity `m`, and integer polynomials `Qb, Qs : ℤ[X]` such that
`(1 - X ^ N) ^ m * G.cumulativeGrowthSeries x₀ = Qb` and `(1 - X ^ N) ^ m * G.growthSeries x₀ = Qs`
in `PowerSeries ℤ`. -/
theorem exists_common_one_sub_X_pow_mul_growthSeries_eq_coe [G.IsPeriodicGraph L n] (x₀ : V) :
    ∃ (N m : ℕ) (Qb Qs : ℤ[X]), 0 < N ∧
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * G.cumulativeGrowthSeries x₀ =
        (Qb : PowerSeries ℤ) ∧
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * G.growthSeries x₀ =
        (Qs : PowerSeries ℤ) := by
  obtain ⟨N, m, Qb, hN, hQb⟩ := G.hasCyclotomicDenom_cumulativeGrowthSeries L x₀
  refine ⟨N, m, Qb, (1 - Polynomial.X) * Qb, hN, hQb, ?_⟩
  calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * G.growthSeries x₀
      = (1 - PowerSeries.X ^ N) ^ m * ((1 - PowerSeries.X) * G.cumulativeGrowthSeries x₀) := by
        rw [G.one_sub_X_mul_cumulativeGrowthSeries L x₀]
    _ = (1 - PowerSeries.X) * ((1 - PowerSeries.X ^ N) ^ m * G.cumulativeGrowthSeries x₀) := by
        ring
    _ = (((1 - Polynomial.X) * Qb : ℤ[X]) : PowerSeries ℤ) := by
        rw [hQb]; push_cast; rfl

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the cumulative growth series
`G.cumulativeGrowthSeries x₀` admits a cyclotomic denominator `(1 - X ^ N) ^ m` over `ℤ[X]`. -/
theorem exists_one_sub_X_pow_mul_cumulativeGrowthSeries_eq_coe [G.IsPeriodicGraph L n] (x₀ : V) :
    ∃ (N m : ℕ) (Q : ℤ[X]), 0 < N ∧
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * G.cumulativeGrowthSeries x₀ =
        (Q : PowerSeries ℤ) := by
  obtain ⟨N, m, Qb, _, hN, hQb, _⟩ := G.exists_common_one_sub_X_pow_mul_growthSeries_eq_coe L x₀
  exact ⟨N, m, Qb, hN, hQb⟩

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the growth series
`G.growthSeries x₀` admits a cyclotomic denominator `(1 - X ^ N) ^ m` over `ℤ[X]`. -/
theorem exists_one_sub_X_pow_mul_growthSeries_eq_coe [G.IsPeriodicGraph L n] (x₀ : V) :
    ∃ (N m : ℕ) (Q : ℤ[X]), 0 < N ∧
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ N) ^ m * G.growthSeries x₀ =
        (Q : PowerSeries ℤ) := by
  obtain ⟨N, m, _, Qs, hN, _, hQs⟩ := G.exists_common_one_sub_X_pow_mul_growthSeries_eq_coe L x₀
  exact ⟨N, m, Qs, hN, hQs⟩

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the cumulative growth sequence
`i ↦ (G.cumulativeGrowth x₀ i : ℚ)` is eventually a quasi-polynomial over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_rat_cumulativeGrowth [G.IsPeriodicGraph L n] (x₀ : V) :
    EventuallyIsQuasiPolynomial ℚ (fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℚ)) := by
  obtain ⟨N, m, Q, hN, hEq⟩ := G.exists_one_sub_X_pow_mul_cumulativeGrowthSeries_eq_coe L x₀
  rw [G.cumulativeGrowthSeries_def x₀] at hEq
  have hfrom := isQuasiPolynomialFrom_of_one_sub_X_pow_mul_mk_eq_coe hN hEq
    (β := (Q.natDegree : ℝ)) fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt <| by
      have hnn : (0 : ℝ) ≤ (m * N : ℝ) := by positivity
      exact_mod_cast (by linarith : (Q.natDegree : ℝ) < (k : ℝ))
  simpa only [Int.cast_natCast] using
    hfrom.eventuallyIsQuasiPolynomialOfPeriod.eventuallyIsQuasiPolynomial

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the growth sequence
`i ↦ (G.growthSeq x₀ i : ℚ)` is eventually a quasi-polynomial over `ℚ`. -/
theorem eventuallyIsQuasiPolynomial_rat_growthSeq [G.IsPeriodicGraph L n] (x₀ : V) :
    EventuallyIsQuasiPolynomial ℚ (fun i : ℕ ↦ (G.growthSeq x₀ i : ℚ)) := by
  obtain ⟨N, m, Q, hN, hEq⟩ := G.exists_one_sub_X_pow_mul_growthSeries_eq_coe L x₀
  rw [G.growthSeries_def x₀] at hEq
  have hfrom := isQuasiPolynomialFrom_of_one_sub_X_pow_mul_mk_eq_coe hN hEq
    (β := (Q.natDegree : ℝ)) fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt <| by
      have hnn : (0 : ℝ) ≤ (m * N : ℝ) := by positivity
      exact_mod_cast (by linarith : (Q.natDegree : ℝ) < (k : ℝ))
  simpa only [Int.cast_natCast] using
    hfrom.eventuallyIsQuasiPolynomialOfPeriod.eventuallyIsQuasiPolynomial

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the cumulative growth sequence
`i ↦ (G.cumulativeGrowth x₀ i : ℂ)` is eventually a quasi-polynomial over `ℂ`. -/
theorem eventuallyIsQuasiPolynomial_complex_cumulativeGrowth [G.IsPeriodicGraph L n] (x₀ : V) :
    EventuallyIsQuasiPolynomial ℂ (fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℂ)) := by
  have h := (eventuallyIsQuasiPolynomial_complex_iff
    (fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℚ))).mpr
    (G.eventuallyIsQuasiPolynomial_rat_cumulativeGrowth L x₀)
  simpa only [Rat.cast_natCast] using h

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the growth sequence
`i ↦ (G.growthSeq x₀ i : ℂ)` is eventually a quasi-polynomial over `ℂ`. -/
theorem eventuallyIsQuasiPolynomial_complex_growthSeq [G.IsPeriodicGraph L n] (x₀ : V) :
    EventuallyIsQuasiPolynomial ℂ (fun i : ℕ ↦ (G.growthSeq x₀ i : ℂ)) := by
  have h := (eventuallyIsQuasiPolynomial_complex_iff
    (fun i : ℕ ↦ (G.growthSeq x₀ i : ℚ))).mpr
    (G.eventuallyIsQuasiPolynomial_rat_growthSeq L x₀)
  simpa only [Rat.cast_natCast] using h

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the integer-extended complex
cumulative growth function `intExtend (fun i ↦ (G.cumulativeGrowth x₀ i : ℂ))` is of
quasi-polynomial type. -/
theorem isOfIntQuasiPolynomialType_cumulativeGrowth [G.IsPeriodicGraph L n] (x₀ : V) :
    IsOfIntQuasiPolynomialType (intExtend fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℂ)) := by
  have h := (isOfIntQuasiPolynomialType_intExtend_iff
    (fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℚ))).mpr
    (G.eventuallyIsQuasiPolynomial_rat_cumulativeGrowth L x₀)
  simpa only [Rat.cast_natCast] using h

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the integer-extended complex
growth function `intExtend (fun i ↦ (G.growthSeq x₀ i : ℂ))` is of quasi-polynomial type. -/
theorem isOfIntQuasiPolynomialType_growthSeq [G.IsPeriodicGraph L n] (x₀ : V) :
    IsOfIntQuasiPolynomialType (intExtend fun i : ℕ ↦ (G.growthSeq x₀ i : ℂ)) := by
  have h := (isOfIntQuasiPolynomialType_intExtend_iff
    (fun i : ℕ ↦ (G.growthSeq x₀ i : ℚ))).mpr
    (G.eventuallyIsQuasiPolynomial_rat_growthSeq L x₀)
  simpa only [Rat.cast_natCast] using h

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the integer cumulative growth
series `G.cumulativeGrowthSeries x₀` is rational over `ℤ`. -/
theorem isRational_cumulativeGrowthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (G.cumulativeGrowthSeries x₀).IsRational := by
  obtain ⟨N, m, Q, hN, hEq⟩ := G.exists_one_sub_X_pow_mul_cumulativeGrowthSeries_eq_coe L x₀
  refine ⟨Q, (1 - Polynomial.X ^ N) ^ m, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]; simp [zero_pow hN.ne']
  · simpa using hEq

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the integer growth series
`G.growthSeries x₀` is rational over `ℤ`. -/
theorem isRational_growthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (G.growthSeries x₀).IsRational := by
  obtain ⟨N, m, Q, hN, hEq⟩ := G.exists_one_sub_X_pow_mul_growthSeries_eq_coe L x₀
  refine ⟨Q, (1 - Polynomial.X ^ N) ^ m, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]; simp [zero_pow hN.ne']
  · simpa using hEq

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the rational cumulative growth
generating series `∑ b_{G, x₀, i} X ^ i` is rational over `ℚ`. -/
theorem isRational_rat_cumulativeGrowthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (PowerSeries.mk fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℚ)).IsRational :=
  PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial
    (G.eventuallyIsQuasiPolynomial_rat_cumulativeGrowth L x₀)

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the rational growth generating
series `∑ s_{G, x₀, i} X ^ i` is rational over `ℚ`. -/
theorem isRational_rat_growthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (PowerSeries.mk fun i : ℕ ↦ (G.growthSeq x₀ i : ℚ)).IsRational :=
  PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial
    (G.eventuallyIsQuasiPolynomial_rat_growthSeq L x₀)

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the complex cumulative growth
generating series `∑ b_{G, x₀, i} X ^ i` is rational over `ℂ`. -/
theorem isRational_complex_cumulativeGrowthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (PowerSeries.mk fun i : ℕ ↦ (G.cumulativeGrowth x₀ i : ℂ)).IsRational :=
  PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial
    (G.eventuallyIsQuasiPolynomial_complex_cumulativeGrowth L x₀)

/-- For every periodic graph `(G, L)` and starting vertex `x₀ : V`, the complex growth generating
series `∑ s_{G, x₀, i} X ^ i` is rational over `ℂ`. -/
theorem isRational_complex_growthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (PowerSeries.mk fun i : ℕ ↦ (G.growthSeq x₀ i : ℂ)).IsRational :=
  PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial
    (G.eventuallyIsQuasiPolynomial_complex_growthSeq L x₀)

end MainTheorems

/-! ### Non-Strongly-Connected Periodic Graph Witness: Directed Integer Line -/

section NonStronglyConnectedWitness

/-- The `1`-dimensional directed integer line on vertex set `ℤ` and edge set `ℤ`, where edge `k`
goes from `k` to `k + 1` with unit weight `1`. -/
def directedIntLine : WeightedDirectedGraph ℤ ℤ where
  src k := k
  tgt k := k + 1
  weight _ := 1

theorem directedIntLine_def :
    directedIntLine = { src := fun k : ℤ ↦ k, tgt := fun k : ℤ ↦ k + 1, weight := fun _ ↦ 1 } :=
  rfl

@[simp] theorem directedIntLine_src (k : ℤ) : directedIntLine.src k = k := rfl
@[simp] theorem directedIntLine_tgt (k : ℤ) : directedIntLine.tgt k = k + 1 := rfl
@[simp] theorem directedIntLine_weight (k : ℤ) : directedIntLine.weight k = 1 := rfl
@[simp] theorem directedIntLine_edgeWeight (k : ℤ) : directedIntLine.edgeWeight k = 1 := rfl

/-- `directedIntLine` is an unweighted directed graph. -/
theorem isUnweighted_directedIntLine : directedIntLine.IsUnweighted :=
  directedIntLine.isUnweighted_iff.mpr fun _ ↦ rfl

private instance instSubsingletonQuotInt : Subsingleton (Quotient (AddAction.orbitRel ℤ ℤ)) :=
  ⟨Quotient.ind₂ fun x y ↦ Quotient.sound ⟨x - y, sub_add_cancel x y⟩⟩

/-- `directedIntLine` is a `1`-dimensional periodic graph under the translation action of `ℤ`. -/
instance instIsPeriodicGraphDirectedIntLine : directedIntLine.IsPeriodicGraph ℤ 1 where
  pos_dim := Nat.zero_lt_one
  free_lattice := inferInstance
  finite_lattice := inferInstance
  finrank_lattice := Module.finrank_self ℤ
  free_vadd_vertex u x h := by change u + x = x at h; omega
  free_vadd_edge u e h := by change u + e = e at h; omega
  finite_quotient_vertex := Finite.of_subsingleton
  finite_quotient_edge := Finite.of_subsingleton
  src_vadd _ _ := rfl
  tgt_vadd u e := add_assoc u e 1
  weight_vadd _ _ := rfl

private lemma getLast_directedIntLine (es : List ℤ) :
    ∀ s : ℤ, List.IsChain (fun e₁ e₂ : ℤ ↦ e₁ + 1 = e₂) es →
      (∀ e₁, es.head? = some e₁ → e₁ = s) →
      es.getLast?.elim s (· + 1) = s + (es.length : ℤ) := by
  induction es with
  | nil => intro s _ _; simp
  | cons e es ih =>
    intro s hchain hhead
    have he : e = s := hhead e rfl
    subst he
    cases es with
    | nil => simp
    | cons e₂ es' =>
      have hh' : ∀ e₁, (e₂ :: es').head? = some e₁ → e₁ = e + 1 := fun e₁ hx ↦ by
        simp only [List.head?_cons, Option.some.injEq] at hx
        exact hx ▸ (List.isChain_cons_cons.mp hchain).1.symm
      have hrec := ih (e + 1) (List.isChain_cons_cons.mp hchain).2 hh'
      rw [List.getLast?_cons_cons]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e₂ es')] at hrec ⊢
      exact hrec.trans (by simp only [List.length_cons]; push_cast; ring)

private lemma walk_tgt_and_weight_directedIntLine (p : directedIntLine.Walk) :
    p.tgt = p.src + (p.length : ℤ) ∧ p.weight = p.length :=
  ⟨by rw [p.tgt_def, p.src_def, p.length_def]
      exact getLast_directedIntLine p.edges p.start p.valid.1 p.valid.2,
   p.weight_eq_length_of_isUnweighted isUnweighted_directedIntLine⟩

private def natWalkDirectedIntLine : (i : ℕ) →
    {p : directedIntLine.Walk // p.src = 0 ∧ p.tgt = (i : ℤ) ∧ p.weight = i}
  | 0 => ⟨Walk.nil directedIntLine 0, rfl, by simp, by simp⟩
  | i + 1 =>
    let prev := natWalkDirectedIntLine i
    let step := Walk.single directedIntLine (i : ℤ)
    have hcompat : prev.1.tgt = step.src := prev.2.2.1
    ⟨prev.1.append step hcompat, prev.2.1,
      by rw [Walk.append_tgt]; simp [step],
      by rw [Walk.append_weight, prev.2.2.2]; simp [step]⟩

/-- No directed walk in `directedIntLine` goes from `0` to `-1`, so `edist 0 (-1) = ⊤`. -/
@[simp] theorem edist_directedIntLine_zero_neg_one : directedIntLine.edist 0 (-1) = ⊤ := by
  rw [directedIntLine.edist_eq_top_iff]
  rintro ⟨p, hps, hpt⟩
  have ht := (walk_tgt_and_weight_directedIntLine p).1
  rw [hps, hpt] at ht
  omega

/-- `directedIntLine` is not strongly connected. -/
theorem not_isStronglyConnected_directedIntLine : ¬ directedIntLine.IsStronglyConnected := by
  rw [directedIntLine.isStronglyConnected_iff]
  intro h
  exact (h 0 (-1)).ne edist_directedIntLine_zero_neg_one

/-- For every `i : ℕ`, the shortest-walk distance in `directedIntLine` from `0` to `(i : ℤ)` is
`i`. -/
@[simp] theorem edist_directedIntLine_zero_natCast (i : ℕ) :
    directedIntLine.edist 0 (i : ℤ) = (i : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hps, hpt, hpw⟩ := natWalkDirectedIntLine i
    have hle := directedIntLine.edist_le_walk_weight p hps hpt
    rwa [hpw] at hle
  · rw [directedIntLine.edist_def]
    refine le_iInf₂ fun p ⟨hps, hpt⟩ ↦ ?_
    obtain ⟨ht, hw⟩ := walk_tgt_and_weight_directedIntLine p
    rw [hps, hpt, zero_add] at ht
    have hlen : p.length = i := Int.ofNat_inj.mp ht.symm
    rw [hw, hlen]

/-- For every `y : ℤ` and `i : ℕ`, `y` lies on the radius-`i` sphere around `0` in
`directedIntLine` if and only if `y = (i : ℤ)`. -/
theorem sphere_directedIntLine_zero (i : ℕ) : directedIntLine.sphere 0 i = {(i : ℤ)} := by
  ext y
  rw [directedIntLine.mem_sphere_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ edist_directedIntLine_zero_natCast i⟩
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe hy
  obtain ⟨ht, hw⟩ := walk_tgt_and_weight_directedIntLine p
  rw [← hpt, ht, hps, zero_add, ← hw, hpw]

/-- Every sphere around `0` in `directedIntLine` has cardinality `1`. -/
@[simp] theorem growthSeq_directedIntLine_zero (i : ℕ) : directedIntLine.growthSeq 0 i = 1 := by
  rw [directedIntLine.growthSeq_def, sphere_directedIntLine_zero, Set.ncard_singleton]

/-- Every closed ball of radius `i` around `0` in `directedIntLine` has cardinality `i + 1`. -/
@[simp] theorem cumulativeGrowth_directedIntLine_zero (i : ℕ) :
    directedIntLine.cumulativeGrowth 0 i = i + 1 := by
  rw [directedIntLine.cumulativeGrowth_eq_sum_growthSeq ℤ 0 i]
  simp

/-- Non-vacuity witness outside the strongly connected class: `directedIntLine` is a
`1`-dimensional periodic graph that is not strongly connected, yet its growth and cumulative growth
sequences are quasi-polynomial and its growth series is rational with cyclotomic denominator. -/
theorem exists_nonStronglyConnected_periodicGraph_quasiPolynomialGrowth :
    ∃ (G : WeightedDirectedGraph ℤ ℤ),
      G.IsPeriodicGraph ℤ 1 ∧ ¬ G.IsStronglyConnected ∧ G.IsUnweighted ∧
      (∀ i : ℕ, G.growthSeq 0 i = 1) ∧ (∀ i : ℕ, G.cumulativeGrowth 0 i = i + 1) ∧
      IsOfIntQuasiPolynomialType (intExtend fun i : ℕ ↦ (G.growthSeq 0 i : ℂ)) ∧
      IsOfIntQuasiPolynomialType (intExtend fun i : ℕ ↦ (G.cumulativeGrowth 0 i : ℂ)) ∧
      (PowerSeries.mk fun i : ℕ ↦ (G.growthSeq 0 i : ℚ)).IsRational ∧
      (PowerSeries.mk fun i : ℕ ↦ (G.cumulativeGrowth 0 i : ℚ)).IsRational :=
  ⟨directedIntLine, inferInstance, not_isStronglyConnected_directedIntLine,
    isUnweighted_directedIntLine, growthSeq_directedIntLine_zero,
    cumulativeGrowth_directedIntLine_zero,
    directedIntLine.isOfIntQuasiPolynomialType_growthSeq ℤ 0,
    directedIntLine.isOfIntQuasiPolynomialType_cumulativeGrowth ℤ 0,
    directedIntLine.isRational_rat_growthSeries ℤ 0,
    directedIntLine.isRational_rat_cumulativeGrowthSeries ℤ 0⟩

end NonStronglyConnectedWitness

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
