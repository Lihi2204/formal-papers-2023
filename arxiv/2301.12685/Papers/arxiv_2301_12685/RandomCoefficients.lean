module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v1), https://arxiv.org/abs/2301.12685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Random Coefficient Non-Vanishing and Schwartz-Zippel Engine

This file formalizes the multivariate polynomial identity, finite-grid Schwartz-Zippel, and
atomless continuous-distribution simultaneous non-vanishing results used across
Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love, and Christopher G. Brinton,
*"Distributed Matrix Computations with Low-weight Encodings"*, `arXiv:2301.12685v1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Theorems 1 and 2 (`\label{thm:matvec}` and `\label{thm:matmat}`, plus Section V-B), each
surviving-worker decoding submatrix specializes via Hall's marriage theorem to a permutation matrix
of nonzero determinant, so the Schwartz-Zippel lemma (over finite grids or infinite domains) and
product-measure induction over atomless distributions on `ℝ` yield a single draw making every
surviving-worker submatrix nonsingular simultaneously. In Section V-A, `∑ i, r_i * a_i` vanishes
with probability `0` whenever some `a_i ≠ 0`.

## Main declarations

* `exists_eval_ne_zero_of_ne_zero`, `exists_eval_forall_ne_zero`: simultaneous polynomial
  non-vanishing over any infinite integral domain.
* `schwartz_zippel_exists_forall_ne_zero`, `schwartz_zippel_exists_forall_ne_zero_fintype`:
  finite-grid Schwartz-Zippel simultaneous non-vanishing when `∑ e, (p e).totalDegree < S.card`.
* `measure_pi_eval_eq_zero_fin`, `measure_pi_eval_eq_zero`, `ae_forall_eval_ne_zero`,
  `ae_prod_pi_forall_eval_ne_zero`: atomless product-measure zero-locus and almost-sure
  simultaneous non-vanishing theorems over `ℝ`.
* `measure_pi_sum_mul_eq_zero`, `measure_pi_sum_mul_ne_zero_of_exists_ne_zero`: linear-combination
  non-vanishing under independent atomless distributions.
* `det_ne_zero_of_exists_eval_det_ne_zero`, `exists_eval_forall_isUnit_det`,
  `ae_forall_isUnit_det`, `ae_prod_pi_forall_isUnit_det`, `ae_forall_submatrix_isUnit_det`:
  symbolic determinant specialization and simultaneous nonsingularity of system submatrices.
* `ae_pi_mem_Icc_unitUniformMeasure`, `ae_unitInterval_forall_isUnit_det`,
  `exists_unitInterval_forall_isUnit_det`, `ae_unitInterval_prod_pi_forall_isUnit_det`,
  `exists_unitInterval_prod_pi_forall_isUnit_det`: product-measure specializations and joint
  hypothesis non-vacuity witnesses using `ProbabilityTheory.unitUniformMeasure`.

## Source correspondence

* `\label{thm:matvec}` (Theorem 1, Cases 1–2, lines 495–499) -> `exists_eval_forall_ne_zero`,
  `schwartz_zippel_exists_forall_ne_zero`, `ae_forall_eval_ne_zero`,
  `exists_eval_forall_isUnit_det`, `ae_forall_isUnit_det`, `ae_forall_submatrix_isUnit_det`,
  `ae_unitInterval_forall_isUnit_det`, `exists_unitInterval_forall_isUnit_det`.
* `\label{thm:matmat}` (Theorem 2, lines 798–802) and `\label{sec:trialtime}` (Section V-B,
  line 883) -> `measure_pi_eval_eq_zero`, `ae_prod_pi_forall_eval_ne_zero`,
  `ae_prod_pi_forall_isUnit_det`, `ae_unitInterval_prod_pi_forall_isUnit_det`,
  `exists_unitInterval_prod_pi_forall_isUnit_det`.
* `\label{eq:prob}` (Equation (4), line 835) -> `measure_pi_sum_mul_eq_zero`,
  `measure_pi_sum_mul_ne_zero_of_exists_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators NNReal

/-! ### Simultaneous polynomial non-vanishing over infinite integral domains -/

/-- Any nonzero multivariate polynomial over an infinite integral domain admits an assignment of
its variables at which it evaluates to a nonzero element. -/
theorem exists_eval_ne_zero_of_ne_zero {R σ : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) : ∃ x : σ → R, MvPolynomial.eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x ↦ by simp [h x])

/-- Any finite family of nonzero multivariate polynomials over an infinite integral domain admits a
single variable assignment at which every polynomial in the family evaluates to a nonzero
element. -/
theorem exists_eval_forall_ne_zero {R σ E : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [Finite E] {p : E → MvPolynomial σ R} (hp : ∀ e : E, p e ≠ 0) :
    ∃ x : σ → R, ∀ e : E, MvPolynomial.eval x (p e) ≠ 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero (p := ∏ e : E, p e)
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hp e)
  refine ⟨x, fun e ↦ ?_⟩
  rw [map_prod] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) e (Finset.mem_univ e)

/-! ### Finite-grid Schwartz-Zippel simultaneous non-vanishing -/

/-- By the Schwartz-Zippel lemma applied to the product polynomial `∏ e, p e`, whenever a finite
subset `S` of an integral domain has cardinality strictly exceeding the sum of total degrees of a
finite family of nonzero polynomials in `Fin n` variables, there exists a grid point `x : Fin n → R`
with entries in `S` at which all polynomials in the family are simultaneously nonzero. -/
theorem schwartz_zippel_exists_forall_ne_zero {R E : Type*} [CommRing R] [IsDomain R]
    [Fintype E] {n : ℕ} {p : E → MvPolynomial (Fin n) R} (hp : ∀ e : E, p e ≠ 0) {S : Finset R}
    (hS : (∑ e : E, (p e).totalDegree) < S.card) :
    ∃ x : Fin n → R, (∀ i, x i ∈ S) ∧ ∀ e : E, MvPolynomial.eval x (p e) ≠ 0 := by
  classical
  set P : MvPolynomial (Fin n) R := ∏ e : E, p e
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ hp e
  have hdeg : P.totalDegree < S.card :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd Finset.univ p) hS
  have hS_pos_q : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast Nat.zero_lt_of_lt hdeg
  let grid : Finset (Fin n → R) := Fintype.piFinset fun _ : Fin n ↦ S
  have hratio : (P.totalDegree : ℚ≥0) / (S.card : ℚ≥0) < 1 :=
    (div_lt_one hS_pos_q).mpr (by exact_mod_cast hdeg)
  have hlt_q :
      ((grid.filter fun f ↦ MvPolynomial.eval f P = 0).card : ℚ≥0) / (S.card ^ n : ℚ≥0) < 1 :=
    lt_of_le_of_lt (MvPolynomial.schwartz_zippel_totalDegree hP S) hratio
  rw [div_lt_one (by positivity)] at hlt_q
  have hcard_lt : (grid.filter fun f ↦ MvPolynomial.eval f P = 0).card < grid.card := by
    simpa [grid] using (by exact_mod_cast hlt_q : _ < S.card ^ n)
  have hne : (grid.filter fun f ↦ MvPolynomial.eval f P ≠ 0).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h_eq : grid.filter (fun f ↦ MvPolynomial.eval f P = 0) = grid := by
      ext f
      refine ⟨fun hf ↦ (Finset.mem_filter.mp hf).1, fun hf ↦ Finset.mem_filter.mpr ⟨hf, ?_⟩⟩
      by_contra hne0
      exact Finset.notMem_empty f (h_empty ▸ Finset.mem_filter.mpr ⟨hf, hne0⟩)
    exact lt_irrefl _ (h_eq ▸ hcard_lt)
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  refine ⟨x, hx.1, fun e ↦ ?_⟩
  have hPe := hx.2
  rw [map_prod] at hPe
  exact (Finset.prod_ne_zero_iff.mp hPe) e (Finset.mem_univ e)

/-- Finite-grid Schwartz-Zippel simultaneous non-vanishing for a finite family of nonzero
multivariate polynomials indexed by an arbitrary finite variable type `σ`. -/
theorem schwartz_zippel_exists_forall_ne_zero_fintype {R σ E : Type*} [CommRing R] [IsDomain R]
    [Finite σ] [Fintype E] {p : E → MvPolynomial σ R} (hp : ∀ e : E, p e ≠ 0) {S : Finset R}
    (hS : (∑ e : E, (p e).totalDegree) < S.card) :
    ∃ x : σ → R, (∀ i, x i ∈ S) ∧ ∀ e : E, MvPolynomial.eval x (p e) ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let eqv : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let q : E → MvPolynomial (Fin (Fintype.card σ)) R :=
    fun e ↦ MvPolynomial.renameEquiv R eqv.symm (p e)
  have hq : ∀ e : E, q e ≠ 0 := fun e ↦
    (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.renameEquiv R eqv.symm)).mpr (hp e)
  have hdeg : (∑ e : E, (q e).totalDegree) < S.card := by
    simpa only [q, MvPolynomial.totalDegree_renameEquiv] using hS
  obtain ⟨y, hyS, hy⟩ := schwartz_zippel_exists_forall_ne_zero hq hdeg
  refine ⟨y ∘ eqv.symm, fun i ↦ hyS (eqv.symm i), fun e ↦ ?_⟩
  simpa only [q, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] using hy e

/-! ### Measurability of multivariate polynomial evaluation and zero loci over `ℝ` -/

private lemma measurable_mvPolynomial_eval_real {σ : Type*} (p : MvPolynomial σ ℝ) :
    Measurable fun x : σ → ℝ ↦ MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using measurable_const
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f i hf =>
    simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hf.mul (measurable_pi_apply i)

private lemma measurableSet_mvPolynomial_eval_eq_zero {σ : Type*} (p : MvPolynomial σ ℝ) :
    MeasurableSet {x : σ → ℝ | MvPolynomial.eval x p = 0} :=
  have _ : Continuous fun x : σ → ℝ ↦ MvPolynomial.eval x p := MvPolynomial.continuous_eval p
  measurableSet_eq_fun (measurable_mvPolynomial_eval_real p) measurable_const

/-! ### Atomless product-measure zero-locus theorems over `ℝ` -/

/-- Under a finite product of independent atomless probability measures on `ℝ`, the zero locus of
any nonzero multivariate polynomial in `Fin n` variables has measure zero. -/
theorem measure_pi_eval_eq_zero_fin :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (_hp : p ≠ 0)
      (μ : Fin n → MeasureTheory.Measure ℝ)
      [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
      [∀ i, MeasureTheory.NullSingletonClass (μ i)],
      (MeasureTheory.Measure.pi μ) {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp, μ, _, _ => by
    have hc : p.coeff 0 ≠ 0 := fun h0 ↦ hp (by rw [p.eq_C_of_isEmpty, h0, map_zero])
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C]
      exact hc
    rw [hempty, measure_empty]
  | n + 1, p, hp, μ, _, _ => by
    set p' : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
    have hp' : p' ≠ 0 :=
      (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℝ n)).mpr hp
    set pₖ : MvPolynomial (Fin n) ℝ := p'.leadingCoeff
    have hpₖ : pₖ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let μ' : Fin n → Measure ℝ := fun j ↦ μ ((0 : Fin (n + 1)).succAbove j)
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
      MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    let W : Set (ℝ × (Fin n → ℝ)) :=
      {z | Polynomial.eval z.1 (p'.map (MvPolynomial.eval z.2)) = 0}
    have hpre : {x : Fin (n + 1) → ℝ | MvPolynomial.eval x p = 0} = e ⁻¹' W := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, W]
      have hx : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
      have he1 : (e x).1 = x 0 := rfl
      have he2 : (e x).2 = Fin.tail x := by
        ext j
        simp [e, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      conv_lhs => rw [← hx, MvPolynomial.eval_eq_eval_mv_eval']
      rw [he1, he2]
    rw [hpre]
    refine hmp.preimage_null ?_
    let W₁ : Set (ℝ × (Fin n → ℝ)) :=
      Set.univ ×ˢ {y : Fin n → ℝ | MvPolynomial.eval y pₖ = 0}
    let W₂ : Set (ℝ × (Fin n → ℝ)) :=
      {z | MvPolynomial.eval z.2 pₖ ≠ 0 ∧
        Polynomial.eval z.1 (p'.map (MvPolynomial.eval z.2)) = 0}
    have hsub : W ⊆ W₁ ∪ W₂ := fun z hz ↦
      if hzₖ : MvPolynomial.eval z.2 pₖ = 0 then Or.inl ⟨trivial, hzₖ⟩ else Or.inr ⟨hzₖ, hz⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, measure_pi_eval_eq_zero_fin hpₖ μ', mul_zero]
    · let consPair : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ :=
        fun z ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) z.1 z.2
      have hW₂_eq :
          W₂ = ({z : ℝ × (Fin n → ℝ) | MvPolynomial.eval z.2 pₖ = 0})ᶜ ∩
            {z : ℝ × (Fin n → ℝ) | MvPolynomial.eval (consPair z) p = 0} := by
        ext z
        simp only [W₂, p', consPair, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        rw [MvPolynomial.eval_eq_eval_mv_eval']
      have hcons_meas : Measurable consPair := by
        refine measurable_pi_iff.mpr fun i ↦ Fin.cases ?_ ?_ i
        · simpa only [consPair, Fin.cons_zero] using measurable_fst
        · intro j
          simpa only [consPair, Fin.cons_succ, Function.comp_def] using
            (measurable_pi_apply j).comp measurable_snd
      have hW₂_meas : MeasurableSet W₂ := by
        rw [hW₂_eq]
        refine MeasurableSet.inter ?_ ?_
        · exact (measurableSet_eq_fun
            ((measurable_mvPolynomial_eval_real pₖ).comp measurable_snd) measurable_const).compl
        · exact measurableSet_eq_fun
            ((measurable_mvPolynomial_eval_real p).comp hcons_meas) measurable_const
      rw [Measure.prod_apply_symm hW₂_meas]
      have hslice : ∀ y : Fin n → ℝ, (μ 0) ((fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' W₂) = 0 := fun y ↦ by
        by_cases hy : MvPolynomial.eval y pₖ = 0
        · have hempty_slice : (fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' W₂ = ∅ := by ext x₀; simp [W₂, hy]
          rw [hempty_slice, measure_empty]
        · set q : Polynomial ℝ := p'.map (MvPolynomial.eval y)
          have hq : q ≠ 0 := fun hq0 ↦ hy <| by
            have hcoeff : q.coeff p'.natDegree = MvPolynomial.eval y pₖ := by
              rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
            rw [hq0, Polynomial.coeff_zero] at hcoeff
            exact hcoeff.symm
          have hsub_roots : (fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' W₂ ⊆ (q.roots.toFinset : Set ℝ) :=
            fun x₀ hx₀ ↦ by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
              exact hx₀.2
          exact measure_mono_null hsub_roots (q.roots.toFinset.measure_zero (μ 0))
      simp [hslice]

/-- Under a product of independent atomless probability measures indexed by a finite variable type
`σ`, the zero locus of any nonzero real multivariate polynomial `p : MvPolynomial σ ℝ` has measure
zero. -/
theorem measure_pi_eval_eq_zero {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} (hp : p ≠ 0)
    (μ : σ → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    (MeasureTheory.Measure.pi μ) {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  classical
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let q : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.renameEquiv ℝ e.symm p
  have hq : q ≠ 0 :=
    (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.renameEquiv ℝ e.symm)).mpr hp
  let me : (Fin (Fintype.card σ) → ℝ) ≃ᵐ (σ → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : σ ↦ ℝ) e
  have hmp : MeasurePreserving me.symm (Measure.pi μ) (Measure.pi fun j ↦ μ (e j)) :=
    (MeasureTheory.measurePreserving_piCongrLeft μ e).symm me
  have hpre :
      {x : σ → ℝ | MvPolynomial.eval x p = 0} =
        me.symm ⁻¹' {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y q = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, q, MvPolynomial.renameEquiv_apply,
      MvPolynomial.eval_rename]
    have hcomp : (me.symm x) ∘ e.symm = x := by
      ext i
      simp [me, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcomp]
  rw [hpre]
  exact hmp.preimage_null (measure_pi_eval_eq_zero_fin hq (fun j ↦ μ (e j)))

/-- Under a product of independent atomless probability measures indexed by a finite type `σ`, any
finite family of nonzero real multivariate polynomials is simultaneously nonzero almost
everywhere. -/
theorem ae_forall_eval_ne_zero {σ E : Type*} [Fintype σ] [Finite E]
    {p : E → MvPolynomial σ ℝ} (hp : ∀ e : E, p e ≠ 0)
    (μ : σ → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    ∀ᵐ x ∂(MeasureTheory.Measure.pi μ), ∀ e : E, MvPolynomial.eval x (p e) ≠ 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  set P : MvPolynomial σ ℝ := ∏ e : E, p e
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ hp e
  have hzero : (Measure.pi μ) {x : σ → ℝ | MvPolynomial.eval x P = 0} = 0 :=
    measure_pi_eval_eq_zero hP μ
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  push Not at hx
  obtain ⟨e, he⟩ := hx
  change MvPolynomial.eval x P = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) he

/-- Under the product `(Measure.pi μA).prod (Measure.pi μB)` of two independent atomless product
probability measures, any finite family of nonzero real multivariate polynomials in `σA ⊕ σB` is
simultaneously nonzero almost everywhere. -/
theorem ae_prod_pi_forall_eval_ne_zero {σA σB E : Type*} [Fintype σA] [Fintype σB] [Finite E]
    {p : E → MvPolynomial (σA ⊕ σB) ℝ} (hp : ∀ e : E, p e ≠ 0)
    (μA : σA → MeasureTheory.Measure ℝ) (μB : σB → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
      ∀ e : E, MvPolynomial.eval (Sum.elim r.1 r.2) (p e) ≠ 0 := by
  let μ : σA ⊕ σB → Measure ℝ := Sum.elim μA μB
  have _ : ∀ k : σA ⊕ σB, IsProbabilityMeasure (μ k) := fun k ↦ by
    cases k <;> dsimp [μ] <;> infer_instance
  have _ : ∀ k : σA ⊕ σB, NullSingletonClass (μ k) := fun k ↦ by
    cases k <;> dsimp [μ] <;> infer_instance
  let eSum : ((σA ⊕ σB) → ℝ) ≃ᵐ (σA → ℝ) × (σB → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : σA ⊕ σB ↦ ℝ)
  have hmp : MeasurePreserving eSum.symm ((Measure.pi μA).prod (Measure.pi μB)) (Measure.pi μ) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm μ
  have hae : ∀ᵐ x ∂(Measure.pi μ), ∀ e : E, MvPolynomial.eval x (p e) ≠ 0 :=
    ae_forall_eval_ne_zero hp μ
  rw [ae_iff] at hae ⊢
  have hpre :
      {r : (σA → ℝ) × (σB → ℝ) | ¬ ∀ e : E, MvPolynomial.eval (Sum.elim r.1 r.2) (p e) ≠ 0} =
        eSum.symm ⁻¹' {x : (σA ⊕ σB) → ℝ | ¬ ∀ e : E, MvPolynomial.eval x (p e) ≠ 0} := by
    ext ⟨rA, rB⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hfun : eSum.symm (rA, rB) = Sum.elim rA rB := by ext k; cases k <;> rfl
    rw [hfun]
  exact hpre ▸ hmp.preimage_null hae

/-- For any finite tuple `a : σ → ℝ` with at least one nonzero entry, a random linear combination
`∑ i, r i * a i` with independent atomless probability distributions `μ i` vanishes with
probability zero. -/
theorem measure_pi_sum_mul_eq_zero {σ : Type*} [Fintype σ] {a : σ → ℝ} (ha : ∃ i : σ, a i ≠ 0)
    (μ : σ → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    (MeasureTheory.Measure.pi μ) {r : σ → ℝ | ∑ i : σ, r i * a i = 0} = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := ha
  let p : MvPolynomial σ ℝ := ∑ i : σ, MvPolynomial.C (a i) * MvPolynomial.X i
  have heval : ∀ r : σ → ℝ, MvPolynomial.eval r p = ∑ i : σ, r i * a i := fun r ↦ by
    simp [p, mul_comm]
  have hp : p ≠ 0 := fun hp0 ↦ hi₀ <| by
    let r₀ : σ → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hr₀ : MvPolynomial.eval r₀ p = a i₀ := by rw [heval]; simp [r₀]
    rw [hp0, map_zero] at hr₀
    exact hr₀.symm
  have hset : {r : σ → ℝ | ∑ i : σ, r i * a i = 0} = {r : σ → ℝ | MvPolynomial.eval r p = 0} := by
    ext r; simp [heval]
  exact hset ▸ measure_pi_eval_eq_zero hp μ

/-- For any finite tuple `a : σ → ℝ` with at least one nonzero entry, a random linear combination
`∑ i, r i * a i` with independent atomless probability distributions `μ i` is nonzero with
probability one. -/
theorem measure_pi_sum_mul_ne_zero_of_exists_ne_zero {σ : Type*} [Fintype σ] {a : σ → ℝ}
    (ha : ∃ i : σ, a i ≠ 0) (μ : σ → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    (MeasureTheory.Measure.pi μ) {r : σ → ℝ | ∑ i : σ, r i * a i ≠ 0} = 1 := by
  have hnull : (Measure.pi μ) {r : σ → ℝ | ∑ i : σ, r i * a i = 0} = 0 :=
    measure_pi_sum_mul_eq_zero ha μ
  have hcompl :
      {r : σ → ℝ | ∑ i : σ, r i * a i ≠ 0} = ({r : σ → ℝ | ∑ i : σ, r i * a i = 0})ᶜ := by
    ext r; simp
  have hmeas : MeasurableSet {r : σ → ℝ | ∑ i : σ, r i * a i = 0} := by
    let p : MvPolynomial σ ℝ := ∑ i : σ, MvPolynomial.C (a i) * MvPolynomial.X i
    have hset :
        {r : σ → ℝ | ∑ i : σ, r i * a i = 0} = {r : σ → ℝ | MvPolynomial.eval r p = 0} := by
      ext r; simp [p, mul_comm]
    exact hset ▸ measurableSet_mvPolynomial_eval_eq_zero p
  rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hnull, measure_univ, tsub_zero]

/-! ### Symbolic matrix determinants and simultaneous submatrix nonsingularity -/

/-- If a square matrix of multivariate polynomials evaluates at some specialization `x₀ : σ → R` to
a matrix with nonzero determinant, then its symbolic determinant is a nonzero polynomial. -/
theorem det_ne_zero_of_exists_eval_det_ne_zero {R σ m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] {M : Matrix m m (MvPolynomial σ R)}
    (hM : ∃ x₀ : σ → R, ((MvPolynomial.eval x₀).mapMatrix M).det ≠ 0) :
    M.det ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hM
  exact fun hdet ↦ hx₀ (by rw [← RingHom.map_det (MvPolynomial.eval x₀) M, hdet, map_zero])

/-- Given a finite family of square symbolic matrices over an infinite field, if each matrix in the
family admits at least one specialization with nonzero determinant, then there exists a single
variable assignment under which all matrices in the family simultaneously have unit determinant. -/
theorem exists_eval_forall_isUnit_det {K σ E m : Type*} [Field K] [Infinite K] [Finite E]
    [Fintype m] [DecidableEq m] {M : E → Matrix m m (MvPolynomial σ K)}
    (hM : ∀ e : E, ∃ x₀ : σ → K, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0) :
    ∃ x : σ → K, ∀ e : E, IsUnit ((MvPolynomial.eval x).mapMatrix (M e)).det := by
  obtain ⟨x, hx⟩ :=
    exists_eval_forall_ne_zero fun e ↦ det_ne_zero_of_exists_eval_det_ne_zero (hM e)
  refine ⟨x, fun e ↦ isUnit_iff_ne_zero.mpr ?_⟩
  rw [← RingHom.map_det (MvPolynomial.eval x) (M e)]
  exact hx e

/-- Under a product of independent atomless probability measures indexed by a finite type `σ`, any
finite family of square real polynomial matrices that each admit a nonsingular specialization has
unit determinant simultaneously for almost every draw `x : σ → ℝ`. -/
theorem ae_forall_isUnit_det {σ E m : Type*} [Fintype σ] [Finite E] [Fintype m] [DecidableEq m]
    {M : E → Matrix m m (MvPolynomial σ ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σ → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0)
    (μ : σ → MeasureTheory.Measure ℝ) [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)] :
    ∀ᵐ x ∂(MeasureTheory.Measure.pi μ),
      ∀ e : E, IsUnit ((MvPolynomial.eval x).mapMatrix (M e)).det := by
  have hp : ∀ e : E, (M e).det ≠ 0 := fun e ↦ det_ne_zero_of_exists_eval_det_ne_zero (hM e)
  filter_upwards [ae_forall_eval_ne_zero hp μ] with x hx e
  rw [isUnit_iff_ne_zero, ← RingHom.map_det (MvPolynomial.eval x) (M e)]
  exact hx e

/-- Under the product `(Measure.pi μA).prod (Measure.pi μB)` of two independent atomless product
probability measures, any finite family of square symbolic matrices in variables `σA ⊕ σB` that
each admit a nonsingular specialization has unit determinant simultaneously almost everywhere. -/
theorem ae_prod_pi_forall_isUnit_det {σA σB E m : Type*} [Fintype σA] [Fintype σB] [Finite E]
    [Fintype m] [DecidableEq m] {M : E → Matrix m m (MvPolynomial (σA ⊕ σB) ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σA ⊕ σB → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0)
    (μA : σA → MeasureTheory.Measure ℝ) (μB : σB → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
      ∀ e : E, IsUnit ((MvPolynomial.eval (Sum.elim r.1 r.2)).mapMatrix (M e)).det := by
  have hp : ∀ e : E, (M e).det ≠ 0 := fun e ↦ det_ne_zero_of_exists_eval_det_ne_zero (hM e)
  filter_upwards [ae_prod_pi_forall_eval_ne_zero hp μA μB] with r hr e
  rw [isUnit_iff_ne_zero, ← RingHom.map_det (MvPolynomial.eval (Sum.elim r.1 r.2)) (M e)]
  exact hr e

/-- For an `n × k` dense random matrix whose entries are drawn independently from atomless
probability distributions on `ℝ`, every `k × k` row-submatrix indexed by an injection
`e : Fin k ↪ Fin n` simultaneously has unit determinant almost surely. -/
theorem ae_forall_submatrix_isUnit_det {n k : ℕ} (μ : Fin n × Fin k → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    ∀ᵐ r ∂(MeasureTheory.Measure.pi μ),
      ∀ e : Fin k ↪ Fin n, IsUnit ((Matrix.of fun i j ↦ r (i, j)).submatrix e id).det := by
  let M : (Fin k ↪ Fin n) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin k) ℝ) :=
    fun e ↦ Matrix.of fun a b ↦ MvPolynomial.X (e a, b)
  have hM : ∀ e : Fin k ↪ Fin n,
      ∃ x₀ : Fin n × Fin k → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0 := fun e ↦ by
    classical
    refine ⟨fun p ↦ if ∃ a : Fin k, e a = p.1 ∧ a = p.2 then 1 else 0, ?_⟩
    have hid : (MvPolynomial.eval (fun p : Fin n × Fin k ↦
        if ∃ a : Fin k, e a = p.1 ∧ a = p.2 then (1 : ℝ) else 0)).mapMatrix (M e) = 1 := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        MvPolynomial.eval_X, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab, e.injective.eq_iff]
    rw [hid, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_forall_isUnit_det hM μ] with r hr e
  have heq :
      ((Matrix.of fun i j ↦ r (i, j)).submatrix e id) = (MvPolynomial.eval r).mapMatrix (M e) :=
    Matrix.ext fun a b ↦ by simp [M]
  exact heq ▸ hr e

/-! ### Canonical `[0, 1]` uniform distribution and non-vacuity witnesses -/

/-- Almost every parameter tuple drawn from `Measure.pi (fun _ : σ ↦ unitUniformMeasure)`
has every coordinate in `[0, 1]`. -/
theorem ae_pi_mem_Icc_unitUniformMeasure (σ : Type*) [Fintype σ] :
    ∀ᵐ r ∂(MeasureTheory.Measure.pi fun _ : σ ↦ ProbabilityTheory.unitUniformMeasure),
      ∀ i : σ, r i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Filter.eventually_all]
  intro i
  exact (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : σ ↦ ProbabilityTheory.unitUniformMeasure) i).ae
    ProbabilityTheory.ae_mem_Icc_unitUniformMeasure

/-- Almost-sure simultaneous nonsingularity under i.i.d. uniform draws on `[0, 1]`, jointly with
all coordinates lying in `[0, 1]`. -/
theorem ae_unitInterval_forall_isUnit_det {σ E m : Type*} [Fintype σ] [Finite E] [Fintype m]
    [DecidableEq m] {M : E → Matrix m m (MvPolynomial σ ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σ → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0) :
    ∀ᵐ r ∂(MeasureTheory.Measure.pi fun _ : σ ↦ ProbabilityTheory.unitUniformMeasure),
      (∀ i : σ, r i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ e : E, IsUnit ((MvPolynomial.eval r).mapMatrix (M e)).det :=
  (ae_pi_mem_Icc_unitUniformMeasure σ).and
    (ae_forall_isUnit_det hM (fun _ ↦ ProbabilityTheory.unitUniformMeasure))

/-- Explicit `[0, 1]` witness extracted from `ae_unitInterval_forall_isUnit_det`, showing the
standing `IsProbabilityMeasure` and `NullSingletonClass` hypotheses are jointly inhabited on the
uniform distribution `ProbabilityTheory.unitUniformMeasure` over `[0, 1]`. -/
theorem exists_unitInterval_forall_isUnit_det {σ E m : Type*} [Finite σ] [Finite E] [Fintype m]
    [DecidableEq m] {M : E → Matrix m m (MvPolynomial σ ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σ → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0) :
    ∃ r : σ → ℝ, (∀ i : σ, r i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ e : E, IsUnit ((MvPolynomial.eval r).mapMatrix (M e)).det := by
  let _ : Fintype σ := Fintype.ofFinite σ
  exact (ae_unitInterval_forall_isUnit_det hM).exists

/-- Almost-sure simultaneous nonsingularity for product families under independent uniform draws on
`[0, 1]`, jointly with all coordinates lying in `[0, 1]`. -/
theorem ae_unitInterval_prod_pi_forall_isUnit_det {σA σB E m : Type*} [Fintype σA] [Fintype σB]
    [Finite E] [Fintype m] [DecidableEq m] {M : E → Matrix m m (MvPolynomial (σA ⊕ σB) ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σA ⊕ σB → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0) :
    ∀ᵐ r ∂((MeasureTheory.Measure.pi fun _ : σA ↦ ProbabilityTheory.unitUniformMeasure).prod
        (MeasureTheory.Measure.pi fun _ : σB ↦ ProbabilityTheory.unitUniformMeasure)),
      (∀ i : σA, r.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j : σB, r.2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ e : E, IsUnit ((MvPolynomial.eval (Sum.elim r.1 r.2)).mapMatrix (M e)).det := by
  have haeA :
      ∀ᵐ r ∂((MeasureTheory.Measure.pi fun _ : σA ↦ ProbabilityTheory.unitUniformMeasure).prod
          (MeasureTheory.Measure.pi fun _ : σB ↦ ProbabilityTheory.unitUniformMeasure)),
        ∀ i : σA, r.1 i ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pi_mem_Icc_unitUniformMeasure σA)
  have haeB :
      ∀ᵐ r ∂((MeasureTheory.Measure.pi fun _ : σA ↦ ProbabilityTheory.unitUniformMeasure).prod
          (MeasureTheory.Measure.pi fun _ : σB ↦ ProbabilityTheory.unitUniformMeasure)),
        ∀ j : σB, r.2 j ∈ Set.Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pi_mem_Icc_unitUniformMeasure σB)
  filter_upwards [haeA, haeB, ae_prod_pi_forall_isUnit_det hM
    (fun _ ↦ ProbabilityTheory.unitUniformMeasure)
    (fun _ ↦ ProbabilityTheory.unitUniformMeasure)] with r hrA hrB hrDet
  exact ⟨hrA, hrB, hrDet⟩

/-- Explicit `[0, 1]` product witness extracted from `ae_unitInterval_prod_pi_forall_isUnit_det`,
showing the joint `IsProbabilityMeasure` and `NullSingletonClass` product hypotheses are
inhabited on uniform `[0, 1]` draws via `ProbabilityTheory.unitUniformMeasure`. -/
theorem exists_unitInterval_prod_pi_forall_isUnit_det {σA σB E m : Type*} [Finite σA] [Finite σB]
    [Finite E] [Fintype m] [DecidableEq m] {M : E → Matrix m m (MvPolynomial (σA ⊕ σB) ℝ)}
    (hM : ∀ e : E, ∃ x₀ : σA ⊕ σB → ℝ, ((MvPolynomial.eval x₀).mapMatrix (M e)).det ≠ 0) :
    ∃ r : (σA → ℝ) × (σB → ℝ), (∀ i : σA, r.1 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j : σB, r.2 j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ e : E, IsUnit ((MvPolynomial.eval (Sum.elim r.1 r.2)).mapMatrix (M e)).det := by
  let _ : Fintype σA := Fintype.ofFinite σA
  let _ : Fintype σB := Fintype.ofFinite σB
  exact (ae_unitInterval_prod_pi_forall_isUnit_det hM).exists

end Papers.arxiv_2301_12685
