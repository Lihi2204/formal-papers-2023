module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Balestrieri, "Degrees of closed
   points on hypersurfaces", arXiv:2304.04562v2, https://arxiv.org/abs/2304.04562v2, DOI:
   https://doi.org/10.1002/mana.202300160. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04562.FieldExtensions
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Hypersurface Closed Points, Questions 1.1–1.2, and Corollary 1.3

Geometric projective-hypersurface and scheme-theoretic formulations of Section 1 (`L380-424`) of
Francesca Balestrieri, *Degrees of closed points on hypersurfaces* (`arXiv:2304.04562`), covering
both `MvPolynomial.projectiveZeroSet` and `TauCeti.AlgebraicGeometry.projectiveHypersurface`
`Scheme.Hom.RationalPoint`.

## Main declarations

- `springer_projectiveZeroSet_degree_two`, `springer_projectiveHypersurface_degree_two`:
  characteristic-free geometric Springer theorem for degree-`2` hypersurfaces (`L382-383`).
- `HypersurfaceCoprimePointProperty`, `CasselsSwinnertonDyerConjecture`,
  `SmoothCubicSurfaceCasselsSwinnertonDyerConjecture`: open-conjecture `Prop` hypotheses for
  degree-`d` hypersurfaces, cubic hypersurfaces, and smooth cubic surfaces.
- `QuestionOneOne`, `questionOneOne_three_iff_casselsSwinnertonDyer`: Question 1.1 (`\label{q1}`)
  and its equivalence at `d = 3` with `CasselsSwinnertonDyerConjecture`.
- `QuestionOneTwo`, `questionOneTwo_of_badPartitions_eq_empty`: Question 1.2 (`\label{q2}`) and its
  positive resolution under the hypotheses of Theorem 3.6.
- `exists_projectiveZeroSet_extension_of_simple_of_badPartitions_eq_empty`,
  `exists_rationalPoint_extension_of_simple_of_badPartitions_eq_empty`,
  `exists_adjoinRoot_projectiveZeroSet_of_empty_of_witness`: geometric Theorem 3.6 (`L400-401`).
- `projectiveZeroSet_of_quadratic_cubic`, `rationalPoint_of_quadratic_cubic`,
  `exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic`,
  `exists_rationalPoint_deg_one_or_five_of_simple_quartic`,
  `projectiveZeroSet_of_non_simple_quartic_cubic`,
  `rationalPoint_of_non_simple_quartic_cubic`: geometric Corollary 3.7, Theorem 3.8 (`L405-407`),
  and non-simple quartic descent (`L412`).
- `CorayMaSmoothCubicSurface`,
  `exists_projectiveZeroSet_deg_one_five_ten_smooth_cubic_surface`,
  `exists_rationalPoint_deg_one_five_ten_smooth_cubic_surface`,
  `exists_projectiveZeroSet_deg_one_or_ten_of_exists_quadratic`,
  `exists_rationalPoint_deg_one_or_ten_of_exists_quadratic`,
  `exists_projectiveZeroSet_deg_one_or_ten_numberField`,
  `exists_rationalPoint_deg_one_or_ten_numberField`,
  `exists_projectiveZeroSet_deg_one_or_ten_finite`,
  `exists_rationalPoint_deg_one_or_ten_finite`,
  `exists_projectiveZeroSet_deg_one_smooth_cubic_surface_of_csd`,
  `exists_rationalPoint_deg_one_smooth_cubic_surface_of_csd`: Corollary 1.3 (`L410-414`)
  conditional on `CorayMaSmoothCubicSurface`, with quadratic extension refinements over arbitrary
  fields, number fields, finite fields, and conditional on
  `SmoothCubicSurfaceCasselsSwinnertonDyerConjecture`.
- `exists_projectiveZeroSet_extension_of_prime_degrees`,
  `exists_rationalPoint_extension_of_prime_degrees`,
  `exists_projectiveZeroSet_extension_of_distinct_primes_symmetric`: geometric Corollary 3.10
  (`L420`) and symmetric Remark 1.4 (`L422-423`).
- `nonVacuity_simple_quartic_smooth_cubic_surface_rat`, `nonVacuity_prime_degrees_quintic_rat`:
  joint non-vacuity checks over `ℚ` on non-diagonal hypersurfaces.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04562

open MvPolynomial TauCeti.AlgebraicGeometry TensorProduct

section DegreeTwoAndQuestions

universe u

private theorem rationalPoint_nonempty_iff_projectiveZeroSet {k : Type u} [Field k] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (L : Type u) [Field L]
    [Algebra k L] :
    Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint L) ↔
      (F.projectiveZeroSet L).Nonempty := by
  let e := projectiveHypersurface.rationalPointEquiv hF L
  exact ⟨fun ⟨pt⟩ ↦ ⟨(e pt).1, (e pt).2⟩, fun ⟨pt, hpt⟩ ↦ ⟨e.symm ⟨pt, hpt⟩⟩⟩

/-- **Springer's Theorem (geometric zero-set form, `L382-383`)**: if a degree-`2` projective
hypersurface over an arbitrary field `k` admits a point over an odd-degree extension `K / k`, then
it already admits a `k`-rational point. -/
theorem springer_projectiveZeroSet_degree_two {k : Type*} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 2) {K : Type*} [Field K]
    [Algebra k K] (hodd : Odd (Module.finrank k K))
    (hpt : (F.projectiveZeroSet K).Nonempty) : (F.projectiveZeroSet k).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree 2 :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  have hisok : IsIsotropic (formOfMvPolynomial F) :=
    (isIsotropicOver_iff_of_odd_finrank_degree_two hφ hodd).mp hisoK
  exact (nonempty_projectiveZeroSet_iff_isIsotropicOver hF k).mpr
    ((isIsotropicOver_self_iff (formOfMvPolynomial F)).mpr hisok)

/-- **Springer's Theorem (scheme `RationalPoint` form, `L382-383`)**: if the degree-`2`
hypersurface scheme `projectiveHypersurface hF` over `Spec k` has a `K`-rational point for an
odd-degree extension `K / k`, then it has a `k`-rational point. -/
theorem springer_projectiveHypersurface_degree_two {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 2) {K : Type u} [Field K]
    [Algebra k K] (hodd : Odd (Module.finrank k K))
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint k) :=
  (rationalPoint_nonempty_iff_projectiveZeroSet hF k).mpr
    (springer_projectiveZeroSet_degree_two hF hodd
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt))

/-- Property that every nonzero degree-`d` hypersurface `V_ℙ(F) ⊂ ℙ^N_k` over a field `k`
admitting a point over an extension `K / k` of degree coprime to `d` admits a `k`-rational point.
-/
def HypersurfaceCoprimePointProperty (d : ℕ) : Prop :=
  ∀ {k : Type u} [Field k] {N : ℕ} {F : MvPolynomial (Fin (N + 1)) k},
    F.IsHomogeneous d → F ≠ 0 →
    ∀ {K : Type u} [Field K] [Algebra k K],
      Nat.Coprime (Module.finrank k K) d →
      (F.projectiveZeroSet K).Nonempty →
      (F.projectiveZeroSet k).Nonempty

/-- The Cassels–Swinnerton-Dyer conjecture (Question 1.1 at `d = 3`): every nonzero cubic
hypersurface over a field `k` admitting a point over an extension `K / k` of degree coprime to `3`
admits a `k`-rational point. -/
def CasselsSwinnertonDyerConjecture : Prop :=
  HypersurfaceCoprimePointProperty.{u} 3

theorem casselsSwinnertonDyerConjecture_iff :
    CasselsSwinnertonDyerConjecture.{u} ↔ HypersurfaceCoprimePointProperty.{u} 3 :=
  Iff.rfl

/-- The Cassels–Swinnerton-Dyer conjecture specialized to smooth projective cubic surfaces in
`ℙ³_k`. -/
def SmoothCubicSurfaceCasselsSwinnertonDyerConjecture : Prop :=
  ∀ {k : Type u} [Field k] {F : MvPolynomial (Fin 4) k},
    IsSmoothProjHypersurface F 3 →
    ∀ {K : Type u} [Field K] [Algebra k K],
      Nat.Coprime (Module.finrank k K) 3 →
      (F.projectiveZeroSet K).Nonempty →
      (F.projectiveZeroSet k).Nonempty

theorem smoothCubicSurfaceCasselsSwinnertonDyerConjecture_iff :
    SmoothCubicSurfaceCasselsSwinnertonDyerConjecture.{u} ↔
      ∀ {k : Type u} [Field k] {F : MvPolynomial (Fin 4) k},
        IsSmoothProjHypersurface F 3 →
        ∀ {K : Type u} [Field K] [Algebra k K],
          Nat.Coprime (Module.finrank k K) 3 →
          (F.projectiveZeroSet K).Nonempty →
          (F.projectiveZeroSet k).Nonempty :=
  Iff.rfl

theorem smoothCubicSurfaceCasselsSwinnertonDyerConjecture_iff_rationalPoint :
    SmoothCubicSurfaceCasselsSwinnertonDyerConjecture.{u} ↔
      ∀ {k : Type u} [Field k] {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3)
        {K : Type u} [Field K] [Algebra k K],
          Nat.Coprime (Module.finrank k K) 3 →
          Nonempty
            ((projectiveHypersurface hF.isHomogeneous ↘
              AlgebraicGeometry.Spec (.of k)).RationalPoint K) →
          Nonempty
            ((projectiveHypersurface hF.isHomogeneous ↘
              AlgebraicGeometry.Spec (.of k)).RationalPoint k) := by
  constructor
  · intro hcsd k _ F hF K _ _ hcop hpt
    exact (rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous k).mpr
      (hcsd hF hcop ((rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous K).mp hpt))
  · intro hcsd k _ F hF K _ _ hcop hpt
    exact (rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous k).mp
      (hcsd hF hcop ((rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous K).mpr hpt))

/-- **Question 1.1 (`\label{q1}`, `L386-387`)**: for degree `d ≥ 3`, does every nonzero degree-`d`
hypersurface `V_ℙ(F) ⊂ ℙ^N_k` with a `K`-point over an extension `K / k` of degree coprime to `d`
admit a `k`-rational point? -/
def QuestionOneOne (d : ℕ) : Prop :=
  3 ≤ d → HypersurfaceCoprimePointProperty.{u} d

theorem questionOneOne_def (d : ℕ) :
    QuestionOneOne.{u} d = (3 ≤ d → HypersurfaceCoprimePointProperty.{u} d) := by
  rfl

@[simp]
theorem questionOneOne_iff (d : ℕ) :
    QuestionOneOne.{u} d ↔ 3 ≤ d → HypersurfaceCoprimePointProperty.{u} d := by
  rfl

/-- At `d = 3`, Question 1.1 is equivalent to `CasselsSwinnertonDyerConjecture`. -/
theorem questionOneOne_three_iff_casselsSwinnertonDyer :
    QuestionOneOne.{u} 3 ↔ CasselsSwinnertonDyerConjecture.{u} :=
  ⟨fun h ↦ casselsSwinnertonDyerConjecture_iff.mpr (h (by decide)),
   fun h _ ↦ casselsSwinnertonDyerConjecture_iff.mp h⟩

/-- **Question 1.2 (`\label{q2}`, `L394-395`)**: given a degree-`d` hypersurface `F` over `k` and
an extension `K / k`, does nonemptiness of `V_ℙ(F)(K)` imply existence of a finite extension
`L / k` with `Nat.Coprime [L : k] d`, `[K : k] ∤ [L : k]`, and `V_ℙ(F)(L)` nonempty? -/
def QuestionOneTwo {k : Type u} [Field k] {N : ℕ} (F : MvPolynomial (Fin (N + 1)) k) (d : ℕ)
    (K : Type*) [Field K] [Algebra k K] : Prop :=
  (F.projectiveZeroSet K).Nonempty →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ Nat.Coprime (Module.finrank k L) d ∧
      ¬ Module.finrank k K ∣ Module.finrank k L ∧ (F.projectiveZeroSet L).Nonempty

theorem questionOneTwo_def {k : Type u} [Field k] {N : ℕ} (F : MvPolynomial (Fin (N + 1)) k)
    (d : ℕ) (K : Type*) [Field K] [Algebra k K] :
    QuestionOneTwo F d K =
      ((F.projectiveZeroSet K).Nonempty →
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
          Module.Finite k L ∧ Nat.Coprime (Module.finrank k L) d ∧
          ¬ Module.finrank k K ∣ Module.finrank k L ∧ (F.projectiveZeroSet L).Nonempty) := by
  rfl

@[simp]
theorem questionOneTwo_iff {k : Type u} [Field k] {N : ℕ} (F : MvPolynomial (Fin (N + 1)) k)
    (d : ℕ) (K : Type*) [Field K] [Algebra k K] :
    QuestionOneTwo F d K ↔
      ((F.projectiveZeroSet K).Nonempty →
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
          Module.Finite k L ∧ Nat.Coprime (Module.finrank k L) d ∧
          ¬ Module.finrank k K ∣ Module.finrank k L ∧ (F.projectiveZeroSet L).Nonempty) := by
  rfl

end DegreeTwoAndQuestions

section GeometricMainTheorems

universe u

/-- **Theorem 3.6 (geometric zero-set form, `L400-401`)**: if `F` is a degree-`d ≥ 2` homogeneous
polynomial over `k` having a projective zero over a simple extension `K / k` of degree `n ≥ 2`
coprime to `d`, and `badPartitions d n (n * d - n - d) = ∅`, then `F` has a projective zero over
some finite extension `L / k` with `[L : k] ∈ candidateDegrees d n`, `Nat.Coprime [L : k] d`,
`n ∤ [L : k]`, and `[L : k] ≤ n * d - n - d`. -/
theorem exists_projectiveZeroSet_extension_of_simple_of_badPartitions_eq_empty {k : Type u}
    [Field k] {N d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type*} [Field K] [Algebra k K] (hsimple : IsSimpleExtension k K)
    (hn : 2 ≤ Module.finrank k K) (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) d ∧
      ¬ Module.finrank k K ∣ Module.finrank k L ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      (F.projectiveZeroSet L).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree d :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcopL, hndvd, hle, hisoL⟩ :=
    exists_isotropic_extension_of_simple_of_badPartitions_eq_empty hd hφ hsimple hn hcop hbad hisoK
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hcand, hcopL, hndvd, hle,
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF L).mpr hisoL⟩

/-- **Theorem 3.6 (scheme `RationalPoint` form, `L400-401`)**. -/
theorem exists_rationalPoint_extension_of_simple_of_badPartitions_eq_empty {k : Type u} [Field k]
    {N d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type u} [Field K] [Algebra k K] (hsimple : IsSimpleExtension k K)
    (hn : 2 ≤ Module.finrank k K) (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅)
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) d ∧
      ¬ Module.finrank k K ∣ Module.finrank k L ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint L) := by
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcopL, hndvd, hle, hptL⟩ :=
    exists_projectiveZeroSet_extension_of_simple_of_badPartitions_eq_empty hd hF hsimple hn hcop
      hbad ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt)
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hcand, hcopL, hndvd, hle,
    (rationalPoint_nonempty_iff_projectiveZeroSet hF L).mpr hptL⟩

/-- Explicit quotient-field version of Theorem 3.6 (`L401`) on `MvPolynomial.projectiveZeroSet`:
given `(F.projectiveZeroSet k) = ∅`, a primitive element `α` of `K / k`, and an explicit point
`pt ∈ F.projectiveZeroSet K`, one constructs a monic irreducible factor `p : Polynomial k` with
`p.natDegree ∈ candidateDegrees d [K : k]` such that `F.projectiveZeroSet (AdjoinRoot p)` is
nonempty. -/
theorem exists_adjoinRoot_projectiveZeroSet_of_empty_of_witness {k : Type u} [Field k] {N d : ℕ}
    (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (hempty : F.projectiveZeroSet k = ∅) {K : Type*} [Field K] [Algebra k K]
    (hn : 2 ≤ Module.finrank k K) (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅)
    (α : K) (hα : IntermediateField.adjoin k {α} = ⊤) (pt : F.projectiveZeroSet K) :
    ∃ p : Polynomial k,
      ∃ (hp : Irreducible p),
        p.Monic ∧
        p.natDegree ∈ candidateDegrees d (Module.finrank k K) ∧
        Module.finrank k (AdjoinRoot p) = p.natDegree ∧
        let _ : Fact (Irreducible p) := ⟨hp⟩
        (F.projectiveZeroSet (AdjoinRoot p)).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree d :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have haniso : IsAnisotropic (formOfMvPolynomial F) := by
    rw [← not_isIsotropic_iff_isAnisotropic, ← isIsotropicOver_self_iff,
      ← nonempty_projectiveZeroSet_iff_isIsotropicOver hF k, hempty]
    exact Set.not_nonempty_empty
  let b := Pi.basisFun k (Fin (N + 1))
  let w : K ⊗[k] (Fin (N + 1) → k) := ∑ i : Fin (N + 1), pt.1.rep i ⊗ₜ[k] b i
  have hw0 : w ≠ 0 := by
    intro h0
    apply pt.1.rep_ne_zero
    ext i
    have hi := congrArg (b.coordBaseChange K i) h0
    rw [b.coordBaseChange_sum_tmul, map_zero] at hi
    exact hi
  have hwev : evalScalar K (formOfMvPolynomial F) w = 0 := by
    rw [evalScalar_formOfMvPolynomial]
    have hcoord : (fun i ↦ b.coordBaseChange K i w) = pt.1.rep := by
      ext i
      exact b.coordBaseChange_sum_tmul K pt.1.rep i
    rw [hcoord]
    exact (hF.mem_projectiveZeroSet_iff_aeval_rep pt.1).mp pt.2
  obtain ⟨p, hp_irr, hp_monic, hcand, hrank, hiso_p⟩ :=
    exists_adjoinRoot_of_anisotropic_of_witness hd hφ haniso hn hcop hbad α hα w hw0 hwev
  refine ⟨p, hp_irr, hp_monic, hcand, hrank, ?_⟩
  intro _
  exact (nonempty_projectiveZeroSet_iff_isIsotropicOver hF (AdjoinRoot p)).mpr hiso_p

/-- Positive resolution of Question 1.2 (`\label{q2}`) under the hypotheses of Theorem 3.6. -/
theorem questionOneTwo_of_badPartitions_eq_empty {k : Type u} [Field k] {N d : ℕ}
    (hd : 3 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type*} [Field K] [Algebra k K] (hsimple : IsSimpleExtension k K)
    (hn : 2 ≤ Module.finrank k K) (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅) :
    QuestionOneTwo F d K := by
  intro hpt
  obtain ⟨L, hFL, hAL, hfinL, -, hcopL, hndvd, -, hptL⟩ :=
    exists_projectiveZeroSet_extension_of_simple_of_badPartitions_eq_empty (by omega) hF hsimple
      hn hcop hbad hpt
  exact ⟨L, hFL, hAL, hfinL, hcopL, hndvd, hptL⟩

/-- **Corollary 3.7 (geometric zero-set form, `\label{32}`)**: any cubic hypersurface admitting a
point over a quadratic extension already admits a `k`-rational point. -/
theorem projectiveZeroSet_of_quadratic_cubic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type*} [Field K]
    [Algebra k K] (h2 : Module.finrank k K = 2) (hpt : (F.projectiveZeroSet K).Nonempty) :
    (F.projectiveZeroSet k).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree 3 :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  exact (nonempty_projectiveZeroSet_iff_isIsotropicOver hF k).mpr
    ((isIsotropicOver_self_iff (formOfMvPolynomial F)).mpr
      (cubic_isotropic_of_quadratic hφ h2 hisoK))

/-- **Corollary 3.7 (scheme `RationalPoint` form, `\label{32}`)**: used at `L412`. -/
theorem rationalPoint_of_quadratic_cubic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type u} [Field K]
    [Algebra k K] (h2 : Module.finrank k K = 2)
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint k) :=
  (rationalPoint_nonempty_iff_projectiveZeroSet hF k).mpr
    (projectiveZeroSet_of_quadratic_cubic hF h2
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt))

/-- **Theorem 3.8 (geometric zero-set form, `L405-407`)**: any cubic hypersurface over `k` having
a point over a simple degree-`4` extension `K / k` has a point over a finite extension `L / k` of
degree `1` or `5`. -/
theorem exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type*} [Field K]
    [Algebra k K] (hsimple : IsSimpleExtension k K) (h4 : Module.finrank k K = 4)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ (Module.finrank k L = 1 ∨ Module.finrank k L = 5) ∧
      (F.projectiveZeroSet L).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree 3 :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  obtain ⟨L, hFL, hAL, hfinL, hdegL, hisoL⟩ :=
    cubic_isotropic_deg_one_or_five_of_simple_quartic hφ hsimple h4 hisoK
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hdegL,
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF L).mpr hisoL⟩

/-- **Theorem 3.8 (scheme `RationalPoint` form, `L405-407`)**. -/
theorem exists_rationalPoint_deg_one_or_five_of_simple_quartic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type u} [Field K]
    [Algebra k K] (hsimple : IsSimpleExtension k K) (h4 : Module.finrank k K = 4)
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ (Module.finrank k L = 1 ∨ Module.finrank k L = 5) ∧
      Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint L) := by
  obtain ⟨L, hFL, hAL, hfinL, hdegL, hptL⟩ :=
    exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic hF hsimple h4
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt)
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hdegL,
    (rationalPoint_nonempty_iff_projectiveZeroSet hF L).mpr hptL⟩

/-- Non-simple quartic reduction (geometric zero-set form, `L412`): any cubic hypersurface over `k`
admitting a point over a non-simple degree-`4` extension `K / k` already has a `k`-rational point.
-/
theorem projectiveZeroSet_of_non_simple_quartic_cubic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type*} [Field K]
    [Algebra k K] (h4 : Module.finrank k K = 4) (hns : ¬ IsSimpleExtension k K)
    (hpt : (F.projectiveZeroSet K).Nonempty) : (F.projectiveZeroSet k).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree 3 :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  exact (nonempty_projectiveZeroSet_iff_isIsotropicOver hF k).mpr
    ((isIsotropicOver_self_iff (formOfMvPolynomial F)).mpr
      (cubic_isotropic_of_non_simple_quartic hφ h4 hns hisoK))

/-- Non-simple quartic reduction (scheme `RationalPoint` form, `L412`). -/
theorem rationalPoint_of_non_simple_quartic_cubic {k : Type u} [Field k] {N : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous 3) {K : Type u} [Field K]
    [Algebra k K] (h4 : Module.finrank k K = 4) (hns : ¬ IsSimpleExtension k K)
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint k) :=
  (rationalPoint_nonempty_iff_projectiveZeroSet hF k).mpr
    (projectiveZeroSet_of_non_simple_quartic_cubic hF h4 hns
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt))

/-- **Corollary 3.10 (geometric zero-set form, `L420`)**: if a degree-`d` hypersurface (`d` prime)
over `k` has a point over a prime-degree extension `K / k` of degree `n` coprime to `d`, then it
has a point over a finite extension `L / k` with `[L : k] ∈ candidateDegrees d n`,
`Nat.Coprime [L : k] (n * d)`, and `[L : k] ≤ n * d - n - d`. -/
theorem exists_projectiveZeroSet_extension_of_prime_degrees {k : Type u} [Field k] {N d : ℕ}
    (hd : d.Prime) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type*} [Field K] [Algebra k K] (hn : (Module.finrank k K).Prime)
    (hcop : Nat.Coprime (Module.finrank k K) d) (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) (Module.finrank k K * d) ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      (F.projectiveZeroSet L).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree d :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle, hisoL⟩ :=
    exists_isotropic_extension_of_prime_degrees hd hφ hn hcop hisoK
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle,
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF L).mpr hisoL⟩

/-- **Corollary 3.10 (scheme `RationalPoint` form, `L420`)**. -/
theorem exists_rationalPoint_extension_of_prime_degrees {k : Type u} [Field k] {N d : ℕ}
    (hd : d.Prime) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type u} [Field K] [Algebra k K] (hn : (Module.finrank k K).Prime)
    (hcop : Nat.Coprime (Module.finrank k K) d)
    (hpt : Nonempty
      ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) (Module.finrank k K * d) ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      Nonempty ((projectiveHypersurface hF ↘ AlgebraicGeometry.Spec (.of k)).RationalPoint L) := by
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle, hptL⟩ :=
    exists_projectiveZeroSet_extension_of_prime_degrees hd hF hn hcop
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF K).mp hpt)
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle,
    (rationalPoint_nonempty_iff_projectiveZeroSet hF L).mpr hptL⟩

/-- **Remark 1.4 (symmetric distinct-prime geometric theorem, `L422-423`)**: combining Springer's
theorem for `d = 2` with Corollary 3.10 for odd primes `d ≥ 3` yields a symmetric degree-reduction
statement for any distinct primes `d` and `[K : k]`. -/
theorem exists_projectiveZeroSet_extension_of_distinct_primes_symmetric {k : Type u} [Field k]
    {N d : ℕ} (hd : d.Prime) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {K : Type*} [Field K] [Algebra k K] (hn : (Module.finrank k K).Prime)
    (hne : d ≠ Module.finrank k K) (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) (Module.finrank k K * d) ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      (F.projectiveZeroSet L).Nonempty := by
  have hφ : (formOfMvPolynomial F).IsHomogeneousOfDegree d :=
    (isHomogeneousOfDegree_formOfMvPolynomial_iff F).mpr hF
  have hisoK : IsIsotropicOver K (formOfMvPolynomial F) :=
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF K).mp hpt
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle, hisoL⟩ :=
    exists_isotropic_extension_of_distinct_primes_symmetric hd hφ hn hne hisoK
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hcand, hcopL, hle,
    (nonempty_projectiveZeroSet_iff_isIsotropicOver hF L).mpr hisoL⟩

end GeometricMainTheorems

section Corollary13

universe u

/-- The Coray--Ma theorem (Coray 1976, Ma 2021) for smooth projective cubic surfaces over an
arbitrary field `k`: if a smooth cubic surface `F` in `ℙ³_k` admits a point over an extension
`K / k` of degree coprime to `3`, then `F` admits a point over a finite extension `L₀ / k` of
degree `1`, `4`, or `10`. -/
def CorayMaSmoothCubicSurface : Prop :=
  ∀ {k : Type u} [Field k] {F : MvPolynomial (Fin 4) k},
    IsSmoothProjHypersurface F 3 →
    ∀ {K : Type u} [Field K] [Algebra k K],
      Nat.Coprime (Module.finrank k K) 3 →
      (F.projectiveZeroSet K).Nonempty →
      ∃ (L₀ : Type u) (_ : Field L₀) (_ : Algebra k L₀),
        Module.Finite k L₀ ∧
        (Module.finrank k L₀ = 1 ∨ Module.finrank k L₀ = 4 ∨ Module.finrank k L₀ = 10) ∧
        (F.projectiveZeroSet L₀).Nonempty

/-- **Corollary 1.3 (`{1, 5, 10}` zero-set form for arbitrary fields, `L410-414`)**: over any field
`k`, assuming `CorayMaSmoothCubicSurface`, if a smooth projective cubic surface `F` in `ℙ³_k` admits
a point over an extension `K / k` of degree coprime to `3`, then `F` admits a point over a finite
extension `L / k` of degree `1`, `5`, or `10`. -/
theorem exists_projectiveZeroSet_deg_one_five_ten_smooth_cubic_surface {k : Type u} [Field k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 5 ∨ Module.finrank k L = 10) ∧
      (F.projectiveZeroSet L).Nonempty := by
  obtain ⟨L₀, hFL₀, hAL₀, hfinL₀, hdegL₀, hptL₀⟩ := hcm hF hcop hpt
  let _ := hFL₀
  let _ := hAL₀
  rcases hdegL₀ with h1 | h4 | h10
  · exact ⟨L₀, hFL₀, hAL₀, hfinL₀, Or.inl h1, hptL₀⟩
  · by_cases hsimple : IsSimpleExtension k L₀
    · obtain ⟨L', hFL', hAL', hfinL', hdeg', hpt'⟩ :=
        exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic hF.isHomogeneous hsimple h4 hptL₀
      rcases hdeg' with h1' | h5'
      · exact ⟨L', hFL', hAL', hfinL', Or.inl h1', hpt'⟩
      · exact ⟨L', hFL', hAL', hfinL', Or.inr (Or.inl h5'), hpt'⟩
    · exact ⟨k, inferInstance, inferInstance, inferInstance, Or.inl (Module.finrank_self k),
        projectiveZeroSet_of_non_simple_quartic_cubic hF.isHomogeneous h4 hsimple hptL₀⟩
  · exact ⟨L₀, hFL₀, hAL₀, hfinL₀, Or.inr (Or.inr h10), hptL₀⟩

/-- **Corollary 1.3 (`{1, 5, 10}` scheme `RationalPoint` form for arbitrary fields, `L410-414`)**.
-/
theorem exists_rationalPoint_deg_one_five_ten_smooth_cubic_surface {k : Type u} [Field k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : Nonempty
      ((projectiveHypersurface hF.isHomogeneous ↘
        AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 5 ∨ Module.finrank k L = 10) ∧
      Nonempty
        ((projectiveHypersurface hF.isHomogeneous ↘
          AlgebraicGeometry.Spec (.of k)).RationalPoint L) := by
  obtain ⟨L, hFL, hAL, hfinL, hdegL, hptL⟩ :=
    exists_projectiveZeroSet_deg_one_five_ten_smooth_cubic_surface hcm hF hcop
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous K).mp hpt)
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hdegL,
    (rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous L).mpr hptL⟩

/-- **Corollary 1.3 (`{1, 10}` zero-set form assuming `k` admits a quadratic extension,
`L410-414`)**: resolves the quadratic-extension step at `L413` by constructing `L'' / L'` of
degree `2` (hence `[L'' : k] = 10`) via `exists_quadratic_extension_of_odd_finrank`. -/
theorem exists_projectiveZeroSet_deg_one_or_ten_of_exists_quadratic {k : Type u} [Field k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    (hex : ∃ (E : Type*) (_ : Field E) (_ : Algebra k E), Module.finrank k E = 2)
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      (F.projectiveZeroSet L).Nonempty := by
  obtain ⟨L', hFL', hAL', hfinL', hdeg', hpt'⟩ :=
    exists_projectiveZeroSet_deg_one_five_ten_smooth_cubic_surface hcm hF hcop hpt
  let _ := hFL'
  let _ := hAL'
  rcases hdeg' with h1 | h5 | h10
  · exact ⟨L', hFL', hAL', hfinL', Or.inl h1, hpt'⟩
  · have hodd : Odd (Module.finrank k L') := by rw [h5]; exact ⟨2, rfl⟩
    obtain ⟨L'', hFL'', hAL'L'', hAkL'', htower, -, hrankk⟩ :=
      exists_quadratic_extension_of_odd_finrank hex hodd
    let _ := hFL''
    let _ := hAL'L''
    let _ := hAkL''
    let _ := htower
    have hfin'' : Module.Finite k L'' := Module.finite_of_finrank_pos (by omega)
    have hpt'' : (F.projectiveZeroSet L'').Nonempty := by
      rw [nonempty_projectiveZeroSet_iff_isIsotropicOver hF.isHomogeneous L'']
      exact IsIsotropicOver.of_algHom (IsScalarTower.toAlgHom k L' L'')
        ((nonempty_projectiveZeroSet_iff_isIsotropicOver hF.isHomogeneous L').mp hpt')
    refine ⟨L'', hFL'', hAkL'', hfin'', Or.inr (by rw [hrankk, h5]), hpt''⟩
  · exact ⟨L', hFL', hAL', hfinL', Or.inr h10, hpt'⟩

/-- **Corollary 1.3 (`{1, 10}` scheme `RationalPoint` form assuming `k` admits a quadratic
extension, `L410-414`)**. -/
theorem exists_rationalPoint_deg_one_or_ten_of_exists_quadratic {k : Type u} [Field k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    (hex : ∃ (E : Type*) (_ : Field E) (_ : Algebra k E), Module.finrank k E = 2)
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : Nonempty
      ((projectiveHypersurface hF.isHomogeneous ↘
        AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      Nonempty
        ((projectiveHypersurface hF.isHomogeneous ↘
          AlgebraicGeometry.Spec (.of k)).RationalPoint L) := by
  obtain ⟨L, hFL, hAL, hfinL, hdegL, hptL⟩ :=
    exists_projectiveZeroSet_deg_one_or_ten_of_exists_quadratic hcm hex hF hcop
      ((rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous K).mp hpt)
  let _ := hFL
  let _ := hAL
  exact ⟨L, hFL, hAL, hfinL, hdegL,
    (rationalPoint_nonempty_iff_projectiveZeroSet hF.isHomogeneous L).mpr hptL⟩

/-- **Corollary 1.3 over number fields (`{1, 10}` zero-set form)**: degree reduction to `{1, 10}`
over any number field `k` (via `CorayMaSmoothCubicSurface` and
`exists_quadratic_extension_of_numberField`). -/
theorem exists_projectiveZeroSet_deg_one_or_ten_numberField {k : Type u} [Field k] [NumberField k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      (F.projectiveZeroSet L).Nonempty :=
  exists_projectiveZeroSet_deg_one_or_ten_of_exists_quadratic hcm
    exists_quadratic_extension_of_numberField hF hcop hpt

/-- **Corollary 1.3 over number fields (`{1, 10}` scheme `RationalPoint` form)**. -/
theorem exists_rationalPoint_deg_one_or_ten_numberField {k : Type u} [Field k] [NumberField k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : Nonempty
      ((projectiveHypersurface hF.isHomogeneous ↘
        AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      Nonempty
        ((projectiveHypersurface hF.isHomogeneous ↘
          AlgebraicGeometry.Spec (.of k)).RationalPoint L) :=
  exists_rationalPoint_deg_one_or_ten_of_exists_quadratic hcm
    exists_quadratic_extension_of_numberField hF hcop hpt

/-- **Corollary 1.3 over finite fields (`{1, 10}` zero-set form)**: degree reduction to `{1, 10}`
over any finite field `k` (via `CorayMaSmoothCubicSurface` and
`exists_quadratic_extension_of_finite`). -/
theorem exists_projectiveZeroSet_deg_one_or_ten_finite {k : Type u} [Field k] [Finite k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      (F.projectiveZeroSet L).Nonempty :=
  exists_projectiveZeroSet_deg_one_or_ten_of_exists_quadratic hcm
    exists_quadratic_extension_of_finite hF hcop hpt

/-- **Corollary 1.3 over finite fields (`{1, 10}` scheme `RationalPoint` form)**. -/
theorem exists_rationalPoint_deg_one_or_ten_finite {k : Type u} [Field k] [Finite k]
    (hcm : CorayMaSmoothCubicSurface.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : Nonempty
      ((projectiveHypersurface hF.isHomogeneous ↘
        AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      (Module.finrank k L = 1 ∨ Module.finrank k L = 10) ∧
      Nonempty
        ((projectiveHypersurface hF.isHomogeneous ↘
          AlgebraicGeometry.Spec (.of k)).RationalPoint L) :=
  exists_rationalPoint_deg_one_or_ten_of_exists_quadratic hcm
    exists_quadratic_extension_of_finite hF hcop hpt

/-- Conditional degree-`1` refinement under the open
`SmoothCubicSurfaceCasselsSwinnertonDyerConjecture` (zero-set form, standard Lean axioms). -/
theorem exists_projectiveZeroSet_deg_one_smooth_cubic_surface_of_csd {k : Type u} [Field k]
    (hcsd : SmoothCubicSurfaceCasselsSwinnertonDyerConjecture.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : (F.projectiveZeroSet K).Nonempty) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ Module.finrank k L = 1 ∧ (F.projectiveZeroSet L).Nonempty :=
  ⟨k, inferInstance, inferInstance, inferInstance, Module.finrank_self k,
    (smoothCubicSurfaceCasselsSwinnertonDyerConjecture_iff.mp hcsd)
      hF hcop hpt⟩

/-- Conditional degree-`1` refinement under the open
`SmoothCubicSurfaceCasselsSwinnertonDyerConjecture` (scheme `RationalPoint` form, standard Lean
axioms). -/
theorem exists_rationalPoint_deg_one_smooth_cubic_surface_of_csd {k : Type u} [Field k]
    (hcsd : SmoothCubicSurfaceCasselsSwinnertonDyerConjecture.{u})
    {F : MvPolynomial (Fin 4) k} (hF : IsSmoothProjHypersurface F 3) {K : Type u} [Field K]
    [Algebra k K] (hcop : Nat.Coprime (Module.finrank k K) 3)
    (hpt : Nonempty
      ((projectiveHypersurface hF.isHomogeneous ↘
        AlgebraicGeometry.Spec (.of k)).RationalPoint K)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ Module.finrank k L = 1 ∧
      Nonempty
        ((projectiveHypersurface hF.isHomogeneous ↘
          AlgebraicGeometry.Spec (.of k)).RationalPoint L) :=
  ⟨k, inferInstance, inferInstance, inferInstance, Module.finrank_self k,
    (smoothCubicSurfaceCasselsSwinnertonDyerConjecture_iff_rationalPoint.mp hcsd)
      hF hcop hpt⟩

end Corollary13

section NonVacuityWitnesses

private lemma irreducible_X_pow_sub_two_rat (n : ℕ) (hn : 0 < n) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ n - Polynomial.C 2) := by
  let f : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C 2
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 2 hn.ne'
  have hf_deg : f.natDegree = n := by
    change (Polynomial.X ^ n - Polynomial.C (2 : ℤ)).natDegree = n
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hf_map : f.map (algebraMap ℤ ℚ) = (Polynomial.X : Polynomial ℚ) ^ n - Polynomial.C 2 := by
    dsimp only [f]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, Int.cast_ofNat, Polynomial.C_ofNat]
  rw [← hf_map, ← hf_monic.irreducible_iff_irreducible_map_fraction_map]
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_max : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have hmem : (2 : ℤ) ∈ P := Ideal.subset_span rfl
  have hnotmem : (2 : ℤ) ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide
  have hP_eis : f.IsEisensteinAt P := TauCeti.isEisensteinAt_X_pow_sub_C hmem hnotmem hn
  exact hP_eis.irreducible hP_max.isPrime hf_monic.isPrimitive (by rw [hf_deg]; exact hn)

private lemma isSimpleExtension_adjoinRoot {k : Type*} [Field k] {p : Polynomial k}
    (hp : Irreducible p) :
    let _ : Fact (Irreducible p) := ⟨hp⟩
    IsSimpleExtension k (AdjoinRoot p) := by
  intro _
  rw [isSimpleExtension_iff]
  let α : AdjoinRoot p := AdjoinRoot.root p
  refine ⟨α, ?_⟩
  have hα_aeval : Polynomial.aeval α p = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root p
  have hp_monic : (p * Polynomial.C p.leadingCoeff⁻¹).Monic := by
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      mul_inv_cancel₀ hlc]
  have hunit : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)).isUnit
  have hmin : minpoly k α = p * Polynomial.C p.leadingCoeff⁻¹ := by
    have hirr : Irreducible (p * Polynomial.C p.leadingCoeff⁻¹) :=
      Associated.irreducible ⟨hunit.unit, rfl⟩ hp
    have haev : Polynomial.aeval α (p * Polynomial.C p.leadingCoeff⁻¹) = 0 := by
      rw [map_mul, hα_aeval, zero_mul]
    exact (minpoly.eq_of_irreducible_of_monic hirr haev hp_monic).symm
  have hint : IsIntegral k α := ⟨p * Polynomial.C p.leadingCoeff⁻¹, hp_monic, by
    rw [← Polynomial.aeval_def, map_mul, hα_aeval, zero_mul]⟩
  have hdeg : (p * Polynomial.C p.leadingCoeff⁻¹).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_mul hp.ne_zero hunit.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hunit, add_zero]
  have hfin_adjoin : Module.finrank k (IntermediateField.adjoin k {α}) = p.natDegree := by
    rw [IntermediateField.adjoin.finrank hint, hmin, hdeg]
  have hfin_top : Module.finrank k (AdjoinRoot p) = p.natDegree := by
    let pb := AdjoinRoot.powerBasis hp.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  have : Module.Finite k (AdjoinRoot p) :=
    Module.finite_of_finrank_pos (hfin_top ▸ hp.natDegree_pos)
  exact IntermediateField.eq_of_le_of_finrank_eq le_top
    (by rw [IntermediateField.finrank_top', hfin_adjoin, hfin_top])

/-- Joint non-vacuity check for Theorem 3.6, Theorem 3.8, and Corollary 1.3 over `ℚ`: the
non-diagonal smooth cubic surface `F = X₀² X₁ - 2 X₁³ + 3 X₂³ + 5 X₃³` over `ℚ` admits a point over
the simple quartic extension `ℚ(∜2) = AdjoinRoot (X⁴ - 2)` (`[ℚ(∜2) : ℚ] = 4`), jointly
inhabiting all hypotheses of `exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic` and
`exists_projectiveZeroSet_deg_one_or_ten_numberField` and verifying non-degenerate conclusion
witnesses. -/
theorem nonVacuity_simple_quartic_smooth_cubic_surface_rat :
    ∃ (F : MvPolynomial (Fin 4) ℚ) (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      IsSmoothProjHypersurface F 3 ∧
      IsSimpleExtension ℚ K ∧
      Module.finrank ℚ K = 4 ∧
      (F.projectiveZeroSet K).Nonempty ∧
      (∃ (L₁ : Type) (_ : Field L₁) (_ : Algebra ℚ L₁),
        Module.Finite ℚ L₁ ∧ (Module.finrank ℚ L₁ = 1 ∨ Module.finrank ℚ L₁ = 5) ∧
        (F.projectiveZeroSet L₁).Nonempty) ∧
      (∃ (L₂ : Type) (_ : Field L₂) (_ : Algebra ℚ L₂),
        Module.Finite ℚ L₂ ∧ (Module.finrank ℚ L₂ = 1 ∨ Module.finrank ℚ L₂ = 10) ∧
        (F.projectiveZeroSet L₂).Nonempty) := by
  let F : MvPolynomial (Fin 4) ℚ :=
    X 0 ^ 2 * X 1 - C 2 * X 1 ^ 3 + C 3 * X 2 ^ 3 + C 5 * X 3 ^ 3
  have hF_hom : F.IsHomogeneous 3 := by
    have h0 : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 3 := by
      simpa using ((isHomogeneous_X ℚ 0).pow 2).mul (isHomogeneous_X ℚ 1)
    have h1 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 3 :=
      ((isHomogeneous_X ℚ 1).pow 3).C_mul 2
    have h2 : (C 3 * X 2 ^ 3 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 3 :=
      ((isHomogeneous_X ℚ 2).pow 3).C_mul 3
    have h3 : (C 5 * X 3 ^ 3 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 3 :=
      ((isHomogeneous_X ℚ 3).pow 3).C_mul 5
    exact ((h0.sub h1).add h2).add h3
  have hF_ne : F ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single 1 (1 : ℚ))) h0
    simp [F] at hev
  have hF_smooth : IsSmoothProjHypersurface F 3 := by
    refine ⟨hF_hom, hF_ne, ?_⟩
    intro x hx _
    by_contra! hderiv
    have h0 : (2 : AlgebraicClosure ℚ) * x 0 * x 1 = 0 := by
      have hp0 := hderiv 0
      have hd0 : MvPolynomial.pderiv 0 F = 2 * X 0 * X 1 := by
        dsimp only [F]
        rw [map_add, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C_mul,
          pderiv_C_mul, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
          pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_zero, sub_zero,
          add_zero, map_ofNat]
      rw [hd0] at hp0
      simpa [mul_assoc] using hp0
    have h1 : x 0 ^ 2 - 6 * x 1 ^ 2 = 0 := by
      have hp1 := hderiv 1
      have hd1 : MvPolynomial.pderiv 1 F = X 0 ^ 2 - 6 * X 1 ^ 2 := by
        dsimp only [F]
        rw [map_add, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C_mul,
          pderiv_C_mul, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
          pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]
        simp only [Nat.cast_ofNat, Nat.reduceSub, mul_zero, zero_mul, add_zero, mul_one,
          map_ofNat]
        ring
      rw [hd1] at hp1
      simpa using hp1
    have h2 : (9 : AlgebraicClosure ℚ) * x 2 ^ 2 = 0 := by
      have hp2 := hderiv 2
      have hd2 : MvPolynomial.pderiv 2 F = 9 * X 2 ^ 2 := by
        dsimp only [F]
        rw [map_add, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C_mul,
          pderiv_C_mul, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
          pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]
        simp only [Nat.cast_ofNat, Nat.reduceSub, mul_zero, zero_mul, sub_self, add_zero,
          zero_add, mul_one, map_ofNat]
        ring
      rw [hd2] at hp2
      simpa using hp2
    have h3 : (15 : AlgebraicClosure ℚ) * x 3 ^ 2 = 0 := by
      have hp3 := hderiv 3
      have hd3 : MvPolynomial.pderiv 3 F = 15 * X 3 ^ 2 := by
        dsimp only [F]
        rw [map_add, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C_mul, pderiv_C_mul,
          pderiv_C_mul, pderiv_pow, pderiv_pow, pderiv_pow, pderiv_X_self,
          pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]
        simp only [Nat.cast_ofNat, Nat.reduceSub, mul_zero, zero_mul, sub_self, add_zero,
          zero_add, mul_one, map_ofNat]
        ring
      rw [hd3] at hp3
      simpa using hp3
    have hx3 : x 3 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    have hx2 : x 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    have hx01 : x 0 = 0 ∨ x 1 = 0 := by
      rcases mul_eq_zero.mp h0 with h20 | hx1
      · exact Or.inl ((mul_eq_zero.mp h20).resolve_left (by norm_num))
      · exact Or.inr hx1
    have hx0 : x 0 = 0 := by
      rcases hx01 with hx0 | hx1
      · exact hx0
      · rw [hx1, zero_pow (by decide), mul_zero, sub_zero] at h1
        exact eq_zero_of_pow_eq_zero h1
    have hx1 : x 1 = 0 := by
      rw [hx0, zero_pow (by decide), zero_sub, neg_eq_zero] at h1
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (by norm_num))
    apply hx
    funext i
    fin_cases i <;> assumption
  let p4 : Polynomial ℚ := Polynomial.X ^ 4 - Polynomial.C 2
  have hp4_irr : Irreducible p4 := irreducible_X_pow_sub_two_rat 4 (by decide)
  have : Fact (Irreducible p4) := ⟨hp4_irr⟩
  let K := AdjoinRoot p4
  have hK_simple : IsSimpleExtension ℚ K := isSimpleExtension_adjoinRoot hp4_irr
  have hK_rank : Module.finrank ℚ K = 4 := by
    let pb := AdjoinRoot.powerBasis hp4_irr.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
    dsimp only [p4]
    rw [Polynomial.natDegree_X_pow_sub_C]
  let α : K := AdjoinRoot.root p4
  have hα : α ^ 4 - 2 = 0 := by
    have hrt := AdjoinRoot.eval₂_root p4
    simpa [p4, α] using hrt
  let v : Fin 4 → K := ![α ^ 2, 1, 0, 0]
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [v] at h1
  have hvF : MvPolynomial.aeval v F = 0 := by
    have hev : MvPolynomial.aeval v F = α ^ 4 - 2 := by
      simp [F, v]
      ring
    rw [hev]
    exact hα
  have hpt : (F.projectiveZeroSet K).Nonempty :=
    ⟨Projectivization.mk K v hv, (hF_hom.mem_projectiveZeroSet_mk_iff hv).mpr hvF⟩
  have res1 :=
    exists_projectiveZeroSet_deg_one_or_five_of_simple_quartic hF_hom hK_simple hK_rank hpt
  have res2 :
      ∃ (L₂ : Type) (_ : Field L₂) (_ : Algebra ℚ L₂),
        Module.Finite ℚ L₂ ∧ (Module.finrank ℚ L₂ = 1 ∨ Module.finrank ℚ L₂ = 10) ∧
        (F.projectiveZeroSet L₂).Nonempty := by
    let v₀ : Fin 4 → ℚ := ![1, 0, 0, 0]
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h := congrFun h0 0
      simp [v₀] at h
    have hv₀F : MvPolynomial.aeval v₀ F = 0 := by
      simp [F, v₀]
    exact ⟨ℚ, inferInstance, inferInstance, inferInstance, Or.inl (Module.finrank_self ℚ),
      ⟨Projectivization.mk ℚ v₀ hv₀, (hF_hom.mem_projectiveZeroSet_mk_iff hv₀).mpr hv₀F⟩⟩
  exact ⟨F, K, inferInstance, inferInstance, hF_smooth, hK_simple, hK_rank, hpt, res1, res2⟩

/-- Joint non-vacuity check for Corollary 3.10 over `ℚ`: the quintic hypersurface
`G = X₀² X₁³ - 2 X₁⁵ + 3 X₂⁵` in `ℙ²_ℚ` admits a point over `ℚ(√2) = AdjoinRoot (X² - 2)`, jointly
inhabiting all hypotheses of `exists_projectiveZeroSet_extension_of_prime_degrees` for `d = 5` and
`n = 2` and verifying its non-degenerate conclusion. -/
theorem nonVacuity_prime_degrees_quintic_rat :
    ∃ (G : MvPolynomial (Fin 3) ℚ) (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      G.IsHomogeneous 5 ∧
      G ≠ 0 ∧
      Nat.Prime 5 ∧
      Nat.Prime (Module.finrank ℚ K) ∧
      Nat.Coprime (Module.finrank ℚ K) 5 ∧
      (G.projectiveZeroSet K).Nonempty ∧
      (∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
        Module.Finite ℚ L ∧
        Module.finrank ℚ L ∈ candidateDegrees 5 (Module.finrank ℚ K) ∧
        Nat.Coprime (Module.finrank ℚ L) (Module.finrank ℚ K * 5) ∧
        Module.finrank ℚ L ≤ Module.finrank ℚ K * 5 - Module.finrank ℚ K - 5 ∧
        (G.projectiveZeroSet L).Nonempty) := by
  let G : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 * X 1 ^ 3 - C 2 * X 1 ^ 5 + C 3 * X 2 ^ 5
  have hG_hom : G.IsHomogeneous 5 := by
    have h0 : (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 5 := by
      simpa using ((isHomogeneous_X ℚ 0).pow 2).mul ((isHomogeneous_X ℚ 1).pow 3)
    have h1 : (C 2 * X 1 ^ 5 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 5 :=
      ((isHomogeneous_X ℚ 1).pow 5).C_mul 2
    have h2 : (C 3 * X 2 ^ 5 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 5 :=
      ((isHomogeneous_X ℚ 2).pow 5).C_mul 3
    exact (h0.sub h1).add h2
  have hG_ne : G ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single 1 (1 : ℚ))) h0
    simp [G] at hev
  let p2 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hp2_irr : Irreducible p2 := irreducible_X_pow_sub_two_rat 2 (by decide)
  have : Fact (Irreducible p2) := ⟨hp2_irr⟩
  let K := AdjoinRoot p2
  have hK_rank : Module.finrank ℚ K = 2 := by
    let pb := AdjoinRoot.powerBasis hp2_irr.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
    dsimp only [p2]
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hK_prime : (Module.finrank ℚ K).Prime := by rw [hK_rank]; decide
  have hcop : Nat.Coprime (Module.finrank ℚ K) 5 := by rw [hK_rank]; decide
  let α : K := AdjoinRoot.root p2
  have hα : α ^ 2 - 2 = 0 := by
    have hrt := AdjoinRoot.eval₂_root p2
    simpa [p2, α] using hrt
  let v : Fin 3 → K := ![α, 1, 0]
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [v] at h1
  have hvG : MvPolynomial.aeval v G = 0 := by
    have hev : MvPolynomial.aeval v G = α ^ 2 - 2 := by
      simp [G, v]
    rw [hev]
    exact hα
  have hpt : (G.projectiveZeroSet K).Nonempty :=
    ⟨Projectivization.mk K v hv, (hG_hom.mem_projectiveZeroSet_mk_iff hv).mpr hvG⟩
  have res := exists_projectiveZeroSet_extension_of_prime_degrees (by decide : Nat.Prime 5) hG_hom
    hK_prime hcop hpt
  exact ⟨G, K, inferInstance, inferInstance, hG_hom, hG_ne, by decide, hK_prime, hcop, hpt, res⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_04562
