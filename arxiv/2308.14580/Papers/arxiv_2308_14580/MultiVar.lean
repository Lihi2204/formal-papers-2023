module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2308_14580.Interpolation
public import Papers.arxiv_2308_14580.UniformMoments
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2308_14580.SingleVar
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Multivariable root-count distribution, PGF, and moments (`arXiv:2308.14580`, Section 4)

Formalization of the probabilistic results in Section 4 (`\label{prop:stablizeddistribution}`,
Remark 4.4) and the Section 1 main
theorems of
*Distribution of the number of zeros of polynomials over a finite field* (`arXiv:2308.14580`):

1. Stabilization for `Fintype.card F - 1 ≤ d`: `restrictDegreeEvalLinearMap` pushes forward
   `uniformOn Set.univ` on `MvPolynomial.restrictDegree (Fin n) F d` to `uniformOn Set.univ` on
   `(Fin n → F) → F`, making the law, level-set probabilities, and PGF of `evalZeroCount`
   independent of `d` above `Fintype.card F - 1`.
2. Slice decomposition, independence, and multivariable generating function: `evalZeroCount` splits
   additively across the `F`-indexed coordinate slices of `restrictDegreeSuccEquivFun`, under
   `uniformOn Set.univ` the product decomposition `uniformOn_univ_pi_eq_measurePi` yields mutual
   independence (`iIndepFun_evalZeroCount_slice`), and the multivariable generating function
   factors over slices (`integral_prod_pow_evalZeroCount_slices`).
3. Multivariable PGF and binomial law: by induction on `n`, the PGF of `evalZeroCount` on
   `MvPolynomial.restrictDegree (Fin n) F d` for `Fintype.card F - 1 ≤ d` equals
   `(1 + (t - 1) / Fintype.card F) ^ (Fintype.card F ^ n)` for all `n : ℕ`
   (`pgf_evalZeroCount_restrictDegree`), equals `Φ_{1,d}(t) ^ (q ^ (n - 1))` for `1 ≤ n`, and
   identifies the law with `ProbabilityTheory.binomial (Fintype.card F ^ n) (1 / Fintype.card F)`.
4. Mean and variance from the PGF (`expectation_evalZeroCount_restrictDegree_from_pgf`,
   `variance_evalZeroCount_restrictDegree`, `variance_evalZeroCount_restrictDegree_of_pos`,
   `variance_evalZeroCount_restrictDegree_fin_zero`), together with a joint intended-domain
   non-vacuity witness on `GaloisField 2 2` and `ZMod 3`.

## Main declarations

- `Papers.arxiv_2308_14580.restrictDegreeEvalLinearMap`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalLinearMap_def`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalLinearMap_apply`,
  `Papers.arxiv_2308_14580.surjective_restrictDegreeEvalLinearMap`
- `Papers.arxiv_2308_14580.uniformOn_univ_map_restrictDegreeEvalLinearMap`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_restrictDegree_of_le`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_restrictDegree_eq`,
  `Papers.arxiv_2308_14580.map_evalZeroCount_restrictDegree_eq`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_restrictDegree_eq_of_le`,
  `Papers.arxiv_2308_14580.pgf_evalZeroCount_restrictDegree_eq_of_le`
- `Papers.arxiv_2308_14580.evalZeroCount_restrictDegreeSuccEquivFun_symm`,
  `Papers.arxiv_2308_14580.iIndepFun_evalZeroCount_slice`,
  `Papers.arxiv_2308_14580.identDistrib_evalZeroCount_sum_slices`,
  `Papers.arxiv_2308_14580.integral_prod_pow_evalZeroCount_slices`
- `Papers.arxiv_2308_14580.pgf_evalZeroCount_restrictDegree`,
  `Papers.arxiv_2308_14580.pgf_evalZeroCount_restrictDegree_eq_pgf_one_pow`,
  `Papers.arxiv_2308_14580.hasLaw_evalZeroCount_restrictDegree_binomial`,
  `Papers.arxiv_2308_14580.probReal_evalZeroCount_restrictDegree_eq_binomial`
- `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_from_pgf`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_from_pgf_of_pos`,
  `Papers.arxiv_2308_14580.variance_evalZeroCount_restrictDegree`,
  `Papers.arxiv_2308_14580.variance_evalZeroCount_restrictDegree_of_pos`,
  `Papers.arxiv_2308_14580.variance_evalZeroCount_restrictDegree_fin_zero`,
  `Papers.arxiv_2308_14580.multiVar_witness_galoisField`

## Source correspondence

`Probability_distribution.tex`:
- `\label{prop:stablizeddistribution}` (lines 443–449): `restrictDegreeEvalLinearMap`,
  `surjective_restrictDegreeEvalLinearMap`, `uniformOn_univ_map_restrictDegreeEvalLinearMap`,
  `identDistrib_evalZeroCount_restrictDegree_of_le`,
  `identDistrib_evalZeroCount_restrictDegree_eq`, `map_evalZeroCount_restrictDegree_eq`,
  `probReal_evalZeroCount_restrictDegree_eq_of_le`, `pgf_evalZeroCount_restrictDegree_eq_of_le`.
- Remark 4.4 (lines 451–460): `evalZeroCount_restrictDegreeSuccEquivFun_symm`,
  `iIndepFun_evalZeroCount_slice`, `identDistrib_evalZeroCount_sum_slices`.
- `\label{thm:probabilitygeneratingfunction}`, `\label{thm:distribution}` (lines 159–165, 465–516):
  `integral_prod_pow_evalZeroCount_slices` (`\eqref{eqn:multigenftn}`–`\eqref{eqn:multigenftn2}`),
  `pgf_evalZeroCount_restrictDegree`, `pgf_evalZeroCount_restrictDegree_eq_pgf_one_pow`,
  `hasLaw_evalZeroCount_restrictDegree_binomial`,
  `probReal_evalZeroCount_restrictDegree_eq_binomial`.
- `\label{cor:meanvariance}`, `\label{corr: meanandvarn}` (lines 167–172, 520–525):
  `expectation_evalZeroCount_restrictDegree_from_pgf`,
  `expectation_evalZeroCount_restrictDegree_from_pgf_of_pos`,
  `variance_evalZeroCount_restrictDegree`, `variance_evalZeroCount_restrictDegree_of_pos`,
  `variance_evalZeroCount_restrictDegree_fin_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped FiniteFieldPolyZeros

/-! ### 1. Stabilization -/

/-- Point evaluation map from `MvPolynomial.restrictDegree (Fin n) F d` to functions
`(Fin n → F) → F`, bundled as an `F`-linear map. -/
def restrictDegreeEvalLinearMap (n d : ℕ) (F : Type*) [Field F] :
    restrictDegree (Fin n) F d →ₗ[F] ((Fin n → F) → F) where
  toFun f x := eval x f.1
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp [smul_eq_C_mul]

/-- Underlying evaluation function of `restrictDegreeEvalLinearMap`. -/
theorem restrictDegreeEvalLinearMap_def {n d : ℕ} {F : Type*} [Field F] :
    (restrictDegreeEvalLinearMap n d F :
        restrictDegree (Fin n) F d → ((Fin n → F) → F)) =
      fun f x ↦ eval x f.1 :=
  (rfl)

@[simp]
theorem restrictDegreeEvalLinearMap_apply {n d : ℕ} {F : Type*} [Field F]
    (f : restrictDegree (Fin n) F d) (x : Fin n → F) :
    restrictDegreeEvalLinearMap n d F f x = eval x f.1 :=
  (rfl)

/-- Point evaluation on `MvPolynomial.restrictDegree (Fin n) F d` is surjective onto all
functions `(Fin n → F) → F` whenever `Fintype.card F - 1 ≤ d`. -/
theorem surjective_restrictDegreeEvalLinearMap {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : Fintype.card F - 1 ≤ d) :
    Function.Surjective (restrictDegreeEvalLinearMap n d F) :=
  surjective_eval_restrictDegree hd

/-- When `Fintype.card F - 1 ≤ d`, the pushforward of `uniformOn Set.univ` on
`MvPolynomial.restrictDegree (Fin n) F d` along `restrictDegreeEvalLinearMap n d F` equals
`uniformOn Set.univ` on all functions `(Fin n → F) → F`. -/
theorem uniformOn_univ_map_restrictDegreeEvalLinearMap (n d : ℕ) (F : Type*) [Field F]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] (hd : Fintype.card F - 1 ≤ d) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d))).map
        (restrictDegreeEvalLinearMap n d F) =
      uniformOn (Set.univ : Set ((Fin n → F) → F)) :=
  uniformOn_map_surjective_addMonoidHom (restrictDegreeEvalLinearMap n d F).toAddMonoidHom
    (surjective_restrictDegreeEvalLinearMap hd)

/-- When `Fintype.card F - 1 ≤ d`, the zero count `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) F d` has the same distribution as at degree
`Fintype.card F - 1`. -/
theorem identDistrib_evalZeroCount_restrictDegree_of_le {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) :
    IdentDistrib
      (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1)
      (fun f : restrictDegree (Fin n) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  let _ : MeasurableSpace F := ⊤
  let cardZero : ((Fin n → F) → F) → ℕ := fun φ ↦ Nat.card {x : Fin n → F // φ x = 0}
  have hmap (d' : ℕ) (hd' : Fintype.card F - 1 ≤ d') :
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d'))).map
          (fun f : restrictDegree (Fin n) F d' ↦ evalZeroCount f.1) =
        (uniformOn (Set.univ : Set ((Fin n → F) → F))).map cardZero := by
    have hcomp :
        (fun f : restrictDegree (Fin n) F d' ↦ evalZeroCount f.1) =
          cardZero ∘ (restrictDegreeEvalLinearMap n d' F) := by
      ext f
      simp [cardZero, evalZeroCount_def]
    rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      uniformOn_univ_map_restrictDegreeEvalLinearMap n d' F hd']
  exact ⟨(measurable_of_finite _).aemeasurable, (measurable_of_finite _).aemeasurable,
    (hmap d hd).trans (hmap (Fintype.card F - 1) le_rfl).symm⟩

/-- For any `d₁, d₂ ≥ Fintype.card F - 1`, `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) F d₁` and `MvPolynomial.restrictDegree (Fin n) F d₂` are
identically distributed under `uniformOn Set.univ`. -/
theorem identDistrib_evalZeroCount_restrictDegree_eq {n d₁ d₂ : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd₁ : Fintype.card F - 1 ≤ d₁) (hd₂ : Fintype.card F - 1 ≤ d₂) :
    IdentDistrib
      (fun f : restrictDegree (Fin n) F d₁ ↦ evalZeroCount f.1)
      (fun f : restrictDegree (Fin n) F d₂ ↦ evalZeroCount f.1)
      (uniformOn Set.univ) (uniformOn Set.univ) :=
  (identDistrib_evalZeroCount_restrictDegree_of_le hd₁).trans
    (identDistrib_evalZeroCount_restrictDegree_of_le hd₂).symm

/-- For any `d₁, d₂ ≥ Fintype.card F - 1`, the pushforward probability distribution of
`evalZeroCount` under `uniformOn Set.univ` is independent of `d₁, d₂`. -/
theorem map_evalZeroCount_restrictDegree_eq {n d₁ d₂ : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd₁ : Fintype.card F - 1 ≤ d₁) (hd₂ : Fintype.card F - 1 ≤ d₂) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d₁))).map
        (fun f : restrictDegree (Fin n) F d₁ ↦ evalZeroCount f.1) =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d₂))).map
        (fun f : restrictDegree (Fin n) F d₂ ↦ evalZeroCount f.1) :=
  (identDistrib_evalZeroCount_restrictDegree_eq hd₁ hd₂).map_eq

/-- For `Fintype.card F - 1 ≤ d`, the probability that `evalZeroCount f.1 = k` equals the
corresponding probability at `d = Fintype.card F - 1`. -/
theorem probReal_evalZeroCount_restrictDegree_eq_of_le {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) (k : ℕ) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d))).real
        {f | evalZeroCount f.1 = k} =
      (uniformOn (Set.univ : Set (restrictDegree (Fin n) F (Fintype.card F - 1)))).real
        {f | evalZeroCount f.1 = k} :=
  congrArg ENNReal.toReal <|
    (identDistrib_evalZeroCount_restrictDegree_of_le hd).measure_mem_eq (measurableSet_singleton k)

/-- For `Fintype.card F - 1 ≤ d`, the probability-generating function of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) F d` equals its value at `d = Fintype.card F - 1`. -/
theorem pgf_evalZeroCount_restrictDegree_eq_of_le {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1) (uniformOn Set.univ) t =
      TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin n) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
        (uniformOn Set.univ) t := by
  have hid := identDistrib_evalZeroCount_restrictDegree_of_le (n := n) (F := F) hd
  rw [← TauCeti.Probability.pgf_map hid.aemeasurable_fst, hid.map_eq,
    TauCeti.Probability.pgf_map hid.aemeasurable_snd]

/-! ### 2. Slice decomposition, independence, and multivariable generating function -/

/-- The zero count of the polynomial reconstructed by `(restrictDegreeSuccEquivFun n F).symm g`
splits additively over the `a : F` slices `g a`. -/
theorem evalZeroCount_restrictDegreeSuccEquivFun_symm {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) :
    evalZeroCount ((restrictDegreeSuccEquivFun n F).symm g : MvPolynomial (Fin (n + 1)) F) =
      ∑ a : F, evalZeroCount (g a).1 := by
  classical
  let e :
      {x : Fin (n + 1) → F //
          eval x ((restrictDegreeSuccEquivFun n F).symm g : MvPolynomial (Fin (n + 1)) F) = 0} ≃
        (a : F) × {y : Fin n → F // eval y (g a).1 = 0} :=
    { toFun := fun x ↦ ⟨x.1 (Fin.last n), ⟨Fin.init x.1, by
        have hx := x.2
        rwa [eval_restrictDegreeSuccEquivFun_symm] at hx⟩⟩
      invFun := fun p ↦ ⟨Fin.snoc p.2.1 p.1, by
        rw [eval_restrictDegreeSuccEquivFun_symm, Fin.init_snoc, Fin.snoc_last]
        exact p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (Fin.snoc_init_self x.1)
      right_inv := fun ⟨a, ⟨y, _⟩⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        dsimp only
        exact (Subtype.heq_iff_coe_eq fun _ ↦ by simp).mpr (by simp) }
  simp only [evalZeroCount_def]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]

/-- Coordinate slice zero counts `fun g a ↦ evalZeroCount (g a).1` are mutually independent under
`uniformOn Set.univ` on `F → MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)`. -/
theorem iIndepFun_evalZeroCount_slice (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    iIndepFun
      (fun a (g : F → restrictDegree (Fin n) F (Fintype.card F - 1)) ↦ evalZeroCount (g a).1)
      (uniformOn Set.univ) := by
  let V := restrictDegree (Fin n) F (Fintype.card F - 1)
  let _ : ∀ _ : F, IsProbabilityMeasure (uniformOn (Set.univ : Set V)) :=
    fun _ ↦ instIsProbabilityMeasure_uniformOn_univ
  rw [uniformOn_univ_pi_eq_measurePi (fun _ : F ↦ V)]
  exact iIndepFun_pi (X := fun (_ : F) (p : V) ↦ evalZeroCount p.1)
    fun _ ↦ (measurable_of_finite _).aemeasurable

/-- `evalZeroCount` on `MvPolynomial.restrictDegree (Fin (n + 1)) F (Fintype.card F - 1)` is
identically distributed with the sum of the slice zero counts on
`F → MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)` under `uniformOn Set.univ`. -/
theorem identDistrib_evalZeroCount_sum_slices (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    IdentDistrib
      (fun f : restrictDegree (Fin (n + 1)) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
      (fun g : F → restrictDegree (Fin n) F (Fintype.card F - 1) ↦
        ∑ a : F, evalZeroCount (g a).1)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
  refine identDistrib_of_equiv_uniformOn_univ
    (restrictDegreeSuccEquivFun n F).toEquiv _ _ fun f ↦ ?_
  dsimp only [LinearEquiv.coe_toEquiv]
  rw [← evalZeroCount_restrictDegreeSuccEquivFun_symm, LinearEquiv.symm_apply_apply]

/-- Multivariable generating function of the coordinate slices: for any `t : F → ℝ`, the
expectation of `∏ a : F, t a ^ evalZeroCount (g a).1` over
`g : F → MvPolynomial.restrictDegree (Fin n) F (Fintype.card F - 1)` factors as the product of
the coordinate slice generating functions. -/
theorem integral_prod_pow_evalZeroCount_slices (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (t : F → ℝ) :
    (∫ g : F → restrictDegree (Fin n) F (Fintype.card F - 1),
        ∏ a : F, t a ^ evalZeroCount (g a).1 ∂uniformOn Set.univ) =
      ∏ a : F, TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin n) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
        (uniformOn Set.univ) (t a) := by
  let V := restrictDegree (Fin n) F (Fintype.card F - 1)
  have hindep :
      iIndepFun (fun a (g : F → V) ↦ t a ^ evalZeroCount (g a).1) (uniformOn Set.univ) :=
    (iIndepFun_evalZeroCount_slice n F).comp (fun a k ↦ t a ^ k) fun _ ↦ Measurable.of_discrete
  rw [hindep.integral_fun_prod_eq_prod_integral
    fun _ ↦ (measurable_of_finite _).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hmp : (uniformOn (Set.univ : Set (F → V))).map (Function.eval a) =
      uniformOn (Set.univ : Set V) := by
    let _ : ∀ _ : F, IsProbabilityMeasure (uniformOn (Set.univ : Set V)) :=
      fun _ ↦ instIsProbabilityMeasure_uniformOn_univ
    rw [uniformOn_univ_pi_eq_measurePi (fun _ : F ↦ V)]
    exact (measurePreserving_eval (fun _ : F ↦ uniformOn (Set.univ : Set V)) a).map_eq
  rw [TauCeti.Probability.pgf_def, ← hmp, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

/-! ### 3. Multivariable PGF and binomial law -/

private lemma pgf_evalZeroCount_restrictDegree_fin_zero (F : Type*) [Field F] [Fintype F]
    (d : ℕ) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin 0) F d ↦ evalZeroCount f.1) (uniformOn Set.univ) t =
      1 + (t - 1) / (Fintype.card F : ℝ) := by
  classical
  let _ : Fintype (restrictDegree (Fin 0) F d) := Fintype.ofFinite _
  let e : restrictDegree (Fin 0) F d ≃ F :=
    { toFun := fun f ↦ eval Fin.elim0 f.1
      invFun := fun c ↦ ⟨C c, (mem_restrictDegree _ _ _).mpr fun _ _ i ↦ Fin.elim0 i⟩
      left_inv := fun f ↦ Subtype.ext <| by
        dsimp only
        conv_lhs => rw [eq_C_of_isEmpty f.1, eval_C]
        exact (eq_C_of_isEmpty f.1).symm
      right_inv := fun c ↦ by simp }
  have hcard : Fintype.card (restrictDegree (Fin 0) F d) = Fintype.card F := Fintype.card_congr e
  have heval (c : F) : evalZeroCount (e.symm c).1 = if c = 0 then 1 else 0 := by
    change evalZeroCount (C c : MvPolynomial (Fin 0) F) = _
    split_ifs with hc
    · subst hc
      simp [evalZeroCount_zero]
    · exact evalZeroCount_C_of_ne_zero hc
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, hcard]
  have hsum : ∑ f : restrictDegree (Fin 0) F d, t ^ evalZeroCount f.1 =
      ∑ c : F, t ^ (if c = 0 then 1 else 0) := by
    refine Fintype.sum_equiv e _ (fun c ↦ t ^ (if c = 0 then 1 else 0)) fun f ↦ ?_
    rw [← heval (e f), e.symm_apply_apply]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have herase :
      ∑ c ∈ Finset.univ.erase (0 : F), t ^ (if c = 0 then 1 else 0) =
        ((Fintype.card F : ℝ) - 1) := by
    have hconst : ∑ c ∈ Finset.univ.erase (0 : F), t ^ (if c = 0 then 1 else 0) =
        ∑ _c ∈ Finset.univ.erase (0 : F), (1 : ℝ) :=
      Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [ite_eq_left rfl, pow_one, herase]
  field_simp [hq]
  ring

private lemma pgf_evalZeroCount_restrictDegree_pred_card :
    ∀ (n : ℕ) (F : Type*) [Field F] [Fintype F] (t : ℝ),
      TauCeti.Probability.pgf
          (fun f : restrictDegree (Fin n) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
          (uniformOn Set.univ) t =
        (1 + (t - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n)
  | 0, F, _, _, t => by
    rw [pow_zero, pow_one, pgf_evalZeroCount_restrictDegree_fin_zero]
  | n + 1, F, _, _, t => by
    have hid := identDistrib_evalZeroCount_sum_slices n F
    rw [← TauCeti.Probability.pgf_map hid.aemeasurable_fst, hid.map_eq,
      TauCeti.Probability.pgf_map hid.aemeasurable_snd, TauCeti.Probability.pgf_def]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [integral_prod_pow_evalZeroCount_slices n F (fun _ ↦ t)]
    have hslice (a : F) :
        TauCeti.Probability.pgf
            (fun f : restrictDegree (Fin n) F (Fintype.card F - 1) ↦ evalZeroCount f.1)
            (uniformOn Set.univ) t =
          (1 + (t - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n) :=
      pgf_evalZeroCount_restrictDegree_pred_card n F t
    rw [Finset.prod_congr rfl fun a _ ↦ hslice a, Finset.prod_const, Finset.card_univ,
      ← pow_mul, ← pow_succ]

/-- Multivariable probability-generating function: for every `n : ℕ`, finite field `F` of order
`q = Fintype.card F`, `q - 1 ≤ d`, and `t : ℝ`, the probability-generating function of
`evalZeroCount` on `MvPolynomial.restrictDegree (Fin n) F d` equals
`(1 + (t - 1) / q) ^ (q ^ n)`. -/
theorem pgf_evalZeroCount_restrictDegree {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : Fintype.card F - 1 ≤ d) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1) (uniformOn Set.univ) t =
      (1 + (t - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n) := by
  rw [pgf_evalZeroCount_restrictDegree_eq_of_le hd t,
    pgf_evalZeroCount_restrictDegree_pred_card]

/-- For `1 ≤ n` and `Fintype.card F - 1 ≤ d`, the multivariable PGF equals the
`(Fintype.card F) ^ (n - 1)`-th power of the univariate PGF. -/
theorem pgf_evalZeroCount_restrictDegree_eq_pgf_one_pow {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) (hd : Fintype.card F - 1 ≤ d) (t : ℝ) :
    TauCeti.Probability.pgf
        (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1) (uniformOn Set.univ) t =
      (TauCeti.Probability.pgf
          (fun f : restrictDegree (Fin 1) F d ↦ evalZeroCount f.1)
          (uniformOn Set.univ) t) ^ (Fintype.card F ^ (n - 1)) := by
  rw [pgf_evalZeroCount_restrictDegree hd t,
    pgf_evalZeroCount_restrictDegree_fin_one_of_le F hd t, ← pow_mul, ← pow_succ',
    Nat.sub_add_cancel hn]

/-- **Exact binomial law**: for `Fintype.card F - 1 ≤ d`, `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) F d` under `uniformOn Set.univ` has the binomial distribution
`binomial (Fintype.card F ^ n) (1 / Fintype.card F)`. -/
theorem hasLaw_evalZeroCount_restrictDegree_binomial {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) :
    HasLaw (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1)
      (binomial (Fintype.card F ^ n) ⟨1 / (Fintype.card F : ℝ),
        div_nonneg zero_le_one (Nat.cast_nonneg _),
        div_le_self zero_le_one (Nat.one_le_cast.mpr Fintype.card_pos)⟩)
      (uniformOn Set.univ) := by
  let p : unitInterval := ⟨1 / (Fintype.card F : ℝ),
    div_nonneg zero_le_one (Nat.cast_nonneg _),
    div_le_self zero_le_one (Nat.one_le_cast.mpr Fintype.card_pos)⟩
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d))) :=
    instIsProbabilityMeasure_uniformOn_univ
  have hid : IdentDistrib
      (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1)
      (id : ℕ → ℕ) (uniformOn Set.univ) (binomial (Fintype.card F ^ n) p) := by
    refine TauCeti.Probability.identDistrib_of_pgf_eqOn (measurable_of_finite _).aemeasurable
      aemeasurable_id fun t _ ↦ ?_
    rw [pgf_evalZeroCount_restrictDegree hd t, TauCeti.Probability.pgf_binomial]
    congr 1
    dsimp [p]
    ring
  refine ⟨(measurable_of_finite _).aemeasurable, ?_⟩
  simpa only [Measure.map_id] using hid.map_eq

/-- Exact binomial probability that `evalZeroCount f.1 = k` for a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) F d` (with `q = Fintype.card F` and `q - 1 ≤ d`):
`((q ^ n).choose k : ℝ) * (1 / q) ^ k * (1 - 1 / q) ^ (q ^ n - k)`. -/
theorem probReal_evalZeroCount_restrictDegree_eq_binomial {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) (k : ℕ) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d))).real
        {f | evalZeroCount f.1 = k} =
      ((Fintype.card F ^ n).choose k : ℝ) * (1 / (Fintype.card F : ℝ)) ^ k *
        (1 - 1 / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n - k) := by
  simpa using
    (hasLaw_evalZeroCount_restrictDegree_binomial (n := n) hd).measureReal_eq
      (p := (· = k)) (measurableSet_singleton k) |>.trans (binomial_real_singleton _ k _)

/-! ### 4. Mean and variance -/

/-- Expected number of zeros of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) F d` for `Fintype.card F - 1 ≤ d`, derived directly by
differentiating the PGF at `1`. -/
theorem expectation_evalZeroCount_restrictDegree_from_pgf {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hd : Fintype.card F - 1 ≤ d) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - 1) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d))) :=
    instIsProbabilityMeasure_uniformOn_univ
  rw [expectation_natCast_eq_deriv_pgf_one_of_finite (measurable_of_finite _).aemeasurable]
  have hpgf : TauCeti.Probability.pgf
      (fun f : restrictDegree (Fin n) F d ↦ evalZeroCount f.1) (uniformOn Set.univ) =
      fun t : ℝ ↦ (1 + (t - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n) :=
    funext (pgf_evalZeroCount_restrictDegree hd)
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + (t - 1) / (Fintype.card F : ℝ))
      (1 / (Fintype.card F : ℝ)) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).div_const (Fintype.card F : ℝ)).const_add 1
  have hpow : HasDerivAt
      (fun t : ℝ ↦ (1 + (t - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n))
      ((Fintype.card F ^ n : ℕ) *
        (1 + (1 - 1) / (Fintype.card F : ℝ)) ^ (Fintype.card F ^ n - 1) *
        (1 / (Fintype.card F : ℝ))) 1 :=
    hbase.pow (Fintype.card F ^ n)
  rw [hpgf, hpow.deriv]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sub_self, zero_div, add_zero, one_pow, mul_one, Nat.cast_pow, one_div]
  rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hq, sub_eq_add_neg]

/-- For `1 ≤ n` variables and `Fintype.card F - 1 ≤ d`, the expected number of zeros of a uniform
random polynomial in `MvPolynomial.restrictDegree (Fin n) F d` equals
`(Fintype.card F : ℝ) ^ (n - 1)`, derived from the PGF. -/
theorem expectation_evalZeroCount_restrictDegree_from_pgf_of_pos {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) (hd : Fintype.card F - 1 ≤ d) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ (n - 1) := by
  rw [expectation_evalZeroCount_restrictDegree_from_pgf hd, ← zpow_natCast,
    Int.ofNat_sub hn, Nat.cast_one]

/-- Variance of the number of zeros of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) F d` when `Fintype.card F - 1 ≤ d`. Uses an integer
exponent `(n : ℤ) - 1` so the `n = 0` case accurately gives
`(Fintype.card F : ℝ)⁻¹ * (1 - (Fintype.card F : ℝ)⁻¹)`. -/
theorem variance_evalZeroCount_restrictDegree {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : Fintype.card F - 1 ≤ d) :
    Var[fun f : restrictDegree (Fin n) F d ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - 1) * (1 - 1 / (Fintype.card F : ℝ)) := by
  let p : unitInterval := ⟨1 / (Fintype.card F : ℝ),
    div_nonneg zero_le_one (Nat.cast_nonneg _),
    div_le_self zero_le_one (Nat.one_le_cast.mpr Fintype.card_pos)⟩
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) (binomial (Fintype.card F ^ n) p |>.map Nat.cast)
      (binomial (Fintype.card F ^ n) p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw : HasLaw (fun f : restrictDegree (Fin n) F d ↦ (evalZeroCount f.1 : ℝ))
      (binomial (Fintype.card F ^ n) p |>.map Nat.cast) (uniformOn Set.univ) :=
    hcast.comp (hasLaw_evalZeroCount_restrictDegree_binomial hd)
  rw [TauCeti.Probability.variance_of_hasLaw_binomial hlaw]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  dsimp [p]
  rw [Nat.cast_pow, mul_assoc, mul_comm (1 - 1 / (Fintype.card F : ℝ)), ← mul_assoc, one_div,
    ← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hq, add_comm (-1 : ℤ) n, ← sub_eq_add_neg]

/-- For `1 ≤ n` variables and `Fintype.card F - 1 ≤ d`, the variance of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin n) F d` equals
`(Fintype.card F : ℝ) ^ (n - 1) * (1 - 1 / Fintype.card F)`. -/
theorem variance_evalZeroCount_restrictDegree_of_pos {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) (hd : Fintype.card F - 1 ≤ d) :
    Var[fun f : restrictDegree (Fin n) F d ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] =
      (Fintype.card F : ℝ) ^ (n - 1) * (1 - 1 / (Fintype.card F : ℝ)) := by
  rw [variance_evalZeroCount_restrictDegree hd, ← zpow_natCast, Int.ofNat_sub hn, Nat.cast_one]

/-- Boundary case `n = 0`: for every `d : ℕ`, the variance of `evalZeroCount` on
`MvPolynomial.restrictDegree (Fin 0) F d` equals `q⁻¹ * (1 - q⁻¹)` where `q = Fintype.card F`. -/
theorem variance_evalZeroCount_restrictDegree_fin_zero {d : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    Var[fun f : restrictDegree (Fin 0) F d ↦
        (evalZeroCount f.1 : ℝ); uniformOn Set.univ] =
      (Fintype.card F : ℝ)⁻¹ * (1 - (Fintype.card F : ℝ)⁻¹) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (restrictDegree (Fin 0) F d))) :=
    instIsProbabilityMeasure_uniformOn_univ
  let p : unitInterval := ⟨1 / (Fintype.card F : ℝ),
    div_nonneg zero_le_one (Nat.cast_nonneg _),
    div_le_self zero_le_one (Nat.one_le_cast.mpr Fintype.card_pos)⟩
  have hid_nat : IdentDistrib
      (fun f : restrictDegree (Fin 0) F d ↦ evalZeroCount f.1)
      (id : ℕ → ℕ) (uniformOn Set.univ) (binomial (Fintype.card F ^ 0) p) := by
    refine TauCeti.Probability.identDistrib_of_pgf_eqOn (measurable_of_finite _).aemeasurable
      aemeasurable_id fun t _ ↦ ?_
    rw [pgf_evalZeroCount_restrictDegree_fin_zero, TauCeti.Probability.pgf_binomial, pow_zero,
      pow_one]
    dsimp [p]
    ring
  have hlaw : HasLaw (fun f : restrictDegree (Fin 0) F d ↦ (evalZeroCount f.1 : ℝ))
      (binomial (Fintype.card F ^ 0) p |>.map Nat.cast) (uniformOn Set.univ) := by
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) (binomial (Fintype.card F ^ 0) p |>.map Nat.cast)
        (binomial (Fintype.card F ^ 0) p) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    exact hcast.comp ⟨(measurable_of_finite _).aemeasurable, by simpa using hid_nat.map_eq⟩
  rw [TauCeti.Probability.variance_of_hasLaw_binomial hlaw]
  simp [p, one_div]

/-! ### 5. Intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness in `n = 2` variables over the non-prime finite field
`GaloisField 2 2` (order `4`, `d = 3`) and the prime field `ZMod 3` (order `3`, `d = 2`),
simultaneously verifying the stabilized multivariable PGF, the binomial laws `binomial 16 (1 / 4)`
and `binomial 9 (1 / 3)`, the expectations `4` and `3`, and the variances `3` and `2`. -/
theorem multiVar_witness_galoisField (t : ℝ) :
    TauCeti.Probability.pgf
          (fun f : restrictDegree (Fin 2) (GaloisField 2 2) 3 ↦ evalZeroCount f.1)
          (uniformOn Set.univ) t = (1 + (t - 1) / 4) ^ 16 ∧
      HasLaw
          (fun f : restrictDegree (Fin 2) (GaloisField 2 2) 3 ↦ evalZeroCount f.1)
          (binomial 16 ⟨1 / 4, by norm_num, by norm_num⟩) (uniformOn Set.univ) ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (GaloisField 2 2) 3)))[fun f ↦
          (evalZeroCount f.1 : ℝ)] = (4 : ℝ) ∧
      Var[fun f : restrictDegree (Fin 2) (GaloisField 2 2) 3 ↦
          (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (3 : ℝ) ∧
      TauCeti.Probability.pgf
          (fun f : restrictDegree (Fin 2) (ZMod 3) 2 ↦ evalZeroCount f.1)
          (uniformOn Set.univ) t = (1 + (t - 1) / 3) ^ 9 ∧
      HasLaw
          (fun f : restrictDegree (Fin 2) (ZMod 3) 2 ↦ evalZeroCount f.1)
          (binomial 9 ⟨1 / 3, by norm_num, by norm_num⟩) (uniformOn Set.univ) ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 3) 2)))[fun f ↦
          (evalZeroCount f.1 : ℝ)] = (3 : ℝ) ∧
      Var[fun f : restrictDegree (Fin 2) (ZMod 3) 2 ↦
          (evalZeroCount f.1 : ℝ); uniformOn Set.univ] = (2 : ℝ) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hGF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hZ3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pgf_evalZeroCount_restrictDegree (n := 2) (d := 3) (F := GaloisField 2 2)
      (by omega) t
    rw [hGF] at h
    simpa [show (4 ^ 2 : ℕ) = 16 by norm_num] using h
  · have h := hasLaw_evalZeroCount_restrictDegree_binomial (n := 2) (d := 3)
      (F := GaloisField 2 2) (by omega)
    simpa only [hGF, show (4 ^ 2 : ℕ) = 16 by norm_num, Nat.cast_ofNat] using h
  · have h := expectation_evalZeroCount_restrictDegree_from_pgf (n := 2) (d := 3)
      (F := GaloisField 2 2) (by omega)
    rw [hGF] at h
    simpa using h
  · rw [variance_evalZeroCount_restrictDegree_of_pos (n := 2) (d := 3) (F := GaloisField 2 2)
      (by decide) (by omega), hGF]
    norm_num
  · have h := pgf_evalZeroCount_restrictDegree (n := 2) (d := 2) (F := ZMod 3) (by omega) t
    rw [hZ3] at h
    simpa [show (3 ^ 2 : ℕ) = 9 by norm_num] using h
  · have h := hasLaw_evalZeroCount_restrictDegree_binomial (n := 2) (d := 2) (F := ZMod 3)
      (by omega)
    simpa only [hZ3, show (3 ^ 2 : ℕ) = 9 by norm_num, Nat.cast_ofNat] using h
  · have h := expectation_evalZeroCount_restrictDegree_from_pgf (n := 2) (d := 2) (F := ZMod 3)
      (by omega)
    rw [hZ3] at h
    simpa using h
  · rw [variance_evalZeroCount_restrictDegree_of_pos (n := 2) (d := 2) (F := ZMod 3)
      (by decide) (by omega), hZ3]
    norm_num

end Papers.arxiv_2308_14580
