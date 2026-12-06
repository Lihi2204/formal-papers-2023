module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.Multisets
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Discrete Draw Distributions, Frequentist Learning, and Draw-Delete Identities

Formalizes Section 3 (`DiscDstSec`) of Bart Jacobs and Dario Stein, *Overdrawing Urns using
Categories of Signed Probabilities* (`arXiv:2312.12453`). Defines frequentist learning (`flrn`),
the multinomial, hypergeometric, and Pólya draw distributions (`DrawDstDef`), their bridges to
canonical `TauCeti.Probability` measures on finite types, the draw-delete channel (`DrawDeleteEqn`),
and proves all eight Kleisli channel identities of Proposition `DrawDstProp` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2312_12453.flrn`, `Papers.arxiv_2312_12453.flrnK`,
  `Papers.arxiv_2312_12453.sampleChannel`.
* `Papers.arxiv_2312_12453.multinomialDst`, `Papers.arxiv_2312_12453.hypergeometricDst`,
  `Papers.arxiv_2312_12453.hypergeometricDstK`, `Papers.arxiv_2312_12453.polyaDst`.
* `Papers.arxiv_2312_12453.multinomialDst_weights_eq_multinomialMeasure_real`,
  `Papers.arxiv_2312_12453.hypergeometricDst_weights_eq_multivariateHypergeometricMeasure_real`,
  `Papers.arxiv_2312_12453.polyaDst_weights_eq_dirichletMultinomialMeasure_real`.
* `Papers.arxiv_2312_12453.drawDelete`,
  `Papers.arxiv_2312_12453.drawDelete_eq_hypergeometricDst`.
* `Papers.arxiv_2312_12453.flrn_kleisliComp_hypergeometric`,
  `Papers.arxiv_2312_12453.flrn_kleisliComp_multinomial`,
  `Papers.arxiv_2312_12453.hypergeometric_kleisliComp_multinomial`,
  `Papers.arxiv_2312_12453.hypergeometric_kleisliComp_hypergeometric`,
  `Papers.arxiv_2312_12453.hypergeometric_kleisliComp_drawDelete`,
  `Papers.arxiv_2312_12453.drawDelete_kleisliComp_hypergeometric`,
  `Papers.arxiv_2312_12453.drawDelete_kleisliComp_multinomial`,
  `Papers.arxiv_2312_12453.drawDelete_kleisliComp_polya`.

## Source correspondence

From `act_main.tex` (`arXiv:2312.12453`):
* Equation: `flrn`, `flrn_weights_apply`, `flrnK`, `flrn_map`.
* Definition: `multinomialDst`, `hypergeometricDst`, `polyaDst`.
* Equation: `drawDelete`, `drawDelete_weights_apply`.
* Proposition: items 1–8 proved in `flrn_kleisliComp_hypergeometric` through
  `drawDelete_kleisliComp_polya`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators Nat

namespace Papers.arxiv_2312_12453

/-! ### Frequentist learning and sampling channel (`FlrnEqn`) -/

section FrequentistLearning

variable {X Y : Type*}

/-- Frequentist learning `flrn(m) = m / ‖m‖` normalizing a nonempty multiset to a discrete
distribution (`FlrnEqn`). -/
def flrn (m : X →₀ ℕ) (hm : m ≠ 0) : StdSimplex ℝ X where
  weights := m.mapRange (fun n : ℕ ↦ (n : ℝ) / (mltSize m : ℝ)) (by simp)
  nonneg := fun _ ↦ by simp only [Finsupp.mapRange_apply]; positivity
  total := by
    have hsize_ne : (mltSize m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((mltSize_eq_zero_iff m).not.mpr hm)
    rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl)]
    simp only [Finsupp.sum]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hsz : ∑ x ∈ m.support, m x = mltSize m := (mltSize_def m).symm
    rw [hsz, div_self hsize_ne]

@[simp]
theorem flrn_weights_apply (m : X →₀ ℕ) (hm : m ≠ 0) (x : X) :
    (flrn m hm).weights x = (m x : ℝ) / (mltSize m : ℝ) := by
  simp [flrn]

/-- Frequentist learning restricted to fixed-size multisets `M[K](X)` with `0 < K`. -/
def flrnK {K : ℕ} (hK : 0 < K) (m : MltK X K) : StdSimplex ℝ X :=
  flrn m.1 fun h ↦ by have hm := m.2; rw [h, mltSize_zero] at hm; omega

@[simp]
theorem flrnK_weights_apply {K : ℕ} (hK : 0 < K) (m : MltK X K) (x : X) :
    (flrnK hK m).weights x = (m.1 x : ℝ) / (K : ℝ) := by
  rw [flrnK, flrn_weights_apply, m.2]

/-- Frequentist learning is natural in `X`. -/
theorem flrn_map (f : X → Y) (m : X →₀ ℕ) (hm : m ≠ 0) :
    (flrn m hm).map f =
      flrn (m.mapDomain f) (fun h ↦ hm <| by
        rw [← mltSize_eq_zero_iff]
        have hsz : mltSize (m.mapDomain f) = mltSize m := by
          simp [mltSize_def, Finsupp.sum_mapDomain_index]
        rw [← hsz, h, mltSize_zero]) := by
  classical
  apply toSignedDist_injective
  ext y
  have hsz : mltSize (m.mapDomain f) = mltSize m := by
    simp [mltSize_def, Finsupp.sum_mapDomain_index]
  rw [toSignedDist_map, toSignedDist_apply, flrn_weights_apply, hsz,
    ← SignedDist.weights_apply, SignedDist.weights_map]
  have hw : (flrn m hm).toSignedDist.weights = (flrn m hm).weights :=
    Finsupp.ext fun x ↦ toSignedDist_apply (flrn m hm) x
  have hsub : (flrn m hm).weights.support ⊆ m.support := fun x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h0; apply hx; simp [h0]
  rw [hw, Finsupp.mapDomain, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.single_apply]
  rw [Finset.sum_subset hsub (fun x _ hx ↦ by
    have h0 : (flrn m hm).weights x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [h0]), Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [flrn_weights_apply]
  split_ifs <;> simp

/-- The identity sampling channel `sample : D(X) ⇝ X`. -/
def sampleChannel : StdSimplex ℝ X → StdSimplex ℝ X :=
  id

@[simp]
theorem sampleChannel_apply (ω : StdSimplex ℝ X) : sampleChannel ω = ω := (rfl)

end FrequentistLearning

/-! ### Auxiliary finite multiset sets and size-1 multisets -/

section AuxiliaryMultisets

variable {X Y Z : Type*}

/-- The finite set of size-`K` multisets whose support is contained in a given `Finset X`. -/
def supportedMltFinset (s : Finset X) (K : ℕ) : Finset (MltK X K) := by
  classical
  let f : {k // k ∈ s.piAntidiag K} → MltK X K := fun k ↦
    ⟨Finsupp.onFinset s k.1 (Finset.mem_piAntidiag.mp k.2).2, by
      rw [mltSize_def, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
        (fun _ n ↦ n) (fun _ _ ↦ rfl)]
      exact (Finset.mem_piAntidiag.mp k.2).1⟩
  have hf : Function.Injective f := fun k₁ k₂ h ↦ Subtype.ext <| funext fun x ↦
    congrArg (fun p : MltK X K ↦ p.1 x) h
  exact (s.piAntidiag K).attach.map ⟨f, hf⟩

theorem mem_supportedMltFinset_iff (s : Finset X) (K : ℕ) (m : MltK X K) :
    m ∈ supportedMltFinset s K ↔ m.1.support ⊆ s := by
  classical
  simp only [supportedMltFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact Finsupp.support_onFinset_subset (hf := (Finset.mem_piAntidiag.mp hk).2)
  · intro hsub
    have hk : (fun x ↦ m.1 x) ∈ s.piAntidiag K := by
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun x hx ↦ hsub (Finsupp.mem_support_iff.mpr hx)⟩
      calc ∑ x ∈ s, m.1 x = mltSize m.1 := by
            rw [mltSize_def, Finsupp.sum]
            exact (Finset.sum_subset hsub fun x _ hx ↦
              Finsupp.notMem_support_iff.mp hx).symm
        _ = K := m.2
    exact ⟨fun x ↦ m.1 x, hk, Subtype.ext (Finsupp.ext fun _ ↦ rfl)⟩

/-- Extract the unique element from a size-1 multiset `m ∈ M[1](X)`. -/
def extractOne (m : MltK X 1) : X :=
  ((Finsupp.support_nonempty_iff (f := m.1)).mpr fun h ↦ by
    have hm := m.2; rw [h, mltSize_zero] at hm; omega).choose

theorem extractOne_mem_support (m : MltK X 1) : extractOne m ∈ m.1.support :=
  ((Finsupp.support_nonempty_iff (f := m.1)).mpr fun h ↦ by
    have hm := m.2; rw [h, mltSize_zero] at hm; omega).choose_spec

theorem extractOne_spec (m : MltK X 1) : m.1 = Finsupp.single (extractOne m) 1 := by
  classical
  set x₀ := extractOne m
  have hx₀ : x₀ ∈ m.1.support := extractOne_mem_support m
  have hpos : 1 ≤ m.1 x₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₀)
  have hsum : ∑ x ∈ m.1.support, m.1 x = 1 := by
    have h := m.2; rw [mltSize_def, Finsupp.sum] at h; exact h
  have hsplit : m.1 x₀ + ∑ x ∈ m.1.support.erase x₀, m.1 x = 1 := by
    rw [Finset.add_sum_erase _ _ hx₀, hsum]
  have herase : ∑ x ∈ m.1.support.erase x₀, m.1 x = 0 := by omega
  ext x
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · by_cases hx : x ∈ m.1.support
    · exact Finset.sum_eq_zero_iff.mp herase x (Finset.mem_erase.mpr ⟨Ne.symm h, hx⟩)
    · exact Finsupp.notMem_support_iff.mp hx

/-- Canonical bijection `M[1](X) ≃ X` identifying size-1 multisets with elements of `X`. -/
def mltOneEquiv (X : Type*) : MltK X 1 ≃ X where
  toFun := extractOne
  invFun x := ⟨Finsupp.single x 1, mltSize_single x 1⟩
  left_inv m := Subtype.ext (extractOne_spec m).symm
  right_inv x := by
    have hv := congrArg (fun f : X →₀ ℕ ↦ f x)
      (extractOne_spec ⟨Finsupp.single x 1, mltSize_single x 1⟩)
    simp only [Finsupp.single_eq_same] at hv
    by_contra hne
    rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at hv
    omega

@[simp]
theorem extractOne_single (x : X) : extractOne ⟨Finsupp.single x 1, mltSize_single x 1⟩ = x :=
  (mltOneEquiv X).right_inv x

theorem dstBind_map_right (ω : StdSimplex ℝ X) (c : X → StdSimplex ℝ Y) (g : Y → Z) :
    dstBind ω (fun x ↦ (c x).map g) = (dstBind ω c).map g := by
  apply toSignedDist_injective
  simp [SignedDist.map_bind]

end AuxiliaryMultisets

/-! ### Multinomial, hypergeometric, and Pólya draw distributions (`DrawDstDef`) -/

section DrawDistributions

variable {X : Type*}

/-- Multinomial draw distribution `mn[K](ω) ∈ D(M[K](X))` for an arbitrary color set `X`
(`DrawDstDef` item 1). -/
def multinomialDst (K : ℕ) (ω : StdSimplex ℝ X) : StdSimplex ℝ (MltK X K) where
  weights :=
    Finsupp.onFinset (supportedMltFinset ω.weights.support K)
      (fun m ↦ (mltCoeff m.1 : ℝ) * ∏ x ∈ m.1.support, ω.weights x ^ m.1 x)
      (fun m hm ↦ by
        rw [mem_supportedMltFinset_iff]
        intro x hx
        by_contra hnot
        apply hm
        rw [Finset.prod_eq_zero hx (by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_pow (Finsupp.mem_support_iff.mp hx)]),
          mul_zero])
  nonneg := fun _ ↦ by
    simp only [Finsupp.onFinset_apply]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun x _ ↦ pow_nonneg (ω.nonneg x) _)
  total := by
    classical
    set s := ω.weights.support
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    have hcongr :
        ∑ m ∈ supportedMltFinset s K,
            (mltCoeff m.1 : ℝ) * ∏ x ∈ m.1.support, ω.weights x ^ m.1 x =
          ∑ m ∈ supportedMltFinset s K,
            (Nat.multinomial s m.1 : ℝ) * ∏ x ∈ s, ω.weights x ^ m.1 x := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hsub : m.1.support ⊆ s := (mem_supportedMltFinset_iff s K m).mp hm
      rw [mltCoeff_eq_natMultinomial_of_subset hsub]
      congr 1
      refine Finset.prod_subset hsub fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
    have hbij :
        ∑ m ∈ supportedMltFinset s K,
            (Nat.multinomial s m.1 : ℝ) * ∏ x ∈ s, ω.weights x ^ m.1 x =
          ∑ k ∈ s.piAntidiag K, (Nat.multinomial s k : ℝ) * ∏ x ∈ s, ω.weights x ^ k x :=
      Finset.sum_bij (fun m _ ↦ fun x ↦ m.1 x)
        (fun m hm ↦ Finset.mem_piAntidiag.mpr ⟨by
          have hsub := (mem_supportedMltFinset_iff s K m).mp hm
          calc ∑ x ∈ s, m.1 x = mltSize m.1 := by
                rw [mltSize_def, Finsupp.sum]
                exact (Finset.sum_subset hsub fun _ _ hx ↦
                  Finsupp.notMem_support_iff.mp hx).symm
            _ = K := m.2,
          fun x hx ↦ (mem_supportedMltFinset_iff s K m).mp hm (Finsupp.mem_support_iff.mpr hx)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Finsupp.ext (congrFun h)))
        (fun k hk ↦ ⟨⟨Finsupp.onFinset s k (Finset.mem_piAntidiag.mp hk).2, by
          rw [mltSize_def, Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
            (fun _ n ↦ n) (fun _ _ ↦ rfl)]
          exact (Finset.mem_piAntidiag.mp hk).1⟩,
          (mem_supportedMltFinset_iff s K _).mpr
            (Finsupp.support_onFinset_subset (hf := (Finset.mem_piAntidiag.mp hk).2)), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hcongr, hbij, ← Finset.sum_pow_eq_sum_piAntidiag s ω.weights K]
    have hsum1 : ∑ x ∈ s, ω.weights x = 1 := ω.total
    rw [hsum1, one_pow]

@[simp]
theorem multinomialDst_weights_apply (K : ℕ) (ω : StdSimplex ℝ X) (m : MltK X K) :
    (multinomialDst K ω).weights m =
      (mltCoeff m.1 : ℝ) * ∏ x ∈ m.1.support, ω.weights x ^ m.1 x := by
  simp [multinomialDst]

theorem multinomialDst_support_subset (K : ℕ) (ω : StdSimplex ℝ X) :
    (multinomialDst K ω).weights.support ⊆ supportedMltFinset ω.weights.support K := by
  intro m hm
  rw [mem_supportedMltFinset_iff]
  intro x hx
  by_contra hnot
  apply Finsupp.mem_support_iff.mp hm
  rw [multinomialDst_weights_apply,
    Finset.prod_eq_zero hx (by
      rw [Finsupp.notMem_support_iff.mp hnot, zero_pow (Finsupp.mem_support_iff.mp hx)]),
    mul_zero]

theorem multinomialDst_weights_apply_fintype [Fintype X] (K : ℕ) (ω : StdSimplex ℝ X)
    (m : MltK X K) :
    (multinomialDst K ω).weights m = (mltCoeff m.1 : ℝ) * ∏ x, ω.weights x ^ m.1 x := by
  rw [multinomialDst_weights_apply]
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]

theorem multinomialDst_weights_eq_eval_multinomialPoly [Fintype X] (K : ℕ) (ω : StdSimplex ℝ X)
    (m : MltK X K) :
    (multinomialDst K ω).weights m =
      MvPolynomial.eval ω.weights (multinomialPoly X (fun x ↦ m.1 x)) := by
  rw [multinomialDst_weights_apply_fintype, eval_multinomialPoly, mltCoeff_cast_eq_multinomialCoeff]

theorem multinomialDst_one_map_extractOne (ω : StdSimplex ℝ X) :
    (multinomialDst 1 ω).map extractOne = ω := by
  classical
  apply toSignedDist_injective
  ext x
  have hinj : Function.Injective (extractOne (X := X)) := (mltOneEquiv X).injective
  rw [toSignedDist_map, toSignedDist_apply]
  conv_lhs => rw [← extractOne_single x]
  rw [SignedDist.map_apply_of_injective hinj, toSignedDist_apply, multinomialDst_weights_apply,
    mltCoeff_def, mltSize_single, mltFact_single, Nat.factorial_one, Nat.div_one, Nat.cast_one,
    one_mul, Finsupp.support_single x one_ne_zero, Finset.prod_singleton, Finsupp.single_eq_same,
    pow_one]

/-- Hypergeometric draw distribution `hg[K](v) ∈ D(M[K](X))` for an arbitrary color set `X`
and `K ≤ ‖v‖` (`DrawDstDef` item 2). -/
def hypergeometricDst (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v) : StdSimplex ℝ (MltK X K) := by
  classical
  exact
    { weights :=
        Finsupp.onFinset (subMltFinset v K)
          (fun m ↦ if m.1 ≤ v then (mltChoose v m.1 : ℝ) / ((mltSize v).choose K : ℝ) else 0)
          (fun m hm ↦ by rw [mem_subMltFinset_iff]; by_contra hnot; simp [hnot] at hm)
      nonneg := fun _ ↦ by simp only [Finsupp.onFinset_apply]; split_ifs <;> positivity
      total := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
        simp only [Finsupp.onFinset_apply]
        have hcongr :
            ∑ m ∈ subMltFinset v K,
                (if m.1 ≤ v then (mltChoose v m.1 : ℝ) / ((mltSize v).choose K : ℝ) else 0) =
              ∑ m ∈ subMltFinset v K, (mltChoose v m.1 : ℝ) / ((mltSize v).choose K : ℝ) :=
          Finset.sum_congr rfl fun m hm ↦ by simp [(mem_subMltFinset_iff v K m).mp hm]
        rw [hcongr, ← Finset.sum_div, ← Nat.cast_sum, sum_mltChoose_eq_choose v K]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hK).ne') }

@[simp]
theorem hypergeometricDst_weights_apply (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v)
    (m : MltK X K) [Decidable (m.1 ≤ v)] :
    (hypergeometricDst K v hK).weights m =
      if m.1 ≤ v then (mltChoose v m.1 : ℝ) / ((mltSize v).choose K : ℝ) else 0 := by
  classical
  simp only [hypergeometricDst, Finsupp.onFinset_apply]
  split_ifs <;> simp

theorem hypergeometricDst_weights_apply_of_le (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v)
    {m : MltK X K} (hm : m.1 ≤ v) :
    (hypergeometricDst K v hK).weights m =
      (mltChoose v m.1 : ℝ) / ((mltSize v).choose K : ℝ) := by
  classical
  simp [hypergeometricDst_weights_apply, hm]

theorem hypergeometricDst_weights_apply_of_not_le (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v)
    {m : MltK X K} (hm : ¬ m.1 ≤ v) :
    (hypergeometricDst K v hK).weights m = 0 := by
  classical
  simp [hypergeometricDst_weights_apply, hm]

theorem hypergeometricDst_support_subset (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v) :
    (hypergeometricDst K v hK).weights.support ⊆ subMltFinset v K := by
  classical
  intro m hm
  rw [mem_subMltFinset_iff]
  by_contra hnot
  apply Finsupp.mem_support_iff.mp hm
  rw [hypergeometricDst_weights_apply]
  simp [hnot]

theorem hypergeometricDst_self (v : X →₀ ℕ) :
    hypergeometricDst (mltSize v) v le_rfl = StdSimplex.single ⟨v, rfl⟩ := by
  classical
  apply toSignedDist_injective
  ext m
  rw [toSignedDist_apply, hypergeometricDst_weights_apply, toSignedDist_single,
    SignedDist.single_apply]
  by_cases hm : m = ⟨v, rfl⟩
  · subst hm
    have hch : mltChoose v v = 1 := by
      rw [mltChoose_def]
      exact Finset.prod_eq_one fun x _ ↦ Nat.choose_self (v x)
    simp [hch]
  · have hnotle : ¬ m.1 ≤ v := fun hle ↦ hm <| Subtype.ext <| by
      have hsub : v - m.1 = 0 :=
        (mltSize_eq_zero_iff _).mp (by rw [mltSize_sub_of_le hle, m.2, Nat.sub_self])
      have hadd := tsub_add_cancel_of_le hle
      rw [hsub, zero_add] at hadd
      exact hadd
    simp [hnotle, Ne.symm hm]

/-- Hypergeometric channel `hg[K] : M[L](X) ⇝ M[K](X)` for `K ≤ L`. -/
def hypergeometricDstK {L : ℕ} (K : ℕ) (hKL : K ≤ L) (v : MltK X L) :
    StdSimplex ℝ (MltK X K) :=
  hypergeometricDst K v.1 (by rw [v.2]; exact hKL)

@[simp]
theorem hypergeometricDstK_weights_apply {L : ℕ} (K : ℕ) (hKL : K ≤ L) (v : MltK X L)
    (m : MltK X K) [Decidable (m.1 ≤ v.1)] :
    (hypergeometricDstK K hKL v).weights m =
      if m.1 ≤ v.1 then (mltChoose v.1 m.1 : ℝ) / (L.choose K : ℝ) else 0 := by
  classical
  simp only [hypergeometricDstK, hypergeometricDst_weights_apply, v.2]

theorem hypergeometricDst_one_map_extractOne (v : X →₀ ℕ) (hv : 1 ≤ mltSize v) :
    (hypergeometricDst 1 v hv).map extractOne =
      flrn v (fun h ↦ by rw [h, mltSize_zero] at hv; omega) := by
  classical
  apply toSignedDist_injective
  ext x
  have hinj : Function.Injective (extractOne (X := X)) := (mltOneEquiv X).injective
  rw [toSignedDist_map, toSignedDist_apply, flrn_weights_apply]
  conv_lhs => rw [← extractOne_single x]
  rw [SignedDist.map_apply_of_injective hinj, toSignedDist_apply, hypergeometricDst_weights_apply]
  by_cases hmem : x ∈ v.support
  · have hle : Finsupp.single x 1 ≤ v := fun y ↦ by
      rw [Finsupp.single_apply]
      split_ifs with hy
      · subst hy; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      · exact Nat.zero_le _
    have hch : mltChoose v (Finsupp.single x 1) = v x := by
      rw [mltChoose_def, ← Finset.mul_prod_erase _ _ hmem, Finsupp.single_eq_same,
        Nat.choose_one_right, Finset.prod_eq_one fun y hy ↦ by
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy), Nat.choose_zero_right],
        mul_one]
    simp [hle, hch]
  · have hv0 : v x = 0 := Finsupp.notMem_support_iff.mp hmem
    have hnotle : ¬ Finsupp.single x 1 ≤ v := fun hle ↦ by
      have h1 := hle x; rw [Finsupp.single_eq_same, hv0] at h1; omega
    simp [hnotle, hv0]

theorem flrnK_eq_hypergeometricDstK_one_map {K : ℕ} (hK : 0 < K) (v : MltK X K) :
    flrnK hK v = (hypergeometricDstK 1 hK v).map extractOne := by
  rw [hypergeometricDstK, hypergeometricDst_one_map_extractOne]
  rfl

/-- Pólya draw distribution `pl[K](v) ∈ D(M[K](X))` for a full-support urn `v` on a finite
nonempty type `X` (`DrawDstDef` item 3). -/
def polyaDst [Fintype X] [Nonempty X] (K : ℕ) (v : X →₀ ℕ) (hv : IsFullSupport v) :
    StdSimplex ℝ (MltK X K) where
  weights :=
    Finsupp.equivFunOnFinite.symm fun m ↦
      (mltMultichoose v m.1 : ℝ) / (((mltSize v + K - 1).choose K : ℕ) : ℝ)
  nonneg := fun _ ↦ by simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; positivity
  total := by
    have hL : 1 ≤ mltSize v :=
      (Fintype.card_pos (α := X)).trans_le (card_le_mltSize_of_isFullSupport hv)
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_mltMultichoose_eq_choose hv K]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

@[simp]
theorem polyaDst_weights_apply [Fintype X] [Nonempty X] (K : ℕ) (v : X →₀ ℕ)
    (hv : IsFullSupport v) (m : MltK X K) :
    (polyaDst K v hv).weights m =
      (mltMultichoose v m.1 : ℝ) / (((mltSize v + K - 1).choose K : ℕ) : ℝ) := by
  simp [polyaDst]

theorem polyaDst_onesMlt [Fintype X] [Nonempty X] (K : ℕ) :
    polyaDst K (onesMlt X) (isFullSupport_onesMlt X) = uniformDst (MltK X K) := by
  apply toSignedDist_injective
  ext m
  rw [toSignedDist_apply, toSignedDist_apply, polyaDst_weights_apply, uniformDst_weights_apply,
    mltMultichoose_onesMlt, mltSize_onesMlt, ← card_mltK X K, Nat.cast_one, one_div]

end DrawDistributions

/-! ### Bridges to canonical `TauCeti.Probability` measures -/

section TauCetiBridges

variable {X : Type*}

/-- Convert an `ℝ`-valued discrete distribution to an `NNReal`-valued simplex. -/
def toNNRealSimplex (ω : StdSimplex ℝ X) : StdSimplex NNReal X where
  weights := ω.weights.mapRange Real.toNNReal Real.toNNReal_zero
  nonneg := fun _ ↦ zero_le
  total := by
    apply NNReal.coe_injective
    rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl), Finsupp.sum, NNReal.coe_sum, NNReal.coe_one]
    exact (Finset.sum_congr rfl fun x _ ↦ Real.coe_toNNReal _ (ω.nonneg x)).trans ω.total

@[simp]
theorem toNNRealSimplex_weights_apply (ω : StdSimplex ℝ X) (x : X) :
    ((toNNRealSimplex ω).weights x : ℝ) = ω.weights x := by
  simp [toNNRealSimplex, Real.coe_toNNReal _ (ω.nonneg x)]

theorem multinomialDst_weights_eq_multinomialMeasure_real [Fintype X] (K : ℕ)
    (ω : StdSimplex ℝ X) (m : MltK X K) :
    (multinomialDst K ω).weights m =
      (TauCeti.Probability.multinomialMeasure K (toNNRealSimplex ω)).real {fun x ↦ m.1 x} := by
  have hsum : ∑ x, m.1 x = K := by rw [← mltSize_eq_sum_fintype, m.2]
  rw [TauCeti.Probability.multinomialMeasure_real_singleton,
    multinomialDst_weights_apply_fintype, mltCoeff_cast_eq_div, m.2, mltFact_eq_prod_fintype,
    Nat.cast_prod]
  simp only [hsum, ↓reduceIte, toNNRealSimplex_weights_apply]

theorem hypergeometricDst_weights_eq_multivariateHypergeometricMeasure_real [Fintype X]
    (K : ℕ) (v : X →₀ ℕ) (hK : K ≤ mltSize v) (m : MltK X K) :
    (hypergeometricDst K v hK).weights m =
      (TauCeti.Probability.multivariateHypergeometricMeasure (fun x ↦ v x) K).real
        {fun x ↦ m.1 x} := by
  classical
  have hsum : ∑ x, m.1 x = K := by rw [← mltSize_eq_sum_fintype, m.2]
  rw [TauCeti.Probability.multivariateHypergeometricMeasure_real_singleton,
    hypergeometricDst_weights_apply, mltSize_eq_sum_fintype]
  simp only [hsum, ↓reduceIte]
  split_ifs with hle
  · rw [mltChoose_eq_prod_fintype hle, Nat.cast_prod]
  · simp only [Finsupp.le_def, not_forall, not_le] at hle
    obtain ⟨x, hx⟩ := hle
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (by exact_mod_cast Nat.choose_eq_zero_of_lt hx),
      zero_div]

theorem polyaDst_weights_eq_dirichletMultinomialMeasure_real [Fintype X] [Nonempty X]
    (K : ℕ) (v : X →₀ ℕ) (hv : IsFullSupport v) (m : MltK X K) :
    (polyaDst K v hv).weights m =
      (TauCeti.Probability.dirichletMultinomialMeasure K (fun x ↦ (v x : ℝ))).real
        {fun x ↦ m.1 x} := by
  have hv_pos : ∀ x : X, 0 < v x := (isFullSupport_iff v).mp hv
  have ha : ∀ x : X, (0 : ℝ) < (v x : ℝ) := fun x ↦ Nat.cast_pos.mpr (hv_pos x)
  have hsum : ∑ x, m.1 x = K := by rw [← mltSize_eq_sum_fintype, m.2]
  have hL : 1 ≤ mltSize v :=
    (Fintype.card_pos (α := X)).trans_le (card_le_mltSize_of_isFullSupport hv)
  rw [TauCeti.Probability.dirichletMultinomialMeasure_real_singleton ha,
    polyaDst_weights_apply, mltMultichoose_cast_eq_div hv m.1]
  simp only [hsum, ↓reduceIte]
  have hvsum : ∑ x, (v x : ℝ) = (mltSize v : ℝ) := by
    rw [← Nat.cast_sum, mltSize_eq_sum_fintype]
  have hG_nat : ∀ n : ℕ, 1 ≤ n → Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := fun n hn ↦ by
    have hnat : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hn).symm
    rw [hnat, Real.Gamma_nat_eq_factorial]
  have hG1 : Real.Gamma (mltSize v : ℝ) = ((mltSize v - 1)! : ℝ) := hG_nat _ hL
  have hG2 : Real.Gamma ((mltSize v : ℝ) + (K : ℝ)) = (((mltSize v + K - 1)! : ℕ) : ℝ) := by
    rw [← Nat.cast_add]; exact hG_nat _ (by omega)
  have hGprod :
      ∏ x, Real.Gamma ((v x : ℝ) + (m.1 x : ℝ)) / Real.Gamma (v x : ℝ) =
        (mltFact (v + m.1 - onesMlt X) : ℝ) / (mltFact (v - onesMlt X) : ℝ) := by
    rw [Finset.prod_div_distrib, mltFact_eq_prod_fintype, mltFact_eq_prod_fintype,
      Nat.cast_prod, Nat.cast_prod]
    congr 1
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hx := hv_pos x
      rw [← Nat.cast_add, hG_nat _ (by omega)]
      simp [Finsupp.tsub_apply, Finsupp.add_apply, onesMlt_apply]
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [hG_nat _ (hv_pos x)]
      simp [Finsupp.tsub_apply, onesMlt_apply]
  have hch : (((mltSize v + K - 1).choose K : ℕ) : ℝ) =
      (((mltSize v + K - 1)! : ℕ) : ℝ) / ((K ! : ℝ) * ((mltSize v - 1)! : ℝ)) := by
    have hsub : mltSize v + K - 1 - K = mltSize v - 1 := by omega
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by
      rw [← hsub, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : K ≤ mltSize v + K - 1) :
        (mltSize v + K - 1).choose K * (K ! * (mltSize v - 1)!) = (mltSize v + K - 1)!)
  have hmfact : (∏ x, ((m.1 x)! : ℝ)) = (mltFact m.1 : ℝ) := by
    rw [mltFact_eq_prod_fintype, Nat.cast_prod]
  rw [hvsum, hG1, hG2, hGprod, hch, hmfact]
  have h4 : (mltFact m.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero m.1)
  have h5 : (mltFact (v - onesMlt X) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mltFact_ne_zero _)
  field_simp [h4, h5]

end TauCetiBridges

/-! ### Draw-delete channel (`DrawDeleteEqn`) -/

section DrawDelete

variable {X : Type*}

/-- Draw-delete channel `dd : M[K + 1](X) ⇝ M[K](X)` (`DrawDeleteEqn`), removing a uniformly
drawn ball from a multiset of size `K + 1`:
`dd(v) = ∑_{x ∈ supp(v)} (v(x) / ‖v‖) |v - 1|x⟩⟩`. -/
def drawDelete {K : ℕ} (v : MltK X (K + 1)) : StdSimplex ℝ (MltK X K) := by
  classical
  have hne : v.1.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ by have hv := v.2; rw [h, mltSize_zero] at hv; omega
  let mkSub (x : X) (hx : x ∈ v.1.support) : MltK X K :=
    ⟨v.1 - Finsupp.single x 1, by
      have hle : Finsupp.single x 1 ≤ v.1 := fun y ↦ by
        rw [Finsupp.single_apply]
        split_ifs with hy
        · subst hy; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        · exact Nat.zero_le _
      rw [mltSize_sub_of_le hle, v.2, mltSize_single]; omega⟩
  exact (flrnK (Nat.succ_pos K) v).map fun x ↦
    if hx : x ∈ v.1.support then mkSub x hx else mkSub hne.choose hne.choose_spec

theorem drawDelete_weights_apply {K : ℕ} [DecidableEq X] (v : MltK X (K + 1)) (m : MltK X K) :
    (drawDelete v).weights m =
      ∑ x ∈ v.1.support,
        if v.1 - Finsupp.single x 1 = m.1 then (v.1 x : ℝ) / (mltSize v.1 : ℝ) else 0 := by
  classical
  have hsub : (flrnK (Nat.succ_pos K) v).weights.support ⊆ v.1.support := fun x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h0; apply hx; simp [h0]
  rw [drawDelete]
  change ((flrnK (Nat.succ_pos K) v).map _).weights m = _
  rw [← toSignedDist_apply, toSignedDist_map, ← SignedDist.weights_apply, SignedDist.weights_map]
  have hfw : (flrnK (Nat.succ_pos K) v).toSignedDist.weights =
      (flrnK (Nat.succ_pos K) v).weights := Finsupp.ext fun x ↦ toSignedDist_apply _ x
  rw [hfw, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  rw [Finset.sum_subset hsub (fun x _ hx ↦ by
    have h0 : (flrnK (Nat.succ_pos K) v).weights x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [h0])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Finsupp.single_apply, flrnK_weights_apply, v.2, dite_eq_left hx]
  by_cases hsub' : v.1 - Finsupp.single x 1 = m.1
  · have h1 : (⟨v.1 - Finsupp.single x 1, by
        have hle : Finsupp.single x 1 ≤ v.1 := fun y ↦ by
          rw [Finsupp.single_apply]
          split_ifs with hy
          · subst hy; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          · exact Nat.zero_le _
        rw [mltSize_sub_of_le hle, v.2, mltSize_single]; omega⟩ : MltK X K) = m :=
      Subtype.ext hsub'
    rw [ite_eq_left h1, ite_eq_left hsub']
  · have h1 : (⟨v.1 - Finsupp.single x 1, by
        have hle : Finsupp.single x 1 ≤ v.1 := fun y ↦ by
          rw [Finsupp.single_apply]
          split_ifs with hy
          · subst hy; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          · exact Nat.zero_le _
        rw [mltSize_sub_of_le hle, v.2, mltSize_single]; omega⟩ : MltK X K) ≠ m :=
      fun h ↦ hsub' (congrArg Subtype.val h)
    rw [ite_eq_right h1, ite_eq_right hsub']

theorem drawDelete_eq_hypergeometricDst {K : ℕ} (v : MltK X (K + 1)) :
    drawDelete v = hypergeometricDst K v.1 (by rw [v.2]; omega) := by
  classical
  apply toSignedDist_injective
  ext m
  rw [toSignedDist_apply, toSignedDist_apply, drawDelete_weights_apply,
    hypergeometricDst_weights_apply]
  by_cases hle : m.1 ≤ v.1
  · simp only [hle, ↓reduceIte]
    let d : MltK X 1 := ⟨v.1 - m.1, by rw [mltSize_sub_of_le hle, v.2, m.2]; omega⟩
    set x₀ := extractOne d
    have hv_eq : v.1 = Finsupp.single x₀ 1 + m.1 := by
      rw [← extractOne_spec d, tsub_add_cancel_of_le hle]
    have hx₀_mem : x₀ ∈ v.1.support := by
      rw [Finsupp.mem_support_iff, hv_eq, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hsub_x0 : v.1 - Finsupp.single x₀ 1 = m.1 := by
      rw [hv_eq, add_comm, add_tsub_cancel_right]
    have huniq : ∀ x ∈ v.1.support, v.1 - Finsupp.single x 1 = m.1 → x = x₀ := by
      intro x hx heq
      by_contra hne
      have h1 := congrArg (fun f : X →₀ ℕ ↦ f x) heq
      have h2 := congrArg (fun f : X →₀ ℕ ↦ f x) hsub_x0
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte] at h1
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hne, ↓reduceIte,
        Nat.sub_zero] at h2
      have hpos : 1 ≤ v.1 x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
      omega
    have hlhs :
        ∑ x ∈ v.1.support,
            (if v.1 - Finsupp.single x 1 = m.1 then (v.1 x : ℝ) / (mltSize v.1 : ℝ) else 0) =
          (v.1 x₀ : ℝ) / (mltSize v.1 : ℝ) := by
      rw [Finset.sum_eq_single x₀]
      · simp [hsub_x0]
      · intro x hx hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd (huniq x hx h) hne
      · intro hnot; exact absurd hx₀_mem hnot
    have hch : mltChoose v.1 m.1 = v.1 x₀ := by
      rw [mltChoose_def, ← Finset.mul_prod_erase _ _ hx₀_mem]
      have hx0_term : (v.1 x₀).choose (m.1 x₀) = v.1 x₀ := by
        have hmx0 : v.1 x₀ = m.1 x₀ + 1 := by
          rw [hv_eq, Finsupp.add_apply, Finsupp.single_eq_same]; omega
        rw [hmx0, Nat.choose_succ_self_right]
      have hrest : ∏ y ∈ v.1.support.erase x₀, (v.1 y).choose (m.1 y) = 1 :=
        Finset.prod_eq_one fun y hy ↦ by
          have hmy : v.1 y = m.1 y := by
            rw [hv_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy),
              zero_add]
          rw [hmy, Nat.choose_self]
      rw [hx0_term, hrest, mul_one]
    rw [hlhs, hch, v.2, Nat.choose_succ_self_right]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ tsub_le_self) hle

theorem drawDelete_eq_hypergeometricDstK {K : ℕ} (v : MltK X (K + 1)) :
    drawDelete v = hypergeometricDstK K (Nat.le_succ K) v :=
  drawDelete_eq_hypergeometricDst v

end DrawDelete

/-! ### Channel identities (`DrawDstProp`, items 1–8) -/

section DrawDstProp

variable {X : Type*}

private theorem mltChoose_mul_mltChoose {m w v : X →₀ ℕ} (hmw : m ≤ w) (hwv : w ≤ v) :
    mltChoose v w * mltChoose w m = mltChoose v m * mltChoose (v - m) (w - m) := by
  rw [mltChoose_def v w, mltChoose_eq_prod_of_subset (Finsupp.support_mono hwv) hmw,
    mltChoose_def v m, mltChoose_eq_prod_of_subset (Finsupp.support_mono tsub_le_self)
      (tsub_le_tsub_right hwv m), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [Finsupp.tsub_apply]
  exact Nat.choose_mul (hmw x)

private theorem mltCoeff_mul_mltChoose {m w : X →₀ ℕ} (hmw : m ≤ w) :
    mltCoeff w * mltChoose w m =
      (mltSize w).choose (mltSize m) * mltCoeff m * mltCoeff (w - m) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (mltFact_pos m) (mltFact_pos (w - m)))
  have hsz_le : mltSize m ≤ mltSize w := by
    have hadd := congrArg mltSize (tsub_add_cancel_of_le hmw); rw [mltSize_add] at hadd; omega
  calc mltCoeff w * mltChoose w m * (mltFact m * mltFact (w - m))
      = mltCoeff w * (mltChoose w m * (mltFact m * mltFact (w - m))) := by ring
    _ = mltCoeff w * mltFact w := by rw [mltChoose_mul_mltFact_of_le hmw]
    _ = (mltSize w)! := mltCoeff_mul_mltFact w
    _ = (mltSize w).choose (mltSize m) * (mltSize m)! * (mltSize (w - m))! := by
        rw [mltSize_sub_of_le hmw]; exact (Nat.choose_mul_factorial_mul_factorial hsz_le).symm
    _ = (mltSize w).choose (mltSize m) * (mltCoeff m * mltFact m) *
          (mltCoeff (w - m) * mltFact (w - m)) := by
        rw [mltCoeff_mul_mltFact m, mltCoeff_mul_mltFact (w - m)]
    _ = (mltSize w).choose (mltSize m) * mltCoeff m * mltCoeff (w - m) *
          (mltFact m * mltFact (w - m)) := by ring

private theorem mltMultichoose_add_single_mul [Fintype X] {v : X →₀ ℕ} (hv : IsFullSupport v)
    (m : X →₀ ℕ) (x : X) :
    mltMultichoose v (m + Finsupp.single x 1) * (m x + 1) =
      mltMultichoose v m * (v x + m x) := by
  classical
  rw [mltMultichoose_def, mltMultichoose_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hrest :
      ∏ y ∈ Finset.univ.erase x,
          (v y + (m + Finsupp.single x (1 : ℕ)) y - 1).choose
            ((m + Finsupp.single x (1 : ℕ)) y) =
        ∏ y ∈ Finset.univ.erase x, (v y + m y - 1).choose (m y) :=
    Finset.prod_congr rfl fun y hy ↦ by
      simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy)]
  have hx : 1 ≤ v x := (isFullSupport_iff v).mp hv x
  have hchoose :
      (v x + (m x + 1) - 1).choose (m x + 1) * (m x + 1) =
        (v x + m x - 1).choose (m x) * (v x + m x) := by
    have h1 : v x + (m x + 1) - 1 = (v x + m x - 1) + 1 := by omega
    have h2 : (v x + m x - 1) + 1 = v x + m x := by omega
    rw [h1, ← Nat.add_one_mul_choose_eq (v x + m x - 1) (m x), h2, mul_comm]
  rw [hrest]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  calc
      ((v x + (m x + 1) - 1).choose (m x + 1) *
          ∏ y ∈ Finset.univ.erase x, (v y + m y - 1).choose (m y)) * (m x + 1)
      = ((v x + (m x + 1) - 1).choose (m x + 1) * (m x + 1)) *
          ∏ y ∈ Finset.univ.erase x, (v y + m y - 1).choose (m y) := by ring
    _ = ((v x + m x - 1).choose (m x) * (v x + m x)) *
          ∏ y ∈ Finset.univ.erase x, (v y + m y - 1).choose (m y) := by rw [hchoose]
    _ = _ := by ring

/-- Proposition `DrawDstProp` item 3 (`DrawDstPropHgMn`): `hg[K] ⊙ mn[K + L] = mn[K]`. -/
theorem hypergeometric_kleisliComp_multinomial (K L : ℕ) (ω : StdSimplex ℝ X) :
    dstKleisliComp (hypergeometricDstK K (Nat.le_add_right K L)) (multinomialDst (K + L)) ω =
      multinomialDst K ω := by
  classical
  apply toSignedDist_injective
  ext m
  rw [dstKleisliComp_apply, toSignedDist_apply, toSignedDist_apply, dstBind_weights_apply]
  set s := ω.weights.support
  rw [Finsupp.sum_of_support_subset _ (multinomialDst_support_subset (K + L) ω) _ (by simp)]
  by_cases hm_sub : m.1.support ⊆ s
  · have hfilter :
        ∑ w ∈ supportedMltFinset s (K + L),
            (multinomialDst (K + L) ω).weights w *
              (hypergeometricDstK K (Nat.le_add_right K L) w).weights m =
          ∑ w ∈ (supportedMltFinset s (K + L)).filter (fun w ↦ m.1 ≤ w.1),
            (multinomialDst (K + L) ω).weights w *
              ((mltChoose w.1 m.1 : ℝ) / ((K + L).choose K : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hypergeometricDstK_weights_apply]; split_ifs <;> simp
    have hch_ne : (((K + L).choose K : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right K L)).ne'
    have hbij :
        ∑ w ∈ (supportedMltFinset s (K + L)).filter (fun w ↦ m.1 ≤ w.1),
            (multinomialDst (K + L) ω).weights w *
              ((mltChoose w.1 m.1 : ℝ) / ((K + L).choose K : ℝ)) =
          ∑ u ∈ supportedMltFinset s L,
            (multinomialDst K ω).weights m * (multinomialDst L ω).weights u := by
      refine Finset.sum_bij (fun w hw ↦
        ⟨w.1 - m.1, by rw [mltSize_sub_of_le (Finset.mem_filter.mp hw).2, w.2, m.2]; omega⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        exact (mem_supportedMltFinset_iff s L _).mpr <|
          (Finsupp.support_mono tsub_le_self).trans
            ((mem_supportedMltFinset_iff s (K + L) w).mp (Finset.mem_filter.mp hw).1)
      · intro w₁ hw₁ w₂ hw₂ h
        have hval : w₁.1 - m.1 = w₂.1 - m.1 := congrArg (fun p : MltK X L ↦ p.1) h
        apply Subtype.ext
        rw [← tsub_add_cancel_of_le (Finset.mem_filter.mp hw₁).2,
          ← tsub_add_cancel_of_le (Finset.mem_filter.mp hw₂).2, hval]
      · intro u hu
        let w : MltK X (K + L) := ⟨u.1 + m.1, by rw [mltSize_add, u.2, m.2, add_comm]⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨(mem_supportedMltFinset_iff s (K + L) w).mpr
          (Finsupp.support_add.trans (Finset.union_subset
            ((mem_supportedMltFinset_iff s L u).mp hu) hm_sub)), le_add_self⟩,
          Subtype.ext (add_tsub_cancel_right u.1 m.1)⟩
      · intro w hw
        have hw_sub : w.1.support ⊆ s :=
          (mem_supportedMltFinset_iff s (K + L) w).mp (Finset.mem_filter.mp hw).1
        have hle : m.1 ≤ w.1 := (Finset.mem_filter.mp hw).2
        have hu_sub : (w.1 - m.1).support ⊆ s := (Finsupp.support_mono tsub_le_self).trans hw_sub
        have hcoeff : ((mltCoeff w.1 : ℝ) * (mltChoose w.1 m.1 : ℝ)) /
            (((K + L).choose K : ℕ) : ℝ) = (mltCoeff m.1 : ℝ) * (mltCoeff (w.1 - m.1) : ℝ) := by
          rw [div_eq_iff hch_ne]
          have hnat := mltCoeff_mul_mltChoose hle; rw [w.2, m.2] at hnat
          have hcast : (mltCoeff w.1 : ℝ) * (mltChoose w.1 m.1 : ℝ) =
              (((K + L).choose K : ℕ) : ℝ) * (mltCoeff m.1 : ℝ) *
                (mltCoeff (w.1 - m.1) : ℝ) := by exact_mod_cast hnat
          linarith
        have hpow_eq : ∀ f : X →₀ ℕ, f.support ⊆ s →
            ∏ x ∈ f.support, ω.weights x ^ f x = ∏ x ∈ s, ω.weights x ^ f x := fun f hf ↦
          Finset.prod_subset hf fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
        have hprod :
            ∏ x ∈ w.1.support, ω.weights x ^ w.1 x =
              (∏ x ∈ m.1.support, ω.weights x ^ m.1 x) *
                (∏ x ∈ (w.1 - m.1).support, ω.weights x ^ (w.1 - m.1) x) := by
          rw [hpow_eq w.1 hw_sub, hpow_eq m.1 hm_sub, hpow_eq (w.1 - m.1) hu_sub,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun x _ ↦ by
            rw [← pow_add, Finsupp.tsub_apply, add_tsub_cancel_of_le (hle x)]
        simp only [multinomialDst_weights_apply]
        calc (mltCoeff w.1 : ℝ) * (∏ x ∈ w.1.support, ω.weights x ^ w.1 x) *
              ((mltChoose w.1 m.1 : ℝ) / (((K + L).choose K : ℕ) : ℝ))
            = (((mltCoeff w.1 : ℝ) * (mltChoose w.1 m.1 : ℝ)) /
                (((K + L).choose K : ℕ) : ℝ)) * (∏ x ∈ w.1.support, ω.weights x ^ w.1 x) := by ring
          _ = _ := by rw [hcoeff, hprod]; ring
    rw [hfilter, hbij, ← Finset.mul_sum]
    have hsum1 : ∑ u ∈ supportedMltFinset s L, (multinomialDst L ω).weights u = 1 := by
      rw [← Finsupp.sum_of_support_subset _ (multinomialDst_support_subset L ω) (fun _ r ↦ r)
        (fun _ _ ↦ rfl)]
      exact (multinomialDst L ω).total
    rw [hsum1, mul_one]
  · have hrhs : (multinomialDst K ω).weights m = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hm_sub <|
        (mem_supportedMltFinset_iff s K m).mp (multinomialDst_support_subset K ω h)
    rw [hrhs]
    exact Finset.sum_eq_zero fun w hw ↦ by
      have hnot : ¬ m.1 ≤ w.1 := fun hle ↦
        hm_sub ((Finsupp.support_mono hle).trans ((mem_supportedMltFinset_iff s (K + L) w).mp hw))
      simp [hnot]

/-- General composition of hypergeometric channels for `K ≤ M ≤ N`. -/
theorem hypergeometric_kleisliComp_hypergeometric_le {K M N : ℕ} (hKM : K ≤ M) (hMN : M ≤ N)
    (v : MltK X N) :
    dstKleisliComp (hypergeometricDstK K hKM) (hypergeometricDstK M hMN) v =
      hypergeometricDstK K (le_trans hKM hMN) v := by
  classical
  apply toSignedDist_injective
  ext m
  rw [dstKleisliComp_apply, toSignedDist_apply, toSignedDist_apply, dstBind_weights_apply]
  have hsupp_sub : (hypergeometricDstK M hMN v).weights.support ⊆ subMltFinset v.1 M :=
    hypergeometricDst_support_subset M v.1 (by rw [v.2]; exact hMN)
  rw [Finsupp.sum_of_support_subset _ hsupp_sub _ (by simp)]
  by_cases hmv : m.1 ≤ v.1
  · rw [hypergeometricDstK_weights_apply]
    simp only [hmv, ↓reduceIte]
    have hfilter :
        ∑ w ∈ subMltFinset v.1 M,
            (hypergeometricDstK M hMN v).weights w * (hypergeometricDstK K hKM w).weights m =
          ∑ w ∈ (subMltFinset v.1 M).filter (fun w ↦ m.1 ≤ w.1),
            ((mltChoose v.1 w.1 * mltChoose w.1 m.1 : ℕ) : ℝ) /
              ((N.choose M : ℝ) * (M.choose K : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwv : w.1 ≤ v.1 := (mem_subMltFinset_iff v.1 M w).mp hw
      rw [hypergeometricDstK_weights_apply, hypergeometricDstK_weights_apply]
      simp only [hwv, ↓reduceIte]
      split_ifs <;> [ (push_cast; ring) ; simp ]
    rw [hfilter, ← Finset.sum_div, ← Nat.cast_sum]
    have hsum_nat :
        ∑ w ∈ (subMltFinset v.1 M).filter (fun w ↦ m.1 ≤ w.1),
            mltChoose v.1 w.1 * mltChoose w.1 m.1 =
          mltChoose v.1 m.1 * (N - K).choose (M - K) := by
      have hrew :
          ∑ w ∈ (subMltFinset v.1 M).filter (fun w ↦ m.1 ≤ w.1),
              mltChoose v.1 w.1 * mltChoose w.1 m.1 =
            ∑ w ∈ (subMltFinset v.1 M).filter (fun w ↦ m.1 ≤ w.1),
              mltChoose v.1 m.1 * mltChoose (v.1 - m.1) (w.1 - m.1) :=
        Finset.sum_congr rfl fun w hw ↦
          mltChoose_mul_mltChoose (Finset.mem_filter.mp hw).2
            ((mem_subMltFinset_iff v.1 M w).mp (Finset.mem_filter.mp hw).1)
      rw [hrew, ← Finset.mul_sum]
      congr 1
      have hbij :
          ∑ w ∈ (subMltFinset v.1 M).filter (fun w ↦ m.1 ≤ w.1),
              mltChoose (v.1 - m.1) (w.1 - m.1) =
            ∑ u ∈ subMltFinset (v.1 - m.1) (M - K), mltChoose (v.1 - m.1) u.1 := by
        refine Finset.sum_bij (fun w hw ↦
          ⟨w.1 - m.1, by rw [mltSize_sub_of_le (Finset.mem_filter.mp hw).2, w.2, m.2]⟩)
          ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro w hw
          exact (mem_subMltFinset_iff _ _ _).mpr <|
            tsub_le_tsub_right ((mem_subMltFinset_iff v.1 M w).mp (Finset.mem_filter.mp hw).1) m.1
        · intro w₁ hw₁ w₂ hw₂ h
          have hval : w₁.1 - m.1 = w₂.1 - m.1 := congrArg (fun p : MltK X (M - K) ↦ p.1) h
          apply Subtype.ext
          rw [← tsub_add_cancel_of_le (Finset.mem_filter.mp hw₁).2,
            ← tsub_add_cancel_of_le (Finset.mem_filter.mp hw₂).2, hval]
        · intro u hu
          have hule := (mem_subMltFinset_iff (v.1 - m.1) (M - K) u).mp hu
          let w : MltK X M := ⟨u.1 + m.1, by rw [mltSize_add, u.2, m.2]; omega⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨(mem_subMltFinset_iff v.1 M w).mpr
            ((add_le_add_left hule m.1).trans_eq (tsub_add_cancel_of_le hmv)), le_add_self⟩,
            Subtype.ext (add_tsub_cancel_right u.1 m.1)⟩
      rw [hbij, sum_mltChoose_eq_choose, mltSize_sub_of_le hmv, v.2, m.2]
    rw [hsum_nat, Nat.cast_mul]
    have hch_id : (N.choose M : ℝ) * (M.choose K : ℝ) =
        (N.choose K : ℝ) * ((N - K).choose (M - K) : ℝ) := by
      exact_mod_cast Nat.choose_mul hKM
    rw [hch_id, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')]
  · rw [hypergeometricDstK_weights_apply]
    simp only [hmv, ↓reduceIte]
    exact Finset.sum_eq_zero fun w hw ↦ by
      have hnot : ¬ m.1 ≤ w.1 := fun hmw ↦ hmv (hmw.trans ((mem_subMltFinset_iff v.1 M w).mp hw))
      simp [hnot]

/-- Proposition `DrawDstProp` item 4 (`DrawDstPropHgHg`): `hg[K] ⊙ hg[K + L] = hg[K]`. -/
theorem hypergeometric_kleisliComp_hypergeometric {N : ℕ} (K L : ℕ) (hKLN : K + L ≤ N)
    (v : MltK X N) :
    dstKleisliComp (hypergeometricDstK K (Nat.le_add_right K L)) (hypergeometricDstK (K + L) hKLN)
      v = hypergeometricDstK K (le_trans (Nat.le_add_right K L) hKLN) v :=
  hypergeometric_kleisliComp_hypergeometric_le (Nat.le_add_right K L) hKLN v

/-- Proposition `DrawDstProp` item 1 (`DrawDstPropFlrnHg`): `flrn ⊙ hg[K] = flrn`. -/
theorem flrn_kleisliComp_hypergeometric {K L : ℕ} (hK : 0 < K) (hKL : K ≤ L) (v : MltK X L) :
    dstKleisliComp (flrnK hK) (hypergeometricDstK K hKL) v =
      flrnK (lt_of_lt_of_le hK hKL) v := by
  rw [dstKleisliComp_apply,
    show flrnK hK = fun m : MltK X K ↦ (hypergeometricDstK 1 hK m).map extractOne from
      funext fun m ↦ flrnK_eq_hypergeometricDstK_one_map hK m,
    dstBind_map_right, ← dstKleisliComp_apply,
    hypergeometric_kleisliComp_hypergeometric_le hK hKL v,
    ← flrnK_eq_hypergeometricDstK_one_map (lt_of_lt_of_le hK hKL) v]

/-- Proposition `DrawDstProp` item 2 (`DrawDstPropFlrnMn`): `flrn ⊙ mn[K] = sample`. -/
theorem flrn_kleisliComp_multinomial {K : ℕ} (hK : 0 < K) (ω : StdSimplex ℝ X) :
    dstKleisliComp (flrnK hK) (multinomialDst K) ω = sampleChannel ω := by
  obtain ⟨k, rfl⟩ : ∃ k, K = 1 + k := ⟨K - 1, by omega⟩
  rw [dstKleisliComp_apply, sampleChannel_apply,
    show flrnK hK = fun m : MltK X (1 + k) ↦ (hypergeometricDstK 1 hK m).map extractOne from
      funext fun m ↦ flrnK_eq_hypergeometricDstK_one_map hK m,
    dstBind_map_right, ← dstKleisliComp_apply,
    hypergeometric_kleisliComp_multinomial 1 k ω, multinomialDst_one_map_extractOne]

/-- Proposition `DrawDstProp` item 5 (`DrawDstPropHgDD`): `hg[K] ⊙ dd = hg[K]`. -/
theorem hypergeometric_kleisliComp_drawDelete {L : ℕ} (K : ℕ) (hKL : K ≤ L) (v : MltK X (L + 1)) :
    dstKleisliComp (hypergeometricDstK K hKL) drawDelete v =
      hypergeometricDstK K (Nat.le_succ_of_le hKL) v := by
  rw [dstKleisliComp_apply, drawDelete_eq_hypergeometricDstK, ← dstKleisliComp_apply]
  exact hypergeometric_kleisliComp_hypergeometric_le hKL (Nat.le_succ L) v

/-- Proposition `DrawDstProp` item 6 (`DrawDstPropDDHg`): `dd ⊙ hg[K + 1] = hg[K]`. -/
theorem drawDelete_kleisliComp_hypergeometric {L : ℕ} (K : ℕ) (hKL : K + 1 ≤ L) (v : MltK X L) :
    dstKleisliComp drawDelete (hypergeometricDstK (K + 1) hKL) v =
      hypergeometricDstK K (Nat.le_of_succ_le hKL) v := by
  rw [dstKleisliComp_apply,
    show (drawDelete : MltK X (K + 1) → StdSimplex ℝ (MltK X K)) =
      hypergeometricDstK K (Nat.le_succ K) from funext fun w ↦ drawDelete_eq_hypergeometricDstK w,
    ← dstKleisliComp_apply]
  exact hypergeometric_kleisliComp_hypergeometric_le (Nat.le_succ K) hKL v

/-- Proposition `DrawDstProp` item 7 (`DrawDstPropDDMn`): `dd ⊙ mn[K + 1] = mn[K]`. -/
theorem drawDelete_kleisliComp_multinomial (K : ℕ) (ω : StdSimplex ℝ X) :
    dstKleisliComp drawDelete (multinomialDst (K + 1)) ω = multinomialDst K ω := by
  rw [dstKleisliComp_apply,
    show (drawDelete : MltK X (K + 1) → StdSimplex ℝ (MltK X K)) =
      hypergeometricDstK K (Nat.le_succ K) from funext fun w ↦ drawDelete_eq_hypergeometricDstK w,
    ← dstKleisliComp_apply]
  exact hypergeometric_kleisliComp_multinomial K 1 ω

/-- Proposition `DrawDstProp` item 8 (`DrawDstPropDDPl`): `dd ⊙ pl[K + 1] = pl[K]`. -/
theorem drawDelete_kleisliComp_polya [Fintype X] [Nonempty X] (K : ℕ) (v : X →₀ ℕ)
    (hv : IsFullSupport v) :
    dstBind (polyaDst (K + 1) v hv) drawDelete = polyaDst K v hv := by
  classical
  apply toSignedDist_injective
  ext m
  have hL : 1 ≤ mltSize v :=
    (Fintype.card_pos (α := X)).trans_le (card_le_mltSize_of_isFullSupport hv)
  rw [toSignedDist_apply, toSignedDist_apply, dstBind_weights_apply_fintype, polyaDst_weights_apply]
  have hdd_sum : ∀ w : MltK X (K + 1),
      (drawDelete w).weights m =
        ∑ x : X,
          if w = ⟨m.1 + Finsupp.single x 1, by simp [m.2]⟩
          then ((m.1 x + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) else 0 := by
    intro w
    rw [drawDelete_weights_apply, w.2]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ w.1.support)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hle : Finsupp.single x 1 ≤ w.1 := fun y ↦ by
        rw [Finsupp.single_apply]
        split_ifs with hy
        · subst hy; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        · exact Nat.zero_le _
      by_cases h1 : w = ⟨m.1 + Finsupp.single x 1, by simp [m.2]⟩
      · have hw1 : w.1 = m.1 + Finsupp.single x 1 := congrArg Subtype.val h1
        have hsub : w.1 - Finsupp.single x 1 = m.1 := by rw [hw1, add_tsub_cancel_right]
        rw [ite_eq_left h1, ite_eq_left hsub, hw1, Finsupp.add_apply, Finsupp.single_eq_same,
          Nat.cast_add, Nat.cast_one]
      · have hnot : w.1 - Finsupp.single x 1 ≠ m.1 := fun hsub ↦ h1 <| by
          apply Subtype.ext
          change w.1 = m.1 + Finsupp.single x 1
          rw [← hsub, tsub_add_cancel_of_le hle]
        rw [ite_eq_right h1, ite_eq_right hnot]
    · intro x _ hx
      have hneq : w ≠ ⟨m.1 + Finsupp.single x 1, by simp [m.2]⟩ := fun heq ↦ by
        have hv1 := congrArg (fun p : MltK X (K + 1) ↦ p.1 x) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hv1
        have hw0 : w.1 x = 0 := Finsupp.notMem_support_iff.mp hx
        omega
      simp [hneq]
  simp_rw [hdd_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcollapse :
      ∑ x : X, ∑ w : MltK X (K + 1),
          (polyaDst (K + 1) v hv).weights w *
            (if w = ⟨m.1 + Finsupp.single x 1, by simp [m.2]⟩
             then ((m.1 x + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) else 0) =
        ∑ x : X,
          ((mltMultichoose v (m.1 + Finsupp.single x 1) * (m.1 x + 1) : ℕ) : ℝ) /
            ((((mltSize v + (K + 1) - 1).choose (K + 1) * (K + 1) : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single ⟨m.1 + Finsupp.single x 1, by simp [m.2]⟩]
    · simp only [↓reduceIte, polyaDst_weights_apply]
      rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    · intro w _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hcollapse, ← Finset.sum_div, ← Nat.cast_sum]
  have hnum :
      ∑ x : X, mltMultichoose v (m.1 + Finsupp.single x 1) * (m.1 x + 1) =
        mltMultichoose v m.1 * (mltSize v + K) := by
    simp_rw [mltMultichoose_add_single_mul hv m.1, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← mltSize_eq_sum_fintype, m.2]
  have hden :
      (mltSize v + (K + 1) - 1).choose (K + 1) * (K + 1) =
        (mltSize v + K - 1).choose K * (mltSize v + K) := by
    have h1 : mltSize v + (K + 1) - 1 = (mltSize v + K - 1) + 1 := by omega
    have h2 : (mltSize v + K - 1) + 1 = mltSize v + K := by omega
    rw [h1, ← Nat.add_one_mul_choose_eq (mltSize v + K - 1) K, h2, mul_comm]
  rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (by omega))

end DrawDstProp

end Papers.arxiv_2312_12453
