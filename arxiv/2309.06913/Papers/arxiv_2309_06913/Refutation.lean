module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, Erik Voogd,
   "Joint Distributions in Probabilistic Semantics", arXiv:2309.06913,
   https://arxiv.org/abs/2309.06913, DOI: https://doi.org/10.46298/entics.12279. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2309_06913.Composition
public import Papers.arxiv_2309_06913.Discrete

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutation of the Unqualified Composition Corollary and Non-Vacuity Witnesses

This module formalizes two complementary components for `arXiv:2309.06913`:

1. **Disproof of the unqualified Corollary (`main.tex:679–681`)**: We construct two non-empty,
   countably generated probability spaces `ParitySubspace` and `ComplParitySubspace` as
   complementary outer-measure-`1` subsets of the Cantor space `ℕ → Bool` equipped with the fair
   coin product measure `fairCoinMeasure`, together with genuine couplings
   `counterexampleTheta : Measure (ParitySubspace × (ℕ → Bool))` (arising from the deterministic
   inclusion Markov kernel) and `counterexampleEta : Measure ((ℕ → Bool) × ComplParitySubspace)`.
   Their rectangle composition `compRect` evaluates to `fairCoinMeasure (E ∩ F)` on measurable
   rectangles `(Subtype.val ⁻¹' E) ×ˢ (Subtype.val ⁻¹' F)`, which cannot extend to any countably
   additive measure on `ParitySubspace × ComplParitySubspace` because the finite prefix-diagonal
   approximations decrease to `∅` while having constant `compRect`-sum `1`. This refutes the
   Corollary even when all spaces are non-empty and countably generated, the middle space `Y` is
   standard Borel, and one coupling comes from a Markov kernel.

2. **Disproof of the set-theoretic projection claim (`main.tex:717`)**: We exhibit a concrete
   decreasing sequence of finite disjoint unions of rectangles in `ℕ × ℕ` with empty intersection
   whose left and right projection intersections are both nonempty.

3. **Non-degenerate joint-hypothesis non-vacuity witnesses**: We exhibit non-trivial finite and
   standard Borel probability spaces, non-identity Markov kernels, couplings, and measures with
   nonzero singular and absolutely continuous parts witnessing the main positive definitions and
   theorems of Sections 3–6.

## Main definitions

- `Papers.arxiv_2309_06913.fairCoin`: fair coin probability measure on `Bool`.
- `Papers.arxiv_2309_06913.fairCoinMeasure`: fair coin product measure on `ℕ → Bool`.
- `Papers.arxiv_2309_06913.paritySet`: tail-equivalence parity subset of `ℕ → Bool` with
  inner measure `0` and outer measure `1`.
- `Papers.arxiv_2309_06913.ParitySubspace`, `Papers.arxiv_2309_06913.ComplParitySubspace`:
  complementary countably generated probability subspaces of `ℕ → Bool`.
- `Papers.arxiv_2309_06913.counterexampleTheta`, `Papers.arxiv_2309_06913.counterexampleEta`:
  couplings whose rectangle composition fails to extend to a countably additive measure.

## Main results

- `Papers.arxiv_2309_06913.corollary_refuted_on_paritySubspaces`: non-existence of a measure
  extending `compRect counterexampleTheta counterexampleEta fairCoinMeasure`.
- `Papers.arxiv_2309_06913.corollary_refuted`: self-contained refutation of the Corollary
  (`main.tex:679–681`) under all standing and local hypotheses (including `CountablyGenerated`,
  `StandardBorelSpace Y`, and a Markov-kernel first coupling).
- `Papers.arxiv_2309_06913.projection_inter_claim_refuted`: concrete counterexample to the
  set-theoretic projection claim at `main.tex:717`.
- `Papers.arxiv_2309_06913.nonvacuity_discrete`,
  `Papers.arxiv_2309_06913.nonvacuity_lebesgue_radon_nikodym`,
  `Papers.arxiv_2309_06913.nonvacuity_stdBorel_embedding`: non-degenerate joint-hypothesis
  witnesses for the positive theorems.

## References

- Dexter Kozen, Alexandra Silva, Erik Voogd, *Joint Distributions in Probabilistic Semantics*,
  `arXiv:2309.06913`, ENTICS 2023, DOI `10.46298/entics.12279`.
-/

namespace Papers.arxiv_2309_06913

open MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Topology

public section

section CantorSpaceParity

/-- Fair coin probability measure on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `fairCoin` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

private lemma fairCoin_map_not : fairCoin.map (!·) = fairCoin := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [fairCoin, Set.indicator, ht, hf, add_comm]

/-- Infinite product of fair coins on the Cantor space `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoin)

/-- `fairCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  unfold fairCoinMeasure
  infer_instance

/-- Flipping the coordinates in a finite set `I : Finset ℕ`. -/
private def flipFinset (I : Finset ℕ) (x : ℕ → Bool) (n : ℕ) : Bool :=
  if n ∈ I then !(x n) else x n

private lemma measurable_flipFinset (I : Finset ℕ) : Measurable (flipFinset I) := by
  refine Measurable.of_eval fun n ↦ ?_
  by_cases hn : n ∈ I
  · simp only [flipFinset, hn, ↓reduceIte]
    exact (measurable_of_countable _).comp (measurable_pi_apply n)
  · simp only [flipFinset, hn, ↓reduceIte]
    exact measurable_pi_apply n

private lemma flipFinset_comp (I J : Finset ℕ) (x : ℕ → Bool) :
    flipFinset I (flipFinset J x) = flipFinset (symmDiff I J) x := by
  funext n
  simp only [flipFinset, Finset.mem_symmDiff]
  by_cases hI : n ∈ I <;> by_cases hJ : n ∈ J <;> simp [hI, hJ]

private lemma flipFinset_empty (x : ℕ → Bool) : flipFinset ∅ x = x := by
  funext n
  simp [flipFinset]

private lemma fairCoinMeasure_map_flipFinset (I : Finset ℕ) :
    fairCoinMeasure.map (flipFinset I) = fairCoinMeasure := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ fairCoin)
    (f := fun n b ↦ if n ∈ I then !b else b) (fun _ ↦ measurable_of_countable _)
  change fairCoinMeasure.map (fun x n ↦ if n ∈ I then !(x n) else x n) = fairCoinMeasure
  rw [fairCoinMeasure, h]
  congr 1
  funext n
  by_cases hn : n ∈ I
  · simp [hn, fairCoin_map_not]
  · simp [hn]

private lemma fairCoinMeasure_preimage_flipFinset (I : Finset ℕ) {s : Set (ℕ → Bool)}
    (hs : MeasurableSet s) :
    fairCoinMeasure (flipFinset I ⁻¹' s) = fairCoinMeasure s := by
  rw [← Measure.map_apply (measurable_flipFinset I) hs, fairCoinMeasure_map_flipFinset]

/-- Tail-equivalence setoid on `ℕ → Bool`: two sequences are equivalent iff they differ at finitely
many indices. -/
private def tailSetoid : Setoid (ℕ → Bool) where
  r x y := {n : ℕ | x n ≠ y n}.Finite
  iseqv :=
    { refl := fun x ↦ by simp
      symm := fun {x y} h ↦ by
        convert h using 1
        ext n
        exact ne_comm
      trans := fun {x y z} hxy hyz ↦ by
        refine (hxy.union hyz).subset fun n hn ↦ ?_
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (h.1.trans h.2) }

private noncomputable def tailRep (x : ℕ → Bool) : ℕ → Bool :=
  Quotient.out (Quotient.mk tailSetoid x)

private lemma tailEquiv_tailRep (x : ℕ → Bool) : {n : ℕ | x n ≠ tailRep x n}.Finite := by
  have h : tailSetoid.r (tailRep x) x := Quotient.exact (Quotient.out_eq (Quotient.mk tailSetoid x))
  exact tailSetoid.iseqv.symm h

private lemma tailRep_flipFinset (I : Finset ℕ) (x : ℕ → Bool) :
    tailRep (flipFinset I x) = tailRep x := by
  unfold tailRep
  congr 1
  refine Quotient.sound ?_
  refine I.finite_toSet.subset fun n hn ↦ ?_
  by_contra hI
  simp [flipFinset, hI] at hn

private noncomputable def diffFinset (x : ℕ → Bool) : Finset ℕ :=
  (tailEquiv_tailRep x).toFinset

private lemma mem_diffFinset (x : ℕ → Bool) (n : ℕ) :
    n ∈ diffFinset x ↔ x n ≠ tailRep x n :=
  Set.Finite.mem_toFinset _

private lemma diffFinset_flipFinset (I : Finset ℕ) (x : ℕ → Bool) :
    diffFinset (flipFinset I x) = symmDiff I (diffFinset x) := by
  ext n
  simp only [mem_diffFinset, tailRep_flipFinset, Finset.mem_symmDiff, flipFinset]
  by_cases hI : n ∈ I <;> cases x n <;> cases tailRep x n <;> simp [hI]

private lemma even_card_symmDiff_iff (I J : Finset ℕ) :
    Even (symmDiff I J).card ↔ (Even I.card ↔ Even J.card) := by
  have hdisj : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hsymm : symmDiff I J = (I \ J) ∪ (J \ I) := by
    ext a
    simp [Finset.mem_symmDiff]
  have hcard : (symmDiff I J).card = (I \ J).card + (J \ I).card := by
    rw [hsymm, Finset.card_union_of_disjoint hdisj]
  have h1 : (I \ J).card + (I ∩ J).card = I.card := Finset.card_sdiff_add_card_inter I J
  have h2 : (J \ I).card + (I ∩ J).card = J.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter J I
  simp only [Nat.even_iff]
  omega

/-- The parity subset of `ℕ → Bool` consisting of sequences differing from their tail-equivalence
representative at an even number of coordinates. Both `paritySet` and `paritySetᶜ` have
`fairCoinMeasure`-inner measure `0` and outer measure `1`. -/
noncomputable def paritySet : Set (ℕ → Bool) :=
  {x | Even (diffFinset x).card}

private lemma flipFinset_mem_paritySet_iff (I : Finset ℕ) (x : ℕ → Bool) :
    flipFinset I x ∈ paritySet ↔ (Even I.card ↔ x ∈ paritySet) := by
  change Even (diffFinset (flipFinset I x)).card ↔ (Even I.card ↔ Even (diffFinset x).card)
  rw [diffFinset_flipFinset, even_card_symmDiff_iff]

private lemma even_card_symmDiff_singletons (n : ℕ) :
    Even (symmDiff ({n} : Finset ℕ) ({0} : Finset ℕ)).card := by
  rw [even_card_symmDiff_iff]
  simp

/-- Every measurable subset of `paritySet` has `fairCoinMeasure` zero. -/
theorem fairCoinMeasure_eq_zero_of_subset_paritySet {E : Set (ℕ → Bool)} (hE : MeasurableSet E)
    (hsub : E ⊆ paritySet) :
    fairCoinMeasure E = 0 := by
  let F : Set (ℕ → Bool) := ⋃ (I : Finset ℕ) (_ : Even I.card), flipFinset I ⁻¹' E
  have hF_meas : MeasurableSet F :=
    MeasurableSet.iUnion fun I ↦ MeasurableSet.iUnion fun _ ↦ (measurable_flipFinset I) hE
  have hEF : E ⊆ F := fun x hx ↦ by
    refine Set.mem_iUnion₂.mpr ⟨∅, by simp, ?_⟩
    simpa [flipFinset_empty] using hx
  have hFsub : F ⊆ paritySet := by
    intro x hx
    obtain ⟨I, hI, hxI⟩ := Set.mem_iUnion₂.mp hx
    exact ((flipFinset_mem_paritySet_iff I x).mp (hsub hxI)).mp hI
  have hdisj : Disjoint F (flipFinset {0} ⁻¹' F) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : x ∈ paritySet := hFsub hx1
    have h2 : flipFinset {0} x ∈ paritySet := hFsub hx2
    have h0 : Even ({0} : Finset ℕ).card := ((flipFinset_mem_paritySet_iff {0} x).mp h2).mpr h1
    simp at h0
  have hshift : ∀ n : ℕ, flipFinset {n} ⁻¹' F = flipFinset {0} ⁻¹' F := by
    intro n
    ext x
    simp only [F, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨I, hI, hmem⟩
      refine ⟨symmDiff I (symmDiff {n} {0}), ?_, ?_⟩
      · rw [even_card_symmDiff_iff]
        exact ⟨fun _ ↦ even_card_symmDiff_singletons n, fun _ ↦ hI⟩
      · rw [flipFinset_comp, symmDiff_assoc, symmDiff_assoc, symmDiff_self, symmDiff_bot]
        rwa [flipFinset_comp] at hmem
    · rintro ⟨J, hJ, hmem⟩
      refine ⟨symmDiff J (symmDiff {n} {0}), ?_, ?_⟩
      · rw [even_card_symmDiff_iff]
        exact ⟨fun _ ↦ even_card_symmDiff_singletons n, fun _ ↦ hJ⟩
      · rw [flipFinset_comp, symmDiff_assoc, symmDiff_comm ({n} : Finset ℕ) {0}, symmDiff_assoc,
          symmDiff_self, symmDiff_bot]
        rwa [flipFinset_comp] at hmem
  have hrestrict_eq :
      fairCoinMeasure.restrict F = fairCoinMeasure.restrict (flipFinset {0} ⁻¹' F) := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ Bool))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro C hC
      have hCylMeas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
      obtain ⟨s, S, _, rfl⟩ := (mem_measurableCylinders C).mp hC
      let N : ℕ := s.sup id + 1
      have hN : N ∉ s := fun hmem ↦ by
        have hle : N ≤ s.sup id := Finset.le_sup (f := id) hmem
        omega
      have hcyl_inv : flipFinset {N} ⁻¹' cylinder s S = cylinder s S := by
        ext x
        simp only [Set.mem_preimage, mem_cylinder]
        have hres : s.restrict (flipFinset {N} x) = s.restrict x := by
          funext ⟨i, hi⟩
          have hne : i ≠ N := fun h ↦ hN (h ▸ hi)
          simp [Finset.restrict, flipFinset, hne]
        rw [hres]
      rw [Measure.restrict_apply hCylMeas, Measure.restrict_apply hCylMeas]
      calc
        fairCoinMeasure (cylinder s S ∩ F)
          = fairCoinMeasure (flipFinset {N} ⁻¹' (cylinder s S ∩ F)) :=
            (fairCoinMeasure_preimage_flipFinset {N} (hCylMeas.inter hF_meas)).symm
        _ = fairCoinMeasure (flipFinset {N} ⁻¹' cylinder s S ∩ flipFinset {N} ⁻¹' F) := rfl
        _ = fairCoinMeasure (cylinder s S ∩ flipFinset {0} ⁻¹' F) := by rw [hcyl_inv, hshift N]
    · rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Set.univ_inter, fairCoinMeasure_preimage_flipFinset {0} hF_meas]
  have hF_zero : fairCoinMeasure F = 0 := by
    have hval := congrArg (fun m : Measure (ℕ → Bool) ↦ m F) hrestrict_eq
    simp only [Measure.restrict_apply hF_meas, Set.inter_self, hdisj.inter_eq,
      measure_empty] at hval
    exact hval
  exact measure_mono_null hEF hF_zero

/-- Every measurable subset of `paritySetᶜ` has `fairCoinMeasure` zero. -/
theorem fairCoinMeasure_eq_zero_of_subset_paritySet_compl {E : Set (ℕ → Bool)}
    (hE : MeasurableSet E) (hsub : E ⊆ paritySetᶜ) :
    fairCoinMeasure E = 0 := by
  have hpre_sub : flipFinset {0} ⁻¹' E ⊆ paritySet := by
    intro x hx
    have hnot : flipFinset {0} x ∉ paritySet := hsub hx
    by_contra hxnot
    have hiff := flipFinset_mem_paritySet_iff {0} x
    have hcard : ¬ Even ({0} : Finset ℕ).card := by simp
    exact hnot (hiff.mpr ⟨fun h ↦ False.elim (hcard h), fun h ↦ False.elim (hxnot h)⟩)
  rw [← fairCoinMeasure_preimage_flipFinset {0} hE]
  exact fairCoinMeasure_eq_zero_of_subset_paritySet ((measurable_flipFinset {0}) hE) hpre_sub

end CantorSpaceParity

section OuterOneSubspace

/-- Induced probability measure on a subtype `S ⊆ (ℕ → Bool)` whose complement has inner measure
zero (so `S` has outer measure `1`). -/
private lemma outerOne_eq_of_preimage_eq {S : Set (ℕ → Bool)}
    (hS : ∀ E, MeasurableSet E → E ⊆ Sᶜ → fairCoinMeasure E = 0)
    {E₁ E₂ : Set (ℕ → Bool)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (heq : ((Subtype.val : {x // x ∈ S} → ℕ → Bool) ⁻¹' E₁) = Subtype.val ⁻¹' E₂) :
    fairCoinMeasure E₁ = fairCoinMeasure E₂ := by
  have h12 : E₁ \ E₂ ⊆ Sᶜ := by
    intro x ⟨hx1, hx2⟩ hxS
    have hmem : (⟨x, hxS⟩ : {y // y ∈ S}) ∈ Subtype.val ⁻¹' E₁ := hx1
    rw [heq] at hmem
    exact hx2 hmem
  have h21 : E₂ \ E₁ ⊆ Sᶜ := by
    intro x ⟨hx2, hx1⟩ hxS
    have hmem : (⟨x, hxS⟩ : {y // y ∈ S}) ∈ Subtype.val ⁻¹' E₂ := hx2
    rw [← heq] at hmem
    exact hx1 hmem
  have hz12 : fairCoinMeasure (E₁ \ E₂) = 0 := hS _ (hE₁.diff hE₂) h12
  have hz21 : fairCoinMeasure (E₂ \ E₁) = 0 := hS _ (hE₂.diff hE₁) h21
  have hle1 : fairCoinMeasure E₁ ≤ fairCoinMeasure E₂ := calc
    fairCoinMeasure E₁ ≤ fairCoinMeasure (E₂ ∪ (E₁ \ E₂)) :=
      measure_mono fun x hx ↦ by by_cases hx2 : x ∈ E₂ <;> simp [hx, hx2]
    _ ≤ fairCoinMeasure E₂ + fairCoinMeasure (E₁ \ E₂) := measure_union_le _ _
    _ = fairCoinMeasure E₂ := by rw [hz12, add_zero]
  have hle2 : fairCoinMeasure E₂ ≤ fairCoinMeasure E₁ := calc
    fairCoinMeasure E₂ ≤ fairCoinMeasure (E₁ ∪ (E₂ \ E₁)) :=
      measure_mono fun x hx ↦ by by_cases hx1 : x ∈ E₁ <;> simp [hx, hx1]
    _ ≤ fairCoinMeasure E₁ + fairCoinMeasure (E₂ \ E₁) := measure_union_le _ _
    _ = fairCoinMeasure E₁ := by rw [hz21, add_zero]
  exact le_antisymm hle1 hle2

private noncomputable def outerOneMeasure (S : Set (ℕ → Bool))
    (hS : ∀ E, MeasurableSet E → E ⊆ Sᶜ → fairCoinMeasure E = 0) :
    Measure {x : ℕ → Bool // x ∈ S} :=
  Measure.ofMeasurable
    (fun A hA ↦ fairCoinMeasure (MeasurableSpace.measurableSet_comap.mp hA).choose)
    (by
      have hspec := (MeasurableSpace.measurableSet_comap.mp
        (MeasurableSet.empty : MeasurableSet (∅ : Set {x : ℕ → Bool // x ∈ S}))).choose_spec
      have heq := outerOne_eq_of_preimage_eq hS hspec.1 MeasurableSet.empty (by simpa using hspec.2)
      simpa using heq)
    (by
      intro f hf hdisj
      let E : ℕ → Set (ℕ → Bool) := fun i ↦ (MeasurableSpace.measurableSet_comap.mp (hf i)).choose
      have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
        (MeasurableSpace.measurableSet_comap.mp (hf i)).choose_spec.1
      have hE_pre : ∀ i, Subtype.val ⁻¹' (E i) = f i := fun i ↦
        (MeasurableSpace.measurableSet_comap.mp (hf i)).choose_spec.2
      have hU_spec := (MeasurableSpace.measurableSet_comap.mp (MeasurableSet.iUnion hf)).choose_spec
      have hU_eq : fairCoinMeasure (MeasurableSpace.measurableSet_comap.mp
          (MeasurableSet.iUnion hf)).choose = fairCoinMeasure (⋃ i, E i) := by
        refine outerOne_eq_of_preimage_eq hS hU_spec.1 (MeasurableSet.iUnion hE_meas) ?_
        rw [hU_spec.2, Set.preimage_iUnion]
        congr 1
        funext i
        exact (hE_pre i).symm
      rw [hU_eq]
      let D : ℕ → Set (ℕ → Bool) := fun i ↦ E i \ ⋃ j < i, E j
      have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦
        (hE_meas i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hE_meas j)
      have hD_disj : Pairwise (Disjoint on D) := by
        intro i j hij
        wlog hlt : i < j generalizing i j
        · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
      have hD_union : (⋃ i, D i) = ⋃ i, E i := by
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, hi.1⟩
        · intro hx
          classical
          let i := Nat.find hx
          have hi : x ∈ E i := Nat.find_spec hx
          refine ⟨i, hi, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro j hj
          exact Nat.find_min hx hj
      have hD_measure : ∀ i, fairCoinMeasure (D i) = fairCoinMeasure (E i) := by
        intro i
        have hdiff_sub : E i \ D i ⊆ ⋃ j < i, (E i ∩ E j) := by
          intro x ⟨hxi, hxnot⟩
          have hmem : x ∈ ⋃ j < i, E j := by
            by_contra h
            exact hxnot ⟨hxi, h⟩
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
          exact Set.mem_iUnion₂.mpr ⟨j, hj, hxi, hxj⟩
        have hnull : fairCoinMeasure (E i \ D i) = 0 := by
          refine measure_mono_null hdiff_sub ?_
          refine measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
          refine hS (E i ∩ E j) ((hE_meas i).inter (hE_meas j)) ?_
          intro x ⟨hxi, hxj⟩ hxS
          have hfi : (⟨x, hxS⟩ : {y // y ∈ S}) ∈ f i := by rw [← hE_pre i]; exact hxi
          have hfj : (⟨x, hxS⟩ : {y // y ∈ S}) ∈ f j := by rw [← hE_pre j]; exact hxj
          exact Set.disjoint_left.mp (hdisj (ne_of_gt hj)) hfi hfj
        have hle1 : fairCoinMeasure (D i) ≤ fairCoinMeasure (E i) :=
          measure_mono Set.sdiff_subset
        have hle2 : fairCoinMeasure (E i) ≤ fairCoinMeasure (D i) := calc
          fairCoinMeasure (E i) ≤ fairCoinMeasure (D i ∪ (E i \ D i)) :=
            measure_mono fun x hx ↦ by by_cases hd : x ∈ D i <;> simp [hx, hd]
          _ ≤ fairCoinMeasure (D i) + fairCoinMeasure (E i \ D i) := measure_union_le _ _
          _ = fairCoinMeasure (D i) := by rw [hnull, add_zero]
        exact le_antisymm hle1 hle2
      rw [← hD_union, measure_iUnion hD_disj hD_meas]
      exact tsum_congr hD_measure)

private lemma outerOneMeasure_preimage {S : Set (ℕ → Bool)}
    (hS : ∀ E, MeasurableSet E → E ⊆ Sᶜ → fairCoinMeasure E = 0)
    {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    outerOneMeasure S hS (Subtype.val ⁻¹' E) = fairCoinMeasure E := by
  have hA : MeasurableSet ((Subtype.val : {x // x ∈ S} → ℕ → Bool) ⁻¹' E) :=
    measurable_subtype_coe hE
  rw [outerOneMeasure, Measure.ofMeasurable_apply _ hA]
  have hspec := (MeasurableSpace.measurableSet_comap.mp hA).choose_spec
  exact outerOne_eq_of_preimage_eq hS hspec.1 hE hspec.2

private lemma outerOneMeasure_isProbabilityMeasure {S : Set (ℕ → Bool)}
    (hS : ∀ E, MeasurableSet E → E ⊆ Sᶜ → fairCoinMeasure E = 0) :
    IsProbabilityMeasure (outerOneMeasure S hS) := by
  constructor
  have h := outerOneMeasure_preimage hS MeasurableSet.univ
  simpa using h

private lemma outerOneMeasure_map_val {S : Set (ℕ → Bool)}
    (hS : ∀ E, MeasurableSet E → E ⊆ Sᶜ → fairCoinMeasure E = 0) :
    (outerOneMeasure S hS).map Subtype.val = fairCoinMeasure := by
  ext E hE
  rw [Measure.map_apply measurable_subtype_coe hE, outerOneMeasure_preimage hS hE]

/-- Subspace of `ℕ → Bool` on `paritySet`. -/
abbrev ParitySubspace : Type := {x : ℕ → Bool // x ∈ paritySet}

/-- Subspace of `ℕ → Bool` on `paritySetᶜ`. -/
abbrev ComplParitySubspace : Type := {x : ℕ → Bool // x ∈ paritySetᶜ}

/-- `ParitySubspace` is nonempty. -/
theorem paritySubspace_nonempty : Nonempty ParitySubspace := by
  by_cases h : (fun _ : ℕ ↦ false) ∈ paritySet
  · exact ⟨⟨fun _ ↦ false, h⟩⟩
  · refine ⟨⟨flipFinset {0} (fun _ ↦ false), ?_⟩⟩
    rw [flipFinset_mem_paritySet_iff]
    exact ⟨fun hc ↦ by simp at hc, fun hh ↦ False.elim (h hh)⟩

/-- `ComplParitySubspace` is nonempty. -/
theorem complParitySubspace_nonempty : Nonempty ComplParitySubspace := by
  by_cases h : (fun _ : ℕ ↦ false) ∈ paritySet
  · refine ⟨⟨flipFinset {0} (fun _ ↦ false), ?_⟩⟩
    intro hmem
    have hcard : Even ({0} : Finset ℕ).card :=
      ((flipFinset_mem_paritySet_iff {0} _).mp hmem).mpr h
    simp at hcard
  · exact ⟨⟨fun _ ↦ false, h⟩⟩

/-- Induced probability measure on `ParitySubspace`. -/
noncomputable def parityMeasure : Measure ParitySubspace :=
  outerOneMeasure paritySet fun _ hE hsub ↦
    fairCoinMeasure_eq_zero_of_subset_paritySet_compl hE hsub

/-- Induced probability measure on `ComplParitySubspace`. -/
noncomputable def complParityMeasure : Measure ComplParitySubspace :=
  outerOneMeasure paritySetᶜ fun _ hE hsub ↦ by
    rw [compl_compl] at hsub
    exact fairCoinMeasure_eq_zero_of_subset_paritySet hE hsub

/-- `parityMeasure` is a probability measure. -/
instance instIsProbabilityMeasureParityMeasure : IsProbabilityMeasure parityMeasure :=
  outerOneMeasure_isProbabilityMeasure _

/-- `complParityMeasure` is a probability measure. -/
instance instIsProbabilityMeasureComplParityMeasure : IsProbabilityMeasure complParityMeasure :=
  outerOneMeasure_isProbabilityMeasure _

/-- First counterexample coupling on `ParitySubspace × (ℕ → Bool)`, induced by the deterministic
inclusion Markov kernel `Subtype.val`. -/
noncomputable def counterexampleTheta : Measure (ParitySubspace × (ℕ → Bool)) :=
  parityMeasure.map (fun x ↦ (x, x.val))

/-- Second counterexample coupling on `(ℕ → Bool) × ComplParitySubspace`. -/
noncomputable def counterexampleEta : Measure ((ℕ → Bool) × ComplParitySubspace) :=
  complParityMeasure.map (fun z ↦ (z.val, z))

/-- `counterexampleTheta` equals the Markov-kernel semidirect product
`parityMeasure ⊗ₘ Kernel.deterministic Subtype.val measurable_subtype_coe`. -/
theorem counterexampleTheta_eq_compProd :
    counterexampleTheta =
      parityMeasure ⊗ₘ Kernel.deterministic Subtype.val measurable_subtype_coe := by
  rw [Measure.compProd_deterministic measurable_subtype_coe, counterexampleTheta]

/-- `counterexampleTheta` is a coupling of `parityMeasure` and `fairCoinMeasure`. -/
theorem isCoupling_counterexampleTheta :
    TauCeti.IsCoupling counterexampleTheta parityMeasure fairCoinMeasure := by
  have hm : Measurable (fun x : ParitySubspace ↦ (x, x.val)) :=
    measurable_id.prodMk measurable_subtype_coe
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, counterexampleTheta, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.snd, counterexampleTheta, Measure.map_map measurable_snd hm]
    exact outerOneMeasure_map_val _

/-- `counterexampleEta` is a coupling of `fairCoinMeasure` and `complParityMeasure`. -/
theorem isCoupling_counterexampleEta :
    TauCeti.IsCoupling counterexampleEta fairCoinMeasure complParityMeasure := by
  have hm : Measurable (fun z : ComplParitySubspace ↦ (z.val, z)) :=
    measurable_subtype_coe.prodMk measurable_id
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, counterexampleEta, Measure.map_map measurable_fst hm]
    exact outerOneMeasure_map_val _
  · rw [Measure.snd, counterexampleEta, Measure.map_map measurable_snd hm]
    exact Measure.map_id

private lemma leftSlice_counterexampleTheta {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    leftSlice counterexampleTheta (Subtype.val ⁻¹' E) = fairCoinMeasure.restrict E := by
  have hm : Measurable (fun x : ParitySubspace ↦ (x, x.val)) :=
    measurable_id.prodMk measurable_subtype_coe
  ext B hB
  rw [leftSlice_apply _ hB, counterexampleTheta,
    Measure.map_apply hm ((measurable_subtype_coe hE).prod hB),
    Measure.restrict_apply hB]
  have hpre :
      (fun x : ParitySubspace ↦ (x, x.val)) ⁻¹' ((Subtype.val ⁻¹' E) ×ˢ B) =
        Subtype.val ⁻¹' (B ∩ E) := by
    ext x
    simp [and_comm]
  rw [hpre]
  exact outerOneMeasure_preimage _ (hB.inter hE)

private lemma rightSlice_counterexampleEta {F : Set (ℕ → Bool)} (hF : MeasurableSet F) :
    rightSlice counterexampleEta (Subtype.val ⁻¹' F) = fairCoinMeasure.restrict F := by
  have hm : Measurable (fun z : ComplParitySubspace ↦ (z.val, z)) :=
    measurable_subtype_coe.prodMk measurable_id
  ext B hB
  rw [rightSlice_apply _ hB, counterexampleEta,
    Measure.map_apply hm (hB.prod (measurable_subtype_coe hF)),
    Measure.restrict_apply hB]
  have hpre :
      (fun z : ComplParitySubspace ↦ (z.val, z)) ⁻¹' (B ×ˢ (Subtype.val ⁻¹' F)) =
        Subtype.val ⁻¹' (B ∩ F) := by
    ext z
    simp
  rw [hpre]
  exact outerOneMeasure_preimage _ (hB.inter hF)

/-- Exact evaluation of `compRect` on measurable rectangles of
`ParitySubspace × ComplParitySubspace`:
`compRect counterexampleTheta counterexampleEta fairCoinMeasure (val ⁻¹' E) (val ⁻¹' F) =
fairCoinMeasure (E ∩ F)`. -/
theorem compRect_counterexample_apply {E F : Set (ℕ → Bool)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    compRect counterexampleTheta counterexampleEta fairCoinMeasure
      (Subtype.val ⁻¹' E) (Subtype.val ⁻¹' F) = fairCoinMeasure (E ∩ F) :=
  compRect_of_slices_eq_restrict hE hF
    (leftSlice_counterexampleTheta hE) (rightSlice_counterexampleEta hF)

private def prefixCyl (i : ℕ) (w : Fin i → Bool) : Set (ℕ → Bool) :=
  {x | ∀ k : Fin i, x k.val = w k}

private lemma measurableSet_prefixCyl (i : ℕ) (w : Fin i → Bool) :
    MeasurableSet (prefixCyl i w) := by
  have heq : prefixCyl i w = ⋂ k : Fin i, (fun x : ℕ → Bool ↦ x k.val) ⁻¹' {w k} := by
    ext x
    simp [prefixCyl]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ measurable_pi_apply k.val (measurableSet_singleton (w k))

private lemma pairwise_disjoint_prefixCyl (i : ℕ) : Pairwise (Disjoint on prefixCyl i) := by
  intro w₁ w₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  funext k
  exact (hx1 k).symm.trans (hx2 k)

private lemma iUnion_prefixCyl (i : ℕ) : (⋃ w : Fin i → Bool, prefixCyl i w) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun k ↦ x k.val, fun _ ↦ rfl⟩

/-- **Disproof of the Corollary (`main.tex:679–681`, `arXiv:2309.06913`)** on the concrete spaces
`ParitySubspace`, `ℕ → Bool`, and `ComplParitySubspace`: no countably additive measure on
`ParitySubspace × ComplParitySubspace` agrees with `compRect` on all measurable rectangles. -/
theorem corollary_refuted_on_paritySubspaces :
    ¬ ∃ ζ : Measure (ParitySubspace × ComplParitySubspace),
      ∀ A C, MeasurableSet A → MeasurableSet C →
        ζ (A ×ˢ C) = compRect counterexampleTheta counterexampleEta fairCoinMeasure A C := by
  rintro ⟨ζ, hζ⟩
  let rect : (i : ℕ) → (Fin i → Bool) → Set (ParitySubspace × ComplParitySubspace) :=
    fun i w ↦ (Subtype.val ⁻¹' prefixCyl i w) ×ˢ (Subtype.val ⁻¹' prefixCyl i w)
  let U : ℕ → Set (ParitySubspace × ComplParitySubspace) := fun i ↦ ⋃ w : Fin i → Bool, rect i w
  have hrect_meas : ∀ i w, MeasurableSet (rect i w) := fun i w ↦
    (measurable_subtype_coe (measurableSet_prefixCyl i w)).prod
      (measurable_subtype_coe (measurableSet_prefixCyl i w))
  have hU_meas : ∀ i, MeasurableSet (U i) := fun i ↦
    MeasurableSet.iUnion fun w ↦ hrect_meas i w
  have hrect_disj : ∀ i, Pairwise (Disjoint on rect i) := by
    intro i w₁ w₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    exact Set.disjoint_left.mp (pairwise_disjoint_prefixCyl i hne) hp1.1 hp2.1
  have hU_measure : ∀ i, ζ (U i) = 1 := by
    intro i
    have hsum1 : ζ (U i) = ∑ w : Fin i → Bool, ζ (rect i w) := by
      have hbi : U i = ⋃ w ∈ (Finset.univ : Finset (Fin i → Bool)), rect i w := by
        ext p
        simp [U]
      rw [hbi, measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ hrect_disj i hne)
        (fun w _ ↦ hrect_meas i w)]
    have hsum2 :
        ∑ w : Fin i → Bool, fairCoinMeasure (prefixCyl i w) = fairCoinMeasure Set.univ := by
      rw [← iUnion_prefixCyl i]
      have hbi : (⋃ w : Fin i → Bool, prefixCyl i w) =
          ⋃ w ∈ (Finset.univ : Finset (Fin i → Bool)), prefixCyl i w := by
        ext x
        simp
      rw [hbi, measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_prefixCyl i hne)
        (fun w _ ↦ measurableSet_prefixCyl i w)]
    rw [hsum1]
    calc
      ∑ w : Fin i → Bool, ζ (rect i w)
        = ∑ w : Fin i → Bool, fairCoinMeasure (prefixCyl i w) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hm1 : MeasurableSet ((Subtype.val : ParitySubspace → ℕ → Bool) ⁻¹' prefixCyl i w) :=
            measurable_subtype_coe (measurableSet_prefixCyl i w)
          have hm2 :
              MeasurableSet ((Subtype.val : ComplParitySubspace → ℕ → Bool) ⁻¹' prefixCyl i w) :=
            measurable_subtype_coe (measurableSet_prefixCyl i w)
          rw [hζ _ _ hm1 hm2, compRect_counterexample_apply (measurableSet_prefixCyl i w)
            (measurableSet_prefixCyl i w), Set.inter_self]
      _ = fairCoinMeasure Set.univ := hsum2
      _ = 1 := measure_univ
  have hU_anti : Antitone U := by
    intro i j hij p hp
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨fun k : Fin i ↦ w (Fin.castLE hij k), ?_, ?_⟩
    · intro k
      exact hw.1 (Fin.castLE hij k)
    · intro k
      exact hw.2 (Fin.castLE hij k)
  have hU_inter : (⋂ i, U i) = ∅ := by
    ext ⟨x, z⟩
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hval_eq : x.val = z.val := by
      funext n
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hall (n + 1))
      have hx : x.val n = w ⟨n, Nat.lt_succ_self n⟩ := hw.1 ⟨n, Nat.lt_succ_self n⟩
      have hz : z.val n = w ⟨n, Nat.lt_succ_self n⟩ := hw.2 ⟨n, Nat.lt_succ_self n⟩
      exact hx.trans hz.symm
    exact z.property (hval_eq ▸ x.property)
  have hfin : ∃ i, ζ (U i) ≠ ⊤ := ⟨0, by rw [hU_measure 0]; exact ENNReal.one_ne_top⟩
  have htend := tendsto_measure_iInter_atTop (fun i ↦ (hU_meas i).nullMeasurableSet) hU_anti hfin
  rw [hU_inter, measure_empty] at htend
  have hconst : Tendsto (fun i ↦ ζ (U i)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simp [hU_measure]
  have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique hconst htend
  exact one_ne_zero h10

/-- **Refutation of the unqualified Corollary (`main.tex:679–681`, `arXiv:2309.06913`)**:
Even for non-empty, countably generated probability spaces `X, Y, Z` with `Y` standard Borel
and couplings `θ` (given by a deterministic Markov kernel) and `η`, the rectangle composition
`compRect θ η ν` need not extend to any countably additive measure on `X × Z`. -/
theorem corollary_refuted :
    ∃ (X Y Z : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (_ : MeasurableSpace Z)
      (_ : Nonempty X) (_ : Nonempty Y) (_ : Nonempty Z)
      (_ : MeasurableSpace.CountablyGenerated X) (_ : StandardBorelSpace Y)
      (_ : MeasurableSpace.CountablyGenerated Z)
      (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure ξ)
      (θ : Measure (X × Y)) (η : Measure (Y × Z)),
      TauCeti.IsCoupling θ μ ν ∧ TauCeti.IsCoupling η ν ξ ∧
      (∃ (P : Kernel X Y) (_ : IsMarkovKernel P), θ = μ ⊗ₘ P) ∧
      ¬ ∃ ζ : Measure (X × Z),
        ∀ A C, MeasurableSet A → MeasurableSet C → ζ (A ×ˢ C) = compRect θ η ν A C := by
  have hStdY : StandardBorelSpace (ℕ → Bool) := inferInstance
  have hCG_Y : MeasurableSpace.CountablyGenerated (ℕ → Bool) := inferInstance
  have hCG_X : MeasurableSpace.CountablyGenerated ParitySubspace := inferInstance
  have hCG_Z : MeasurableSpace.CountablyGenerated ComplParitySubspace := inferInstance
  exact ⟨ParitySubspace, ℕ → Bool, ComplParitySubspace,
    inferInstance, inferInstance, inferInstance,
    paritySubspace_nonempty, ⟨fun _ ↦ false⟩, complParitySubspace_nonempty,
    hCG_X, hStdY, hCG_Z,
    parityMeasure, fairCoinMeasure, complParityMeasure,
    inferInstance, inferInstance, inferInstance,
    counterexampleTheta, counterexampleEta,
    isCoupling_counterexampleTheta, isCoupling_counterexampleEta,
    ⟨Kernel.deterministic Subtype.val measurable_subtype_coe, inferInstance,
      counterexampleTheta_eq_compProd⟩,
    corollary_refuted_on_paritySubspaces⟩

end OuterOneSubspace

section ProofStepDisproof

/-- **Disproof of the set-theoretic projection step at `main.tex:717` (`arXiv:2309.06913`)**:
It is false that whenever a decreasing sequence of finite disjoint unions of rectangles
`U i = ⋃ n : Fin (k i), A i n ×ˢ C i n` has empty intersection `⋂ i, U i = ∅`, at least one of the
projection intersections `⋂ i, ⋃ n, A i n` or `⋂ i, ⋃ n, C i n` must be empty. Witnessed on
`ℕ × ℕ` by `({0} ×ˢ Ici (i + 1)) ∪ (Ici (i + 1) ×ˢ {0})`. -/
theorem projection_inter_claim_refuted :
    ¬ ∀ (X Z : Type) (k : ℕ → ℕ) (A : ∀ i, Fin (k i) → Set X) (C : ∀ i, Fin (k i) → Set Z),
      (∀ i, Pairwise (Disjoint on fun n : Fin (k i) ↦ A i n ×ˢ C i n)) →
      Antitone (fun i ↦ ⋃ n : Fin (k i), A i n ×ˢ C i n) →
      (⋂ i, ⋃ n : Fin (k i), A i n ×ˢ C i n) = ∅ →
      (⋂ i, ⋃ n : Fin (k i), A i n) = ∅ ∨ (⋂ i, ⋃ n : Fin (k i), C i n) = ∅ := by
  intro hclaim
  let A : ∀ _i : ℕ, Fin 2 → Set ℕ := fun i n ↦
    match n with
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => Set.Ici (i + 1)
  let C : ∀ _i : ℕ, Fin 2 → Set ℕ := fun i n ↦
    match n with
    | ⟨0, _⟩ => Set.Ici (i + 1)
    | ⟨1, _⟩ => {0}
  have hdisj : ∀ i, Pairwise (Disjoint on fun n : Fin 2 ↦ A i n ×ˢ C i n) := by
    intro i n m hne
    rw [Function.onFun, Set.disjoint_left]
    intro ⟨a, c⟩ h1 h2
    rcases n with ⟨_ | _ | _, hn⟩ <;> rcases m with ⟨_ | _ | _, hm⟩
    · exact hne rfl
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at h1 h2
      omega
    · omega
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at h1 h2
      omega
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega
  have hanti : Antitone (fun i ↦ ⋃ n : Fin 2, A i n ×ˢ C i n) := by
    intro i j hij ⟨a, c⟩ hp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rcases n with ⟨_ | _ | _, hlt⟩
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at hn ⊢
      exact ⟨hn.1, le_trans (Nat.add_le_add_right hij 1) hn.2⟩
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at hn ⊢
      exact ⟨le_trans (Nat.add_le_add_right hij 1) hn.1, hn.2⟩
    · omega
  have hinter : (⋂ i, ⋃ n : Fin 2, A i n ×ˢ C i n) = ∅ := by
    ext ⟨a, c⟩
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
    intro hall
    obtain ⟨n, hn⟩ := hall (max a c)
    rcases n with ⟨_ | _ | _, hlt⟩
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at hn
      have : c ≤ max a c := le_max_right a c
      omega
    · simp only [A, C, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ici] at hn
      have : a ≤ max a c := le_max_left a c
      omega
    · omega
  rcases hclaim ℕ ℕ (fun _ ↦ 2) A C hdisj hanti hinter with hA0 | hC0
  · have hmem : (0 : ℕ) ∈ ⋂ i, ⋃ n : Fin 2, A i n :=
      Set.mem_iInter.mpr fun i ↦ Set.mem_iUnion.mpr ⟨0, by simp [A]⟩
    rw [hA0] at hmem
    exact hmem
  · have hmem : (0 : ℕ) ∈ ⋂ i, ⋃ n : Fin 2, C i n :=
      Set.mem_iInter.mpr fun i ↦ Set.mem_iUnion.mpr ⟨1, by simp [C]⟩
    rw [hC0] at hmem
    exact hmem

end ProofStepDisproof

section NonVacuityWitnesses

/-- Non-degenerate 2-state discrete witness for Section 3 (`IsDiscreteProb`, `IsDiscreteKernel`,
`IsDiscreteCoupling`, `discreteJ`, `discreteComp`), using non-uniform probabilities and
non-identity stochastic matrices. -/
theorem nonvacuity_discrete :
    ∃ (x y z : Fin 2 → ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ),
      IsDiscreteProb x ∧ IsDiscreteProb y ∧ IsDiscreteProb z ∧
      IsDiscreteKernel A ∧ IsDiscreteKernel B ∧
      y = discreteBind x A ∧ z = discreteBind y B ∧
      A ≠ 1 ∧ B ≠ 1 ∧
      IsDiscreteCoupling (discreteJ x A) x y ∧
      IsDiscreteCoupling (discreteJ y B) y z ∧
      discreteComp (discreteJ x A) (discreteJ y B) y = discreteJ x (A * B) := by
  let x : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]
  have hx : IsDiscreteProb x := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], ?_⟩
    simp [Fin.sum_univ_two, x]
    norm_num
  have hA : IsDiscreteKernel A := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A], fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two, A] <;> norm_num
  have hB : IsDiscreteKernel B := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B], fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two, B] <;> norm_num
  have hy : IsDiscreteProb (discreteBind x A) := isDiscreteProb_discreteBind hx hA
  have hz : IsDiscreteProb (discreteBind (discreteBind x A) B) := isDiscreteProb_discreteBind hy hB
  have hAne : A ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [A] at h00
  have hBne : B ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [B] at h00
  exact ⟨x, discreteBind x A, discreteBind (discreteBind x A) B, A, B,
    hx, hy, hz, hA, hB, rfl, rfl, hAne, hBne,
    isDiscreteCoupling_discreteJ hx hA, isDiscreteCoupling_discreteJ hy hB,
    discreteComp_discreteJ hx hA⟩

/-- Non-degenerate witness for Theorem 1 (`lebesgue_radon_nikodym_approx`) on `Bool` where both
the absolutely continuous and singular parts are nonzero (`μ = fairCoin`, `ν = dirac true`). -/
theorem nonvacuity_lebesgue_radon_nikodym :
    ∃ (μ ν : Measure Bool) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν)
      (F : Set Bool) (μ_ac μ_s : Measure Bool),
      MeasurableSet F ∧ μ = μ_ac + μ_s ∧ μ_ac ≪ ν ∧ μ_s F = 0 ∧ ν Fᶜ = 0 ∧
      μ_ac Set.univ ≠ 0 ∧ μ_s Set.univ ≠ 0 := by
  let μ : Measure Bool := fairCoin
  let ν : Measure Bool := Measure.dirac true
  obtain ⟨μ_ac, μ_s, F, _, _, _, _, hF, _, _, _, ⟨hdecomp, hac, hμs_F, hν_Fc⟩, _, _⟩ :=
    lebesgue_radon_nikodym_approx ν μ
  have hsing_false : μ_s {false} = 2⁻¹ := by
    have hnu_false : ν {false} = 0 := by simp [ν]
    have hac_false : μ_ac {false} = 0 := hac hnu_false
    have hmu_false : μ {false} = 2⁻¹ := by simp [μ, fairCoin]
    have hadd : μ {false} = μ_ac {false} + μ_s {false} := by rw [hdecomp]; rfl
    rw [hmu_false, hac_false, zero_add] at hadd
    exact hadd.symm
  have hac_true : μ_ac {true} = 2⁻¹ := by
    have htrue_in : true ∈ F := by
      by_contra hnot
      have : ν Fᶜ = 1 := by simp [ν, hnot]
      rw [hν_Fc] at this
      exact zero_ne_one this
    have hs_true : μ_s {true} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr htrue_in) hμs_F
    have hmu_true : μ {true} = 2⁻¹ := by simp [μ, fairCoin]
    have hadd : μ {true} = μ_ac {true} + μ_s {true} := by rw [hdecomp]; rfl
    rw [hmu_true, hs_true, add_zero] at hadd
    exact hadd.symm
  have hac_ne : μ_ac Set.univ ≠ 0 := fun h ↦ by
    have := measure_mono_null (Set.subset_univ {true}) h
    rw [hac_true] at this
    exact ENNReal.inv_ne_zero.mpr (by simp) this
  have hs_ne : μ_s Set.univ ≠ 0 := fun h ↦ by
    have := measure_mono_null (Set.subset_univ {false}) h
    rw [hsing_false] at this
    exact ENNReal.inv_ne_zero.mpr (by simp) this
  exact ⟨μ, ν, inferInstance, inferInstance, F, μ_ac, μ_s,
    hF, hdecomp, hac, hμs_F, hν_Fc, hac_ne, hs_ne⟩

/-- Non-degenerate witness for `KrnStdBorel`, `JDistStdBorel`, `JStdBorel`, Lemma 1, and Theorem 2
using a non-identity deterministic bit-flip kernel on `(Bool, fairCoin)`. -/
theorem nonvacuity_stdBorel_embedding :
    ∃ (X : KrnStdBorel.{0}) (f : X ⟶ X),
      f ≠ CategoryTheory.CategoryStruct.id X ∧
      JStdBorel.map f ≠ CategoryTheory.CategoryStruct.id (JStdBorel.obj X) := by
  let _ : StandardBorelSpace Bool := inferInstance
  let X0 : StdBorelProbSpace.{0} :=
    ⟨⟨Bool, inferInstance, fairCoin, inferInstance⟩, ⟨true⟩, inferInstance⟩
  let X : KrnStdBorel.{0} := ⟨X0⟩
  let flipK : Kernel Bool Bool := Kernel.deterministic (!·) (measurable_of_countable _)
  have hcomp : flipK ∘ₘ fairCoin = fairCoin := by
    have hm : Measurable (fun x : Bool ↦ (x, !x)) :=
      measurable_id.prodMk (measurable_of_countable _)
    rw [← Measure.snd_compProd fairCoin flipK,
      Measure.compProd_deterministic (measurable_of_countable _), Measure.snd,
      Measure.map_map measurable_snd hm]
    exact fairCoin_map_not
  let P : KrnRep X0.toProbSpace X0.toProbSpace := ⟨flipK, inferInstance, hcomp⟩
  let f : X ⟶ X := KrnHom.mk P
  have hne : f ≠ CategoryTheory.CategoryStruct.id X := by
    intro heq
    have hj := congrArg KrnHom.toJoint heq
    have hval := congrArg (fun m : Measure (Bool × Bool) ↦ m ({true} ×ˢ {false})) hj
    change (KrnHom.mk P).toJoint ({true} ×ˢ {false}) =
      (KrnHom.id X0.toProbSpace).toJoint ({true} ×ˢ {false}) at hval
    rw [KrnHom.toJoint_mk, KrnHom.toJoint_id] at hval
    have hlhs : (fairCoin ⊗ₘ flipK) ({true} ×ˢ {false}) = 2⁻¹ := by
      rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
      simp [flipK, fairCoin, Kernel.deterministic_apply']
    have hrhs : (fairCoin ⊗ₘ Kernel.id) ({true} ×ˢ {false}) = 0 := by
      rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
      simp [Kernel.id_apply]
    rw [hlhs, hrhs] at hval
    exact ENNReal.inv_ne_zero.mpr (by simp) hval
  have hJne : JStdBorel.map f ≠ CategoryTheory.CategoryStruct.id (JStdBorel.obj X) := by
    intro hJ
    rw [← JStdBorel.map_id] at hJ
    exact hne (JStdBorel.map_injective hJ)
  exact ⟨X, f, hne, hJne⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2309_06913
