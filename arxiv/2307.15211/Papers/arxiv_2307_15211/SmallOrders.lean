module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Chmutov, "Partial-dual genus
   polynomial as a weight system", arXiv:2307.15211, https://arxiv.org/abs/2307.15211, DOI:
   https://doi.org/10.46298/cm.11709. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15211/README.md.
-/

public import PaperLib.Combinatorics.ChordDiagram.WeightSystem
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.RibbonGraph.ComputableGenus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Small-Order Chord Diagrams, Vassiliev Spaces `A₁, A₂, A₃`, and Multiplication Modulo `(4T)`

This module formalizes Section 3 of Sergei Chmutov, *Partial-dual genus polynomial as a weight
system* (`arXiv:2307.15211`), covering:

1. Concrete matchings and unoriented chord diagrams of orders `1`, `2`, and `3` (`A₁, A₂, A₃` in
   `commat.tex:185-190`), including exact enumerations and cardinalities (`1`, `2`, `5`).
2. Small-order partial-dual genus polynomials (`commat.tex:294-303`) for all `8` diagrams of
   orders `≤ 3`.
3. Four-term relations, explicit bases, and dimensions for the Vassiliev spaces `A₁`, `A₂`, and `A₃`
   (`commat.tex:217-228`).
4. Invariance of the connected-sum product under cyclic shift modulo `(4T)` and the resulting
   well-defined bilinear multiplication on Vassiliev modules (`commat.tex:230-237`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_15211

open PaperLib Combinatorics TauCeti

/-! ### 1. Concrete matchings and chord diagrams of orders 1, 2, 3 -/

/-- The unique perfect matching on `Fin 2`, pairing `(0, 1)`. -/
def cd1Matching : PerfectMatching (Fin 2) :=
  PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)

/-- Underlying permutation of `cd1Matching`. -/
@[simp] theorem cd1Matching_val : cd1Matching.val = Equiv.swap (0 : Fin 2) 1 := by
  simp [cd1Matching]

/-- The unique chord diagram `cd1 : ChordDiagram 1` of order `1`. -/
def cd1 : ChordDiagram 1 := ChordDiagram.mk cd1Matching

/-- The first order-`2` perfect matching `(0, 1)(2, 3)` (two parallel chords). -/
def cd21Matching : PerfectMatching (Fin 4) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Underlying permutation of `cd21Matching`. -/
@[simp] theorem cd21Matching_val :
    cd21Matching.val = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by simp [cd21Matching]

/-- The second order-`2` perfect matching `(0, 2)(1, 3)` (two crossing chords). -/
def cd22Matching : PerfectMatching (Fin 4) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- Underlying permutation of `cd22Matching`. -/
@[simp] theorem cd22Matching_val :
    cd22Matching.val = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by simp [cd22Matching]

/-- First chord diagram of order `2` (two uncrossed chords). -/
def cd21 : ChordDiagram 2 := ChordDiagram.mk cd21Matching

/-- Second chord diagram of order `2` (two crossed chords). -/
def cd22 : ChordDiagram 2 := ChordDiagram.mk cd22Matching

/-- First order-`3` perfect matching `(0, 5)(1, 4)(2, 3)`. -/
def cd31Matching : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3) (by decide) (by decide)

/-- Underlying permutation of `cd31Matching`. -/
@[simp] theorem cd31Matching_val :
    cd31Matching.val = Equiv.swap (0 : Fin 6) 5 * Equiv.swap 1 4 * Equiv.swap 2 3 := by
  simp [cd31Matching]

/-- Second order-`3` perfect matching `(0, 1)(2, 3)(4, 5)`. -/
def cd32Matching : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5) (by decide) (by decide)

/-- Underlying permutation of `cd32Matching`. -/
@[simp] theorem cd32Matching_val :
    cd32Matching.val = Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5 := by
  simp [cd32Matching]

/-- Third order-`3` perfect matching `(0, 4)(1, 5)(2, 3)`. -/
def cd33Matching : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 3) (by decide) (by decide)

/-- Underlying permutation of `cd33Matching`. -/
@[simp] theorem cd33Matching_val :
    cd33Matching.val = Equiv.swap (0 : Fin 6) 4 * Equiv.swap 1 5 * Equiv.swap 2 3 := by
  simp [cd33Matching]

/-- Fourth order-`3` perfect matching `(0, 2)(1, 4)(3, 5)` (the basket diagram). -/
def cd34Matching : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5) (by decide) (by decide)

/-- Underlying permutation of `cd34Matching`. -/
@[simp] theorem cd34Matching_val :
    cd34Matching.val = Equiv.swap (0 : Fin 6) 2 * Equiv.swap 1 4 * Equiv.swap 3 5 := by
  simp [cd34Matching]

/-- Fifth order-`3` perfect matching `(0, 3)(1, 4)(2, 5)` (three pairwise crossing chords). -/
def cd35Matching : PerfectMatching (Fin 6) :=
  PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) (by decide) (by decide)

/-- Underlying permutation of `cd35Matching`. -/
@[simp] theorem cd35Matching_val :
    cd35Matching.val = Equiv.swap (0 : Fin 6) 3 * Equiv.swap 1 4 * Equiv.swap 2 5 := by
  simp [cd35Matching]

/-- First chord diagram of order `3` (rainbow `(0, 5)(1, 4)(2, 3)`). -/
def cd31 : ChordDiagram 3 := ChordDiagram.mk cd31Matching

/-- Second chord diagram of order `3` (three isolated ears `(0, 1)(2, 3)(4, 5)`). -/
def cd32 : ChordDiagram 3 := ChordDiagram.mk cd32Matching

/-- Third chord diagram of order `3` (`(0, 4)(1, 5)(2, 3)`). -/
def cd33 : ChordDiagram 3 := ChordDiagram.mk cd33Matching

/-- Fourth chord diagram of order `3` (the basket `(0, 2)(1, 4)(3, 5)`). -/
def cd34 : ChordDiagram 3 := ChordDiagram.mk cd34Matching

/-- Fifth chord diagram of order `3` (three diameters `(0, 3)(1, 4)(2, 5)`). -/
def cd35 : ChordDiagram 3 := ChordDiagram.mk cd35Matching

private theorem matching_fin2_eq (p : PerfectMatching (Fin 2)) : p = cd1Matching := by
  refine Subtype.ext (Equiv.ext fun ⟨i, hi⟩ ↦ ?_)
  have h1 := Fin.val_ne_of_ne (p.apply_ne ⟨i, hi⟩); have h2 := (p.val ⟨i, hi⟩).isLt
  rw [cd1Matching_val]; interval_cases i
  · exact Fin.ext (by change (p.val 0).1 = 1; change (p.val 0).1 ≠ 0 at h1; omega)
  · exact Fin.ext (by change (p.val 1).1 = 0; change (p.val 1).1 ≠ 1 at h1; omega)

/-- Every chord diagram of order `1` equals `cd1`. -/
theorem eq_cd1 (d : ChordDiagram 1) : d = cd1 := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← ChordDiagram.mk_def, matching_fin2_eq p]; rfl

/-- There is a unique chord diagram of order `1`. -/
theorem card_chordDiagram_one : Fintype.card (ChordDiagram 1) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨cd1, eq_cd1⟩

/-- The two chord diagrams `cd21` and `cd22` of order `2` are distinct. -/
theorem cd21_ne_cd22 : cd21 ≠ cd22 := by
  intro h
  rw [cd21, cd22, ChordDiagram.mk_eq_iff, PerfectMatching.cyclicEquiv_def,
    PerfectMatching.mem_cyclicShiftOrbit_iff_fin (by omega : 0 < 4)] at h
  obtain ⟨k, hk⟩ := h
  have hval : ∀ i : Fin 4,
      cd21Matching.val (i + Fin.ofNat 4 k.1) - Fin.ofNat 4 k.1 = cd22Matching.val i := fun i ↦ by
    rw [← PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, hk]
  clear hk; rw [cd21Matching_val, cd22Matching_val] at hval; revert k hval; decide

/-- Every chord diagram of order `2` is either `cd21` or `cd22`. -/
theorem eq_cd21_or_cd22 (d : ChordDiagram 2) : d = cd21 ∨ d = cd22 := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← ChordDiagram.mk_def]
  rcases (isPerfectMatching_fin_four_iff p.val).mp p.prop with hp | hp | hp
  · exact Or.inl (congrArg ChordDiagram.mk (Subtype.ext (hp.trans cd21Matching_val.symm)))
  · exact Or.inr (congrArg ChordDiagram.mk (Subtype.ext (hp.trans cd22Matching_val.symm)))
  · left
    have hshift : p = cd21Matching.cyclicShift := by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      rw [hp, PerfectMatching.cyclicShift_val_apply_of_neZero, cd21Matching_val]
      revert i; decide
    rw [hshift, cd21, ChordDiagram.mk_cyclicShift]

/-- There are exactly `2` chord diagrams of order `2`. -/
theorem card_chordDiagram_two : Fintype.card (ChordDiagram 2) = 2 := by
  have huniv : ({cd21, cd22} : Finset (ChordDiagram 2)) = Finset.univ := by
    ext d; simp [eq_cd21_or_cd22 d]
  rw [← Finset.card_univ, ← huniv, Finset.card_pair cd21_ne_cd22]

private theorem cd33_eq_mk_typeI : cd33 = ChordDiagram.mk PerfectMatching.fin6TypeIRep := by
  rw [cd33, show cd33Matching = (PerfectMatching.cyclicShift^[5]) PerfectMatching.fin6TypeIRep from
    Subtype.ext (cd33Matching_val.trans
      PerfectMatching.fin6TypeIRep_six_step_trajectory.2.2.2.2.1.symm)]
  exact ChordDiagram.sound (PerfectMatching.mem_cyclicShiftOrbit_comm.mp
    ((PerfectMatching.mem_cyclicShiftOrbit_iff _ _).mpr ⟨5, rfl⟩))

private theorem mk_ne_of_disjoint_orbit {k : ℕ} {p q : PerfectMatching (Fin (2 * k))}
    (h : Disjoint p.cyclicShiftOrbit q.cyclicShiftOrbit) :
    ChordDiagram.mk p ≠ ChordDiagram.mk q := by
  intro heq; rw [ChordDiagram.mk_eq_iff, PerfectMatching.cyclicEquiv_def] at heq
  exact (Finset.disjoint_left.mp h heq) q.self_mem_cyclicShiftOrbit

/-- The five chord diagrams `cd31, cd32, cd33, cd34, cd35` of order `3` are pairwise distinct. -/
theorem pairwise_ne_cd3 : [cd31, cd32, cd33, cd34, cd35].Pairwise (· ≠ ·) := by
  have hpair := PerfectMatching.fin6_cyclicShiftOrbit_classification.2.2.2.2.2.1
  have hdisj : ∀ {p q : PerfectMatching (Fin 6)},
      Disjoint p.cyclicShiftOrbit q.cyclicShiftOrbit →
      ChordDiagram.mk p ≠ ChordDiagram.mk q := fun h ↦ mk_ne_of_disjoint_orbit (k := 3) h
  rw [cd31, cd32, cd33_eq_mk_typeI, cd34, cd35,
    show cd31Matching = PerfectMatching.fin6OmittedBRep from Subtype.ext (by simp),
    show cd32Matching = PerfectMatching.fin6OmittedARep from Subtype.ext (by simp),
    show cd34Matching = PerfectMatching.fin6TypeIIRep from Subtype.ext (by simp),
    show cd35Matching = PerfectMatching.fin6TypeIIIRep from Subtype.ext (by simp)]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpair ⊢
  rcases hpair with ⟨⟨h12, h13, h1A, h1B⟩, ⟨h23, h2A, h2B⟩, ⟨h3A, h3B⟩, ⟨hAB, -⟩⟩
  refine ⟨⟨hdisj hAB.symm, hdisj h1B.symm, hdisj h2B.symm, hdisj h3B.symm⟩,
    ⟨hdisj h1A.symm, hdisj h2A.symm, hdisj h3A.symm⟩,
    ⟨hdisj h12, hdisj h13⟩, ⟨hdisj h23, fun _ h ↦ h.elim⟩⟩

/-- Every chord diagram of order `3` belongs to `{cd31, cd32, cd33, cd34, cd35}`. -/
theorem mem_cd3_finset (d : ChordDiagram 3) :
    d ∈ ({cd31, cd32, cd33, cd34, cd35} : Finset (ChordDiagram 3)) := by
  induction d using Quotient.inductionOn with | _ p =>
  rw [← ChordDiagram.mk_def]
  have hmk {q r : PerfectMatching (Fin 6)} (h : p ∈ q.cyclicShiftOrbit) (hr : q.val = r.val) :
      ChordDiagram.mk p = ChordDiagram.mk r :=
    (ChordDiagram.sound (PerfectMatching.mem_cyclicShiftOrbit_comm.mp h)).trans
      (congrArg ChordDiagram.mk (Subtype.ext hr))
  rcases PerfectMatching.mem_fin6_cyclicShiftOrbit_classification p with h | h | h | h | h
  · simp [cd33_eq_mk_typeI, hmk (r := PerfectMatching.fin6TypeIRep) h rfl]
  · simp [cd34, hmk (r := cd34Matching) h (by simp)]
  · simp [cd35, hmk (r := cd35Matching) h (by simp)]
  · simp [cd32, hmk (r := cd32Matching) h (by simp)]
  · simp [cd31, hmk (r := cd31Matching) h (by simp)]

/-- There are exactly `5` chord diagrams of order `3`. -/
theorem card_chordDiagram_three : Fintype.card (ChordDiagram 3) = 5 := by
  have hlist : ([cd31, cd32, cd33, cd34, cd35] : List (ChordDiagram 3)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr pairwise_ne_cd3
  have huniv : ([cd31, cd32, cd33, cd34, cd35] : List (ChordDiagram 3)).toFinset =
      Finset.univ := by
    ext d; simpa [Finset.mem_insert, Finset.mem_singleton] using mem_cd3_finset d
  rw [← Finset.card_univ, ← huniv, List.toFinset_card_of_nodup hlist]; rfl

/-! ### 2. Small-order partial-dual genus polynomials -/

private def finBouquet (k : ℕ) (f : Equiv.Perm (Fin (2 * k)))
    (hf : IsPerfectMatching f) : RibbonGraph.{0} :=
  ⟨Fin (2 * k), inferInstance, inferInstance, finRotate (2 * k), f, hf⟩

private theorem partialDualGenusPoly_mk_eq_finBouquet (k : ℕ)
    (p : PerfectMatching (Fin (2 * k))) (f : Equiv.Perm (Fin (2 * k)))
    (hf : p.val = f) (hpf : IsPerfectMatching f) (N : ℕ)
    (hN : ∀ g ∈ (finBouquet k f hpf).computableGenusList (Equiv.refl _), g ≤ N) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      ∑ g ∈ Finset.range (N + 1),
        ((((finBouquet k f hpf).computableGenusList (Equiv.refl _)).count g : ℕ) : ℤ) •
          (Polynomial.X : Polynomial ℤ) ^ g := by
  rw [ChordDiagram.partialDualGenusPoly_mk]
  have hpoly : p.toRibbonGraph.partialDualGenusPoly =
      (finBouquet k f hpf).partialDualGenusPoly :=
    RibbonGraph.partialDualGenusPoly_eq_of_equiv (Equiv.refl (Fin (2 * k))) (Equiv.ext fun _ ↦ rfl)
      (Equiv.ext fun x ↦ by
        dsimp only [finBouquet]; rw [PerfectMatching.toRibbonGraph_edgeRev]
        exact congrArg (fun (g : Equiv.Perm (Fin (2 * k))) ↦ g x) hf)
  rw [hpoly]
  exact (finBouquet k f hpf).partialDualGenusPoly_eq_sum_range_count (Equiv.refl _) N hN

private theorem partialDualGenusPoly_deg0 {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {f : Equiv.Perm (Fin (2 * k))} (hf : p.val = f) (hpf : IsPerfectMatching f) (c₀ : ℕ)
    (hN : ∀ g ∈ (finBouquet k f hpf).computableGenusList (Equiv.refl _), g ≤ 0)
    (hc0 : ((finBouquet k f hpf).computableGenusList (Equiv.refl _)).count 0 = c₀) :
    (ChordDiagram.mk p).partialDualGenusPoly = c₀ := by
  rw [partialDualGenusPoly_mk_eq_finBouquet k p f hf hpf 0 hN, Finset.sum_range_one, hc0]; simp

private theorem partialDualGenusPoly_deg1 {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {f : Equiv.Perm (Fin (2 * k))} (hf : p.val = f) (hpf : IsPerfectMatching f) (c₀ c₁ : ℕ)
    (hN : ∀ g ∈ (finBouquet k f hpf).computableGenusList (Equiv.refl _), g ≤ 1)
    (hc0 : ((finBouquet k f hpf).computableGenusList (Equiv.refl _)).count 0 = c₀)
    (hc1 : ((finBouquet k f hpf).computableGenusList (Equiv.refl _)).count 1 = c₁) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      (c₀ : Polynomial ℤ) + (c₁ : Polynomial ℤ) * Polynomial.X := by
  rw [partialDualGenusPoly_mk_eq_finBouquet k p f hf hpf 1 hN, Finset.sum_range_succ,
    Finset.sum_range_one, hc0, hc1]; simp [zsmul_eq_mul]

/-- Partial-dual genus polynomial of `cd1` is `2`. -/
theorem partialDualGenusPoly_cd1 : cd1.partialDualGenusPoly = 2 := by
  rw [cd1]
  simpa using partialDualGenusPoly_deg0 cd1Matching_val (by decide) 2 (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd21` is `4`. -/
theorem partialDualGenusPoly_cd21 : cd21.partialDualGenusPoly = 4 := by
  rw [cd21]
  simpa using partialDualGenusPoly_deg0 cd21Matching_val (by decide) 4 (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd22` is `2 + 2 * X`. -/
theorem partialDualGenusPoly_cd22 : cd22.partialDualGenusPoly = 2 + 2 * Polynomial.X := by
  rw [cd22]; simpa using partialDualGenusPoly_deg1 cd22Matching_val (by decide) 2 2
    (by decide) (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd31` is `8`. -/
theorem partialDualGenusPoly_cd31 : cd31.partialDualGenusPoly = 8 := by
  rw [cd31]
  simpa using partialDualGenusPoly_deg0 cd31Matching_val (by decide) 8 (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd32` is `8`. -/
theorem partialDualGenusPoly_cd32 : cd32.partialDualGenusPoly = 8 := by
  rw [cd32]
  simpa using partialDualGenusPoly_deg0 cd32Matching_val (by decide) 8 (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd33` is `4 + 4 * X`. -/
theorem partialDualGenusPoly_cd33 : cd33.partialDualGenusPoly = 4 + 4 * Polynomial.X := by
  rw [cd33]; simpa using partialDualGenusPoly_deg1 cd33Matching_val (by decide) 4 4
    (by decide) (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd34` is `2 + 6 * X`. -/
theorem partialDualGenusPoly_cd34 : cd34.partialDualGenusPoly = 2 + 6 * Polynomial.X := by
  rw [cd34]; simpa using partialDualGenusPoly_deg1 cd34Matching_val (by decide) 2 6
    (by decide) (by decide) (by decide)

/-- Partial-dual genus polynomial of `cd35` is `8 * X`. -/
theorem partialDualGenusPoly_cd35 : cd35.partialDualGenusPoly = 8 * Polynomial.X := by
  rw [cd35]; simpa using partialDualGenusPoly_deg1 cd35Matching_val (by decide) 0 8
    (by decide) (by decide) (by decide)

/-! ### 3. Four-term relations and Vassiliev spaces `A₁, A₂, A₃` -/

private theorem vassiliev_dual_eq_zero_of_of {k : ℕ} {R : Type*} [CommRing R]
    {φ : VassilievModule k R →ₗ[R] R}
    (hφ : ∀ c : ChordDiagram k, φ (VassilievModule.of k R c) = 0) : φ = 0 := by
  refine (VassilievModule.liftEquiv k R).symm.injective (Subtype.ext (funext fun c ↦ ?_))
  have h1 := VassilievModule.liftEquiv_of ((VassilievModule.liftEquiv k R).symm φ) c
  have h2 := VassilievModule.liftEquiv_of ((VassilievModule.liftEquiv k R).symm 0) c
  simp only [Equiv.apply_symm_apply, LinearMap.zero_apply, hφ c] at h1 h2
  exact h1.symm.trans h2

private theorem span_of_eq_top_of_field {k : ℕ} (K : Type*) [Field K] :
    Submodule.span K (Set.range (VassilievModule.of k K)) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  exact hφ_ne (vassiliev_dual_eq_zero_of_of fun c ↦
    LinearMap.mem_ker.mp (hφ_ker (Submodule.subset_span ⟨c, rfl⟩)))

private theorem finsupp_single_cd1_eq (R : Type*) [CommRing R] (f : ChordDiagram 1 →₀ R) :
    f = f cd1 • Finsupp.single cd1 1 := by
  ext d; rw [eq_cd1 d]; simp

private theorem quotient_mk_cd1_eq (R : Type*) [CommRing R] (x : VassilievModule 1 R) :
    ∃ r : R, x = r • Submodule.Quotient.mk (Finsupp.single cd1 (1 : R)) := by
  induction x using Submodule.Quotient.induction_on with | _ f =>
  exact ⟨f cd1, by rw [← Submodule.Quotient.mk_smul, ← finsupp_single_cd1_eq]⟩

private def weight1 (R : Type*) [CommRing R] : WeightSystem 1 R :=
  ⟨fun _ ↦ 1, fun _ _ _ _ ⟨n, hk, _⟩ ↦ by omega⟩

private theorem cd1_unit_rep (R : Type*) [CommRing R] :
    let φ := VassilievModule.liftEquiv 1 R (weight1 R)
    let e : VassilievModule 1 R := Submodule.Quotient.mk (Finsupp.single cd1 1)
    ∃ u : R, VassilievModule.of 1 R cd1 = u • e ∧ u * φ e = 1 := by
  obtain ⟨u, hu⟩ := quotient_mk_cd1_eq R (VassilievModule.of 1 R cd1)
  refine ⟨u, hu, ?_⟩
  have h1 := VassilievModule.liftEquiv_of (weight1 R) cd1
  rw [hu, map_smul, smul_eq_mul] at h1; simpa [weight1] using h1

/-- At order `1`, every four-term relation is vacuous, so `fourTermSubmodule 1 R = ⊥`. -/
theorem fourTermSubmodule_one (R : Type*) [CommRing R] : fourTermSubmodule 1 R = ⊥ := by
  let φ := VassilievModule.liftEquiv 1 R (weight1 R)
  let e : VassilievModule 1 R := Submodule.Quotient.mk (Finsupp.single cd1 1)
  obtain ⟨u, _, hua⟩ := cd1_unit_rep R
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot, finsupp_single_cd1_eq R x]
  have hmk0 : (Submodule.Quotient.mk x : VassilievModule 1 R) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [finsupp_single_cd1_eq R x, Submodule.Quotient.mk_smul] at hmk0
  have h0 : x cd1 * φ e = 0 := by simpa [e, map_smul, smul_eq_mul, map_zero] using congrArg φ hmk0
  have hcd1 : x cd1 = 0 := by rw [← mul_one (x cd1), ← hua, mul_comm u, ← mul_assoc, h0, zero_mul]
  rw [hcd1, zero_smul]

private theorem linearIndependent_vassiliev_one (R : Type*) [CommRing R] :
    LinearIndependent R ![VassilievModule.of 1 R cd1] := by
  let φ := VassilievModule.liftEquiv 1 R (weight1 R)
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
  simpa [Fin.sum_univ_one, map_smul, φ, VassilievModule.liftEquiv_of, smul_eq_mul, map_zero,
    weight1] using congrArg φ hc

private theorem span_vassiliev_one (R : Type*) [CommRing R] :
    ⊤ ≤ Submodule.span R (Set.range ![VassilievModule.of 1 R cd1]) := by
  let φ := VassilievModule.liftEquiv 1 R (weight1 R)
  let e : VassilievModule 1 R := Submodule.Quotient.mk (Finsupp.single cd1 1)
  obtain ⟨u, hu, hua⟩ := cd1_unit_rep R
  have hmk : e = φ e • VassilievModule.of 1 R cd1 := by
    rw [hu, smul_smul, mul_comm (φ e) u, hua, one_smul]
  intro x _; obtain ⟨r, rfl⟩ := quotient_mk_cd1_eq R x
  change r • e ∈ _; rw [hmk, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Canonical `1`-element `R`-basis `{of 1 R cd1}` of `VassilievModule 1 R`. -/
noncomputable def vassilievBasis1 (R : Type*) [CommRing R] :
    Module.Basis (Fin 1) R (VassilievModule 1 R) :=
  Module.Basis.mk (linearIndependent_vassiliev_one R) (span_vassiliev_one R)

/-- Evaluation of `vassilievBasis1 R`. -/
@[simp] theorem vassilievBasis1_apply (R : Type*) [CommRing R] (i : Fin 1) :
    vassilievBasis1 R i = VassilievModule.of 1 R cd1 := by
  obtain rfl : i = 0 := Fin.ext (by omega); exact Module.Basis.mk_apply _ _ 0

/-- `VassilievModule 1 ℚ` has dimension `1`. -/
theorem finrank_vassilievModule_one : Module.finrank ℚ (VassilievModule 1 ℚ) = 1 := by
  rw [Module.finrank_eq_card_basis (vassilievBasis1 ℚ), Fintype.card_fin]

private def emptyMatching : PerfectMatching (Fin 0) :=
  PerfectMatching.mk 1 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

private def cfg0 : FourTermConfig 0 := ⟨0, 0, 0, rfl, emptyMatching⟩

private theorem fourTermConfig_zero_eq (cfg : FourTermConfig 0) : cfg = cfg0 := by
  have hsum := cfg.sum_eq
  exact FourTermConfig.ext (show cfg.a = 0 by omega) (show cfg.b = 0 by omega)
    (show cfg.c = 0 by omega) (Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i))

private theorem cfg0_diagram_eq {idx : Fin 4} {q : PerfectMatching (Fin 4)}
    {f : Equiv.Perm (Fin 4)} (hf : q.val = f)
    (heq : ∀ i j : Fin 4, f i = j →
      (match (cfg0.dartList idx)[i.1]'(by rw [cfg0.length_dartList]; exact i.isLt) with
      | none => some (Sum.inl 0) | some (Sum.inl ⟨0, _⟩) => none
      | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2) | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
      | some (Sum.inr u) => Fin.elim0 u) =
      (cfg0.dartList idx)[j.1]'(by rw [cfg0.length_dartList]; exact j.isLt)) :
    cfg0.diagram idx = q := by
  refine Subtype.ext (Equiv.ext fun i ↦ (cfg0.diagram_val_eq_iff idx i (q.val i)).mpr ?_)
  rw [cfg0.dartEquiv_apply, cfg0.dartEquiv_apply]
  have hm : ∀ x : FourTermConfig.ModelDart 0,
      (FourTermConfig.modelMatching (n := 0) emptyMatching).val x = match x with
        | none => some (Sum.inl 0) | some (Sum.inl ⟨0, _⟩) => none
        | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2) | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
        | some (Sum.inr u) => Fin.elim0 u := fun x ↦ by
    rcases x with _ | (i' | u)
    · exact FourTermConfig.modelMatching_none _
    · fin_cases i' <;> first
        | exact FourTermConfig.modelMatching_inl_zero _
        | exact FourTermConfig.modelMatching_inl_one _
        | exact FourTermConfig.modelMatching_inl_two _
    · exact Fin.elim0 u
  change (FourTermConfig.modelMatching (n := 0) emptyMatching).val _ = _
  rw [hm]; exact heq i (q.val i) (by rw [hf])

private theorem cfg0_chordDiagram_0 : cfg0.chordDiagram 0 = cd21 :=
  (FourTermConfig.chordDiagram_def _ _).trans
    (congrArg ChordDiagram.mk (cfg0_diagram_eq cd21Matching_val (by decide)))

private theorem cfg0_chordDiagram_1 : cfg0.chordDiagram 1 = cd22 :=
  (FourTermConfig.chordDiagram_def _ _).trans
    (congrArg ChordDiagram.mk (cfg0_diagram_eq cd22Matching_val (by decide)))

private theorem cfg0_chordDiagram_2 : cfg0.chordDiagram 2 = cd22 :=
  (FourTermConfig.chordDiagram_def _ _).trans
    (congrArg ChordDiagram.mk (cfg0_diagram_eq cd22Matching_val (by decide)))

private theorem cfg0_chordDiagram_3 : cfg0.chordDiagram 3 = cd21 := by
  rw [FourTermConfig.chordDiagram_def, cd21, ← ChordDiagram.mk_cyclicShift (k := 2) cd21Matching]
  refine congrArg _ (cfg0_diagram_eq (f := cd21Matching.cyclicShift.val) rfl fun i j hij ↦ ?_)
  rw [PerfectMatching.cyclicShift_val_apply_of_neZero, cd21Matching_val] at hij
  revert i j hij; decide

private theorem satisfiesFourTerm_two {R : Type*} [CommRing R] (w : ChordDiagram 2 → R) :
    SatisfiesFourTerm w := by
  intro c₁ c₂ c₃ c₄ ⟨n, hk, cfg, h1, h2, h3, h4⟩
  obtain rfl : n = 0 := by omega
  obtain rfl : cfg = cfg0 := fourTermConfig_zero_eq cfg
  have hkr : hk = rfl := rfl
  rw [h1, h2, h3, h4, hkr]; dsimp only
  rw [cfg0_chordDiagram_0, cfg0_chordDiagram_1, cfg0_chordDiagram_2, cfg0_chordDiagram_3]; abel

private theorem finsupp_cd2_eq (R : Type*) [CommRing R] (f : ChordDiagram 2 →₀ R) :
    f = f cd21 • Finsupp.single cd21 1 + f cd22 • Finsupp.single cd22 1 := by
  ext d; rcases eq_cd21_or_cd22 d with rfl | rfl <;> simp [cd21_ne_cd22, cd21_ne_cd22.symm]

private theorem quotient_mk_cd2_eq (R : Type*) [CommRing R] (x : VassilievModule 2 R) :
    ∃ r₀ r₁ : R,
      x = r₀ • Submodule.Quotient.mk (Finsupp.single cd21 (1 : R)) +
        r₁ • Submodule.Quotient.mk (Finsupp.single cd22 (1 : R)) := by
  induction x using Submodule.Quotient.induction_on with | _ f =>
  exact ⟨f cd21, f cd22, by
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      ← finsupp_cd2_eq]⟩

private theorem inv_two_by_two {R : Type*} [CommRing R]
    {a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : R}
    (h00 : a₀₀ * b₀₀ + a₀₁ * b₁₀ = 1) (h01 : a₀₀ * b₀₁ + a₀₁ * b₁₁ = 0)
    (h10 : a₁₀ * b₀₀ + a₁₁ * b₁₀ = 0) (h11 : a₁₀ * b₀₁ + a₁₁ * b₁₁ = 1) :
    (b₀₀ * a₀₀ + b₀₁ * a₁₀ = 1) ∧ (b₀₀ * a₀₁ + b₀₁ * a₁₁ = 0) ∧
      (b₁₀ * a₀₀ + b₁₁ * a₁₀ = 0) ∧ (b₁₀ * a₀₁ + b₁₁ * a₁₁ = 1) := by
  let d := a₀₀ * a₁₁ - a₀₁ * a₁₀; let d' := b₀₀ * b₁₁ - b₀₁ * b₁₀
  have hdd' : d * d' = 1 := by
    rw [show d * d' = (a₀₀ * b₀₀ + a₀₁ * b₁₀) * (a₁₀ * b₀₁ + a₁₁ * b₁₁) -
      (a₀₀ * b₀₁ + a₀₁ * b₁₁) * (a₁₀ * b₀₀ + a₁₁ * b₁₀) by dsimp [d, d']; ring,
      h00, h11, h01, h10]; ring
  have hb00 : d * b₀₀ = a₁₁ := by
    rw [show d * b₀₀ = a₁₁ * (a₀₀ * b₀₀ + a₀₁ * b₁₀) - a₀₁ * (a₁₀ * b₀₀ + a₁₁ * b₁₀) by
      dsimp [d]; ring, h00, h10]; ring
  have hb01 : d * b₀₁ = -a₀₁ := by
    rw [show d * b₀₁ = a₁₁ * (a₀₀ * b₀₁ + a₀₁ * b₁₁) - a₀₁ * (a₁₀ * b₀₁ + a₁₁ * b₁₁) by
      dsimp [d]; ring, h01, h11]; ring
  have hb10 : d * b₁₀ = -a₁₀ := by
    rw [show d * b₁₀ = a₀₀ * (a₁₀ * b₀₀ + a₁₁ * b₁₀) - a₁₀ * (a₀₀ * b₀₀ + a₀₁ * b₁₀) by
      dsimp [d]; ring, h10, h00]; ring
  have hb11 : d * b₁₁ = a₀₀ := by
    rw [show d * b₁₁ = a₀₀ * (a₁₀ * b₀₁ + a₁₁ * b₁₁) - a₁₀ * (a₀₀ * b₀₁ + a₀₁ * b₁₁) by
      dsimp [d]; ring, h11, h01]; ring
  have mul_d (x : R) : x = d' * (d * x) := by rw [← mul_assoc, mul_comm d' d, hdd', one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [mul_d (_ * _ + _ * _), mul_add, ← mul_assoc, ← mul_assoc]
     simp only [hb00, hb01, hb10, hb11]
     first | ring1 | (refine Eq.trans ?_ hdd'; dsimp [d]; ring))

private def weight20 (R : Type*) [CommRing R] : WeightSystem 2 R :=
  ⟨fun d ↦ if d = cd21 then 1 else 0, satisfiesFourTerm_two _⟩

private def weight21 (R : Type*) [CommRing R] : WeightSystem 2 R :=
  ⟨fun d ↦ if d = cd22 then 1 else 0, satisfiesFourTerm_two _⟩

private theorem cd2_matrix_coeffs (R : Type*) [CommRing R] :
    ∃ a₀₀ a₀₁ a₁₀ a₁₁ : R,
      let φ0 := VassilievModule.liftEquiv 2 R (weight20 R)
      let φ1 := VassilievModule.liftEquiv 2 R (weight21 R)
      let e0 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd21 1)
      let e1 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd22 1)
      VassilievModule.of 2 R cd21 = a₀₀ • e0 + a₀₁ • e1 ∧
      VassilievModule.of 2 R cd22 = a₁₀ • e0 + a₁₁ • e1 ∧
      (φ0 e0 * a₀₀ + φ1 e0 * a₁₀ = 1) ∧ (φ0 e0 * a₀₁ + φ1 e0 * a₁₁ = 0) ∧
      (φ0 e1 * a₀₀ + φ1 e1 * a₁₀ = 0) ∧ (φ0 e1 * a₀₁ + φ1 e1 * a₁₁ = 1) := by
  let φ0 := VassilievModule.liftEquiv 2 R (weight20 R)
  let φ1 := VassilievModule.liftEquiv 2 R (weight21 R)
  obtain ⟨a₀₀, a₀₁, hof0⟩ := quotient_mk_cd2_eq R (VassilievModule.of 2 R cd21)
  obtain ⟨a₁₀, a₁₁, hof1⟩ := quotient_mk_cd2_eq R (VassilievModule.of 2 R cd22)
  let e0 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd21 1)
  let e1 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd22 1)
  have h00 : a₀₀ * φ0 e0 + a₀₁ * φ0 e1 = 1 := by simpa [φ0, weight20, hof0, map_add, map_smul,
    smul_eq_mul] using VassilievModule.liftEquiv_of (weight20 R) cd21
  have h01 : a₀₀ * φ1 e0 + a₀₁ * φ1 e1 = 0 := by simpa [φ1, weight21, hof0, cd21_ne_cd22,
    map_add, map_smul, smul_eq_mul] using VassilievModule.liftEquiv_of (weight21 R) cd21
  have h10 : a₁₀ * φ0 e0 + a₁₁ * φ0 e1 = 0 := by simpa [φ0, weight20, hof1, cd21_ne_cd22.symm,
    map_add, map_smul, smul_eq_mul] using VassilievModule.liftEquiv_of (weight20 R) cd22
  have h11 : a₁₀ * φ1 e0 + a₁₁ * φ1 e1 = 1 := by simpa [φ1, weight21, hof1, map_add, map_smul,
    smul_eq_mul] using VassilievModule.liftEquiv_of (weight21 R) cd22
  obtain ⟨k00, k01, k10, k11⟩ := inv_two_by_two h00 h01 h10 h11
  exact ⟨a₀₀, a₀₁, a₁₀, a₁₁, hof0, hof1, k00, k01, k10, k11⟩

/-- Every order-`2` four-term relation vanishes, so `fourTermSubmodule 2 R = ⊥`. -/
theorem fourTermSubmodule_two (R : Type*) [CommRing R] : fourTermSubmodule 2 R = ⊥ := by
  let φ0 := VassilievModule.liftEquiv 2 R (weight20 R)
  let φ1 := VassilievModule.liftEquiv 2 R (weight21 R)
  let e0 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd21 1)
  let e1 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd22 1)
  obtain ⟨a₀₀, a₀₁, a₁₀, a₁₁, -, -, k00, k01, k10, k11⟩ := cd2_matrix_coeffs R
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  have hmk0 : (Submodule.Quotient.mk x : VassilievModule 2 R) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  have hmkx : (Submodule.Quotient.mk x : VassilievModule 2 R) = x cd21 • e0 + x cd22 • e1 := by
    conv_lhs => rw [finsupp_cd2_eq R x]
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
  rw [hmkx] at hmk0
  have hp0 : x cd21 * φ0 e0 + x cd22 * φ0 e1 = 0 := by
    simpa [e0, e1, map_add, map_smul, smul_eq_mul, map_zero] using congrArg φ0 hmk0
  have hp1 : x cd21 * φ1 e0 + x cd22 * φ1 e1 = 0 := by
    simpa [e0, e1, map_add, map_smul, smul_eq_mul, map_zero] using congrArg φ1 hmk0
  have hcomb (u v : R) :
      x cd21 * (φ0 e0 * u + φ1 e0 * v) + x cd22 * (φ0 e1 * u + φ1 e1 * v) = 0 := by
    rw [show x cd21 * (φ0 e0 * u + φ1 e0 * v) + x cd22 * (φ0 e1 * u + φ1 e1 * v) =
      (x cd21 * φ0 e0 + x cd22 * φ0 e1) * u + (x cd21 * φ1 e0 + x cd22 * φ1 e1) * v by ring,
      hp0, hp1]; ring
  have hx0 : x cd21 = 0 := by have h := hcomb a₀₀ a₁₀; rw [k00, k10] at h; simpa using h
  have hx1 : x cd22 = 0 := by have h := hcomb a₀₁ a₁₁; rw [k01, k11] at h; simpa using h
  rw [finsupp_cd2_eq R x, hx0, hx1, zero_smul, zero_smul, add_zero]

private theorem linearIndependent_vassiliev_two (R : Type*) [CommRing R] :
    LinearIndependent R ![VassilievModule.of 2 R cd21, VassilievModule.of 2 R cd22] := by
  let φ0 := VassilievModule.liftEquiv 2 R (weight20 R)
  let φ1 := VassilievModule.liftEquiv 2 R (weight21 R)
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i
  · simpa [Fin.sum_univ_two, map_add, map_smul, φ0, VassilievModule.liftEquiv_of, smul_eq_mul,
      map_zero, weight20, cd21_ne_cd22.symm] using congrArg φ0 hc
  · simpa [Fin.sum_univ_two, map_add, map_smul, φ1, VassilievModule.liftEquiv_of, smul_eq_mul,
      map_zero, weight21, cd21_ne_cd22] using congrArg φ1 hc

private theorem span_vassiliev_two (R : Type*) [CommRing R] :
    ⊤ ≤ Submodule.span R
      (Set.range ![VassilievModule.of 2 R cd21, VassilievModule.of 2 R cd22]) := by
  let φ0 := VassilievModule.liftEquiv 2 R (weight20 R)
  let φ1 := VassilievModule.liftEquiv 2 R (weight21 R)
  let e0 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd21 1)
  let e1 : VassilievModule 2 R := Submodule.Quotient.mk (Finsupp.single cd22 1)
  obtain ⟨a₀₀, a₀₁, a₁₀, a₁₁, hof0, hof1, k00, k01, k10, k11⟩ := cd2_matrix_coeffs R
  intro x _; obtain ⟨r₀, r₁, rfl⟩ := quotient_mk_cd2_eq R x
  have he : r₀ • e0 + r₁ • e1 =
      (r₀ * φ0 e0 + r₁ * φ0 e1) • VassilievModule.of 2 R cd21 +
        (r₀ * φ1 e0 + r₁ * φ1 e1) • VassilievModule.of 2 R cd22 := by
    rw [hof0, hof1]
    calc r₀ • e0 + r₁ • e1
        = r₀ • ((φ0 e0 * a₀₀ + φ1 e0 * a₁₀) • e0 + (φ0 e0 * a₀₁ + φ1 e0 * a₁₁) • e1) +
            r₁ • ((φ0 e1 * a₀₀ + φ1 e1 * a₁₀) • e0 +
              (φ0 e1 * a₀₁ + φ1 e1 * a₁₁) • e1) := by rw [k00, k01, k10, k11]; simp
      _ = _ := by dsimp only [e0, e1]; simp only [add_smul, smul_add, mul_smul]; abel
  change r₀ • e0 + r₁ • e1 ∈ _; rw [he]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Canonical `2`-element `R`-basis `{of 2 R cd21, of 2 R cd22}` of `VassilievModule 2 R`. -/
noncomputable def vassilievBasis2 (R : Type*) [CommRing R] :
    Module.Basis (Fin 2) R (VassilievModule 2 R) :=
  Module.Basis.mk (linearIndependent_vassiliev_two R) (span_vassiliev_two R)

/-- Evaluation of `vassilievBasis2 R` at `0`. -/
@[simp] theorem vassilievBasis2_zero (R : Type*) [CommRing R] :
    vassilievBasis2 R 0 = VassilievModule.of 2 R cd21 := Module.Basis.mk_apply _ _ 0

/-- Evaluation of `vassilievBasis2 R` at `1`. -/
@[simp] theorem vassilievBasis2_one (R : Type*) [CommRing R] :
    vassilievBasis2 R 1 = VassilievModule.of 2 R cd22 := Module.Basis.mk_apply _ _ 1

/-- `VassilievModule 2 ℚ` has dimension `2`. -/
theorem finrank_vassilievModule_two : Module.finrank ℚ (VassilievModule 2 ℚ) = 2 := by
  rw [Module.finrank_eq_card_basis (vassilievBasis2 ℚ), Fintype.card_fin]

private def cfg1 (a b c : ℕ) (h : a + b + c = 2) : FourTermConfig 1 := ⟨a, b, c, h, cd1Matching⟩

private theorem fourTermConfig_one_eq (cfg : FourTermConfig 1) :
    ∃ (a b c : ℕ) (h : a + b + c = 2), cfg = cfg1 a b c h :=
  ⟨cfg.a, cfg.b, cfg.c, cfg.sum_eq, FourTermConfig.ext rfl rfl rfl (matching_fin2_eq cfg.matching)⟩

private theorem cfg1_chordDiagram_eq {a b c : ℕ} (h : a + b + c = 2) (idx : Fin 4)
    (d : ChordDiagram 3) (q : PerfectMatching (Fin 6)) (hd : d = ChordDiagram.mk q)
    {f : Equiv.Perm (Fin 6)} (hf : q.val = f) (s : ℕ)
    (heq : ∀ i j : Fin 6, f (i + Fin.ofNat 6 s) - Fin.ofNat 6 s = j →
      (match ((cfg1 a b c h).dartList idx)[i.1]'(by
          rw [(cfg1 a b c h).length_dartList]; exact i.isLt) with
      | none => some (Sum.inl 0) | some (Sum.inl ⟨0, _⟩) => none
      | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2) | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
      | some (Sum.inr u) => some (Sum.inr (Equiv.swap (0 : Fin 2) 1 u))) =
      ((cfg1 a b c h).dartList idx)[j.1]'(by
        rw [(cfg1 a b c h).length_dartList]; exact j.isLt)) :
    (cfg1 a b c h).chordDiagram idx = d := by
  rw [hd, FourTermConfig.chordDiagram_def]
  have hs : (cfg1 a b c h).diagram idx = (PerfectMatching.cyclicShift^[s]) q := by
    refine Subtype.ext (Equiv.ext fun i ↦ ((cfg1 a b c h).diagram_val_eq_iff idx i
      (((PerfectMatching.cyclicShift^[s]) q).val i)).mpr ?_)
    rw [(cfg1 a b c h).dartEquiv_apply, (cfg1 a b c h).dartEquiv_apply]
    have hval : ((PerfectMatching.cyclicShift^[s]) q).val i =
        f (i + Fin.ofNat 6 s) - Fin.ofNat 6 s := by
      rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, hf]
    have hm : ∀ x : FourTermConfig.ModelDart 1,
        (FourTermConfig.modelMatching (n := 1) (cfg1 a b c h).matching).val x = match x with
          | none => some (Sum.inl 0) | some (Sum.inl ⟨0, _⟩) => none
          | some (Sum.inl ⟨1, _⟩) => some (Sum.inl 2) | some (Sum.inl ⟨2, _⟩) => some (Sum.inl 1)
          | some (Sum.inr u) => some (Sum.inr (Equiv.swap (0 : Fin 2) 1 u)) := fun x ↦ by
      rcases x with _ | (i' | u)
      · exact FourTermConfig.modelMatching_none _
      · fin_cases i' <;> first
          | exact FourTermConfig.modelMatching_inl_zero _
          | exact FourTermConfig.modelMatching_inl_one _
          | exact FourTermConfig.modelMatching_inl_two _
      · rw [FourTermConfig.modelMatching_inr]; simp [cfg1, cd1Matching_val]
    rw [hm]; exact heq i (((PerfectMatching.cyclicShift^[s]) q).val i) hval.symm
  rw [hs]; exact ChordDiagram.sound (PerfectMatching.mem_cyclicShiftOrbit_comm.mp
    ((PerfectMatching.mem_cyclicShiftOrbit_iff _ _).mpr ⟨s, rfl⟩))

private theorem cfg1_200 :
    (cfg1 2 0 0 rfl).chordDiagram 0 = cd31 ∧ (cfg1 2 0 0 rfl).chordDiagram 1 = cd33 ∧
      (cfg1 2 0 0 rfl).chordDiagram 2 = cd33 ∧ (cfg1 2 0 0 rfl).chordDiagram 3 = cd32 :=
  ⟨cfg1_chordDiagram_eq rfl 0 cd31 cd31Matching rfl cd31Matching_val 4 (by decide),
    cfg1_chordDiagram_eq rfl 1 cd33 cd33Matching rfl cd33Matching_val 1 (by decide),
    cfg1_chordDiagram_eq rfl 2 cd33 cd33Matching rfl cd33Matching_val 1 (by decide),
    cfg1_chordDiagram_eq rfl 3 cd32 cd32Matching rfl cd32Matching_val 5 (by decide)⟩

private theorem cfg1_110 :
    (cfg1 1 1 0 rfl).chordDiagram 0 = cd34 ∧ (cfg1 1 1 0 rfl).chordDiagram 1 = cd35 ∧
      (cfg1 1 1 0 rfl).chordDiagram 2 = cd34 ∧ (cfg1 1 1 0 rfl).chordDiagram 3 = cd33 :=
  ⟨cfg1_chordDiagram_eq rfl 0 cd34 cd34Matching rfl cd34Matching_val 0 (by decide),
    cfg1_chordDiagram_eq rfl 1 cd35 cd35Matching rfl cd35Matching_val 0 (by decide),
    cfg1_chordDiagram_eq rfl 2 cd34 cd34Matching rfl cd34Matching_val 5 (by decide),
    cfg1_chordDiagram_eq rfl 3 cd33 cd33Matching rfl cd33Matching_val 3 (by decide)⟩

/-- First `(4T)` relation in `A₃`: `cd31 = cd32` modulo `(4T)`. -/
theorem vassiliev_cd31_eq_cd32 {R : Type*} [CommRing R] :
    VassilievModule.of 3 R cd31 = VassilievModule.of 3 R cd32 := by
  have hrel := VassilievModule.fourTerm (R := R)
    ⟨1, rfl, cfg1 2 0 0 rfl, cfg1_200.1.symm, cfg1_200.2.1.symm,
      cfg1_200.2.2.1.symm, cfg1_200.2.2.2.symm⟩
  rw [sub_add_cancel, sub_eq_zero] at hrel; exact hrel

/-- Second `(4T)` relation in `A₃`: `cd35 - 2 • cd34 + cd33 = 0` modulo `(4T)`. -/
theorem vassiliev_cd35_relation {R : Type*} [CommRing R] :
    VassilievModule.of 3 R cd35 - (2 : R) • VassilievModule.of 3 R cd34 +
      VassilievModule.of 3 R cd33 = 0 := by
  have hrel := VassilievModule.fourTerm (R := R)
    ⟨1, rfl, cfg1 1 1 0 rfl, cfg1_110.1.symm, cfg1_110.2.1.symm,
      cfg1_110.2.2.1.symm, cfg1_110.2.2.2.symm⟩
  rw [← neg_eq_zero] at hrel; convert hrel using 1; rw [two_smul]; abel

private def coordWeightFun (j : Fin 3) (R : Type*) [CommRing R] (d : ChordDiagram 3) : R :=
  match j with
  | ⟨0, _⟩ => if d = cd31 ∨ d = cd32 then 1 else 0
  | ⟨1, _⟩ => if d = cd33 then 1 else if d = cd35 then -1 else 0
  | ⟨2, _⟩ => if d = cd34 then 1 else if d = cd35 then 2 else 0

private theorem coordWeightFun_eval (R : Type*) [CommRing R] :
    (coordWeightFun 0 R cd31 = 1 ∧ coordWeightFun 0 R cd32 = 1 ∧
      coordWeightFun 0 R cd33 = 0 ∧ coordWeightFun 0 R cd34 = 0 ∧
      coordWeightFun 0 R cd35 = 0) ∧
    (coordWeightFun 1 R cd31 = 0 ∧ coordWeightFun 1 R cd32 = 0 ∧
      coordWeightFun 1 R cd33 = 1 ∧ coordWeightFun 1 R cd34 = 0 ∧
      coordWeightFun 1 R cd35 = -1) ∧
    (coordWeightFun 2 R cd31 = 0 ∧ coordWeightFun 2 R cd32 = 0 ∧
      coordWeightFun 2 R cd33 = 0 ∧ coordWeightFun 2 R cd34 = 1 ∧
      coordWeightFun 2 R cd35 = 2) := by
  have hp := pairwise_ne_cd3
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hp
  rcases hp with ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, ⟨h45, -⟩⟩
  simp [coordWeightFun, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
    h13.symm, h14.symm, h15.symm, h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm]

private def coordWeightSystem (j : Fin 3) (R : Type*) [CommRing R] : WeightSystem 3 R :=
  ⟨coordWeightFun j R, by
    intro c₁ c₂ c₃ c₄ ⟨n, hk, cfg, h1, h2, h3, h4⟩
    obtain rfl : n = 1 := by omega
    obtain ⟨a, b, c, hsum, rfl⟩ := fourTermConfig_one_eq cfg
    rw [h1, h2, h3, h4]; have hev := coordWeightFun_eval R
    have hc : (a = 0 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨
        (a = 0 ∧ b = 2 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
        (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [cfg1_chordDiagram_eq rfl 0 cd32 cd32Matching rfl cd32Matching_val 0 (by decide),
        cfg1_chordDiagram_eq rfl 1 cd33 cd33Matching rfl cd33Matching_val 4 (by decide),
        cfg1_chordDiagram_eq rfl 2 cd33 cd33Matching rfl cd33Matching_val 4 (by decide),
        cfg1_chordDiagram_eq rfl 3 cd31 cd31Matching rfl cd31Matching_val 4 (by decide)]
      fin_cases j <;> simp [hev]
    · rw [cfg1_chordDiagram_eq rfl 0 cd33 cd33Matching rfl cd33Matching_val 2 (by decide),
        cfg1_chordDiagram_eq rfl 1 cd34 cd34Matching rfl cd34Matching_val 0 (by decide),
        cfg1_chordDiagram_eq rfl 2 cd35 cd35Matching rfl cd35Matching_val 0 (by decide),
        cfg1_chordDiagram_eq rfl 3 cd34 cd34Matching rfl cd34Matching_val 5 (by decide)]
      (fin_cases j <;> simp [hev]); ring
    · rw [cfg1_chordDiagram_eq rfl 0 cd31 cd31Matching rfl cd31Matching_val 2 (by decide),
        cfg1_chordDiagram_eq rfl 1 cd33 cd33Matching rfl cd33Matching_val 5 (by decide),
        cfg1_chordDiagram_eq rfl 2 cd33 cd33Matching rfl cd33Matching_val 0 (by decide),
        cfg1_chordDiagram_eq rfl 3 cd31 cd31Matching rfl cd31Matching_val 0 (by decide)]
      fin_cases j <;> simp [hev]
    · rw [cfg1_chordDiagram_eq rfl 0 cd33 cd33Matching rfl cd33Matching_val 5 (by decide),
        cfg1_chordDiagram_eq rfl 1 cd34 cd34Matching rfl cd34Matching_val 1 (by decide),
        cfg1_chordDiagram_eq rfl 2 cd34 cd34Matching rfl cd34Matching_val 1 (by decide),
        cfg1_chordDiagram_eq rfl 3 cd33 cd33Matching rfl cd33Matching_val 0 (by decide)]
      fin_cases j <;> simp [hev]
    · rw [cfg1_110.1, cfg1_110.2.1, cfg1_110.2.2.1, cfg1_110.2.2.2]
      (fin_cases j <;> simp [hev]); ring
    · rw [cfg1_200.1, cfg1_200.2.1, cfg1_200.2.2.1, cfg1_200.2.2.2]
      fin_cases j <;> simp [hev]⟩

/-- The three classes `cd32, cd33, cd34` are `R`-linearly independent in `VassilievModule 3 R`. -/
theorem linearIndependent_vassiliev_three (R : Type*) [CommRing R] :
    LinearIndependent R
      ![VassilievModule.of 3 R cd32, VassilievModule.of 3 R cd33,
        VassilievModule.of 3 R cd34] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  let φ (j : Fin 3) := VassilievModule.liftEquiv 3 R (coordWeightSystem j R)
  have hzero := congrArg (φ i) hc
  rw [map_zero, map_sum] at hzero; have hev := coordWeightFun_eval R
  simp only [Fin.sum_univ_three, map_smul, smul_eq_mul, φ] at hzero
  fin_cases i <;> simpa [coordWeightSystem, hev] using hzero

/-- Over any field `K`, the three classes `cd32, cd33, cd34` span `VassilievModule 3 K`. -/
theorem span_vassiliev_three (K : Type*) [Field K] :
    Submodule.span K
      (Set.range ![VassilievModule.of 3 K cd32, VassilievModule.of 3 K cd33,
        VassilievModule.of 3 K cd34]) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  refine hφ_ne (vassiliev_dual_eq_zero_of_of fun d ↦ ?_)
  have hk (i : Fin 3) := LinearMap.mem_ker.mp (hφ_ker (Submodule.subset_span ⟨i, rfl⟩))
  have h32 : φ (VassilievModule.of 3 K cd32) = 0 := hk 0
  have h33 : φ (VassilievModule.of 3 K cd33) = 0 := hk 1
  have h34 : φ (VassilievModule.of 3 K cd34) = 0 := hk 2
  have h31 : φ (VassilievModule.of 3 K cd31) = 0 := by rw [vassiliev_cd31_eq_cd32, h32]
  have h35 : φ (VassilievModule.of 3 K cd35) = 0 := by
    simpa [map_add, map_sub, map_smul, h34, h33] using
      congrArg φ (vassiliev_cd35_relation (R := K))
  rcases (by simpa using mem_cd3_finset d :
      d = cd31 ∨ d = cd32 ∨ d = cd33 ∨ d = cd34 ∨ d = cd35) with
    rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Canonical `3`-element `K`-basis `{cd32, cd33, cd34}` of `VassilievModule 3 K` over any field
`K`. -/
noncomputable def vassilievBasis3 (K : Type*) [Field K] :
    Module.Basis (Fin 3) K (VassilievModule 3 K) :=
  Module.Basis.mk (linearIndependent_vassiliev_three K) (le_of_eq (span_vassiliev_three K).symm)

/-- Evaluation of `vassilievBasis3 K`. -/
@[simp] theorem vassilievBasis3_apply (K : Type*) [Field K] (i : Fin 3) :
    vassilievBasis3 K i =
      ![VassilievModule.of 3 K cd32, VassilievModule.of 3 K cd33,
        VassilievModule.of 3 K cd34] i :=
  Module.Basis.mk_apply _ _ i

/-- `VassilievModule 3 ℚ` has dimension `3`. -/
theorem finrank_vassilievModule_three : Module.finrank ℚ (VassilievModule 3 ℚ) = 3 := by
  rw [Module.finrank_eq_card_basis (vassilievBasis3 ℚ), Fintype.card_fin]

/-! ### 4. Multiplication modulo `(4T)` -/

private structure ListDeck (α : Type*) (k : ℕ) where
  list : List α
  nodup : list.Nodup
  len : list.length = 2 * k
  cov : ∀ x : α, x ∈ list

private def ListDeck.ofPerm {α : Type*} {k : ℕ} (D : ListDeck α k) (L : List α)
    (hP : L.Perm D.list) : ListDeck α k :=
  ⟨L, hP.nodup_iff.mpr D.nodup, hP.length_eq.trans D.len, fun x ↦ hP.mem_iff.mpr (D.cov x)⟩

private def ListDeck.finRange (k : ℕ) : ListDeck (Fin (2 * k)) k :=
  ⟨List.finRange (2 * k), List.nodup_finRange (2 * k), List.length_finRange, List.mem_finRange⟩

private def ListDeck.shiftFinRange (k : ℕ) [NeZero (2 * k)] : ListDeck (Fin (2 * k)) k :=
  ⟨(List.finRange (2 * k)).map (· + 1), (List.nodup_finRange (2 * k)).map (add_left_injective 1),
    by simp, fun x ↦ List.mem_map.mpr ⟨x - 1, List.mem_finRange _, sub_add_cancel x 1⟩⟩

private def ListDeck.sum {α β : Type*} {m n : ℕ} (D₁ : ListDeck α m) (D₂ : ListDeck β n) :
    ListDeck (α ⊕ β) (m + n) where
  list := D₁.list.map Sum.inl ++ D₂.list.map Sum.inr
  nodup := List.nodup_append.mpr ⟨D₁.nodup.map Sum.inl_injective, D₂.nodup.map Sum.inr_injective,
    fun _ hx _ hy ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      exact Sum.inl_ne_inr⟩
  len := by simp [D₁.len, D₂.len]; omega
  cov x := by rcases x with a | b <;> simp [List.mem_append, List.mem_map, D₁.cov, D₂.cov]

private def ListDeck.fourTerm {k : ℕ} (cfg : FourTermConfig k) (idx : Fin 4) :
    ListDeck (FourTermConfig.ModelDart k) (k + 2) :=
  ⟨cfg.dartList idx, cfg.nodup_dartList idx, cfg.length_dartList idx, fun x ↦ by
    have hcard : (cfg.dartList idx).toFinset.card = Fintype.card (FourTermConfig.ModelDart k) := by
      rw [List.toFinset_card_of_nodup (cfg.nodup_dartList idx), cfg.length_dartList idx]
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; omega
    rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ x⟩

private noncomputable def listEquiv {α : Type*} [DecidableEq α] {k : ℕ} (D : ListDeck α k) :
    Fin (2 * k) ≃ α where
  toFun i := D.list[i.1]'(by rw [D.len]; exact i.isLt)
  invFun x := ⟨D.list.idxOf x, by rw [← D.len]; exact List.idxOf_lt_length_iff.mpr (D.cov x)⟩
  left_inv i := Fin.ext (D.nodup.idxOf_getElem i.1 (by rw [D.len]; exact i.isLt))
  right_inv x := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.cov x))

private noncomputable def chordDiagramOfDeck {α : Type*} [DecidableEq α] {k : ℕ}
    (D : ListDeck α k) (ρ : PerfectMatching α) : ChordDiagram k :=
  ChordDiagram.mk (PerfectMatching.congr (listEquiv D).symm ρ)

private theorem chordDiagramOfDeck_eq_of_eq {α : Type*} [DecidableEq α] {k : ℕ}
    {D₁ D₂ : ListDeck α k} (h : D₁.list = D₂.list) (ρ : PerfectMatching α) :
    chordDiagramOfDeck D₁ ρ = chordDiagramOfDeck D₂ ρ := by
  rcases D₁ with ⟨_, _, _, _⟩; rcases D₂ with ⟨_, _, _, _⟩; dsimp only at h; subst h; rfl

private theorem mk_congr_eq_mk {α : Type*} {k : ℕ}
    (e₁ e₂ : Fin (2 * k) ≃ α) (ρ : PerfectMatching α)
    (hshift : ∃ s : ℕ, ∀ (hk : 0 < k) (i : Fin (2 * k)),
      e₁ ⟨(i.1 + s) % (2 * k), Nat.mod_lt _ (by omega)⟩ = e₂ i) :
    ChordDiagram.mk (PerfectMatching.congr e₁.symm ρ) =
      ChordDiagram.mk (PerfectMatching.congr e₂.symm ρ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · congr 1; exact Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)
  · have : NeZero (2 * k) := ⟨by omega⟩; obtain ⟨s, hs⟩ := hshift
    have hs' : ∀ i : Fin (2 * k), e₁ (i + Fin.ofNat (2 * k) s) = e₂ i := fun i ↦ by
      rw [show i + Fin.ofNat (2 * k) s = ⟨(i.1 + s) % (2 * k), Nat.mod_lt _ (by omega)⟩ from
        Fin.ext (by simp [Fin.val_add])]; exact hs (Nat.pos_of_ne_zero hk) i
    have hdiag : (PerfectMatching.cyclicShift^[s]) (PerfectMatching.congr e₁.symm ρ) =
        PerfectMatching.congr e₂.symm ρ := by
      refine Subtype.ext (Equiv.ext fun i ↦ ?_)
      rw [PerfectMatching.cyclicShift_iterate_val_apply_of_neZero, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, PerfectMatching.congr_val_apply, Equiv.symm_symm, hs' i]
      let j := e₂.symm (ρ.val (e₂ i))
      have hj : e₁.symm (e₂ j) = j + Fin.ofNat (2 * k) s := by rw [← hs' j, Equiv.symm_apply_apply]
      rw [← e₂.apply_symm_apply (ρ.val (e₂ i)), hj, add_sub_cancel_right]
      exact (e₂.symm_apply_apply j).symm
    rw [← hdiag]
    exact ChordDiagram.sound ((PerfectMatching.mem_cyclicShiftOrbit_iff _ _).mpr ⟨s, rfl⟩)

private theorem chordDiagramOfDeck_append_comm {α : Type*} [DecidableEq α] {k : ℕ}
    (L₁ L₂ : List α) (D₁₂ D₂₁ : ListDeck α k)
    (h12 : D₁₂.list = L₁ ++ L₂) (h21 : D₂₁.list = L₂ ++ L₁) (ρ : PerfectMatching α) :
    chordDiagramOfDeck D₁₂ ρ = chordDiagramOfDeck D₂₁ ρ := by
  refine mk_congr_eq_mk (listEquiv D₁₂) (listEquiv D₂₁) ρ ⟨L₁.length, fun hk i ↦ ?_⟩
  have hsum : L₁.length + L₂.length = 2 * k := by
    have h := D₁₂.len; rw [h12, List.length_append] at h; exact h
  simp only [listEquiv, Equiv.coe_fn_mk]; apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h12, h21]
  by_cases hlt : i.1 < L₂.length
  · rw [Nat.mod_eq_of_lt (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left hlt, Nat.add_sub_cancel]
  · rw [show (i.1 + L₁.length) % (2 * k) = i.1 - L₂.length by
      rw [show i.1 + L₁.length = 2 * k + (i.1 - L₂.length) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)],
      List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]

private def sumMatching {α β : Type*} (ρ₁ : PerfectMatching α) (ρ₂ : PerfectMatching β) :
    PerfectMatching (α ⊕ β) :=
  PerfectMatching.mk (Equiv.sumCongr ρ₁.val ρ₂.val)
    (fun x ↦ by rcases x with a | b <;> simp)
    (fun x ↦ by rcases x with a | b <;> simp [ρ₁.apply_ne, ρ₂.apply_ne])

@[simp] private theorem sumMatching_val_inl {α β : Type*} (ρ₁ : PerfectMatching α)
    (ρ₂ : PerfectMatching β) (a : α) :
    (sumMatching ρ₁ ρ₂).val (Sum.inl a) = Sum.inl (ρ₁.val a) := by
  simp [sumMatching, PerfectMatching.val_mk]

@[simp] private theorem sumMatching_val_inr {α β : Type*} (ρ₁ : PerfectMatching α)
    (ρ₂ : PerfectMatching β) (b : β) :
    (sumMatching ρ₁ ρ₂).val (Sum.inr b) = Sum.inr (ρ₂.val b) := by
  simp [sumMatching, PerfectMatching.val_mk]

private theorem mk_connectedSum_eq_sumDeck {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m n : ℕ} (D₁ : ListDeck α m) (D₂ : ListDeck β n)
    (ρ₁ : PerfectMatching α) (ρ₂ : PerfectMatching β) :
    ChordDiagram.mk ((PerfectMatching.congr (listEquiv D₁).symm ρ₁).connectedSum
        (PerfectMatching.congr (listEquiv D₂).symm ρ₂)) =
      chordDiagramOfDeck (D₁.sum D₂) (sumMatching ρ₁ ρ₂) := by
  congr 1; refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  let D := D₁.sum D₂; let e := listEquiv D; let e₁ := listEquiv D₁; let e₂ := listEquiv D₂
  have he_inl : ∀ k (hk : k < 2 * m), e ⟨k, by omega⟩ = Sum.inl (e₁ ⟨k, hk⟩) := fun k hk ↦ by
    change (D₁.list.map Sum.inl ++ D₂.list.map Sum.inr)[k]'(by simp [D₁.len, D₂.len]; omega) = _
    rw [List.getElem_append_left (by simp only [List.length_map, D₁.len]; exact hk),
      List.getElem_map]; rfl
  have he_inr : ∀ k (hk1 : 2 * m ≤ k) (hk2 : k < 2 * (m + n)),
      e ⟨k, hk2⟩ = Sum.inr (e₂ ⟨k - 2 * m, by omega⟩) := fun k hk1 hk2 ↦ by
    change (D₁.list.map Sum.inl ++ D₂.list.map Sum.inr)[k]'(by simp [D₁.len, D₂.len]; omega) = _
    rw [List.getElem_append_right (by simp only [List.length_map, D₁.len]; exact hk1),
      List.getElem_map]
    simp only [List.length_map, D₁.len]; rfl
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]; apply Fin.ext
  by_cases hi : i.1 < 2 * m
  · let j := e₁.symm (ρ₁.val (e₁ ⟨i.1, hi⟩))
    have hs : e.symm (Sum.inl (ρ₁.val (e₁ ⟨i.1, hi⟩))) =
        ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩ := by
      rw [Equiv.symm_apply_eq, he_inl j.1 j.isLt]; exact congrArg Sum.inl (by simp [j])
    rw [PerfectMatching.connectedSum_val_lt _ _ i hi, PerfectMatching.congr_val_apply,
      Equiv.symm_symm, he_inl i.1 hi, sumMatching_val_inl]
    exact (congrArg Fin.val hs).symm
  · let j := e₂.symm (ρ₂.val (e₂ ⟨i.1 - 2 * m, by omega⟩))
    have hs : e.symm (Sum.inr (ρ₂.val (e₂ ⟨i.1 - 2 * m, by omega⟩))) =
        ⟨2 * m + j.1, by have := j.isLt; omega⟩ := by
      rw [Equiv.symm_apply_eq, he_inr _ (by omega) _]
      simp only [Nat.add_sub_cancel_left]; exact congrArg Sum.inr (by simp [j])
    rw [PerfectMatching.connectedSum_val_ge _ _ i (by omega), PerfectMatching.congr_val_apply,
      Equiv.symm_symm, he_inr i.1 (by omega) i.isLt, sumMatching_val_inr]
    exact (congrArg Fin.val hs).symm

private theorem congr_listEquiv_finRange {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    PerfectMatching.congr (listEquiv (ListDeck.finRange k)).symm p = p := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_); rw [PerfectMatching.congr_val_apply, Equiv.symm_symm]
  have heq : ∀ j : Fin (2 * k), listEquiv (ListDeck.finRange k) j = j :=
    fun j ↦ by simp [listEquiv, ListDeck.finRange]
  rw [heq i, Equiv.symm_apply_eq]; exact (heq (p.val i)).symm

private theorem congr_listEquiv_shiftFinRange {a : ℕ} [NeZero (2 * a)]
    (p : PerfectMatching (Fin (2 * a))) :
    PerfectMatching.congr (listEquiv (ListDeck.shiftFinRange a)).symm p = p.cyclicShift := by
  let e := listEquiv (ListDeck.shiftFinRange a); refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  have he : ∀ j : Fin (2 * a), e j = j + 1 := fun j ↦ by simp [e, listEquiv, ListDeck.shiftFinRange]
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm, he i,
    PerfectMatching.cyclicShift_val_apply_of_neZero, Equiv.symm_apply_eq, he]
  exact (sub_add_cancel (p.val (i + 1)) 1).symm

private def matchingOfList {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (ρ : PerfectMatching α) (hclosed : ∀ z ∈ L, ρ.val z ∈ L) : PerfectMatching (Fin L.length) :=
  PerfectMatching.ofInvolutive
    (f := fun u ↦
      ⟨L.idxOf (ρ.val L[u.1]), List.idxOf_lt_length_iff.mpr (hclosed _ (List.getElem_mem _))⟩)
    (fun u ↦ Fin.ext (by
      dsimp only
      rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hclosed _ (List.getElem_mem _))),
        ρ.apply_apply, hL.idxOf_getElem]))
    (fun u heq ↦ by
      have hget := congrArg (fun idx ↦ L[idx]?) (congrArg Fin.val heq)
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr (hclosed _ (List.getElem_mem _))),
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hclosed _ (List.getElem_mem _))),
        List.getElem?_eq_getElem u.isLt] at hget
      exact ρ.apply_ne _ (Option.some.inj hget))

private theorem matchingOfList_getElem {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (ρ : PerfectMatching α) (hclosed : ∀ z ∈ L, ρ.val z ∈ L) (u : Fin L.length) :
    L[((matchingOfList L hL ρ hclosed).val u).1] = ρ.val L[u.1] :=
  (congrArg (fun idx : Fin L.length ↦ L[idx.1])
      (PerfectMatching.ofInvolutive_apply _ _ u)).trans
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hclosed _ (List.getElem_mem _))))

private theorem take_succ_eq {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

private def dartSeg {k : ℕ} {γ : Type*} (f : FourTermConfig.ModelDart k → γ)
    (off len : ℕ) (h : off + len ≤ 2 * k) : List γ :=
  (List.finRange len).map fun i ↦ f (some (Sum.inr ⟨off + i.1, by omega⟩))

private theorem dartList_map_split {k : ℕ} (cfg : FourTermConfig k) {γ : Type*}
    (f : FourTermConfig.ModelDart k → γ) :
    let A := dartSeg f 0 cfg.a (by have := cfg.sum_eq; omega)
    let B := dartSeg f cfg.a cfg.b (by have := cfg.sum_eq; omega)
    let C := dartSeg f (cfg.a + cfg.b) cfg.c (by have := cfg.sum_eq; omega)
    ((cfg.dartList 0).map f =
      [f (some (Sum.inl 0))] ++ A ++ [f none, f (some (Sum.inl 1))] ++ B ++
        [f (some (Sum.inl 2))] ++ C) ∧
    ((cfg.dartList 1).map f =
      [f (some (Sum.inl 0))] ++ A ++ [f (some (Sum.inl 1)), f none] ++ B ++
        [f (some (Sum.inl 2))] ++ C) ∧
    ((cfg.dartList 2).map f =
      [f (some (Sum.inl 0))] ++ A ++ [f (some (Sum.inl 1))] ++ B ++
        [f none, f (some (Sum.inl 2))] ++ C) ∧
    ((cfg.dartList 3).map f =
      [f (some (Sum.inl 0))] ++ A ++ [f (some (Sum.inl 1))] ++ B ++
        [f (some (Sum.inl 2)), f none] ++ C) := by
  let sA : List (FourTermConfig.ModelDart k) :=
    (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)
  let sB : List (FourTermConfig.ModelDart k) :=
    (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
  let sC : List (FourTermConfig.ModelDart k) :=
    (List.finRange cfg.c).map fun i ↦
      some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)
  have hmid (idx : Fin 4) : cfg.dartList idx = [some (Sum.inl 0)] ++ sA ++ (match idx with
      | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ sB ++ [some (Sum.inl 2)]
      | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ sB ++ [some (Sum.inl 2)]
      | ⟨2, _⟩ => [some (Sum.inl 1)] ++ sB ++ [none, some (Sum.inl 2)]
      | ⟨3, _⟩ => [some (Sum.inl 1)] ++ sB ++ [some (Sum.inl 2), none]) ++ sC := by
    fin_cases idx <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hmid, sA, sB, sC, dartSeg, List.append_assoc, Function.comp_def]

private theorem isFourTermTuple_of_decks {α : Type*} [DecidableEq α] {k : ℕ}
    (r x p q : α) (A B C : List α) (ρ : PerfectMatching α) (D₀ D₁ D₂ D₃ : ListDeck α k)
    (h0 : D₀.list = [r] ++ A ++ [x, p] ++ B ++ [q] ++ C)
    (h1 : D₁.list = [r] ++ A ++ [p, x] ++ B ++ [q] ++ C)
    (h2 : D₂.list = [r] ++ A ++ [p] ++ B ++ [x, q] ++ C)
    (h3 : D₃.list = [r] ++ A ++ [p] ++ B ++ [q, x] ++ C)
    (hxr : ρ.val x = r) (hpq : ρ.val p = q) :
    IsFourTermTuple (chordDiagramOfDeck D₀ ρ) (chordDiagramOfDeck D₁ ρ)
      (chordDiagramOfDeck D₂ ρ) (chordDiagramOfDeck D₃ ρ) := by
  have hk4 : 2 ≤ k := by
    have h := D₀.len; rw [h0] at h
    simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  let S : List α := A ++ B ++ C
  have hSlen : S.length = 2 * n := by
    have h := D₀.len; rw [h0] at h
    simp only [S, List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
  have hperm0 : ([r] ++ A ++ [x, p] ++ B ++ [q] ++ C).Perm ([r, x, p, q] ++ S) := by
    simp only [S, List.append_assoc, List.cons_append, List.nil_append]
    refine List.Perm.cons r (List.perm_middle.trans (List.Perm.cons x
      (List.perm_middle.trans (List.Perm.cons p ?_))))
    simpa [List.append_assoc] using (List.perm_middle (a := q) (l₁ := A ++ B) (l₂ := C))
  rcases List.nodup_append.mp (hperm0.nodup_iff.mp (h0 ▸ D₀.nodup)) with ⟨_, hSnd, hdisj⟩
  have hrx : ρ.val r = x := by rw [← hxr, ρ.apply_apply]
  have hqp : ρ.val q = p := by rw [← hpq, ρ.apply_apply]
  have hS_closed : ∀ z ∈ S, ρ.val z ∈ S := fun z hz ↦ by
    rcases List.mem_append.mp (hperm0.mem_iff.mp (h0 ▸ D₀.cov (ρ.val z))) with hz4 | hzS
    · exfalso; refine hdisj (ρ.val (ρ.val z)) ?_ z hz (ρ.apply_apply z)
      rcases (by simpa using hz4 : ρ.val z = r ∨ ρ.val z = x ∨ ρ.val z = p ∨ ρ.val z = q) with
        h' | h' | h' | h' <;> simp [h', hrx, hxr, hpq, hqp]
    · exact hzS
  let σ : PerfectMatching (Fin (2 * n)) :=
    PerfectMatching.congr (finCongr hSlen) (matchingOfList S hSnd ρ hS_closed)
  let cfg : FourTermConfig n :=
    ⟨A.length, B.length, C.length, by simp only [S, List.length_append] at hSlen; omega, σ⟩
  let φ : FourTermConfig.ModelDart n → α
    | none => x | some (Sum.inl ⟨0, _⟩) => r | some (Sum.inl ⟨1, _⟩) => p
    | some (Sum.inl ⟨2, _⟩) => q | some (Sum.inr u) => S[u.1]'(by rw [hSlen]; exact u.isLt)
  have hSget : ∀ {a b : ℕ} {ha : a < S.length} {hb : b < S.length},
      a = b → S[a]'ha = S[b]'hb := by rintro a _ ha hb rfl; rfl
  have hφ_match : ∀ d, φ ((FourTermConfig.modelMatching σ).val d) = ρ.val (φ d) := fun d ↦ by
    rcases d with _ | (i | u)
    · simp [φ, hxr]
    · fin_cases i <;> simp [φ, hrx, hpq, hqp]
    · rw [FourTermConfig.modelMatching_inr]; dsimp only [φ, σ]; rw [PerfectMatching.congr_val_apply]
      have hm := matchingOfList_getElem S hSnd ρ hS_closed ((finCongr hSlen).symm u)
      exact (hSget (by simp [finCongr_apply])).trans
        (hm.trans (congrArg ρ.val (hSget (by simp [finCongr_symm, finCongr_apply]))))
  have hsegEq : ∀ (off len : ℕ) (h : off + len ≤ 2 * n) (L : List α) (hlen : L.length = len)
      (hget : ∀ i, i < len → (A ++ B ++ C)[off + i]? = L[i]?), dartSeg φ off len h = L :=
    fun off len h L hlen hget ↦ List.ext_getElem (by simp [dartSeg, hlen]) fun i hi _ ↦
      Option.some.inj <| by
        simp only [dartSeg, List.getElem_map, List.getElem_finRange, Fin.val_cast, φ, S]
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
        exact hget i (by simpa [dartSeg] using hi)
  have hsegA := hsegEq 0 cfg.a (by have := cfg.sum_eq; omega) A rfl fun i hi ↦ by
    rw [zero_add, List.append_assoc, List.getElem?_append_left (by simpa [cfg] using hi)]
  have hsegB := hsegEq cfg.a cfg.b (by have := cfg.sum_eq; omega) B rfl fun i hi ↦ by
    rw [List.append_assoc, List.getElem?_append_right (by simp [cfg]),
      List.getElem?_append_left (by simp [cfg]; omega)]; simp [cfg]
  have hsegC := hsegEq (cfg.a + cfg.b) cfg.c (by have := cfg.sum_eq; omega) C rfl fun i hi ↦ by
    rw [List.append_assoc, List.getElem?_append_right (by simp [cfg]; omega),
      List.getElem?_append_right (by simp [cfg]; omega)]; simp [cfg, Nat.add_assoc]
  have hdiag : ∀ (idx : Fin 4) (D : ListDeck α (n + 2)),
      (cfg.dartList idx).map φ = D.list → chordDiagramOfDeck D ρ = cfg.chordDiagram idx := by
    intro idx D hmap; symm; rw [FourTermConfig.chordDiagram_def, chordDiagramOfDeck]; congr 1
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    let j := (cfg.diagram idx).val i; let j' := (PerfectMatching.congr (listEquiv D).symm ρ).val i
    have hget : ∀ u : Fin (2 * (n + 2)),
        φ (cfg.dartEquiv idx u) = D.list[u.1]'(by rw [D.len]; exact u.isLt) := fun u ↦ by
      have hm : ((cfg.dartList idx).map φ)[u.1]'(by simp [cfg.length_dartList]) =
          D.list[u.1]'(by rw [D.len]; exact u.isLt) := by simp [hmap]
      rw [← hm, List.getElem_map, cfg.dartEquiv_apply]
    have hLij : D.list[j.1]'(by rw [D.len]; exact j.isLt) =
        ρ.val (D.list[i.1]'(by rw [D.len]; exact i.isLt)) := by
      have hφ_eq := congrArg φ ((cfg.diagram_val_eq_iff idx i j).mp rfl)
      rw [hφ_match, hget i, hget j] at hφ_eq; exact hφ_eq.symm
    have hLij' : D.list[j'.1]'(by rw [D.len]; exact j'.isLt) =
        ρ.val (D.list[i.1]'(by rw [D.len]; exact i.isLt)) := by
      change listEquiv D j' = _; simp [j', PerfectMatching.congr_val_apply, listEquiv]
    exact Fin.ext ((D.nodup.getElem_inj_iff).mp (hLij.trans hLij'.symm))
  obtain ⟨h0', h1', h2', h3'⟩ := dartList_map_split cfg φ
  refine ⟨n, rfl, cfg, hdiag 0 D₀ (by rw [h0', hsegA, hsegB, hsegC, h0]),
    hdiag 1 D₁ (by rw [h1', hsegA, hsegB, hsegC, h1]),
    hdiag 2 D₂ (by rw [h2', hsegA, hsegB, hsegC, h2]),
    hdiag 3 D₃ (by rw [h3', hsegA, hsegB, hsegC, h3])⟩

private theorem vassiliev_of_block_slide {α : Type*} [DecidableEq α] {k : ℕ}
    {R : Type*} [CommRing R] (r x : α) (P₁ P₂ Q : List α) (D₀ D₁ : ListDeck α k)
    (h0 : D₀.list = [r] ++ P₂ ++ [x] ++ Q ++ P₁)
    (h1 : D₁.list = [r] ++ P₂ ++ Q ++ [x] ++ P₁)
    (ρ : PerfectMatching α) (hxr : ρ.val x = r) (hQ : ∀ z ∈ Q, ρ.val z ∈ Q) :
    VassilievModule.of k R (chordDiagramOfDeck D₀ ρ) =
      VassilievModule.of k R (chordDiagramOfDeck D₁ ρ) := by
  let ins (m : ℕ) : List α := [r] ++ P₂ ++ Q.take m ++ [x] ++ Q.drop m ++ P₁
  have hperm : ∀ m, (ins m).Perm D₀.list := fun m ↦ by
    rw [h0]; simp only [ins, List.append_assoc]
    refine List.Perm.cons r (List.Perm.append_left P₂ ?_)
    simpa [← List.append_assoc, List.take_append_drop] using
      List.perm_middle (a := x) (l₁ := Q.take m) (l₂ := Q.drop m ++ P₁)
  let deck (m : ℕ) : ListDeck α k := D₀.ofPerm (ins m) (hperm m)
  let f (m : ℕ) : VassilievModule k R := VassilievModule.of k R (chordDiagramOfDeck (deck m) ρ)
  have hQnd : Q.Nodup := (List.nodup_append.mp ((List.nodup_append.mp (h0 ▸ D₀.nodup)).1)).2.1
  let qMatch : PerfectMatching (Fin Q.length) := matchingOfList Q hQnd ρ hQ
  have hpair : ∀ j : Fin Q.length, j < qMatch.val j →
      (f j.1 - f (j.1 + 1)) + (f (qMatch.val j).1 - f ((qMatch.val j).1 + 1)) = 0 := by
    intro j hlt
    let j' := qMatch.val j; let p := Q[j.1]; let q := Q[j'.1]
    let A := P₂ ++ Q.take j.1; let B := (Q.drop (j.1 + 1)).take (j'.1 - j.1 - 1)
    let C := Q.drop (j'.1 + 1) ++ P₁
    have hjlt : j.1 < j'.1 := hlt
    have hsub : j'.1 - j.1 - 1 < (Q.drop (j.1 + 1)).length := by rw [List.length_drop]; omega
    have hdrop_j1 : Q.drop (j.1 + 1) = B ++ [q] ++ Q.drop (j'.1 + 1) := by
      have hq' : (Q.drop (j.1 + 1))[j'.1 - j.1 - 1] = q := by rw [List.getElem_drop]; congr 1; omega
      have hdrop : (Q.drop (j.1 + 1)).drop (j'.1 - j.1 - 1 + 1) = Q.drop (j'.1 + 1) := by
        rw [List.drop_drop]; congr 1; omega
      have hc := (List.cons_getElem_drop_succ (h := hsub)).symm; rw [hq', hdrop] at hc
      conv_lhs => rw [← List.take_append_drop (j'.1 - j.1 - 1) (Q.drop (j.1 + 1)), hc]
      simp [B, List.append_assoc]
    have hdrop_j : Q.drop j.1 = [p] ++ B ++ [q] ++ Q.drop (j'.1 + 1) := by
      rw [← List.cons_getElem_drop_succ (h := j.isLt), hdrop_j1]; rfl
    have htake_j' : Q.take j'.1 = Q.take j.1 ++ [p] ++ B := by
      have hQsplit : Q = (Q.take j.1 ++ [p] ++ B) ++ ([q] ++ Q.drop (j'.1 + 1)) := by
        conv_lhs => rw [← List.take_append_drop j.1 Q, hdrop_j]
        simp only [List.append_assoc]
      have hlen : (Q.take j.1 ++ [p] ++ B).length = j'.1 := by
        simp [B, List.length_take, List.length_drop]; omega
      exact (congrArg (List.take j'.1) hQsplit).trans (by rw [← hlen, List.take_left])
    have hdrop_j' : Q.drop j'.1 = [q] ++ Q.drop (j'.1 + 1) :=
      (List.cons_getElem_drop_succ (h := j'.isLt)).symm
    have hrel := VassilievModule.fourTerm (R := R) (isFourTermTuple_of_decks r x p q A B C ρ
      (deck j.1) (deck (j.1 + 1)) (deck j'.1) (deck (j'.1 + 1))
      (by dsimp only [deck, ListDeck.ofPerm, ins, A, C]; rw [hdrop_j]; simp [List.append_assoc])
      (by dsimp only [deck, ListDeck.ofPerm, ins, A, C]; rw [take_succ_eq Q j.isLt, hdrop_j1]
          simp only [p, List.append_assoc, List.cons_append, List.nil_append])
      (by dsimp only [deck, ListDeck.ofPerm, ins, A, C]
          rw [htake_j', hdrop_j']; simp [List.append_assoc])
      (by dsimp only [deck, ListDeck.ofPerm, ins, A, C]; rw [take_succ_eq Q j'.isLt, htake_j']
          simp only [q, List.append_assoc, List.cons_append, List.nil_append])
      hxr (matchingOfList_getElem Q hQnd ρ hQ j).symm)
    dsimp only [f]; rw [← add_sub_assoc]; exact hrel
  have hsum_zero : ∑ j : Fin Q.length, (f j.1 - f (j.1 + 1)) = 0 := by
    let S_lt := Finset.univ.filter (fun j : Fin Q.length ↦ j < qMatch.val j)
    let S_gt := Finset.univ.filter (fun j : Fin Q.length ↦ qMatch.val j < j)
    have hgt : ∑ j ∈ S_gt, (f j.1 - f (j.1 + 1)) =
        ∑ j ∈ S_lt, (f (qMatch.val j).1 - f ((qMatch.val j).1 + 1)) := by
      symm; refine Finset.sum_bij (fun j _ ↦ qMatch.val j) (fun _ hj ↦ by simp_all [S_lt, S_gt])
        (fun _ _ _ _ h ↦ qMatch.val.injective h)
        (fun b hb ↦ ⟨qMatch.val b, by simp_all [S_lt, S_gt], qMatch.apply_apply b⟩) (fun _ _ ↦ rfl)
    rw [show (Finset.univ : Finset (Fin Q.length)) = S_lt ∪ S_gt by
        ext j; simp [S_lt, S_gt, lt_or_gt_of_ne (qMatch.apply_ne j).symm],
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ lt_asymm h1' h2'),
      hgt, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j hj ↦ hpair j (Finset.mem_filter.mp hj).2
  have h0' := chordDiagramOfDeck_eq_of_eq (D₁ := deck 0) (D₂ := D₀)
    (by dsimp [deck, ListDeck.ofPerm, ins]; rw [h0]; simp) ρ
  have h1' := chordDiagramOfDeck_eq_of_eq (D₁ := deck Q.length) (D₂ := D₁)
    (by dsimp [deck, ListDeck.ofPerm, ins]; rw [h1]; simp) ρ
  have h01 : f 0 = f Q.length := sub_eq_zero.mp (by
    rw [← Finset.sum_range_sub' f Q.length, ← Fin.sum_univ_eq_sum_range]; exact hsum_zero)
  simpa [f, h0', h1'] using h01

private theorem vassiliev_of_head_rotate {α : Type*} [DecidableEq α] {k : ℕ}
    {R : Type*} [CommRing R] (r x : α) (Prest Q : List α) (D₀ D₁ : ListDeck α k)
    (h0 : D₀.list = Prest ++ [x] ++ Q) (h1 : D₁.list = [x] ++ Prest ++ Q)
    (ρ : PerfectMatching α) (hxr : ρ.val x = r) (hr : r ∈ Prest) (hQ : ∀ z ∈ Q, ρ.val z ∈ Q) :
    VassilievModule.of k R (chordDiagramOfDeck D₀ ρ) =
      VassilievModule.of k R (chordDiagramOfDeck D₁ ρ) := by
  obtain ⟨P₁, P₂, hPrest⟩ := List.append_of_mem hr
  have hD0 : D₀.list = P₁ ++ ([r] ++ P₂ ++ [x] ++ Q) := by
    rw [h0, hPrest]; simp [List.append_assoc]
  have hD1 : D₁.list = ([x] ++ P₁) ++ ([r] ++ P₂ ++ Q) := by
    rw [h1, hPrest]; simp [List.append_assoc]
  let Da := D₀.ofPerm ([r] ++ P₂ ++ [x] ++ Q ++ P₁) (by
    rw [hD0, show [r] ++ P₂ ++ [x] ++ Q ++ P₁ = ([r] ++ P₂ ++ [x] ++ Q) ++ P₁ by
      simp only [List.append_assoc]]; exact List.perm_append_comm)
  let Db := D₁.ofPerm ([r] ++ P₂ ++ Q ++ [x] ++ P₁) (by
    rw [hD1, show [r] ++ P₂ ++ Q ++ [x] ++ P₁ = ([r] ++ P₂ ++ Q) ++ ([x] ++ P₁) by
      simp only [List.append_assoc]]; exact List.perm_append_comm)
  rw [chordDiagramOfDeck_append_comm P₁ ([r] ++ P₂ ++ [x] ++ Q) D₀ Da hD0 rfl ρ,
    chordDiagramOfDeck_append_comm ([x] ++ P₁) ([r] ++ P₂ ++ Q) D₁ Db hD1
      (by simp [Db, ListDeck.ofPerm, List.append_assoc]) ρ]
  exact vassiliev_of_block_slide r x P₁ P₂ Q Da Db rfl rfl ρ hxr hQ

private theorem list_finRange_shift_split {n : ℕ} [NeZero n] :
    (List.finRange n).map (· + 1) = (List.finRange n).tail ++ [(0 : Fin n)] := by
  have hn : 0 < n := NeZero.pos n
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange]
  by_cases hlt : i + 1 < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_finRange]
    exact Fin.ext (by
      change (i + (1 : Fin n).1) % n = i + 1
      rw [show (1 : Fin n).1 = 1 % n from rfl, Nat.add_mod_mod, Nat.mod_eq_of_lt hlt])
  · have hi' : i = n - 1 := by simp at hi; omega
    have hR : ((List.finRange n).tail ++ [(0 : Fin n)])[i]'(by simp at hi ⊢; omega) = 0 := by
      rw [List.getElem_append_right (by simp; omega)]; simp [hi']
    rw [hR]; exact Fin.ext (by
      change (i + (1 : Fin n).1) % n = 0
      rw [show (1 : Fin n).1 = 1 % n from rfl, Nat.add_mod_mod, hi', Nat.sub_add_cancel hn,
        Nat.mod_self])

private theorem list_finRange_head_split {n : ℕ} (hn : 0 < n) :
    List.finRange n = ⟨0, hn⟩ :: (List.finRange n).tail := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  cases i with | zero => simp | succ _ => simp [List.getElem_tail]

private theorem mem_finRange_tail {n : ℕ} (hn : 0 < n) {a : Fin n} (ha : a ≠ ⟨0, hn⟩) :
    a ∈ (List.finRange n).tail := by
  have h := List.mem_finRange a; rw [list_finRange_head_split hn, List.mem_cons] at h
  exact h.resolve_left ha

/-- Cyclic shift of the first factor leaves the connected-sum product invariant modulo `(4T)`. -/
theorem vassiliev_of_connectedSum_cyclicShift_left {m n : ℕ} {R : Type*} [CommRing R]
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p.cyclicShift.connectedSum q)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show p.cyclicShift = p from Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)]
  · have : NeZero (2 * m) := ⟨by omega⟩; have hm0 : 0 < 2 * m := by omega
    let x : Fin (2 * m) ⊕ Fin (2 * n) := Sum.inl ⟨0, hm0⟩
    let Prest : List (Fin (2 * m) ⊕ Fin (2 * n)) := ((List.finRange (2 * m)).tail).map Sum.inl
    let Q : List (Fin (2 * m) ⊕ Fin (2 * n)) := (List.finRange (2 * n)).map Sum.inr
    let Dshift := (ListDeck.shiftFinRange m).sum (ListDeck.finRange n)
    let Dfin := (ListDeck.finRange m).sum (ListDeck.finRange n)
    have hL := mk_connectedSum_eq_sumDeck (ListDeck.shiftFinRange m) (ListDeck.finRange n) p q
    have hR := mk_connectedSum_eq_sumDeck (ListDeck.finRange m) (ListDeck.finRange n) p q
    rw [congr_listEquiv_shiftFinRange, congr_listEquiv_finRange] at hL
    rw [congr_listEquiv_finRange, congr_listEquiv_finRange] at hR
    rw [hL, hR]
    exact vassiliev_of_head_rotate (Sum.inl (p.val ⟨0, hm0⟩)) x Prest Q Dshift Dfin
      (by dsimp [Dshift, ListDeck.sum, ListDeck.shiftFinRange, ListDeck.finRange]
          rw [list_finRange_shift_split, List.map_append]; simp [Prest, x, Q])
      (by dsimp [Dfin, ListDeck.sum, ListDeck.finRange]
          rw [list_finRange_head_split hm0]; simp [Prest, x, Q])
      (sumMatching p q) (sumMatching_val_inl _ _ _)
      (List.mem_map.mpr ⟨_, mem_finRange_tail hm0 (p.apply_ne ⟨0, hm0⟩), rfl⟩) (fun z hz ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
        exact List.mem_map.mpr ⟨q.val b, List.mem_finRange _, (sumMatching_val_inr p q b).symm⟩)

/-- Cyclic shift of the second factor leaves the connected-sum product invariant modulo `(4T)`. -/
theorem vassiliev_of_connectedSum_cyclicShift_right {m n : ℕ} {R : Type*} [CommRing R]
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q.cyclicShift)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show q.cyclicShift = q from Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)]
  · have : NeZero (2 * n) := ⟨by omega⟩; have hn0 : 0 < 2 * n := by omega
    let y : Fin (2 * m) ⊕ Fin (2 * n) := Sum.inr ⟨0, hn0⟩
    let P : List (Fin (2 * m) ⊕ Fin (2 * n)) := (List.finRange (2 * m)).map Sum.inl
    let Qrest : List (Fin (2 * m) ⊕ Fin (2 * n)) := ((List.finRange (2 * n)).tail).map Sum.inr
    let Dshift := (ListDeck.finRange m).sum (ListDeck.shiftFinRange n)
    let Dfin := (ListDeck.finRange m).sum (ListDeck.finRange n)
    have hDs : Dshift.list = P ++ (Qrest ++ [y]) := by
      simp [Dshift, ListDeck.sum, ListDeck.finRange, ListDeck.shiftFinRange,
        list_finRange_shift_split, P, Qrest, y]
    have hDf : Dfin.list = P ++ ([y] ++ Qrest) := by
      dsimp [Dfin, ListDeck.sum, ListDeck.finRange]
      rw [list_finRange_head_split hn0]; simp [P, Qrest, y]
    let Ds' := Dshift.ofPerm (Qrest ++ [y] ++ P) (by rw [hDs]; exact List.perm_append_comm)
    let Df' := Dfin.ofPerm ([y] ++ Qrest ++ P) (by rw [hDf]; exact List.perm_append_comm)
    have hL := mk_connectedSum_eq_sumDeck (ListDeck.finRange m) (ListDeck.shiftFinRange n) p q
    have hR := mk_connectedSum_eq_sumDeck (ListDeck.finRange m) (ListDeck.finRange n) p q
    rw [congr_listEquiv_finRange, congr_listEquiv_shiftFinRange] at hL
    rw [congr_listEquiv_finRange, congr_listEquiv_finRange] at hR
    rw [hL, chordDiagramOfDeck_append_comm P (Qrest ++ [y]) Dshift Ds' hDs rfl _,
      hR, chordDiagramOfDeck_append_comm P ([y] ++ Qrest) Dfin Df' hDf rfl _]
    exact vassiliev_of_head_rotate (Sum.inr (q.val ⟨0, hn0⟩)) y Qrest P Ds' Df' rfl rfl
      (sumMatching p q) (sumMatching_val_inr _ _ _)
      (List.mem_map.mpr ⟨_, mem_finRange_tail hn0 (q.apply_ne ⟨0, hn0⟩), rfl⟩) (fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
        exact List.mem_map.mpr ⟨p.val a, List.mem_finRange _, (sumMatching_val_inl p q a).symm⟩)

private theorem vassiliev_of_connectedSum_cyclicShift_iterate_left {m n : ℕ} {R : Type*}
    [CommRing R] (s : ℕ) (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    VassilievModule.of (m + n) R
        (ChordDiagram.mk (((PerfectMatching.cyclicShift^[s]) p).connectedSum q)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  induction s with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply', vassiliev_of_connectedSum_cyclicShift_left, ih]

private theorem vassiliev_of_connectedSum_cyclicShift_iterate_right {m n : ℕ} {R : Type*}
    [CommRing R] (s : ℕ) (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    VassilievModule.of (m + n) R
        (ChordDiagram.mk (p.connectedSum ((PerfectMatching.cyclicShift^[s]) q))) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  induction s with | zero => rfl | succ _ ih =>
    rw [Function.iterate_succ_apply', vassiliev_of_connectedSum_cyclicShift_right, ih]

private noncomputable def mulChord {m n : ℕ} {R : Type*} [CommRing R]
    (c₁ : ChordDiagram m) (c₂ : ChordDiagram n) : VassilievModule (m + n) R :=
  VassilievModule.of (m + n) R (ChordDiagram.mk
    ((Classical.choose (ChordDiagram.mk_surjective m c₁)).connectedSum
      (Classical.choose (ChordDiagram.mk_surjective n c₂))))

private theorem mulChord_mk {m n : ℕ} {R : Type*} [CommRing R]
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    mulChord (R := R) (ChordDiagram.mk p) (ChordDiagram.mk q) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  have hp := Classical.choose_spec (ChordDiagram.mk_surjective m (ChordDiagram.mk p))
  have hq := Classical.choose_spec (ChordDiagram.mk_surjective n (ChordDiagram.mk q))
  rw [ChordDiagram.mk_eq_iff, PerfectMatching.cyclicEquiv_iff] at hp hq
  obtain ⟨i, hi⟩ := hp; obtain ⟨j, hj⟩ := hq
  dsimp only [mulChord]
  rw [← vassiliev_of_connectedSum_cyclicShift_iterate_left i, hi,
    ← vassiliev_of_connectedSum_cyclicShift_iterate_right j, hj]

private theorem congr_fourTerm_diagram {k : ℕ} (cfg : FourTermConfig k) (idx : Fin 4) :
    PerfectMatching.congr (listEquiv (ListDeck.fourTerm cfg idx)).symm
        (FourTermConfig.modelMatching cfg.matching) =
      cfg.diagram idx := by
  have he : listEquiv (ListDeck.fourTerm cfg idx) = cfg.dartEquiv idx :=
    Equiv.ext fun i ↦ (cfg.dartEquiv_apply idx i).symm
  rw [FourTermConfig.diagram_def, he]

private theorem isFourTermTuple_of_dartMap {k k' : ℕ} {α : Type*} [DecidableEq α]
    (cfg : FourTermConfig k) (f : FourTermConfig.ModelDart k → α) (rest : List α)
    (D : Fin 4 → ListDeck α k') (ρ : PerfectMatching α)
    (hD : ∀ idx : Fin 4, (D idx).list = (cfg.dartList idx).map f ++ rest)
    (hxr : ρ.val (f none) = f (some (Sum.inl 0)))
    (hpq : ρ.val (f (some (Sum.inl 1))) = f (some (Sum.inl 2))) :
    IsFourTermTuple (chordDiagramOfDeck (D 0) ρ) (chordDiagramOfDeck (D 1) ρ)
      (chordDiagramOfDeck (D 2) ρ) (chordDiagramOfDeck (D 3) ρ) := by
  obtain ⟨h0, h1, h2, h3⟩ := dartList_map_split cfg f
  let A := dartSeg f 0 cfg.a (by have := cfg.sum_eq; omega)
  let B := dartSeg f cfg.a cfg.b (by have := cfg.sum_eq; omega)
  let C := dartSeg f (cfg.a + cfg.b) cfg.c (by have := cfg.sum_eq; omega) ++ rest
  exact isFourTermTuple_of_decks (f (some (Sum.inl 0))) (f none) (f (some (Sum.inl 1)))
    (f (some (Sum.inl 2))) A B C ρ (D 0) (D 1) (D 2) (D 3)
    (by rw [hD 0, h0]; simp only [A, B, C, List.append_assoc])
    (by rw [hD 1, h1]; simp only [A, B, C, List.append_assoc])
    (by rw [hD 2, h2]; simp only [A, B, C, List.append_assoc])
    (by rw [hD 3, h3]; simp only [A, B, C, List.append_assoc]) hxr hpq

private theorem mulChord_fourTerm_left {m n : ℕ} {R : Type*} [CommRing R]
    {c₁ c₂ c₃ c₄ : ChordDiagram m} (h4t : IsFourTermTuple c₁ c₂ c₃ c₄) (c : ChordDiagram n) :
    mulChord (R := R) c₁ c - mulChord c₂ c + mulChord c₃ c - mulChord c₄ c = 0 := by
  rcases h4t with ⟨k, rfl, cfg, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n c
  simp only [FourTermConfig.chordDiagram_def, mulChord_mk]
  let D (idx : Fin 4) := (ListDeck.fourTerm cfg idx).sum (ListDeck.finRange n)
  let ρ := sumMatching (FourTermConfig.modelMatching cfg.matching) q
  have hdiag : ∀ idx : Fin 4,
      ChordDiagram.mk ((cfg.diagram idx).connectedSum q) = chordDiagramOfDeck (D idx) ρ := by
    intro idx; rw [← congr_fourTerm_diagram cfg idx, ← congr_listEquiv_finRange q]
    exact mk_connectedSum_eq_sumDeck (ListDeck.fourTerm cfg idx) (ListDeck.finRange n) _ q
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3]
  exact VassilievModule.fourTerm (isFourTermTuple_of_dartMap cfg Sum.inl
    ((List.finRange (2 * n)).map Sum.inr) D ρ (fun _ ↦ rfl)
    (by simp [ρ, FourTermConfig.modelMatching_none])
    (by simp [ρ, FourTermConfig.modelMatching_inl_one]))

private theorem mulChord_fourTerm_right {m n : ℕ} {R : Type*} [CommRing R]
    (c : ChordDiagram m) {c₁ c₂ c₃ c₄ : ChordDiagram n} (h4t : IsFourTermTuple c₁ c₂ c₃ c₄) :
    mulChord (R := R) c c₁ - mulChord c c₂ + mulChord c c₃ - mulChord c c₄ = 0 := by
  rcases h4t with ⟨k, rfl, cfg, rfl, rfl, rfl, rfl⟩
  obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective m c
  simp only [FourTermConfig.chordDiagram_def, mulChord_mk]
  let D (idx : Fin 4) := (ListDeck.finRange m).sum (ListDeck.fourTerm cfg idx)
  let D' (idx : Fin 4) := (D idx).ofPerm
    ((ListDeck.fourTerm cfg idx).list.map Sum.inr ++ (ListDeck.finRange m).list.map Sum.inl)
    List.perm_append_comm
  let ρ := sumMatching p (FourTermConfig.modelMatching cfg.matching)
  have hdiag : ∀ idx : Fin 4,
      ChordDiagram.mk (p.connectedSum (cfg.diagram idx)) = chordDiagramOfDeck (D' idx) ρ := by
    intro idx; rw [← congr_fourTerm_diagram cfg idx, ← congr_listEquiv_finRange p,
      mk_connectedSum_eq_sumDeck (ListDeck.finRange m) (ListDeck.fourTerm cfg idx) p _]
    exact chordDiagramOfDeck_append_comm _ _ (D idx) (D' idx) rfl rfl ρ
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3]
  exact VassilievModule.fourTerm (isFourTermTuple_of_dartMap cfg Sum.inr
    ((List.finRange (2 * m)).map Sum.inl) D' ρ (fun _ ↦ rfl)
    (by simp [ρ, FourTermConfig.modelMatching_none])
    (by simp [ρ, FourTermConfig.modelMatching_inl_one]))

private theorem vassiliev_linearMap_ext {k r : ℕ} {K : Type*} [Field K]
    {φ ψ : VassilievModule k K →ₗ[K] VassilievModule r K}
    (h : ∀ c : ChordDiagram k, φ (VassilievModule.of k K c) = ψ (VassilievModule.of k K c)) :
    φ = ψ := by
  refine LinearMap.ext fun x ↦ Submodule.span_induction (fun _ ⟨c, hc⟩ ↦ hc ▸ h c) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun r _ _ ha ↦ by simp [ha])
    (show x ∈ Submodule.span K (Set.range (VassilievModule.of k K)) by
      rw [span_of_eq_top_of_field]; trivial)

private noncomputable def liftVassiliev {k r : ℕ} {K : Type*} [Field K]
    (f : ChordDiagram k → VassilievModule r K)
    (hf : ∀ {c₁ c₂ c₃ c₄ : ChordDiagram k}, IsFourTermTuple c₁ c₂ c₃ c₄ →
      f c₁ - f c₂ + f c₃ - f c₄ = 0) : VassilievModule k K →ₗ[K] VassilievModule r K :=
  let b := Module.finBasis K (VassilievModule r K)
  ∑ i, (VassilievModule.liftEquiv k K ⟨fun c ↦ b.coord i (f c), fun c₁ c₂ c₃ c₄ h ↦ by
    simpa [map_sub, map_add] using congrArg (b.coord i) (hf h)⟩).smulRight (b i)

private theorem liftVassiliev_of {k r : ℕ} {K : Type*} [Field K]
    (f : ChordDiagram k → VassilievModule r K)
    {hf : ∀ {c₁ c₂ c₃ c₄ : ChordDiagram k}, IsFourTermTuple c₁ c₂ c₃ c₄ →
      f c₁ - f c₂ + f c₃ - f c₄ = 0} (c : ChordDiagram k) :
    liftVassiliev f hf (VassilievModule.of k K c) = f c := by
  simp only [liftVassiliev, LinearMap.sum_apply, LinearMap.smulRight_apply,
    VassilievModule.liftEquiv_of, Module.Basis.coord_apply]
  exact (Module.finBasis K (VassilievModule r K)).sum_repr (f c)

private noncomputable def mulChordRight {m n : ℕ} {K : Type*} [Field K] (c₁ : ChordDiagram m) :
    VassilievModule n K →ₗ[K] VassilievModule (m + n) K :=
  liftVassiliev (mulChord (R := K) c₁) (fun h ↦ mulChord_fourTerm_right c₁ h)

private theorem mulChordRight_of {m n : ℕ} {K : Type*} [Field K]
    (c₁ : ChordDiagram m) (c₂ : ChordDiagram n) :
    mulChordRight c₁ (VassilievModule.of n K c₂) = mulChord (R := K) c₁ c₂ :=
  liftVassiliev_of (hf := fun h ↦ mulChord_fourTerm_right c₁ h) _ c₂

private theorem mulChordRight_fourTerm {m n : ℕ} {K : Type*} [Field K]
    (y : VassilievModule n K) {c₁ c₂ c₃ c₄ : ChordDiagram m}
    (h4t : IsFourTermTuple c₁ c₂ c₃ c₄) :
    mulChordRight c₁ y - mulChordRight c₂ y + mulChordRight c₃ y - mulChordRight c₄ y = 0 := by
  let L : ChordDiagram m → VassilievModule n K →ₗ[K] VassilievModule (m + n) K := mulChordRight
  have hφ : L c₁ - L c₂ + L c₃ - L c₄ = 0 := vassiliev_linearMap_ext fun d ↦ by
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply,
      mulChordRight_of]; exact mulChord_fourTerm_left h4t d
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun hφ y

private noncomputable def vassilievMulRight {m n : ℕ} {K : Type*} [Field K]
    (y : VassilievModule n K) : VassilievModule m K →ₗ[K] VassilievModule (m + n) K :=
  liftVassiliev (fun c₁ ↦ mulChordRight c₁ y) (mulChordRight_fourTerm y)

private theorem vassilievMulRight_of {m n : ℕ} {K : Type*} [Field K]
    (y : VassilievModule n K) (c₁ : ChordDiagram m) :
    vassilievMulRight y (VassilievModule.of m K c₁) = mulChordRight c₁ y :=
  liftVassiliev_of (hf := mulChordRight_fourTerm y) _ c₁

/-- Bilinear connected-sum multiplication on Vassiliev modules `A_m(K) ⊗ A_n(K) → A_{m + n}(K)`
modulo `(4T)` over any field `K`. -/
noncomputable def vassilievMul {m n : ℕ} {K : Type*} [Field K] :
    VassilievModule m K →ₗ[K] VassilievModule n K →ₗ[K] VassilievModule (m + n) K :=
  LinearMap.mk₂ K (fun x y ↦ vassilievMulRight y x)
    (fun x₁ x₂ y ↦ map_add _ x₁ x₂) (fun r x y ↦ map_smul _ r x)
    (fun x y₁ y₂ ↦ DFunLike.congr_fun (vassiliev_linearMap_ext
      (φ := vassilievMulRight (y₁ + y₂)) (ψ := vassilievMulRight y₁ + vassilievMulRight y₂)
      fun c₁ ↦ by simp only [LinearMap.add_apply, vassilievMulRight_of, map_add]) x)
    (fun r x y ↦ DFunLike.congr_fun (vassiliev_linearMap_ext
      (φ := vassilievMulRight (r • y)) (ψ := r • vassilievMulRight y) fun c₁ ↦ by
        simp only [LinearMap.smul_apply, vassilievMulRight_of, map_smul]) x)

/-- Evaluation of `vassilievMul` on chord diagram generators `ChordDiagram.mk p` and
`ChordDiagram.mk q`. -/
@[simp] theorem vassilievMul_of {m n : ℕ} {K : Type*} [Field K]
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    vassilievMul (VassilievModule.of m K (ChordDiagram.mk p))
        (VassilievModule.of n K (ChordDiagram.mk q)) =
      VassilievModule.of (m + n) K (ChordDiagram.mk (p.connectedSum q)) := by
  rw [vassilievMul, LinearMap.mk₂_apply, vassilievMulRight_of, mulChordRight_of, mulChord_mk]

end Papers.arxiv_2307_15211
