module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Merlin Bumpus, Sophie Libkind,
   Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka, "Additive Invariants of Open Petri Nets",
   arXiv:2303.01643, https://arxiv.org/abs/2303.01643, DOI:
   https://doi.org/10.46298/compositionality-7-4. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01643.Decomposition

/-!
# Classification of Additive Invariants of Open Petri Nets

This module proves that every functor `OPetri ⥤ BN` is automatically strong monoidal (an additive
invariant), vanishes on all transitionless open Petri nets, and decomposes uniquely as a locally
finite `ℕ`-linear combination of the arc-signature counting functors `arcCountFunctor m n`.
All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2303_01643.valAdd_delta_eq_zero`, `valAdd_mu_eq_zero`, `valAdd_eta_eq_zero`,
  `valAdd_epsilon_eq_zero`, `valAdd_boundaryEta_eq_zero`, `valAdd_boundaryEpsilon_eq_zero`:
  vanishing of arbitrary functors `OPetri ⥤ BN` on Frobenius generators and boundary nets.
* `Papers.arxiv_2303_01643.opetri_valAdd_whiskerRight`, `opetri_valAdd_whiskerLeft`,
  `opetri_valAdd_tensorHom`, `instMonoidalOfOPetriFunctor`, `all_invariants_are_additive`:
  every functor `OPetri ⥤ BN` is monoidal (an additive invariant).
* `Papers.arxiv_2303_01643.valAdd_eq_zero_of_isTransitionless`, `lemma_transitionless`,
  `map_eq_one_of_isTransitionless`: every functor `OPetri ⥤ BN` vanishes on transitionless open
  Petri nets.
* `Papers.arxiv_2303_01643.arcCountFunctor`, `lemma_Fmn_functorial`, `arcCountFunctor_bodyNetMN`:
  monoidal arc-counting functors `F_{m,n} : OPetri ⥤ BN`.
* `Papers.arxiv_2303_01643.openPetriLinearComb`, `open_petri_main_thm`,
  `open_petri_main_thm_valAdd`, `openPetriLinearComb_coeff_unique`,
  `open_petri_classification_unique`: classification and coefficient uniqueness for additive
  invariants of `OPetri`.
* `Papers.arxiv_2303_01643.open_petri_swapped_indices_counterexample`,
  `not_open_petri_main_thm_swapped_indices`: counterexample refuting the swapped-index typo in
  Theorem 4.6 (`04-invariants.tex:134`).

## Source correspondence

* `arXiv:2303.01643` (`04-invariants.tex` §§4.1–4.2, version
  compiled February 9, 2024):
  - `04-invariants.tex`: `valAdd_eq_zero_of_isTransitionless`,
    `lemma_transitionless`, `map_eq_one_of_isTransitionless`.
  - `04-invariants.tex`: `opetri_valAdd_whiskerRight`,
    `opetri_valAdd_whiskerLeft`, `opetri_valAdd_tensorHom`, `instMonoidalOfOPetriFunctor`,
    `all_invariants_are_additive`.
  - `04-invariants.tex`: `arcCountFunctor`,
    `lemma_Fmn_functorial`, `arcCountFunctor_bodyNetMN`.
  - `04-invariants.tex`: `openPetriLinearComb`,
    `open_petri_main_thm`, `open_petri_main_thm_valAdd`, `openPetriLinearComb_coeff_unique`,
    `open_petri_classification_unique`.

## Formalization Notes

* In `04-invariants.tex:134`,
  the statement accidentally swaps the indices of `F_{m,n}` (saying "`n` input arcs and `m`
  output arcs" instead of "`m` input arcs and `n` output arcs" as in `\label{lemma:Fmn-functorial}`
  and the proof of `\label{thm:open-petri-main-thm}`). Both the counterexample to the literal
  swapped-index formula (`open_petri_swapped_indices_counterexample`,
  `not_open_petri_main_thm_swapped_indices`) and the sharp corrected classification
  (`open_petri_main_thm`) are proved here.
* In `04-invariants.tex:51`, the proof invokes symmetric monoidal
  generation before proving that an arbitrary functor `F : OPetri ⥤ BN` is monoidal. Here we prove
  vanishing on Frobenius generators and boundary nets purely from composition, deduce
  `all_invariants_are_additive`, and then deduce `valAdd_eq_zero_of_isTransitionless` in full
  generality without circularity.
-/

public section

namespace Papers.arxiv_2303_01643

open CategoryTheory Category Limits MonoidalCategory FintypeCat PaperLib PaperLib.FintypeCat
  PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.SingleObjMonoidal

attribute [local simp, local grind =] OpenPetriIso.src_comm OpenPetriIso.tgt_comm
attribute [local simp, local grind =]
  PetriNet.FixedSpeciesIso.src_comm PetriNet.FixedSpeciesIso.tgt_comm
attribute [local simp, local grind =] PetriNet.Iso.src_comm PetriNet.Iso.tgt_comm
/-! ### Part 1: Vanishing on Frobenius Generators and Boundary Nets -/

section BoundaryVanishing

/-- For any functor `F : OPetri ⥤ BN`, the sum of values on `OPetri.delta` and `OPetri.mu` is `0`.
-/
private theorem valAdd_delta_add_mu (F : OPetri ⥤ BN) :
    F.valAdd OPetri.delta + F.valAdd OPetri.mu = 0 := by
  have h := congrArg F.valAdd OPetri.delta_comp_mu
  rw [F.valAdd_comp, F.valAdd_id] at h
  exact h

/-- Any functor `F : OPetri ⥤ BN` vanishes on the Frobenius comultiplication `OPetri.delta`. -/
@[simp, grind =] theorem valAdd_delta_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.delta = 0 := by
  have h := valAdd_delta_add_mu F
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on the Frobenius multiplication `OPetri.mu`. -/
@[simp, grind =] theorem valAdd_mu_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.mu = 0 := by
  have h := valAdd_delta_add_mu F
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on `OPetri.muTensor`. -/
@[simp, grind =] theorem valAdd_muTensor_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.muTensor = 0 := by
  rw [OPetri.muTensor_eq_iso_comp_mu, F.valAdd_comp, F.valAdd_eq_zero_of_isIso,
    valAdd_mu_eq_zero, add_zero]

/-- Any functor `F : OPetri ⥤ BN` vanishes on `OPetri.deltaTensor`. -/
@[simp, grind =] theorem valAdd_deltaTensor_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.deltaTensor = 0 := by
  rw [OPetri.deltaTensor_eq_delta_comp_iso, F.valAdd_comp, valAdd_delta_eq_zero,
    F.valAdd_eq_zero_of_isIso, add_zero]

/-- Evaluating any functor `F : OPetri ⥤ BN` on the `k`-fold composite of `η ≫ ε`. -/
private theorem valAdd_iterComp_bubble (F : OPetri ⥤ BN) (k : ℕ) :
    F.valAdd (Nat.iterate (fun f ↦ f ≫ (OPetri.eta ≫ OPetri.epsilon)) k
      (𝟙 (OPetri.of (finObj.{0} 0)))) =
      k * (F.valAdd OPetri.eta + F.valAdd OPetri.epsilon) := by
  induction k with
  | zero =>
    simp [F.valAdd_id]
  | succ k ih =>
    rw [Function.iterate_succ_apply', F.valAdd_comp, F.valAdd_comp, ih, Nat.succ_mul]

/-- For any finite species set `S`, `F(η_S) + F(ε_S) = |S| * (F(η) + F(ε))`. -/
private theorem valAdd_boundaryEta_add_boundaryEpsilon (F : OPetri ⥤ BN) (S : FintypeCat.{0}) :
    F.valAdd (OPetri.boundaryEta S) + F.valAdd (OPetri.boundaryEpsilon S) =
      Nat.card S * (F.valAdd OPetri.eta + F.valAdd OPetri.epsilon) := by
  have h := congrArg F.valAdd (OPetri.boundaryEta_comp_boundaryEpsilon_eq_iterComp S)
  rw [F.valAdd_comp, valAdd_iterComp_bubble] at h
  exact h

private theorem valAdd_eta_add_epsilon (F : OPetri ⥤ BN) :
    F.valAdd OPetri.eta + F.valAdd OPetri.epsilon = 0 := by
  have hEta : F.valAdd OPetri.eta = F.valAdd (OPetri.boundaryEta (finObj.{0} 2)) := by
    have h := congrArg F.valAdd OPetri.boundaryEta_two_comp_mu
    rw [F.valAdd_comp, valAdd_mu_eq_zero, add_zero] at h
    exact h.symm
  have hEps : F.valAdd OPetri.epsilon = F.valAdd (OPetri.boundaryEpsilon (finObj.{0} 2)) := by
    have h := congrArg F.valAdd OPetri.delta_comp_boundaryEpsilon_two
    rw [F.valAdd_comp, valAdd_delta_eq_zero, zero_add] at h
    exact h.symm
  have hCard : Nat.card (finObj.{0} 2) = 2 := by
    rw [Nat.card_congr (finObjEquiv.{0} 2), Nat.card_fin]
  have hTwo := valAdd_boundaryEta_add_boundaryEpsilon F (finObj.{0} 2)
  rw [hCard, ← hEta, ← hEps] at hTwo
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on the Frobenius unit `OPetri.eta`. -/
@[simp, grind =] theorem valAdd_eta_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.eta = 0 := by
  have h := valAdd_eta_add_epsilon F
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on the Frobenius counit `OPetri.epsilon`. -/
@[simp, grind =] theorem valAdd_epsilon_eq_zero (F : OPetri ⥤ BN) :
    F.valAdd OPetri.epsilon = 0 := by
  have h := valAdd_eta_add_epsilon F
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on every boundary creation net `OPetri.boundaryEta S`.
-/
@[simp, grind =] theorem valAdd_boundaryEta_eq_zero (F : OPetri ⥤ BN) (S : FintypeCat.{0}) :
    F.valAdd (OPetri.boundaryEta S) = 0 := by
  have h := valAdd_boundaryEta_add_boundaryEpsilon F S
  rw [valAdd_eta_eq_zero, valAdd_epsilon_eq_zero, add_zero, mul_zero] at h
  omega

/-- Any functor `F : OPetri ⥤ BN` vanishes on every boundary annihilation net
`OPetri.boundaryEpsilon S`. -/
@[simp, grind =] theorem valAdd_boundaryEpsilon_eq_zero (F : OPetri ⥤ BN) (S : FintypeCat.{0}) :
    F.valAdd (OPetri.boundaryEpsilon S) = 0 := by
  have h := valAdd_boundaryEta_add_boundaryEpsilon F S
  rw [valAdd_eta_eq_zero, valAdd_epsilon_eq_zero, add_zero, mul_zero] at h
  omega

end BoundaryVanishing

/-! ### Part 2: Every Functor `OPetri ⥤ BN` Is Monoidal (Additive) -/

section AllInvariantsAreAdditive

/-- Right whiskering by an identity open Petri net leaves the value of any functor
`F : OPetri ⥤ BN` unchanged. -/
theorem opetri_valAdd_whiskerRight (F : OPetri ⥤ BN) {X Y : OPetri} (f : X ⟶ Y) (M : OPetri) :
    F.valAdd (f ⊗ₘ 𝟙 M) = F.valAdd f := by
  let eEta : OPetri.of (finObj.{0} 0) ⟶ X ⊗ M :=
    (λ_ (OPetri.of (finObj.{0} 0))).inv ≫
      (OPetri.boundaryEta X.asFintype ⊗ₘ OPetri.boundaryEta M.asFintype)
  let eEps : Y ⊗ M ⟶ OPetri.of (finObj.{0} 0) :=
    (OPetri.boundaryEpsilon Y.asFintype ⊗ₘ OPetri.boundaryEpsilon M.asFintype) ≫
      (λ_ (OPetri.of (finObj.{0} 0))).hom
  let R : OPetri.of (finObj.{0} 0) ⟶ OPetri.of (finObj.{0} 0) :=
    eEta ≫ (f ⊗ₘ 𝟙 M) ≫ eEps
  have hEtaEq : eEta = OPetri.boundaryEta (X ⊗ M).asFintype :=
    OPetri.boundaryEta_sum X.asFintype M.asFintype
  have hEpsEq : eEps = OPetri.boundaryEpsilon (Y ⊗ M).asFintype :=
    OPetri.boundaryEpsilon_sum Y.asFintype M.asFintype
  have hLHS : F.valAdd R = F.valAdd (f ⊗ₘ 𝟙 M) := by
    change F.valAdd (eEta ≫ (f ⊗ₘ 𝟙 M) ≫ eEps) = _
    rw [hEtaEq, hEpsEq, F.valAdd_comp, F.valAdd_comp,
      valAdd_boundaryEta_eq_zero, valAdd_boundaryEpsilon_eq_zero, zero_add, add_zero]
  have hMid :
      (OPetri.boundaryEta X.asFintype ⊗ₘ OPetri.boundaryEta M.asFintype) ≫ (f ⊗ₘ 𝟙 M) ≫
        (OPetri.boundaryEpsilon Y.asFintype ⊗ₘ OPetri.boundaryEpsilon M.asFintype) =
        (OPetri.boundaryEta X.asFintype ≫ f ≫ OPetri.boundaryEpsilon Y.asFintype) ⊗ₘ
          (OPetri.boundaryEta M.asFintype ≫ 𝟙 M ≫ OPetri.boundaryEpsilon M.asFintype) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc]
  have hR : R = (OPetri.boundaryEta X.asFintype ≫ f ≫ OPetri.boundaryEpsilon Y.asFintype) ≫
      (OPetri.boundaryEta M.asFintype ≫ 𝟙 M ≫ OPetri.boundaryEpsilon M.asFintype) := by
    rw [OPetri.comp_eq_tensor_of_empty]
    dsimp only [R, eEta, eEps]
    simp only [Category.assoc]
    rw [← hMid, Category.assoc, Category.assoc]
  have hRHS : F.valAdd R = F.valAdd f := by
    rw [hR, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp, F.valAdd_comp,
      valAdd_boundaryEta_eq_zero, valAdd_boundaryEpsilon_eq_zero, F.valAdd_id,
      valAdd_boundaryEta_eq_zero, valAdd_boundaryEpsilon_eq_zero]
    omega
  exact hLHS.symm.trans hRHS

/-- Left whiskering by an identity open Petri net leaves the value of any functor
`F : OPetri ⥤ BN` unchanged. -/
theorem opetri_valAdd_whiskerLeft (F : OPetri ⥤ BN) (M : OPetri) {X Y : OPetri} (g : X ⟶ Y) :
    F.valAdd (𝟙 M ⊗ₘ g) = F.valAdd g := by
  have hConj : 𝟙 M ⊗ₘ g = (β_ M X).hom ≫ (g ⊗ₘ 𝟙 M) ≫ (β_ M Y).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality (𝟙 M) g, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hConj, F.valAdd_conj_iso (β_ M X) (β_ M Y), opetri_valAdd_whiskerRight]

/-- Every functor `F : OPetri ⥤ BN` is additive on tensor products of morphisms. -/
theorem opetri_valAdd_tensorHom (F : OPetri ⥤ BN) {W X Y Z : OPetri} (f : W ⟶ X) (g : Y ⟶ Z) :
    F.valAdd (f ⊗ₘ g) = F.valAdd f + F.valAdd g := by
  have hSplit : f ⊗ₘ g = (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ g) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hSplit, F.valAdd_comp, opetri_valAdd_whiskerRight, opetri_valAdd_whiskerLeft]

/-- Canonical strong monoidal structure on any functor `F : OPetri ⥤ BN`. -/
@[instance_reducible]
noncomputable def instMonoidalOfOPetriFunctor (F : OPetri ⥤ BN) : F.Monoidal :=
  F.monoidalOfValAddTensor (opetri_valAdd_tensorHom F)

/-- **Every invariant of `OPetri` is additive**: every functor `F : OPetri ⥤ BN` is monoidal. -/
theorem all_invariants_are_additive (F : OPetri ⥤ BN) : IsAdditiveInvariant F :=
  (isAdditiveInvariant_def F).mpr ⟨instMonoidalOfOPetriFunctor F⟩

end AllInvariantsAreAdditive

/-! ### Part 3: Vanishing on All Transitionless Open Petri Nets -/

section TransitionlessVanishing

/-- Any functor `F : OPetri ⥤ BN` vanishes on every transitionless open Petri net. -/
theorem valAdd_eq_zero_of_isTransitionless (F : OPetri ⥤ BN) {X Y : OPetri} {f : X ⟶ Y}
    (hf : OPetri.isTransitionless f) : F.valAdd f = 0 := by
  obtain ⟨m, n, eX, eY, g, hg, rfl⟩ := generating_transitionless_petris hf
  rw [F.valAdd_conj_iso (OPetri.isoOfEquiv eX) (OPetri.isoOfEquiv eY) g]
  let _ : F.Monoidal := instMonoidalOfOPetriFunctor F
  refine hg.valAdd_eq_zero_of_monoidal F fun {A B} {u} hu ↦ ?_
  cases hu with
  | mu => exact valAdd_muTensor_eq_zero F
  | eta => exact valAdd_eta_eq_zero F
  | delta => exact valAdd_deltaTensor_eq_zero F
  | epsilon => exact valAdd_epsilon_eq_zero F

/-- **Transitionless vanishing lemma**: every functor `F : OPetri ⥤ BN` sends transitionless open
Petri nets to `0`. -/
theorem lemma_transitionless (F : OPetri ⥤ BN) {X Y : OPetri} {f : X ⟶ Y}
    (hf : OPetri.isTransitionless f) : F.valAdd f = 0 :=
  valAdd_eq_zero_of_isTransitionless F hf

/-- Multiplicative form of transitionless vanishing: `F.map f = 1` for transitionless `f`. -/
theorem map_eq_one_of_isTransitionless (F : OPetri ⥤ BN) {X Y : OPetri} {f : X ⟶ Y}
    (hf : OPetri.isTransitionless f) : F.map f = (1 : Multiplicative ℕ) := by
  apply Multiplicative.toAdd.injective
  rw [← F.valAdd_def, valAdd_eq_zero_of_isTransitionless F hf, toAdd_one]

end TransitionlessVanishing

/-! ### Part 4: Arc-Signature Counting Functors `F_{m,n}` -/

section ArcCountFunctor

/-- The monoidal functor `F_{m,n} : OPetri ⥤ BN` counting transitions with `m` input arcs and `n`
output arcs. -/
noncomputable def arcCountFunctor (m n : ℕ) : OPetri ⥤ BN :=
  Functor.ofValAdd (OPetri.countArcs m n) (OPetri.countArcs_id m n) (OPetri.countArcs_comp m n)

theorem arcCountFunctor_def (m n : ℕ) :
    arcCountFunctor m n =
      Functor.ofValAdd (OPetri.countArcs m n) (OPetri.countArcs_id m n)
        (OPetri.countArcs_comp m n) := (rfl)

/-- Additive evaluation of `arcCountFunctor m n` recovers `OPetri.countArcs m n`. -/
@[simp, grind =] theorem arcCountFunctor_valAdd (m n : ℕ) {X Y : OPetri} (f : X ⟶ Y) :
    (arcCountFunctor m n).valAdd f = OPetri.countArcs m n f :=
  Functor.valAdd_ofValAdd (OPetri.countArcs m n) (OPetri.countArcs_id m n)
    (OPetri.countArcs_comp m n) f

/-- Strong monoidal structure on `arcCountFunctor m n`. -/
noncomputable instance instMonoidalArcCountFunctor (m n : ℕ) :
    (arcCountFunctor m n).Monoidal :=
  Functor.monoidalOfValAddTensor (arcCountFunctor m n) fun f g ↦ by
    simp only [arcCountFunctor_valAdd, OPetri.countArcs_tensorHom]

/-- Each arc-counting functor `arcCountFunctor m n` is an additive invariant of `OPetri`. -/
theorem lemma_Fmn_functorial (m n : ℕ) : IsAdditiveInvariant (arcCountFunctor m n) :=
  (isAdditiveInvariant_def _).mpr ⟨inferInstance⟩

/-- Kronecker-delta evaluation of `arcCountFunctor m n` on the canonical body net `𝒫_{m',n'}`. -/
theorem arcCountFunctor_bodyNetMN (m n m' n' : ℕ) :
    (arcCountFunctor m n).valAdd (OPetri.bodyNetMN m' n') =
      if m = m' ∧ n = n' then 1 else 0 := by
  rw [arcCountFunctor_valAdd, OPetri.countArcs_bodyNetMN]

/-- Self-evaluation of `arcCountFunctor m n` on `𝒫_{m,n}` equals `1`. -/
@[grind =] theorem arcCountFunctor_bodyNetMN_self (m n : ℕ) :
    (arcCountFunctor m n).valAdd (OPetri.bodyNetMN m n) = 1 := by
  rw [arcCountFunctor_valAdd, OPetri.countArcs_bodyNetMN_self]

end ArcCountFunctor

/-! ### Part 5: Classification of Additive Invariants of `OPetri` -/

section Classification

/-- For any coefficient family `c : ℕ × ℕ → ℕ` and morphism `f` in `OPetri`, only finitely many
terms `(c p • arcCountFunctor p.1 p.2).valAdd f` are nonzero. -/
theorem finite_support_smul_arcCountFunctor (c : ℕ × ℕ → ℕ) {X Y : OPetri} (f : X ⟶ Y) :
    (Function.support fun p : ℕ × ℕ ↦ (c p • arcCountFunctor p.1 p.2).valAdd f).Finite := by
  refine (OPetri.finite_support_countArcs f).subset fun p hp ↦ ?_
  rw [Function.mem_support] at hp ⊢
  rw [Functor.valAdd_nsmul, smul_eq_mul, arcCountFunctor_valAdd] at hp
  exact right_ne_zero_of_mul hp

/-- The locally finite linear combination `∑_{m,n} c(m,n) F_{m,n} : OPetri ⥤ BN`. -/
noncomputable def openPetriLinearComb (c : ℕ × ℕ → ℕ) : OPetri ⥤ BN :=
  Functor.locallyFiniteSum (fun p : ℕ × ℕ ↦ c p • arcCountFunctor p.1 p.2)
    (fun f ↦ finite_support_smul_arcCountFunctor c f)

theorem openPetriLinearComb_def (c : ℕ × ℕ → ℕ) :
    openPetriLinearComb c =
      Functor.locallyFiniteSum (fun p : ℕ × ℕ ↦ c p • arcCountFunctor p.1 p.2)
        (fun f ↦ finite_support_smul_arcCountFunctor c f) := (rfl)

/-- Pointwise evaluation of `openPetriLinearComb c` as a finite-support sum. -/
@[simp, grind =] theorem openPetriLinearComb_valAdd (c : ℕ × ℕ → ℕ) {X Y : OPetri} (f : X ⟶ Y) :
    (openPetriLinearComb c).valAdd f = ∑ᶠ p : ℕ × ℕ, c p * OPetri.countArcs p.1 p.2 f := by
  rw [openPetriLinearComb_def, Functor.valAdd_locallyFiniteSum]
  refine finsum_congr fun p ↦ ?_
  rw [Functor.valAdd_nsmul, smul_eq_mul, arcCountFunctor_valAdd]

/-- Strong monoidal structure on `openPetriLinearComb c`. -/
noncomputable instance instMonoidalOpenPetriLinearComb (c : ℕ × ℕ → ℕ) :
    (openPetriLinearComb c).Monoidal :=
  instMonoidalOfOPetriFunctor (openPetriLinearComb c)

/-- Every locally finite linear combination `openPetriLinearComb c` is an additive invariant. -/
theorem isAdditiveInvariant_openPetriLinearComb (c : ℕ × ℕ → ℕ) :
    IsAdditiveInvariant (openPetriLinearComb c) :=
  (isAdditiveInvariant_def _).mpr ⟨inferInstance⟩

/-- Evaluating `openPetriLinearComb c` on the canonical body net `𝒫_{m,n}` recovers `c (m, n)`. -/
@[grind =] theorem openPetriLinearComb_valAdd_bodyNetMN (c : ℕ × ℕ → ℕ) (m n : ℕ) :
    (openPetriLinearComb c).valAdd (OPetri.bodyNetMN m n) = c (m, n) := by
  rw [openPetriLinearComb_valAdd,
    finsum_eq_single (fun p : ℕ × ℕ ↦ c p * OPetri.countArcs p.1 p.2 (OPetri.bodyNetMN m n)) (m, n)]
  · rw [OPetri.countArcs_bodyNetMN_self, mul_one]
  · rintro ⟨m', n'⟩ hne
    have hnot : ¬ (m' = m ∧ n' = n) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
    rw [OPetri.countArcs_bodyNetMN]
    simp [hnot]

/-- Coefficient uniqueness: if `G = openPetriLinearComb c`, then `c (m, n) = G(𝒫_{m,n})`. -/
theorem openPetriLinearComb_coeff_unique {G : OPetri ⥤ BN} {c : ℕ × ℕ → ℕ}
    (hG : G = openPetriLinearComb c) (m n : ℕ) :
    c (m, n) = G.valAdd (OPetri.bodyNetMN m n) := by
  rw [hG, openPetriLinearComb_valAdd_bodyNetMN]

/-- Distinct coefficient families produce distinct functors `openPetriLinearComb c`. -/
theorem openPetriLinearComb_injective : Function.Injective openPetriLinearComb := by
  intro c₁ c₂ h
  funext ⟨m, n⟩
  exact (openPetriLinearComb_coeff_unique h.symm m n).trans
    (openPetriLinearComb_valAdd_bodyNetMN c₂ m n)

/-- Any functor `G : OPetri ⥤ BN` evaluates on `bodyNetMNList dims` as the sum of its values on
the constituent body nets `𝒫_{m_i,n_i}`. -/
theorem valAdd_bodyNetMNList (G : OPetri ⥤ BN) (dims : List (ℕ × ℕ)) :
    G.valAdd (bodyNetMNList dims) =
      (dims.map fun p ↦ G.valAdd (OPetri.bodyNetMN p.1 p.2)).sum := by
  induction dims with
  | nil =>
    rw [bodyNetMNList_nil]
    change G.valAdd (𝟙 (𝟙_ OPetri)) = _
    rw [G.valAdd_id, List.map_nil, List.sum_nil]
  | cons p rest ih =>
    rcases p with ⟨m, n⟩
    rw [bodyNetMNList_cons]
    change G.valAdd (OPetri.bodyNetMN m n ⊗ₘ bodyNetMNList rest) = _
    rw [opetri_valAdd_tensorHom, ih, List.map_cons, List.sum_cons]

/-- **Classification of additive invariants of `OPetri`**: every functor `G : OPetri ⥤ BN` equals
the locally finite linear combination `∑_{m,n} G(𝒫_{m,n}) F_{m,n}`. -/
theorem open_petri_main_thm (G : OPetri ⥤ BN) :
    G = openPetriLinearComb (fun p ↦ G.valAdd (OPetri.bodyNetMN p.1 p.2)) := by
  let H : OPetri ⥤ BN := openPetriLinearComb (fun p ↦ G.valAdd (OPetri.bodyNetMN p.1 p.2))
  refine Functor.singleObj_ext fun {X Y} f ↦ ?_
  obtain ⟨S₀, dims, q, q', hq, hq', rfl⟩ := lemma_decomp f
  have hEval : ∀ (K : OPetri ⥤ BN),
      K.valAdd (q ≫ (𝟙 (OPetri.of S₀) ⊗ₘ bodyNetMNList dims) ≫ q') =
        (dims.map fun p ↦ K.valAdd (OPetri.bodyNetMN p.1 p.2)).sum := fun K ↦ by
    rw [K.valAdd_comp, K.valAdd_comp, valAdd_eq_zero_of_isTransitionless K hq,
      valAdd_eq_zero_of_isTransitionless K hq', opetri_valAdd_tensorHom, K.valAdd_id,
      valAdd_bodyNetMNList, zero_add, zero_add, add_zero]
  rw [hEval G, hEval H]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  exact (openPetriLinearComb_valAdd_bodyNetMN
    (fun q ↦ G.valAdd (OPetri.bodyNetMN q.1 q.2)) p.1 p.2).symm

/-- Pointwise form of the `OPetri` classification theorem. -/
theorem open_petri_main_thm_valAdd (G : OPetri ⥤ BN) {X Y : OPetri} (f : X ⟶ Y) :
    G.valAdd f =
      ∑ᶠ p : ℕ × ℕ, G.valAdd (OPetri.bodyNetMN p.1 p.2) * (arcCountFunctor p.1 p.2).valAdd f := by
  have h := congrArg (fun K : OPetri ⥤ BN ↦ K.valAdd f) (open_petri_main_thm G)
  rw [openPetriLinearComb_valAdd] at h
  exact h.trans (finsum_congr fun p ↦ by rw [arcCountFunctor_valAdd])

/-- Existence and uniqueness of the coefficient expansion for every functor `G : OPetri ⥤ BN`. -/
theorem open_petri_classification_unique (G : OPetri ⥤ BN) :
    ∃! c : ℕ × ℕ → ℕ, G = openPetriLinearComb c :=
  ⟨fun p ↦ G.valAdd (OPetri.bodyNetMN p.1 p.2), open_petri_main_thm G,
    fun _ hc ↦ funext fun ⟨m, n⟩ ↦ openPetriLinearComb_coeff_unique hc m n⟩

end Classification

/-! ### Part 6: Source Erratum Counterexample (Swapped Arc Indices) -/

section SwappedIndicesErratum

/-- Concrete counterexample showing that the literal swapped-index convention (counting `n` input
arcs and `m` output arcs in `F_{m,n}`) fails on `G = arcCountFunctor 1 2` evaluated at
`f = OPetri.bodyNetMN 1 2`: the left-hand side is `1` while the swapped sum is `0`. -/
theorem open_petri_swapped_indices_counterexample :
    let G : OPetri ⥤ BN := arcCountFunctor 1 2
    let f := OPetri.bodyNetMN 1 2
    G.valAdd f = 1 ∧
      (∑ᶠ p : ℕ × ℕ, G.valAdd (OPetri.bodyNetMN p.1 p.2) *
        (arcCountFunctor p.2 p.1).valAdd f) = 0 ∧
      G.valAdd f ≠
        ∑ᶠ p : ℕ × ℕ, G.valAdd (OPetri.bodyNetMN p.1 p.2) *
          (arcCountFunctor p.2 p.1).valAdd f := by
  dsimp only
  have hLHS : (arcCountFunctor 1 2).valAdd (OPetri.bodyNetMN 1 2) = 1 :=
    arcCountFunctor_bodyNetMN_self 1 2
  have hZero :
      (fun p : ℕ × ℕ ↦ (arcCountFunctor 1 2).valAdd (OPetri.bodyNetMN p.1 p.2) *
        (arcCountFunctor p.2 p.1).valAdd (OPetri.bodyNetMN 1 2)) = fun _ ↦ 0 := by
    funext ⟨m, n⟩
    rw [arcCountFunctor_bodyNetMN, arcCountFunctor_bodyNetMN]
    by_cases h1 : 1 = m ∧ 2 = n
    · rcases h1 with ⟨rfl, rfl⟩
      simp
    · simp [h1]
  have hRHS :
      (∑ᶠ p : ℕ × ℕ, (arcCountFunctor 1 2).valAdd (OPetri.bodyNetMN p.1 p.2) *
        (arcCountFunctor p.2 p.1).valAdd (OPetri.bodyNetMN 1 2)) = 0 := by
    rw [hZero, finsum_zero]
  exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; exact Nat.one_ne_zero⟩

/-- Disproof of the literal swapped-index classification identity. -/
theorem not_open_petri_main_thm_swapped_indices :
    ¬ ∀ (G : OPetri ⥤ BN) {X Y : OPetri} (f : X ⟶ Y),
        G.valAdd f =
          ∑ᶠ p : ℕ × ℕ, G.valAdd (OPetri.bodyNetMN p.1 p.2) *
            (arcCountFunctor p.2 p.1).valAdd f := by
  intro h
  exact open_petri_swapped_indices_counterexample.2.2
    (h (arcCountFunctor 1 2) (OPetri.bodyNetMN 1 2))

end SwappedIndicesErratum

end Papers.arxiv_2303_01643
