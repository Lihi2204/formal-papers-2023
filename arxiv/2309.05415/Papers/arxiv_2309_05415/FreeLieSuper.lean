module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, P. Niroomand, "On the
   Schur multipliers of Lie superalgebras of maximal class", arXiv:2309.05415v2,
   https://arxiv.org/abs/2309.05415v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05415/README.md.
-/

public import Papers.arxiv_2309_05415.Defs
public import PaperLib.Algebra.LieSuperalgebra.FreePresentation
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.FreeMonoid.Basic

import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Abel

/-!
# Degree Projections, Free Algebra Map, and Lower Central Series Non-Vanishing

This module develops `ℕ`-degree projections, the canonical associative-algebra map into
`FreeAlgebra R (X₀ ⊕ X₁)`, and lower central series non-vanishing for the canonical free Lie
superalgebra `LieSuperalgebra.FreeLieSuperalgebra R X₀ X₁` with grading
`LieSuperalgebra.freeLieSuperGrading R X₀ X₁` from
`PaperLib.Algebra.LieSuperalgebra.FreePresentation`:
- `degProj`: the natural `ℕ`-degree projection via the universal property of
  `LieSuperalgebra.FreeLieSuperalgebra R X₀ X₁`, showing `degProj R 1 u = 0 → u ∈ L²`,
  degree shifting under superbrackets, and vanishing of low degrees on `lowerCentralSeries`.
- `toFreeAlgebra`, `adPow`, `adPow_ne_zero`, `lowerCentralSeries_freeLieSuperGrading_ne_bot`:
  canonical map into `FreeAlgebra R (X₀ ⊕ X₁)` sending superbrackets of homogeneous elements to
  `supercommutator`, proving `(ad e₀)^k(e₁) ≠ 0` and non-vanishing of every term of the lower
  central series whenever `X₀ ⊕ X₁` has two distinct generators and `R` is nontrivial.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence
- `main.tex` (`arXiv:2309.05415v2`): free Lie superalgebras and
  lower central series non-vanishing used in Theorem `t1.15` (L165-173) via free presentations.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2309_05415

namespace FreeLieSuperExt

open Superalgebra LieSuperalgebra

/-! ### `ℕ`-degree projections and derived submodule properties -/

section DegreeGrading

private noncomputable def genSpan (R X₀ X₁ : Type*) [CommRing R] :
    Submodule R (FreeLieSuperalgebra R X₀ X₁) :=
  Submodule.span R
    (Set.range (Sum.elim (FreeLieSuperalgebra.ofEven R (X₁ := X₁))
      (FreeLieSuperalgebra.ofOdd R (X₀ := X₀))))

private lemma proj_mem_genSpan {R X₀ X₁ : Type*} [CommRing R] (i : ZMod 2)
    {u : FreeLieSuperalgebra R X₀ X₁} (hu : u ∈ genSpan R X₀ X₁) :
    proj (freeLieSuperGrading R X₀ X₁) i u ∈ genSpan R X₀ X₁ := by
  rw [genSpan] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    rcases x with a | b
    · have ha : FreeLieSuperalgebra.ofEven R (X₁ := X₁) a ∈ freeLieSuperGrading R X₀ X₁ 0 :=
        FreeLieSuperalgebra.ofEven_mem_grading R a
      dsimp only [Sum.elim_inl]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [proj_of_mem_same _ ha]
        exact Submodule.subset_span ⟨Sum.inl a, rfl⟩
      · rw [proj_of_mem_ne _ ha (by decide : (0 : ZMod 2) ≠ 1)]
        exact zero_mem _
    · have hb : FreeLieSuperalgebra.ofOdd R (X₀ := X₀) b ∈ freeLieSuperGrading R X₀ X₁ 1 :=
        FreeLieSuperalgebra.ofOdd_mem_grading R b
      dsimp only [Sum.elim_inr]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [proj_of_mem_ne _ hb (by decide : (1 : ZMod 2) ≠ 0)]
        exact zero_mem _
      · rw [proj_of_mem_same _ hb]
        exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

private def degSubmodule (R X₀ X₁ : Type*) [CommRing R] :
    Submodule R (ℕ →₀ FreeLieSuperalgebra R X₀ X₁) where
  carrier := {f | f 0 = 0 ∧ f 1 ∈ genSpan R X₀ X₁ ∧
    ∀ d : ℕ, 2 ≤ d → f d ∈ derivedSubmodule (freeLieSuperGrading R X₀ X₁)}
  zero_mem' := ⟨rfl, zero_mem _, fun _ _ ↦ zero_mem _⟩
  add_mem' {f g} hf hg :=
    ⟨by simp [hf.1, hg.1], add_mem hf.2.1 hg.2.1,
      fun d hd ↦ add_mem (hf.2.2 d hd) (hg.2.2 d hd)⟩
  smul_mem' r {f} hf :=
    ⟨by simp [hf.1], Submodule.smul_mem _ r hf.2.1,
      fun d hd ↦ Submodule.smul_mem _ r (hf.2.2 d hd)⟩

private def degGrading (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    Submodule R ↥(degSubmodule R X₀ X₁) where
  carrier := {f | ∀ d : ℕ, f.1 d ∈ freeLieSuperGrading R X₀ X₁ i}
  zero_mem' _ := zero_mem _
  add_mem' {_ _} hf hg d := add_mem (hf d) (hg d)
  smul_mem' r {_} hf d := Submodule.smul_mem _ r (hf d)

private noncomputable def degSubProj (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    ↥(degSubmodule R X₀ X₁) →ₗ[R] ↥(degSubmodule R X₀ X₁) where
  toFun f :=
    ⟨f.1.mapRange (proj (freeLieSuperGrading R X₀ X₁) i) (map_zero _),
      by
        refine ⟨?_, ?_, ?_⟩
        · simp [Finsupp.mapRange_apply, f.2.1]
        · simp only [Finsupp.mapRange_apply]
          exact proj_mem_genSpan i f.2.2.1
        · intro d hd
          simp only [Finsupp.mapRange_apply]
          exact isGradedSubmodule_derivedSubmodule
            (freeLieSuperGrading R X₀ X₁) i _ (f.2.2.2 d hd)⟩
  map_add' f g := Subtype.ext <| by
    ext d
    simp [Finsupp.mapRange_apply, map_add]
  map_smul' r f := Subtype.ext <| by
    ext d
    simp [Finsupp.mapRange_apply, map_smul]

@[instance_reducible]
private noncomputable def decompositionDegGrading (R X₀ X₁ : Type*) [CommRing R] :
    DirectSum.Decomposition (degGrading R X₀ X₁) :=
  let p (i : ZMod 2) : ↥(degSubmodule R X₀ X₁) →ₗ[R] ↥(degGrading R X₀ X₁ i) :=
    (degSubProj R X₀ X₁ i).codRestrict (degGrading R X₀ X₁ i) fun f d ↦ by
      change proj (freeLieSuperGrading R X₀ X₁) i (f.1 d) ∈ freeLieSuperGrading R X₀ X₁ i
      exact proj_mem _ i (f.1 d)
  DirectSum.Decomposition.ofLinearMap (degGrading R X₀ X₁)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(degGrading R X₀ X₁ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(degGrading R X₀ X₁ i)) 1).comp (p 1))
    (LinearMap.ext fun f ↦ Subtype.ext <| by
      ext d
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.codRestrict_apply, LinearMap.id_apply, Submodule.coe_add, Finsupp.coe_add,
        Pi.add_apply, p, degSubProj, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply]
      exact proj_zero_add_proj_one (freeLieSuperGrading R X₀ X₁) (f.1 d))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      have hy : ∀ d : ℕ, y.1.1 d ∈ freeLieSuperGrading R X₀ X₁ i := y.2
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 y.1 = y := Subtype.ext <| Subtype.ext <| by
          ext d
          change proj (freeLieSuperGrading R X₀ X₁) 0 (y.1.1 d) = y.1.1 d
          exact proj_of_mem_same _ (hy d)
        have h1 : p 1 y.1 = 0 := Subtype.ext <| Subtype.ext <| by
          ext d
          change proj (freeLieSuperGrading R X₀ X₁) 1 (y.1.1 d) = 0
          exact proj_of_mem_ne _ (hy d) (by decide)
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.1 = 0 := Subtype.ext <| Subtype.ext <| by
          ext d
          change proj (freeLieSuperGrading R X₀ X₁) 0 (y.1.1 d) = 0
          exact proj_of_mem_ne _ (hy d) (by decide)
        have h1 : p 1 y.1 = y := Subtype.ext <| Subtype.ext <| by
          ext d
          change proj (freeLieSuperGrading R X₀ X₁) 1 (y.1.1 d) = y.1.1 d
          exact proj_of_mem_same _ (hy d)
        rw [h0, h1, map_zero, zero_add])

private noncomputable def convBracket {R X₀ X₁ : Type*} [CommRing R]
    (f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) : ℕ →₀ FreeLieSuperalgebra R X₀ X₁ :=
  f.sum fun d₁ x ↦ g.sum fun d₂ y ↦
    Finsupp.single (d₁ + d₂) (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)

private lemma convBracket_zero_left {R X₀ X₁ : Type*} [CommRing R]
    (g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket (0 : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) g = 0 := by
  simp [convBracket]

private lemma convBracket_zero_right {R X₀ X₁ : Type*} [CommRing R]
    (f : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket f (0 : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) = 0 := by
  simp [convBracket]

private lemma convBracket_single {R X₀ X₁ : Type*} [CommRing R]
    (d₁ d₂ : ℕ) (x y : FreeLieSuperalgebra R X₀ X₁) :
    convBracket (Finsupp.single d₁ x) (Finsupp.single d₂ y) =
      Finsupp.single (d₁ + d₂) (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y) := by
  rw [convBracket, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma convBracket_add_left {R X₀ X₁ : Type*} [CommRing R]
    (f₁ f₂ g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket (f₁ + f₂) g = convBracket f₁ g + convBracket f₂ g := by
  rw [convBracket, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun d₁ x₁ x₂ ↦ ?_)]
  · rfl
  · simp only [map_add, LinearMap.add_apply, Finsupp.single_add]
    dsimp only [Finsupp.sum]
    exact Finset.sum_add_distrib

private lemma convBracket_smul_left {R X₀ X₁ : Type*} [CommRing R] (r : R)
    (f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket (r • f) g = r • convBracket f g := by
  rw [convBracket, Finsupp.sum_smul_index' (fun _ ↦ by simp)]
  dsimp only [convBracket, Finsupp.sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  ext d
  simp

private lemma convBracket_add_right {R X₀ X₁ : Type*} [CommRing R]
    (f g₁ g₂ : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket f (g₁ + g₂) = convBracket f g₁ + convBracket f g₂ := by
  have step : ∀ (d₁ : ℕ) (x : FreeLieSuperalgebra R X₀ X₁),
      (g₁ + g₂).sum (fun d₂ y ↦
          Finsupp.single (d₁ + d₂) (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)) =
        g₁.sum (fun d₂ y ↦
          Finsupp.single (d₁ + d₂) (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)) +
        g₂.sum (fun d₂ y ↦
          Finsupp.single (d₁ + d₂)
            (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)) := fun d₁ x ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun d₂ y₁ y₂ ↦ by simp only [map_add, Finsupp.single_add])]
  dsimp only [convBracket]
  simp_rw [step]
  dsimp only [Finsupp.sum]
  exact Finset.sum_add_distrib

private lemma convBracket_smul_right {R X₀ X₁ : Type*} [CommRing R] (r : R)
    (f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket f (r • g) = r • convBracket f g := by
  have step : ∀ (d₁ : ℕ) (x : FreeLieSuperalgebra R X₀ X₁),
      (r • g).sum (fun d₂ y ↦
          Finsupp.single (d₁ + d₂) (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)) =
        r • g.sum (fun d₂ y ↦
          Finsupp.single (d₁ + d₂)
            (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) x y)) := fun d₁ x ↦ by
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
    dsimp only [Finsupp.sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [map_smul]
    ext d
    simp
  dsimp only [convBracket]
  simp_rw [step]
  dsimp only [Finsupp.sum]
  rw [Finset.smul_sum]

private lemma convBracket_sum_left {R X₀ X₁ ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → ℕ →₀ FreeLieSuperalgebra R X₀ X₁)
    (g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket (∑ a ∈ s, f a) g = ∑ a ∈ s, convBracket (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convBracket_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, convBracket_add_left, ih]

private lemma convBracket_sum_right {R X₀ X₁ ι : Type*} [CommRing R]
    (f : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) (s : Finset ι)
    (g : ι → ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    convBracket f (∑ b ∈ s, g b) = ∑ b ∈ s, convBracket f (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convBracket_zero_right]
  | insert b s hb ih => simp [Finset.sum_insert hb, convBracket_add_right, ih]

private lemma convBracket_apply {R X₀ X₁ : Type*} [CommRing R]
    (f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) (d : ℕ) :
    convBracket f g d =
      ∑ d₁ ∈ Finset.range (d + 1),
        LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) (f d₁) (g (d - d₁)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [convBracket_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [convBracket_add_left, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
    simp only [Finsupp.coe_add, Pi.add_apply, map_add, LinearMap.add_apply,
      Finset.sum_add_distrib]
  | single d₁ x =>
    induction g using Finsupp.induction_linear with
    | zero => simp [convBracket_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [convBracket_add_right, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂]
      simp only [Finsupp.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
    | single d₂ y =>
      rw [convBracket_single, Finsupp.single_apply]
      by_cases h : d₁ + d₂ = d
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_single d₁]
        · rw [Finsupp.single_eq_same, show d - d₁ = d₂ by omega, Finsupp.single_eq_same]
        · intro a _ hne
          simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · simp only [h, ↓reduceIte]
        refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
        rw [Finset.mem_range] at ha
        by_cases ha1 : d₁ = a
        · subst ha1
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega), map_zero]
        · simp [ha1]

private lemma convBracket_mem_degSubmodule {R X₀ X₁ : Type*} [CommRing R]
    {f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁}
    (hf : f ∈ degSubmodule R X₀ X₁) (hg : g ∈ degSubmodule R X₀ X₁) :
    convBracket f g ∈ degSubmodule R X₀ X₁ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [convBracket_apply, hg.1]
  · rw [convBracket_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self, hf.1, hg.1, map_zero, LinearMap.zero_apply, map_zero, zero_add]
    exact zero_mem _
  · intro d _
    rw [convBracket_apply]
    exact Submodule.sum_mem _ fun d₁ _ ↦
      bracket_mem_derivedSubmodule (freeLieSuperGrading R X₀ X₁) _ _

@[instance_reducible]
private noncomputable def lieSuperalgebraDegGrading (R X₀ X₁ : Type*) [CommRing R] :
    let _ := decompositionDegGrading R X₀ X₁
    LieSuperalgebra R (degGrading R X₀ X₁) :=
  let _ := decompositionDegGrading R X₀ X₁
  let br : ↥(degSubmodule R X₀ X₁) →ₗ[R] ↥(degSubmodule R X₀ X₁) →ₗ[R]
      ↥(degSubmodule R X₀ X₁) :=
    LinearMap.mk₂ R
      (fun f g ↦ ⟨convBracket f.1 g.1, convBracket_mem_degSubmodule f.2 g.2⟩)
      (fun f₁ f₂ g ↦ Subtype.ext (convBracket_add_left f₁.1 f₂.1 g.1))
      (fun r f g ↦ Subtype.ext (convBracket_smul_left r f.1 g.1))
      (fun f g₁ g₂ ↦ Subtype.ext (convBracket_add_right f.1 g₁.1 g₂.1))
      (fun r f g ↦ Subtype.ext (convBracket_smul_right r f.1 g.1))
  { bracket := br
    bracket_mem_grading := fun {i j f g} hf hg d ↦ by
      change convBracket f.1 g.1 d ∈ freeLieSuperGrading R X₀ X₁ (i + j)
      rw [convBracket_apply]
      exact Submodule.sum_mem _ fun d₁ _ ↦
        bracket_mem_grading (hf d₁) (hg (d - d₁))
    bracket_skew := fun {i j f g} hf hg ↦ Subtype.ext <| by
      change convBracket f.1 g.1 = -(koszulSign i j • convBracket g.1 f.1)
      conv_lhs => rw [← Finsupp.sum_single f.1, ← Finsupp.sum_single g.1]
      conv_rhs => rw [← Finsupp.sum_single f.1, ← Finsupp.sum_single g.1]
      dsimp only [Finsupp.sum]
      simp only [convBracket_sum_left, convBracket_sum_right, convBracket_single,
        Finset.smul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [add_comm d₁ d₂, LieSuperalgebra.bracket_skew (hf d₂) (hg d₁)]
      rcases Int.units_eq_one_or (koszulSign i j) with h | h
      · simp [h]
      · simp [h, Units.neg_smul]
    bracket_jacobi := fun {i j f g} h hf hg ↦ Subtype.ext <| by
      change convBracket f.1 (convBracket g.1 h.1) =
        convBracket (convBracket f.1 g.1) h.1 +
          koszulSign i j • convBracket g.1 (convBracket f.1 h.1)
      conv_lhs =>
        rw [← Finsupp.sum_single f.1, ← Finsupp.sum_single g.1, ← Finsupp.sum_single h.1]
      conv_rhs =>
        rw [← Finsupp.sum_single f.1, ← Finsupp.sum_single g.1, ← Finsupp.sum_single h.1]
      dsimp only [Finsupp.sum]
      simp only [convBracket_sum_left, convBracket_sum_right, convBracket_single,
        Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₃ _ ↦ ?_
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [show d₁ + (d₂ + d₃) = d₁ + d₂ + d₃ by omega,
        show d₂ + (d₁ + d₃) = d₁ + d₂ + d₃ by omega,
        LieSuperalgebra.bracket_jacobi (h.1 d₃) (hf d₁) (hg d₂), Finsupp.single_add]
      congr 1
      rcases Int.units_eq_one_or (koszulSign i j) with hsign | hsign
      · simp [hsign]
      · simp [hsign, Units.neg_smul] }

private noncomputable def degLift (R X₀ X₁ : Type*) [CommRing R] :
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    LieSuperalgebra.Hom R (freeLieSuperGrading R X₀ X₁) (degGrading R X₀ X₁) :=
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  FreeLieSuperalgebra.lift
    (fun x ↦ ⟨⟨Finsupp.single 1 (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x),
        by simp,
        by
          rw [Finsupp.single_eq_same]
          exact Submodule.subset_span ⟨Sum.inl x, rfl⟩,
        fun d hd ↦ by
          rw [Finsupp.single_eq_of_ne (by omega)]
          exact zero_mem _⟩,
      fun d ↦ by
        rw [Finsupp.single_apply]
        split_ifs
        · exact FreeLieSuperalgebra.ofEven_mem_grading R x
        · exact zero_mem _⟩)
    (fun y ↦ ⟨⟨Finsupp.single 1 (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y),
        by simp,
        by
          rw [Finsupp.single_eq_same]
          exact Submodule.subset_span ⟨Sum.inr y, rfl⟩,
        fun d hd ↦ by
          rw [Finsupp.single_eq_of_ne (by omega)]
          exact zero_mem _⟩,
      fun d ↦ by
        rw [Finsupp.single_apply]
        split_ifs
        · exact FreeLieSuperalgebra.ofOdd_mem_grading R y
        · exact zero_mem _⟩)

private lemma convBracket_sum_all {R X₀ X₁ : Type*} [CommRing R]
    (f g : ℕ →₀ FreeLieSuperalgebra R X₀ X₁) :
    (convBracket f g).sum (fun _ x ↦ x) =
      LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁)
        (f.sum fun _ x ↦ x) (g.sum fun _ y ↦ y) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [convBracket_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [convBracket_add_left, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), map_add, LinearMap.add_apply,
      ih₁, ih₂]
  | single d₁ x =>
    induction g using Finsupp.induction_linear with
    | zero => simp [convBracket_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [convBracket_add_right, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), map_add, ih₁, ih₂]
    | single d₂ y =>
      rw [convBracket_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private noncomputable def sumHom (R X₀ X₁ : Type*) [CommRing R] :
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    LieSuperalgebra.Hom R (degGrading R X₀ X₁) (freeLieSuperGrading R X₀ X₁) :=
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  { toLinearMap :=
      { toFun := fun f ↦ f.1.sum fun _ x ↦ x
        map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        map_smul' := fun r f ↦ by
          dsimp only [RingHom.id_apply]
          rw [Submodule.coe_smul, Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.smul_sum] }
    map_mem' := fun {_ _} hf ↦ Submodule.sum_mem _ fun d _ ↦ hf d
    map_bracket' := fun f g ↦ convBracket_sum_all f.1 g.1 }

private lemma sumHom_degLift {R X₀ X₁ : Type*} [CommRing R]
    (u : FreeLieSuperalgebra R X₀ X₁) :
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    (sumHom R X₀ X₁) (degLift R X₀ X₁ u) = u := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  have hcomp : (sumHom R X₀ X₁).comp (degLift R X₀ X₁) =
      LieSuperalgebra.Hom.id R (freeLieSuperGrading R X₀ X₁) := by
    apply FreeLieSuperalgebra.hom_ext
    · intro x
      rw [LieSuperalgebra.Hom.comp_apply]
      dsimp only [degLift]
      rw [FreeLieSuperalgebra.lift_ofEven_apply, LieSuperalgebra.Hom.id_apply]
      change (Finsupp.single 1 (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x)).sum
        (fun _ z ↦ z) = _
      exact Finsupp.sum_single_index rfl
    · intro y
      rw [LieSuperalgebra.Hom.comp_apply]
      dsimp only [degLift]
      rw [FreeLieSuperalgebra.lift_ofOdd_apply, LieSuperalgebra.Hom.id_apply]
      change (Finsupp.single 1 (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y)).sum
        (fun _ z ↦ z) = _
      exact Finsupp.sum_single_index rfl
  exact congrArg (fun φ : LieSuperalgebra.Hom R _ _ ↦ φ u) hcomp

/-- Word-degree-`d` `R`-linear projection on `LieSuperalgebra.FreeLieSuperalgebra R X₀ X₁`. -/
noncomputable def degProj (R : Type*) {X₀ X₁ : Type*} [CommRing R] (d : ℕ) :
    FreeLieSuperalgebra R X₀ X₁ →ₗ[R] FreeLieSuperalgebra R X₀ X₁ where
  toFun u :=
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    (degLift R X₀ X₁ u).1 d
  map_add' u v := by
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    rw [map_add]
    rfl
  map_smul' r u := by
    let _ := decompositionDegGrading R X₀ X₁
    let _ := lieSuperalgebraDegGrading R X₀ X₁
    rw [map_smul]
    rfl

@[simp]
theorem degProj_zero_deg (R : Type*) {X₀ X₁ : Type*} [CommRing R]
    (u : FreeLieSuperalgebra R X₀ X₁) :
    degProj R 0 u = 0 := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  exact (degLift R X₀ X₁ u).2.1

@[simp]
theorem degProj_ofEven (R : Type*) {X₀ X₁ : Type*} [CommRing R] (d : ℕ) (x : X₀) :
    degProj R d (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x) =
      if d = 1 then FreeLieSuperalgebra.ofEven R x else 0 := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  change (degLift R X₀ X₁ (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x)).1 d = _
  dsimp only [degLift]
  rw [FreeLieSuperalgebra.lift_ofEven_apply]
  change (Finsupp.single 1 (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x) d) = _
  rw [Finsupp.single_apply]
  by_cases hd : d = 1 <;> simp [hd, Ne.symm]

@[simp]
theorem degProj_ofOdd (R : Type*) {X₀ X₁ : Type*} [CommRing R] (d : ℕ) (y : X₁) :
    degProj R d (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y) =
      if d = 1 then FreeLieSuperalgebra.ofOdd R y else 0 := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  change (degLift R X₀ X₁ (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y)).1 d = _
  dsimp only [degLift]
  rw [FreeLieSuperalgebra.lift_ofOdd_apply]
  change (Finsupp.single 1 (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y) d) = _
  rw [Finsupp.single_apply]
  by_cases hd : d = 1 <;> simp [hd, Ne.symm]

theorem degProj_bracket (R : Type*) {X₀ X₁ : Type*} [CommRing R] (d : ℕ)
    (u v : FreeLieSuperalgebra R X₀ X₁) :
    degProj R d (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) u v) =
      ∑ d₁ ∈ Finset.range (d + 1),
        LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁)
          (degProj R d₁ u) (degProj R (d - d₁) v) := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  change (degLift R X₀ X₁
    (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) u v)).1 d = _
  rw [(degLift R X₀ X₁).map_bracket u v]
  exact convBracket_apply (degLift R X₀ X₁ u).1 (degLift R X₀ X₁ v).1 d

theorem degProj_bracket_eq_zero_of_lt (R : Type*) {X₀ X₁ : Type*} [CommRing R]
    {k : ℕ} {u : FreeLieSuperalgebra R X₀ X₁} (hu : ∀ d < k, degProj R d u = 0)
    (v : FreeLieSuperalgebra R X₀ X₁) :
    ∀ d < k + 1,
      degProj R d (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) u v) = 0 := by
  intro d hd
  rw [degProj_bracket]
  refine Finset.sum_eq_zero fun d₁ hd₁ ↦ ?_
  rw [Finset.mem_range] at hd₁
  by_cases hdt : d₁ = d
  · subst hdt
    rw [Nat.sub_self, degProj_zero_deg, LinearMap.map_zero]
  · have hlt : d₁ < k := by omega
    rw [hu d₁ hlt, LinearMap.map_zero, LinearMap.zero_apply]

theorem degProj_eq_zero_of_mem_lowerCentralSeries (R : Type*) {X₀ X₁ : Type*} [CommRing R] :
    ∀ (k : ℕ) {u : FreeLieSuperalgebra R X₀ X₁},
      u ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) k →
      ∀ d < k, degProj R d u = 0
  | 0, _, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | 1, u, _, d, hd => by
    have h0 : d = 0 := by omega
    subst h0
    exact degProj_zero_deg R u
  | k + 2, u, hu, d, hd => by
    have hmem : ∀ z ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2),
        ∀ d' < k + 2, degProj R d' z = 0 := by
      intro z hz
      rw [lowerCentralSeries_add_one (freeLieSuperGrading R X₀ X₁) (k + 1) (Nat.succ_pos k),
        bracketSubmodule_def] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, b, _, rfl⟩
        exact degProj_bracket_eq_zero_of_lt R
          (degProj_eq_zero_of_mem_lowerCentralSeries R (k + 1) ha) b
      · intro _ _; exact map_zero _
      · intro x y _ _ hx hy d' hd'
        rw [map_add, hx d' hd', hy d' hd', add_zero]
      · intro r x _ hx d' hd'
        rw [map_smul, hx d' hd', smul_zero]
    exact hmem u hu d hd

theorem exists_degProj_ne_zero_of_ne_zero (R : Type*) {X₀ X₁ : Type*} [CommRing R]
    {u : FreeLieSuperalgebra R X₀ X₁} (hu : u ≠ 0) :
    ∃ d : ℕ, degProj R d u ≠ 0 := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  by_contra hnone
  push Not at hnone
  apply hu
  rw [← sumHom_degLift u]
  change ∑ d ∈ (degLift R X₀ X₁ u).1.support, degProj R d u = 0
  exact Finset.sum_eq_zero fun d _ ↦ hnone d

theorem degProj_one_mem_span_of (R : Type*) {X₀ X₁ : Type*} [CommRing R]
    (u : FreeLieSuperalgebra R X₀ X₁) :
    degProj R 1 u ∈
      Submodule.span R
        (Set.range (Sum.elim (FreeLieSuperalgebra.ofEven R (X₁ := X₁))
          (FreeLieSuperalgebra.ofOdd R (X₀ := X₀)))) := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  exact (degLift R X₀ X₁ u).2.2.1

theorem mem_derivedSubmodule_of_degProj_one_eq_zero (R : Type*) {X₀ X₁ : Type*} [CommRing R]
    {u : FreeLieSuperalgebra R X₀ X₁} (hu : degProj R 1 u = 0) :
    u ∈ derivedSubmodule (freeLieSuperGrading R X₀ X₁) := by
  let _ := decompositionDegGrading R X₀ X₁
  let _ := lieSuperalgebraDegGrading R X₀ X₁
  rw [← sumHom_degLift u]
  change ∑ d ∈ (degLift R X₀ X₁ u).1.support, degProj R d u ∈
    derivedSubmodule (freeLieSuperGrading R X₀ X₁)
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  rcases d with _ | _ | d
  · rw [degProj_zero_deg]; exact zero_mem _
  · rw [hu]; exact zero_mem _
  · exact (degLift R X₀ X₁ u).2.2.2 (d + 2) (by omega)

end DegreeGrading

/-! ### Map into `FreeAlgebra R (X₀ ⊕ X₁)` and non-vanishing of `(ad e₀)^k(e₁)` -/

section FreeAlgebraMap

private def freeMonoidParity {X₀ X₁ : Type*} (w : FreeMonoid (X₀ ⊕ X₁)) : ZMod 2 :=
  (w.toList.map (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))).sum

private lemma freeMonoidParity_one {X₀ X₁ : Type*} :
    freeMonoidParity (1 : FreeMonoid (X₀ ⊕ X₁)) = 0 := by
  simp [freeMonoidParity]

private lemma freeMonoidParity_of_inl {X₀ X₁ : Type*} (x : X₀) :
    freeMonoidParity (FreeMonoid.of (Sum.inl x) : FreeMonoid (X₀ ⊕ X₁)) = 0 := by
  simp [freeMonoidParity]

private lemma freeMonoidParity_of_inr {X₀ X₁ : Type*} (y : X₁) :
    freeMonoidParity (FreeMonoid.of (Sum.inr y) : FreeMonoid (X₀ ⊕ X₁)) = 1 := by
  simp [freeMonoidParity]

private lemma freeMonoidParity_mul {X₀ X₁ : Type*} (u v : FreeMonoid (X₀ ⊕ X₁)) :
    freeMonoidParity (u * v) = freeMonoidParity u + freeMonoidParity v := by
  simp [freeMonoidParity, FreeMonoid.toList_mul]

private noncomputable def freeAlgGrading (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    Submodule R (FreeAlgebra R (X₀ ⊕ X₁)) where
  carrier := {f | ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
    freeMonoidParity w = i}
  zero_mem' w hw := by simp at hw
  add_mem' {a b} ha hb w hw := by
    classical
    rw [map_add, MonoidAlgebra.coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
    · exact ha w hwa
    · exact hb w hwb
  smul_mem' r {a} ha w hw := by
    rw [map_smul, MonoidAlgebra.coeff_smul] at hw
    exact ha w (Finsupp.support_smul hw)

private noncomputable def freeAlgProj (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2) :
    FreeAlgebra R (X₀ ⊕ X₁) →ₗ[R] FreeAlgebra R (X₀ ⊕ X₁) where
  toFun f := FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm <|
    let _ := Classical.decPred (fun w : FreeMonoid (X₀ ⊕ X₁) ↦ freeMonoidParity w = i)
    MonoidAlgebra.ofCoeff
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.filter
        (fun w ↦ freeMonoidParity w = i))
  map_add' a b := by
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    apply MonoidAlgebra.coeff_injective
    ext w
    simp only [AlgEquiv.apply_symm_apply, map_add, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.filter_apply]
    split_ifs <;> simp
  map_smul' r a := by
    apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
    apply MonoidAlgebra.coeff_injective
    ext w
    simp only [AlgEquiv.apply_symm_apply, map_smul, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.filter_apply, RingHom.id_apply]
    split_ifs <;> simp

private lemma freeAlgProj_mem (R X₀ X₁ : Type*) [CommRing R] (i : ZMod 2)
    (f : FreeAlgebra R (X₀ ⊕ X₁)) :
    freeAlgProj R X₀ X₁ i f ∈ freeAlgGrading R X₀ X₁ i := by
  intro w hw
  rw [freeAlgProj, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
    Finsupp.mem_support_iff] at hw
  simp only [Finsupp.filter_apply] at hw
  split_ifs at hw with h
  · exact h
  · exact absurd rfl hw

private lemma freeAlgProj_of_mem {R X₀ X₁ : Type*} [CommRing R] {i : ZMod 2}
    {f : FreeAlgebra R (X₀ ⊕ X₁)} (hf : f ∈ freeAlgGrading R X₀ X₁ i) :
    freeAlgProj R X₀ X₁ i f = f := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [freeAlgProj, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
    Finsupp.filter_apply]
  split_ifs with h
  · rfl
  · symm
    rw [← Finsupp.notMem_support_iff]
    exact fun hw ↦ h (hf w hw)

private lemma freeAlgProj_of_mem_ne {R X₀ X₁ : Type*} [CommRing R] {i j : ZMod 2}
    {f : FreeAlgebra R (X₀ ⊕ X₁)} (hf : f ∈ freeAlgGrading R X₀ X₁ i) (hij : i ≠ j) :
    freeAlgProj R X₀ X₁ j f = 0 := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [freeAlgProj, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
    Finsupp.filter_apply, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with h
  · rw [← Finsupp.notMem_support_iff]
    exact fun hw ↦ hij ((hf w hw).symm.trans h)
  · rfl

private lemma freeAlgProj_zero_add_one (R X₀ X₁ : Type*) [CommRing R]
    (f : FreeAlgebra R (X₀ ⊕ X₁)) :
    freeAlgProj R X₀ X₁ 0 f + freeAlgProj R X₀ X₁ 1 f = f := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  apply MonoidAlgebra.coeff_injective
  ext w
  simp only [freeAlgProj, LinearMap.coe_mk, AddHom.coe_mk, map_add, AlgEquiv.apply_symm_apply,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.filter_apply]
  rcases eq_zero_or_eq_one (freeMonoidParity w) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma isInternalFreeAlgGrading (R X₀ X₁ : Type*) [CommRing R] :
    DirectSum.IsInternal (freeAlgGrading R X₀ X₁) := by
  let p (i : ZMod 2) : FreeAlgebra R (X₀ ⊕ X₁) →ₗ[R] ↥(freeAlgGrading R X₀ X₁ i) :=
    (freeAlgProj R X₀ X₁ i).codRestrict (freeAlgGrading R X₀ X₁ i) (freeAlgProj_mem R X₀ X₁ i)
  let _ : DirectSum.Decomposition (freeAlgGrading R X₀ X₁) :=
    DirectSum.Decomposition.ofLinearMap (freeAlgGrading R X₀ X₁)
      ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeAlgGrading R X₀ X₁ i)) 0).comp (p 0) +
        (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(freeAlgGrading R X₀ X₁ i)) 1).comp (p 1))
      (LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply, p]
        exact freeAlgProj_zero_add_one R X₀ X₁ f)
      (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
          LinearMap.id_apply]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h0 : p 0 (y : FreeAlgebra R (X₀ ⊕ X₁)) = y :=
            Subtype.ext (freeAlgProj_of_mem y.2)
          have h1 : p 1 (y : FreeAlgebra R (X₀ ⊕ X₁)) = 0 :=
            Subtype.ext (freeAlgProj_of_mem_ne y.2 (by decide))
          rw [h0, h1, map_zero, add_zero]
        · have h0 : p 0 (y : FreeAlgebra R (X₀ ⊕ X₁)) = 0 :=
            Subtype.ext (freeAlgProj_of_mem_ne y.2 (by decide))
          have h1 : p 1 (y : FreeAlgebra R (X₀ ⊕ X₁)) = y :=
            Subtype.ext (freeAlgProj_of_mem y.2)
          rw [h0, h1, map_zero, zero_add])
  exact DirectSum.Decomposition.isInternal (freeAlgGrading R X₀ X₁)

private lemma gradedMonoidFreeAlgGrading (R X₀ X₁ : Type*) [CommRing R] :
    SetLike.GradedMonoid (freeAlgGrading R X₀ X₁) where
  one_mem w hw := by
    classical
    rw [map_one, MonoidAlgebra.one_def, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hw
    split_ifs at hw with h
    · subst h; exact freeMonoidParity_one
    · exact absurd rfl hw
  mul_mem {i j a b} ha hb w hw := by
    classical
    rw [map_mul, Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
    obtain ⟨w₁, hw₁, hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    obtain ⟨w₂, hw₂, hw''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'
    dsimp only at hw''
    split_ifs at hw'' with hmul
    · subst hmul
      rw [freeMonoidParity_mul, ha w₁ hw₁, hb w₂ hw₂]
    · exact absurd rfl hw''

@[instance_reducible]
private noncomputable def gradedAlgebraFreeAlgGrading (R X₀ X₁ : Type*) [CommRing R] :
    GradedAlgebra (freeAlgGrading R X₀ X₁) :=
  let _ := gradedMonoidFreeAlgGrading R X₀ X₁
  (isInternalFreeAlgGrading R X₀ X₁).gradedAlgebra

private lemma equiv_ι_eq_single {R X : Type*} [CommRing R] (x : X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (FreeAlgebra.ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := by
  simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]

private lemma ι_inl_mem_freeAlgGrading (R : Type*) {X₀ X₁ : Type*} [CommRing R] (x : X₀) :
    FreeAlgebra.ι R (Sum.inl x : X₀ ⊕ X₁) ∈ freeAlgGrading R X₀ X₁ 0 := by
  classical
  intro w hw
  rw [equiv_ι_eq_single, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h; exact freeMonoidParity_of_inl x
  · exact absurd rfl hw

private lemma ι_inr_mem_freeAlgGrading (R : Type*) {X₀ X₁ : Type*} [CommRing R] (y : X₁) :
    FreeAlgebra.ι R (Sum.inr y : X₀ ⊕ X₁) ∈ freeAlgGrading R X₀ X₁ 1 := by
  classical
  intro w hw
  rw [equiv_ι_eq_single, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h; exact freeMonoidParity_of_inr y
  · exact absurd rfl hw

private noncomputable def toFreeAlgebraHom (R X₀ X₁ : Type*) [CommRing R] :
    let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
    let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
    LieSuperalgebra.Hom R (freeLieSuperGrading R X₀ X₁) (freeAlgGrading R X₀ X₁) :=
  let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
  let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
  FreeLieSuperalgebra.lift
    (fun x ↦ ⟨FreeAlgebra.ι R (Sum.inl x), ι_inl_mem_freeAlgGrading R x⟩)
    (fun y ↦ ⟨FreeAlgebra.ι R (Sum.inr y), ι_inr_mem_freeAlgGrading R y⟩)

/-- Canonical `R`-linear map from `LieSuperalgebra.FreeLieSuperalgebra R X₀ X₁` into
`FreeAlgebra R (X₀ ⊕ X₁)` sending the superbracket of homogeneous elements to their
supercommutator. -/
noncomputable def toFreeAlgebra (R : Type*) {X₀ X₁ : Type*} [CommRing R] :
    FreeLieSuperalgebra R X₀ X₁ →ₗ[R] FreeAlgebra R (X₀ ⊕ X₁) :=
  let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
  let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
  (toFreeAlgebraHom R X₀ X₁).toLinearMap

@[simp]
theorem toFreeAlgebra_ofEven (R : Type*) {X₀ X₁ : Type*} [CommRing R] (x : X₀) :
    toFreeAlgebra R (FreeLieSuperalgebra.ofEven R (X₁ := X₁) x) =
      FreeAlgebra.ι R (Sum.inl x) := by
  let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
  let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
  exact FreeLieSuperalgebra.lift_ofEven_apply _ _ x

@[simp]
theorem toFreeAlgebra_ofOdd (R : Type*) {X₀ X₁ : Type*} [CommRing R] (y : X₁) :
    toFreeAlgebra R (FreeLieSuperalgebra.ofOdd R (X₀ := X₀) y) =
      FreeAlgebra.ι R (Sum.inr y) := by
  let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
  let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
  exact FreeLieSuperalgebra.lift_ofOdd_apply _ _ y

theorem toFreeAlgebra_bracket {R X₀ X₁ : Type*} [CommRing R] {i j : ZMod 2}
    {u v : FreeLieSuperalgebra R X₀ X₁}
    (hu : u ∈ freeLieSuperGrading R X₀ X₁ i) (hv : v ∈ freeLieSuperGrading R X₀ X₁ j) :
    toFreeAlgebra R (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) u v) =
      supercommutator i j (toFreeAlgebra R u) (toFreeAlgebra R v) := by
  let _ := gradedAlgebraFreeAlgGrading R X₀ X₁
  let _ := LieSuperalgebra.ofGradedAlgebra (freeAlgGrading R X₀ X₁)
  change (toFreeAlgebraHom R X₀ X₁)
      (LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) u v) =
    supercommutator i j (toFreeAlgebraHom R X₀ X₁ u) (toFreeAlgebraHom R X₀ X₁ v)
  rw [(toFreeAlgebraHom R X₀ X₁).map_bracket u v]
  exact LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (freeAlgGrading R X₀ X₁)
    ((toFreeAlgebraHom R X₀ X₁).map_mem_grading hu)
    ((toFreeAlgebraHom R X₀ X₁).map_mem_grading hv)

/-- Iterated adjoint action `(ad e₀)^k(e₁)` in `LieSuperalgebra.FreeLieSuperalgebra R X₀ X₁`. -/
noncomputable def adPow {R X₀ X₁ : Type*} [CommRing R]
    (e₀ e₁ : FreeLieSuperalgebra R X₀ X₁) : ℕ → FreeLieSuperalgebra R X₀ X₁
  | 0 => e₁
  | k + 1 => LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) e₀ (adPow e₀ e₁ k)

@[simp]
theorem adPow_zero {R X₀ X₁ : Type*} [CommRing R] (e₀ e₁ : FreeLieSuperalgebra R X₀ X₁) :
    adPow e₀ e₁ 0 = e₁ := by rfl

@[simp]
theorem adPow_succ {R X₀ X₁ : Type*} [CommRing R] (e₀ e₁ : FreeLieSuperalgebra R X₀ X₁)
    (k : ℕ) :
    adPow e₀ e₁ (k + 1) =
      LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) e₀ (adPow e₀ e₁ k) := by rfl

theorem adPow_mem_freeGrading {R X₀ X₁ : Type*} [CommRing R] {i j : ZMod 2}
    {e₀ e₁ : FreeLieSuperalgebra R X₀ X₁}
    (h₀ : e₀ ∈ freeLieSuperGrading R X₀ X₁ i)
    (h₁ : e₁ ∈ freeLieSuperGrading R X₀ X₁ j) (k : ℕ) :
    adPow e₀ e₁ k ∈ freeLieSuperGrading R X₀ X₁ (k • i + j) := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [adPow_succ, show (k + 1) • i + j = i + (k • i + j) by rw [succ_nsmul]; abel]
    exact bracket_mem_grading h₀ ih

private lemma proj_bracket {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (i : ZMod 2) (u v : L) :
    proj ℒ i (LieSuperalgebra.bracket ℒ u v) =
      LieSuperalgebra.bracket ℒ (proj ℒ 0 u) (proj ℒ i v) +
        LieSuperalgebra.bracket ℒ (proj ℒ 1 u) (proj ℒ (i + 1) v) := by
  have hterm : ∀ (p q : ZMod 2) (a b : L), a ∈ ℒ p → b ∈ ℒ q →
      proj ℒ i (LieSuperalgebra.bracket ℒ a b) =
        if p + q = i then LieSuperalgebra.bracket ℒ a b else 0 := fun p q a b ha hb ↦ by
    split_ifs with h
    · exact proj_of_mem_same ℒ (h ▸ bracket_mem_grading ha hb)
    · exact proj_of_mem_ne ℒ (bracket_mem_grading ha hb) h
  conv_lhs => rw [← proj_zero_add_proj_one ℒ u, ← proj_zero_add_proj_one ℒ v]
  simp only [map_add, LinearMap.add_apply]
  rw [hterm 0 0 _ _ (proj_mem ℒ 0 u) (proj_mem ℒ 0 v),
    hterm 0 1 _ _ (proj_mem ℒ 0 u) (proj_mem ℒ 1 v),
    hterm 1 0 _ _ (proj_mem ℒ 1 u) (proj_mem ℒ 0 v),
    hterm 1 1 _ _ (proj_mem ℒ 1 u) (proj_mem ℒ 1 v)]
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]
  abel

private lemma proj_mem_lowerCentralSeries {R X₀ X₁ : Type*} [CommRing R] :
    ∀ (k : ℕ) {u : FreeLieSuperalgebra R X₀ X₁},
      u ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 1) →
      ∀ i : ZMod 2, proj (freeLieSuperGrading R X₀ X₁) i u ∈
        lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 1)
  | 0, _, _, _ => by rw [lowerCentralSeries_one]; exact trivial
  | k + 1, u, hu, i => by
    have hmem : ∀ z ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2),
        ∀ j : ZMod 2, proj (freeLieSuperGrading R X₀ X₁) j z ∈
          lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2) := by
      intro z hz
      rw [lowerCentralSeries_add_one (freeLieSuperGrading R X₀ X₁) (k + 1) (Nat.succ_pos k),
        bracketSubmodule_def] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, b, _, rfl⟩ j
        rw [proj_bracket,
          lowerCentralSeries_add_one (freeLieSuperGrading R X₀ X₁) (k + 1) (Nat.succ_pos k),
          bracketSubmodule_def]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.subset_span ⟨proj (freeLieSuperGrading R X₀ X₁) 0 a,
            proj_mem_lowerCentralSeries k ha 0,
            proj (freeLieSuperGrading R X₀ X₁) j b, trivial, rfl⟩
        · exact Submodule.subset_span ⟨proj (freeLieSuperGrading R X₀ X₁) 1 a,
            proj_mem_lowerCentralSeries k ha 1,
            proj (freeLieSuperGrading R X₀ X₁) (j + 1) b, trivial, rfl⟩
      · intro _; rw [map_zero]; exact zero_mem _
      · intro x y _ _ hx hy j; rw [map_add]; exact Submodule.add_mem _ (hx j) (hy j)
      · intro r x _ hx j; rw [map_smul]; exact Submodule.smul_mem _ r (hx j)
    exact hmem u hu i

private lemma bracket_mem_lowerCentralSeries_succ {R X₀ X₁ : Type*} [CommRing R]
    (k : ℕ) (e₀ : FreeLieSuperalgebra R X₀ X₁) {u : FreeLieSuperalgebra R X₀ X₁}
    (hu : u ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 1)) :
    LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) e₀ u ∈
      lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2) := by
  have hhom : ∀ (p q : ZMod 2),
      LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁)
          (proj (freeLieSuperGrading R X₀ X₁) p e₀) (proj (freeLieSuperGrading R X₀ X₁) q u) ∈
        lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2) := by
    intro p q
    have hp : proj (freeLieSuperGrading R X₀ X₁) p e₀ ∈ freeLieSuperGrading R X₀ X₁ p :=
      proj_mem _ p e₀
    have hq : proj (freeLieSuperGrading R X₀ X₁) q u ∈ freeLieSuperGrading R X₀ X₁ q :=
      proj_mem _ q u
    have hgen : LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁)
          (proj (freeLieSuperGrading R X₀ X₁) q u) (proj (freeLieSuperGrading R X₀ X₁) p e₀) ∈
        lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 2) := by
      rw [lowerCentralSeries_add_one (freeLieSuperGrading R X₀ X₁) (k + 1) (Nat.succ_pos k),
        bracketSubmodule_def]
      exact Submodule.subset_span ⟨proj (freeLieSuperGrading R X₀ X₁) q u,
        proj_mem_lowerCentralSeries k hu q,
        proj (freeLieSuperGrading R X₀ X₁) p e₀, trivial, rfl⟩
    rw [LieSuperalgebra.bracket_skew hp hq]
    rcases Int.units_eq_one_or (koszulSign p q) with hc | hc
    · rw [hc, one_smul]; exact Submodule.neg_mem _ hgen
    · rw [hc, Units.neg_smul, one_smul, neg_neg]; exact hgen
  have hdecomp : LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁) e₀ u =
      LieSuperalgebra.bracket (freeLieSuperGrading R X₀ X₁)
        (proj (freeLieSuperGrading R X₀ X₁) 0 e₀ + proj (freeLieSuperGrading R X₀ X₁) 1 e₀)
        (proj (freeLieSuperGrading R X₀ X₁) 0 u + proj (freeLieSuperGrading R X₀ X₁) 1 u) := by
    rw [proj_zero_add_proj_one, proj_zero_add_proj_one]
  rw [hdecomp]
  simp only [map_add, LinearMap.add_apply]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (hhom 0 0) (hhom 1 0))
    (Submodule.add_mem _ (hhom 0 1) (hhom 1 1))

theorem adPow_mem_lowerCentralSeries {R X₀ X₁ : Type*} [CommRing R]
    (e₀ e₁ : FreeLieSuperalgebra R X₀ X₁) (k : ℕ) :
    adPow e₀ e₁ k ∈ lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 1) := by
  induction k with
  | zero => rw [lowerCentralSeries_one]; exact trivial
  | succ k ih =>
    rw [adPow_succ]
    exact bracket_mem_lowerCentralSeries_succ k e₀ ih

private lemma coeff_single_mul_freeMonoid {R X : Type*} [CommRing R]
    (g h : FreeMonoid X) (a : MonoidAlgebra R (FreeMonoid X)) :
    (MonoidAlgebra.single g (1 : R) * a).coeff (g * h) = a.coeff h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [mul_add, ha₁, ha₂]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single]
    by_cases hm : m = h
    · subst hm; simp
    · have hgm : g * h ≠ g * m := by
        intro heq
        have hlist := congrArg FreeMonoid.toList heq
        simp only [FreeMonoid.toList_mul] at hlist
        have h2 := congrArg FreeMonoid.ofList (List.append_cancel_left hlist)
        exact hm (by simpa using h2.symm)
      rw [Finsupp.single_eq_of_ne hgm, Finsupp.single_eq_of_ne (Ne.symm hm)]

private lemma coeff_mul_single_of_ne_last {R X : Type*} [CommRing R]
    {x₀ x₁ : X} (hne : x₀ ≠ x₁) (w : FreeMonoid X)
    (a : MonoidAlgebra R (FreeMonoid X)) :
    (a * MonoidAlgebra.single (FreeMonoid.of x₀) (1 : R)).coeff (w * FreeMonoid.of x₁) = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [add_mul, ha₁, ha₂]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single]
    have hne' : w * FreeMonoid.of x₁ ≠ m * FreeMonoid.of x₀ := by
      intro heq
      have hlist := congrArg (fun u : FreeMonoid X ↦ (FreeMonoid.toList u).reverse.head?) heq
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append,
        List.reverse_singleton, List.cons_append, List.nil_append, List.head?_cons] at hlist
      exact hne (Option.some.inj hlist.symm)
    exact Finsupp.single_eq_of_ne hne'

private noncomputable def freeAlgToMonoidAlg (R : Type*) {X : Type*} [CommRing R] :
    FreeAlgebra R X →ₐ[R] MonoidAlgebra R (FreeMonoid X) :=
  FreeAlgebra.lift R fun x : X ↦ MonoidAlgebra.single (FreeMonoid.of x) (1 : R)

private lemma gen_mem_freeGrading {R X₀ X₁ : Type*} [CommRing R] (x : X₀ ⊕ X₁) :
    Sum.elim (FreeLieSuperalgebra.ofEven R (X₁ := X₁))
        (FreeLieSuperalgebra.ofOdd R (X₀ := X₀)) x ∈
      freeLieSuperGrading R X₀ X₁ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x) := by
  rcases x with a | b
  · exact FreeLieSuperalgebra.ofEven_mem_grading R a
  · exact FreeLieSuperalgebra.ofOdd_mem_grading R b

private lemma toFreeAlgebra_gen {R X₀ X₁ : Type*} [CommRing R] (x : X₀ ⊕ X₁) :
    toFreeAlgebra R
        (Sum.elim (FreeLieSuperalgebra.ofEven R (X₁ := X₁))
          (FreeLieSuperalgebra.ofOdd R (X₀ := X₀)) x) =
      FreeAlgebra.ι R x := by
  rcases x with a | b
  · exact toFreeAlgebra_ofEven R a
  · exact toFreeAlgebra_ofOdd R b

private lemma coeff_freeAlgToMonoidAlg_adPow {R X₀ X₁ : Type*} [CommRing R]
    {x₀ x₁ : X₀ ⊕ X₁} (hne : x₀ ≠ x₁) (k : ℕ) :
    let gen : X₀ ⊕ X₁ → FreeLieSuperalgebra R X₀ X₁ :=
      Sum.elim (FreeLieSuperalgebra.ofEven R) (FreeLieSuperalgebra.ofOdd R)
    (freeAlgToMonoidAlg R
      (toFreeAlgebra R (adPow (gen x₀) (gen x₁) k))).coeff
        ((FreeMonoid.of x₀) ^ k * FreeMonoid.of x₁) = 1 := by
  intro gen
  induction k with
  | zero =>
    simp [adPow_zero, gen, toFreeAlgebra_gen, freeAlgToMonoidAlg, MonoidAlgebra.coeff_single]
  | succ k ih =>
    have h0 : gen x₀ ∈ freeLieSuperGrading R X₀ X₁ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₀) :=
      gen_mem_freeGrading x₀
    have hk : adPow (gen x₀) (gen x₁) k ∈
        freeLieSuperGrading R X₀ X₁
          (k • Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₀ +
            Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₁) :=
      adPow_mem_freeGrading h0 (gen_mem_freeGrading x₁) k
    have hι : freeAlgToMonoidAlg R (FreeAlgebra.ι R x₀) =
        MonoidAlgebra.single (FreeMonoid.of x₀) (1 : R) := by simp [freeAlgToMonoidAlg]
    have hpow : (FreeMonoid.of x₀) ^ (k + 1) * FreeMonoid.of x₁ =
        FreeMonoid.of x₀ * ((FreeMonoid.of x₀) ^ k * FreeMonoid.of x₁) := by
      rw [pow_succ', mul_assoc]
    have hright :
        (freeAlgToMonoidAlg R (toFreeAlgebra R (adPow (gen x₀) (gen x₁) k)) *
          MonoidAlgebra.single (FreeMonoid.of x₀) (1 : R)).coeff
            ((FreeMonoid.of x₀) ^ (k + 1) * FreeMonoid.of x₁) = 0 :=
      coeff_mul_single_of_ne_last hne ((FreeMonoid.of x₀) ^ (k + 1)) _
    rw [adPow_succ, toFreeAlgebra_bracket h0 hk, toFreeAlgebra_gen, supercommutator_def]
    rcases Int.units_eq_one_or
      (koszulSign (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₀)
        (k • Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₀ +
          Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x₁)) with hc | hc
    · rw [hc, one_smul, map_sub, map_mul (freeAlgToMonoidAlg R),
        map_mul (freeAlgToMonoidAlg R), hι, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        hright, sub_zero, hpow, coeff_single_mul_freeMonoid, ih]
    · rw [hc, Units.neg_smul, one_smul, sub_neg_eq_add, map_add,
        map_mul (freeAlgToMonoidAlg R), map_mul (freeAlgToMonoidAlg R), hι,
        MonoidAlgebra.coeff_add, Finsupp.add_apply, hright, add_zero, hpow,
        coeff_single_mul_freeMonoid, ih]

theorem adPow_ne_zero {R X₀ X₁ : Type*} [CommRing R] [Nontrivial R]
    {x₀ x₁ : X₀ ⊕ X₁} (hne : x₀ ≠ x₁) (k : ℕ) :
    let gen : X₀ ⊕ X₁ → FreeLieSuperalgebra R X₀ X₁ :=
      Sum.elim (FreeLieSuperalgebra.ofEven R) (FreeLieSuperalgebra.ofOdd R)
    adPow (gen x₀) (gen x₁) k ≠ 0 := by
  intro gen hzero
  have h1 := coeff_freeAlgToMonoidAlg_adPow (R := R) hne k
  dsimp only at h1
  rw [hzero, map_zero, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h1
  exact zero_ne_one h1

theorem lowerCentralSeries_freeLieSuperGrading_ne_bot {R X₀ X₁ : Type*} [CommRing R]
    [Nontrivial R] {x₀ x₁ : X₀ ⊕ X₁} (hne : x₀ ≠ x₁) (k : ℕ) :
    lowerCentralSeries (freeLieSuperGrading R X₀ X₁) (k + 1) ≠ ⊥ := by
  intro hbot
  let gen : X₀ ⊕ X₁ → FreeLieSuperalgebra R X₀ X₁ :=
    Sum.elim (FreeLieSuperalgebra.ofEven R) (FreeLieSuperalgebra.ofOdd R)
  have hmem : adPow (gen x₀) (gen x₁) k ∈ (⊥ : Submodule R (FreeLieSuperalgebra R X₀ X₁)) :=
    hbot ▸ adPow_mem_lowerCentralSeries (gen x₀) (gen x₁) k
  exact adPow_ne_zero hne k ((Submodule.mem_bot R).mp hmem)

end FreeAlgebraMap

end FreeLieSuperExt

end Papers.arxiv_2309_05415
