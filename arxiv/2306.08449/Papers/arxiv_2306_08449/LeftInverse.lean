module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Papers.arxiv_2306_08449.TensorBraiding

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Tactic.Linarith

/-!
# Left Inverses, Kadison–Schwarz, and Faithfulness on $Z^1_c(\mathcal{A}_K)$

Formalization of the first part of Section 3.6 (`main.tex` lines `2156–2185`): positivity in
endomorphism $C^*$-algebras, left inverses, positive/normalized/standard left inverses, finite
statistics, the Kadison–Schwarz inequality, faithfulness, and the projection cardinality bound of
*Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology*
(`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `instCStarAlgebraIntertwiner`, `instPartialOrderIntertwiner`, `instStarOrderedRingIntertwiner`
* `Intertwiner.IsPositive`, `Intertwiner.isPositive_iff_exists_star_comp_self`,
  `Intertwiner.isPositive_iff_forall_app_nonneg`
* `LeftInverse`, `LeftInverse.IsPositive`, `LeftInverse.IsNormalized`, `LeftInverse.IsStandard`,
  `CovariantCocycle.HasFiniteStatistics`, `unitLeftInverse`, `strictSimpleLeftInverse`
* `LeftInverse.kadison_schwarz`, `LeftInverse.IsStandard.eq_zero_of_map_star_comp_self`,
  `LeftInverse.map_conj_braiding`, `LeftInverse.IsStandard.exists_proj_scalar_ge`,
  `LeftInverse.IsStandard.card_orthogonal_projections_le`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open CategoryTheory
open scoped Papers.arxiv_2306_08449 CStarAlgebra

universe uK uP uH

/-! ### Positivity in endomorphism $C^*$-algebras and left inverses (§3.6) -/

section PositivityAndLeftInverses
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- `NormedRing` structure on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instNormedRingIntertwiner (Y : CovariantCocycle net) :
    NormedRing (Intertwiner Y Y) :=
  { instNormedAddCommGroupIntertwiner (X := Y) (Y := Y) with
    mul := Intertwiner.comp
    mul_assoc := Intertwiner.comp_assoc
    one := Intertwiner.id Y
    one_mul := Intertwiner.id_comp
    mul_one := Intertwiner.comp_id
    left_distrib := Intertwiner.comp_add
    right_distrib := Intertwiner.add_comp
    zero_mul := Intertwiner.zero_comp
    mul_zero := Intertwiner.comp_zero
    natCast := fun n => (n : ℂ) • Intertwiner.id Y
    natCast_zero := by simp
    natCast_succ := fun n => by simp [add_smul]; rfl
    intCast := fun n => (n : ℂ) • Intertwiner.id Y
    intCast_ofNat := fun n => by simp; rfl
    intCast_negSucc := fun n => by
      change (Int.negSucc n : ℂ) • Intertwiner.id Y = -(((n + 1 : ℕ) : ℂ) • Intertwiner.id Y)
      rw [Int.cast_negSucc, neg_smul]
    norm_mul_le := Intertwiner.norm_comp_le }

/-- `StarRing` structure on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instStarRingIntertwiner (Y : CovariantCocycle net) :
    StarRing (Intertwiner Y Y) where
  star := Intertwiner.star
  star_involutive := Intertwiner.star_involutive
  star_mul := Intertwiner.star_comp
  star_add := Intertwiner.star_add

/-- `CStarRing` structure on endomorphism intertwiners `(Y, Y)`. -/
instance instCStarRingIntertwiner (Y : CovariantCocycle net) :
    CStarRing (Intertwiner Y Y) where
  norm_mul_self_le f := by
    change ‖f‖ * ‖f‖ ≤ ‖f.star.comp f‖
    rw [Intertwiner.norm_star_comp_self, sq]

/-- `NormedAlgebra ℂ` structure on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instNormedAlgebraIntertwiner (Y : CovariantCocycle net) :
    NormedAlgebra ℂ (Intertwiner Y Y) :=
  { Algebra.ofModule (fun c f g => Intertwiner.smul_comp c f g)
      (fun c f g => Intertwiner.comp_smul c f g) with
    norm_smul_le := norm_smul_le }

/-- `StarModule ℂ` structure on endomorphism intertwiners `(Y, Y)`. -/
instance instStarModuleIntertwiner (Y : CovariantCocycle net) :
    StarModule ℂ (Intertwiner Y Y) where
  star_smul := Intertwiner.star_smul

/-- Unital `CStarAlgebra` structure on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instCStarAlgebraIntertwiner (Y : CovariantCocycle net) :
    CStarAlgebra (Intertwiner Y Y) where

/-- Spectral partial order on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instPartialOrderIntertwiner (Y : CovariantCocycle net) :
    PartialOrder (Intertwiner Y Y) :=
  CStarAlgebra.spectralOrder (Intertwiner Y Y)

/-- `StarOrderedRing` structure on endomorphism intertwiners `(Y, Y)`. -/
noncomputable instance instStarOrderedRingIntertwiner (Y : CovariantCocycle net) :
    StarOrderedRing (Intertwiner Y Y) :=
  CStarAlgebra.spectralOrderedRing (Intertwiner Y Y)

@[simp] theorem Intertwiner.end_one_eq_id (Y : CovariantCocycle net) :
    (1 : Intertwiner Y Y) = Intertwiner.id Y := rfl
@[simp] theorem Intertwiner.end_mul_eq_comp {Y : CovariantCocycle net} (s t : Intertwiner Y Y) :
    s * t = s.comp t := rfl
@[simp] theorem Intertwiner.end_star_eq_star {Y : CovariantCocycle net} (t : Intertwiner Y Y) :
    Star.star t = t.star := rfl

theorem Intertwiner.comp_sum {ι : Type*} (s : Finset ι) {X Y Z : CovariantCocycle net}
    (a : Intertwiner Y Z) (f : ι → Intertwiner X Y) :
    a.comp (∑ i ∈ s, f i) = ∑ i ∈ s, a.comp (f i) :=
  (covariantCocycleCStarCategory net).comp_sum s a f

theorem Intertwiner.sum_comp {ι : Type*} (s : Finset ι) {X Y Z : CovariantCocycle net}
    (f : ι → Intertwiner Y Z) (a : Intertwiner X Y) :
    (∑ i ∈ s, f i).comp a = ∑ i ∈ s, (f i).comp a :=
  (covariantCocycleCStarCategory net).sum_comp s f a

theorem Intertwiner.star_sum {ι : Type*} (s : Finset ι) {X Y : CovariantCocycle net}
    (f : ι → Intertwiner X Y) : (∑ i ∈ s, f i).star = ∑ i ∈ s, (f i).star :=
  (covariantCocycleCStarCategory net).starHom_sum s f

theorem Intertwiner.tensor_sum_left {ι : Type*} (s : Finset ι)
    {X Y Z L : CovariantCocycle net} (f : ι → Intertwiner X Y) (b : Intertwiner Z L) :
    (∑ i ∈ s, f i).tensor b = ∑ i ∈ s, (f i).tensor b :=
  Intertwiner.ext (funext fun a => by simp [Intertwiner.sum_app, Finset.sum_mul])

theorem Intertwiner.tensor_sum_right {ι : Type*} (s : Finset ι)
    {X Y Z L : CovariantCocycle net} (a : Intertwiner X Y) (f : ι → Intertwiner Z L) :
    a.tensor (∑ i ∈ s, f i) = ∑ i ∈ s, a.tensor (f i) := by
  refine Intertwiner.ext (funext fun o => ?_)
  simp only [Intertwiner.tensor_app, Intertwiner.sum_app]
  have hr : X.rhoAt o o (∑ i ∈ s, (f i).app o) = ∑ i ∈ s, X.rhoAt o o ((f i).app o) := by
    simp only [← X.rhoAtStarAlgHom_apply o o]; exact map_sum _ _ s
  rw [hr, Finset.mul_sum]

/-- An endomorphism `t ∈ (Y, Y)` is positive if `0 ≤ t` in `(Y, Y)`. -/
def Intertwiner.IsPositive {Y : CovariantCocycle net} (t : Intertwiner Y Y) : Prop :=
  (0 : Intertwiner Y Y) ≤ t

theorem Intertwiner.isPositive_def {Y : CovariantCocycle net} (t : Intertwiner Y Y) :
    t.IsPositive = ((0 : Intertwiner Y Y) ≤ t) := rfl

@[simp] theorem Intertwiner.isPositive_iff {Y : CovariantCocycle net} (t : Intertwiner Y Y) :
    t.IsPositive ↔ (0 : Intertwiner Y Y) ≤ t := Iff.rfl

/-- Evaluation map `t ↦ t_o` as a non-unital `⋆`-algebra homomorphism on `(Y, Y)`. -/
def Intertwiner.evalStarAlgHom (Y : CovariantCocycle net) (o : K) :
    Intertwiner Y Y →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun s := s.app o
  map_zero' := Intertwiner.zero_app o
  map_add' s₁ s₂ := Intertwiner.add_app s₁ s₂ o
  map_smul' c s := Intertwiner.smul_app c s o
  map_mul' s₁ s₂ := Intertwiner.comp_app s₁ s₂ o
  map_star' s := Intertwiner.star_app s o

@[simp] theorem Intertwiner.evalStarAlgHom_apply (Y : CovariantCocycle net) (o : K)
    (s : Intertwiner Y Y) : Intertwiner.evalStarAlgHom Y o s = s.app o := rfl

theorem Intertwiner.evalStarAlgHom_injective (Y : CovariantCocycle net) (o : K) :
    Function.Injective (Intertwiner.evalStarAlgHom Y o) := fun _ _ h => Intertwiner.ext_at o h

namespace Intertwiner

theorem isPositive_zero {Y : CovariantCocycle net} : (0 : Intertwiner Y Y).IsPositive :=
  le_rfl

theorem isPositive_star_comp_self {Y Z : CovariantCocycle net} (s : Intertwiner Y Z) :
    (s.star.comp s).IsPositive := by
  let o : K := CausalPoset.nonempty.some
  exact (NonUnitalStarAlgHom.map_le_map_iff (evalStarAlgHom Y o)
    (evalStarAlgHom_injective Y o) (x := (0 : Intertwiner Y Y)) (y := s.star.comp s)).mp
    (by rw [map_zero]; exact star_mul_self_nonneg (s.app o))

theorem isPositive_comp_star_self {Y Z : CovariantCocycle net} (s : Intertwiner Z Y) :
    (s.comp s.star).IsPositive := by
  simpa using isPositive_star_comp_self s.star

theorem isPositive_id (Y : CovariantCocycle net) : (Intertwiner.id Y).IsPositive := by
  simpa using isPositive_star_comp_self (Intertwiner.id Y)

theorem isPositive_iff_exists_star_comp_self {Y : CovariantCocycle net} (t : Intertwiner Y Y) :
    t.IsPositive ↔ ∃ s : Intertwiner Y Y, t = s.star.comp s := by
  refine ⟨fun ht => ?_, fun ⟨s, hs⟩ => hs ▸ isPositive_star_comp_self s⟩
  let s : Intertwiner Y Y := CFC.sqrt t
  have hs_sa : s.star = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg t)).star_eq
  exact ⟨s, by rw [hs_sa]; exact (CFC.sqrt_mul_sqrt_self t ht).symm⟩

theorem isPositive_iff_app_nonneg {Y : CovariantCocycle net} (t : Intertwiner Y Y) (o : K) :
    t.IsPositive ↔ 0 ≤ t.app o := by
  have h := NonUnitalStarAlgHom.map_le_map_iff (evalStarAlgHom Y o)
    (evalStarAlgHom_injective Y o) (x := (0 : Intertwiner Y Y)) (y := t)
  rw [map_zero, evalStarAlgHom_apply] at h
  exact h.symm

theorem isPositive_iff_forall_app_nonneg {Y : CovariantCocycle net} (t : Intertwiner Y Y) :
    t.IsPositive ↔ ∀ o : K, 0 ≤ t.app o :=
  ⟨fun ht o => (isPositive_iff_app_nonneg t o).mp ht,
   fun h => (isPositive_iff_app_nonneg t CausalPoset.nonempty.some).mpr
     (h CausalPoset.nonempty.some)⟩

theorem IsPositive.star_eq {Y : CovariantCocycle net} {t : Intertwiner Y Y} (ht : t.IsPositive) :
    t.star = t := (IsSelfAdjoint.of_nonneg (x := t) ht).star_eq

theorem IsPositive.add {Y : CovariantCocycle net} {t₁ t₂ : Intertwiner Y Y}
    (h₁ : t₁.IsPositive) (h₂ : t₂.IsPositive) : (t₁ + t₂).IsPositive := add_nonneg h₁ h₂

theorem IsPositive.smul_of_nonneg {Y : CovariantCocycle net} {c : ℝ} (hc : 0 ≤ c)
    {t : Intertwiner Y Y} (ht : t.IsPositive) : ((c : ℂ) • t).IsPositive := by
  obtain ⟨s, rfl⟩ := (isPositive_iff_exists_star_comp_self t).mp ht
  refine (isPositive_iff_exists_star_comp_self _).mpr ⟨(Real.sqrt c : ℂ) • s, ?_⟩
  have hst : Star.star (Real.sqrt c : ℂ) = (Real.sqrt c : ℂ) := Complex.conj_ofReal _
  rw [star_smul, hst, smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hc]

theorem IsPositive.conj {Y Z : CovariantCocycle net} (s : Intertwiner Z Y)
    {t : Intertwiner Y Y} (ht : t.IsPositive) : (s.star.comp (t.comp s)).IsPositive := by
  obtain ⟨a, rfl⟩ := (isPositive_iff_exists_star_comp_self t).mp ht
  have heq : s.star.comp ((a.star.comp a).comp s) = (a.comp s).star.comp (a.comp s) := by
    simp [Intertwiner.comp_assoc]
  rw [heq]; exact isPositive_star_comp_self (a.comp s)

theorem conj_le_conj {Y Z : CovariantCocycle net} (s : Intertwiner Z Y)
    {t₁ t₂ : Intertwiner Y Y} (h : t₁ ≤ t₂) :
    s.star.comp (t₁.comp s) ≤ s.star.comp (t₂.comp s) := by
  rw [← sub_nonneg] at h ⊢
  have hsub : s.star.comp (t₂.comp s) - s.star.comp (t₁.comp s) =
      s.star.comp ((t₂ - t₁).comp s) := by
    rw [Intertwiner.sub_comp, Intertwiner.comp_sub]
  rw [hsub]
  exact IsPositive.conj s h

theorem norm_le_norm_of_le {Y : CovariantCocycle net} {t₁ t₂ : Intertwiner Y Y}
    (h₀ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : ‖t₁‖ ≤ ‖t₂‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h₀

theorem id_ne_zero [Nontrivial H] (Y : CovariantCocycle net) : Intertwiner.id Y ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun s => s.app CausalPoset.nonempty.some) h)

theorem smul_id_injective [Nontrivial H] (Y : CovariantCocycle net) :
    Function.Injective (fun c : ℂ => c • Intertwiner.id Y) := by
  intro c₁ c₂ h; obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  simpa [hξ] using congrArg (fun T : H →L[ℂ] H => T ξ)
    (congrArg (fun s => s.app CausalPoset.nonempty.some) h)

theorem ofReal_smul_nonneg_imp {Y : CovariantCocycle net} {t : Intertwiner Y Y}
    (ht : t.IsPositive) (hne : t ≠ 0) {r : ℝ} (hrt : ((r : ℂ) • t).IsPositive) : 0 ≤ r := by
  by_contra hr_neg
  have hr_lt : r < 0 := lt_of_not_ge hr_neg
  have hneg : ((-r : ℝ) : ℂ) • t ≥ (0 : Intertwiner Y Y) :=
    IsPositive.smul_of_nonneg (neg_pos.mpr hr_lt).le ht
  have hsum : ((r : ℂ) • t) + (((-r : ℝ) : ℂ) • t) = 0 := by
    rw [← add_smul, Complex.ofReal_neg, add_neg_cancel, zero_smul]
  have hle0 : (r : ℂ) • t ≤ 0 := by
    have := add_le_add_left hneg ((r : ℂ) • t)
    rwa [zero_add, add_comm, hsum] at this
  have hzero : (r : ℂ) • t = 0 := le_antisymm hle0 hrt
  exact hne ((smul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hr_lt.ne))

theorem ofReal_smul_id_isPositive_iff [Nontrivial H] (Y : CovariantCocycle net) (r : ℝ) :
    ((r : ℂ) • Intertwiner.id Y).IsPositive ↔ 0 ≤ r :=
  ⟨ofReal_smul_nonneg_imp (isPositive_id Y) (id_ne_zero Y),
   fun hr => IsPositive.smul_of_nonneg hr (isPositive_id Y)⟩

end Intertwiner

/-- A left inverse `φ` of a covariant 1-cocycle `X` (`main.tex:2156–2166`). -/
@[ext]
structure LeftInverse (X : CovariantCocycle net) where
  /-- Family of complex-linear maps `φ_{Z, Y} : (X ⊗ Z, X ⊗ Y) →ₗ[ℂ] (Z, Y)`. -/
  map (Z Y : CovariantCocycle net) :
    Intertwiner (X.tensor Z) (X.tensor Y) →ₗ[ℂ] Intertwiner Z Y
  /-- Right tensoriality `φ_{Z ⊗ W, Y ⊗ W}(t ⊗ 1_W) = φ_{Z, Y}(t) ⊗ 1_W` modulo `tensor_assoc`. -/
  map_tensor_id : ∀ {Z Y : CovariantCocycle net} (W : CovariantCocycle net)
      (t : Intertwiner (X.tensor Z) (X.tensor Y)),
    map (Z.tensor W) (Y.tensor W)
      ((eqToHom (tensor_assoc X Y W)).comp
        ((t.tensor (Intertwiner.id W)).comp (eqToHom (tensor_assoc X Z W).symm))) =
      (map Z Y t).tensor (Intertwiner.id W)
  /-- Bimodule property `φ_{Z', Y'}((1_X ⊗ s) ∘ t ∘ (1_X ⊗ r)) = s ∘ φ_{Z, Y}(t) ∘ r`. -/
  map_bimodule : ∀ {Z Y Z' Y' : CovariantCocycle net}
      (s : Intertwiner Y Y') (t : Intertwiner (X.tensor Z) (X.tensor Y)) (r : Intertwiner Z' Z),
    map Z' Y' (((Intertwiner.id X).tensor s).comp (t.comp ((Intertwiner.id X).tensor r))) =
      s.comp ((map Z Y t).comp r)

namespace LeftInverse
variable {X : CovariantCocycle net}

/-- Positivity of a left inverse (`main.tex:2166–2168`). -/
def IsPositive (φ : LeftInverse X) : Prop :=
  ∀ (Y : CovariantCocycle net) {t : Intertwiner (X.tensor Y) (X.tensor Y)},
    t.IsPositive → (φ.map Y Y t).IsPositive

theorem isPositive_def (φ : LeftInverse X) :
    φ.IsPositive = ∀ (Y : CovariantCocycle net) {t : Intertwiner (X.tensor Y) (X.tensor Y)},
      t.IsPositive → (φ.map Y Y t).IsPositive := rfl

@[simp] theorem isPositive_iff (φ : LeftInverse X) :
    φ.IsPositive ↔ ∀ (Y : CovariantCocycle net) {t : Intertwiner (X.tensor Y) (X.tensor Y)},
      t.IsPositive → (φ.map Y Y t).IsPositive := Iff.rfl

/-- Normalization `φ_{I, I}(1_{X ⊗ I}) = 1_I` of a left inverse (`main.tex:2168–2169`). -/
def IsNormalized (φ : LeftInverse X) : Prop :=
  φ.map (unitCocycle net) (unitCocycle net)
    (Intertwiner.id (X.tensor (unitCocycle net))) = Intertwiner.id (unitCocycle net)

theorem isNormalized_def (φ : LeftInverse X) :
    φ.IsNormalized = (φ.map (unitCocycle net) (unitCocycle net)
      (Intertwiner.id (X.tensor (unitCocycle net))) = Intertwiner.id (unitCocycle net)) := rfl

@[simp] theorem isNormalized_iff (φ : LeftInverse X) :
    φ.IsNormalized ↔ φ.map (unitCocycle net) (unitCocycle net)
      (Intertwiner.id (X.tensor (unitCocycle net))) = Intertwiner.id (unitCocycle net) := Iff.rfl

/-- Standardness `φ_{X, X}(ε(X, X))^2 = c · 1_X` (`c > 0`) (`main.tex:2170–2171`). -/
def IsStandard (φ : LeftInverse X) : Prop :=
  φ.IsPositive ∧ φ.IsNormalized ∧
    ∃ c : ℝ, 0 < c ∧
      (φ.map X X (braiding X X)).comp (φ.map X X (braiding X X)) = (c : ℂ) • Intertwiner.id X

theorem isStandard_def (φ : LeftInverse X) :
    φ.IsStandard = (φ.IsPositive ∧ φ.IsNormalized ∧
      ∃ c : ℝ, 0 < c ∧
        (φ.map X X (braiding X X)).comp (φ.map X X (braiding X X)) =
          (c : ℂ) • Intertwiner.id X) := rfl

@[simp] theorem isStandard_iff (φ : LeftInverse X) :
    φ.IsStandard ↔ φ.IsPositive ∧ φ.IsNormalized ∧
      ∃ c : ℝ, 0 < c ∧
        (φ.map X X (braiding X X)).comp (φ.map X X (braiding X X)) =
          (c : ℂ) • Intertwiner.id X := Iff.rfl

theorem map_comp_left (φ : LeftInverse X) {Z Y Y' : CovariantCocycle net}
    (s : Intertwiner Y Y') (t : Intertwiner (X.tensor Z) (X.tensor Y)) :
    φ.map Z Y' (((Intertwiner.id X).tensor s).comp t) = s.comp (φ.map Z Y t) := by
  simpa only [Intertwiner.tensor_id, Intertwiner.comp_id] using
    φ.map_bimodule s t (Intertwiner.id Z)

theorem map_comp_right (φ : LeftInverse X) {Z Z' Y : CovariantCocycle net}
    (t : Intertwiner (X.tensor Z) (X.tensor Y)) (r : Intertwiner Z' Z) :
    φ.map Z' Y (t.comp ((Intertwiner.id X).tensor r)) = (φ.map Z Y t).comp r := by
  simpa only [Intertwiner.tensor_id, Intertwiner.id_comp] using
    φ.map_bimodule (Intertwiner.id Y) t r

theorem IsNormalized.map_id {φ : LeftInverse X} (hφ : φ.IsNormalized)
    (Z : CovariantCocycle net) :
    φ.map Z Z (Intertwiner.id (X.tensor Z)) = Intertwiner.id Z := by
  have ht := φ.map_tensor_id Z (Intertwiner.id (X.tensor (unitCocycle net)))
  have hid : (eqToHom (tensor_assoc X (unitCocycle net) Z)).comp
      (((Intertwiner.id (X.tensor (unitCocycle net))).tensor (Intertwiner.id Z)).comp
        (eqToHom (tensor_assoc X (unitCocycle net) Z).symm)) =
      Intertwiner.id (X.tensor ((unitCocycle net).tensor Z)) :=
    Intertwiner.ext (funext fun _ => by simp)
  rw [hid, hφ, Intertwiner.tensor_id] at ht
  let P : CovariantCocycle net → Prop :=
    fun A => φ.map A A (Intertwiner.id (X.tensor A)) = Intertwiner.id A
  exact Eq.mp (congrArg P (unitCocycle_tensor Z)) ht

theorem IsNormalized.map_id_tensor {φ : LeftInverse X} (hφ : φ.IsNormalized)
    {Z Y : CovariantCocycle net} (b : Intertwiner Z Y) :
    φ.map Z Y ((Intertwiner.id X).tensor b) = b := by
  have h := φ.map_comp_left b (Intertwiner.id (X.tensor Z))
  rwa [Intertwiner.comp_id, hφ.map_id Z, Intertwiner.comp_id] at h

end LeftInverse

/-- **Definition (`main.tex:2173–2177`)**: A covariant 1-cocycle `X` has finite statistics
(`X ∈ Z^1_{c,f}(𝒜_K)`) if it admits a standard left inverse. -/
def CovariantCocycle.HasFiniteStatistics (X : CovariantCocycle net) : Prop :=
  ∃ φ : LeftInverse X, φ.IsStandard

theorem CovariantCocycle.hasFiniteStatistics_def (X : CovariantCocycle net) :
    X.HasFiniteStatistics = ∃ φ : LeftInverse X, φ.IsStandard := rfl

@[simp] theorem CovariantCocycle.hasFiniteStatistics_iff (X : CovariantCocycle net) :
    X.HasFiniteStatistics ↔ ∃ φ : LeftInverse X, φ.IsStandard := Iff.rfl

/-- Canonical standard left inverse of `unitCocycle net`. -/
noncomputable def unitLeftInverse (net : ObservableNet K P H) :
    LeftInverse (unitCocycle net) where
  map Z Y :=
    { toFun := fun t =>
        (eqToHom (unitCocycle_tensor Y)).comp (t.comp (eqToHom (unitCocycle_tensor Z).symm))
      map_add' := fun _ _ => by simp [Intertwiner.add_comp, Intertwiner.comp_add]
      map_smul' := fun _ _ => by simp }
  map_tensor_id _ _ := Intertwiner.ext (funext fun _ => by simp)
  map_bimodule _ _ _ := Intertwiner.ext (funext fun _ => by simp [unitCocycle_rhoAt])

theorem unitLeftInverse_isStandard (net : ObservableNet K P H) :
    (unitLeftInverse net).IsStandard := by
  refine ⟨fun Y t ht => ?_, Intertwiner.ext (funext fun _ => by simp [unitLeftInverse]),
    1, zero_lt_one, Intertwiner.ext (funext fun _ => by simp [unitLeftInverse])⟩
  rw [Intertwiner.isPositive_iff_forall_app_nonneg] at ht ⊢
  exact fun o => by simpa [unitLeftInverse] using ht o

theorem hasFiniteStatistics_unitCocycle (net : ObservableNet K P H) :
    (unitCocycle net).HasFiniteStatistics :=
  ⟨unitLeftInverse net, unitLeftInverse_isStandard net⟩

/-- Left inverse `φ_{Z, Y}(t) = 1_{\bar X} ⊗ t` (`(φ_{Z, Y}(t))_a = \bar ρ^{(a)}_a(t_a)`,
`main.tex:2179–2185`) when `Xbar ⊗ X = I`. -/
noncomputable def strictSimpleLeftInverse {X Xbar : CovariantCocycle net}
    (h : Xbar.tensor X = unitCocycle net) : LeftInverse X where
  map Z Y :=
    { toFun := fun t =>
        (eqToHom ((tensor_assoc Xbar X Y).symm.trans
            ((congrArg (·.tensor Y) h).trans (unitCocycle_tensor Y)))).comp
          (((Intertwiner.id Xbar).tensor t).comp
            (eqToHom ((tensor_assoc Xbar X Z).symm.trans
              ((congrArg (·.tensor Z) h).trans (unitCocycle_tensor Z))).symm))
      map_add' := fun _ _ => by
        simp [Intertwiner.tensor_add_right, Intertwiner.add_comp, Intertwiner.comp_add]
      map_smul' := fun _ _ => by simp }
  map_tensor_id _ _ := Intertwiner.ext (funext fun _ => by simp)
  map_bimodule s t r := Intertwiner.ext (funext fun a => by
    have hs : Xbar.rhoAt a a (X.rhoAt a a (s.app a)) = s.app a := by
      rw [← rhoAt_tensor_eq Xbar X le_rfl (s.mem_alg a), h, unitCocycle_rhoAt]
    have hr : Xbar.rhoAt a a (X.rhoAt a a (r.app a)) = r.app a := by
      rw [← rhoAt_tensor_eq Xbar X le_rfl (r.mem_alg a), h, unitCocycle_rhoAt]
    simp [Xbar.rhoAt_mul, hs, hr])

@[simp] theorem strictSimpleLeftInverse_map_app {X Xbar : CovariantCocycle net}
    (h : Xbar.tensor X = unitCocycle net) {Z Y : CovariantCocycle net}
    (t : Intertwiner (X.tensor Z) (X.tensor Y)) (a : K) :
    ((strictSimpleLeftInverse h).map Z Y t).app a = Xbar.rhoAt a a (t.app a) := by
  simp [strictSimpleLeftInverse]

theorem strictSimpleLeftInverse_isStandard {X Xbar : CovariantCocycle net}
    (h : Xbar.tensor X = unitCocycle net) : (strictSimpleLeftInverse h).IsStandard := by
  refine ⟨fun Y t ht => ?_, Intertwiner.ext (funext fun _ => by simp), 1, zero_lt_one,
    Intertwiner.ext (funext fun a => ?_)⟩
  · obtain ⟨s, rfl⟩ := (Intertwiner.isPositive_iff_exists_star_comp_self t).mp ht
    exact (Intertwiner.isPositive_iff_exists_star_comp_self _).mpr
      ⟨(strictSimpleLeftInverse h).map Y Y s,
        Intertwiner.ext (funext fun a => by simp [Xbar.rhoAt_mul, Xbar.rhoAt_star])⟩
  · rw [Intertwiner.comp_app, strictSimpleLeftInverse_map_app,
      braiding_app, ← Xbar.rhoAt_mul]
    nth_rw 2 [← braidOp_star X X a]
    rw [braidOp_mul_star, Xbar.rhoAt_one, Intertwiner.smul_app, Intertwiner.id_app,
      Complex.ofReal_one, one_smul]

theorem hasFiniteStatistics_of_tensor_eq_unitCocycle {X Xbar : CovariantCocycle net}
    (h : Xbar.tensor X = unitCocycle net) : X.HasFiniteStatistics :=
  ⟨strictSimpleLeftInverse h, strictSimpleLeftInverse_isStandard h⟩

end PositivityAndLeftInverses

/-! ### Kadison–Schwarz, faithfulness, and projection bound -/

section KadisonSchwarz
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

namespace LeftInverse
variable {X : CovariantCocycle net}

theorem IsPositive.map_star {φ : LeftInverse X} (hpos : φ.IsPositive)
    (Y : CovariantCocycle net) (t : Intertwiner (X.tensor Y) (X.tensor Y)) :
    φ.map Y Y t.star = (φ.map Y Y t).star := by
  obtain ⟨x, hx, -, hx_eq⟩ := CStarAlgebra.exists_sum_four_nonneg t
  have hxs : ∀ i, (x i).star = x i := fun i => (hx i).star_eq
  have hφs : ∀ i, (φ.map Y Y (x i)).star = φ.map Y Y (x i) := fun i => (hpos Y (hx i)).star_eq
  have ht_star : t.star = ∑ i : Fin 4, Star.star (Complex.I ^ (i : ℕ)) • x i := by
    have h1 := congrArg Intertwiner.star hx_eq
    rw [Intertwiner.star_sum] at h1; simpa [Intertwiner.star_smul, hxs] using h1
  rw [ht_star, hx_eq, map_sum, map_sum, Intertwiner.star_sum]
  simp [map_smul, Intertwiner.star_smul, hφs]

theorem IsPositive.mono {φ : LeftInverse X} (hpos : φ.IsPositive)
    (Y : CovariantCocycle net) {a b : Intertwiner (X.tensor Y) (X.tensor Y)} (hab : a ≤ b) :
    φ.map Y Y a ≤ φ.map Y Y b := by
  rw [← sub_nonneg] at hab ⊢; rw [← map_sub]; exact hpos Y hab

/-- **Kadison–Schwarz inequality**: `φ_{Y, Y}(a)^* ∘ φ_{Y, Y}(a) ≤ φ_{Y, Y}(a^* ∘ a)`. -/
theorem kadison_schwarz {φ : LeftInverse X} (hpos : φ.IsPositive) (hnorm : φ.IsNormalized)
    {Y : CovariantCocycle net} (a : Intertwiner (X.tensor Y) (X.tensor Y)) :
    (φ.map Y Y a).star.comp (φ.map Y Y a) ≤ φ.map Y Y (a.star.comp a) := by
  let m : Intertwiner Y Y := φ.map Y Y a
  let D : Intertwiner (X.tensor Y) (X.tensor Y) := a - (Intertwiner.id X).tensor m
  have hD_pos : (0 : Intertwiner Y Y) ≤ φ.map Y Y (D.star.comp D) :=
    hpos Y (Intertwiner.isPositive_star_comp_self D)
  have hcomp : D.star.comp D =
      a.star.comp a - a.star.comp ((Intertwiner.id X).tensor m) -
        (((Intertwiner.id X).tensor m.star).comp a -
          (Intertwiner.id X).tensor (m.star.comp m)) := by
    dsimp only [D]
    simp only [Intertwiner.star_sub, Intertwiner.tensor_star, Intertwiner.star_id,
      Intertwiner.sub_comp, Intertwiner.comp_sub, ← Intertwiner.tensor_comp, Intertwiner.id_comp]
    abel
  rw [hcomp, map_sub, map_sub, map_sub, φ.map_comp_right, hpos.map_star Y a, φ.map_comp_left,
    hnorm.map_id_tensor, sub_self, sub_zero, sub_nonneg] at hD_pos
  exact hD_pos

/-- **Faithfulness of standard left inverses**: `φ_{Z, Z}(S^* ∘ S) = 0 → S = 0`. -/
theorem IsStandard.eq_zero_of_map_star_comp_self {φ : LeftInverse X} (hφ : φ.IsStandard)
    {Z Y : CovariantCocycle net} {S : Intertwiner (X.tensor Z) (X.tensor Y)}
    (hS : φ.map Z Z (S.star.comp S) = 0) : S = 0 := by
  rcases hφ with ⟨hpos, hnorm, c, hc_pos, hR_sq⟩
  let A : Intertwiner (X.tensor Z) (X.tensor Z) := S.star.comp S
  obtain ⟨B, hB_eq⟩ := (Intertwiner.isPositive_iff_exists_star_comp_self A).mp
    (Intertwiner.isPositive_star_comp_self S)
  let R : Intertwiner X X := φ.map X X (braiding X X)
  let T : Intertwiner (X.tensor (X.tensor Z)) (X.tensor (X.tensor Z)) :=
    ((Intertwiner.id X).tensor B).comp ((eqToHom (tensor_assoc X X Z)).comp
      (((braiding X X).tensor (Intertwiner.id Z)).comp (eqToHom (tensor_assoc X X Z).symm)))
  have hmap_T : φ.map (X.tensor Z) (X.tensor Z) T = B.comp (R.tensor (Intertwiner.id Z)) := by
    rw [φ.map_comp_left, φ.map_tensor_id Z (braiding X X)]
  let Q : Intertwiner (X.tensor (X.tensor Z)) (X.tensor (Z.tensor X)) :=
    (Intertwiner.id X).tensor (braiding X Z)
  let A_right : Intertwiner (X.tensor (Z.tensor X)) (X.tensor (Z.tensor X)) :=
    (eqToHom (tensor_assoc X Z X)).comp
      ((A.tensor (Intertwiner.id X)).comp (eqToHom (tensor_assoc X Z X).symm))
  have hTT : T.star.comp T = Q.star.comp (A_right.comp Q) := by
    let o : K := CausalPoset.nonempty.some; refine Intertwiner.ext_at o ?_
    have hhex : braidOp X (X.tensor Z) o = X.rhoAt o o (braidOp X Z o) * braidOp X X o := by
      have hh := congrArg (fun f => f.app o) (hexagon_forward X X Z)
      change (eqToHom (tensor_assoc X X Z) ≫ (braidingIso X (X.tensor Z)).hom ≫
        eqToHom (tensor_assoc X Z X)).app o = (((braiding X X).tensor (Intertwiner.id Z)) ≫
          eqToHom (tensor_assoc X X Z) ≫ ((Intertwiner.id X).tensor (braiding X Z))).app o at hh
      simpa only [category_comp_app, eqToHom_app, one_mul, mul_one, braidingIso_hom,
        braiding_app, Intertwiner.tensor_app, Intertwiner.id_app,
        CovariantCocycle.rhoAt_one] using hh
    have hE_eq : braidOp X X o = braidOp (X.tensor Z) X o * X.rhoAt o o (braidOp X Z o) := by
      have hs : braidOp (X.tensor Z) X o = braidOp X X o * X.rhoAt o o (braidOp Z X o) := by
        simpa [star_mul, ← X.rhoAt_star] using congrArg Star.star hhex
      rw [hs, mul_assoc, ← X.rhoAt_mul, ← braidOp_star X Z o, star_braidOp_mul, X.rhoAt_one,
        mul_one]
    have h2 : braidOp X X o = X.rhoAt o o (braidOp Z X o) * braidOp X (X.tensor Z) o := by
      rw [hhex, ← mul_assoc, ← X.rhoAt_mul, ← braidOp_star X Z o, star_braidOp_mul, X.rhoAt_one,
        one_mul]
    have hnat : X.rhoAt o o (A.app o) * braidOp (X.tensor Z) X o =
        braidOp (X.tensor Z) X o * A.app o := by
      simpa [Intertwiner.tensor_app] using
        congrArg (fun f => f.app o) (braiding_naturality A (Intertwiner.id X))
    have hBA_o : Star.star (B.app o) * B.app o = A.app o := by
      simpa using congrArg (fun f => f.app o) hB_eq.symm
    have hLHS : (T.star.comp T).app o =
        braidOp X X o * (X.rhoAt o o (A.app o) * braidOp X X o) := by
      dsimp only [T]
      simp only [Intertwiner.comp_app, Intertwiner.star_comp, Intertwiner.tensor_star,
        Intertwiner.star_id, braiding_star, Intertwiner.tensor_app, Intertwiner.id_app,
        CovariantCocycle.rhoAt_one, Intertwiner.star_app, eqToHom_app, braiding_app,
        star_one, one_mul, mul_one]
      rw [mul_assoc (braidOp X X o), ← mul_assoc (X.rhoAt o o (Star.star (B.app o))),
        ← X.rhoAt_mul, hBA_o]
    rw [hLHS]
    calc braidOp X X o * (X.rhoAt o o (A.app o) * braidOp X X o)
        = (X.rhoAt o o (braidOp Z X o) * braidOp X (X.tensor Z) o) *
            (X.rhoAt o o (A.app o) * (braidOp (X.tensor Z) X o * X.rhoAt o o (braidOp X Z o))) :=
            by nth_rw 1 [h2]; rw [hE_eq]
      _ = X.rhoAt o o (braidOp Z X o) * ((braidOp X (X.tensor Z) o * braidOp (X.tensor Z) X o) *
            (A.app o * X.rhoAt o o (braidOp X Z o))) := by
            simp only [mul_assoc]; rw [← mul_assoc (X.rhoAt o o (A.app o)), hnat, mul_assoc]
      _ = (Q.star.comp (A_right.comp Q)).app o := by
            rw [← braidOp_star (X.tensor Z) X o, star_braidOp_mul, one_mul]
            dsimp only [Q, A_right]; simp [braiding_star]
  have hmap_TT : φ.map (X.tensor Z) (X.tensor Z) (T.star.comp T) = 0 := by
    have hQ : Q.star = (Intertwiner.id X).tensor (braiding Z X) := by
      dsimp only [Q]; simp [braiding_star]
    rw [hTT, hQ, φ.map_bimodule (braiding Z X) A_right (braiding X Z), φ.map_tensor_id X A, hS,
      Intertwiner.tensor_zero_left, Intertwiner.zero_comp, Intertwiner.comp_zero]
  have hks := φ.kadison_schwarz hpos hnorm T
  rw [hmap_T, hmap_TT] at hks
  let M : Intertwiner (X.tensor Z) (X.tensor Z) := B.comp (R.tensor (Intertwiner.id Z))
  have hM_le : M.star.comp M ≤ 0 := hks
  have hM0 : (0 : Intertwiner (X.tensor Z) (X.tensor Z)) ≤ M.star.comp M :=
    Intertwiner.isPositive_star_comp_self M
  have hMM0 : M.star.comp M = 0 := le_antisymm hM_le hM0
  have hM : M = 0 := ((covariantCocycleCStarCategory net).star_comp_self_eq_zero_iff
    (x := X.tensor Z) (y := X.tensor Z)).mp hMM0
  have hMR : M.comp (R.tensor (Intertwiner.id Z)) = (c : ℂ) • B := by
    dsimp only [M]
    rw [Intertwiner.comp_assoc, ← Intertwiner.tensor_comp, hR_sq, Intertwiner.comp_id,
      Intertwiner.tensor_smul_left, Intertwiner.tensor_id, Intertwiner.comp_smul,
      Intertwiner.comp_id]
  have hB : B = 0 := (smul_eq_zero.mp (by rw [← hMR, hM, Intertwiner.zero_comp])).resolve_left
    (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  exact ((covariantCocycleCStarCategory net).star_comp_self_eq_zero_iff
    (x := X.tensor Z) (y := X.tensor Y)).mp
    (by change A = 0; rw [hB_eq, hB, Intertwiner.comp_zero])

/-- Restriction identity on `braiding` along any intertwiner `w ∈ (Y, X)`. -/
theorem map_conj_braiding (φ : LeftInverse X) {Y : CovariantCocycle net} (w : Intertwiner Y X) :
    φ.map Y Y ((w.tensor (Intertwiner.id Y)).comp
        ((braiding Y Y).comp (w.star.tensor (Intertwiner.id Y)))) =
      w.star.comp ((φ.map X X (braiding X X)).comp w) := by
  have hinner : (w.tensor (Intertwiner.id Y)).comp
        ((braiding Y Y).comp (w.star.tensor (Intertwiner.id Y))) =
      ((Intertwiner.id X).tensor w.star).comp
        ((braiding X X).comp ((Intertwiner.id X).tensor w)) := by
    rw [← Intertwiner.comp_assoc, braiding_naturality (Intertwiner.id Y) w, Intertwiner.comp_assoc,
      ← Intertwiner.tensor_comp, Intertwiner.id_comp, Intertwiner.comp_id]
    have hfact : w.star.tensor w = (w.star.tensor (Intertwiner.id X)).comp
        ((Intertwiner.id X).tensor w) := by
      rw [← Intertwiner.tensor_comp, Intertwiner.comp_id, Intertwiner.id_comp]
    rw [hfact, ← Intertwiner.comp_assoc, ← braiding_naturality w.star (Intertwiner.id X),
      Intertwiner.comp_assoc]
  rw [hinner, φ.map_bimodule]

/-- Every nonzero `*`-projection `e ∈ (X, X)` has `φ_{I, I}(e ⊗ 1_I) = μ · 1_I` with `c ≤ μ`. -/
theorem IsStandard.exists_proj_scalar_ge [Nontrivial H] {φ : LeftInverse X}
    {c : ℝ} (hpos : φ.IsPositive) (hnorm : φ.IsNormalized) (hc : 0 < c)
    (hR_sq : (φ.map X X (braiding X X)).comp (φ.map X X (braiding X X)) =
      (c : ℂ) • Intertwiner.id X)
    {e : Intertwiner X X} (he : (covariantCocycleCStarCategory net).IsStarProjection e)
    (hne : e ≠ 0) :
    ∃ μ : ℝ, c ≤ μ ∧
      φ.map (unitCocycle net) (unitCocycle net) (e.tensor (Intertwiner.id (unitCocycle net))) =
        (μ : ℂ) • Intertwiner.id (unitCocycle net) := by
  rcases (isStarProjection_intertwiner_iff e).mp he with ⟨he_idem, he_star⟩
  let eI := e.tensor (Intertwiner.id (unitCocycle net))
  have heI_pos : eI.IsPositive := by
    have hsq : eI.star.comp eI = eI := by
      dsimp only [eI]; simp [← Intertwiner.tensor_comp, he_star, he_idem]
    exact hsq ▸ Intertwiner.isPositive_star_comp_self eI
  obtain ⟨z, hz⟩ := isIrreducible_unitCocycle net (φ.map (unitCocycle net) (unitCocycle net) eI)
  have hz_self : Star.star z = z := Intertwiner.smul_id_injective (unitCocycle net) (by
    have hs := (hz ▸ hpos _ heI_pos).star_eq
    simpa [Intertwiner.star_smul] using hs)
  let μ : ℝ := z.re
  have hz_eq : z = (μ : ℂ) := Complex.ext rfl (by
    have him := congrArg Complex.im hz_self
    simp only [Complex.star_def, Complex.conj_im] at him; dsimp [μ]; linarith)
  rw [hz_eq] at hz
  refine ⟨μ, ?_, hz⟩
  have hmap_eX : φ.map X X (e.tensor (Intertwiner.id X)) = (μ : ℂ) • Intertwiner.id X := by
    have ht := φ.map_tensor_id X eI
    have hid : (eqToHom (tensor_assoc X (unitCocycle net) X)).comp
        ((eI.tensor (Intertwiner.id X)).comp (eqToHom (tensor_assoc X (unitCocycle net) X).symm)) =
        e.tensor (Intertwiner.id ((unitCocycle net).tensor X)) :=
      Intertwiner.ext (funext fun _ => by dsimp only [eI]; simp)
    rw [hid, hz, Intertwiner.tensor_smul_left, Intertwiner.tensor_id] at ht
    let P : CovariantCocycle net → Prop :=
      fun A => φ.map A A (e.tensor (Intertwiner.id A)) = (μ : ℂ) • Intertwiner.id A
    exact Eq.mp (congrArg P (unitCocycle_tensor X)) ht
  let R : Intertwiner X X := φ.map X X (braiding X X)
  have hR_star : R.star = R := by
    dsimp only [R]; rw [← hpos.map_star X (braiding X X), braiding_star]
  let T : Intertwiner (X.tensor X) (X.tensor X) :=
    ((Intertwiner.id X).tensor e).comp (braiding X X)
  have hTT : T.star.comp T = e.tensor (Intertwiner.id X) := by
    dsimp only [T]
    have hnat := braiding_naturality (Intertwiner.id X) e
    rw [Intertwiner.star_comp, braiding_star, Intertwiner.tensor_star, Intertwiner.star_id,
      he_star, Intertwiner.comp_assoc, ← Intertwiner.comp_assoc ((Intertwiner.id X).tensor e),
      ← Intertwiner.tensor_comp, Intertwiner.id_comp, he_idem, ← Intertwiner.comp_assoc,
      ← hnat, Intertwiner.comp_assoc, braiding_symmetry, Intertwiner.comp_id]
  have hks := φ.kadison_schwarz hpos hnorm T
  rw [φ.map_comp_left e (braiding X X), hTT, hmap_eX] at hks
  have hconj := Intertwiner.conj_le_conj (R.comp e) hks
  have hLHS : (R.comp e).star.comp (((e.comp R).star.comp (e.comp R)).comp (R.comp e)) =
      ((c ^ 2 : ℝ) : ℂ) • e := by
    calc (R.comp e).star.comp (((e.comp R).star.comp (e.comp R)).comp (R.comp e))
        = e.comp ((R.comp R).comp ((e.comp e).comp ((R.comp R).comp e))) := by
            simp only [Intertwiner.star_comp, hR_star, he_star, Intertwiner.comp_assoc]
      _ = e.comp (((c : ℂ) • Intertwiner.id X).comp
            (e.comp (((c : ℂ) • Intertwiner.id X).comp e))) := by
            rw [hR_sq, he_idem]
      _ = ((c ^ 2 : ℝ) : ℂ) • e := by
            simp only [Intertwiner.smul_comp, Intertwiner.comp_smul, Intertwiner.id_comp,
              he_idem, smul_smul, ← sq, Complex.ofReal_pow]
  have hRHS : (R.comp e).star.comp ((((μ : ℂ) • Intertwiner.id X)).comp (R.comp e)) =
      ((μ * c : ℝ) : ℂ) • e := by
    simp only [Intertwiner.star_comp, hR_star, he_star, Intertwiner.smul_comp, Intertwiner.id_comp,
      Intertwiner.comp_smul, Intertwiner.comp_assoc]
    rw [← Intertwiner.comp_assoc R R, hR_sq, Intertwiner.smul_comp, Intertwiner.id_comp,
      Intertwiner.comp_smul, he_idem, smul_smul, Complex.ofReal_mul]
  rw [hLHS, hRHS, ← sub_nonneg] at hconj
  have hsub : (((μ * c : ℝ) : ℂ) • e) - (((c ^ 2 : ℝ) : ℂ) • e) =
      ((μ * c - c ^ 2 : ℝ) : ℂ) • e := by rw [← sub_smul]; push_cast; rfl
  rw [hsub] at hconj
  have he_pos : e.IsPositive := by
    have hsq : e.star.comp e = e := by rw [he_star, he_idem]
    exact hsq ▸ Intertwiner.isPositive_star_comp_self e
  have hdiff : 0 ≤ μ * c - c ^ 2 :=
    Intertwiner.ofReal_smul_nonneg_imp he_pos hne
      (hconj : (((μ * c - c ^ 2 : ℝ) : ℂ) • e).IsPositive)
  exact le_of_mul_le_mul_right (by linarith [sq c] : c * c ≤ μ * c) hc

/-- Bound `(k : ℝ) * c ≤ 1` (`k ≤ ⌊1 / c⌋`) on pairwise orthogonal nonzero `*`-projections. -/
theorem IsStandard.card_orthogonal_projections_le [Nontrivial H] {φ : LeftInverse X}
    {c : ℝ} (hpos : φ.IsPositive) (hnorm : φ.IsNormalized) (hc : 0 < c)
    (hR_sq : (φ.map X X (braiding X X)).comp (φ.map X X (braiding X X)) =
      (c : ℂ) • Intertwiner.id X)
    {k : ℕ} (f : Fin k → Intertwiner X X)
    (hproj : ∀ i, (covariantCocycleCStarCategory net).IsStarProjection (f i))
    (hne : ∀ i, f i ≠ 0) (horth : ∀ i j, i ≠ j → (f i).comp (f j) = 0) :
    (k : ℝ) * c ≤ 1 ∧ k ≤ Nat.floor (1 / c) := by
  choose μ hμ_ge hμ_eq using fun i =>
    IsStandard.exists_proj_scalar_ge hpos hnorm hc hR_sq (hproj i) (hne i)
  let E : Intertwiner X X := ∑ i : Fin k, f i
  have hE_star : E.star = E := by
    dsimp only [E]; rw [Intertwiner.star_sum]
    exact Finset.sum_congr rfl fun i _ => ((isStarProjection_intertwiner_iff (f i)).mp (hproj i)).2
  have hE_idem : E.comp E = E := by
    dsimp only [E]; rw [Intertwiner.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Intertwiner.comp_sum, Finset.sum_eq_single i]
    · exact ((isStarProjection_intertwiner_iff (f i)).mp (hproj i)).1
    · exact fun j _ hji => horth i j hji.symm
    · exact fun hi => absurd (Finset.mem_univ i) hi
  let Q : Intertwiner X X := Intertwiner.id X - E
  have hQ_star : Q.star = Q := by
    dsimp only [Q]; rw [Intertwiner.star_sub, Intertwiner.star_id, hE_star]
  have hQ_idem : Q.comp Q = Q := by
    dsimp only [Q]
    rw [Intertwiner.sub_comp, Intertwiner.comp_sub, Intertwiner.comp_sub, Intertwiner.id_comp,
      Intertwiner.comp_id, Intertwiner.id_comp, hE_idem, sub_self, sub_zero]
  have hE_le : E.tensor (Intertwiner.id (unitCocycle net)) ≤
      Intertwiner.id (X.tensor (unitCocycle net)) := by
    rw [← sub_nonneg]
    have hsub : Intertwiner.id (X.tensor (unitCocycle net)) -
        E.tensor (Intertwiner.id (unitCocycle net)) =
        Q.tensor (Intertwiner.id (unitCocycle net)) :=
      Intertwiner.ext (funext fun _ => by dsimp only [Q]; simp)
    have hQ_sq : (Q.tensor (Intertwiner.id (unitCocycle net))).star.comp
        (Q.tensor (Intertwiner.id (unitCocycle net))) =
        Q.tensor (Intertwiner.id (unitCocycle net)) := by
      simp [← Intertwiner.tensor_comp, hQ_star, hQ_idem]
    rw [hsub, ← hQ_sq]; exact Intertwiner.isPositive_star_comp_self _
  have hmap_le := hpos.mono (unitCocycle net) hE_le
  have hmap_E : φ.map (unitCocycle net) (unitCocycle net)
      (E.tensor (Intertwiner.id (unitCocycle net))) =
      ((∑ i : Fin k, μ i : ℝ) : ℂ) • Intertwiner.id (unitCocycle net) := by
    have hsum_t : E.tensor (Intertwiner.id (unitCocycle net)) =
        ∑ i : Fin k, (f i).tensor (Intertwiner.id (unitCocycle net)) :=
      Intertwiner.tensor_sum_left Finset.univ f _
    rw [hsum_t, map_sum]; simp_rw [hμ_eq]; rw [← Finset.sum_smul, Complex.ofReal_sum]
  rw [hnorm, hmap_E, ← sub_nonneg] at hmap_le
  have h1 : Intertwiner.id (unitCocycle net) -
      ((∑ i : Fin k, μ i : ℝ) : ℂ) • Intertwiner.id (unitCocycle net) =
      ((1 - ∑ i : Fin k, μ i : ℝ) : ℂ) • Intertwiner.id (unitCocycle net) := by simp [sub_smul]
  rw [h1] at hmap_le
  have hkc : (k : ℝ) * c ≤ 1 := by
    have hs : ∑ i : Fin k, μ i ≤ 1 :=
      by linarith [(Intertwiner.ofReal_smul_id_isPositive_iff (unitCocycle net) _).mp hmap_le]
    have hge : (k : ℝ) * c ≤ ∑ i : Fin k, μ i := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hμ_ge i
    exact hge.trans hs
  exact ⟨hkc, Nat.le_floor ((le_div_iff₀ hc).mpr hkc)⟩

end LeftInverse
end KadisonSchwarz

end Papers.arxiv_2306_08449
