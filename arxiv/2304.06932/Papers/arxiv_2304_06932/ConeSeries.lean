module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v2),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Int
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.GrothendieckRing

/-!
# Pointed Cones, BDF Sets, Formal Cone Laurent Series, and BDF Families

Combinatorial and ring-theoretic foundations for formal Laurent series supported on downward-finite,
finitely-bounded-below subsets with respect to a pointed submonoid cone `Q` of an abelian group `Γ`,
following arXiv:2304.06932v2 under standard Lean axioms:

* Pointed additive monoids/submonoids and the translation-invariant `conePartialOrder` on `Γ`.
* Downward-finite and finitely-bounded-below sets, counterexamples on `ℕ → ℤ` and `ℕ →₀ ℤ`,
  well-foundedness, bounded-sum fiber finiteness, and closure under pointwise set addition.
* The commutative ring `BDFSeries Q` (`ℤ[[Q]]{Γ}`), its subring `ConeSeries Q` (`ℤ[[Q]]`), basis
  monomials `tPow Q g`, and unit inversion in `ConeSeries Q` via well-founded recursion on `Q`.
* BDF families `(g_i)_{i ∈ I}`, generating series `BDFSeries.ofBDFFamily`, pairwise sum closure, and
  the cancellation criterion for triviality of `Algebra.GrothendieckAddGroup M`.
-/

public section

namespace Papers.arxiv_2304_06932

open scoped Pointwise

/-! ## Pointed Monoids and the Cone Partial Order -/

/-- An additive monoid `Q` is pointed if `p + q = 0` implies `p = 0` and `q = 0`. -/
def IsPointedMonoid (Q : Type*) [AddZeroClass Q] : Prop :=
  ∀ ⦃p q : Q⦄, p + q = 0 → p = 0 ∧ q = 0
theorem isPointedMonoid_def (Q : Type*) [AddZeroClass Q] :
    IsPointedMonoid Q = ∀ ⦃p q : Q⦄, p + q = 0 → p = 0 ∧ q = 0 := by rfl
@[simp] theorem isPointedMonoid_iff {Q : Type*} [AddZeroClass Q] :
    IsPointedMonoid Q ↔ ∀ ⦃p q : Q⦄, p + q = 0 → p = 0 ∧ q = 0 := Iff.rfl

section ConeOrder
variable {Γ : Type*} [AddCommGroup Γ]

/-- An additive submonoid `Q ≤ Γ` is pointed if `p + q = 0` for `p, q ∈ Q` forces `p = q = 0`. -/
def IsPointedSubmonoid (Q : AddSubmonoid Γ) : Prop :=
  ∀ ⦃p q : Γ⦄, p ∈ Q → q ∈ Q → p + q = 0 → p = 0 ∧ q = 0
theorem isPointedSubmonoid_def (Q : AddSubmonoid Γ) :
    IsPointedSubmonoid Q = ∀ ⦃p q : Γ⦄, p ∈ Q → q ∈ Q → p + q = 0 → p = 0 ∧ q = 0 := by rfl
@[simp] theorem isPointedSubmonoid_iff {Q : AddSubmonoid Γ} :
    IsPointedSubmonoid Q ↔ ∀ ⦃p q : Γ⦄, p ∈ Q → q ∈ Q → p + q = 0 → p = 0 ∧ q = 0 := Iff.rfl

/-- `Q ≤ Γ` satisfies `IsPointedSubmonoid Q` iff the carrier monoid satisfies `IsPointedMonoid`. -/
theorem isPointedSubmonoid_iff_isPointedMonoid (Q : AddSubmonoid Γ) :
    IsPointedSubmonoid Q ↔ IsPointedMonoid Q := by
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hp hq hpq ↦ ?_⟩
  · obtain ⟨hp0, hq0⟩ := h p.2 q.2 (by exact_mod_cast hpq)
    exact ⟨Subtype.ext hp0, Subtype.ext hq0⟩
  · obtain ⟨hp0, hq0⟩ := h (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (Subtype.ext hpq)
    exact ⟨congrArg Subtype.val hp0, congrArg Subtype.val hq0⟩

/-- The cone relation `g ≤_Q h` on `Γ`, defined by `∃ q ∈ Q, g + q = h`. -/
def coneLE (Q : AddSubmonoid Γ) (g h : Γ) : Prop := ∃ q ∈ Q, g + q = h
theorem coneLE_def (Q : AddSubmonoid Γ) : coneLE Q = fun g h ↦ ∃ q ∈ Q, g + q = h := by rfl
theorem coneLE_iff {Q : AddSubmonoid Γ} {g h : Γ} : coneLE Q g h ↔ ∃ q ∈ Q, g + q = h := Iff.rfl

@[simp] theorem coneLE_iff_sub_mem {Q : AddSubmonoid Γ} {g h : Γ} :
    coneLE Q g h ↔ h - g ∈ Q := by
  rw [coneLE_iff]
  exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun hsub ↦ ⟨h - g, hsub, add_sub_cancel g h⟩⟩

theorem coneLE_refl (Q : AddSubmonoid Γ) (g : Γ) : coneLE Q g g := by simp [Q.zero_mem]

theorem coneLE_trans (Q : AddSubmonoid Γ) {g h u : Γ} (hgh : coneLE Q g h)
    (hhu : coneLE Q h u) : coneLE Q g u := by
  rw [coneLE_iff_sub_mem] at hgh hhu ⊢
  have heq : u - g = (u - h) + (h - g) := by abel
  rw [heq]; exact Q.add_mem hhu hgh

theorem coneLE_antisymm {Q : AddSubmonoid Γ} (hQ : IsPointedSubmonoid Q) {g h : Γ}
    (hgh : coneLE Q g h) (hhg : coneLE Q h g) : g = h := by
  rw [coneLE_iff_sub_mem] at hgh hhg
  exact (sub_eq_zero.mp (hQ hgh hhg (by abel)).1).symm

theorem zero_coneLE_iff {Q : AddSubmonoid Γ} {q : Γ} : coneLE Q 0 q ↔ q ∈ Q := by simp
theorem coneLE_add_right_iff {Q : AddSubmonoid Γ} {g h : Γ} (u : Γ) :
    coneLE Q (g + u) (h + u) ↔ coneLE Q g h := by simp
theorem coneLE_add_left_iff {Q : AddSubmonoid Γ} {g h : Γ} (u : Γ) :
    coneLE Q (u + g) (u + h) ↔ coneLE Q g h := by simp

theorem coneLE_add {Q : AddSubmonoid Γ} {g₁ h₁ g₂ h₂ : Γ} (hle₁ : coneLE Q g₁ h₁)
    (hle₂ : coneLE Q g₂ h₂) : coneLE Q (g₁ + g₂) (h₁ + h₂) := by
  rw [coneLE_iff_sub_mem] at hle₁ hle₂ ⊢
  have heq : (h₁ + h₂) - (g₁ + g₂) = (h₁ - g₁) + (h₂ - g₂) := by abel
  rw [heq]; exact Q.add_mem hle₁ hle₂

/-- Strict cone inequality `g <_Q h`, meaning `g ≤_Q h` and `g ≠ h`. -/
def coneLT (Q : AddSubmonoid Γ) (g h : Γ) : Prop := coneLE Q g h ∧ g ≠ h
theorem coneLT_def (Q : AddSubmonoid Γ) : coneLT Q = fun g h ↦ coneLE Q g h ∧ g ≠ h := by rfl
theorem coneLT_iff_coneLE_and_ne {Q : AddSubmonoid Γ} {g h : Γ} :
    coneLT Q g h ↔ coneLE Q g h ∧ g ≠ h := Iff.rfl
@[simp] theorem coneLT_iff {Q : AddSubmonoid Γ} {g h : Γ} :
    coneLT Q g h ↔ h - g ∈ Q ∧ g ≠ h := by rw [coneLT_iff_coneLE_and_ne, coneLE_iff_sub_mem]

/-- The partial order on an abelian group `Γ` induced by a pointed submonoid `Q`. -/
@[instance_reducible]
def conePartialOrder (Q : AddSubmonoid Γ) (hQ : IsPointedSubmonoid Q) : PartialOrder Γ where
  le := coneLE Q
  lt := coneLT Q
  le_refl := coneLE_refl Q
  le_trans _ _ _ := coneLE_trans Q
  lt_iff_le_not_ge g h := by
    rw [coneLT_iff_coneLE_and_ne]
    exact ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, fun hge ↦ hne (coneLE_antisymm hQ hle hge)⟩,
      fun ⟨hle, hnge⟩ ↦ ⟨hle, fun heq ↦ hnge (heq ▸ coneLE_refl Q g)⟩⟩
  le_antisymm _ _ := coneLE_antisymm hQ

@[simp] theorem conePartialOrder_le (Q : AddSubmonoid Γ) (hQ : IsPointedSubmonoid Q) :
    (conePartialOrder Q hQ).le = coneLE Q := by rfl
@[simp] theorem conePartialOrder_lt (Q : AddSubmonoid Γ) (hQ : IsPointedSubmonoid Q) :
    (conePartialOrder Q hQ).lt = coneLT Q := by rfl

/-- Equipped with `conePartialOrder Q hQ`, `Γ` is an ordered additive commutative group. -/
theorem isOrderedAddMonoid_conePartialOrder (Q : AddSubmonoid Γ) (hQ : IsPointedSubmonoid Q) :
    @IsOrderedAddMonoid Γ _ (conePartialOrder Q hQ).toPreorder := by
  let _ : PartialOrder Γ := conePartialOrder Q hQ
  exact { add_le_add_left := fun _ _ hgh u ↦ (coneLE_add_right_iff u).mpr hgh }

end ConeOrder

/-! ## Downward Finite and Finitely Bounded Below Sets -/

/-- A subset `U` of `(P, ≤)` is downward finite if `{u ∈ U | u ≤ p}` is finite for all `p`. -/
def IsDownwardFinite {P : Type*} [LE P] (U : Set P) : Prop := ∀ p : P, {u ∈ U | u ≤ p}.Finite
theorem isDownwardFinite_def {P : Type*} [LE P] (U : Set P) :
    IsDownwardFinite U = ∀ p : P, {u ∈ U | u ≤ p}.Finite := by rfl
@[simp] theorem isDownwardFinite_iff {P : Type*} [LE P] {U : Set P} :
    IsDownwardFinite U ↔ ∀ p : P, {u ∈ U | u ≤ p}.Finite := Iff.rfl

/-- A subset `U` of `P` is bounded below by `B : Finset P` if every `u ∈ U` lies above `B`. -/
def IsBoundedBelowBy {P : Type*} [LE P] (U : Set P) (B : Finset P) : Prop :=
  ∀ u ∈ U, ∃ b ∈ B, b ≤ u
theorem isBoundedBelowBy_def {P : Type*} [LE P] (U : Set P) (B : Finset P) :
    IsBoundedBelowBy U B = ∀ u ∈ U, ∃ b ∈ B, b ≤ u := by rfl
@[simp] theorem isBoundedBelowBy_iff {P : Type*} [LE P] {U : Set P} {B : Finset P} :
    IsBoundedBelowBy U B ↔ ∀ u ∈ U, ∃ b ∈ B, b ≤ u := Iff.rfl

/-- A subset `U` of `P` is finitely bounded below if some `B : Finset P` bounds `U` below. -/
def IsFinitelyBoundedBelow {P : Type*} [LE P] (U : Set P) : Prop :=
  ∃ B : Finset P, IsBoundedBelowBy U B
theorem isFinitelyBoundedBelow_def {P : Type*} [LE P] (U : Set P) :
    IsFinitelyBoundedBelow U = ∃ B : Finset P, IsBoundedBelowBy U B := by rfl
@[simp] theorem isFinitelyBoundedBelow_iff {P : Type*} [LE P] {U : Set P} :
    IsFinitelyBoundedBelow U ↔ ∃ B : Finset P, ∀ u ∈ U, ∃ b ∈ B, b ≤ u := by
  simp [isFinitelyBoundedBelow_def]

section ConeSets
variable {Γ : Type*} [AddCommGroup Γ]

/-- `U ⊆ Γ` is downward finite with respect to `Q` if `{u ∈ U | u ≤_Q p}` is finite for all `p`. -/
def IsConeDownwardFinite (Q : AddSubmonoid Γ) (U : Set Γ) : Prop :=
  ∀ p : Γ, {u ∈ U | coneLE Q u p}.Finite
theorem isConeDownwardFinite_def (Q : AddSubmonoid Γ) (U : Set Γ) :
    IsConeDownwardFinite Q U = ∀ p : Γ, {u ∈ U | coneLE Q u p}.Finite := by rfl
theorem isConeDownwardFinite_iff {Q : AddSubmonoid Γ} {U : Set Γ} :
    IsConeDownwardFinite Q U ↔ ∀ p : Γ, {u ∈ U | coneLE Q u p}.Finite := Iff.rfl
theorem isConeDownwardFinite_iff_isDownwardFinite {Q : AddSubmonoid Γ}
    (hQ : IsPointedSubmonoid Q) (U : Set Γ) :
    IsConeDownwardFinite Q U ↔ @IsDownwardFinite Γ (conePartialOrder Q hQ).toLE U := Iff.rfl

/-- `U ⊆ Γ` is finitely bounded below with respect to `Q` if some `B : Finset Γ` bounds `U`. -/
def IsConeFinitelyBoundedBelow (Q : AddSubmonoid Γ) (U : Set Γ) : Prop :=
  ∃ B : Finset Γ, ∀ u ∈ U, ∃ b ∈ B, coneLE Q b u
theorem isConeFinitelyBoundedBelow_def (Q : AddSubmonoid Γ) (U : Set Γ) :
    IsConeFinitelyBoundedBelow Q U = ∃ B : Finset Γ, ∀ u ∈ U, ∃ b ∈ B, coneLE Q b u := by rfl
theorem isConeFinitelyBoundedBelow_iff {Q : AddSubmonoid Γ} {U : Set Γ} :
    IsConeFinitelyBoundedBelow Q U ↔ ∃ B : Finset Γ, ∀ u ∈ U, ∃ b ∈ B, coneLE Q b u := Iff.rfl
theorem isConeFinitelyBoundedBelow_iff_isFinitelyBoundedBelow {Q : AddSubmonoid Γ}
    (hQ : IsPointedSubmonoid Q) (U : Set Γ) :
    IsConeFinitelyBoundedBelow Q U ↔
      @IsFinitelyBoundedBelow Γ (conePartialOrder Q hQ).toLE U := by
  let _ : PartialOrder Γ := conePartialOrder Q hQ; simp [isConeFinitelyBoundedBelow_iff]

/-- Any submonoid `Q` is finitely bounded below in `Γ`, with lower bound `{0}`. -/
theorem isConeFinitelyBoundedBelow_coe (Q : AddSubmonoid Γ) :
    IsConeFinitelyBoundedBelow Q (Q : Set Γ) :=
  ⟨{0}, fun _ hq ↦ ⟨0, Finset.mem_singleton_self 0, zero_coneLE_iff.mpr hq⟩⟩

/-- `Q` is downward finite in `Γ` if and only if `{q ∈ Q | q ≤_Q p}` is finite for all `p ∈ Q`. -/
theorem isConeDownwardFinite_coe_iff (Q : AddSubmonoid Γ) :
    IsConeDownwardFinite Q (Q : Set Γ) ↔ ∀ p ∈ Q, {q ∈ (Q : Set Γ) | coneLE Q q p}.Finite := by
  refine ⟨fun h p _ ↦ h p, fun h g ↦ ?_⟩
  by_cases hne : {q ∈ (Q : Set Γ) | coneLE Q q g}.Nonempty
  · obtain ⟨q, hqQ, hqg⟩ := hne
    have heq : g = q + (g - q) := by abel
    exact h g (heq ▸ Q.add_mem hqQ (coneLE_iff_sub_mem.mp hqg))
  · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.finite_empty

/-- `U ⊆ Γ` is finitely bounded below iff `U` lies in a finite union of translates `b + Q`. -/
theorem isConeFinitelyBoundedBelow_iff_subset_iUnion_translates (Q : AddSubmonoid Γ) (U : Set Γ) :
    IsConeFinitelyBoundedBelow Q U ↔ ∃ B : Finset Γ, U ⊆ ⋃ b ∈ B, (b + ·) '' (Q : Set Γ) := by
  rw [isConeFinitelyBoundedBelow_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun u hu ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B, fun u hu ↦ ?_⟩⟩
  · obtain ⟨b, hbB, q, hqQ, rfl⟩ := hB u hu; exact Set.mem_biUnion hbB ⟨q, hqQ, rfl⟩
  · rcases Set.mem_iUnion₂.mp (hB hu) with ⟨b, hbB, q, hqQ, rfl⟩; exact ⟨b, hbB, q, hqQ, rfl⟩

end ConeSets

/-! ### Counterexamples Separating Finitely Bounded Below and Downward Finite -/

/-- The submonoid `ℤ_{≥ 0}^ℕ` of pointwise nonnegative integer sequences in `ℕ → ℤ`. -/
def nonnegPiSubmonoid : AddSubmonoid (ℕ → ℤ) where
  carrier := {f | ∀ n : ℕ, 0 ≤ f n}
  add_mem' hf hg n := add_nonneg (hf n) (hg n)
  zero_mem' _ := le_rfl
theorem nonnegPiSubmonoid_def :
    (nonnegPiSubmonoid : Set (ℕ → ℤ)) = {f | ∀ n : ℕ, 0 ≤ f n} := by rfl
@[simp] theorem mem_nonnegPiSubmonoid_iff {f : ℕ → ℤ} :
    f ∈ nonnegPiSubmonoid ↔ ∀ n : ℕ, 0 ≤ f n := Iff.rfl

theorem isPointedSubmonoid_nonnegPiSubmonoid : IsPointedSubmonoid nonnegPiSubmonoid := by
  intro p q hp hq hpq; constructor <;> ext n <;>
    have h := congrFun hpq n <;> simp only [Pi.add_apply, Pi.zero_apply] at h ⊢ <;>
    have := hp n <;> have := hq n <;> omega

theorem isConeFinitelyBoundedBelow_nonnegPiSubmonoid :
    IsConeFinitelyBoundedBelow nonnegPiSubmonoid (nonnegPiSubmonoid : Set (ℕ → ℤ)) :=
  isConeFinitelyBoundedBelow_coe nonnegPiSubmonoid

theorem not_isConeDownwardFinite_nonnegPiSubmonoid :
    ¬ IsConeDownwardFinite nonnegPiSubmonoid (nonnegPiSubmonoid : Set (ℕ → ℤ)) := by
  intro hdf
  let ones : ℕ → ℤ := fun _ ↦ 1
  let e : ℕ → (ℕ → ℤ) := fun i n ↦ if n = i then 1 else 0
  have he_inj : Function.Injective e := fun i j hij ↦ by
    have h : (1 : ℤ) = if i = j then 1 else 0 := by simpa [e] using congrFun hij i
    split_ifs at h with hij'
    · exact hij'
    · omega
  have he_sub : Set.range e ⊆ {u ∈ (nonnegPiSubmonoid : Set (ℕ → ℤ)) |
      coneLE nonnegPiSubmonoid u ones} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨fun n ↦ by dsimp [e]; split_ifs <;> omega, ?_⟩
    rw [coneLE_iff_sub_mem, mem_nonnegPiSubmonoid_iff]
    intro n; dsimp [ones, e]; split_ifs <;> omega
  exact Set.infinite_range_of_injective he_inj ((hdf ones).subset he_sub)

/-- The submonoid `ℤ_{≥ 0}^{(ℕ)}` of finitely supported nonnegative sequences in `ℕ →₀ ℤ`. -/
def nonnegFinsuppSubmonoid : AddSubmonoid (ℕ →₀ ℤ) where
  carrier := {f | ∀ n : ℕ, 0 ≤ f n}
  add_mem' hf hg n := add_nonneg (hf n) (hg n)
  zero_mem' _ := le_rfl
theorem nonnegFinsuppSubmonoid_def :
    (nonnegFinsuppSubmonoid : Set (ℕ →₀ ℤ)) = {f | ∀ n : ℕ, 0 ≤ f n} := by rfl
@[simp] theorem mem_nonnegFinsuppSubmonoid_iff {f : ℕ →₀ ℤ} :
    f ∈ nonnegFinsuppSubmonoid ↔ ∀ n : ℕ, 0 ≤ f n := Iff.rfl

theorem isPointedSubmonoid_nonnegFinsuppSubmonoid :
    IsPointedSubmonoid nonnegFinsuppSubmonoid := by
  intro p q hp hq hpq; constructor <;> ext n <;>
    have h := DFunLike.congr_fun hpq n <;>
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h ⊢ <;>
    have := hp n <;> have := hq n <;> omega

theorem isConeFinitelyBoundedBelow_nonnegFinsuppSubmonoid :
    IsConeFinitelyBoundedBelow nonnegFinsuppSubmonoid (nonnegFinsuppSubmonoid : Set (ℕ →₀ ℤ)) :=
  isConeFinitelyBoundedBelow_coe nonnegFinsuppSubmonoid

theorem isConeDownwardFinite_nonnegFinsuppSubmonoid :
    IsConeDownwardFinite nonnegFinsuppSubmonoid (nonnegFinsuppSubmonoid : Set (ℕ →₀ ℤ)) := by
  rw [isConeDownwardFinite_coe_iff]; intro p _
  let S := {q ∈ (nonnegFinsuppSubmonoid : Set (ℕ →₀ ℤ)) | coneLE nonnegFinsuppSubmonoid q p}
  let res : (ℕ →₀ ℤ) → (p.support → ℤ) := fun q i ↦ q i.1
  have hbox : (Set.univ.pi fun i : p.support ↦ Set.Icc (0 : ℤ) (p i.1)).Finite :=
    Set.Finite.pi fun i ↦ Set.finite_Icc 0 (p i.1)
  have himg : res '' S ⊆ Set.univ.pi fun i : p.support ↦ Set.Icc (0 : ℤ) (p i.1) := by
    rintro _ ⟨q, ⟨hq0, hqp⟩, rfl⟩ i -
    exact ⟨hq0 i.1, sub_nonneg.mp ((coneLE_iff_sub_mem.mp hqp) i.1)⟩
  have hinj : Set.InjOn res S := by
    intro q₁ ⟨hq₁0, hq₁p⟩ q₂ ⟨hq₂0, hq₂p⟩ heq; ext n
    by_cases hn : n ∈ p.support
    · exact congrFun heq ⟨n, hn⟩
    · have hp0 : p n = 0 := Finsupp.notMem_support_iff.mp hn
      have := hq₁0 n; have := hq₂0 n
      have h₃ := (coneLE_iff_sub_mem.mp hq₁p) n; have h₄ := (coneLE_iff_sub_mem.mp hq₂p) n
      simp only [Finsupp.coe_sub, Pi.sub_apply, hp0] at h₃ h₄; omega
  exact (hbox.subset himg).of_finite_image hinj

/-- The root-difference subset `{e_i - e_{i + 1} | i ∈ ℕ}` in `ℕ →₀ ℤ`. -/
noncomputable def rootDiffSet : Set (ℕ →₀ ℤ) :=
  Set.range fun i : ℕ ↦ Finsupp.single i 1 - Finsupp.single (i + 1) 1
theorem rootDiffSet_def :
    rootDiffSet = Set.range fun i : ℕ ↦ Finsupp.single i 1 - Finsupp.single (i + 1) 1 := by rfl
@[simp] theorem mem_rootDiffSet_iff {u : ℕ →₀ ℤ} :
    u ∈ rootDiffSet ↔ ∃ i : ℕ, Finsupp.single i 1 - Finsupp.single (i + 1) 1 = u := by
  rw [rootDiffSet_def, Set.mem_range]

theorem isConeDownwardFinite_rootDiffSet :
    IsConeDownwardFinite nonnegFinsuppSubmonoid rootDiffSet := by
  intro p
  let f : ℕ → (ℕ →₀ ℤ) := fun i ↦ Finsupp.single i 1 - Finsupp.single (i + 1) 1
  let N : ℕ := p.support.sup (fun x ↦ x) + 1
  refine ((Finset.finite_toSet (Finset.range N)).image f).subset ?_
  rintro _ ⟨u_mem, hle⟩
  obtain ⟨i, rfl⟩ := mem_rootDiffSet_iff.mp u_mem
  refine ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
  by_contra hge
  have hi_not : i ∉ p.support := fun hi ↦ by have := Finset.le_sup (f := fun x ↦ x) hi; omega
  have hpi : p i = 0 := Finsupp.notMem_support_iff.mp hi_not
  have hval := (coneLE_iff_sub_mem.mp hle) i
  simp only [Finsupp.coe_sub, Pi.sub_apply, hpi, Finsupp.single_apply] at hval
  split_ifs at hval <;> omega

theorem not_isConeFinitelyBoundedBelow_rootDiffSet :
    ¬ IsConeFinitelyBoundedBelow nonnegFinsuppSubmonoid rootDiffSet := by
  rintro ⟨B, hB⟩
  let S : Finset ℕ := B.biUnion Finsupp.support
  let k : ℕ := S.sup (fun x ↦ x) + 1
  let u : ℕ →₀ ℤ := Finsupp.single k 1 - Finsupp.single (k + 1) 1
  obtain ⟨b, hbB, hbu⟩ := hB u (mem_rootDiffSet_iff.mpr ⟨k, rfl⟩)
  have hk_not : k + 1 ∉ b.support := fun hk ↦ by
    have hkS : k + 1 ∈ S := Finset.mem_biUnion.mpr ⟨b, hbB, hk⟩
    have := Finset.le_sup (f := fun x ↦ x) hkS; omega
  have hbk : b (k + 1) = 0 := Finsupp.notMem_support_iff.mp hk_not
  have hval := (coneLE_iff_sub_mem.mp hbu) (k + 1)
  simp only [u, Finsupp.coe_sub, Pi.sub_apply, hbk, Finsupp.single_apply] at hval
  split_ifs at hval <;> omega

/-! ### Closure Properties, Well-Foundedness, and Finite Sum Lemmas -/

theorem IsFinitelyBoundedBelow.mono {P : Type*} [LE P] {U U' : Set P}
    (hU : IsFinitelyBoundedBelow U) (hsub : U' ⊆ U) : IsFinitelyBoundedBelow U' :=
  let ⟨B, hB⟩ := hU; ⟨B, fun u hu ↦ hB u (hsub hu)⟩
theorem IsDownwardFinite.mono {P : Type*} [LE P] {U U' : Set P}
    (hU : IsDownwardFinite U) (hsub : U' ⊆ U) : IsDownwardFinite U' :=
  fun p ↦ (hU p).subset fun _ ⟨hu, hle⟩ ↦ ⟨hsub hu, hle⟩
theorem IsFinitelyBoundedBelow.empty {P : Type*} [LE P] : IsFinitelyBoundedBelow (∅ : Set P) :=
  ⟨∅, fun _ hu ↦ False.elim hu⟩
theorem IsDownwardFinite.empty {P : Type*} [LE P] : IsDownwardFinite (∅ : Set P) :=
  fun _ ↦ Set.finite_empty.subset fun _ ⟨hu, _⟩ ↦ hu
theorem IsFinitelyBoundedBelow.singleton {P : Type*} [Preorder P] (p : P) :
    IsFinitelyBoundedBelow ({p} : Set P) :=
  ⟨{p}, fun _ hu ↦ ⟨p, Finset.mem_singleton_self p, hu ▸ le_rfl⟩⟩
theorem IsDownwardFinite.singleton {P : Type*} [LE P] (p : P) :
    IsDownwardFinite ({p} : Set P) :=
  fun _ ↦ (Set.finite_singleton p).subset fun _ ⟨hu, _⟩ ↦ hu

theorem IsFinitelyBoundedBelow.union {P : Type*} [LE P] {U V : Set P}
    (hU : IsFinitelyBoundedBelow U) (hV : IsFinitelyBoundedBelow V) :
    IsFinitelyBoundedBelow (U ∪ V) := by
  classical
  obtain ⟨B₁, hB₁⟩ := hU; obtain ⟨B₂, hB₂⟩ := hV
  refine ⟨B₁ ∪ B₂, fun u hu ↦ ?_⟩
  rcases hu with hu | hv
  · obtain ⟨b, hb, hle⟩ := hB₁ u hu; exact ⟨b, Finset.mem_union_left B₂ hb, hle⟩
  · obtain ⟨b, hb, hle⟩ := hB₂ u hv; exact ⟨b, Finset.mem_union_right B₁ hb, hle⟩

theorem IsDownwardFinite.union {P : Type*} [LE P] {U V : Set P}
    (hU : IsDownwardFinite U) (hV : IsDownwardFinite V) : IsDownwardFinite (U ∪ V) :=
  fun p ↦ ((hU p).union (hV p)).subset fun _ ⟨huv, hle⟩ ↦
    huv.elim (fun hu ↦ Or.inl ⟨hu, hle⟩) (fun hv ↦ Or.inr ⟨hv, hle⟩)

section ConeClosure
variable {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}

theorem IsConeFinitelyBoundedBelow.mono {U U' : Set Γ}
    (hU : IsConeFinitelyBoundedBelow Q U) (hsub : U' ⊆ U) : IsConeFinitelyBoundedBelow Q U' :=
  let ⟨B, hB⟩ := hU; ⟨B, fun u hu ↦ hB u (hsub hu)⟩
theorem IsConeDownwardFinite.mono {U U' : Set Γ}
    (hU : IsConeDownwardFinite Q U) (hsub : U' ⊆ U) : IsConeDownwardFinite Q U' :=
  fun p ↦ (hU p).subset fun _ ⟨hu, hle⟩ ↦ ⟨hsub hu, hle⟩
theorem IsConeFinitelyBoundedBelow.empty (Q : AddSubmonoid Γ) :
    IsConeFinitelyBoundedBelow Q (∅ : Set Γ) := ⟨∅, fun _ hu ↦ False.elim hu⟩
theorem IsConeDownwardFinite.empty (Q : AddSubmonoid Γ) :
    IsConeDownwardFinite Q (∅ : Set Γ) := fun _ ↦ Set.finite_empty.subset fun _ ⟨hu, _⟩ ↦ hu
theorem IsConeFinitelyBoundedBelow.singleton (Q : AddSubmonoid Γ) (g : Γ) :
    IsConeFinitelyBoundedBelow Q ({g} : Set Γ) :=
  ⟨{g}, fun _ hu ↦ ⟨g, Finset.mem_singleton_self g, hu ▸ coneLE_refl Q g⟩⟩
theorem IsConeDownwardFinite.singleton (Q : AddSubmonoid Γ) (g : Γ) :
    IsConeDownwardFinite Q ({g} : Set Γ) :=
  fun _ ↦ (Set.finite_singleton g).subset fun _ ⟨hu, _⟩ ↦ hu

theorem IsConeFinitelyBoundedBelow.union {U V : Set Γ}
    (hU : IsConeFinitelyBoundedBelow Q U) (hV : IsConeFinitelyBoundedBelow Q V) :
    IsConeFinitelyBoundedBelow Q (U ∪ V) := by
  let _ : LE Γ := ⟨coneLE Q⟩; exact IsFinitelyBoundedBelow.union (P := Γ) hU hV

theorem IsConeDownwardFinite.union {U V : Set Γ}
    (hU : IsConeDownwardFinite Q U) (hV : IsConeDownwardFinite Q V) :
    IsConeDownwardFinite Q (U ∪ V) := by
  let _ : LE Γ := ⟨coneLE Q⟩; exact IsDownwardFinite.union (P := Γ) hU hV

theorem IsConeFinitelyBoundedBelow.iUnion_finset {ι : Type*} (s : Finset ι) {U : ι → Set Γ}
    (hU : ∀ i ∈ s, IsConeFinitelyBoundedBelow Q (U i)) :
    IsConeFinitelyBoundedBelow Q (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsConeFinitelyBoundedBelow.empty Q
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hU a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

theorem IsConeDownwardFinite.iUnion_finset {ι : Type*} (s : Finset ι) {U : ι → Set Γ}
    (hU : ∀ i ∈ s, IsConeDownwardFinite Q (U i)) :
    IsConeDownwardFinite Q (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsConeDownwardFinite.empty Q
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hU a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

theorem IsConeFinitelyBoundedBelow.image_add_left {U : Set Γ}
    (hU : IsConeFinitelyBoundedBelow Q U) (g : Γ) :
    IsConeFinitelyBoundedBelow Q ((g + ·) '' U) := by
  classical
  obtain ⟨B, hB⟩ := hU; refine ⟨B.image (g + ·), ?_⟩
  rintro _ ⟨u, hu, rfl⟩; obtain ⟨b, hb, hle⟩ := hB u hu
  exact ⟨g + b, Finset.mem_image_of_mem _ hb, (coneLE_add_left_iff g).mpr hle⟩

theorem IsConeFinitelyBoundedBelow.image_sub_right {U : Set Γ}
    (hU : IsConeFinitelyBoundedBelow Q U) (g : Γ) :
    IsConeFinitelyBoundedBelow Q ((· - g) '' U) := by
  have heq : ((· - g) '' U) = ((-g + ·) '' U) := by ext; simp [sub_eq_neg_add]
  exact heq ▸ hU.image_add_left (-g)

theorem IsConeDownwardFinite.image_add_left {U : Set Γ}
    (hU : IsConeDownwardFinite Q U) (g : Γ) : IsConeDownwardFinite Q ((g + ·) '' U) := by
  intro p; refine ((hU (p - g)).image (g + ·)).subset ?_
  rintro _ ⟨⟨u, hu, rfl⟩, hle⟩; refine ⟨u, ⟨hu, ?_⟩, rfl⟩
  rw [coneLE_iff_sub_mem] at hle ⊢
  have heq : p - g - u = p - (g + u) := by abel
  rwa [heq]

theorem IsConeDownwardFinite.image_sub_right {U : Set Γ}
    (hU : IsConeDownwardFinite Q U) (g : Γ) : IsConeDownwardFinite Q ((· - g) '' U) := by
  have heq : ((· - g) '' U) = ((-g + ·) '' U) := by ext; simp [sub_eq_neg_add]
  exact heq ▸ hU.image_add_left (-g)

/-- Every downward-finite subset `U` of `(P, ≤)` is well-founded under strict inequality. -/
theorem isDownwardFinite_wellFounded {P : Type*} [PartialOrder P] {U : Set P}
    (hU : IsDownwardFinite U) : WellFounded (fun a b : U ↦ (a : P) < b) := by
  classical
  have hacc : ∀ (n : ℕ) (a : U), (hU a.1).toFinset.card ≤ n →
      Acc (fun x y : U ↦ (x : P) < y) a := by
    intro n; induction n with
    | zero =>
      intro a hcard
      have hmem : a.1 ∈ (hU a.1).toFinset := (hU a.1).mem_toFinset.mpr ⟨a.2, le_rfl⟩
      exact False.elim (Nat.not_lt.mpr hcard (Finset.card_pos.mpr ⟨a.1, hmem⟩))
    | succ n ih =>
      intro a hcard; refine Acc.intro a fun b hba ↦ ih b ?_
      have hssub : (hU b.1).toFinset ⊂ (hU a.1).toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨huU, hub⟩ := (hU b.1).mem_toFinset.mp hu
          exact (hU a.1).mem_toFinset.mpr ⟨huU, hub.trans hba.le⟩
        · have ha_mem : a.1 ∈ (hU a.1).toFinset := (hU a.1).mem_toFinset.mpr ⟨a.2, le_rfl⟩
          rw [← heq] at ha_mem
          exact lt_irrefl a.1 (((hU b.1).mem_toFinset.mp ha_mem).2.trans_lt hba)
      exact Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
  exact ⟨fun a ↦ hacc (hU a.1).toFinset.card a le_rfl⟩

/-- If `Q` is pointed and `U ⊆ Γ` is downward finite, then `coneLT Q` is well-founded on `U`. -/
theorem wellFounded_coneLT_of_isConeDownwardFinite {U : Set Γ} (hQ : IsPointedSubmonoid Q)
    (hU : IsConeDownwardFinite Q U) : WellFounded (fun a b : U ↦ coneLT Q (a : Γ) b) := by
  let _ : PartialOrder Γ := conePartialOrder Q hQ; exact isDownwardFinite_wellFounded (P := Γ) hU

/-- Every nonempty subset `S` of a downward-finite set `U ⊆ Γ` has a `coneLE Q`-minimal element. -/
theorem exists_coneLE_minimal_of_nonempty {U : Set Γ} (hQ : IsPointedSubmonoid Q)
    (hU : IsConeDownwardFinite Q U) {S : Set Γ} (hSU : S ⊆ U) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, coneLE Q s m → s = m := by
  have wf := wellFounded_coneLT_of_isConeDownwardFinite hQ (hU.mono hSU)
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨hS.some, hS.some_mem⟩, trivial⟩
  exact ⟨m.1, m.2, fun s hs hle ↦ by by_contra hne; exact hm ⟨s, hs⟩ trivial ⟨hle, hne⟩⟩

/-- Left projection finiteness for bounded-sum pairs `g + h ≤_Q u`. -/
theorem finite_left_of_coneLE_add {V W : Set Γ} (hVd : IsConeDownwardFinite Q V)
    (hWb : IsConeFinitelyBoundedBelow Q W) (u : Γ) :
    {g ∈ V | ∃ h ∈ W, coneLE Q (g + h) u}.Finite := by
  obtain ⟨B, hB⟩ := hWb
  refine (B.finite_toSet.biUnion fun b _ ↦ hVd (u - b)).subset ?_
  rintro g ⟨hgV, h, hhW, hgh⟩; obtain ⟨b, hbB, hbh⟩ := hB h hhW
  refine Set.mem_biUnion hbB ⟨hgV, coneLE_iff_sub_mem.mpr ?_⟩
  have heq : u - b - g = (u - (g + h)) + (h - b) := by abel
  rw [heq]; exact Q.add_mem (coneLE_iff_sub_mem.mp hgh) (coneLE_iff_sub_mem.mp hbh)

/-- Right projection finiteness for bounded-sum pairs `g + h ≤_Q u`. -/
theorem finite_right_of_coneLE_add {V W : Set Γ} (hVb : IsConeFinitelyBoundedBelow Q V)
    (hWd : IsConeDownwardFinite Q W) (u : Γ) :
    {h ∈ W | ∃ g ∈ V, coneLE Q (g + h) u}.Finite := by
  simpa only [add_comm] using finite_left_of_coneLE_add hWd hVb u

/-- Finiteness of pairs `(g, h) ∈ V × W` satisfying `g + h ≤_Q u`. -/
theorem finite_prod_of_coneLE_add {V W : Set Γ} (hVb : IsConeFinitelyBoundedBelow Q V)
    (hVd : IsConeDownwardFinite Q V) (hWb : IsConeFinitelyBoundedBelow Q W)
    (hWd : IsConeDownwardFinite Q W) (u : Γ) :
    {p : Γ × Γ | p.1 ∈ V ∧ p.2 ∈ W ∧ coneLE Q (p.1 + p.2) u}.Finite :=
  ((finite_left_of_coneLE_add hVd hWb u).prod (finite_right_of_coneLE_add hVb hWd u)).subset
    fun ⟨_, _⟩ ⟨hgV, hhW, hle⟩ ↦ ⟨⟨hgV, _, hhW, hle⟩, ⟨hhW, _, hgV, hle⟩⟩

/-- Exact-fiber finiteness of pairs `(g, h) ∈ V × W` with `g + h = u`. -/
theorem finite_prod_of_add_eq {V W : Set Γ} (hVb : IsConeFinitelyBoundedBelow Q V)
    (hVd : IsConeDownwardFinite Q V) (hWb : IsConeFinitelyBoundedBelow Q W)
    (hWd : IsConeDownwardFinite Q W) (u : Γ) :
    {p : Γ × Γ | p.1 ∈ V ∧ p.2 ∈ W ∧ p.1 + p.2 = u}.Finite :=
  (finite_prod_of_coneLE_add hVb hVd hWb hWd u).subset
    fun _ ⟨hg, hh, heq⟩ ↦ ⟨hg, hh, heq ▸ coneLE_refl Q u⟩

/-- Pointwise sum of two finitely bounded below sets in `Γ` is finitely bounded below. -/
theorem IsConeFinitelyBoundedBelow.add {V W : Set Γ} (hV : IsConeFinitelyBoundedBelow Q V)
    (hW : IsConeFinitelyBoundedBelow Q W) : IsConeFinitelyBoundedBelow Q (V + W) := by
  classical
  obtain ⟨B₁, hB₁⟩ := hV; obtain ⟨B₂, hB₂⟩ := hW; refine ⟨B₁ + B₂, ?_⟩
  rintro _ ⟨v, hv, w, hw, rfl⟩
  obtain ⟨b₁, hb₁, hle₁⟩ := hB₁ v hv; obtain ⟨b₂, hb₂, hle₂⟩ := hB₂ w hw
  exact ⟨b₁ + b₂, Finset.add_mem_add hb₁ hb₂, coneLE_add hle₁ hle₂⟩

/-- Pointwise sum of two BDF sets in `Γ` is downward finite. -/
theorem IsConeDownwardFinite.add {V W : Set Γ} (hVb : IsConeFinitelyBoundedBelow Q V)
    (hVd : IsConeDownwardFinite Q V) (hWb : IsConeFinitelyBoundedBelow Q W)
    (hWd : IsConeDownwardFinite Q W) : IsConeDownwardFinite Q (V + W) :=
  fun u ↦ ((finite_prod_of_coneLE_add hVb hVd hWb hWd u).image fun p ↦ p.1 + p.2).subset <| by
    rintro _ ⟨⟨v, hv, w, hw, rfl⟩, hle⟩; exact ⟨(v, w), ⟨hv, hw, hle⟩, rfl⟩

end ConeClosure

/-! ## Formal Cone Laurent Series `BDFSeries Q` and `ConeSeries Q` -/

/-- Formal Laurent series `a = ∑ g, a_g t^g` over `ℤ` whose support is downward finite and
finitely bounded below with respect to `Q` (`ℤ[[Q]]{Γ}`). -/
structure BDFSeries {Γ : Type*} [AddCommGroup Γ] (Q : AddSubmonoid Γ) where
  /-- Coefficient function `g ↦ a_g`. -/
  coeff : Γ → ℤ
  /-- Support of `coeff` is downward finite with respect to `Q`. -/
  isConeDownwardFinite_support : IsConeDownwardFinite Q (Function.support coeff)
  /-- Support of `coeff` is finitely bounded below with respect to `Q`. -/
  isConeFinitelyBoundedBelow_support : IsConeFinitelyBoundedBelow Q (Function.support coeff)

namespace BDFSeries
section RingStructure
variable {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}

instance : DFunLike (BDFSeries Q) Γ (fun _ ↦ ℤ) where
  coe := BDFSeries.coeff
  coe_injective := by intro a b h; cases a; cases b; congr

@[simp] theorem coeff_eq_coe (a : BDFSeries Q) : a.coeff = ⇑a := by rfl
@[simp] theorem mk_apply (f : Γ → ℤ) (hdf : IsConeDownwardFinite Q (Function.support f))
    (hfbb : IsConeFinitelyBoundedBelow Q (Function.support f)) (g : Γ) :
    (BDFSeries.mk f hdf hfbb : BDFSeries Q) g = f g := by rfl
@[ext] theorem ext {a b : BDFSeries Q} (h : ∀ g : Γ, a g = b g) : a = b := DFunLike.ext a b h

/-- The support `{g : Γ | a g ≠ 0}` of `a : BDFSeries Q`. -/
def support (a : BDFSeries Q) : Set Γ := Function.support ⇑a
theorem support_def (a : BDFSeries Q) : a.support = Function.support ⇑a := by rfl
@[simp] theorem mem_support_iff {a : BDFSeries Q} {g : Γ} : g ∈ a.support ↔ a g ≠ 0 := by
  rw [support_def, Function.mem_support]
theorem isConeDownwardFinite (a : BDFSeries Q) : IsConeDownwardFinite Q a.support := by
  rw [support_def]; exact a.isConeDownwardFinite_support
theorem isConeFinitelyBoundedBelow (a : BDFSeries Q) :
    IsConeFinitelyBoundedBelow Q a.support := by
  rw [support_def]; exact a.isConeFinitelyBoundedBelow_support

instance : Zero (BDFSeries Q) where
  zero := ⟨0, by simpa [Function.support_zero] using IsConeDownwardFinite.empty Q,
    by simpa [Function.support_zero] using IsConeFinitelyBoundedBelow.empty Q⟩
@[simp] theorem zero_apply (g : Γ) : (0 : BDFSeries Q) g = 0 := by rfl
@[simp] theorem support_zero : (0 : BDFSeries Q).support = ∅ := by ext; simp

instance : Add (BDFSeries Q) where
  add a b := ⟨⇑a + ⇑b,
    (a.isConeDownwardFinite_support.union b.isConeDownwardFinite_support).mono
      (Function.support_add ⇑a ⇑b),
    (a.isConeFinitelyBoundedBelow_support.union b.isConeFinitelyBoundedBelow_support).mono
      (Function.support_add ⇑a ⇑b)⟩
@[simp] theorem add_apply (a b : BDFSeries Q) (g : Γ) : (a + b) g = a g + b g := by rfl

instance : Neg (BDFSeries Q) where
  neg a := ⟨-⇑a, by simpa [Function.support_neg] using a.isConeDownwardFinite_support,
    by simpa [Function.support_neg] using a.isConeFinitelyBoundedBelow_support⟩
@[simp] theorem neg_apply (a : BDFSeries Q) (g : Γ) : (-a) g = -a g := by rfl

instance : Sub (BDFSeries Q) where
  sub a b := ⟨⇑a - ⇑b,
    (a.isConeDownwardFinite_support.union b.isConeDownwardFinite_support).mono
      (Function.support_sub ⇑a ⇑b),
    (a.isConeFinitelyBoundedBelow_support.union b.isConeFinitelyBoundedBelow_support).mono
      (Function.support_sub ⇑a ⇑b)⟩
@[simp] theorem sub_apply (a b : BDFSeries Q) (g : Γ) : (a - b) g = a g - b g := by rfl

instance : SMul ℕ (BDFSeries Q) where
  smul n a := ⟨fun g ↦ n • a g,
    a.isConeDownwardFinite_support.mono fun g hg h0 ↦ hg (by change a g = 0 at h0; simp [h0]),
    a.isConeFinitelyBoundedBelow_support.mono
      fun g hg h0 ↦ hg (by change a g = 0 at h0; simp [h0])⟩
theorem nsmul_apply (n : ℕ) (a : BDFSeries Q) (g : Γ) : (n • a) g = n • a g := by rfl

instance : SMul ℤ (BDFSeries Q) where
  smul z a := ⟨fun g ↦ z • a g,
    a.isConeDownwardFinite_support.mono fun g hg h0 ↦ hg (by change a g = 0 at h0; simp [h0]),
    a.isConeFinitelyBoundedBelow_support.mono
      fun g hg h0 ↦ hg (by change a g = 0 at h0; simp [h0])⟩
theorem zsmul_apply (z : ℤ) (a : BDFSeries Q) (g : Γ) : (z • a) g = z • a g := by rfl

instance : AddCommGroup (BDFSeries Q) :=
  DFunLike.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl)

/-- Coefficient evaluation at `g : Γ` as an additive group homomorphism `BDFSeries Q →+ ℤ`. -/
def evalAddMonoidHom (Q : AddSubmonoid Γ) (g : Γ) : BDFSeries Q →+ ℤ where
  toFun a := a g
  map_zero' := by exact zero_apply g
  map_add' a b := by exact add_apply a b g
@[simp] theorem evalAddMonoidHom_apply (Q : AddSubmonoid Γ) (g : Γ) (a : BDFSeries Q) :
    evalAddMonoidHom Q g a = a g := by rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BDFSeries Q) (g : Γ) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := by
  simpa only [evalAddMonoidHom_apply] using map_sum (evalAddMonoidHom Q g) f s

/-- Finiteness of the convolution fiber `{(g, h) | a g ≠ 0 ∧ b h ≠ 0 ∧ g + h = u}`. -/
theorem mulSupport_finite (a b : BDFSeries Q) (u : Γ) :
    {p : Γ × Γ | a p.1 ≠ 0 ∧ b p.2 ≠ 0 ∧ p.1 + p.2 = u}.Finite :=
  finite_prod_of_add_eq a.isConeFinitelyBoundedBelow_support a.isConeDownwardFinite_support
    b.isConeFinitelyBoundedBelow_support b.isConeDownwardFinite_support u

/-- The finite set of pairs `(g, h)` contributing nontrivially to `(a * b) u`. -/
noncomputable def mulSupportFinset (a b : BDFSeries Q) (u : Γ) : Finset (Γ × Γ) :=
  (mulSupport_finite a b u).toFinset
theorem mulSupportFinset_def (a b : BDFSeries Q) (u : Γ) :
    mulSupportFinset a b u = (mulSupport_finite a b u).toFinset := by rfl
@[simp] theorem mem_mulSupportFinset_iff {a b : BDFSeries Q} {u : Γ} {p : Γ × Γ} :
    p ∈ mulSupportFinset a b u ↔ a p.1 ≠ 0 ∧ b p.2 ≠ 0 ∧ p.1 + p.2 = u := by
  rw [mulSupportFinset_def, Set.Finite.mem_toFinset]; rfl

private theorem support_mul_subset_add (a b : BDFSeries Q) :
    Function.support (fun u : Γ ↦ ∑ p ∈ mulSupportFinset a b u, a p.1 * b p.2) ⊆
      Function.support ⇑a + Function.support ⇑b := by
  intro u hu
  obtain ⟨⟨g, h⟩, hmem⟩ := Finset.nonempty_of_ne_empty (s := mulSupportFinset a b u)
    fun he ↦ hu (by simp [he])
  rw [mem_mulSupportFinset_iff] at hmem; exact ⟨g, hmem.1, h, hmem.2.1, hmem.2.2⟩

noncomputable instance : Mul (BDFSeries Q) where
  mul a b :=
    { coeff := fun u ↦ ∑ p ∈ mulSupportFinset a b u, a p.1 * b p.2
      isConeDownwardFinite_support := by
        exact (IsConeDownwardFinite.add a.isConeFinitelyBoundedBelow_support
          a.isConeDownwardFinite_support b.isConeFinitelyBoundedBelow_support
          b.isConeDownwardFinite_support).mono (support_mul_subset_add a b)
      isConeFinitelyBoundedBelow_support := by
        exact (a.isConeFinitelyBoundedBelow_support.add
          b.isConeFinitelyBoundedBelow_support).mono (support_mul_subset_add a b) }

theorem mul_apply (a b : BDFSeries Q) (u : Γ) :
    (a * b) u = ∑ p ∈ mulSupportFinset a b u, a p.1 * b p.2 := by rfl
theorem mul_support_subset (a b : BDFSeries Q) :
    (a * b).support ⊆ a.support + b.support := by
  rw [support_def, support_def, support_def]; exact support_mul_subset_add a b

/-- Rewriting `(a * b) u` over any finite superset `S` of `mulSupportFinset a b u` in the fiber. -/
theorem mul_apply_eq_sum_of_subset (a b : BDFSeries Q) (u : Γ) {S : Finset (Γ × Γ)}
    (hsub : mulSupportFinset a b u ⊆ S) (hfiber : ∀ p ∈ S, p.1 + p.2 = u) :
    (a * b) u = ∑ p ∈ S, a p.1 * b p.2 := by
  rw [mul_apply]; refine Finset.sum_subset hsub fun p hpS hpnot ↦ ?_
  rw [mem_mulSupportFinset_iff] at hpnot
  by_cases ha : a p.1 = 0
  · simp [ha]
  · have hb : b p.2 = 0 := by by_contra hb; exact hpnot ⟨ha, hb, hfiber p hpS⟩
    simp [hb]

/-- Expression of `(a * b) u` as an unconditional `tsum` over `{p : Γ × Γ // p.1 + p.2 = u}`. -/
theorem mul_apply_eq_tsum (a b : BDFSeries Q) (u : Γ) :
    (a * b) u = ∑' p : {p : Γ × Γ // p.1 + p.2 = u}, a (p : Γ × Γ).1 * b (p : Γ × Γ).2 := by
  classical
  let s : Finset {p : Γ × Γ // p.1 + p.2 = u} :=
    (mulSupportFinset a b u).subtype fun p ↦ p.1 + p.2 = u
  have htsum : (∑' p : {p : Γ × Γ // p.1 + p.2 = u}, a (p : Γ × Γ).1 * b (p : Γ × Γ).2) =
      ∑ p ∈ s, a (p : Γ × Γ).1 * b (p : Γ × Γ).2 := by
    refine tsum_eq_sum fun p hp ↦ ?_
    have hp' : p.1 ∉ mulSupportFinset a b u := fun hm ↦ hp (Finset.mem_subtype.mpr hm)
    rw [mem_mulSupportFinset_iff] at hp'
    by_cases ha : a p.1.1 = 0
    · simp [ha]
    · have hb : b p.1.2 = 0 := by by_contra hb; exact hp' ⟨ha, hb, p.2⟩
      simp [hb]
  rw [htsum, mul_apply]
  exact (Finset.sum_subtype_of_mem (fun p : Γ × Γ ↦ a p.1 * b p.2)
    fun _ hp ↦ (mem_mulSupportFinset_iff.mp hp).2.2).symm

/-- Monomial series `c • t^g` in `BDFSeries Q`. -/
noncomputable def monomial (Q : AddSubmonoid Γ) (g : Γ) (c : ℤ) : BDFSeries Q where
  coeff h := @ite ℤ (h = g) (Classical.propDecidable (h = g)) c 0
  isConeDownwardFinite_support := by
    classical
    refine (IsConeDownwardFinite.singleton Q g).mono fun h hh ↦ ?_
    by_contra hne; exact hh (ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq))
  isConeFinitelyBoundedBelow_support := by
    classical
    refine (IsConeFinitelyBoundedBelow.singleton Q g).mono fun h hh ↦ ?_
    by_contra hne; exact hh (ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq))

@[simp] theorem monomial_apply [DecidableEq Γ] (Q : AddSubmonoid Γ) (g : Γ) (c : ℤ) (h : Γ) :
    monomial Q g c h = if h = g then c else 0 := by
  change @ite ℤ (h = g) (Classical.propDecidable (h = g)) c 0 = if h = g then c else 0; congr
theorem monomial_apply_self (Q : AddSubmonoid Γ) (g : Γ) (c : ℤ) : monomial Q g c g = c := by
  classical simp
theorem monomial_apply_of_ne (Q : AddSubmonoid Γ) {g h : Γ} (c : ℤ) (hne : h ≠ g) :
    monomial Q g c h = 0 := by classical simp [hne]

theorem monomial_mul_apply (Q : AddSubmonoid Γ) (g : Γ) (c : ℤ) (a : BDFSeries Q) (u : Γ) :
    (monomial Q g c * a) u = c * a (u - g) := by
  classical
  have hsub : mulSupportFinset (monomial Q g c) a u ⊆ {(g, u - g)} := by
    intro ⟨x, y⟩ hp; rw [mem_mulSupportFinset_iff] at hp
    have hxg : x = g := by by_contra hne; exact hp.1 (by simp [hne])
    subst hxg; exact Finset.mem_singleton.mpr (Prod.ext rfl (eq_sub_of_add_eq' hp.2.2))
  rw [mul_apply_eq_sum_of_subset (monomial Q g c) a u hsub
    (by intro p hp; rw [Finset.mem_singleton] at hp; rw [hp]; exact add_sub_cancel g u)]; simp

private theorem mul_apply_eq_sum_filter [DecidableEq Γ] (a b : BDFSeries Q) (u : Γ)
    {G H : Finset Γ} (hGH : ∀ g h, a g ≠ 0 → b h ≠ 0 → g + h = u → g ∈ G ∧ h ∈ H) :
    (a * b) u = ∑ g ∈ G, ∑ h ∈ H, if g + h = u then a g * b h else 0 := by
  have hsub : mulSupportFinset a b u ⊆ (G ×ˢ H).filter fun p ↦ p.1 + p.2 = u := by
    intro ⟨g, h⟩ hp; rw [mem_mulSupportFinset_iff] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hGH g h hp.1 hp.2.1 hp.2.2), hp.2.2⟩
  rw [mul_apply_eq_sum_of_subset a b u hsub fun _ hp ↦ (Finset.mem_filter.mp hp).2,
    Finset.sum_filter, Finset.sum_product]

private theorem mul_comm_aux (a b : BDFSeries Q) : a * b = b * a := by
  ext u; rw [mul_apply, mul_apply]
  refine Finset.sum_equiv (Equiv.prodComm Γ Γ) (fun p ↦ ?_) (fun p _ ↦ mul_comm (a p.1) (b p.2))
  simp [add_comm, and_left_comm]

private theorem left_distrib_aux (a b c : BDFSeries Q) : a * (b + c) = a * b + a * c := by
  classical
  ext u
  let S := mulSupportFinset a (b + c) u ∪ mulSupportFinset a b u ∪ mulSupportFinset a c u
  have hfS : ∀ p ∈ S, p.1 + p.2 = u := by
    intro p hp; simp only [S, Finset.mem_union, mem_mulSupportFinset_iff] at hp
    rcases hp with (hp | hp) | hp <;> exact hp.2.2
  rw [add_apply,
    mul_apply_eq_sum_of_subset a (b + c) u
      (Finset.subset_union_left.trans Finset.subset_union_left) hfS,
    mul_apply_eq_sum_of_subset a b u
      (Finset.subset_union_right.trans Finset.subset_union_left) hfS,
    mul_apply_eq_sum_of_subset a c u Finset.subset_union_right hfS, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]

private theorem mul_three_eq_sum [DecidableEq Γ] (a b c : BDFSeries Q) (w : Γ)
    {Gf Hf Kf : Finset Γ} (hK_supp : ∀ k ∈ Kf, c k ≠ 0)
    (hmem : ∀ g h k, a g ≠ 0 → b h ≠ 0 → c k ≠ 0 → g + h + k = w → g ∈ Gf ∧ h ∈ Hf ∧ k ∈ Kf) :
    (a * b * c) w =
      ∑ g ∈ Gf, ∑ h ∈ Hf, ∑ k ∈ Kf, if g + h + k = w then a g * b h * c k else 0 := by
  rw [mul_apply_eq_sum_filter (a * b) c w (G := Gf + Hf) (H := Kf) fun u k habu hck huk ↦ by
    obtain ⟨g, hag, h, hbh, rfl⟩ := support_mul_subset_add a b habu
    obtain ⟨hgG, hhH, hkK⟩ := hmem g h k hag hbh hck huk
    exact ⟨Finset.add_mem_add hgG hhH, hkK⟩, Finset.sum_comm]
  have hstep : ∀ k ∈ Kf, (∑ u ∈ Gf + Hf, if u + k = w then (a * b) u * c k else 0) =
      ∑ g ∈ Gf, ∑ h ∈ Hf, if g + h + k = w then a g * b h * c k else 0 := by
    intro k hkK
    trans ∑ u ∈ Gf + Hf, ∑ g ∈ Gf, ∑ h ∈ Hf,
        if u + k = w ∧ g + h = u then a g * b h * c k else 0
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs with huk
      · rw [mul_apply_eq_sum_filter a b u (G := Gf) (H := Hf) fun g h hag hbh hgh ↦ by
          obtain ⟨hgG, hhH, -⟩ := hmem g h k hag hbh (hK_supp k hkK) (by rw [hgh, huk])
          exact ⟨hgG, hhH⟩, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp_all
      · symm; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [huk]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.sum_eq_single (g + h)]
      · simp
      · intro _ _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.add_mem_add hg hh))
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem mul_assoc_aux (a b c : BDFSeries Q) : a * b * c = a * (b * c) := by
  classical
  ext w
  have hG := finite_left_of_coneLE_add a.isConeDownwardFinite_support
    (b.isConeFinitelyBoundedBelow_support.add c.isConeFinitelyBoundedBelow_support) w
  have hH := finite_left_of_coneLE_add b.isConeDownwardFinite_support
    (a.isConeFinitelyBoundedBelow_support.add c.isConeFinitelyBoundedBelow_support) w
  have hK := finite_right_of_coneLE_add
    (a.isConeFinitelyBoundedBelow_support.add b.isConeFinitelyBoundedBelow_support)
    c.isConeDownwardFinite_support w
  let Gf := hG.toFinset; let Hf := hH.toFinset; let Kf := hK.toFinset
  have hmem : ∀ g h k : Γ, a g ≠ 0 → b h ≠ 0 → c k ≠ 0 → g + h + k = w →
      g ∈ Gf ∧ h ∈ Hf ∧ k ∈ Kf := by
    intro g h k hag hbh hck hghk
    refine ⟨hG.mem_toFinset.mpr ⟨hag, h + k, ⟨h, hbh, k, hck, rfl⟩, ?_⟩,
      hH.mem_toFinset.mpr ⟨hbh, g + k, ⟨g, hag, k, hck, rfl⟩, ?_⟩,
      hK.mem_toFinset.mpr ⟨hck, g + h, ⟨g, hag, h, hbh, rfl⟩, hghk ▸ coneLE_refl Q w⟩⟩
    · rw [← add_assoc, hghk]; exact coneLE_refl Q w
    · have heq : h + (g + k) = g + h + k := by abel
      rw [heq, hghk]; exact coneLE_refl Q w
  rw [mul_comm_aux a (b * c), mul_comm_aux b c,
    mul_three_eq_sum a b c w (fun _ hk ↦ (hK.mem_toFinset.mp hk).1) hmem,
    mul_three_eq_sum c b a w (Gf := Kf) (Hf := Hf) (Kf := Gf)
      (fun _ hg ↦ (hG.mem_toFinset.mp hg).1) fun k h g hck hbh hag hkhg ↦ by
        have heq : g + h + k = k + h + g := by abel
        obtain ⟨hgG, hhH, hkK⟩ := hmem g h k hag hbh hck (heq.trans hkhg)
        exact ⟨hkK, hhH, hgG⟩]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  have heq : g + h + k = k + h + g := by abel
  rw [heq]; split_ifs <;> ring

noncomputable instance : One (BDFSeries Q) where one := monomial Q 0 1
theorem one_def : (1 : BDFSeries Q) = monomial Q 0 1 := by rfl
@[simp] theorem one_apply [DecidableEq Γ] (g : Γ) :
    (1 : BDFSeries Q) g = if g = 0 then 1 else 0 := by rw [one_def, monomial_apply]
theorem one_apply_zero : (1 : BDFSeries Q) 0 = 1 := monomial_apply_self Q 0 1
theorem one_apply_of_ne {g : Γ} (hg : g ≠ 0) : (1 : BDFSeries Q) g = 0 :=
  monomial_apply_of_ne Q 1 hg

noncomputable instance : CommRing (BDFSeries Q) where
  one_mul a := by ext u; simp [one_def, monomial_mul_apply]
  mul_one a := by rw [mul_comm_aux]; ext u; simp [one_def, monomial_mul_apply]
  zero_mul a := by ext u; rw [zero_apply, mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  mul_zero a := by ext u; rw [zero_apply, mul_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  left_distrib a b c := by exact left_distrib_aux a b c
  right_distrib a b c := by
    rw [mul_comm_aux (a + b) c, left_distrib_aux, mul_comm_aux c a, mul_comm_aux c b]
  mul_assoc a b c := by exact mul_assoc_aux a b c
  mul_comm a b := by exact mul_comm_aux a b
  natCast n := monomial Q 0 n
  natCast_zero := by
    ext g; by_cases hg : g = 0
    · subst hg; simp [monomial_apply_self]
    · simp [monomial_apply_of_ne Q _ hg]
  natCast_succ n := by
    ext g; change monomial Q 0 ↑(n + 1) g = monomial Q 0 ↑n g + (1 : BDFSeries Q) g
    by_cases hg : g = 0
    · subst hg; simp [monomial_apply_self, one_apply_zero, Nat.cast_add]
    · simp [monomial_apply_of_ne Q _ hg, one_apply_of_ne hg]
  intCast z := monomial Q 0 z
  intCast_ofNat _ := by rfl
  intCast_negSucc n := by
    ext g; change monomial Q 0 (Int.negSucc n) g = -(monomial Q 0 ↑(n + 1)) g
    by_cases hg : g = 0
    · subst hg; simp [monomial_apply_self, Int.negSucc_eq]
    · simp [monomial_apply_of_ne Q _ hg]

@[simp] theorem natCast_mul_apply (n : ℕ) (a : BDFSeries Q) (g : Γ) :
    ((n : BDFSeries Q) * a) g = n * a g := by
  change (monomial Q 0 n * a) g = n * a g; simp [monomial_mul_apply]

@[simp] theorem intCast_mul_apply (z : ℤ) (a : BDFSeries Q) (g : Γ) :
    ((z : BDFSeries Q) * a) g = z * a g := by
  change (monomial Q 0 z * a) g = z * a g; simp [monomial_mul_apply]

/-- The basis monomial `t^g := monomial Q g 1` in `BDFSeries Q`. -/
noncomputable def tPow (Q : AddSubmonoid Γ) (g : Γ) : BDFSeries Q := monomial Q g 1
theorem tPow_def (Q : AddSubmonoid Γ) (g : Γ) : tPow Q g = monomial Q g 1 := by rfl
theorem tPow_apply [DecidableEq Γ] (Q : AddSubmonoid Γ) (g h : Γ) :
    tPow Q g h = if h = g then 1 else 0 := by rw [tPow_def, monomial_apply]
@[simp] theorem tPow_zero (Q : AddSubmonoid Γ) : tPow Q 0 = 1 := by rfl
@[simp] theorem tPow_add (Q : AddSubmonoid Γ) (g h : Γ) :
    tPow Q (g + h) = tPow Q g * tPow Q h := by
  classical ext u; simp [tPow_def, monomial_mul_apply, sub_eq_iff_eq_add']
@[simp] theorem tPow_mul_apply (Q : AddSubmonoid Γ) (g : Γ) (a : BDFSeries Q) (h : Γ) :
    (tPow Q g * a) h = a (h - g) := by simp [tPow_def, monomial_mul_apply]
@[simp] theorem mul_tPow_apply (Q : AddSubmonoid Γ) (a : BDFSeries Q) (g h : Γ) :
    (a * tPow Q g) h = a (h - g) := by rw [mul_comm, tPow_mul_apply]
@[simp] theorem isUnit_tPow (Q : AddSubmonoid Γ) (g : Γ) : IsUnit (tPow Q g) :=
  ⟨⟨tPow Q g, tPow Q (-g), by rw [← tPow_add, add_neg_cancel, tPow_zero],
    by rw [← tPow_add, neg_add_cancel, tPow_zero]⟩, rfl⟩

end RingStructure
end BDFSeries

/-! ### The Subring `ConeSeries Q` (`ℤ[[Q]]`) and Well-Founded Unit Inversion -/

section ConeSubring
variable {Γ : Type*} [AddCommGroup Γ]

/-- The subring `ℤ[[Q]]` of `BDFSeries Q` consisting of series supported in `Q`. -/
noncomputable def ConeSeries (Q : AddSubmonoid Γ) : Subring (BDFSeries Q) where
  carrier := {a : BDFSeries Q | Function.support ⇑a ⊆ (Q : Set Γ)}
  mul_mem' {a b} ha hb u hu := by
    have hsub := BDFSeries.mul_support_subset a b
    rw [BDFSeries.support_def, BDFSeries.support_def, BDFSeries.support_def] at hsub
    obtain ⟨g, hg, h, hh, rfl⟩ := hsub hu; exact Q.add_mem (ha hg) (hb hh)
  one_mem' u hu := by
    have hu0 : u = 0 := by by_contra hne; exact hu (BDFSeries.one_apply_of_ne hne)
    exact hu0 ▸ Q.zero_mem
  add_mem' {a b} ha hb u hu :=
    (Function.support_add ⇑a ⇑b (show a u + b u ≠ 0 from hu)).elim (fun h ↦ ha h) (fun h ↦ hb h)
  zero_mem' u hu := False.elim (hu (BDFSeries.zero_apply u))
  neg_mem' {a} ha u hu := ha fun hau ↦ hu (by simp [hau])

theorem coneSeries_def (Q : AddSubmonoid Γ) :
    (ConeSeries Q : Set (BDFSeries Q)) = {a : BDFSeries Q | Function.support ⇑a ⊆ (Q : Set Γ)} := by
  rfl
@[simp] theorem mem_coneSeries_iff {Q : AddSubmonoid Γ} {a : BDFSeries Q} :
    a ∈ ConeSeries Q ↔ Function.support ⇑a ⊆ (Q : Set Γ) := Iff.rfl

/-- Constructor for `ConeSeries Q` from `f : Γ → ℤ` supported in a downward-finite cone `Q`. -/
def ConeSeries.mkOfQ {Q : AddSubmonoid Γ} (hQdf : IsConeDownwardFinite Q (Q : Set Γ))
    (f : Γ → ℤ) (hf : Function.support f ⊆ (Q : Set Γ)) : ConeSeries Q :=
  ⟨⟨f, hQdf.mono hf, (isConeFinitelyBoundedBelow_coe Q).mono hf⟩, hf⟩
@[simp] theorem ConeSeries.coe_mkOfQ_apply {Q : AddSubmonoid Γ}
    (hQdf : IsConeDownwardFinite Q (Q : Set Γ)) (f : Γ → ℤ)
    (hf : Function.support f ⊆ (Q : Set Γ)) (g : Γ) :
    (ConeSeries.mkOfQ hQdf f hf : BDFSeries Q) g = f g := by rfl

/-- Well-founded unit inversion: if `Q` is pointed and downward finite, any `a : BDFSeries Q`
supported in `Q` with `a 0 = 1` has a multiplicative inverse lying in `ConeSeries Q`. -/
theorem BDFSeries.isUnit_and_inv_mem_coneSeries {Q : AddSubmonoid Γ}
    (hQp : IsPointedSubmonoid Q) (hQdf : IsConeDownwardFinite Q (Q : Set Γ))
    (a : BDFSeries Q) (hsupp : Function.support ⇑a ⊆ (Q : Set Γ)) (ha0 : a 0 = 1) :
    ∃ b : ConeSeries Q, a * (b : BDFSeries Q) = 1 := by
  classical
  have wfQ : WellFounded (fun u g : Q ↦ coneLT Q (u : Γ) (g : Γ)) :=
    wellFounded_coneLT_of_isConeDownwardFinite hQp hQdf
  let bQ : Q → ℤ := wfQ.fix fun g rec ↦
    if (g : Γ) = 0 then 1
    else - ∑ u ∈ ((hQdf (g : Γ)).toFinset.erase (g : Γ)).attach,
      have hu_mem : u.1 ∈ (hQdf (g : Γ)).toFinset := Finset.mem_of_mem_erase u.2
      have huQ : u.1 ∈ Q := ((hQdf (g : Γ)).mem_toFinset.mp hu_mem).1
      have hlt : coneLT Q u.1 (g : Γ) :=
        ⟨((hQdf (g : Γ)).mem_toFinset.mp hu_mem).2, Finset.ne_of_mem_erase u.2⟩
      rec ⟨u.1, huQ⟩ hlt * a ((g : Γ) - u.1)
  let f : Γ → ℤ := fun g ↦ if hg : g ∈ Q then bQ ⟨g, hg⟩ else 0
  have hf_supp : Function.support f ⊆ (Q : Set Γ) := fun g hg ↦ by
    by_contra hgQ; exact hg (dite_eq_right_iff.mpr fun h ↦ False.elim (hgQ h))
  let b : ConeSeries Q := ConeSeries.mkOfQ hQdf f hf_supp
  refine ⟨b, ?_⟩; ext h
  by_cases hhQ : h ∈ Q
  · by_cases hh0 : h = 0
    · subst hh0
      have hsub0 : mulSupportFinset a (b : BDFSeries Q) 0 ⊆ {(0, 0)} := by
        intro ⟨v, u⟩ hp; rw [mem_mulSupportFinset_iff] at hp
        obtain ⟨hv0, hu0⟩ := hQp (hsupp hp.1) (b.2 hp.2.1) hp.2.2
        exact Finset.mem_singleton.mpr (Prod.ext hv0 hu0)
      rw [mul_apply_eq_sum_of_subset a (b : BDFSeries Q) 0 hsub0
        (by intro p hp; rw [Finset.mem_singleton] at hp; rw [hp]; exact add_zero 0)]
      have hb0 : (b : BDFSeries Q) 0 = 1 := by
        simp only [b, ConeSeries.coe_mkOfQ_apply, f, Q.zero_mem, ↓reduceDIte, bQ]
        rw [wfQ.fix_eq]; simp
      simp [ha0, hb0]
    · let Sf : Finset Γ := (hQdf h).toFinset
      let P : Finset (Γ × Γ) := Sf.image fun u ↦ (h - u, u)
      have hsubP : mulSupportFinset a (b : BDFSeries Q) h ⊆ P := by
        intro ⟨v, u⟩ hp; rw [mem_mulSupportFinset_iff] at hp
        have hv_eq : v = h - u := eq_sub_of_add_eq hp.2.2
        have hle : coneLE Q u h := coneLE_iff_sub_mem.mpr (hv_eq ▸ hsupp hp.1)
        exact Finset.mem_image.mpr ⟨u, (hQdf h).mem_toFinset.mpr ⟨b.2 hp.2.1, hle⟩, by simp [hv_eq]⟩
      have hfP : ∀ p ∈ P, p.1 + p.2 = h := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨u, -, rfl⟩; exact sub_add_cancel h u
      rw [mul_apply_eq_sum_of_subset a (b : BDFSeries Q) h hsubP hfP,
        Finset.sum_image fun u₁ _ u₂ _ heq ↦ (Prod.mk.inj heq).2]
      have hh_mem : h ∈ Sf := (hQdf h).mem_toFinset.mpr ⟨hhQ, coneLE_refl Q h⟩
      rw [← Finset.add_sum_erase _ _ hh_mem, sub_self, ha0, one_mul]
      have hbh : (b : BDFSeries Q) h = - ∑ u ∈ Sf.erase h, (b : BDFSeries Q) u * a (h - u) := by
        simp only [b, ConeSeries.coe_mkOfQ_apply, f, hhQ, ↓reduceDIte, bQ]
        rw [wfQ.fix_eq]; simp only [hh0, ↓reduceIte]; congr 1
        rw [← Finset.sum_attach (Sf.erase h) fun u ↦ f u * a (h - u)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have huQ : u.1 ∈ Q := ((hQdf h).mem_toFinset.mp (Finset.mem_of_mem_erase u.2)).1
        simp [f, huQ, bQ]
      rw [hbh, show (∑ u ∈ Sf.erase h, a (h - u) * (b : BDFSeries Q) u) =
        ∑ u ∈ Sf.erase h, (b : BDFSeries Q) u * a (h - u) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, neg_add_cancel,
        BDFSeries.one_apply_of_ne hh0]
  · have hprod_mem : a * (b : BDFSeries Q) ∈ ConeSeries Q :=
      (ConeSeries Q).mul_mem (mem_coneSeries_iff.mpr hsupp) b.2
    have hzero : (a * (b : BDFSeries Q)) h = 0 := by
      by_contra hne; exact hhQ (mem_coneSeries_iff.mp hprod_mem hne)
    rw [hzero, BDFSeries.one_apply_of_ne fun heq ↦ hhQ (by rw [heq]; exact Q.zero_mem)]

/-- Any `a : BDFSeries Q` supported in a pointed downward-finite cone `Q` with `a 0 = 1` is a
unit in `BDFSeries Q`. -/
theorem BDFSeries.isUnit_of_support_subset_of_apply_zero_eq_one {Q : AddSubmonoid Γ}
    (hQp : IsPointedSubmonoid Q) (hQdf : IsConeDownwardFinite Q (Q : Set Γ))
    (a : BDFSeries Q) (hsupp : Function.support ⇑a ⊆ (Q : Set Γ)) (ha0 : a 0 = 1) : IsUnit a := by
  obtain ⟨b, hab⟩ := BDFSeries.isUnit_and_inv_mem_coneSeries hQp hQdf a hsupp ha0
  exact IsUnit.of_mul_eq_one (b : BDFSeries Q) hab

end ConeSubring

/-! ## BDF Families of Group Elements -/

/-- A family `g : I → Γ` is a BDF family with respect to `Q` if its range is downward finite and
finitely bounded below, and every degree fiber `{i : I | g i = u}` is finite. -/
structure IsBDFFamily {Γ : Type*} [AddCommGroup Γ] (Q : AddSubmonoid Γ) {I : Type*}
    (g : I → Γ) : Prop where
  /-- The range `{g i | i : I}` is downward finite with respect to `Q`. -/
  downwardFinite : IsConeDownwardFinite Q (Set.range g)
  /-- The range `{g i | i : I}` is finitely bounded below with respect to `Q`. -/
  finitelyBoundedBelow : IsConeFinitelyBoundedBelow Q (Set.range g)
  /-- Every fiber `{i : I | g i = u}` is finite. -/
  finite_fiber : ∀ u : Γ, {i : I | g i = u}.Finite

section BDFFamilies
variable {Γ : Type*} [AddCommGroup Γ] {Q : AddSubmonoid Γ}

theorem isBDFFamily_iff {I : Type*} {g : I → Γ} :
    IsBDFFamily Q g ↔ IsConeDownwardFinite Q (Set.range g) ∧
      IsConeFinitelyBoundedBelow Q (Set.range g) ∧ ∀ u : Γ, {i : I | g i = u}.Finite :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

theorem IsBDFFamily.of_finite (Q : AddSubmonoid Γ) {I : Type*} [Finite I] (g : I → Γ) :
    IsBDFFamily Q g where
  downwardFinite _ := (Set.finite_range g).subset fun _ ⟨hu, _⟩ ↦ hu
  finitelyBoundedBelow := ⟨(Set.finite_range g).toFinset,
    fun u hu ↦ ⟨u, (Set.finite_range g).mem_toFinset.mpr hu, coneLE_refl Q u⟩⟩
  finite_fiber _ := Set.toFinite _

theorem IsBDFFamily.comp_injective {I J : Type*} {g : I → Γ} (hg : IsBDFFamily Q g)
    {e : J → I} (he : Function.Injective e) : IsBDFFamily Q (g ∘ e) where
  downwardFinite := hg.downwardFinite.mono (Set.range_comp_subset_range e g)
  finitelyBoundedBelow := hg.finitelyBoundedBelow.mono (Set.range_comp_subset_range e g)
  finite_fiber u := (hg.finite_fiber u).preimage he.injOn

theorem IsBDFFamily.equiv {I J : Type*} {g : I → Γ} (e : J ≃ I) :
    IsBDFFamily Q (g ∘ e) ↔ IsBDFFamily Q g :=
  ⟨fun h ↦ (show g = (g ∘ e) ∘ e.symm by ext; simp) ▸ h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- For any BDF family `g : I → Γ` and `u : Γ`, `{i : I | g i ≤_Q u}` is finite. -/
theorem IsBDFFamily.finite_coneLE {I : Type*} {g : I → Γ} (hg : IsBDFFamily Q g) (u : Γ) :
    {i : I | coneLE Q (g i) u}.Finite :=
  ((hg.downwardFinite u).biUnion fun v _ ↦ hg.finite_fiber v).subset
    fun i hi ↦ Set.mem_biUnion ⟨⟨i, rfl⟩, hi⟩ rfl

/-- For any BDF family `g : I → Γ` and `U : Finset Γ`, `{i : I | ∃ u ∈ U, g i ≤_Q u}` is finite. -/
theorem IsBDFFamily.finite_exists_mem_coneLE {I : Type*} {g : I → Γ} (hg : IsBDFFamily Q g)
    (U : Finset Γ) : {i : I | ∃ u ∈ U, coneLE Q (g i) u}.Finite :=
  (U.finite_toSet.biUnion fun u _ ↦ hg.finite_coneLE u).subset
    fun _ ⟨_, huU, hle⟩ ↦ Set.mem_biUnion huU hle

/-- Generating series `∑ u, #{i : I | g i = u} t^u` associated to a BDF family `g : I → Γ`. -/
noncomputable def BDFSeries.ofBDFFamily (Q : AddSubmonoid Γ) {I : Type*} (g : I → Γ)
    (hg : IsBDFFamily Q g) : BDFSeries Q where
  coeff u := ({i : I | g i = u}.ncard : ℤ)
  isConeDownwardFinite_support := hg.downwardFinite.mono fun u hu ↦ by
    obtain ⟨i, hi⟩ := (Set.ncard_pos (hg.finite_fiber u)).mp
      (Nat.pos_of_ne_zero (Int.natCast_ne_zero.mp (show (_ : ℤ) ≠ 0 from hu)))
    exact ⟨i, hi⟩
  isConeFinitelyBoundedBelow_support := hg.finitelyBoundedBelow.mono fun u hu ↦ by
    obtain ⟨i, hi⟩ := (Set.ncard_pos (hg.finite_fiber u)).mp
      (Nat.pos_of_ne_zero (Int.natCast_ne_zero.mp (show (_ : ℤ) ≠ 0 from hu)))
    exact ⟨i, hi⟩

theorem BDFSeries.ofBDFFamily_def (Q : AddSubmonoid Γ) {I : Type*} (g : I → Γ)
    (hg : IsBDFFamily Q g) :
    ⇑(BDFSeries.ofBDFFamily Q g hg) = fun u ↦ ({i : I | g i = u}.ncard : ℤ) := by rfl
@[simp] theorem BDFSeries.ofBDFFamily_apply (Q : AddSubmonoid Γ) {I : Type*} (g : I → Γ)
    (hg : IsBDFFamily Q g) (u : Γ) :
    BDFSeries.ofBDFFamily Q g hg u = ({i : I | g i = u}.ncard : ℤ) := by rfl
theorem BDFSeries.ofBDFFamily_apply_eq_card_toFinset (Q : AddSubmonoid Γ) {I : Type*}
    (g : I → Γ) (hg : IsBDFFamily Q g) (u : Γ) :
    BDFSeries.ofBDFFamily Q g hg u = ((hg.finite_fiber u).toFinset.card : ℤ) := by
  rw [BDFSeries.ofBDFFamily_apply, Set.ncard_eq_toFinset_card _ (hg.finite_fiber u)]

@[simp] theorem BDFSeries.support_ofBDFFamily (Q : AddSubmonoid Γ) {I : Type*} (g : I → Γ)
    (hg : IsBDFFamily Q g) : (BDFSeries.ofBDFFamily Q g hg).support = Set.range g := by
  ext u; rw [BDFSeries.mem_support_iff, BDFSeries.ofBDFFamily_apply, Int.natCast_ne_zero]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (Set.ncard_pos (hg.finite_fiber u)).mp (Nat.pos_of_ne_zero hne)
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩; exact Nat.ne_of_gt ((Set.ncard_pos (hg.finite_fiber (g i))).mpr ⟨i, rfl⟩)

/-- Pairwise sums `(i, j) ↦ g i + h j` of two BDF families form a BDF family. -/
theorem IsBDFFamily.add_prod {I J : Type*} {g : I → Γ} {h : J → Γ}
    (hg : IsBDFFamily Q g) (hh : IsBDFFamily Q h) :
    IsBDFFamily Q (fun p : I × J ↦ g p.1 + h p.2) where
  downwardFinite :=
    (IsConeDownwardFinite.add hg.finitelyBoundedBelow hg.downwardFinite
      hh.finitelyBoundedBelow hh.downwardFinite).mono <| by
      rintro _ ⟨⟨i, j⟩, rfl⟩; exact ⟨g i, ⟨i, rfl⟩, h j, ⟨j, rfl⟩, rfl⟩
  finitelyBoundedBelow :=
    (hg.finitelyBoundedBelow.add hh.finitelyBoundedBelow).mono <| by
      rintro _ ⟨⟨i, j⟩, rfl⟩; exact ⟨g i, ⟨i, rfl⟩, h j, ⟨j, rfl⟩, rfl⟩
  finite_fiber c :=
    ((finite_prod_of_add_eq hg.finitelyBoundedBelow hg.downwardFinite
      hh.finitelyBoundedBelow hh.downwardFinite c).biUnion
      fun q _ ↦ (hg.finite_fiber q.1).prod (hh.finite_fiber q.2)).subset <| by
      rintro ⟨i, j⟩ (hij : g i + h j = c)
      exact Set.mem_biUnion (x := (g i, h j)) ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩ ⟨rfl, rfl⟩

/-- Generating series of `(i, j) ↦ g i + h j` equals the product of the two generating series. -/
theorem BDFSeries.ofBDFFamily_add_prod {I J : Type*} {g : I → Γ} {h : J → Γ}
    (hg : IsBDFFamily Q g) (hh : IsBDFFamily Q h) :
    BDFSeries.ofBDFFamily Q (fun p : I × J ↦ g p.1 + h p.2) (hg.add_prod hh) =
      BDFSeries.ofBDFFamily Q g hg * BDFSeries.ofBDFFamily Q h hh := by
  classical
  ext c
  rw [BDFSeries.ofBDFFamily_apply_eq_card_toFinset, BDFSeries.mul_apply]
  let S := BDFSeries.mulSupportFinset (BDFSeries.ofBDFFamily Q g hg)
    (BDFSeries.ofBDFFamily Q h hh) c
  let fib : Γ × Γ → Finset (I × J) :=
    fun q ↦ (hg.finite_fiber q.1).toFinset ×ˢ (hh.finite_fiber q.2).toFinset
  have hfeq : ((hg.add_prod hh).finite_fiber c).toFinset = S.biUnion fib := by
    ext ⟨i, j⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, fib, Finset.mem_product,
      S, BDFSeries.mem_mulSupportFinset_iff, ← BDFSeries.mem_support_iff,
      BDFSeries.support_ofBDFFamily, Set.mem_range]
    exact ⟨fun hij ↦ ⟨(g i, h j), ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩, rfl, rfl⟩,
      by rintro ⟨⟨a, b⟩, ⟨-, -, hab⟩, rfl, rfl⟩; exact hab⟩
  have hdisj : (S : Set (Γ × Γ)).PairwiseDisjoint fib := fun q₁ _ q₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
      simp only [fib, Finset.mem_product, Set.Finite.mem_toFinset] at h₁ h₂
      exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
  rw [hfeq, Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.card_product, Nat.cast_mul,
    BDFSeries.ofBDFFamily_apply_eq_card_toFinset, BDFSeries.ofBDFFamily_apply_eq_card_toFinset]

end BDFFamilies

/-! ## Triviality Criterion for the Monoid Grothendieck Group -/

/-- `Algebra.GrothendieckAddGroup M` is trivial if and only if every `p, q : M` satisfies
`p + g = q + g` for some `g : M`. -/
theorem grothendieckAddGroup_subsingleton_iff (M : Type*) [AddCommMonoid M] :
    Subsingleton (Algebra.GrothendieckAddGroup M) ↔ ∀ p q : M, ∃ g : M, p + g = q + g := by
  let L := AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)
  refine ⟨fun _ p q ↦ ?_, fun h ↦ (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := L.eq_iff_exists.mp (Subsingleton.elim (L p) (L q))
    exact ⟨c.1, by simpa [add_comm] using hc⟩
  · obtain ⟨p, q, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
    obtain ⟨g, hg⟩ := h p q
    exact sub_eq_zero.mpr (L.eq_iff_exists.mpr ⟨⟨g, trivial⟩, by simpa [add_comm] using hg⟩)

end Papers.arxiv_2304_06932
