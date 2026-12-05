module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import Papers.arxiv_2306_06114.ElementSquareRoot

import PaperLib.Algebra.PseudoMVAlgebra.Interval
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition

/-!
# Greatest Subalgebras with Weak Square Root

This module formalizes the weak square root property (`HasWeakSquareRootProperty`) for subalgebras
of a pseudo MV-algebra, the subalgebra `elementSquareRootSubalgebra` of elements admitting square
roots when $u/2 \in G$, the descending iteration `iteratedSquareRootSubalgebra`, and the greatest
subalgebra theorem showing that $\bigcap_{n \in \mathbb{N}} X_n$ is the greatest subalgebra
admitting a weak (and strict) square root and contains the Boolean skeleton $\mathrm{B}(M)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`), Section 7
(`main.tex:1240-1314`):
- Weak square root property, remark, and Theorem `\label{9.4}` (`main.tex:1240-1280`):
  `HasWeakSquareRootProperty`, `HasWeakSquareRootProperty.hasWeakSquareRoot`,
  `hasWeakSquareRootProperty_booleanSkeleton_iff`, `iteratedSquareRootSet`,
  `elementSquareRootSubalgebra`, `iteratedSquareRootSubalgebra`,
  `greatestWeakSquareRootSubalgebra`, `hasWeakSquareRootProperty_greatestWeakSquareRootSubalgebra`,
  `hasWeakSquareRoot_greatestWeakSquareRootSubalgebra`,
  `hasStrictSquareRoot_greatestWeakSquareRootSubalgebra`,
  `isGreatest_greatestWeakSquareRootSubalgebra_property`,
  `isGreatest_greatestWeakSquareRootSubalgebra`.
- Corollary `\label{9.6}` (`main.tex:1307-1313`):
  `booleanSkeleton_le_greatestWeakSquareRootSubalgebra`.

## Formalization Notes

Theorem `\label{9.4}`(i) (`main.tex:1249`) claims that
$X_1 = \{x \in M \mid \sqrt{x}\text{ exists}\}$ already satisfies the weak square root property;
here `elementSquareRootSubalgebra` records that $X_1$ is a subalgebra of $M$, while closure
under taking square roots requires the descending intersection $X = \bigcap_n X_n$ of part (ii).
See `README.md#formalization-notes`.
-/

@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

namespace Papers.arxiv_2306_06114

section WeakSquareRootPropertyAndGreatestSubalgebra

private lemma two_nsmul_sub_self' {G : Type*} [AddGroup G] (c : G) : 2 • c - c = c := by
  rw [two_nsmul, add_sub_cancel_right]

private lemma sub_two_nsmul_add' {G : Type*} [AddGroup G] (a c : G) : a - 2 • c + c = a - c := by
  rw [two_nsmul, sub_eq_add_neg, neg_add_rev, add_assoc, add_assoc, neg_add_cancel, add_zero,
    ← sub_eq_add_neg]

/-- A subalgebra `S` of a pseudo MV-algebra `M` has the *weak square root property* if every
element `x ∈ S` admits an element square root `a` in `M` with `a ∈ S`. -/
def HasWeakSquareRootProperty {M : Type*} [PseudoMVAlgebra M] (S : PseudoMVSubalgebra M) : Prop :=
  ∀ x : M, x ∈ S → ∃ a : M, IsElementSquareRoot x a ∧ a ∈ S

/-- Definitional `@[simp, grind =]` characterization of `HasWeakSquareRootProperty`. -/
@[simp, grind =]
theorem hasWeakSquareRootProperty_iff {M : Type*} [PseudoMVAlgebra M] (S : PseudoMVSubalgebra M) :
    HasWeakSquareRootProperty S ↔ ∀ x : M, x ∈ S → ∃ a : M, IsElementSquareRoot x a ∧ a ∈ S :=
  Iff.rfl

/-- Every subalgebra `S` with `HasWeakSquareRootProperty S` admits an intrinsic weak square root
`HasWeakSquareRoot S`. -/
theorem HasWeakSquareRootProperty.hasWeakSquareRoot {M : Type*} [PseudoMVAlgebra M]
    {S : PseudoMVSubalgebra M} (hS : HasWeakSquareRootProperty S) : HasWeakSquareRoot S := by
  rw [hasWeakSquareRoot_iff_forall_hasElementSquareRoot]
  intro x
  obtain ⟨a, ha, haS⟩ := hS x.1 x.2
  exact ⟨⟨a, haS⟩, Subtype.ext (by simpa only [PseudoMVSubalgebra.coe_pMul] using ha.1),
    fun y hy ↦ ha.2 y.1 hy⟩

/-- The Boolean skeleton `PseudoMVSubalgebra.booleanSkeleton M` has the weak square root property
iff `0` is its own square root in `M`. -/
theorem hasWeakSquareRootProperty_booleanSkeleton_iff (M : Type*) [PseudoMVAlgebra M] :
    HasWeakSquareRootProperty (PseudoMVSubalgebra.booleanSkeleton M) ↔
      IsElementSquareRoot (0 : M) 0 := by
  refine ⟨fun hB ↦ ?_, fun h0 b hb ↦ ?_⟩
  · obtain ⟨a, ha, haB⟩ := hB 0 isBooleanElement_zero
    exact (((isBooleanElement_iff_pMul_self a).mp haB).symm.trans ha.1) ▸ ha
  · exact ⟨b, isElementSquareRoot_self_of_isBooleanElement_of_zero h0 hb, hb⟩

/-- Iterated square-root carrier sets `X n` in any pseudo MV-algebra `M`: `X 0 = Set.univ` and
`X (n + 1) = {x ∈ X n | ∃ a ∈ X n, IsElementSquareRoot x a}`. -/
def iteratedSquareRootSet {M : Type*} [PseudoMVAlgebra M] : ℕ → Set M
  | 0 => Set.univ
  | n + 1 =>
    {x | x ∈ iteratedSquareRootSet n ∧ ∃ a, IsElementSquareRoot x a ∧ a ∈ iteratedSquareRootSet n}

section AbelianGreatestSubalgebra

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]

private lemma isSymmetricPseudoMV_of_addCommGroup :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
  isSymmetricPseudoMV_iff_comm_unit.mpr fun x _ _ ↦ add_comm x u

private lemma add_comm_unitInterval_of_addCommGroup (x y : UnitIntervalPseudoMV G u) :
    x + y = y + x :=
  UnitIntervalPseudoMV.ext <| by rw [val_add, val_add, add_comm]

/-- For an abelian $\ell$-group `G` with `0 ≤ u` and `u / 2 ∈ G`, the set
`{x : UnitIntervalPseudoMV G u | HasElementSquareRoot x}` forms a `PseudoMVSubalgebra`. -/
def elementSquareRootSubalgebra (h2u : ∃ c : G, 2 • c = u) :
    PseudoMVSubalgebra (UnitIntervalPseudoMV G u) where
  carrier := {x | HasElementSquareRoot x}
  zero_mem' := by
    obtain ⟨c, hc⟩ := h2u
    exact ⟨halfUnit hc, isElementSquareRoot_zero_of_two_nsmul_eq_unit hc⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    obtain ⟨c, hc⟩ := h2u
    exact ⟨pMul a (pNegL (halfUnit hc)) + b,
      isElementSquareRoot_add_of_comm isSymmetricPseudoMV_of_addCommGroup hc ha hb
        (add_comm_unitInterval_of_addCommGroup _ _)⟩
  pNegL_mem' := fun ⟨a, ha⟩ ↦ by
    obtain ⟨c, hc⟩ := h2u
    exact ⟨pImpL a (halfUnit hc),
      isElementSquareRoot_pNegL isSymmetricPseudoMV_of_addCommGroup hc ha⟩
  pNegR_mem' := fun ⟨a, ha⟩ ↦ by
    obtain ⟨c, hc⟩ := h2u
    exact ⟨pImpL a (halfUnit hc),
      isElementSquareRoot_pNegR isSymmetricPseudoMV_of_addCommGroup hc ha⟩

/-- Membership in `elementSquareRootSubalgebra h2u` is equivalent to `HasElementSquareRoot x`. -/
@[simp, grind =]
theorem mem_elementSquareRootSubalgebra (h2u : ∃ c : G, 2 • c = u)
    {x : UnitIntervalPseudoMV G u} :
    x ∈ elementSquareRootSubalgebra h2u ↔ HasElementSquareRoot x := Iff.rfl

/-- Carrier set of `elementSquareRootSubalgebra h2u`. -/
lemma elementSquareRootSubalgebra_def (h2u : ∃ c : G, 2 • c = u) :
    (elementSquareRootSubalgebra h2u : Set (UnitIntervalPseudoMV G u)) =
      {x | HasElementSquareRoot x} := rfl

private noncomputable def dyadicUnit (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u)
    (m k : ℕ) (hk : k ≤ 2 ^ m) : UnitIntervalPseudoMV G u where
  val := k • (h2pow m).choose
  val_nonneg := by
    have hd0 : 0 ≤ (h2pow m).choose :=
      (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (pow_pos (by decide : 0 < 2) m)).mp <| by
        rw [nsmul_zero, (h2pow m).choose_spec]; exact Fact.out
    exact nsmul_nonneg hd0 k
  val_le_unit := by
    have hd0 : 0 ≤ (h2pow m).choose :=
      (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (pow_pos (by decide : 0 < 2) m)).mp <| by
        rw [nsmul_zero, (h2pow m).choose_spec]; exact Fact.out
    exact (nsmul_le_nsmul_left hd0 hk).trans_eq (h2pow m).choose_spec

private lemma isElementSquareRoot_dyadicUnit (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u)
    (m k : ℕ) (hk : k ≤ 2 ^ m) :
    IsElementSquareRoot (dyadicUnit h2pow m k hk)
      (dyadicUnit h2pow (m + 1) (k + 2 ^ m) (by rw [pow_succ, mul_two]; omega)) := by
  have h2u : ∃ c : G, 2 • c = u := ⟨(h2pow 1).choose, by simpa using (h2pow 1).choose_spec⟩
  rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit isSymmetricPseudoMV_of_addCommGroup h2u]
  change 2 • ((k + 2 ^ m) • (h2pow (m + 1)).choose) = k • (h2pow m).choose + u
  have hstep : 2 • (h2pow (m + 1)).choose = (h2pow m).choose := by
    apply (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (pow_pos (by decide : 0 < 2) m)).mp
    rw [← mul_nsmul', ← pow_succ, (h2pow (m + 1)).choose_spec, (h2pow m).choose_spec]
  rw [← mul_nsmul', mul_comm, mul_nsmul', hstep, add_nsmul, (h2pow m).choose_spec]

private lemma dyadicUnit_mem_iteratedSquareRootSet (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u)
    (n : ℕ) :
    ∀ (m k : ℕ) (hk : k ≤ 2 ^ m), dyadicUnit h2pow m k hk ∈
      iteratedSquareRootSet (M := UnitIntervalPseudoMV G u) n := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ j ih =>
    intro m k hk
    exact ⟨ih m k hk, dyadicUnit h2pow (m + 1) (k + 2 ^ m) (by rw [pow_succ, mul_two]; omega),
      isElementSquareRoot_dyadicUnit h2pow m k hk, ih (m + 1) (k + 2 ^ m) _⟩

private lemma iteratedSquareRootSet_closed (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) (n : ℕ) :
    (0 : UnitIntervalPseudoMV G u) ∈ iteratedSquareRootSet n ∧
      (∀ {x y : UnitIntervalPseudoMV G u},
        x ∈ iteratedSquareRootSet n → y ∈ iteratedSquareRootSet n →
          x + y ∈ iteratedSquareRootSet n) ∧
      (∀ {x : UnitIntervalPseudoMV G u},
        x ∈ iteratedSquareRootSet n → pNegL x ∈ iteratedSquareRootSet n) ∧
      (∀ {x : UnitIntervalPseudoMV G u},
        x ∈ iteratedSquareRootSet n → pNegR x ∈ iteratedSquareRootSet n) := by
  induction n with
  | zero => exact ⟨trivial, fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial⟩
  | succ k ih =>
    obtain ⟨h0, hadd, hL, hR⟩ := ih
    have hc : 2 • (h2pow 1).choose = u := by simpa using (h2pow 1).choose_spec
    have hz_eq : halfUnit hc = dyadicUnit h2pow 1 1 (by decide) :=
      UnitIntervalPseudoMV.ext (one_nsmul _).symm
    have hz_mem : halfUnit hc ∈ iteratedSquareRootSet k :=
      hz_eq ▸ dyadicUnit_mem_iteratedSquareRootSet h2pow k 1 1 (by decide)
    have hpMul_mem : ∀ {x y : UnitIntervalPseudoMV G u},
        x ∈ iteratedSquareRootSet k → y ∈ iteratedSquareRootSet k →
          pMul x y ∈ iteratedSquareRootSet k := fun hx hy ↦ by
      rw [pMul_def]; exact hR (hadd (hL hy) (hL hx))
    have hpImpL_mem : ∀ {x y : UnitIntervalPseudoMV G u},
        x ∈ iteratedSquareRootSet k → y ∈ iteratedSquareRootSet k →
          pImpL x y ∈ iteratedSquareRootSet k := fun hx hy ↦ by
      rw [pImpL_def]; exact hadd (hL hx) hy
    refine ⟨⟨h0, halfUnit hc, isElementSquareRoot_zero_of_two_nsmul_eq_unit hc, hz_mem⟩,
      fun ⟨hx, a, ha, haS⟩ ⟨hy, b, hb, hbS⟩ ↦ ⟨hadd hx hy, pMul a (pNegL (halfUnit hc)) + b,
        isElementSquareRoot_add_of_comm isSymmetricPseudoMV_of_addCommGroup hc ha hb
          (add_comm_unitInterval_of_addCommGroup _ _), hadd (hpMul_mem haS (hL hz_mem)) hbS⟩,
      fun ⟨hx, a, ha, haS⟩ ↦ ⟨hL hx, pImpL a (halfUnit hc),
        isElementSquareRoot_pNegL isSymmetricPseudoMV_of_addCommGroup hc ha,
        hpImpL_mem haS hz_mem⟩,
      fun ⟨hx, a, ha, haS⟩ ↦ ⟨hR hx, pImpL a (halfUnit hc),
        isElementSquareRoot_pNegR isSymmetricPseudoMV_of_addCommGroup hc ha,
        hpImpL_mem haS hz_mem⟩⟩

/-- Recursive descending chain `X n` of subalgebras of `UnitIntervalPseudoMV G u` when `G` is
abelian and `u / 2^n ∈ G` for all `n : ℕ`: `X 0 = ⊤` and
`X (n + 1) = {x ∈ X n | ∃ a ∈ X n, IsElementSquareRoot x a}`. -/
def iteratedSquareRootSubalgebra (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) (n : ℕ) :
    PseudoMVSubalgebra (UnitIntervalPseudoMV G u) where
  carrier := iteratedSquareRootSet n
  zero_mem' := by exact (iteratedSquareRootSet_closed h2pow n).1
  add_mem' := by exact (iteratedSquareRootSet_closed h2pow n).2.1
  pNegL_mem' := by exact (iteratedSquareRootSet_closed h2pow n).2.2.1
  pNegR_mem' := by exact (iteratedSquareRootSet_closed h2pow n).2.2.2

/-- Base step: `iteratedSquareRootSubalgebra h2pow 0 = ⊤`. -/
@[simp, grind =]
theorem iteratedSquareRootSubalgebra_zero (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    iteratedSquareRootSubalgebra h2pow 0 = ⊤ :=
  PseudoMVSubalgebra.ext fun _ ↦ Iff.rfl

/-- Inductive membership characterization of `iteratedSquareRootSubalgebra h2pow (n + 1)`. -/
@[simp, grind =]
theorem mem_iteratedSquareRootSubalgebra_succ (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u)
    (n : ℕ) {x : UnitIntervalPseudoMV G u} :
    x ∈ iteratedSquareRootSubalgebra h2pow (n + 1) ↔
      x ∈ iteratedSquareRootSubalgebra h2pow n ∧
        ∃ a : UnitIntervalPseudoMV G u,
          IsElementSquareRoot x a ∧ a ∈ iteratedSquareRootSubalgebra h2pow n := Iff.rfl

/-- The descending chain `iteratedSquareRootSubalgebra h2pow` is antitone in `n`. -/
theorem iteratedSquareRootSubalgebra_antitone (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    Antitone (iteratedSquareRootSubalgebra h2pow) :=
  antitone_nat_of_succ_le fun n _ hx ↦ (mem_iteratedSquareRootSubalgebra_succ h2pow n).mp hx |>.1

/-- The greatest subalgebra `⨅ n, iteratedSquareRootSubalgebra h2pow n` of
`UnitIntervalPseudoMV G u` admitting a weak square root when `G` is abelian and `u / 2^n ∈ G` for
all `n : ℕ`. -/
def greatestWeakSquareRootSubalgebra (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    PseudoMVSubalgebra (UnitIntervalPseudoMV G u) :=
  ⨅ n : ℕ, iteratedSquareRootSubalgebra h2pow n

/-- Definitional unfolding of `greatestWeakSquareRootSubalgebra`. -/
lemma greatestWeakSquareRootSubalgebra_def (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    greatestWeakSquareRootSubalgebra h2pow = ⨅ n : ℕ, iteratedSquareRootSubalgebra h2pow n := rfl

/-- Membership in `greatestWeakSquareRootSubalgebra h2pow` holds iff `x` belongs to every
`iteratedSquareRootSubalgebra h2pow n`. -/
@[simp, grind =]
theorem mem_greatestWeakSquareRootSubalgebra (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u)
    {x : UnitIntervalPseudoMV G u} :
    x ∈ greatestWeakSquareRootSubalgebra h2pow ↔
      ∀ n : ℕ, x ∈ iteratedSquareRootSubalgebra h2pow n := by
  rw [greatestWeakSquareRootSubalgebra_def, iInf, PseudoMVSubalgebra.mem_sInf]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- The Boolean skeleton `PseudoMVSubalgebra.booleanSkeleton (UnitIntervalPseudoMV G u)` is
contained in `greatestWeakSquareRootSubalgebra h2pow`. -/
theorem booleanSkeleton_le_greatestWeakSquareRootSubalgebra
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    PseudoMVSubalgebra.booleanSkeleton (UnitIntervalPseudoMV G u) ≤
      greatestWeakSquareRootSubalgebra h2pow := by
  intro b hb
  rw [mem_greatestWeakSquareRootSubalgebra]
  have hc : 2 • (h2pow 1).choose = u := by simpa using (h2pow 1).choose_spec
  have hz_root : IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) (halfUnit hc) :=
    isElementSquareRoot_zero_of_two_nsmul_eq_unit hc
  have hz_eq : halfUnit hc = dyadicUnit h2pow 1 1 (by decide) :=
    UnitIntervalPseudoMV.ext (one_nsmul _).symm
  intro n
  induction n with
  | zero => exact trivial
  | succ k ih =>
    rw [mem_iteratedSquareRootSubalgebra_succ]
    have hz_mem : halfUnit hc ∈ iteratedSquareRootSubalgebra h2pow k :=
      hz_eq ▸ dyadicUnit_mem_iteratedSquareRootSet h2pow k 1 1 (by decide)
    exact ⟨ih, b ⊔ halfUnit hc, isElementSquareRoot_of_isBooleanElement hz_root hb,
      (iteratedSquareRootSubalgebra h2pow k).sup_mem ih hz_mem⟩

/-- `greatestWeakSquareRootSubalgebra h2pow` satisfies `HasWeakSquareRootProperty`. -/
theorem hasWeakSquareRootProperty_greatestWeakSquareRootSubalgebra
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    HasWeakSquareRootProperty (greatestWeakSquareRootSubalgebra h2pow) := by
  intro x hx
  have hx1 := (mem_greatestWeakSquareRootSubalgebra h2pow).mp hx 1
  obtain ⟨_, a, ha, _⟩ := (mem_iteratedSquareRootSubalgebra_succ h2pow 0).mp hx1
  refine ⟨a, ha, (mem_greatestWeakSquareRootSubalgebra h2pow).mpr fun n ↦ ?_⟩
  have hxn := (mem_greatestWeakSquareRootSubalgebra h2pow).mp hx (n + 1)
  obtain ⟨_, a', ha', ha'n⟩ := (mem_iteratedSquareRootSubalgebra_succ h2pow n).mp hxn
  exact ha.unique ha' ▸ ha'n

/-- `greatestWeakSquareRootSubalgebra h2pow` admits an intrinsic weak square root. -/
theorem hasWeakSquareRoot_greatestWeakSquareRootSubalgebra
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    HasWeakSquareRoot (greatestWeakSquareRootSubalgebra h2pow) :=
  (hasWeakSquareRootProperty_greatestWeakSquareRootSubalgebra h2pow).hasWeakSquareRoot

/-- `greatestWeakSquareRootSubalgebra h2pow` admits a strict square root. -/
theorem hasStrictSquareRoot_greatestWeakSquareRootSubalgebra
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    HasStrictSquareRoot (greatestWeakSquareRootSubalgebra h2pow) := by
  let X := greatestWeakSquareRootSubalgebra h2pow
  obtain ⟨r, hr_weak⟩ := hasWeakSquareRoot_greatestWeakSquareRootSubalgebra h2pow
  have hcomm : ∀ a b : X, a + b = b + a := fun a b ↦
    Subtype.ext (add_comm_unitInterval_of_addCommGroup a.1 b.1)
  have hr_sq : IsSquareRoot r :=
    (isWeakSquareRoot_iff_isSquareRoot_of_add_comm hcomm r).mp hr_weak
  have hc : 2 • (h2pow 1).choose = u := by simpa using (h2pow 1).choose_spec
  have hz_eq : halfUnit hc = dyadicUnit h2pow 1 1 (by decide) :=
    UnitIntervalPseudoMV.ext (one_nsmul _).symm
  have hz_mem : halfUnit hc ∈ X :=
    (mem_greatestWeakSquareRootSubalgebra h2pow).mpr fun n ↦
      hz_eq ▸ dyadicUnit_mem_iteratedSquareRootSet h2pow n 1 1 (by decide)
  have hz_root_X : IsElementSquareRoot (0 : X) ⟨halfUnit hc, hz_mem⟩ := by
    have hz_root := isElementSquareRoot_zero_of_two_nsmul_eq_unit hc
    exact ⟨Subtype.ext hz_root.1, fun y hy ↦ hz_root.2 y.1 hy⟩
  have hr0_eq : r 0 = ⟨halfUnit hc, hz_mem⟩ :=
    ((isWeakSquareRoot_iff_forall_isElementSquareRoot r).mp hr_weak 0).unique hz_root_X
  refine ⟨r, hr_sq, ?_⟩
  rw [hr0_eq]
  apply Subtype.ext
  apply UnitIntervalPseudoMV.ext
  rw [PseudoMVSubalgebra.coe_pNegL, val_pNegL, val_halfUnit]
  exact (by simpa only [hc] using two_nsmul_sub_self' (h2pow 1).choose :
    u - (h2pow 1).choose = (h2pow 1).choose).symm

/-- `greatestWeakSquareRootSubalgebra h2pow` is the greatest subalgebra of
`UnitIntervalPseudoMV G u` having the weak square root property. -/
theorem isGreatest_greatestWeakSquareRootSubalgebra_property
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    IsGreatest {S : PseudoMVSubalgebra (UnitIntervalPseudoMV G u) | HasWeakSquareRootProperty S}
      (greatestWeakSquareRootSubalgebra h2pow) := by
  refine ⟨hasWeakSquareRootProperty_greatestWeakSquareRootSubalgebra h2pow, fun S hS x hx ↦ ?_⟩
  rw [mem_greatestWeakSquareRootSubalgebra]
  intro n
  induction n generalizing x with
  | zero => exact trivial
  | succ k ih =>
    rw [mem_iteratedSquareRootSubalgebra_succ]
    obtain ⟨a, ha, haS⟩ := hS x hx
    exact ⟨ih x hx, a, ha, ih a haS⟩

private lemma two_nsmul_strictPart_val {S : PseudoMVSubalgebra (UnitIntervalPseudoMV G u)}
    {r : S → S} (hr : IsSquareRoot r)
    (y : IntervalZero S (pNegL (booleanSquareRootPart r))) :
    2 • (strictSquareRootIntervalMap r y).val.1.val =
      y.val.1.val + (pNegL (booleanSquareRootPart r)).1.val := by
  let v : S := booleanSquareRootPart r
  let r' := strictSquareRootIntervalMap r
  have hr' : IsStrictSquareRoot r' := hr.isStrictSquareRoot_strictSquareRootIntervalMap
  have hs' : IsSquareRoot r' := hr'.isSquareRoot
  have hr'0_val : (r' 0).val = r 0 := by
    rw [val_strictSquareRootIntervalMap, IntervalZero.val_zero,
      inf_eq_left.mpr hr.apply_zero_le_pNegL_booleanSquareRootPart]
  have hpNegL_v_val : (pNegL v).1.val = 2 • (r 0).1.val := by
    have hdef : IsPartialAddDefined (r 0).1 (r 0).1 :=
      (isPartialAddDefined_iff (r 0).1 (r 0).1).mpr <| by
        change ((pMul (r 0) (r 0) : S) : UnitIntervalPseudoMV G u) =
          ((0 : S) : UnitIntervalPseudoMV G u)
        exact congr_arg Subtype.val hr.isWeakSquareRoot.pMul_apply_zero_self
    have h1 := congr_arg (fun z : S ↦ z.1.val) hr.pNegL_booleanSquareRootPart
    change (pNegL v).1.val = ((r 0).1 + (r 0).1).val at h1
    rwa [val_add_of_isPartialAddDefined hdef, ← two_nsmul] at h1
  let w : IntervalZero S (pNegL v) := pNegL (r' (pNegR y))
  have hw_le : w ≤ r' 0 :=
    (hs'.pNegL_apply_pNegR_le_pNegL_apply_zero y).trans_eq hr'.apply_zero_eq_pNegL.symm
  have hw_val_le : w.val.1.val ≤ (r 0).1.val := by
    rw [IntervalZero.le_def, hr'0_val] at hw_le; exact hw_le
  have hww_le_v : w.val.1.val + w.val.1.val ≤ (pNegL v).1.val := by
    rw [hpNegL_v_val, two_nsmul]; exact add_le_add hw_val_le hw_val_le
  have h2w : 2 • w.val.1.val = y.val.1.val := by
    have h := congr_arg (fun z : IntervalZero S (pNegL v) ↦ z.val.1.val)
      (hs'.add_self_pNegL_apply_pNegR y)
    change (((w.val.1.val + w.val.1.val) ⊓ u) ⊓ (pNegL v).1.val) = y.val.1.val at h
    rwa [inf_eq_left.mpr (hww_le_v.trans (pNegL v).1.val_le_unit),
      inf_eq_left.mpr hww_le_v, ← two_nsmul] at h
  have hwr_le_v : w.val.1.val + (r 0).1.val ≤ (pNegL v).1.val := by
    rw [hpNegL_v_val, two_nsmul]; exact add_le_add hw_val_le le_rfl
  have hry : (r' y).val.1.val = w.val.1.val + (r 0).1.val := by
    have h := congr_arg (fun z : IntervalZero S (pNegL v) ↦ z.val.1.val)
      (hs'.pNegL_apply_pNegR_add_apply_zero y)
    change (((w.val.1.val + (r' 0).val.1.val) ⊓ u) ⊓ (pNegL v).1.val) = (r' y).val.1.val at h
    rw [hr'0_val, inf_eq_left.mpr (hwr_le_v.trans (pNegL v).1.val_le_unit),
      inf_eq_left.mpr hwr_le_v] at h
    exact h.symm
  change 2 • (r' y).val.1.val = y.val.1.val + (pNegL v).1.val
  rw [hry, nsmul_add, h2w, hpNegL_v_val]

/-- `greatestWeakSquareRootSubalgebra h2pow` is the greatest subalgebra of
`UnitIntervalPseudoMV G u` admitting an intrinsic weak square root. -/
theorem isGreatest_greatestWeakSquareRootSubalgebra
    (h2pow : ∀ n : ℕ, ∃ d : G, (2 ^ n) • d = u) :
    IsGreatest {S : PseudoMVSubalgebra (UnitIntervalPseudoMV G u) | HasWeakSquareRoot S}
      (greatestWeakSquareRootSubalgebra h2pow) := by
  refine ⟨hasWeakSquareRoot_greatestWeakSquareRootSubalgebra h2pow, fun S hS ↦ ?_⟩
  obtain ⟨r, hr_weak⟩ := hS
  have hr : IsSquareRoot r :=
    (isWeakSquareRoot_iff_isSquareRoot_of_add_comm
      (fun a b : S ↦ Subtype.ext (add_comm_unitInterval_of_addCommGroup a.1 b.1)) r).mp hr_weak
  let v : S := booleanSquareRootPart r
  have hv_bool_S : IsBooleanElement v := hr.isBooleanElement_booleanSquareRootPart
  have hv_bool_M : IsBooleanElement v.1 := by
    rw [isBooleanElement_iff]; exact congr_arg Subtype.val hv_bool_S
  have hc : 2 • (h2pow 1).choose = u := by simpa using (h2pow 1).choose_spec
  let z : UnitIntervalPseudoMV G u := halfUnit hc
  have hz_root : IsElementSquareRoot (0 : UnitIntervalPseudoMV G u) z :=
    isElementSquareRoot_zero_of_two_nsmul_eq_unit hc
  have hz_eq : z = dyadicUnit h2pow 1 1 (by decide) :=
    UnitIntervalPseudoMV.ext (one_nsmul _).symm
  let eHalf : UnitIntervalPseudoMV G u := pMul (v.1 ⊔ z) (pNegL z)
  have h2_eHalf : 2 • eHalf.val = v.1.val := by
    have h2sup : 2 • (v.1 ⊔ z).val = v.1.val + u :=
      (isElementSquareRoot_iff_two_nsmul_eq_add_unit isSymmetricPseudoMV_of_addCommGroup
        ⟨(h2pow 1).choose, hc⟩ v.1 (v.1 ⊔ z)).mp
        (isElementSquareRoot_of_isBooleanElement hz_root hv_bool_M)
    have hpNegL_z : (pNegL z).val = (h2pow 1).choose := by
      rw [val_pNegL, val_halfUnit]; simpa only [hc] using two_nsmul_sub_self' (h2pow 1).choose
    have heHalf_val : eHalf.val = (v.1 ⊔ z).val - (h2pow 1).choose := by
      change (pMul (v.1 ⊔ z) (pNegL z)).val = _
      rw [val_pMul, hpNegL_z]
      have hsub : (v.1 ⊔ z).val - u + (h2pow 1).choose = (v.1 ⊔ z).val - (h2pow 1).choose := by
        simpa only [hc] using sub_two_nsmul_add' (v.1 ⊔ z).val (h2pow 1).choose
      have hge : (h2pow 1).choose ≤ (v.1 ⊔ z).val := by
        rw [val_sup, val_halfUnit]; exact le_sup_right
      rw [hsub, sup_eq_left.mpr (sub_nonneg.mpr hge)]
    rw [heHalf_val, nsmul_sub, h2sup, hc, add_sub_cancel_right]
  have heHalf_le : eHalf.val ≤ v.1.val :=
    (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp <| by
      rw [h2_eHalf, two_nsmul]; exact le_add_of_nonneg_right v.1.val_nonneg
  have hstrict_mem : ∀ n : ℕ, ∀ y : IntervalZero S (pNegL v),
      y.val.1 ∈ iteratedSquareRootSubalgebra h2pow n := by
    intro n
    induction n with
    | zero => intro _; exact trivial
    | succ k ih =>
      intro y
      rw [mem_iteratedSquareRootSubalgebra_succ]
      let r' := strictSquareRootIntervalMap r
      have hv_k : v.1 ∈ iteratedSquareRootSubalgebra h2pow k :=
        (mem_greatestWeakSquareRootSubalgebra h2pow).mp
          (booleanSkeleton_le_greatestWeakSquareRootSubalgebra h2pow hv_bool_M) k
      have hz_k : z ∈ iteratedSquareRootSubalgebra h2pow k :=
        hz_eq ▸ dyadicUnit_mem_iteratedSquareRootSet h2pow k 1 1 (by decide)
      have heHalf_k : eHalf ∈ iteratedSquareRootSubalgebra h2pow k :=
        (iteratedSquareRootSubalgebra h2pow k).pMul_mem
          ((iteratedSquareRootSubalgebra h2pow k).sup_mem hv_k hz_k)
          ((iteratedSquareRootSubalgebra h2pow k).pNegL_mem hz_k)
      refine ⟨ih y, eHalf + (r' y).val.1, ?_, add_mem heHalf_k (ih (r' y))⟩
      rw [isElementSquareRoot_iff_two_nsmul_eq_add_unit isSymmetricPseudoMV_of_addCommGroup
        ⟨(h2pow 1).choose, hc⟩]
      have hry_le : (r' y).val.1.val ≤ u - v.1.val := (r' y).val_le
      have hsum_le : eHalf.val + (r' y).val.1.val ≤ u :=
        (add_le_add heHalf_le hry_le).trans_eq (add_sub_cancel v.1.val u)
      rw [val_add, inf_eq_left.mpr hsum_le, nsmul_add, h2_eHalf, two_nsmul_strictPart_val hr y]
      have hpNegL_v_eq : (pNegL v).1.val = u - v.1.val := rfl
      rw [hpNegL_v_eq]; abel
  intro x hxS
  let xs : S := ⟨x, hxS⟩
  have h1_mem : (xs ⊓ v).1 ∈ greatestWeakSquareRootSubalgebra h2pow :=
    booleanSkeleton_le_greatestWeakSquareRootSubalgebra h2pow <| by
      rw [PseudoMVSubalgebra.mem_booleanSkeleton, isBooleanElement_iff]
      exact congr_arg Subtype.val (hr.isBooleanElement_of_le_booleanSquareRootPart (x := xs ⊓ v)
        inf_le_right)
  have h2_mem : (xs ⊓ pNegL v).1 ∈ greatestWeakSquareRootSubalgebra h2pow :=
    (mem_greatestWeakSquareRootSubalgebra h2pow).mpr fun n ↦
      hstrict_mem n ⟨xs ⊓ pNegL v, inf_le_right⟩
  have hdecomp : x = (xs ⊓ v).1 ⊔ (xs ⊓ pNegL v).1 := congr_arg Subtype.val <| by
    change xs = (xs ⊓ v) ⊔ (xs ⊓ pNegL v)
    rw [← inf_sup_left, (isBooleanElement_iff_sup_pNegL_eq_one v).mp hv_bool_S, ← top_eq_one,
      inf_top_eq]
  rw [hdecomp]
  exact (greatestWeakSquareRootSubalgebra h2pow).sup_mem h1_mem h2_mem

end AbelianGreatestSubalgebra

end WeakSquareRootPropertyAndGreatestSubalgebra

end Papers.arxiv_2306_06114
