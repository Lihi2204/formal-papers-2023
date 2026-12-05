module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjeza Krakulli, Elton Pasku, "Fuzzy
   semigroups via semigroups", arXiv:2310.06728 (v1), https://arxiv.org/abs/2310.06728v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_06728/README.md.
-/

public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval
public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

/-!
# Core Definitions for Fuzzy Semigroups and Hypograph Subsystems

Core definitions and API lemmas for Sections 1–3 of Anjeza Krakulli and Elton Pasku,
*Fuzzy semigroups via semigroups*, `arXiv:2310.06728v1`. All results in this module are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06728.PosUnitInterval`: the positive unit interval $I^* = (0, 1]$ with
  meet-semilattice structure, so `Semigroup.InfSemigroup PosUnitInterval` is $(I^*, \wedge)$.
- `Papers.arxiv_2310_06728.fullFuzzy`, `Papers.arxiv_2310_06728.fuzzyChar`,
  `Papers.arxiv_2310_06728.levelCut`: the full fuzzy subset, characteristic fuzzy subset
  $\chi_A$, and level cuts $f_t = \{a \in S : f(a) \ge t\}$.
- `Papers.arxiv_2310_06728.fuzzyComp`: fuzzy composition $f \circ g$ on a semigroup $S$, with
  monotonicity, associativity, and characterization lemmas.
- `Papers.arxiv_2310_06728.IsFuzzySubsemigroup`,
  `Papers.arxiv_2310_06728.FuzzySubsemigroup`,
  `Papers.arxiv_2310_06728.IsFuzzyLeftIdeal`, `Papers.arxiv_2310_06728.FuzzyLeftIdeal`,
  `Papers.arxiv_2310_06728.IsFuzzyRightIdeal`, `Papers.arxiv_2310_06728.FuzzyRightIdeal`,
  `Papers.arxiv_2310_06728.IsFuzzyQuasiIdeal`, `Papers.arxiv_2310_06728.FuzzyQuasiIdeal`,
  `Papers.arxiv_2310_06728.fuzzySubsemigroupChar`,
  `Papers.arxiv_2310_06728.levelSubsemigroup`.
- `Papers.arxiv_2310_06728.hypograph`, `Papers.arxiv_2310_06728.hypographSubsemigroup`,
  `Papers.arxiv_2310_06728.fiberSup`, `Papers.arxiv_2310_06728.SatisfiesHypographConds`,
  `Papers.arxiv_2310_06728.AdmissibleSubsemigroup`,
  `Papers.arxiv_2310_06728.AdmissibleLeftIdeal`,
  `Papers.arxiv_2310_06728.AdmissibleRightIdeal`.

## Source correspondence

- `arXiv:2310.06728v1`, Section 1 (Introduction): fuzzy subsemigroups, fuzzy left/right ideals,
  fuzzy composition $\circ$ and its associativity, fuzzy quasi-ideals, full fuzzy subset, and
  characteristic functions $\chi_A$.
- `arXiv:2310.06728v1`, Section 2: the semilattices $(I, \wedge)$ and $(I^*, \wedge)$, the
  hypograph subsemigroup $\mathfrak{S}(S, f) \subseteq S \times I$, fiber suprema, and admissible
  subsemigroups $F(S \times I)$ satisfying conditions (s-i)–(s-iii).
- `arXiv:2310.06728v1`, Section 3: hypographs $\mathcal{L}(S, f)$ and $\mathfrak{R}(S, f)$ and
  admissible one-sided ideals $L(S \times I)$ and $R(S \times I)$.
- `arXiv:2310.06728v1`, Section 5 (preliminaries): level cuts $f_t$ and level subsemigroups.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06728

/-! ### 1. The Positive Unit Interval Semilattice -/

/-- The positive unit interval $I^* = (0, 1] \subseteq [0, 1]$, carrying the meet-semilattice
structure induced by `unitInterval`. -/
@[ext] structure PosUnitInterval : Type where
  /-- The underlying element of `[0, 1]`. -/
  val : unitInterval
  /-- Strict positivity of the underlying element. -/
  pos : (0 : unitInterval) < val

namespace PosUnitInterval

/-- The top element $1 \in (0, 1]$. -/
def one : PosUnitInterval := ⟨1, zero_lt_one⟩
lemma one_def : one = ⟨1, zero_lt_one⟩ := (rfl)

/-- Meet-semilattice structure on `(0, 1]` inherited from `unitInterval`. -/
instance instSemilatticeInf : SemilatticeInf PosUnitInterval where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := PosUnitInterval.ext (le_antisymm h₁ h₂)
  inf a b := ⟨a.val ⊓ b.val, lt_min a.pos b.pos⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- Top element `1` on `(0, 1]`. -/
instance instOrderTop : OrderTop PosUnitInterval where
  top := one
  le_top a := by exact unitInterval.le_one'

/-- Canonical inhabitant `1` of `(0, 1]`. -/
instance instInhabited : Inhabited PosUnitInterval := ⟨one⟩
/-- `(0, 1]` is nonempty. -/
instance instNonempty : Nonempty PosUnitInterval := ⟨one⟩
/-- `(0, 1]` is nontrivial (for instance `1 / 2 ≠ 1`). -/
instance instNontrivial : Nontrivial PosUnitInterval := by
  refine ⟨⟨⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩, Subtype.mk_lt_mk.mpr (by norm_num)⟩,
    one, fun h ↦ ?_⟩⟩
  have hv : ((1 : ℝ) / 2) = 1 := congrArg (fun x : PosUnitInterval ↦ (x.val : ℝ)) h
  norm_num at hv

@[simp] lemma val_one : one.val = 1 := (rfl)
@[simp] lemma val_top : (⊤ : PosUnitInterval).val = 1 := (rfl)
lemma top_eq_one : (⊤ : PosUnitInterval) = one := (rfl)
lemma default_eq_one : (default : PosUnitInterval) = one := (rfl)
@[simp] lemma val_inf (a b : PosUnitInterval) : (a ⊓ b).val = a.val ⊓ b.val := (rfl)
@[simp] lemma val_pos (a : PosUnitInterval) : (0 : unitInterval) < a.val := a.pos
@[simp] lemma val_ne_zero (a : PosUnitInterval) : a.val ≠ 0 := ne_of_gt a.pos
@[simp] theorem le_iff {a b : PosUnitInterval} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[simp] theorem lt_iff {a b : PosUnitInterval} : a < b ↔ a.val < b.val := Iff.rfl
lemma val_le_one (a : PosUnitInterval) : a.val ≤ 1 := a.val.2.2

end PosUnitInterval

/-! ### 2. Full Fuzzy Subset, Characteristic Functions, and Level Cuts -/

section FuzzySubsets

/-- The full fuzzy subset mapping every element of `S` to `1`. -/
def fullFuzzy (S : Type*) : S → unitInterval := fun _ ↦ 1
lemma fullFuzzy_def (S : Type*) : fullFuzzy S = fun _ ↦ 1 := (rfl)
@[simp] theorem fullFuzzy_apply (S : Type*) (a : S) : fullFuzzy S a = 1 := (rfl)
theorem le_fullFuzzy {S : Type*} (f : S → unitInterval) : f ≤ fullFuzzy S :=
  fun _ ↦ unitInterval.le_one'
@[simp] theorem fullFuzzy_inf {S : Type*} (f : S → unitInterval) : fullFuzzy S ⊓ f = f := by
  ext a; exact inf_eq_right.mpr unitInterval.le_one'
@[simp] theorem inf_fullFuzzy {S : Type*} (f : S → unitInterval) : f ⊓ fullFuzzy S = f := by
  ext a; exact inf_eq_left.mpr unitInterval.le_one'

/-- The characteristic fuzzy subset $\chi_A : S \to [0, 1]$ of a subset $A \subseteq S$. -/
noncomputable def fuzzyChar {S : Type*} (A : Set S) (a : S) : unitInterval :=
  by classical exact if a ∈ A then 1 else 0
lemma fuzzyChar_def {S : Type*} (A : Set S) (a : S) [Decidable (a ∈ A)] :
    fuzzyChar A a = if a ∈ A then 1 else 0 := by
  classical
  by_cases ha : a ∈ A <;> simp [fuzzyChar, ha]
@[simp] theorem fuzzyChar_apply_of_mem {S : Type*} {A : Set S} {a : S} (ha : a ∈ A) :
    fuzzyChar A a = 1 := by
  classical
  simp [fuzzyChar, ha]
@[simp] theorem fuzzyChar_apply_of_notMem {S : Type*} {A : Set S} {a : S} (ha : a ∉ A) :
    fuzzyChar A a = 0 := by
  classical
  simp [fuzzyChar, ha]
theorem fuzzyChar_apply_eq_one_iff {S : Type*} {A : Set S} {a : S} :
    fuzzyChar A a = 1 ↔ a ∈ A := by
  by_cases ha : a ∈ A <;> simp [ha, (zero_ne_one (α := unitInterval))]
theorem fuzzyChar_apply_eq_zero_iff {S : Type*} {A : Set S} {a : S} :
    fuzzyChar A a = 0 ↔ a ∉ A := by
  by_cases ha : a ∈ A <;> simp [ha, (one_ne_zero (α := unitInterval))]
theorem fuzzyChar_apply_eq_zero_or_one {S : Type*} (A : Set S) (a : S) :
    fuzzyChar A a = 0 ∨ fuzzyChar A a = 1 := by
  by_cases ha : a ∈ A
  · exact Or.inr (fuzzyChar_apply_of_mem ha)
  · exact Or.inl (fuzzyChar_apply_of_notMem ha)
theorem fuzzyChar_apply_pos_iff {S : Type*} {A : Set S} {a : S} :
    0 < fuzzyChar A a ↔ a ∈ A := by
  by_cases ha : a ∈ A <;> simp [ha]
@[simp] theorem fuzzyChar_univ {S : Type*} : fuzzyChar (Set.univ : Set S) = fullFuzzy S := by
  funext a; simp
theorem fuzzyChar_inter {S : Type*} (A B : Set S) :
    fuzzyChar (A ∩ B) = fuzzyChar A ⊓ fuzzyChar B := by
  funext a; by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;> simp [ha, hb]
theorem fuzzyChar_le_iff {S : Type*} {A B : Set S} : fuzzyChar A ≤ fuzzyChar B ↔ A ⊆ B := by
  refine ⟨fun h a ha ↦ fuzzyChar_apply_eq_one_iff.mp (le_antisymm unitInterval.le_one' ?_),
    fun h a ↦ ?_⟩
  · simpa [fuzzyChar_apply_of_mem ha] using h a
  · by_cases ha : a ∈ A <;> simp [ha, (fun h' ↦ h h')]
theorem fuzzyChar_eq_iff {S : Type*} {A B : Set S} : fuzzyChar A = fuzzyChar B ↔ A = B := by
  rw [le_antisymm_iff, fuzzyChar_le_iff, fuzzyChar_le_iff, Set.Subset.antisymm_iff]
theorem fuzzyChar_injective {S : Type*} : Function.Injective (fuzzyChar (S := S)) :=
  fun _ _ h ↦ fuzzyChar_eq_iff.mp h

/-- The $t$-level cut $f_t = \{a \in S : t \le f(a)\}$ of a fuzzy subset $f : S \to [0, 1]$. -/
def levelCut {S : Type*} (f : S → unitInterval) (t : unitInterval) : Set S :=
  {a : S | t ≤ f a}
lemma levelCut_def {S : Type*} (f : S → unitInterval) (t : unitInterval) :
    levelCut f t = {a : S | t ≤ f a} := (rfl)
@[simp] theorem mem_levelCut_iff {S : Type*} {f : S → unitInterval} {t : unitInterval} {a : S} :
    a ∈ levelCut f t ↔ t ≤ f a := Iff.rfl
theorem levelCut_fuzzyChar_of_pos {S : Type*} (A : Set S) {t : unitInterval} (ht : 0 < t) :
    levelCut (fuzzyChar A) t = A := by
  ext a; rw [mem_levelCut_iff]
  by_cases ha : a ∈ A
  · simp [ha, unitInterval.le_one']
  · simp [ha, not_le.mpr ht]
theorem levelCut_zero {S : Type*} (f : S → unitInterval) : levelCut f 0 = Set.univ := by
  ext a; simp
theorem levelCut_anti {S : Type*} (f : S → unitInterval) {s t : unitInterval} (h : s ≤ t) :
    levelCut f t ⊆ levelCut f s := fun _ ha ↦ le_trans h ha
theorem levelCut_mono {S : Type*} {f g : S → unitInterval} (h : f ≤ g) (t : unitInterval) :
    levelCut f t ⊆ levelCut g t := fun a ha ↦ le_trans ha (h a)

end FuzzySubsets

/-! ### 3. Fuzzy Composition -/

section FuzzyComp
variable {S : Type*} [Semigroup S]

/-- Fuzzy composition $(f \circ g)(a) = \bigvee_{a = bc} (f(b) \wedge g(c))$ on a semigroup $S$,
taking value `0` when $a$ admits no factorization $a = bc$. -/
noncomputable def fuzzyComp (f g : S → unitInterval) (a : S) : unitInterval :=
  ⨆ (p : {p : S × S // p.1 * p.2 = a}), f p.1.1 ⊓ g p.1.2
lemma fuzzyComp_def (f g : S → unitInterval) (a : S) :
    fuzzyComp f g a = ⨆ (p : {p : S × S // p.1 * p.2 = a}), f p.1.1 ⊓ g p.1.2 := (rfl)

theorem fuzzyComp_eq_zero_of_forall_ne (f g : S → unitInterval) {a : S}
    (ha : ∀ x y : S, x * y ≠ a) : fuzzyComp f g a = 0 := by
  have : IsEmpty {p : S × S // p.1 * p.2 = a} := ⟨fun p ↦ ha p.1.1 p.1.2 p.2⟩
  rw [fuzzyComp_def, iSup_of_empty]; rfl

theorem le_fuzzyComp_of_mul_eq (f g : S → unitInterval) {a b c : S} (h : b * c = a) :
    f b ⊓ g c ≤ fuzzyComp f g a := by
  rw [fuzzyComp_def]
  exact le_iSup (fun p : {p : S × S // p.1 * p.2 = a} ↦ f p.1.1 ⊓ g p.1.2) ⟨(b, c), h⟩

theorem fuzzyComp_le_iff {f g : S → unitInterval} {a : S} {t : unitInterval} :
    fuzzyComp f g a ≤ t ↔ ∀ b c : S, b * c = a → f b ⊓ g c ≤ t := by
  rw [fuzzyComp_def, iSup_le_iff]
  exact ⟨fun h b c hbc ↦ h ⟨(b, c), hbc⟩, fun h p ↦ h p.1.1 p.1.2 p.2⟩

theorem lt_fuzzyComp_iff {f g : S → unitInterval} {a : S} {t : unitInterval} :
    t < fuzzyComp f g a ↔ ∃ b c : S, b * c = a ∧ t < f b ⊓ g c := by
  rw [fuzzyComp_def, lt_iSup_iff]
  exact ⟨fun ⟨⟨⟨b, c⟩, hbc⟩, ht⟩ ↦ ⟨b, c, hbc, ht⟩, fun ⟨b, c, hbc, ht⟩ ↦ ⟨⟨(b, c), hbc⟩, ht⟩⟩

theorem fuzzyComp_mono {f₁ f₂ g₁ g₂ : S → unitInterval} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    fuzzyComp f₁ g₁ ≤ fuzzyComp f₂ g₂ := fun _ ↦
  fuzzyComp_le_iff.mpr fun b c hbc ↦
    (inf_le_inf (hf b) (hg c)).trans (le_fuzzyComp_of_mul_eq f₂ g₂ hbc)

/-- Upper-bound characterization of a left-associated triple fuzzy composition. -/
theorem fuzzyComp_three_le_iff {f g h : S → unitInterval} {a : S} {t : unitInterval} :
    fuzzyComp (fuzzyComp f g) h a ≤ t ↔ ∀ b c d : S, b * c * d = a → f b ⊓ g c ⊓ h d ≤ t := by
  refine ⟨fun hle b c d hbcd ↦ ?_, fun H ↦ fuzzyComp_le_iff.mpr fun x d hxd ↦ ?_⟩
  · exact (inf_le_inf_right (h d) (le_fuzzyComp_of_mul_eq f g rfl)).trans
      ((le_fuzzyComp_of_mul_eq (fuzzyComp f g) h hbcd).trans hle)
  · rw [fuzzyComp_def, iSup_inf_eq]
    exact iSup_le fun p ↦ H p.1.1 p.1.2 d (by rw [p.2, hxd])

theorem le_fuzzyComp_three_of_mul_eq (f g h : S → unitInterval) {a b c d : S}
    (hbcd : b * c * d = a) : f b ⊓ g c ⊓ h d ≤ fuzzyComp (fuzzyComp f g) h a :=
  (fuzzyComp_three_le_iff.mp le_rfl) b c d hbcd

/-- Fuzzy composition is associative on every semigroup. -/
theorem fuzzyComp_assoc (f g h : S → unitInterval) :
    fuzzyComp (fuzzyComp f g) h = fuzzyComp f (fuzzyComp g h) := by
  have hright : ∀ (a : S) (t : unitInterval),
      fuzzyComp f (fuzzyComp g h) a ≤ t ↔ ∀ b c d : S, b * c * d = a → f b ⊓ g c ⊓ h d ≤ t := by
    intro a t
    refine ⟨fun hle b c d hbcd ↦ ?_, fun H ↦ fuzzyComp_le_iff.mpr fun b y hby ↦ ?_⟩
    · rw [inf_assoc]
      exact (inf_le_inf_left (f b) (le_fuzzyComp_of_mul_eq g h rfl)).trans
        ((le_fuzzyComp_of_mul_eq f (fuzzyComp g h) (by rw [← mul_assoc, hbcd])).trans hle)
    · rw [fuzzyComp_def, inf_iSup_eq]
      refine iSup_le fun p ↦ ?_
      rw [← inf_assoc]
      exact H b p.1.1 p.1.2 (by rw [mul_assoc, p.2, hby])
  funext a
  exact le_antisymm
    (fuzzyComp_three_le_iff.mpr ((hright a _).mp le_rfl))
    ((hright a _).mpr (fuzzyComp_three_le_iff.mp le_rfl))

theorem fuzzyComp_fullFuzzy_apply_le_iff {f : S → unitInterval} {a : S} {t : unitInterval} :
    fuzzyComp f (fullFuzzy S) a ≤ t ↔ ∀ b c : S, b * c = a → f b ≤ t := by
  rw [fuzzyComp_le_iff]
  refine forall_congr' fun b ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [fullFuzzy_apply, inf_eq_left.mpr unitInterval.le_one']

theorem fullFuzzy_fuzzyComp_apply_le_iff {f : S → unitInterval} {a : S} {t : unitInterval} :
    fuzzyComp (fullFuzzy S) f a ≤ t ↔ ∀ b c : S, b * c = a → f c ≤ t := by
  rw [fuzzyComp_le_iff]
  refine forall_congr' fun b ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [fullFuzzy_apply, inf_eq_right.mpr unitInterval.le_one']

theorem le_fuzzyComp_fullFuzzy_of_mul_eq (f : S → unitInterval) {a b c : S} (h : b * c = a) :
    f b ≤ fuzzyComp f (fullFuzzy S) a := (fuzzyComp_fullFuzzy_apply_le_iff.mp le_rfl) b c h
theorem le_fullFuzzy_fuzzyComp_of_mul_eq (f : S → unitInterval) {a b c : S} (h : b * c = a) :
    f c ≤ fuzzyComp (fullFuzzy S) f a := (fullFuzzy_fuzzyComp_apply_le_iff.mp le_rfl) b c h

/-- Upper-bound characterization for the meet of two fuzzy compositions at an element. -/
theorem fuzzyComp_inf_fuzzyComp_le_iff {f₁ g₁ f₂ g₂ : S → unitInterval} {a : S}
    {t : unitInterval} :
    fuzzyComp f₁ g₁ a ⊓ fuzzyComp f₂ g₂ a ≤ t ↔
      ∀ b₁ c₁ b₂ c₂ : S, b₁ * c₁ = a → b₂ * c₂ = a →
        (f₁ b₁ ⊓ g₁ c₁) ⊓ (f₂ b₂ ⊓ g₂ c₂) ≤ t := by
  refine ⟨fun h b₁ c₁ b₂ c₂ h₁ h₂ ↦
    (inf_le_inf (le_fuzzyComp_of_mul_eq f₁ g₁ h₁) (le_fuzzyComp_of_mul_eq f₂ g₂ h₂)).trans h,
    fun H ↦ ?_⟩
  rw [fuzzyComp_def, fuzzyComp_def, iSup_inf_eq]
  refine iSup_le fun p ↦ ?_
  rw [inf_iSup_eq]
  exact iSup_le fun q ↦ H p.1.1 p.1.2 q.1.1 q.1.2 p.2 q.2

end FuzzyComp

/-! ### 4. Fuzzy Subsemigroups, Fuzzy One-Sided Ideals, and Fuzzy Quasi-Ideals -/

section FuzzySubsemigroupPred
variable {S : Type*} [Semigroup S]

/-- Predicate asserting that $f : S \to [0, 1]$ is a fuzzy subsemigroup:
$f(a) \wedge f(b) \le f(ab)$ for all $a, b \in S$. -/
def IsFuzzySubsemigroup (f : S → unitInterval) : Prop := ∀ a b : S, f a ⊓ f b ≤ f (a * b)
lemma isFuzzySubsemigroup_def (f : S → unitInterval) :
    IsFuzzySubsemigroup f = ∀ a b : S, f a ⊓ f b ≤ f (a * b) := (rfl)
@[simp] theorem isFuzzySubsemigroup_iff {f : S → unitInterval} :
    IsFuzzySubsemigroup f ↔ ∀ a b : S, f a ⊓ f b ≤ f (a * b) := Iff.rfl
theorem isFuzzySubsemigroup_fullFuzzy : IsFuzzySubsemigroup (fullFuzzy S) :=
  fun _ _ ↦ unitInterval.le_one'
theorem isFuzzySubsemigroup_iff_fuzzyComp_le {f : S → unitInterval} :
    IsFuzzySubsemigroup f ↔ fuzzyComp f f ≤ f :=
  ⟨fun hf _ ↦ fuzzyComp_le_iff.mpr fun b c hbc ↦ hbc ▸ hf b c,
   fun hf a b ↦ (le_fuzzyComp_of_mul_eq f f rfl).trans (hf (a * b))⟩

end FuzzySubsemigroupPred

/-- A bundled fuzzy subsemigroup of a semigroup $S$. -/
structure FuzzySubsemigroup (S : Type*) [Semigroup S] where
  /-- The underlying membership function $S \to [0, 1]$. -/
  toFun : S → unitInterval
  /-- Multiplicative closure: $f(a) \wedge f(b) \le f(ab)$. -/
  min_le_mul' : ∀ a b : S, toFun a ⊓ toFun b ≤ toFun (a * b)

namespace FuzzySubsemigroup
section
variable {S : Type*} [Semigroup S]

/-- `FunLike` instance giving coercion from `FuzzySubsemigroup S` to `S → unitInterval`. -/
instance instFunLike : FunLike (FuzzySubsemigroup S) S unitInterval where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
/-- Pointwise partial order on `FuzzySubsemigroup S`. -/
instance instPartialOrder : PartialOrder (FuzzySubsemigroup S) :=
  PartialOrder.lift (fun f : FuzzySubsemigroup S ↦ (f : S → unitInterval)) DFunLike.coe_injective

@[ext] theorem ext {f g : FuzzySubsemigroup S} (h : ∀ a : S, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_mk (f : S → unitInterval) (hf : ∀ a b : S, f a ⊓ f b ≤ f (a * b)) :
    ⇑(⟨f, hf⟩ : FuzzySubsemigroup S) = f := (rfl)
@[simp] theorem toFun_eq_coe (f : FuzzySubsemigroup S) : f.toFun = f := (rfl)
theorem coe_injective :
    Function.Injective (fun f : FuzzySubsemigroup S ↦ (f : S → unitInterval)) :=
  DFunLike.coe_injective
theorem isFuzzySubsemigroup (f : FuzzySubsemigroup S) : IsFuzzySubsemigroup f := f.min_le_mul'
theorem min_le_mul (f : FuzzySubsemigroup S) (a b : S) : f a ⊓ f b ≤ f (a * b) :=
  f.min_le_mul' a b
theorem le_iff {f g : FuzzySubsemigroup S} : f ≤ g ↔ ∀ a : S, f a ≤ g a := Iff.rfl
end

/-- The full fuzzy subsemigroup mapping every element of `S` to `1`. -/
def full (S : Type*) [Semigroup S] : FuzzySubsemigroup S :=
  ⟨fullFuzzy S, isFuzzySubsemigroup_fullFuzzy⟩
@[simp] theorem full_apply (S : Type*) [Semigroup S] (a : S) : full S a = 1 := (rfl)
theorem coe_full (S : Type*) [Semigroup S] : (full S : S → unitInterval) = fullFuzzy S := (rfl)

end FuzzySubsemigroup

section FuzzyLeftIdealPred
variable {S : Type*} [Semigroup S]

/-- Predicate asserting that $f : S \to [0, 1]$ is a fuzzy left ideal:
$f(b) \le f(ab)$ for all $a, b \in S$. -/
def IsFuzzyLeftIdeal (f : S → unitInterval) : Prop := ∀ a b : S, f b ≤ f (a * b)
lemma isFuzzyLeftIdeal_def (f : S → unitInterval) :
    IsFuzzyLeftIdeal f = ∀ a b : S, f b ≤ f (a * b) := (rfl)
@[simp] theorem isFuzzyLeftIdeal_iff {f : S → unitInterval} :
    IsFuzzyLeftIdeal f ↔ ∀ a b : S, f b ≤ f (a * b) := Iff.rfl
theorem IsFuzzyLeftIdeal.isFuzzySubsemigroup {f : S → unitInterval} (hf : IsFuzzyLeftIdeal f) :
    IsFuzzySubsemigroup f := fun a b ↦ inf_le_right.trans (hf a b)
theorem IsFuzzyLeftIdeal.fullFuzzy_fuzzyComp_le {f : S → unitInterval}
    (hf : IsFuzzyLeftIdeal f) : fuzzyComp (fullFuzzy S) f ≤ f := fun _ ↦
  fullFuzzy_fuzzyComp_apply_le_iff.mpr fun b c hbc ↦ hbc ▸ hf b c
theorem isFuzzyLeftIdeal_iff_fullFuzzy_fuzzyComp_le {f : S → unitInterval} :
    IsFuzzyLeftIdeal f ↔ fuzzyComp (fullFuzzy S) f ≤ f :=
  ⟨IsFuzzyLeftIdeal.fullFuzzy_fuzzyComp_le, fun h a b ↦
    (le_fullFuzzy_fuzzyComp_of_mul_eq f rfl).trans (h (a * b))⟩
theorem isFuzzyLeftIdeal_fullFuzzy : IsFuzzyLeftIdeal (fullFuzzy S) :=
  fun _ _ ↦ unitInterval.le_one'

end FuzzyLeftIdealPred

/-- A bundled fuzzy left ideal of a semigroup $S$. -/
structure FuzzyLeftIdeal (S : Type*) [Semigroup S] where
  /-- The underlying membership function $S \to [0, 1]$. -/
  toFun : S → unitInterval
  /-- Left-ideal inequality $f(b) \le f(ab)$. -/
  le_mul_left' : ∀ a b : S, toFun b ≤ toFun (a * b)

namespace FuzzyLeftIdeal
variable {S : Type*} [Semigroup S]

/-- `FunLike` instance giving coercion from `FuzzyLeftIdeal S` to `S → unitInterval`. -/
instance instFunLike : FunLike (FuzzyLeftIdeal S) S unitInterval where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
/-- Pointwise partial order on `FuzzyLeftIdeal S`. -/
instance instPartialOrder : PartialOrder (FuzzyLeftIdeal S) :=
  PartialOrder.lift (fun f : FuzzyLeftIdeal S ↦ (f : S → unitInterval)) DFunLike.coe_injective

@[ext] theorem ext {f g : FuzzyLeftIdeal S} (h : ∀ a : S, f a = g a) : f = g := DFunLike.ext f g h
@[simp] theorem coe_mk (f : S → unitInterval) (hf : ∀ a b : S, f b ≤ f (a * b)) :
    ⇑(⟨f, hf⟩ : FuzzyLeftIdeal S) = f := (rfl)
@[simp] theorem toFun_eq_coe (f : FuzzyLeftIdeal S) : f.toFun = f := (rfl)
theorem coe_injective : Function.Injective (fun f : FuzzyLeftIdeal S ↦ (f : S → unitInterval)) :=
  DFunLike.coe_injective
theorem isFuzzyLeftIdeal (f : FuzzyLeftIdeal S) : IsFuzzyLeftIdeal f := f.le_mul_left'
theorem le_mul_left (f : FuzzyLeftIdeal S) (a b : S) : f b ≤ f (a * b) := f.le_mul_left' a b
theorem le_iff {f g : FuzzyLeftIdeal S} : f ≤ g ↔ ∀ a : S, f a ≤ g a := Iff.rfl

/-- Forgetful map sending a fuzzy left ideal to its underlying fuzzy subsemigroup. -/
def toFuzzySubsemigroup (f : FuzzyLeftIdeal S) : FuzzySubsemigroup S :=
  ⟨f.toFun, f.isFuzzyLeftIdeal.isFuzzySubsemigroup⟩
@[simp] theorem toFuzzySubsemigroup_apply (f : FuzzyLeftIdeal S) (a : S) :
    f.toFuzzySubsemigroup a = f a := (rfl)
theorem coe_toFuzzySubsemigroup (f : FuzzyLeftIdeal S) :
    (f.toFuzzySubsemigroup : S → unitInterval) = f := (rfl)
theorem toFuzzySubsemigroup_injective : Function.Injective (toFuzzySubsemigroup (S := S)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a

end FuzzyLeftIdeal

section FuzzyRightIdealPred
variable {S : Type*} [Semigroup S]

/-- Predicate asserting that $f : S \to [0, 1]$ is a fuzzy right ideal:
$f(a) \le f(ab)$ for all $a, b \in S$. -/
def IsFuzzyRightIdeal (f : S → unitInterval) : Prop := ∀ a b : S, f a ≤ f (a * b)
lemma isFuzzyRightIdeal_def (f : S → unitInterval) :
    IsFuzzyRightIdeal f = ∀ a b : S, f a ≤ f (a * b) := (rfl)
@[simp] theorem isFuzzyRightIdeal_iff {f : S → unitInterval} :
    IsFuzzyRightIdeal f ↔ ∀ a b : S, f a ≤ f (a * b) := Iff.rfl
theorem IsFuzzyRightIdeal.isFuzzySubsemigroup {f : S → unitInterval} (hf : IsFuzzyRightIdeal f) :
    IsFuzzySubsemigroup f := fun a b ↦ inf_le_left.trans (hf a b)
theorem IsFuzzyRightIdeal.fuzzyComp_fullFuzzy_le {f : S → unitInterval}
    (hf : IsFuzzyRightIdeal f) : fuzzyComp f (fullFuzzy S) ≤ f := fun _ ↦
  fuzzyComp_fullFuzzy_apply_le_iff.mpr fun b c hbc ↦ hbc ▸ hf b c
theorem isFuzzyRightIdeal_iff_fuzzyComp_fullFuzzy_le {f : S → unitInterval} :
    IsFuzzyRightIdeal f ↔ fuzzyComp f (fullFuzzy S) ≤ f :=
  ⟨IsFuzzyRightIdeal.fuzzyComp_fullFuzzy_le, fun h a b ↦
    (le_fuzzyComp_fullFuzzy_of_mul_eq f rfl).trans (h (a * b))⟩
theorem isFuzzyRightIdeal_fullFuzzy : IsFuzzyRightIdeal (fullFuzzy S) :=
  fun _ _ ↦ unitInterval.le_one'

end FuzzyRightIdealPred

/-- A bundled fuzzy right ideal of a semigroup $S$. -/
structure FuzzyRightIdeal (S : Type*) [Semigroup S] where
  /-- The underlying membership function $S \to [0, 1]$. -/
  toFun : S → unitInterval
  /-- Right-ideal inequality $f(a) \le f(ab)$. -/
  le_mul_right' : ∀ a b : S, toFun a ≤ toFun (a * b)

namespace FuzzyRightIdeal
variable {S : Type*} [Semigroup S]

/-- `FunLike` instance giving coercion from `FuzzyRightIdeal S` to `S → unitInterval`. -/
instance instFunLike : FunLike (FuzzyRightIdeal S) S unitInterval where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
/-- Pointwise partial order on `FuzzyRightIdeal S`. -/
instance instPartialOrder : PartialOrder (FuzzyRightIdeal S) :=
  PartialOrder.lift (fun f : FuzzyRightIdeal S ↦ (f : S → unitInterval)) DFunLike.coe_injective

@[ext] theorem ext {f g : FuzzyRightIdeal S} (h : ∀ a : S, f a = g a) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_mk (f : S → unitInterval) (hf : ∀ a b : S, f a ≤ f (a * b)) :
    ⇑(⟨f, hf⟩ : FuzzyRightIdeal S) = f := (rfl)
@[simp] theorem toFun_eq_coe (f : FuzzyRightIdeal S) : f.toFun = f := (rfl)
theorem coe_injective :
    Function.Injective (fun f : FuzzyRightIdeal S ↦ (f : S → unitInterval)) :=
  DFunLike.coe_injective
theorem isFuzzyRightIdeal (f : FuzzyRightIdeal S) : IsFuzzyRightIdeal f := f.le_mul_right'
theorem le_mul_right (f : FuzzyRightIdeal S) (a b : S) : f a ≤ f (a * b) := f.le_mul_right' a b
theorem le_iff {f g : FuzzyRightIdeal S} : f ≤ g ↔ ∀ a : S, f a ≤ g a := Iff.rfl

/-- Forgetful map sending a fuzzy right ideal to its underlying fuzzy subsemigroup. -/
def toFuzzySubsemigroup (f : FuzzyRightIdeal S) : FuzzySubsemigroup S :=
  ⟨f.toFun, f.isFuzzyRightIdeal.isFuzzySubsemigroup⟩
@[simp] theorem toFuzzySubsemigroup_apply (f : FuzzyRightIdeal S) (a : S) :
    f.toFuzzySubsemigroup a = f a := (rfl)
theorem coe_toFuzzySubsemigroup (f : FuzzyRightIdeal S) :
    (f.toFuzzySubsemigroup : S → unitInterval) = f := (rfl)
theorem toFuzzySubsemigroup_injective : Function.Injective (toFuzzySubsemigroup (S := S)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a

end FuzzyRightIdeal

section FuzzyQuasiIdealPred
variable {S : Type*} [Semigroup S]

/-- Predicate asserting that $q : S \to [0, 1]$ is a fuzzy quasi-ideal:
$(q \circ S) \wedge (S \circ q) \le q$. -/
def IsFuzzyQuasiIdeal (q : S → unitInterval) : Prop :=
  fuzzyComp q (fullFuzzy S) ⊓ fuzzyComp (fullFuzzy S) q ≤ q
lemma isFuzzyQuasiIdeal_def (q : S → unitInterval) :
    IsFuzzyQuasiIdeal q = (fuzzyComp q (fullFuzzy S) ⊓ fuzzyComp (fullFuzzy S) q ≤ q) := (rfl)
@[simp] theorem isFuzzyQuasiIdeal_iff {q : S → unitInterval} :
    IsFuzzyQuasiIdeal q ↔ fuzzyComp q (fullFuzzy S) ⊓ fuzzyComp (fullFuzzy S) q ≤ q := Iff.rfl
theorem isFuzzyQuasiIdeal_iff_forall {q : S → unitInterval} :
    IsFuzzyQuasiIdeal q ↔
      ∀ a : S, fuzzyComp q (fullFuzzy S) a ⊓ fuzzyComp (fullFuzzy S) q a ≤ q a := Iff.rfl

/-- Factorization characterization of `IsFuzzyQuasiIdeal`. -/
theorem isFuzzyQuasiIdeal_iff_mul_eq {q : S → unitInterval} :
    IsFuzzyQuasiIdeal q ↔
      ∀ a b₁ c₁ b₂ c₂ : S, b₁ * c₁ = a → b₂ * c₂ = a → q b₁ ⊓ q c₂ ≤ q a := by
  rw [isFuzzyQuasiIdeal_iff_forall]
  refine forall_congr' fun a ↦ ?_
  rw [fuzzyComp_inf_fuzzyComp_le_iff]
  refine forall_congr' fun b₁ ↦ forall_congr' fun c₁ ↦ forall_congr' fun b₂ ↦
    forall_congr' fun c₂ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [fullFuzzy_apply, inf_eq_left.mpr unitInterval.le_one',
    inf_eq_right.mpr unitInterval.le_one']

theorem IsFuzzyQuasiIdeal.isFuzzySubsemigroup {q : S → unitInterval}
    (hq : IsFuzzyQuasiIdeal q) : IsFuzzySubsemigroup q :=
  fun a b ↦ (isFuzzyQuasiIdeal_iff_mul_eq.mp hq) (a * b) a b a b rfl rfl
theorem IsFuzzyLeftIdeal.isFuzzyQuasiIdeal {f : S → unitInterval} (hf : IsFuzzyLeftIdeal f) :
    IsFuzzyQuasiIdeal f := inf_le_right.trans hf.fullFuzzy_fuzzyComp_le
theorem IsFuzzyRightIdeal.isFuzzyQuasiIdeal {f : S → unitInterval} (hf : IsFuzzyRightIdeal f) :
    IsFuzzyQuasiIdeal f := inf_le_left.trans hf.fuzzyComp_fullFuzzy_le
theorem isFuzzyQuasiIdeal_fullFuzzy : IsFuzzyQuasiIdeal (fullFuzzy S) :=
  isFuzzyLeftIdeal_fullFuzzy.isFuzzyQuasiIdeal

/-- The pointwise meet of a fuzzy right ideal and a fuzzy left ideal is a fuzzy quasi-ideal. -/
theorem IsFuzzyRightIdeal.inf_fuzzyLeftIdeal_isFuzzyQuasiIdeal {f g : S → unitInterval}
    (hf : IsFuzzyRightIdeal f) (hg : IsFuzzyLeftIdeal g) : IsFuzzyQuasiIdeal (f ⊓ g) := by
  rw [isFuzzyQuasiIdeal_iff]
  exact inf_le_inf
    ((fuzzyComp_mono inf_le_left le_rfl).trans hf.fuzzyComp_fullFuzzy_le)
    ((fuzzyComp_mono le_rfl inf_le_right).trans hg.fullFuzzy_fuzzyComp_le)

/-- Every fuzzy quasi-ideal $q$ satisfies $q \circ S \circ q \le q$. -/
theorem IsFuzzyQuasiIdeal.comp_fullFuzzy_comp_le {q : S → unitInterval}
    (hq : IsFuzzyQuasiIdeal q) : fuzzyComp (fuzzyComp q (fullFuzzy S)) q ≤ q := by
  have h₁ : fuzzyComp (fuzzyComp q (fullFuzzy S)) q ≤ fuzzyComp q (fullFuzzy S) := by
    rw [fuzzyComp_assoc]; exact fuzzyComp_mono le_rfl (le_fullFuzzy _)
  exact (le_inf h₁ (fuzzyComp_mono (le_fullFuzzy _) le_rfl)).trans hq

end FuzzyQuasiIdealPred

/-- A bundled fuzzy quasi-ideal of a semigroup $S$. -/
structure FuzzyQuasiIdeal (S : Type*) [Semigroup S] where
  /-- The underlying membership function $S \to [0, 1]$. -/
  toFun : S → unitInterval
  /-- Quasi-ideal inequality $(q \circ S) \wedge (S \circ q) \le q$. -/
  isFuzzyQuasiIdeal' : IsFuzzyQuasiIdeal toFun

namespace FuzzyQuasiIdeal
section
variable {S : Type*} [Semigroup S]

/-- `FunLike` instance giving coercion from `FuzzyQuasiIdeal S` to `S → unitInterval`. -/
instance instFunLike : FunLike (FuzzyQuasiIdeal S) S unitInterval where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr
/-- Pointwise partial order on `FuzzyQuasiIdeal S`. -/
instance instPartialOrder : PartialOrder (FuzzyQuasiIdeal S) :=
  PartialOrder.lift (fun q : FuzzyQuasiIdeal S ↦ (q : S → unitInterval)) DFunLike.coe_injective

@[ext] theorem ext {q₁ q₂ : FuzzyQuasiIdeal S} (h : ∀ a : S, q₁ a = q₂ a) : q₁ = q₂ :=
  DFunLike.ext q₁ q₂ h
@[simp] theorem coe_mk (q : S → unitInterval) (hq : IsFuzzyQuasiIdeal q) :
    ⇑(⟨q, hq⟩ : FuzzyQuasiIdeal S) = q := (rfl)
@[simp] theorem toFun_eq_coe (q : FuzzyQuasiIdeal S) : q.toFun = q := (rfl)
theorem coe_injective :
    Function.Injective (fun q : FuzzyQuasiIdeal S ↦ (q : S → unitInterval)) :=
  DFunLike.coe_injective
theorem isFuzzyQuasiIdeal (q : FuzzyQuasiIdeal S) : IsFuzzyQuasiIdeal q := q.isFuzzyQuasiIdeal'
theorem le_iff {q₁ q₂ : FuzzyQuasiIdeal S} : q₁ ≤ q₂ ↔ ∀ a : S, q₁ a ≤ q₂ a := Iff.rfl

/-- Forgetful map sending a fuzzy quasi-ideal to its underlying fuzzy subsemigroup. -/
def toFuzzySubsemigroup (q : FuzzyQuasiIdeal S) : FuzzySubsemigroup S :=
  ⟨q.toFun, q.isFuzzyQuasiIdeal'.isFuzzySubsemigroup⟩
@[simp] theorem toFuzzySubsemigroup_apply (q : FuzzyQuasiIdeal S) (a : S) :
    q.toFuzzySubsemigroup a = q a := (rfl)
theorem coe_toFuzzySubsemigroup (q : FuzzyQuasiIdeal S) :
    (q.toFuzzySubsemigroup : S → unitInterval) = q := (rfl)
theorem toFuzzySubsemigroup_injective : Function.Injective (toFuzzySubsemigroup (S := S)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a
end

/-- The full fuzzy quasi-ideal mapping every element of `S` to `1`. -/
def full (S : Type*) [Semigroup S] : FuzzyQuasiIdeal S :=
  ⟨fullFuzzy S, isFuzzyQuasiIdeal_fullFuzzy⟩
@[simp] theorem full_apply (S : Type*) [Semigroup S] (a : S) : full S a = 1 := (rfl)
theorem coe_full (S : Type*) [Semigroup S] : (full S : S → unitInterval) = fullFuzzy S := (rfl)

end FuzzyQuasiIdeal

section CharBridges
variable {S : Type*} [Semigroup S]

theorem isFuzzySubsemigroup_fuzzyChar_iff {A : Set S} :
    IsFuzzySubsemigroup (fuzzyChar A) ↔ ∀ a b : S, a ∈ A → b ∈ A → a * b ∈ A := by
  refine ⟨fun h a b ha hb ↦ fuzzyChar_apply_eq_one_iff.mp (le_antisymm unitInterval.le_one' ?_),
    fun h a b ↦ ?_⟩
  · simpa [fuzzyChar_apply_of_mem ha, fuzzyChar_apply_of_mem hb] using h a b
  · by_cases ha : a ∈ A
    · by_cases hb : b ∈ A <;> simp [ha, hb, (fun h' ↦ h a b ha h')]
    · simp [ha]

theorem isFuzzySubsemigroup_fuzzyChar_of_subsemigroup (A : Subsemigroup S) :
    IsFuzzySubsemigroup (fuzzyChar (A : Set S)) :=
  isFuzzySubsemigroup_fuzzyChar_iff.mpr fun _ _ ha hb ↦ A.mul_mem ha hb

/-- Bundled characteristic fuzzy subsemigroup $\chi_A$ of a subsemigroup $A \le S$. -/
noncomputable def fuzzySubsemigroupChar (A : Subsemigroup S) : FuzzySubsemigroup S :=
  ⟨fuzzyChar (A : Set S), isFuzzySubsemigroup_fuzzyChar_of_subsemigroup A⟩
@[simp] theorem fuzzySubsemigroupChar_apply (A : Subsemigroup S) (a : S) :
    fuzzySubsemigroupChar A a = fuzzyChar (A : Set S) a := (rfl)
theorem coe_fuzzySubsemigroupChar (A : Subsemigroup S) :
    (fuzzySubsemigroupChar A : S → unitInterval) = fuzzyChar (A : Set S) := (rfl)

theorem isFuzzyLeftIdeal_fuzzyChar_iff {L : Set S} :
    IsFuzzyLeftIdeal (fuzzyChar L) ↔ Semigroup.IsLeftIdealSet L := by
  rw [isFuzzyLeftIdeal_iff, Semigroup.isLeftIdealSet_iff]
  refine ⟨fun h a b hb ↦ fuzzyChar_apply_eq_one_iff.mp (le_antisymm unitInterval.le_one' ?_),
    fun h a b ↦ ?_⟩
  · simpa [fuzzyChar_apply_of_mem hb] using h a b
  · by_cases hb : b ∈ L <;> simp [hb, (fun h' ↦ h a b h')]

theorem isFuzzyRightIdeal_fuzzyChar_iff {R : Set S} :
    IsFuzzyRightIdeal (fuzzyChar R) ↔ Semigroup.IsRightIdealSet R := by
  rw [isFuzzyRightIdeal_iff, Semigroup.isRightIdealSet_iff]
  refine ⟨fun h a b ha ↦ fuzzyChar_apply_eq_one_iff.mp (le_antisymm unitInterval.le_one' ?_),
    fun h a b ↦ ?_⟩
  · simpa [fuzzyChar_apply_of_mem ha] using h a b
  · by_cases ha : a ∈ R <;> simp [ha, (fun h' ↦ h a b h')]

/-- Every $t$-level cut of a fuzzy subsemigroup forms a `Subsemigroup S`. -/
def levelSubsemigroup (f : FuzzySubsemigroup S) (t : unitInterval) : Subsemigroup S where
  carrier := levelCut f t
  mul_mem' {a b} ha hb := (le_inf ha hb).trans (f.min_le_mul a b)

theorem coe_levelSubsemigroup (f : FuzzySubsemigroup S) (t : unitInterval) :
    (levelSubsemigroup f t : Set S) = levelCut f t := (rfl)
@[simp] theorem mem_levelSubsemigroup_iff (f : FuzzySubsemigroup S) (t : unitInterval) (a : S) :
    a ∈ levelSubsemigroup f t ↔ t ≤ f a := Iff.rfl

theorem levelSubsemigroup_fuzzySubsemigroupChar_of_pos (A : Subsemigroup S)
    {t : unitInterval} (ht : 0 < t) : levelSubsemigroup (fuzzySubsemigroupChar A) t = A := by
  ext a; rw [mem_levelSubsemigroup_iff, fuzzySubsemigroupChar_apply]
  have h := Set.ext_iff.mp (levelCut_fuzzyChar_of_pos (A : Set S) ht) a
  simpa [mem_levelCut_iff] using h

end CharBridges

/-! ### 5. Hypograph, Fiber Supremum, and Admissible Subsystems of `S × I` -/

section Hypograph

/-- The hypograph $\mathfrak{S}(S, f) = \{(b, y) \in S \times I : y \le f(b)\}$ of a fuzzy
subset $f : S \to [0, 1]$. -/
def hypograph {S : Type*} (f : S → unitInterval) :
    Set (S × Semigroup.InfSemigroup unitInterval) :=
  {p | p.2.val ≤ f p.1}
lemma hypograph_def {S : Type*} (f : S → unitInterval) :
    hypograph f = {p : S × Semigroup.InfSemigroup unitInterval | p.2.val ≤ f p.1} := (rfl)
@[simp] theorem mem_hypograph_iff {S : Type*} {f : S → unitInterval}
    {p : S × Semigroup.InfSemigroup unitInterval} : p ∈ hypograph f ↔ p.2.val ≤ f p.1 := Iff.rfl
theorem self_mem_hypograph {S : Type*} (f : S → unitInterval) (b : S) :
    (b, ⟨f b⟩) ∈ hypograph f := by rw [mem_hypograph_iff]
theorem hypograph_injective {S : Type*} : Function.Injective (hypograph (S := S)) := by
  intro f g h; funext b
  have h1 : (b, ⟨f b⟩) ∈ hypograph g := h ▸ self_mem_hypograph f b
  have h2 : (b, ⟨g b⟩) ∈ hypograph f := h.symm ▸ self_mem_hypograph g b
  exact le_antisymm h1 h2
theorem hypograph_inter {S : Type*} (f g : S → unitInterval) :
    hypograph (f ⊓ g) = hypograph f ∩ hypograph g := by ext p; simp [le_inf_iff]
theorem hypograph_fullFuzzy {S : Type*} : hypograph (fullFuzzy S) = Set.univ := by
  ext p; simp [unitInterval.le_one']

/-- The hypograph of a fuzzy subsemigroup $f$ as a subsemigroup of
$S \times \mathrm{InfSemigroup}([0, 1])$. -/
def hypographSubsemigroup {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    Subsemigroup (S × Semigroup.InfSemigroup unitInterval) where
  carrier := hypograph f
  mul_mem' {a b} ha hb := by
    simp only [mem_hypograph_iff, Prod.fst_mul, Prod.snd_mul,
      Semigroup.InfSemigroup.mul_val] at ha hb ⊢
    exact (inf_le_inf ha hb).trans (f.min_le_mul a.1 b.1)

@[simp] lemma coe_hypographSubsemigroup {S : Type*} [Semigroup S] (f : FuzzySubsemigroup S) :
    (hypographSubsemigroup f : Set (S × Semigroup.InfSemigroup unitInterval)) = hypograph f :=
  (rfl)
@[simp] theorem mem_hypographSubsemigroup_iff {S : Type*} [Semigroup S] {f : FuzzySubsemigroup S}
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ hypographSubsemigroup f ↔ p.2.val ≤ f p.1 := Iff.rfl

theorem isLeftIdealSet_hypograph {S : Type*} [Semigroup S] {f : S → unitInterval}
    (hf : IsFuzzyLeftIdeal f) : Semigroup.IsLeftIdealSet (hypograph f) := by
  rw [Semigroup.isLeftIdealSet_iff]; intro a b hb
  simp only [mem_hypograph_iff, Prod.fst_mul, Prod.snd_mul,
    Semigroup.InfSemigroup.mul_val] at hb ⊢
  exact (inf_le_right.trans hb).trans (hf a.1 b.1)

theorem isRightIdealSet_hypograph {S : Type*} [Semigroup S] {f : S → unitInterval}
    (hf : IsFuzzyRightIdeal f) : Semigroup.IsRightIdealSet (hypograph f) := by
  rw [Semigroup.isRightIdealSet_iff]; intro a b ha
  simp only [mem_hypograph_iff, Prod.fst_mul, Prod.snd_mul,
    Semigroup.InfSemigroup.mul_val] at ha ⊢
  exact (inf_le_left.trans ha).trans (hf a.1 b.1)

/-- The fiber supremum $\sup \{y \in [0, 1] : (b, y) \in T\}$ of a subset
$T \subseteq S \times I$. -/
noncomputable def fiberSup {S : Type*} (T : Set (S × Semigroup.InfSemigroup unitInterval))
    (b : S) : unitInterval := sSup {y : unitInterval | (b, ⟨y⟩) ∈ T}
lemma fiberSup_def {S : Type*} (T : Set (S × Semigroup.InfSemigroup unitInterval)) (b : S) :
    fiberSup T b = sSup {y : unitInterval | (b, ⟨y⟩) ∈ T} := (rfl)
theorem le_fiberSup_of_mem {S : Type*} {T : Set (S × Semigroup.InfSemigroup unitInterval)}
    {b : S} {y : unitInterval} (h : (b, ⟨y⟩) ∈ T) : y ≤ fiberSup T b := le_sSup h
theorem fiberSup_le_iff {S : Type*} {T : Set (S × Semigroup.InfSemigroup unitInterval)}
    {b : S} {t : unitInterval} :
    fiberSup T b ≤ t ↔ ∀ y : unitInterval, (b, ⟨y⟩) ∈ T → y ≤ t := sSup_le_iff
theorem lt_fiberSup_iff {S : Type*} {T : Set (S × Semigroup.InfSemigroup unitInterval)}
    {b : S} {t : unitInterval} :
    t < fiberSup T b ↔ ∃ y : unitInterval, (b, ⟨y⟩) ∈ T ∧ t < y := lt_sSup_iff
@[simp] theorem fiberSup_hypograph {S : Type*} (f : S → unitInterval) (b : S) :
    fiberSup (hypograph f) b = f b :=
  le_antisymm (fiberSup_le_iff.mpr fun _ h ↦ h) (le_fiberSup_of_mem (self_mem_hypograph f b))
theorem fiberSup_eq_zero_of_notMem_fst {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} {b : S} (h : b ∉ Prod.fst '' T) :
    fiberSup T b = 0 :=
  le_antisymm (fiberSup_le_iff.mpr fun y hy ↦ (h ⟨(b, ⟨y⟩), hy, rfl⟩).elim) unitInterval.nonneg'
theorem subset_hypograph_fiberSup {S : Type*}
    (T : Set (S × Semigroup.InfSemigroup unitInterval)) : T ⊆ hypograph (fiberSup T) :=
  fun ⟨_, ⟨_⟩⟩ h ↦ le_fiberSup_of_mem h
theorem fiberSup_mono {S : Type*} {T₁ T₂ : Set (S × Semigroup.InfSemigroup unitInterval)}
    (h : T₁ ⊆ T₂) : fiberSup T₁ ≤ fiberSup T₂ :=
  fun _ ↦ fiberSup_le_iff.mpr fun _ hy ↦ le_fiberSup_of_mem (h hy)

/-- The hypograph admissibility conditions for a subset $T \subseteq S \times I$: full first
projection, closedness at fiber suprema, and downward closedness in each fiber. -/
def SatisfiesHypographConds {S : Type*}
    (T : Set (S × Semigroup.InfSemigroup unitInterval)) : Prop :=
  (Prod.fst '' T = Set.univ) ∧
    (∀ b : S, (b, ⟨fiberSup T b⟩) ∈ T) ∧
    (∀ b : S, ∀ y : unitInterval, y ≤ fiberSup T b → (b, ⟨y⟩) ∈ T)
lemma satisfiesHypographConds_def {S : Type*}
    (T : Set (S × Semigroup.InfSemigroup unitInterval)) :
    SatisfiesHypographConds T =
      ((Prod.fst '' T = Set.univ) ∧
        (∀ b : S, (b, ⟨fiberSup T b⟩) ∈ T) ∧
        (∀ b : S, ∀ y : unitInterval, y ≤ fiberSup T b → (b, ⟨y⟩) ∈ T)) := (rfl)
@[simp] theorem satisfiesHypographConds_iff {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} :
    SatisfiesHypographConds T ↔
      (Prod.fst '' T = Set.univ) ∧
        (∀ b : S, (b, ⟨fiberSup T b⟩) ∈ T) ∧
        (∀ b : S, ∀ y : unitInterval, y ≤ fiberSup T b → (b, ⟨y⟩) ∈ T) := Iff.rfl

theorem satisfiesHypographConds_hypograph {S : Type*} (f : S → unitInterval) :
    SatisfiesHypographConds (hypograph f) := by
  refine ⟨?_, fun b ↦ ?_, fun b y hy ↦ ?_⟩
  · ext b; simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨(b, ⟨f b⟩), self_mem_hypograph f b, rfl⟩
  · rw [fiberSup_hypograph]; exact self_mem_hypograph f b
  · rw [fiberSup_hypograph] at hy; exact hy

theorem SatisfiesHypographConds.fst_image {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} (hT : SatisfiesHypographConds T) :
    Prod.fst '' T = Set.univ := hT.1
theorem SatisfiesHypographConds.fiberSup_mem {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} (hT : SatisfiesHypographConds T) (b : S) :
    (b, ⟨fiberSup T b⟩) ∈ T := hT.2.1 b
theorem SatisfiesHypographConds.downward_closed {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} (hT : SatisfiesHypographConds T)
    {b : S} {y : unitInterval} (hy : y ≤ fiberSup T b) : (b, ⟨y⟩) ∈ T := hT.2.2 b y hy
theorem SatisfiesHypographConds.mem_iff_le_fiberSup {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} (hT : SatisfiesHypographConds T)
    {p : S × Semigroup.InfSemigroup unitInterval} : p ∈ T ↔ p.2.val ≤ fiberSup T p.1 := by
  rcases p with ⟨b, ⟨y⟩⟩; exact ⟨le_fiberSup_of_mem, hT.downward_closed⟩
theorem SatisfiesHypographConds.hypograph_fiberSup {S : Type*}
    {T : Set (S × Semigroup.InfSemigroup unitInterval)} (hT : SatisfiesHypographConds T) :
    hypograph (fiberSup T) = T := by
  ext p; rw [mem_hypograph_iff, hT.mem_iff_le_fiberSup]

/-- An admissible subsemigroup of $S \times I$: a subsemigroup satisfying
`SatisfiesHypographConds`. -/
structure AdmissibleSubsemigroup (S : Type*) [Semigroup S] where
  /-- The underlying subsemigroup of $S \times I$. -/
  toSubsemigroup : Subsemigroup (S × Semigroup.InfSemigroup unitInterval)
  /-- Admissibility conditions on the underlying set. -/
  conds : SatisfiesHypographConds (toSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval))

namespace AdmissibleSubsemigroup
variable {S : Type*} [Semigroup S]

/-- `SetLike` instance on `AdmissibleSubsemigroup S`. -/
instance instSetLike :
    SetLike (AdmissibleSubsemigroup S) (S × Semigroup.InfSemigroup unitInterval) where
  coe T := (T.toSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval))
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr; exact SetLike.coe_injective h
/-- Partial order on `AdmissibleSubsemigroup S` by inclusion. -/
instance instPartialOrder : PartialOrder (AdmissibleSubsemigroup S) :=
  .ofSetLike (AdmissibleSubsemigroup S)

@[ext] theorem ext {T₁ T₂ : AdmissibleSubsemigroup S}
    (h : ∀ p, p ∈ T₁ ↔ p ∈ T₂) : T₁ = T₂ := SetLike.ext h
theorem mem_iff {T : AdmissibleSubsemigroup S} {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ T ↔ p ∈ T.toSubsemigroup := Iff.rfl
@[simp] theorem mem_toSubsemigroup {T : AdmissibleSubsemigroup S}
    {p : S × Semigroup.InfSemigroup unitInterval} : p ∈ T.toSubsemigroup ↔ p ∈ T := Iff.rfl
@[simp] theorem coe_mk (H : Subsemigroup (S × Semigroup.InfSemigroup unitInterval))
    (hH : SatisfiesHypographConds (H : Set (S × Semigroup.InfSemigroup unitInterval))) :
    ((⟨H, hH⟩ : AdmissibleSubsemigroup S) : Set (S × Semigroup.InfSemigroup unitInterval)) =
      (H : Set (S × Semigroup.InfSemigroup unitInterval)) := (rfl)
theorem coe_toSubsemigroup (T : AdmissibleSubsemigroup S) :
    (T.toSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval)) = (T : Set _) := (rfl)
theorem mul_mem (T : AdmissibleSubsemigroup S) {p q : S × Semigroup.InfSemigroup unitInterval}
    (hp : p ∈ T) (hq : q ∈ T) : p * q ∈ T := T.toSubsemigroup.mul_mem hp hq
theorem mem_iff_le_fiberSup (T : AdmissibleSubsemigroup S)
    {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ T ↔ p.2.val ≤ fiberSup (T : Set _) p.1 := T.conds.mem_iff_le_fiberSup

end AdmissibleSubsemigroup

/-- An admissible left ideal of $S \times I$: a left ideal satisfying
`SatisfiesHypographConds`. -/
structure AdmissibleLeftIdeal (S : Type*) [Semigroup S] where
  /-- The underlying subset of $S \times I$. -/
  carrier : Set (S × Semigroup.InfSemigroup unitInterval)
  /-- Left-ideal closure in $S \times I$. -/
  isLeftIdeal : Semigroup.IsLeftIdealSet carrier
  /-- Admissibility conditions on the carrier. -/
  conds : SatisfiesHypographConds carrier

namespace AdmissibleLeftIdeal
variable {S : Type*} [Semigroup S]

/-- `SetLike` instance on `AdmissibleLeftIdeal S`. -/
instance instSetLike :
    SetLike (AdmissibleLeftIdeal S) (S × Semigroup.InfSemigroup unitInterval) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr
/-- Partial order on `AdmissibleLeftIdeal S` by inclusion. -/
instance instPartialOrder : PartialOrder (AdmissibleLeftIdeal S) :=
  .ofSetLike (AdmissibleLeftIdeal S)

@[ext] theorem ext {L₁ L₂ : AdmissibleLeftIdeal S} (h : ∀ p, p ∈ L₁ ↔ p ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h
theorem mem_iff {L : AdmissibleLeftIdeal S} {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ L ↔ p ∈ L.carrier := Iff.rfl
@[simp] theorem coe_mk (c : Set (S × Semigroup.InfSemigroup unitInterval))
    (hL : Semigroup.IsLeftIdealSet c) (hc : SatisfiesHypographConds c) :
    ((⟨c, hL, hc⟩ : AdmissibleLeftIdeal S) : Set _) = c := (rfl)
theorem coe_eq_carrier (L : AdmissibleLeftIdeal S) : (L : Set _) = L.carrier := (rfl)

/-- View an admissible left ideal as an admissible subsemigroup of $S \times I$. -/
def toAdmissibleSubsemigroup (L : AdmissibleLeftIdeal S) : AdmissibleSubsemigroup S where
  toSubsemigroup := { carrier := L.carrier, mul_mem' := fun {a b} _ hb ↦ L.isLeftIdeal a b hb }
  conds := L.conds
@[simp] theorem mem_toAdmissibleSubsemigroup_iff (L : AdmissibleLeftIdeal S)
    {p : S × Semigroup.InfSemigroup unitInterval} : p ∈ L.toAdmissibleSubsemigroup ↔ p ∈ L :=
  Iff.rfl
theorem coe_toAdmissibleSubsemigroup (L : AdmissibleLeftIdeal S) :
    (L.toAdmissibleSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval)) =
      (L : Set (S × Semigroup.InfSemigroup unitInterval)) := (rfl)
theorem toAdmissibleSubsemigroup_injective :
    Function.Injective (toAdmissibleSubsemigroup (S := S)) :=
  fun _ _ h ↦ ext fun p ↦ by
    have hp := SetLike.ext_iff.mp h p; simpa [mem_toAdmissibleSubsemigroup_iff] using hp

end AdmissibleLeftIdeal

/-- An admissible right ideal of $S \times I$: a right ideal satisfying
`SatisfiesHypographConds`. -/
structure AdmissibleRightIdeal (S : Type*) [Semigroup S] where
  /-- The underlying subset of $S \times I$. -/
  carrier : Set (S × Semigroup.InfSemigroup unitInterval)
  /-- Right-ideal closure in $S \times I$. -/
  isRightIdeal : Semigroup.IsRightIdealSet carrier
  /-- Admissibility conditions on the carrier. -/
  conds : SatisfiesHypographConds carrier

namespace AdmissibleRightIdeal
variable {S : Type*} [Semigroup S]

/-- `SetLike` instance on `AdmissibleRightIdeal S`. -/
instance instSetLike :
    SetLike (AdmissibleRightIdeal S) (S × Semigroup.InfSemigroup unitInterval) where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr
/-- Partial order on `AdmissibleRightIdeal S` by inclusion. -/
instance instPartialOrder : PartialOrder (AdmissibleRightIdeal S) :=
  .ofSetLike (AdmissibleRightIdeal S)

@[ext] theorem ext {R₁ R₂ : AdmissibleRightIdeal S} (h : ∀ p, p ∈ R₁ ↔ p ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h
theorem mem_iff {R : AdmissibleRightIdeal S} {p : S × Semigroup.InfSemigroup unitInterval} :
    p ∈ R ↔ p ∈ R.carrier := Iff.rfl
@[simp] theorem coe_mk (c : Set (S × Semigroup.InfSemigroup unitInterval))
    (hR : Semigroup.IsRightIdealSet c) (hc : SatisfiesHypographConds c) :
    ((⟨c, hR, hc⟩ : AdmissibleRightIdeal S) : Set _) = c := (rfl)
theorem coe_eq_carrier (R : AdmissibleRightIdeal S) : (R : Set _) = R.carrier := (rfl)

/-- View an admissible right ideal as an admissible subsemigroup of $S \times I$. -/
def toAdmissibleSubsemigroup (R : AdmissibleRightIdeal S) : AdmissibleSubsemigroup S where
  toSubsemigroup := { carrier := R.carrier, mul_mem' := fun {a b} ha _ ↦ R.isRightIdeal a b ha }
  conds := R.conds
@[simp] theorem mem_toAdmissibleSubsemigroup_iff (R : AdmissibleRightIdeal S)
    {p : S × Semigroup.InfSemigroup unitInterval} : p ∈ R.toAdmissibleSubsemigroup ↔ p ∈ R :=
  Iff.rfl
theorem coe_toAdmissibleSubsemigroup (R : AdmissibleRightIdeal S) :
    (R.toAdmissibleSubsemigroup : Set (S × Semigroup.InfSemigroup unitInterval)) =
      (R : Set (S × Semigroup.InfSemigroup unitInterval)) := (rfl)
theorem toAdmissibleSubsemigroup_injective :
    Function.Injective (toAdmissibleSubsemigroup (S := S)) :=
  fun _ _ h ↦ ext fun p ↦ by
    have hp := SetLike.ext_iff.mp h p; simpa [mem_toAdmissibleSubsemigroup_iff] using hp

end AdmissibleRightIdeal

end Hypograph

end Papers.arxiv_2310_06728
