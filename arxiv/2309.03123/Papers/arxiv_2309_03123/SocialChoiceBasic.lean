module

public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite

/-!
# Social Choice Primitives

Local social-choice interface under `Papers.arxiv_2309_03123.SocialChoice` backed by
`Cslib.GameTheory.SocialChoice.Ranking` and `Cslib.GameTheory.SocialChoice.SocialChoiceFunction`.
-/

@[expose] public section

namespace Papers.arxiv_2309_03123.SocialChoice

open Cslib.GameTheory.SocialChoice

/-- A strict linear preference ordering on alternatives `α`, backed by `Ranking α`. -/
abbrev LinearPreference (α : Type*) := Ranking α

/-- A preference profile assigning a strict linear preference to each of `N` voters. -/
abbrev Profile (α : Type*) (N : ℕ) := Fin N → LinearPreference α

namespace LinearPreference

variable {α : Type*}

/-- Strict preference relation `P.rel a b` ("`a` is strictly preferred to `b`"). -/
def rel (P : LinearPreference α) (a b : α) : Prop := P.Prefers a b

/-- Transitivity of `LinearPreference.rel` with implicit alternative arguments. -/
theorem trans (P : LinearPreference α) {a b c : α} (hab : P.rel a b) (hbc : P.rel b c) :
    P.rel a c :=
  Ranking.trans P a b c hab hbc

/-- Distinctness of strictly preference-related alternatives. -/
theorem ne_of_rel (P : LinearPreference α) {a b : α} (h : P.rel a b) : a ≠ b :=
  Ranking.ne_of_prefers P h

/-- Trichotomy of a strict linear preference ordering. -/
theorem trichotomous (P : LinearPreference α) (a b : α) : P.rel a b ∨ a = b ∨ P.rel b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · rcases P.total a b hab with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Construct a strict linear preference from an injective rank function `rk : α → ℕ`, where
smaller rank means strictly preferred. -/
def ofRank (rk : α → ℕ) (hinj : Function.Injective rk) : LinearPreference α where
  Prefers a b := rk a < rk b
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total _ _ hab := lt_or_gt_of_ne fun h ↦ hab (hinj h)

/-- Characterization of `ofRank` in terms of rank comparisons. -/
@[simp]
theorem ofRank_rel_iff (rk : α → ℕ) (hinj : Function.Injective rk) (a b : α) :
    (ofRank rk hinj).rel a b ↔ rk a < rk b :=
  Iff.rfl

/-- Move alternative `a` to the top of preference `P`, keeping all other pairwise comparisons
unchanged. -/
def moveToTop (P : LinearPreference α) (a : α) : LinearPreference α :=
  P.toTop a

/-- Characterization of the strict preference relation of `P.moveToTop a`. -/
@[simp]
theorem moveToTop_rel_iff (P : LinearPreference α) (a x y : α) :
    (P.moveToTop a).rel x y ↔ (x = a ∧ y ≠ a) ∨ (x ≠ a ∧ y ≠ a ∧ P.rel x y) := by
  dsimp only [moveToTop, rel]
  by_cases hx : x = a
  · subst hx
    by_cases hy : y = x
    · subst hy
      simp [Ranking.irrefl]
    · simp [hy, P.isTop_toTop x y hy]
  · by_cases hy : y = a
    · subst hy
      have hnot : ¬ (P.toTop y).Prefers x y := (P.toTop y).asymm (P.isTop_toTop y x hx)
      simp [hx, hnot]
    · simp [hx, hy, P.toTop_prefers_of_ne hx hy]

/-- Moving `a` to the top preserves `P.rel x y` whenever `y ≠ a`. -/
theorem rel_moveToTop_of_rel (P : LinearPreference α) (a x y : α)
    (hxy : P.rel x y) (hy : y ≠ a) : (P.moveToTop a).rel x y := by
  rw [moveToTop_rel_iff]
  by_cases hx : x = a
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy, hxy⟩

/-- Moving `a` to the top makes `a` the top alternative. -/
@[simp]
theorem top_moveToTop [Finite α] [Nonempty α] (P : LinearPreference α) (a : α) :
    (P.moveToTop a).top = a :=
  ((P.moveToTop a).isTop_iff_eq_top.mp (P.isTop_toTop a)).symm

/-- The top alternative of `P` is strictly preferred to every other alternative. -/
theorem top_rel_of_ne [Finite α] [Nonempty α] (P : LinearPreference α)
    {b : α} (hb : b ≠ P.top) : P.rel P.top b :=
  P.isTop_top b hb

end LinearPreference

/-- Maskin monotonicity of a social choice function `f : Profile α N → α`. -/
def IsMonotonic {α : Type*} {N : ℕ} (f : Profile α N → α) : Prop :=
  ∀ (P Q : Profile α N) (a : α), f P = a →
    (∀ l b, (P l).rel a b → (Q l).rel a b) → f Q = a

/-- Unanimity of a social choice function `f : Profile α N → α`. -/
def IsUnanimous {α : Type*} [Finite α] [Nonempty α] {N : ℕ} (f : Profile α N → α) : Prop :=
  ∀ (P : Profile α N) (a : α), (∀ l, (P l).top = a) → f P = a

/-- Strategy-proofness of a social choice function `f : Profile α N → α`. -/
def IsStrategyProof {α : Type*} {N : ℕ} (f : Profile α N → α) : Prop :=
  ∀ (P Q : Profile α N) (l : Fin N), (∀ k, k ≠ l → P k = Q k) → ¬ (P l).rel (f Q) (f P)

/-- Dictatorship predicate: some voter `l` always receives their top alternative. -/
def IsDictatorial {α : Type*} [Finite α] [Nonempty α] {N : ℕ}
    (f : Profile α N → α) : Prop :=
  ∃ l : Fin N, ∀ P : Profile α N, f P = (P l).top

/-- The dictatorial social choice function choosing voter `l`'s top alternative. -/
noncomputable def dictatorRule (α : Type*) [Finite α] [Nonempty α] {N : ℕ} (l : Fin N) :
    Profile α N → α :=
  fun P ↦ (P l).top

/-- Evaluation lemma for `dictatorRule`. -/
@[simp]
theorem dictatorRule_apply {α : Type*} [Finite α] [Nonempty α] {N : ℕ} (l : Fin N)
    (P : Profile α N) : dictatorRule α l P = (P l).top :=
  rfl

/-- Every dictatorial social choice function is Maskin monotonic. -/
theorem IsDictatorial.isMonotonic {α : Type*} [Finite α] [Nonempty α] {N : ℕ}
    {f : Profile α N → α} (hdict : IsDictatorial f) : IsMonotonic f := by
  rcases hdict with ⟨l, hl⟩
  intro P Q a hfa hmono
  rw [hl Q]
  by_contra hne
  have hrelP : (P l).rel a (Q l).top := by
    rw [← hfa, hl P]
    exact (P l).top_rel_of_ne (by rw [← hl P, hfa]; exact hne)
  have hrelQ : (Q l).rel a (Q l).top := hmono l (Q l).top hrelP
  exact (Q l).asymm hrelQ ((Q l).top_rel_of_ne (Ne.symm hne))

/-- Every dictatorial social choice function is unanimous. -/
theorem IsDictatorial.isUnanimous {α : Type*} [Finite α] [Nonempty α] {N : ℕ}
    {f : Profile α N → α} (hdict : IsDictatorial f) : IsUnanimous f := by
  rcases hdict with ⟨l, hl⟩
  intro P a htop
  rw [hl P, htop l]

end Papers.arxiv_2309_03123.SocialChoice
