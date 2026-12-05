module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v1), https://arxiv.org/abs/2305.05860v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.Bicomplex
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic

/-!
# Cross-Weights, Crossfaces, Adjacencies, and Combinatorial Degrees

Weights on crossimplicial bicomplexes, cell swap equivalences, horizontal faces, top and bottom
crossface maps and face sets, outer/inner crossimplex adjacencies, and weighted TO/TI/BO/BI
degrees.

## Main declarations

- `Papers.arxiv_2305_05860.CrossBicomplex.IsPositiveWeight`, `CrossBicomplex.unitWeight`,
  `CrossBicomplex.Cell.cast`, `CrossBicomplex.Cell.castEquiv`, `CrossBicomplex.Cell.swap`,
  `CrossBicomplex.Cell.swapEquiv`, `CrossBicomplex.isPositiveWeight_swap_iff`.
- `CrossBicomplex.Cell.topHoriz`, `CrossBicomplex.Cell.botHoriz`,
  `CrossBicomplex.interconnected_topHoriz_botHoriz`.
- `CrossBicomplex.topFaces`, `CrossBicomplex.botFaces`, `CrossBicomplex.IsTopOuterAdj`,
  `CrossBicomplex.IsTopInnerAdj`, `CrossBicomplex.IsBotOuterAdj`,
  `CrossBicomplex.IsBotInnerAdj`.
- `CrossBicomplex.Cell.topVertex`, `CrossBicomplex.Cell.botVertex`,
  `CrossBicomplex.Cell.topFace`, `CrossBicomplex.Cell.botFace`, `CrossBicomplex.degTO`,
  `CrossBicomplex.degTI`, `CrossBicomplex.degBO`, `CrossBicomplex.degBI`,
  `CrossBicomplex.degTI_unitWeight_zero_neg_one`.

## Source correspondence

- `csmc.tex`: positive weights on CSBs.
- `cross-hom.tex`: crossface maps (Eq. (1)), horizontal faces, cross-boundaries `∂^{(1)} a` and
  `∂^{(2)} a`, TO/TI/BO/BI adjacencies, and weighted degrees.

## Formalization Notes

- At `k = 0`, `l = -1`, `X_{-1,-1} = ∅`, so `degTI X X.unitWeight a = 0` rather than `0 + 1`
  (`cross-hom.tex:63`); proved in `CrossBicomplex.degTI_unitWeight_zero_neg_one`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

namespace CrossBicomplex

/-! ### 1. Positive weights, cell swap symmetry, and horizontal faces -/

section WeightsAndSwap

variable {V₁ V₂ : Type*}

/-- Predicate that a weight function `w` on a CSB `X` takes strictly positive values on every
`(k, l)`-cell. -/
def IsPositiveWeight (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) : Prop :=
  ∀ {k l : ℤ} (a : X.Cell k l), 0 < w a

/-- Definitional characterization of `CrossBicomplex.IsPositiveWeight`. -/
theorem isPositiveWeight_def (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) :
    X.IsPositiveWeight w ↔ ∀ {k l : ℤ} (a : X.Cell k l), 0 < w a :=
  Iff.rfl

/-- Characterization of `X.IsPositiveWeight w`: every cell has strictly positive weight. -/
@[simp, grind =]
theorem isPositiveWeight_iff {X : CrossBicomplex V₁ V₂}
    {w : ∀ {k l : ℤ}, X.Cell k l → ℝ} :
    X.IsPositiveWeight w ↔ ∀ {k l : ℤ} (a : X.Cell k l), 0 < w a :=
  Iff.rfl

/-- The unit weight on a CSB `X`, assigning `1` to every cell. -/
def unitWeight (X : CrossBicomplex V₁ V₂) {k l : ℤ} (_ : X.Cell k l) : ℝ := 1

/-- Definitional characterization of `CrossBicomplex.unitWeight`. -/
theorem unitWeight_def (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a : X.Cell k l) :
    X.unitWeight a = 1 :=
  rfl

/-- Evaluation of `X.unitWeight` at any cell is `1`. -/
@[simp, grind =]
theorem unitWeight_apply (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a : X.Cell k l) :
    X.unitWeight a = 1 :=
  rfl

/-- The unit weight on `X` is strictly positive. -/
theorem isPositiveWeight_unitWeight (X : CrossBicomplex V₁ V₂) :
    X.IsPositiveWeight X.unitWeight :=
  fun _ ↦ zero_lt_one

/-- `X.Cell k l` is empty whenever `(k, l) = (-1, -1)` or `k < -1` or `l < -1`. -/
theorem isEmpty_cell_of_le (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    (h : (k = -1 ∧ l = -1) ∨ k < -1 ∨ l < -1) : IsEmpty (X.Cell k l) :=
  ⟨fun a ↦ by
    obtain ⟨ha, h1, h2⟩ := a.2
    rcases h with ⟨rfl, rfl⟩ | hk | hl
    · rcases X.nonempty_of_mem ha with hn1 | hn2
      · have := Finset.card_pos.mpr hn1; omega
      · have := Finset.card_pos.mpr hn2; omega
    · omega
    · omega⟩

/-- Reindex a cell along equal degree integers. -/
def Cell.cast {X : CrossBicomplex V₁ V₂} {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') (a : X.Cell k l) : X.Cell k' l' :=
  ⟨a.1, hk ▸ hl ▸ a.2⟩

/-- Underlying finset pair of `Cell.cast hk hl a`. -/
@[simp, grind =]
theorem Cell.cast_val {X : CrossBicomplex V₁ V₂} {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') (a : X.Cell k l) :
    (Cell.cast hk hl a).1 = a.1 :=
  rfl

/-- Casting a cell along `rfl, rfl` is the identity. -/
@[simp]
theorem Cell.cast_rfl {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    Cell.cast rfl rfl a = a :=
  rfl

/-- Equivalence reindexing cells along equal degree integers. -/
def Cell.castEquiv (X : CrossBicomplex V₁ V₂) {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') : X.Cell k l ≃ X.Cell k' l' where
  toFun := Cell.cast hk hl
  invFun := Cell.cast hk.symm hl.symm
  left_inv _ := Cell.ext rfl
  right_inv _ := Cell.ext rfl

/-- Forward application of `Cell.castEquiv` equals `Cell.cast`. -/
@[simp, grind =]
theorem Cell.castEquiv_apply (X : CrossBicomplex V₁ V₂) {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') (a : X.Cell k l) :
    Cell.castEquiv X hk hl a = Cell.cast hk hl a :=
  rfl

/-- Inverse application of `Cell.castEquiv` equals `Cell.cast` with symmetric equalities. -/
@[simp, grind =]
theorem Cell.castEquiv_symm_apply (X : CrossBicomplex V₁ V₂) {k k' l l' : ℤ}
    (hk : k = k') (hl : l = l') (a : X.Cell k' l') :
    (Cell.castEquiv X hk hl).symm a = Cell.cast hk.symm hl.symm a :=
  rfl

/-- Map a `(k, l)`-cell of `X` to the corresponding `(l, k)`-cell of `X.swap`. -/
def Cell.swap {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) : X.swap.Cell l k :=
  ⟨(a.1.2, a.1.1), a.2.1, a.2.2.2, a.2.2.1⟩

/-- Underlying finset pair of `Cell.swap a`. -/
@[simp, grind =]
theorem Cell.swap_val {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    (Cell.swap a).1 = (a.1.2, a.1.1) :=
  rfl

/-- Swapping a cell twice yields the original cell. -/
@[simp]
theorem Cell.swap_swap {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    Cell.swap (Cell.swap a) = a :=
  Cell.ext (Prod.ext rfl rfl)

/-- Injectivity of `Cell.swap`. -/
theorem Cell.swap_injective {X : CrossBicomplex V₁ V₂} {k l : ℤ} :
    Function.Injective (Cell.swap (X := X) (k := k) (l := l)) :=
  fun _ _ h ↦ Cell.ext (Prod.ext (congrArg (fun c ↦ c.1.2) h) (congrArg (fun c ↦ c.1.1) h))

/-- Equivalence between `(k, l)`-cells of `X` and `(l, k)`-cells of `X.swap`. -/
def Cell.swapEquiv (X : CrossBicomplex V₁ V₂) (k l : ℤ) : X.Cell k l ≃ X.swap.Cell l k where
  toFun := Cell.swap
  invFun b := ⟨(b.1.2, b.1.1), b.2.1, b.2.2.2, b.2.2.1⟩
  left_inv _ := Cell.ext rfl
  right_inv _ := Cell.ext rfl

/-- Forward application of `Cell.swapEquiv` equals `Cell.swap`. -/
@[simp, grind =]
theorem Cell.swapEquiv_apply (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a : X.Cell k l) :
    Cell.swapEquiv X k l a = Cell.swap a :=
  rfl

/-- Inverse application of `Cell.swapEquiv` on `Cell.swap a` recovers `a`. -/
@[simp]
theorem Cell.swapEquiv_symm_swap (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a : X.Cell k l) :
    (Cell.swapEquiv X k l).symm (Cell.swap a) = a :=
  Cell.ext rfl

/-- Inverse application of `Cell.swapEquiv` has underlying pair `(b.1.2, b.1.1)`. -/
@[simp, grind =]
theorem Cell.swapEquiv_symm_val (X : CrossBicomplex V₁ V₂) {k l : ℤ} (b : X.swap.Cell l k) :
    ((Cell.swapEquiv X k l).symm b).1 = (b.1.2, b.1.1) :=
  rfl

/-- Swapping a positive weight on `X` yields a positive weight on `X.swap`. -/
theorem isPositiveWeight_swap_iff {X : CrossBicomplex V₁ V₂}
    {w : ∀ {k l : ℤ}, X.Cell k l → ℝ} :
    X.swap.IsPositiveWeight (fun {l k} b ↦ w ((Cell.swapEquiv X k l).symm b)) ↔
      X.IsPositiveWeight w := by
  refine ⟨fun h k l a ↦ ?_, fun h l k b ↦ h _⟩
  rw [← Cell.swapEquiv_symm_swap X a]
  exact h (Cell.swap a)

/-- Cardinality identity `(a.1.1.card : ℤ) = k + 1` for a `(k, l)`-cell `a`. -/
theorem Cell.card_fst {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    (a.1.1.card : ℤ) = k + 1 :=
  a.2.2.1

/-- Cardinality identity `(a.1.2.card : ℤ) = l + 1` for a `(k, l)`-cell `a`. -/
theorem Cell.card_snd {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    (a.1.2.card : ℤ) = l + 1 :=
  a.2.2.2

/-- Nonnegativity of `k + 1` whenever `X.Cell k l` is inhabited. -/
theorem Cell.neg_one_le_fst {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    -1 ≤ k := by
  have := Cell.card_fst a
  omega

/-- Nonnegativity of `l + 1` whenever `X.Cell k l` is inhabited. -/
theorem Cell.neg_one_le_snd {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    -1 ≤ l := by
  have := Cell.card_snd a
  omega

/-- The top horizontal face `a^{(1)} ∈ X_{k,-1}` of a `(k, l)`-cell `a` with `0 ≤ k`. -/
def Cell.topHoriz {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) (hk : 0 ≤ k) :
    X.Cell k (-1) :=
  have hc : a.1.1.card > 0 := by have := Cell.card_fst a; omega
  have hne : a.1.1.Nonempty := Finset.card_pos.mp hc
  ⟨(a.1.1, ∅), X.subset_mem a.2.1 (Finset.Subset.refl _) (Finset.empty_subset _) (Or.inl hne),
    a.2.2.1, by simp⟩

/-- Underlying pair of `Cell.topHoriz a hk`. -/
@[simp, grind =]
theorem Cell.topHoriz_val {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l)
    (hk : 0 ≤ k) : (Cell.topHoriz a hk).1 = (a.1.1, ∅) :=
  rfl

/-- The bottom horizontal face `a^{(2)} ∈ X_{-1,l}` of a `(k, l)`-cell `a` with `0 ≤ l`. -/
def Cell.botHoriz {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) (hl : 0 ≤ l) :
    X.Cell (-1) l :=
  have hc : a.1.2.card > 0 := by have := Cell.card_snd a; omega
  have hne : a.1.2.Nonempty := Finset.card_pos.mp hc
  ⟨(∅, a.1.2), X.subset_mem a.2.1 (Finset.empty_subset _) (Finset.Subset.refl _) (Or.inr hne),
    by simp, a.2.2.2⟩

/-- Underlying pair of `Cell.botHoriz a hl`. -/
@[simp, grind =]
theorem Cell.botHoriz_val {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l)
    (hl : 0 ≤ l) : (Cell.botHoriz a hl).1 = (∅, a.1.2) :=
  rfl

/-- A `(k, l)`-cell with `0 ≤ k` and `0 ≤ l` interconnects its top and bottom horizontal faces. -/
theorem interconnected_topHoriz_botHoriz {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    (a : X.Cell k l) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    X.Interconnected (Cell.topHoriz a hk).1.1 (Cell.botHoriz a hl).1.2 :=
  a.2.1

end WeightsAndSwap

/-! ### 2. Cross-boundary face sets and outer/inner adjacencies -/

section FacesAndAdjacency

variable {V₁ V₂ : Type*}

/-- Subset `∂^{(1)} a ⊆ X_{k-1,l}` of top crossfaces of `a : X.Cell k l`. -/
def topFaces {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    Set (X.Cell (k - 1) l) :=
  {b | b.1.2 = a.1.2 ∧ b.1.1 ⊆ a.1.1}

/-- Membership characterization for `topFaces a`. -/
@[simp, grind =]
theorem mem_topFaces_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a : X.Cell k l}
    {b : X.Cell (k - 1) l} :
    b ∈ topFaces a ↔ b.1.2 = a.1.2 ∧ b.1.1 ⊆ a.1.1 :=
  Iff.rfl

/-- Subset `∂^{(2)} a ⊆ X_{k,l-1}` of bottom crossfaces of `a : X.Cell k l`. -/
def botFaces {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a : X.Cell k l) :
    Set (X.Cell k (l - 1)) :=
  {b | b.1.1 = a.1.1 ∧ b.1.2 ⊆ a.1.2}

/-- Membership characterization for `botFaces a`. -/
@[simp, grind =]
theorem mem_botFaces_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a : X.Cell k l}
    {b : X.Cell k (l - 1)} :
    b ∈ botFaces a ↔ b.1.1 = a.1.1 ∧ b.1.2 ⊆ a.1.2 :=
  Iff.rfl

/-- Symmetry between `botFaces` in `X` and `topFaces` in `X.swap`. -/
theorem mem_topFaces_swap_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a : X.Cell k l}
    {b : X.Cell k (l - 1)} :
    Cell.swap b ∈ topFaces (Cell.swap a) ↔ b ∈ botFaces a := by
  simp [topFaces, botFaces]

/-- `a, b ∈ X_{k,l}` are top-outer adjacent via a specific `(k + 1, l)`-cell `c`. -/
def IsTopOuterAdjAt (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    (c : X.Cell (k + 1) l) (a b : X.Cell k l) : Prop :=
  a.1.2 = c.1.2 ∧ a.1.1 ⊆ c.1.1 ∧ b.1.2 = c.1.2 ∧ b.1.1 ⊆ c.1.1

/-- Characterization of `IsTopOuterAdjAt` via `topFaces`. -/
@[simp, grind =]
theorem isTopOuterAdjAt_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    {c : X.Cell (k + 1) l} {a b : X.Cell k l} :
    X.IsTopOuterAdjAt c a b ↔
      Cell.cast (add_sub_cancel_right k 1).symm rfl a ∈ topFaces c ∧
        Cell.cast (add_sub_cancel_right k 1).symm rfl b ∈ topFaces c := by
  simp only [IsTopOuterAdjAt, mem_topFaces_iff, Cell.cast_val, and_assoc]

/-- `a, b ∈ X_{k,l}` are top-outer (TO) adjacent if they share a top coface `c ∈ X_{k+1,l}`. -/
def IsTopOuterAdj (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a b : X.Cell k l) : Prop :=
  ∃ c : X.Cell (k + 1) l, X.IsTopOuterAdjAt c a b

/-- Definitional characterization of `IsTopOuterAdj`. -/
theorem isTopOuterAdj_def {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a b : X.Cell k l) :
    X.IsTopOuterAdj a b ↔ ∃ c : X.Cell (k + 1) l, X.IsTopOuterAdjAt c a b :=
  Iff.rfl

/-- `a, b ∈ X_{k,l}` are top-inner adjacent via a specific `(k - 1, l)`-cell `d`. -/
def IsTopInnerAdjAt (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    (d : X.Cell (k - 1) l) (a b : X.Cell k l) : Prop :=
  d ∈ topFaces a ∧ d ∈ topFaces b

/-- Definitional characterization of `IsTopInnerAdjAt`. -/
@[simp, grind =]
theorem isTopInnerAdjAt_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    {d : X.Cell (k - 1) l} {a b : X.Cell k l} :
    X.IsTopInnerAdjAt d a b ↔ d ∈ topFaces a ∧ d ∈ topFaces b :=
  Iff.rfl

/-- `a, b ∈ X_{k,l}` are top-inner (TI) adjacent if they share a top crossface `d ∈ X_{k-1,l}`. -/
def IsTopInnerAdj (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a b : X.Cell k l) : Prop :=
  ∃ d : X.Cell (k - 1) l, X.IsTopInnerAdjAt d a b

/-- Definitional characterization of `IsTopInnerAdj`. -/
theorem isTopInnerAdj_def {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a b : X.Cell k l) :
    X.IsTopInnerAdj a b ↔ ∃ d : X.Cell (k - 1) l, X.IsTopInnerAdjAt d a b :=
  Iff.rfl

/-- `a, b ∈ X_{k,l}` are bottom-outer adjacent via a specific `(k, l + 1)`-cell `c`. -/
def IsBotOuterAdjAt (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    (c : X.Cell k (l + 1)) (a b : X.Cell k l) : Prop :=
  a.1.1 = c.1.1 ∧ a.1.2 ⊆ c.1.2 ∧ b.1.1 = c.1.1 ∧ b.1.2 ⊆ c.1.2

/-- Characterization of `IsBotOuterAdjAt` via `botFaces`. -/
@[simp, grind =]
theorem isBotOuterAdjAt_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    {c : X.Cell k (l + 1)} {a b : X.Cell k l} :
    X.IsBotOuterAdjAt c a b ↔
      Cell.cast rfl (add_sub_cancel_right l 1).symm a ∈ botFaces c ∧
        Cell.cast rfl (add_sub_cancel_right l 1).symm b ∈ botFaces c := by
  simp only [IsBotOuterAdjAt, mem_botFaces_iff, Cell.cast_val, and_assoc]

/-- `a, b ∈ X_{k,l}` are bottom-outer (BO) adjacent if they share a bottom coface `c`. -/
def IsBotOuterAdj (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a b : X.Cell k l) : Prop :=
  ∃ c : X.Cell k (l + 1), X.IsBotOuterAdjAt c a b

/-- Definitional characterization of `IsBotOuterAdj`. -/
theorem isBotOuterAdj_def {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a b : X.Cell k l) :
    X.IsBotOuterAdj a b ↔ ∃ c : X.Cell k (l + 1), X.IsBotOuterAdjAt c a b :=
  Iff.rfl

/-- `a, b ∈ X_{k,l}` are bottom-inner adjacent via a specific `(k, l - 1)`-cell `d`. -/
def IsBotInnerAdjAt (X : CrossBicomplex V₁ V₂) {k l : ℤ}
    (d : X.Cell k (l - 1)) (a b : X.Cell k l) : Prop :=
  d ∈ botFaces a ∧ d ∈ botFaces b

/-- Definitional characterization of `IsBotInnerAdjAt`. -/
@[simp, grind =]
theorem isBotInnerAdjAt_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ}
    {d : X.Cell k (l - 1)} {a b : X.Cell k l} :
    X.IsBotInnerAdjAt d a b ↔ d ∈ botFaces a ∧ d ∈ botFaces b :=
  Iff.rfl

/-- `a, b ∈ X_{k,l}` are bottom-inner (BI) adjacent if they share a bottom crossface `d`. -/
def IsBotInnerAdj (X : CrossBicomplex V₁ V₂) {k l : ℤ} (a b : X.Cell k l) : Prop :=
  ∃ d : X.Cell k (l - 1), X.IsBotInnerAdjAt d a b

/-- Definitional characterization of `IsBotInnerAdj`. -/
theorem isBotInnerAdj_def {X : CrossBicomplex V₁ V₂} {k l : ℤ} (a b : X.Cell k l) :
    X.IsBotInnerAdj a b ↔ ∃ d : X.Cell k (l - 1), X.IsBotInnerAdjAt d a b :=
  Iff.rfl

/-- Top-outer adjacency on `X.swap` matches bottom-outer adjacency on `X`. -/
@[simp]
theorem isTopOuterAdj_swap_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l} :
    X.swap.IsTopOuterAdj (Cell.swap a) (Cell.swap b) ↔ X.IsBotOuterAdj a b := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨(Cell.swapEquiv X k (l + 1)).symm c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨Cell.swap c, h⟩

/-- Top-inner adjacency on `X.swap` matches bottom-inner adjacency on `X`. -/
@[simp]
theorem isTopInnerAdj_swap_iff {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l} :
    X.swap.IsTopInnerAdj (Cell.swap a) (Cell.swap b) ↔ X.IsBotInnerAdj a b := by
  constructor
  · rintro ⟨d, hd1, hd2⟩
    refine ⟨(Cell.swapEquiv X k (l - 1)).symm d, ?_, ?_⟩
    · simpa [topFaces, botFaces] using hd1
    · simpa [topFaces, botFaces] using hd2
  · rintro ⟨d, hd1, hd2⟩
    exact ⟨Cell.swap d, mem_topFaces_swap_iff.mpr hd1, mem_topFaces_swap_iff.mpr hd2⟩

/-- For distinct `a ≠ b` in `X_{k,l}`, any common top coface `c ∈ X_{k+1,l}` is unique. -/
theorem eq_of_isTopOuterAdjAt {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c₁ c₂ : X.Cell (k + 1) l}
    (hc₁ : X.IsTopOuterAdjAt c₁ a b) (hc₂ : X.IsTopOuterAdjAt c₂ a b) : c₁ = c₂ := by
  classical
  have hunion : ∀ c : X.Cell (k + 1) l, X.IsTopOuterAdjAt c a b → a.1.1 ∪ b.1.1 = c.1.1 := by
    intro c ⟨ha2, ha1, hb2, hb1⟩
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset ha1 hb1) ?_
    have hne : a.1.1 ≠ b.1.1 := fun h ↦ hab (Cell.ext (Prod.ext h (ha2.trans hb2.symm)))
    have hlt : a.1.1 ⊂ a.1.1 ∪ b.1.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans h.symm.subset)
        (by have := Cell.card_fst a; have := Cell.card_fst b; omega)).symm
    have hclt := Finset.card_lt_card hlt
    have ha1' := Cell.card_fst a
    have hc1' := Cell.card_fst c
    omega
  exact Cell.ext (Prod.ext ((hunion c₁ hc₁).symm.trans (hunion c₂ hc₂))
    (hc₁.1.symm.trans hc₂.1))

/-- For distinct `a ≠ b` in `X_{k,l}`, any shared top crossface `d ∈ X_{k-1,l}` is unique. -/
theorem eq_of_isTopInnerAdjAt {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {d₁ d₂ : X.Cell (k - 1) l}
    (hd₁ : X.IsTopInnerAdjAt d₁ a b) (hd₂ : X.IsTopInnerAdjAt d₂ a b) : d₁ = d₂ := by
  classical
  have hinter : ∀ d : X.Cell (k - 1) l, X.IsTopInnerAdjAt d a b → d.1.1 = a.1.1 ∩ b.1.1 := by
    intro d ⟨ha, hb⟩
    refine Finset.eq_of_subset_of_card_le (Finset.subset_inter ha.2 hb.2) ?_
    have hne : a.1.1 ≠ b.1.1 := fun h ↦ hab (Cell.ext (Prod.ext h (ha.1.symm.trans hb.1)))
    have hlt : a.1.1 ∩ b.1.1 ⊂ a.1.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h ↦ hne ?_⟩
      exact Finset.eq_of_subset_of_card_le (h.symm.subset.trans Finset.inter_subset_right)
        (by have := Cell.card_fst a; have := Cell.card_fst b; omega)
    have hclt := Finset.card_lt_card hlt
    have ha1' := Cell.card_fst a
    have hd1' := Cell.card_fst d
    omega
  exact Cell.ext (Prod.ext ((hinter d₁ hd₁).trans (hinter d₂ hd₂).symm)
    (hd₁.1.1.trans hd₂.1.1.symm))

/-- For distinct `a ≠ b` in `X_{k,l}`, any common bottom coface `c ∈ X_{k,l+1}` is unique. -/
theorem eq_of_isBotOuterAdjAt {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {c₁ c₂ : X.Cell k (l + 1)}
    (hc₁ : X.IsBotOuterAdjAt c₁ a b) (hc₂ : X.IsBotOuterAdjAt c₂ a b) : c₁ = c₂ :=
  Cell.swap_injective (eq_of_isTopOuterAdjAt (fun h ↦ hab (Cell.swap_injective h)) hc₁ hc₂)

/-- For distinct `a ≠ b` in `X_{k,l}`, any shared bottom crossface `d ∈ X_{k,l-1}` is unique. -/
theorem eq_of_isBotInnerAdjAt {X : CrossBicomplex V₁ V₂} {k l : ℤ} {a b : X.Cell k l}
    (hab : a ≠ b) {d₁ d₂ : X.Cell k (l - 1)}
    (hd₁ : X.IsBotInnerAdjAt d₁ a b) (hd₂ : X.IsBotInnerAdjAt d₂ a b) : d₁ = d₂ :=
  Cell.swap_injective (eq_of_isTopInnerAdjAt (fun h ↦ hab (Cell.swap_injective h))
    ⟨mem_topFaces_swap_iff.mpr hd₁.1, mem_topFaces_swap_iff.mpr hd₁.2⟩
    ⟨mem_topFaces_swap_iff.mpr hd₂.1, mem_topFaces_swap_iff.mpr hd₂.2⟩)

end FacesAndAdjacency

end CrossBicomplex

end Papers.arxiv_2305_05860

end

end

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2305_05860

namespace CrossBicomplex

/-! ### 3. Ordered crossface maps and weighted combinatorial degrees -/

section OrderedFaces

variable {V₁ V₂ : Type*}

private theorem fst_card_of_nat {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell (n : ℤ) l) : a.1.1.card = n + 1 := by
  have := Cell.card_fst a
  omega

private theorem snd_card_of_nat {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) : a.1.2.card = m + 1 := by
  have := Cell.card_snd a
  omega

/-- Canonical strictly increasing enumeration of the top vertices `a.1.1` of a `(n, l)`-cell. -/
def Cell.topVertex [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell (n : ℤ) l) : Fin (n + 1) ↪ V₁ :=
  (a.1.1.orderEmbOfFin (by have := Cell.card_fst a; omega)).toEmbedding

/-- Strictly increasing monotonicity of `Cell.topVertex`. -/
theorem Cell.strictMono_topVertex [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell (n : ℤ) l) : StrictMono (Cell.topVertex a) :=
  (a.1.1.orderEmbOfFin (by have := Cell.card_fst a; omega)).strictMono

/-- Every enumerated top vertex belongs to `a.1.1`. -/
@[simp]
theorem Cell.topVertex_mem [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell (n : ℤ) l) (i : Fin (n + 1)) : Cell.topVertex a i ∈ a.1.1 :=
  Finset.orderEmbOfFin_mem a.1.1 (by have := Cell.card_fst a; omega) i

/-- The image of `Cell.topVertex a` equals `a.1.1`. -/
@[simp]
theorem Cell.image_topVertex [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell (n : ℤ) l) : Finset.univ.image (Cell.topVertex a) = a.1.1 :=
  Finset.image_orderEmbOfFin_univ a.1.1 (by have := Cell.card_fst a; omega)

/-- Canonical strictly increasing enumeration of the bottom vertices `a.1.2` of a `(k, m)`-cell. -/
def Cell.botVertex [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) : Fin (m + 1) ↪ V₂ :=
  (a.1.2.orderEmbOfFin (by have := Cell.card_snd a; omega)).toEmbedding

/-- Strictly increasing monotonicity of `Cell.botVertex`. -/
theorem Cell.strictMono_botVertex [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) : StrictMono (Cell.botVertex a) :=
  (a.1.2.orderEmbOfFin (by have := Cell.card_snd a; omega)).strictMono

/-- Every enumerated bottom vertex belongs to `a.1.2`. -/
@[simp]
theorem Cell.botVertex_mem [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) (j : Fin (m + 1)) : Cell.botVertex a j ∈ a.1.2 :=
  Finset.orderEmbOfFin_mem a.1.2 (by have := Cell.card_snd a; omega) j

/-- The image of `Cell.botVertex a` equals `a.1.2`. -/
@[simp]
theorem Cell.image_botVertex [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) : Finset.univ.image (Cell.botVertex a) = a.1.2 :=
  Finset.image_orderEmbOfFin_univ a.1.2 (by have := Cell.card_snd a; omega)

/-- Top vertex enumeration of `Cell.swap a` agrees with bottom vertex enumeration of `a`. -/
@[simp]
theorem Cell.topVertex_swap [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k (m : ℤ)) (j : Fin (m + 1)) :
    Cell.topVertex (Cell.swap a) j = Cell.botVertex a j :=
  rfl

/-- The `i`-th top crossface `d^{(1)}_{i|n+1,l}(a) ∈ X_{n,l}` obtained by deleting the `i`-th
ordered top vertex from an `(n + 1, l)`-cell. -/
def Cell.topFace [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) (i : Fin (n + 2)) : X.Cell (n : ℤ) l :=
  let σ₁ := a.1.1.erase (Cell.topVertex a i)
  have hc1 : σ₁.card = n + 1 := by
    dsimp only [σ₁]
    rw [Finset.card_erase_of_mem (Cell.topVertex_mem a i), fst_card_of_nat a]
    omega
  have hne : σ₁.Nonempty := Finset.card_pos.mp (by omega)
  ⟨(σ₁, a.1.2),
    X.subset_mem a.2.1 (Finset.erase_subset _ _) (Finset.Subset.refl _) (Or.inl hne),
    by simp [hc1], a.2.2.2⟩

/-- Underlying finset pair of `Cell.topFace a i`. -/
@[simp, grind =]
theorem Cell.topFace_val [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) (i : Fin (n + 2)) :
    (Cell.topFace a i).1 = (a.1.1.erase (Cell.topVertex a i), a.1.2) :=
  rfl

/-- Top crossfaces `Cell.topFace a i` are injective in the deleted vertex index `i`. -/
theorem Cell.topFace_injective [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) : Function.Injective (Cell.topFace a) := by
  intro i j hij
  have herase : a.1.1.erase (Cell.topVertex a i) = a.1.1.erase (Cell.topVertex a j) := by
    simpa only [topFace_val] using congrArg (fun b ↦ b.1.1) hij
  exact (Cell.topVertex a).injective
    ((Finset.erase_inj a.1.1 (Cell.topVertex_mem a i)).mp herase)

/-- The increasing top vertex enumeration of `Cell.topFace a i` skips position `i`. -/
@[simp]
theorem Cell.topVertex_topFace [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) (i : Fin (n + 2)) :
    ⇑(Cell.topFace a i).topVertex = Cell.topVertex a ∘ i.succAbove := by
  symm
  apply Finset.orderEmbOfFin_unique (fst_card_of_nat (Cell.topFace a i))
  · intro j
    rw [topFace_val, Finset.mem_erase]
    exact ⟨fun h ↦ i.succAbove_ne j ((Cell.topVertex a).injective h),
      Cell.topVertex_mem a (i.succAbove j)⟩
  · exact (Cell.strictMono_topVertex a).comp (Fin.strictMono_succAbove i)

/-- Semisimplicial face identity for consecutive top crossface deletions. -/
theorem Cell.topFace_topFace [LinearOrder V₁] {X : CrossBicomplex V₁ V₂} {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 2 : ℕ) : ℤ) l) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (Cell.topFace (Cell.topFace a i) j).1 =
      (Cell.topFace (Cell.topFace a (i.succAbove j)) (j.predAbove i)).1 := by
  rw [topFace_val, topFace_val, topFace_val, topFace_val,
    congrFun (topVertex_topFace a i) j,
    congrFun (topVertex_topFace a (i.succAbove j)) (j.predAbove i)]
  simp only [Function.comp_apply, Fin.succAbove_succAbove_predAbove]
  exact Prod.ext Finset.erase_right_comm rfl

/-- The `j`-th bottom crossface `d^{(2)}_{j|k,m+1}(a) ∈ X_{k,m}` obtained by deleting the `j`-th
ordered bottom vertex from a `(k, m + 1)`-cell. -/
def Cell.botFace [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) (j : Fin (m + 2)) : X.Cell k (m : ℤ) :=
  let σ₂ := a.1.2.erase (Cell.botVertex a j)
  have hc2 : σ₂.card = m + 1 := by
    dsimp only [σ₂]
    rw [Finset.card_erase_of_mem (Cell.botVertex_mem a j), snd_card_of_nat a]
    omega
  have hne : σ₂.Nonempty := Finset.card_pos.mp (by omega)
  ⟨(a.1.1, σ₂),
    X.subset_mem a.2.1 (Finset.Subset.refl _) (Finset.erase_subset _ _) (Or.inr hne),
    a.2.2.1, by simp [hc2]⟩

/-- Underlying finset pair of `Cell.botFace a j`. -/
@[simp, grind =]
theorem Cell.botFace_val [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) (j : Fin (m + 2)) :
    (Cell.botFace a j).1 = (a.1.1, a.1.2.erase (Cell.botVertex a j)) :=
  rfl

/-- Bottom crossfaces `Cell.botFace a j` are injective in the deleted vertex index `j`. -/
theorem Cell.botFace_injective [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) : Function.Injective (Cell.botFace a) := by
  intro i j hij
  have herase : a.1.2.erase (Cell.botVertex a i) = a.1.2.erase (Cell.botVertex a j) := by
    simpa only [botFace_val] using congrArg (fun b ↦ b.1.2) hij
  exact (Cell.botVertex a).injective
    ((Finset.erase_inj a.1.2 (Cell.botVertex_mem a i)).mp herase)

/-- Swap commutes with `topFace` and `botFace`. -/
@[simp]
theorem Cell.swap_botFace [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) (j : Fin (m + 2)) :
    Cell.swap (Cell.botFace a j) = Cell.topFace (Cell.swap a) j :=
  Cell.ext rfl

/-- The increasing bottom vertex enumeration of `Cell.botFace a j` skips position `j`. -/
@[simp]
theorem Cell.botVertex_botFace [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) (j : Fin (m + 2)) :
    ⇑(Cell.botFace a j).botVertex = Cell.botVertex a ∘ j.succAbove :=
  Cell.topVertex_topFace (Cell.swap a) j

/-- Semisimplicial face identity for consecutive bottom crossface deletions. -/
theorem Cell.botFace_botFace [LinearOrder V₂] {X : CrossBicomplex V₁ V₂} {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 2 : ℕ) : ℤ)) (i : Fin (m + 3)) (j : Fin (m + 2)) :
    (Cell.botFace (Cell.botFace a i) j).1 =
      (Cell.botFace (Cell.botFace a (i.succAbove j)) (j.predAbove i)).1 := by
  have h := Cell.topFace_topFace (Cell.swap a) i j
  rw [← Cell.swap_botFace, ← Cell.swap_botFace, ← Cell.swap_botFace, ← Cell.swap_botFace] at h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Deleting a top vertex and a bottom vertex commute on `(n + 1, m + 1)`-cells. -/
theorem Cell.topFace_botFace [LinearOrder V₁] [LinearOrder V₂] {X : CrossBicomplex V₁ V₂}
    {n m : ℕ} (a : X.Cell ((n + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ))
    (i : Fin (n + 2)) (j : Fin (m + 2)) :
    Cell.topFace (Cell.botFace a j) i = Cell.botFace (Cell.topFace a i) j := by
  apply Cell.ext
  have h1 : (Cell.botFace a j).topVertex i = Cell.topVertex a i := by
    change ((Cell.botFace a j).1.1.orderEmbOfFin _) i = (a.1.1.orderEmbOfFin _) i
    congr 1
  have h2 : (Cell.topFace a i).botVertex j = Cell.botVertex a j := by
    change ((Cell.topFace a i).1.2.orderEmbOfFin _) j = (a.1.2.orderEmbOfFin _) j
    congr 1
  simp only [topFace_val, botFace_val, h1, h2]

/-- Top face membership characterization for `a : X.Cell ((n + 1 : ℕ) : ℤ) l`. -/
theorem mem_topFaces_iff_exists_topFace [LinearOrder V₁] {X : CrossBicomplex V₁ V₂}
    {n : ℕ} {l : ℤ} {a : X.Cell ((n + 1 : ℕ) : ℤ) l} {b : X.Cell (n : ℤ) l} :
    Cell.cast (by omega) rfl b ∈ topFaces a ↔ ∃ i : Fin (n + 2), Cell.topFace a i = b := by
  constructor
  · rintro ⟨hb2, hb1⟩
    have hss : b.1.1 ⊂ a.1.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hb1, fun h ↦ by
      have hc := congrArg Finset.card h
      have := fst_card_of_nat a; have := fst_card_of_nat b; omega⟩
    obtain ⟨v, hva, hvb⟩ := Finset.ssubset_iff_exists_subset_erase.mp hss
    have hva' : v ∈ Finset.univ.image (Cell.topVertex a) := by simpa using hva
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hva'
    refine ⟨i, Cell.ext (Prod.ext ?_ hb2.symm)⟩
    exact (Finset.eq_of_subset_of_card_le hvb (by
      rw [Finset.card_erase_of_mem (Cell.topVertex_mem a i), fst_card_of_nat a, fst_card_of_nat b]
      omega)).symm
  · rintro ⟨i, rfl⟩
    exact ⟨rfl, Finset.erase_subset _ _⟩

/-- Bottom face membership characterization for `a : X.Cell k ((m + 1 : ℕ) : ℤ)`. -/
theorem mem_botFaces_iff_exists_botFace [LinearOrder V₂] {X : CrossBicomplex V₁ V₂}
    {k : ℤ} {m : ℕ} {a : X.Cell k ((m + 1 : ℕ) : ℤ)} {b : X.Cell k (m : ℤ)} :
    Cell.cast rfl (by omega) b ∈ botFaces a ↔ ∃ j : Fin (m + 2), Cell.botFace a j = b := by
  have hsw : Cell.cast rfl (by omega : (m : ℤ) = ↑(m + 1) - 1) b ∈ botFaces a ↔
      Cell.cast (by omega : (m : ℤ) = ↑(m + 1) - 1) rfl (Cell.swap b) ∈
        topFaces (Cell.swap a) := by
    simp [topFaces, botFaces]
  rw [hsw, mem_topFaces_iff_exists_topFace]
  refine exists_congr fun j ↦ ?_
  rw [← Cell.swap_botFace]
  exact ⟨fun h ↦ Cell.swap_injective h, fun h ↦ congrArg Cell.swap h⟩

/-- Top-outer degree `\deg_{TO}(a, w)` of `a : X.Cell k l` relative to weight `w`. -/
def degTO (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} (a : X.Cell k l) : ℝ :=
  ∑ᶠ a' : X.Cell (k + 1) l, by
    classical exact if a.1.2 = a'.1.2 ∧ a.1.1 ⊆ a'.1.1 then w a' else 0

/-- Top-inner degree `\deg_{TI}(a, w)` of `a : X.Cell k l` relative to weight `w`. -/
def degTI (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} (a : X.Cell k l) : ℝ :=
  ∑ᶠ c : X.Cell (k - 1) l, by classical exact if c ∈ topFaces a then (w c)⁻¹ else 0

/-- Bottom-outer degree `\deg_{BO}(a, w)` of `a : X.Cell k l` relative to weight `w`. -/
def degBO (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} (a : X.Cell k l) : ℝ :=
  ∑ᶠ a' : X.Cell k (l + 1), by
    classical exact if a.1.1 = a'.1.1 ∧ a.1.2 ⊆ a'.1.2 then w a' else 0

/-- Bottom-inner degree `\deg_{BI}(a, w)` of `a : X.Cell k l` relative to weight `w`. -/
def degBI (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} (a : X.Cell k l) : ℝ :=
  ∑ᶠ c : X.Cell k (l - 1), by classical exact if c ∈ botFaces a then (w c)⁻¹ else 0

/-- Finite sum formula for `degTO` when `X.Cell (k + 1) l` has a `Fintype` instance. -/
theorem degTO_eq_sum (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} [Fintype (X.Cell (k + 1) l)] (a : X.Cell k l) :
    X.degTO w a =
      ∑ a' : X.Cell (k + 1) l,
        by classical exact if a.1.2 = a'.1.2 ∧ a.1.1 ⊆ a'.1.1 then w a' else 0 := by
  classical
  dsimp only [degTO]
  rw [finsum_eq_sum_of_fintype]

/-- Finite sum formula for `degTI` when `X.Cell (k - 1) l` has a `Fintype` instance. -/
theorem degTI_eq_sum (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} [Fintype (X.Cell (k - 1) l)] (a : X.Cell k l) :
    X.degTI w a =
      ∑ c : X.Cell (k - 1) l, by classical exact if c ∈ topFaces a then (w c)⁻¹ else 0 := by
  classical
  dsimp only [degTI]
  rw [finsum_eq_sum_of_fintype]

/-- Finite sum formula for `degBO` when `X.Cell k (l + 1)` has a `Fintype` instance. -/
theorem degBO_eq_sum (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} [Fintype (X.Cell k (l + 1))] (a : X.Cell k l) :
    X.degBO w a =
      ∑ a' : X.Cell k (l + 1),
        by classical exact if a.1.1 = a'.1.1 ∧ a.1.2 ⊆ a'.1.2 then w a' else 0 := by
  classical
  dsimp only [degBO]
  rw [finsum_eq_sum_of_fintype]

/-- Finite sum formula for `degBI` when `X.Cell k (l - 1)` has a `Fintype` instance. -/
theorem degBI_eq_sum (X : CrossBicomplex V₁ V₂) (w : ∀ {k l : ℤ}, X.Cell k l → ℝ)
    {k l : ℤ} [Fintype (X.Cell k (l - 1))] (a : X.Cell k l) :
    X.degBI w a =
      ∑ c : X.Cell k (l - 1), by classical exact if c ∈ botFaces a then (w c)⁻¹ else 0 := by
  classical
  dsimp only [degBI]
  rw [finsum_eq_sum_of_fintype]

/-- Symmetry between `degBO` on `X` and `degTO` on `X.swap`. -/
theorem degBO_eq_degTO_swap (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) {k l : ℤ} (a : X.Cell k l) :
    X.degBO w a =
      X.swap.degTO (fun {l' k'} b ↦ w ((Cell.swapEquiv X k' l').symm b)) (Cell.swap a) := by
  classical
  dsimp only [degBO, degTO]
  rw [← finsum_comp_equiv (Cell.swapEquiv X k (l + 1)).symm]
  refine finsum_congr fun c ↦ ?_
  simp only [Cell.swap_val, Cell.swapEquiv_symm_val]
  split_ifs <;> rfl

/-- Symmetry between `degBI` on `X` and `degTI` on `X.swap`. -/
theorem degBI_eq_degTI_swap (X : CrossBicomplex V₁ V₂)
    (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) {k l : ℤ} (a : X.Cell k l) :
    X.degBI w a =
      X.swap.degTI (fun {l' k'} b ↦ w ((Cell.swapEquiv X k' l').symm b)) (Cell.swap a) := by
  classical
  dsimp only [degBI, degTI]
  rw [← finsum_comp_equiv (Cell.swapEquiv X k (l - 1)).symm]
  refine finsum_congr fun c ↦ ?_
  have heq : (Cell.swapEquiv X k (l - 1)).symm c ∈ botFaces a ↔
      c ∈ topFaces (Cell.swap a) := by
    simp [topFaces, botFaces, Cell.swapEquiv]
  simp only [heq]

/-- For unit weights, `degTI` of an `(n + 1, l)`-cell equals `n + 2`. -/
theorem degTI_unitWeight_succ (X : CrossBicomplex V₁ V₂) {n : ℕ} {l : ℤ}
    (a : X.Cell ((n + 1 : ℕ) : ℤ) l) :
    X.degTI X.unitWeight a = (n + 2 : ℝ) := by
  classical
  let _ : LinearOrder V₁ := IsWellOrder.linearOrder (WellOrderingRel : V₁ → V₁ → Prop)
  dsimp only [degTI]
  let f : Fin (n + 2) → X.Cell (((n + 1 : ℕ) : ℤ) - 1) l :=
    fun i ↦ Cell.cast (by omega) rfl (Cell.topFace a i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Cell.topFace_injective a (Cell.ext (congrArg (fun c ↦ c.1) hij))
  have hf_mem : ∀ i, f i ∈ topFaces a := fun _ ↦ ⟨rfl, Finset.erase_subset _ _⟩
  let g := fun c : X.Cell (((n + 1 : ℕ) : ℤ) - 1) l ↦
    if c ∈ topFaces a then (X.unitWeight c)⁻¹ else 0
  have hsupp : Function.support g ⊆
      (Finset.univ.image f : Set (X.Cell (((n + 1 : ℕ) : ℤ) - 1) l)) := by
    intro c hc
    rw [Function.mem_support] at hc
    have hmem : c ∈ topFaces a := by
      by_contra h
      dsimp only [g] at hc
      split_ifs at hc
      exact hc rfl
    let c' : X.Cell (n : ℤ) l := Cell.cast (by omega) rfl c
    have hc' : Cell.cast (by omega : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1) rfl c' ∈ topFaces a :=
      hmem
    obtain ⟨i, hi⟩ := mem_topFaces_iff_exists_topFace.mp hc'
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, Cell.ext (congrArg (fun d ↦ d.1) hi)⟩)
  change ∑ᶠ c, g c = (n + 2 : ℝ)
  rw [finsum_eq_sum_of_support_subset g hsupp, Finset.sum_image (fun i _ j _ hij ↦ hf_inj hij)]
  have hterm : ∀ i : Fin (n + 2), g (f i) = 1 := fun i ↦ by
    dsimp only [g]
    split_ifs with h
    · simp
    · exact absurd (hf_mem i) h
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

/-- For unit weights, `degTI` of a `(0, l)`-cell with `0 ≤ l` equals `1`. -/
theorem degTI_unitWeight_zero_nonneg (X : CrossBicomplex V₁ V₂) {l : ℤ} (hl : 0 ≤ l)
    (a : X.Cell 0 l) :
    X.degTI X.unitWeight a = 1 := by
  classical
  dsimp only [degTI]
  let c₀ : X.Cell ((0 : ℤ) - 1) l := Cell.cast (by omega) rfl (Cell.botHoriz a hl)
  have hc₀ : c₀ ∈ topFaces a := ⟨rfl, Finset.empty_subset _⟩
  rw [finsum_eq_single _ c₀]
  · split_ifs
    simp
  · intro c hc
    have : c ∈ topFaces a → c = c₀ := fun hcmem ↦
      Cell.ext (Prod.ext (Finset.card_eq_zero.mp (by have := Cell.card_fst c; omega)) hcmem.1)
    split_ifs with hmem
    · exact absurd (this hmem) hc
    · rfl

/-- Counterexample to `cross-hom.tex:63` (`degTI (a, 1) = k + 1`): at `k = 0, l = -1`,
`X_{-1,-1} = ∅` forces `degTI X X.unitWeight a = 0 ≠ 1`. -/
@[simp]
theorem degTI_unitWeight_zero_neg_one (X : CrossBicomplex V₁ V₂) (a : X.Cell 0 (-1)) :
    X.degTI X.unitWeight a = 0 := by
  classical
  dsimp only [degTI]
  have hEmpty : IsEmpty (X.Cell ((0 : ℤ) - 1) (-1)) :=
    X.isEmpty_cell_of_le (Or.inl ⟨by omega, rfl⟩)
  exact @finsum_of_isEmpty _ _ _ hEmpty _

/-- For unit weights, `degBI` of a `(k, m + 1)`-cell equals `m + 2`. -/
theorem degBI_unitWeight_succ (X : CrossBicomplex V₁ V₂) {k : ℤ} {m : ℕ}
    (a : X.Cell k ((m + 1 : ℕ) : ℤ)) :
    X.degBI X.unitWeight a = (m + 2 : ℝ) := by
  rw [degBI_eq_degTI_swap]
  have heq : (fun {l' k'} (b : X.swap.Cell l' k') ↦
      X.unitWeight ((Cell.swapEquiv X k' l').symm b)) =
      @CrossBicomplex.unitWeight V₂ V₁ X.swap := rfl
  rw [heq]
  exact degTI_unitWeight_succ X.swap (Cell.swap a)

/-- For unit weights, `degBI` of a `(k, 0)`-cell with `0 ≤ k` equals `1`. -/
theorem degBI_unitWeight_zero_nonneg (X : CrossBicomplex V₁ V₂) {k : ℤ} (hk : 0 ≤ k)
    (a : X.Cell k 0) :
    X.degBI X.unitWeight a = 1 := by
  rw [degBI_eq_degTI_swap]
  have heq : (fun {l' k'} (b : X.swap.Cell l' k') ↦
      X.unitWeight ((Cell.swapEquiv X k' l').symm b)) =
      @CrossBicomplex.unitWeight V₂ V₁ X.swap := rfl
  rw [heq]
  exact degTI_unitWeight_zero_nonneg X.swap hk (Cell.swap a)

/-- At `k = -1, l = 0`, `X_{-1,-1} = ∅` forces `degBI X X.unitWeight a = 0`. -/
@[simp]
theorem degBI_unitWeight_neg_one_zero (X : CrossBicomplex V₁ V₂) (a : X.Cell (-1) 0) :
    X.degBI X.unitWeight a = 0 := by
  rw [degBI_eq_degTI_swap]
  have heq : (fun {l' k'} (b : X.swap.Cell l' k') ↦
      X.unitWeight ((Cell.swapEquiv X k' l').symm b)) =
      @CrossBicomplex.unitWeight V₂ V₁ X.swap := rfl
  rw [heq]
  exact degTI_unitWeight_zero_neg_one X.swap (Cell.swap a)

end OrderedFaces

end CrossBicomplex

end Papers.arxiv_2305_05860

end
