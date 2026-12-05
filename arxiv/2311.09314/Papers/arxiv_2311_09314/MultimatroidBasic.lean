module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multimatroids and Real Multimatroids

Basic definitions for `π`-colored finite sets, `ℝ`-multimatroids, Bouchet multimatroids,
polymatroid rank functions, and standard small witnesses used by `Papers.arxiv_2311_09314`.
-/

@[expose] public section

namespace Multimatroid

section ColoredSets
variable {E ι : Type*}

/-- A finite subset `S ⊆ E` is `π`-colored if `π` is injective on `S`. -/
def IsColored (π : E → ι) (S : Finset E) : Prop :=
  Set.InjOn π (S : Set E)

theorem isColored_iff_forall {π : E → ι} {S : Finset E} :
    IsColored π S ↔ ∀ x ∈ S, ∀ y ∈ S, π x = π y → x = y := Iff.rfl

@[simp] theorem isColored_empty (π : E → ι) : IsColored π ∅ := by
  intro x hx; simp at hx

@[simp] theorem isColored_singleton (π : E → ι) (e : E) : IsColored π {e} := by
  intro _ hx _ hy _; simp_all

theorem isColored_of_injective {π : E → ι} (hπ : Function.Injective π) (S : Finset E) :
    IsColored π S :=
  fun _ _ _ _ h ↦ hπ h

theorem IsColored.subset {π : E → ι} {S T : Finset E} (hT : IsColored π T) (hST : S ⊆ T) :
    IsColored π S :=
  fun _ hx _ hy hxy ↦ hT (hST hx) (hST hy) hxy

theorem isColored_insert_iff [DecidableEq E] {π : E → ι} {e : E} {S : Finset E} :
    IsColored π (insert e S) ↔ IsColored π S ∧ ∀ x ∈ S, π x = π e → x = e := by
  constructor
  · intro h
    exact ⟨h.subset (Finset.subset_insert e S),
      fun x hx hpx ↦ h (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self e S) hpx⟩
  · rintro ⟨hS, he⟩ x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (he y hy hxy.symm).symm
    · exact he x hx hxy
    · exact hS hx hy hxy

theorem IsColored.insert_iff [DecidableEq E] {π : E → ι} {e : E} {S : Finset E}
    (hS : IsColored π S) :
    IsColored π (insert e S) ↔ ∀ x ∈ S, π x = π e → x = e := by
  rw [isColored_insert_iff, and_iff_right hS]

theorem IsColored.insert_iff_of_notMem [DecidableEq E] {π : E → ι} {e : E} {S : Finset E}
    (hS : IsColored π S) (he : e ∉ S) :
    IsColored π (insert e S) ↔ ∀ x ∈ S, π x ≠ π e := by
  rw [hS.insert_iff]
  exact ⟨fun h x hx hpx ↦ he (h x hx hpx ▸ hx), fun h x hx hpx ↦ absurd hpx (h x hx)⟩

theorem IsColored.card_le [Fintype ι] {π : E → ι} {S : Finset E} (hS : IsColored π S) :
    S.card ≤ Fintype.card ι := by
  classical
  rw [← Finset.card_image_of_injOn hS]
  exact Finset.card_le_univ _

instance instDecidablePredIsColored [DecidableEq E] [DecidableEq ι] (π : E → ι) :
    DecidablePred (IsColored π) := fun S ↦
  decidable_of_iff (∀ x ∈ S, ∀ y ∈ S, π x = π y → x = y) isColored_iff_forall.symm

/-- A finite subset `S ⊆ E` is maximally `π`-colored if `π` maps `S` bijectively onto `ι`. -/
def IsMaxColored (π : E → ι) (S : Finset E) : Prop :=
  IsColored π S ∧ ∀ i : ι, ∃ e ∈ S, π e = i

theorem IsMaxColored.isColored {π : E → ι} {S : Finset E} (h : IsMaxColored π S) :
    IsColored π S := h.1

theorem IsMaxColored.surjOn {π : E → ι} {S : Finset E} (h : IsMaxColored π S) :
    Set.SurjOn π (S : Set E) Set.univ := fun i _ ↦ by
  obtain ⟨e, heS, hpe⟩ := h.2 i
  exact ⟨e, heS, hpe⟩

theorem IsMaxColored.exists_unique_mem {π : E → ι} {S : Finset E} (h : IsMaxColored π S) (i : ι) :
    ∃! e : E, e ∈ S ∧ π e = i := by
  obtain ⟨e, heS, hpe⟩ := h.2 i
  exact ⟨e, ⟨heS, hpe⟩, fun x ⟨hxS, hpx⟩ ↦ h.1 hxS heS (hpx.trans hpe.symm)⟩

theorem IsMaxColored.card_eq [Fintype ι] {π : E → ι} {S : Finset E} (h : IsMaxColored π S) :
    S.card = Fintype.card ι := by
  classical
  rw [← Finset.card_image_of_injOn h.1]
  have himg : S.image π = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact h.2 i
  rw [himg, Finset.card_univ]

theorem isMaxColored_iff_isColored_and_card_eq [Fintype ι] {π : E → ι} {S : Finset E} :
    IsMaxColored π S ↔ IsColored π S ∧ S.card = Fintype.card ι := by
  classical
  refine ⟨fun h ↦ ⟨h.1, h.card_eq⟩, fun ⟨hcol, hcard⟩ ↦ ⟨hcol, fun i ↦ ?_⟩⟩
  have himg : S.image π = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hcol, hcard])
  exact Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ i)

instance instDecidablePredIsMaxColored [DecidableEq E] [Fintype ι] [DecidableEq ι] (π : E → ι) :
    DecidablePred (IsMaxColored π) := fun S ↦
  decidable_of_iff (IsColored π S ∧ S.card = Fintype.card ι)
    isMaxColored_iff_isColored_and_card_eq.symm

/-- The poset of `π`-colored finite subsets of `E`. -/
@[ext] structure ColoredFinset (π : E → ι) where
  val : Finset E
  isColored : IsColored π val

instance instPartialOrderColoredFinset (π : E → ι) : PartialOrder (ColoredFinset π) where
  le S T := S.1 ⊆ T.1
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := ColoredFinset.ext (Finset.Subset.antisymm h₁ h₂)

theorem ColoredFinset.le_iff {π : E → ι} {S T : ColoredFinset π} : S ≤ T ↔ S.1 ⊆ T.1 := Iff.rfl

instance instDecidableEqColoredFinset [DecidableEq E] (π : E → ι) :
    DecidableEq (ColoredFinset π) := fun S T ↦
  decidable_of_iff (S.1 = T.1) ColoredFinset.ext_iff.symm

noncomputable instance instFintypeColoredFinset [Fintype E] (π : E → ι) :
    Fintype (ColoredFinset π) := by
  classical
  exact Fintype.ofEquiv {S : Finset E // IsColored π S}
    { toFun := fun S ↦ ⟨S.1, S.2⟩
      invFun := fun S ↦ ⟨S.1, S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instOrderBotColoredFinset (π : E → ι) : OrderBot (ColoredFinset π) where
  bot := ⟨∅, isColored_empty π⟩
  bot_le _ := Finset.empty_subset _

@[simp] theorem ColoredFinset.coe_bot (π : E → ι) : (⊥ : ColoredFinset π).1 = ∅ := rfl

instance instSemilatticeInfColoredFinset [DecidableEq E] (π : E → ι) :
    SemilatticeInf (ColoredFinset π) where
  inf S T := ⟨S.1 ∩ T.1, S.isColored.subset Finset.inter_subset_left⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Finset.subset_inter h₁ h₂

@[simp] theorem ColoredFinset.coe_inf [DecidableEq E] {π : E → ι} (S T : ColoredFinset π) :
    (S ⊓ T).1 = S.1 ∩ T.1 := rfl

/-- The singleton `{e}` as a `ColoredFinset π`. -/
def ColoredFinset.singleton (π : E → ι) (e : E) : ColoredFinset π :=
  ⟨{e}, isColored_singleton π e⟩

@[simp] theorem ColoredFinset.coe_singleton (π : E → ι) (e : E) :
    (ColoredFinset.singleton π e).1 = {e} := rfl

@[simp] theorem ColoredFinset.singleton_le_iff {π : E → ι} {e : E} {T : ColoredFinset π} :
    ColoredFinset.singleton π e ≤ T ↔ e ∈ T.1 :=
  Finset.singleton_subset_iff

/-- Lift a subset of `↥T.1` to a `ColoredFinset π`. -/
def ColoredFinset.ofSubtype {π : E → ι} (T : ColoredFinset π) (B : Finset ↥T.1) :
    ColoredFinset π :=
  ⟨B.map (.subtype _), T.isColored.subset fun _ hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.2⟩

@[simp] theorem ColoredFinset.coe_ofSubtype {π : E → ι} (T : ColoredFinset π) (B : Finset ↥T.1) :
    (ColoredFinset.ofSubtype T B).1 = B.map (.subtype _) := rfl

@[simp] theorem ColoredFinset.card_ofSubtype {π : E → ι} (T : ColoredFinset π) (B : Finset ↥T.1) :
    (ColoredFinset.ofSubtype T B).1.card = B.card :=
  Finset.card_map _

theorem ColoredFinset.ofSubtype_le {π : E → ι} (T : ColoredFinset π) (B : Finset ↥T.1) :
    ColoredFinset.ofSubtype T B ≤ T := fun _ hx ↦ by
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
  exact u.2

theorem ColoredFinset.ofSubtype_mono {π : E → ι} (T : ColoredFinset π) {A B : Finset ↥T.1}
    (hAB : A ⊆ B) : ColoredFinset.ofSubtype T A ≤ ColoredFinset.ofSubtype T B :=
  Finset.map_subset_map.mpr hAB

@[simp] theorem ColoredFinset.ofSubtype_empty {π : E → ι} (T : ColoredFinset π) :
    ColoredFinset.ofSubtype T ∅ = ⊥ :=
  ColoredFinset.ext (by simp)

/-- Every `π`-colored finite set extends to a maximally `π`-colored set when `π` is surjective. -/
theorem ColoredFinset.exists_le_isMaxColored [Finite ι] {π : E → ι} (A : ColoredFinset π)
    (hπ : Function.Surjective π) :
    ∃ B : ColoredFinset π, A ≤ B ∧ IsMaxColored π B.1 := by
  classical
  let _ := Fintype.ofFinite ι
  let missing : Finset ι := Finset.univ \ A.1.image π
  let choose : ι → E := fun i ↦ (hπ i).choose
  have hchoose : ∀ i : ι, π (choose i) = i := fun i ↦ (hπ i).choose_spec
  let Bval : Finset E := A.1 ∪ missing.image choose
  have hcol : IsColored π Bval := by
    intro x hx y hy hxy
    simp only [Bval, Finset.mem_coe, Finset.mem_union, Finset.mem_image, missing,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hx hy
    rcases hx with hxA | ⟨i, hi, rfl⟩ <;> rcases hy with hyA | ⟨j, hj, rfl⟩
    · exact A.isColored hxA hyA hxy
    · exfalso; exact hj ⟨x, hxA, hxy.trans (hchoose j)⟩
    · exfalso; exact hi ⟨y, hyA, hxy.symm.trans (hchoose i)⟩
    · rw [hchoose i, hchoose j] at hxy; subst hxy; rfl
  refine ⟨⟨Bval, hcol⟩, Finset.subset_union_left, hcol, fun i ↦ ?_⟩
  by_cases hi : i ∈ A.1.image π
  · obtain ⟨e, heA, hpe⟩ := Finset.mem_image.mp hi
    exact ⟨e, Finset.mem_union_left _ heA, hpe⟩
  · exact ⟨choose i, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩), hchoose i⟩

end ColoredSets

/-! ### Polymatroids, Real Multimatroids, and Bouchet Multimatroids -/

section MultimatroidDefs

/-- Restriction of a rank function `rk` to subsets of a fixed `π`-colored set `T`. -/
def restrictRank {E ι : Type*} {π : E → ι} (rk : ColoredFinset π → ℝ)
    (T : ColoredFinset π) (B : Finset ↥T.1) : ℝ :=
  rk (ColoredFinset.ofSubtype T B)

theorem restrictRank_apply {E ι : Type*} {π : E → ι} (rk : ColoredFinset π → ℝ)
    (T : ColoredFinset π) (B : Finset ↥T.1) :
    restrictRank rk T B = rk (ColoredFinset.ofSubtype T B) := rfl

/-- A polymatroid rank function `f : Finset α → ℝ`: normalized (`f ∅ = 0`), monotone, and
submodular. -/
structure IsPolymatroidFn {α : Type*} [DecidableEq α] (f : Finset α → ℝ) : Prop where
  map_empty : f ∅ = 0
  monotone : Monotone f
  submodular : TauCeti.IsSubmodular f

theorem isPolymatroidFn_iff {α : Type*} [DecidableEq α] {f : Finset α → ℝ} :
    IsPolymatroidFn f ↔ f ∅ = 0 ∧ Monotone f ∧ TauCeti.IsSubmodular f :=
  ⟨fun h ↦ ⟨h.map_empty, h.monotone, h.submodular⟩, fun ⟨h0, hm, hs⟩ ↦ ⟨h0, hm, hs⟩⟩

/-- An `ℝ`-multimatroid rank function on `(E, π)`. -/
structure IsRealMultimatroid {E ι : Type*} [DecidableEq E] (π : E → ι)
    (rk : ColoredFinset π → ℝ) : Prop where
  map_bot : rk ⊥ = 0
  mono : Monotone rk
  submodular : ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
    rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T

theorem isRealMultimatroid_iff {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℝ} :
    IsRealMultimatroid π rk ↔
      rk ⊥ = 0 ∧ Monotone rk ∧
        ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
          rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T :=
  ⟨fun h ↦ ⟨h.map_bot, h.mono, h.submodular⟩, fun ⟨h0, hm, hs⟩ ↦ ⟨h0, hm, hs⟩⟩

/-- Restricting an `ℝ`-multimatroid `rk` to any colored set `T` yields a polymatroid function. -/
theorem IsRealMultimatroid.isPolymatroidFn_restrict {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) (T : ColoredFinset π) :
    IsPolymatroidFn (restrictRank rk T) := by
  refine ⟨by rw [restrictRank_apply, ColoredFinset.ofSubtype_empty, hrk.map_bot],
    fun A B hAB ↦ hrk.mono (ColoredFinset.ofSubtype_mono T hAB), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro A B
  change rk (ColoredFinset.ofSubtype T (A ∪ B)) + rk (ColoredFinset.ofSubtype T (A ∩ B)) ≤
    rk (ColoredFinset.ofSubtype T A) + rk (ColoredFinset.ofSubtype T B)
  have hunion : (ColoredFinset.ofSubtype T A).1 ∪ (ColoredFinset.ofSubtype T B).1 =
      (ColoredFinset.ofSubtype T (A ∪ B)).1 := by
    simp [Finset.map_union]
  have hinter : ColoredFinset.ofSubtype T A ⊓ ColoredFinset.ofSubtype T B =
      ColoredFinset.ofSubtype T (A ∩ B) := by
    ext e; simp [Finset.map_inter]
  have hcol : IsColored π ((ColoredFinset.ofSubtype T A).1 ∪ (ColoredFinset.ofSubtype T B).1) :=
    hunion.symm ▸ (ColoredFinset.ofSubtype T (A ∪ B)).isColored
  have hsub := hrk.submodular (ColoredFinset.ofSubtype T A) (ColoredFinset.ofSubtype T B) hcol
  have heq : (⟨(ColoredFinset.ofSubtype T A).1 ∪ (ColoredFinset.ofSubtype T B).1, hcol⟩ :
      ColoredFinset π) = ColoredFinset.ofSubtype T (A ∪ B) := ColoredFinset.ext hunion
  rwa [heq, hinter] at hsub

/-- Local submodularity (diminishing returns for pairs of elements) implies global submodularity
on colored unions, hence `IsRealMultimatroid`. -/
theorem isRealMultimatroid_of_local_submodular {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℝ} (hbot : rk ⊥ = 0) (hmono : Monotone rk)
    (hloc : ∀ (I : ColoredFinset π) (x y : E), x ∉ I.1 → y ∉ I.1 → x ≠ y →
      ∀ (hx : IsColored π (insert x I.1)) (hy : IsColored π (insert y I.1))
        (hxy_col : IsColored π (insert x (insert y I.1))),
        rk ⟨insert x (insert y I.1), hxy_col⟩ + rk I ≤
          rk ⟨insert x I.1, hx⟩ + rk ⟨insert y I.1, hy⟩) :
    IsRealMultimatroid π rk := by
  have hdim : ∀ (n : ℕ) (I A : ColoredFinset π) (x : E),
      I ≤ A → (A.1 \ I.1).card = n → x ∉ A.1 →
      ∀ (hxA : IsColored π (insert x A.1)) (hxI : IsColored π (insert x I.1)),
        rk ⟨insert x A.1, hxA⟩ + rk I ≤ rk A + rk ⟨insert x I.1, hxI⟩ := by
    intro n
    induction n with
    | zero =>
      intro I A x hIA hcard _ hxA hxI
      have hAI : A = I := ColoredFinset.ext (Finset.eq_of_subset_of_card_le hIA (by
        have := Finset.card_sdiff_of_subset hIA; omega)).symm
      subst hAI
      have : (⟨insert x A.1, hxA⟩ : ColoredFinset π) = ⟨insert x A.1, hxI⟩ := rfl
      rw [this, add_comm]
    | succ n ih =>
      intro I A x hIA hcard hxA_not hxA hxI
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (A.1 \ I.1).card)
      obtain ⟨hyA, hyI⟩ := Finset.mem_sdiff.mp hy
      let A' : ColoredFinset π := ⟨A.1.erase y, A.isColored.subset (Finset.erase_subset y A.1)⟩
      have hIA' : I ≤ A' := fun z hz ↦ Finset.mem_erase.mpr ⟨fun hzy ↦ hyI (hzy ▸ hz), hIA hz⟩
      have hA'ins : insert y A'.1 = A.1 := Finset.insert_erase hyA
      have hxy : x ≠ y := fun h ↦ hxA_not (h ▸ hyA)
      have hxA'_not : x ∉ A'.1 := fun h ↦ hxA_not (Finset.mem_of_mem_erase h)
      have hyA'_not : y ∉ A'.1 := Finset.notMem_erase y A.1
      have hcol_xA' : IsColored π (insert x A'.1) :=
        hxA.subset (Finset.insert_subset_insert x (Finset.erase_subset y A.1))
      have hcol_yA' : IsColored π (insert y A'.1) := hA'ins.symm ▸ A.isColored
      have hcol_xyA' : IsColored π (insert x (insert y A'.1)) := hA'ins.symm ▸ hxA
      have hstep := hloc A' x y hxA'_not hyA'_not hxy hcol_xA' hcol_yA' hcol_xyA'
      have heq1 : (⟨insert x (insert y A'.1), hcol_xyA'⟩ : ColoredFinset π) = ⟨insert x A.1, hxA⟩ :=
        ColoredFinset.ext (by simp [hA'ins])
      have heq2 : (⟨insert y A'.1, hcol_yA'⟩ : ColoredFinset π) = A := ColoredFinset.ext hA'ins
      rw [heq1, heq2] at hstep
      have hcard' : (A'.1 \ I.1).card = n := by
        have hsub : A'.1 \ I.1 = (A.1 \ I.1).erase y := by
          ext z; simp only [A', Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hsub, Finset.card_erase_of_mem hy, hcard]; rfl
      have hih := ih I A' x hIA' hcard' hxA'_not hcol_xA' hxI
      linarith
  refine ⟨hbot, hmono, fun S T hST ↦ ?_⟩
  suffices h : ∀ (n : ℕ) (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
      (S.1 \ T.1).card = n → rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T from
    h (S.1 \ T.1).card S T hST rfl
  intro n
  induction n with
  | zero =>
    intro S T hST hcard
    have hsub : S.1 ⊆ T.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hu : (⟨S.1 ∪ T.1, hST⟩ : ColoredFinset π) = T :=
      ColoredFinset.ext (Finset.union_eq_right.mpr hsub)
    have hi : S ⊓ T = S := ColoredFinset.ext (Finset.inter_eq_left.mpr hsub)
    rw [hu, hi, add_comm]
  | succ n ih =>
    intro S T hST hcard
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S.1 \ T.1).card)
    obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
    let S' : ColoredFinset π := ⟨S.1.erase x, S.isColored.subset (Finset.erase_subset x S.1)⟩
    have hS'T_col : IsColored π (S'.1 ∪ T.1) :=
      hST.subset (Finset.union_subset_union_left (Finset.erase_subset x S.1))
    let A : ColoredFinset π := ⟨S'.1 ∪ T.1, hS'T_col⟩
    have hxA_not : x ∉ A.1 := by
      simp only [A, S', Finset.mem_union, Finset.mem_erase, not_or]
      exact ⟨fun h ↦ h.1 rfl, hxT⟩
    have hAins : insert x A.1 = S.1 ∪ T.1 := by
      ext z; simp only [A, S', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxS]
      · simp [hzx]
    have hS'ins : insert x S'.1 = S.1 := Finset.insert_erase hxS
    have hS'inf : S' ⊓ T = S ⊓ T := by
      ext z; simp only [ColoredFinset.coe_inf, S', Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hzS⟩, hzT⟩ ↦ ⟨hzS, hzT⟩,
        fun ⟨hzS, hzT⟩ ↦ ⟨⟨fun h ↦ hxT (h ▸ hzT), hzS⟩, hzT⟩⟩
    have hcard' : (S'.1 \ T.1).card = n := by
      have hsub : S'.1 \ T.1 = (S.1 \ T.1).erase x := by
        ext z; simp only [S', Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [hsub, Finset.card_erase_of_mem hx, hcard]; rfl
    have hih := ih S' T hS'T_col hcard'
    have hcol_xA : IsColored π (insert x A.1) := hAins.symm ▸ hST
    have hcol_xS' : IsColored π (insert x S'.1) := hS'ins.symm ▸ S.isColored
    have hd := hdim (A.1 \ S'.1).card S' A x Finset.subset_union_left rfl hxA_not hcol_xA hcol_xS'
    have heqA : (⟨insert x A.1, hcol_xA⟩ : ColoredFinset π) = ⟨S.1 ∪ T.1, hST⟩ :=
      ColoredFinset.ext hAins
    have heqS : (⟨insert x S'.1, hcol_xS'⟩ : ColoredFinset π) = S := ColoredFinset.ext hS'ins
    rw [heqA, heqS] at hd
    rw [hS'inf] at hih
    linarith

/-- A Bouchet multimatroid rank function `rk : ColoredFinset π → ℕ`. -/
structure IsMultimatroid {E ι : Type*} [DecidableEq E] (π : E → ι)
    (rk : ColoredFinset π → ℕ) : Prop where
  map_bot : rk ⊥ = 0
  mono_insert : ∀ (S : ColoredFinset π) (e : E) (h : IsColored π (insert e S.1)),
    rk S ≤ rk ⟨insert e S.1, h⟩
  insert_le : ∀ (S : ColoredFinset π) (e : E) (h : IsColored π (insert e S.1)),
    rk ⟨insert e S.1, h⟩ ≤ rk S + 1
  submodular : ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
    rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T
  skew : ∀ (S : ColoredFinset π) (x y : E)
    (hx : IsColored π (insert x S.1)) (hy : IsColored π (insert y S.1)),
    π x = π y → x ≠ y →
    2 * rk S + 1 ≤ rk ⟨insert x S.1, hx⟩ + rk ⟨insert y S.1, hy⟩

theorem IsMultimatroid.card_le {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) (S : ColoredFinset π) :
    rk S ≤ S.1.card := by
  suffices h : ∀ (n : ℕ) (S : ColoredFinset π), S.1.card = n → rk S ≤ n from h S.1.card S rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    have : S = ⊥ := ColoredFinset.ext (Finset.card_eq_zero.mp hS)
    rw [this, hM.map_bot]
  | succ n ih =>
    intro S hS
    obtain ⟨e, heS⟩ := Finset.card_pos.mp (by omega : 0 < S.1.card)
    let S' : ColoredFinset π := ⟨S.1.erase e, S.isColored.subset (Finset.erase_subset e S.1)⟩
    have hins : insert e S'.1 = S.1 := Finset.insert_erase heS
    have hcol : IsColored π (insert e S'.1) := hins.symm ▸ S.isColored
    have heq : (⟨insert e S'.1, hcol⟩ : ColoredFinset π) = S := ColoredFinset.ext hins
    have hle := heq ▸ hM.insert_le S' e hcol
    have hih := ih S' (by simp [S', Finset.card_erase_of_mem heS, hS])
    omega

theorem IsMultimatroid.mono {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) : Monotone rk := by
  intro S T hST
  suffices h : ∀ (d : ℕ) (S T : ColoredFinset π), S ≤ T → (T.1 \ S.1).card = d → rk S ≤ rk T from
    h (T.1 \ S.1).card S T hST rfl
  intro d
  induction d with
  | zero =>
    intro S T hST hd
    have hEq : S = T := ColoredFinset.ext (Finset.Subset.antisymm hST
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)))
    rw [hEq]
  | succ d ih =>
    intro S T hST hd
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (T.1 \ S.1).card)
    obtain ⟨heT, heS⟩ := Finset.mem_sdiff.mp he
    have hcol : IsColored π (insert e S.1) := T.isColored.subset (Finset.insert_subset heT hST)
    let S' : ColoredFinset π := ⟨insert e S.1, hcol⟩
    have hS'T : S' ≤ T := Finset.insert_subset heT hST
    have hd' : (T.1 \ S'.1).card = d := by
      have hsub : T.1 \ S'.1 = (T.1 \ S.1).erase e := by
        ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsub, Finset.card_erase_of_mem he, hd]; rfl
    exact (hM.mono_insert S e hcol).trans (ih S' T hS'T hd')

theorem IsMultimatroid.isRealMultimatroid {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) :
    IsRealMultimatroid π (fun S ↦ (rk S : ℝ)) :=
  ⟨by simp [hM.map_bot], fun _ _ hST ↦ Nat.cast_le.mpr (hM.mono hST),
    fun S T hST ↦ by exact_mod_cast hM.submodular S T hST⟩

end MultimatroidDefs

/-! ### Standard Multimatroid Witnesses -/

section Witnesses

/-- The Boolean multimatroid rank function `S ↦ |S|`. -/
def booleanRank {E ι : Type*} (π : E → ι) (S : ColoredFinset π) : ℕ := S.1.card

theorem booleanRank_apply {E ι : Type*} (π : E → ι) (S : ColoredFinset π) :
    booleanRank π S = S.1.card := rfl

@[simp] theorem booleanRank_bot {E ι : Type*} (π : E → ι) : booleanRank π ⊥ = 0 := rfl

/-- The crossing rank function on `Prod.snd : Bool × Fin 2 → Fin 2`: rank `0` on `∅`, `1` on
singletons and mixed-boolean pairs, and `2` on same-boolean pairs. -/
def crossingRank (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℕ :=
  if S.1 = ∅ then 0
  else if S.1.card = 1 then 1
  else if (S.1.image Prod.fst).card = 1 then 2 else 1

theorem crossingRank_apply (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    crossingRank S =
      if S.1 = ∅ then 0
      else if S.1.card = 1 then 1
      else if (S.1.image Prod.fst).card = 1 then 2 else 1 := rfl

@[simp] theorem crossingRank_bot : crossingRank ⊥ = 0 := rfl

@[simp] theorem crossingRank_pair (b₀ b₁ : Bool)
    (h : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {(b₀, (0 : Fin 2)), (b₁, (1 : Fin 2))}) :
    crossingRank ⟨{(b₀, 0), (b₁, 1)}, h⟩ = if b₀ = b₁ then 2 else 1 := by
  rw [crossingRank_apply]; dsimp only
  cases b₀ <;> cases b₁ <;> simp

theorem isMultimatroid_crossingRank :
    IsMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) crossingRank := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro S e h
    revert h; obtain ⟨s, hs⟩ := S
    by_cases h0 : s = ∅
    · subst h0; intro h; simp [crossingRank_apply]
    · by_cases h1 : s.card = 1
      · intro h
        have hne : insert e s ≠ ∅ := Finset.insert_ne_empty e s
        simp only [crossingRank_apply, h0, h1, ↓reduceIte, hne]
        split_ifs <;> omega
      · intro h
        have hle2 : (insert e s).card ≤ 2 := by simpa using h.card_le
        have hs2 : s.card = 2 := by
          have := Finset.card_le_card (Finset.subset_insert e s)
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        have heS : e ∈ s := by
          by_contra he
          have := Finset.card_insert_of_notMem he
          omega
        have hins : insert e s = s := Finset.insert_eq_of_mem heS
        have heq : (⟨insert e s, h⟩ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = ⟨s, hs⟩ :=
          ColoredFinset.ext hins
        rw [heq]
  · intro S e h
    revert h; obtain ⟨s, hs⟩ := S
    by_cases h0 : s = ∅
    · subst h0; intro h; simp [crossingRank_apply]
    · intro h
      have hge1 : 1 ≤ crossingRank ⟨s, hs⟩ := by
        simp only [crossingRank_apply, h0, ↓reduceIte]; split_ifs <;> omega
      have hle2 : crossingRank ⟨insert e s, h⟩ ≤ 2 := by
        simp only [crossingRank_apply]; split_ifs <;> omega
      dsimp only; omega
  · intro S T hST
    by_cases hS0 : S.1 = ∅
    · have hS : S = ⊥ := ColoredFinset.ext hS0; subst hS
      have hu : (⟨(⊥ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)).1 ∪ T.1, hST⟩ :
          ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = T :=
        ColoredFinset.ext (Finset.empty_union _)
      rw [hu, bot_inf_eq, crossingRank_bot]; omega
    · by_cases hT0 : T.1 = ∅
      · have hT : T = ⊥ := ColoredFinset.ext hT0; subst hT
        have hu : (⟨S.1 ∪ (⊥ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)).1, hST⟩ :
            ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = S :=
          ColoredFinset.ext (Finset.union_empty _)
        rw [hu, inf_bot_eq, crossingRank_bot]
      · by_cases hSTsub : S.1 ⊆ T.1
        · have hu : (⟨S.1 ∪ T.1, hST⟩ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = T :=
            ColoredFinset.ext (Finset.union_eq_right.mpr hSTsub)
          have hi : S ⊓ T = S := ColoredFinset.ext (Finset.inter_eq_left.mpr hSTsub)
          rw [hu, hi]; omega
        · by_cases hTSsub : T.1 ⊆ S.1
          · have hu : (⟨S.1 ∪ T.1, hST⟩ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = S :=
              ColoredFinset.ext (Finset.union_eq_left.mpr hTSsub)
            have hi : S ⊓ T = T := ColoredFinset.ext (Finset.inter_eq_right.mpr hTSsub)
            rw [hu, hi]
          · have hule2 : (S.1 ∪ T.1).card ≤ 2 := by simpa using hST.card_le
            have hSc : S.1.card = 1 := by
              have hlt : S.1.card < (S.1 ∪ T.1).card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
                  fun h ↦ hTSsub (h ▸ Finset.subset_union_right)⟩)
              have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
              omega
            have hTc : T.1.card = 1 := by
              have hlt : T.1.card < (S.1 ∪ T.1).card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
                  fun h ↦ hSTsub (h ▸ Finset.subset_union_left)⟩)
              have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
              omega
            have hinf0 : S ⊓ T = ⊥ := by
              have hle := Finset.card_union_add_card_inter S.1 T.1
              have hu2 : (S.1 ∪ T.1).card = 2 := by
                have hlt : S.1.card < (S.1 ∪ T.1).card := Finset.card_lt_card
                  (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
                    fun h ↦ hTSsub (h ▸ Finset.subset_union_right)⟩)
                omega
              exact ColoredFinset.ext (Finset.card_eq_zero.mp (by
                change (S.1 ∩ T.1).card = 0; omega))
            have hrS : crossingRank S = 1 := by simp [crossingRank_apply, hS0, hSc]
            have hrT : crossingRank T = 1 := by simp [crossingRank_apply, hT0, hTc]
            have hru : crossingRank ⟨S.1 ∪ T.1, hST⟩ ≤ 2 := by
              simp only [crossingRank_apply]; split_ifs <;> omega
            rw [hinf0, crossingRank_bot, hrS, hrT]; omega
  · intro S x y hx hy hpxy hxy
    rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩
    dsimp only at hpxy; subst hpxy
    have hbxne : bx ≠ by_ := fun h ↦ hxy (by rw [h])
    by_cases hS0 : S.1 = ∅
    · have hS : S = ⊥ := ColoredFinset.ext hS0; subst hS
      have h1 : crossingRank ⟨{(bx, ix)}, hx⟩ = 1 := by simp [crossingRank_apply]
      have h2 : crossingRank ⟨{(by_, ix)}, hy⟩ = 1 := by simp [crossingRank_apply]
      change 2 * crossingRank ⊥ + 1 ≤ crossingRank ⟨{(bx, ix)}, hx⟩ +
        crossingRank ⟨{(by_, ix)}, hy⟩
      rw [crossingRank_bot, h1, h2]; omega
    · have hSc1 : S.1.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
        have hle2 : S.1.card ≤ 2 := by simpa using S.isColored.card_le
        by_contra hne1
        have hS2 : S.1.card = 2 := by omega
        have hmax := isMaxColored_iff_isColored_and_card_eq.mpr ⟨S.isColored, by simpa using hS2⟩
        obtain ⟨e, heS, hpe⟩ := hmax.2 ix
        have hex : e = (bx, ix) :=
          hx (Finset.mem_insert_of_mem heS) (Finset.mem_insert_self _ _) hpe
        have hey : e = (by_, ix) :=
          hy (Finset.mem_insert_of_mem heS) (Finset.mem_insert_self _ _) hpe
        exact hxy (hex.symm.trans hey)
      obtain ⟨⟨bs, is_⟩, hSeq⟩ := Finset.card_eq_one.mp hSc1
      have hisne : is_ ≠ ix := by
        intro h; subst h
        have hex : (bs, is_) = (bx, is_) :=
          hx (Finset.mem_insert_of_mem (hSeq.symm ▸ Finset.mem_singleton_self _))
            (Finset.mem_insert_self _ _) rfl
        have hey : (bs, is_) = (by_, is_) :=
          hy (Finset.mem_insert_of_mem (hSeq.symm ▸ Finset.mem_singleton_self _))
            (Finset.mem_insert_self _ _) rfl
        exact hxy (hex.symm.trans hey)
      have hrS : crossingRank S = 1 := by simp [crossingRank_apply, hSeq]
      rw [hrS]
      have hval : ∀ (b : Bool) (hb : IsColored (Prod.snd : Bool × Fin 2 → Fin 2)
          (insert (b, ix) S.1)),
          crossingRank ⟨insert (b, ix) S.1, hb⟩ = if b = bs then 2 else 1 := by
        intro b hb
        have hins : insert (b, ix) S.1 = {(b, ix), (bs, is_)} := by rw [hSeq]
        simp only [crossingRank_apply, hins]
        fin_cases ix <;> fin_cases is_ <;> cases b <;> cases bs <;>
          first | exact absurd rfl hisne | simp
      rw [hval bx hx, hval by_ hy]
      cases bx <;> cases by_ <;> cases bs <;> simp_all

theorem isRealMultimatroid_crossingRank :
    IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) (fun S ↦ (crossingRank S : ℝ)) :=
  isMultimatroid_crossingRank.isRealMultimatroid

/-- The cubical `ℝ`-multimatroid on `Prod.snd : Bool × Fin 2 → Fin 2` with rank `5` on color `0`,
`4` on color `1`, and `6` on colored pairs (Example `ex:IPC2` / `ex:cubicalDM`). -/
def cubicalFiveFourSix (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℝ :=
  (∑ i ∈ S.1.image Prod.snd, if i = 0 then (5 : ℝ) else 4) - if S.1.card = 2 then 3 else 0

theorem cubicalFiveFourSix_apply (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    cubicalFiveFourSix S =
      (∑ i ∈ S.1.image Prod.snd, if i = 0 then (5 : ℝ) else 4) -
        if S.1.card = 2 then 3 else 0 := rfl

theorem isRealMultimatroid_cubicalFiveFourSix :
    IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) cubicalFiveFourSix := by
  have hval : ∀ S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2),
      cubicalFiveFourSix S =
        if S.1.card = 0 then 0
        else if S.1.card = 2 then 6
        else if (0 : Fin 2) ∈ S.1.image Prod.snd then 5 else 4 := by
    intro S
    have hle : S.1.card ≤ 2 := by simpa using S.isColored.card_le
    rcases (by omega : S.1.card = 0 ∨ S.1.card = 1 ∨ S.1.card = 2) with h0 | h1 | h2
    · have he : S.1 = ∅ := Finset.card_eq_zero.mp h0
      simp [cubicalFiveFourSix_apply, he]
    · obtain ⟨⟨_, i⟩, hi⟩ := Finset.card_eq_one.mp h1
      fin_cases i <;> simp [cubicalFiveFourSix_apply, hi]
    · have himg : S.1.image Prod.snd = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn S.isColored, h2]; decide)
      simp only [cubicalFiveFourSix_apply, himg, h2, ↓reduceIte, OfNat.ofNat_ne_zero]
      norm_num [Fin.sum_univ_two]
  refine ⟨by simp [cubicalFiveFourSix_apply], ?_, ?_⟩
  · intro S T hST
    rw [hval S, hval T]
    have hle := Finset.card_le_card hST
    have hT2 : T.1.card ≤ 2 := by simpa using T.isColored.card_le
    by_cases hEq : S.1.card = T.1.card
    · have : S = T := ColoredFinset.ext (Finset.eq_of_subset_of_card_le hST hEq.ge)
      subst this; exact le_rfl
    · split_ifs <;> norm_num <;> omega
  · intro S T hST
    by_cases hSTsub : S.1 ⊆ T.1
    · have hu : (⟨S.1 ∪ T.1, hST⟩ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = T :=
        ColoredFinset.ext (Finset.union_eq_right.mpr hSTsub)
      have hi : S ⊓ T = S := ColoredFinset.ext (Finset.inter_eq_left.mpr hSTsub)
      rw [hu, hi, add_comm]
    · by_cases hTSsub : T.1 ⊆ S.1
      · have hu : (⟨S.1 ∪ T.1, hST⟩ : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) = S :=
          ColoredFinset.ext (Finset.union_eq_left.mpr hTSsub)
        have hi : S ⊓ T = T := ColoredFinset.ext (Finset.inter_eq_right.mpr hTSsub)
        rw [hu, hi]
      · have hule2 : (S.1 ∪ T.1).card ≤ 2 := by simpa using hST.card_le
        have hSpos : 0 < S.1.card := Finset.card_pos.mpr (by
          by_contra h; exact hSTsub (Finset.not_nonempty_iff_eq_empty.mp h ▸ Finset.empty_subset _))
        have hTpos : 0 < T.1.card := Finset.card_pos.mpr (by
          by_contra h; exact hTSsub (Finset.not_nonempty_iff_eq_empty.mp h ▸ Finset.empty_subset _))
        have hSlt : S.1.card < (S.1 ∪ T.1).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
            fun h ↦ hTSsub (h ▸ Finset.subset_union_right)⟩)
        have hTlt : T.1.card < (S.1 ∪ T.1).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,
            fun h ↦ hSTsub (h ▸ Finset.subset_union_left)⟩)
        have hSc : S.1.card = 1 := by omega
        have hTc : T.1.card = 1 := by omega
        have huc : (S.1 ∪ T.1).card = 2 := by omega
        have hic : (S ⊓ T).1.card = 0 := by
          have := Finset.card_union_add_card_inter S.1 T.1
          change (S.1 ∩ T.1).card = 0; omega
        rw [hval ⟨S.1 ∪ T.1, hST⟩, hval (S ⊓ T), hval S, hval T]
        simp only [huc, hic, hSc, hTc, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.one_ne_zero]
        split_ifs <;> norm_num

/-- The strictly concave cardinality-based cubical rank function `S ↦ 2n|S| - |S|²`
(`lem:non-empty`). -/
def cubicalCardRank {E ι : Type*} [Fintype ι] (π : E → ι) (S : ColoredFinset π) : ℝ :=
  2 * (Fintype.card ι : ℝ) * (S.1.card : ℝ) - (S.1.card : ℝ) ^ 2

theorem cubicalCardRank_apply {E ι : Type*} [Fintype ι] (π : E → ι) (S : ColoredFinset π) :
    cubicalCardRank π S = 2 * (Fintype.card ι : ℝ) * (S.1.card : ℝ) - (S.1.card : ℝ) ^ 2 := rfl

end Witnesses

end Multimatroid
