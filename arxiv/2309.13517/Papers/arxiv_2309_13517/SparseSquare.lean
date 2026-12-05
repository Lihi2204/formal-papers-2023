module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2309_13517.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squares, thickness, and projection for sparse unique-disjointness

This module formalizes the first half of Section 5 (`deterministic.tex:1-140`) of
`arXiv:2309.13517`:

- Squares (`Square`), thickness (`IsThick`), and the full-range lemma (`full_range`,
  Lemma `lemma: full-range`, proved for every `r ≥ 2`) together with Corollary
  `lemma:monochromatic` (`thick_square_not_monochromatic`).
- Coordinate projection (`projErase`), average degree (`HasAvgDegree`), Fact `fact: trans`
  (`hasAvgDegree_subset`), and the Loff–Mukhopadhyay thickness lemma (`thickness_lemma`,
  Lemma `lemma: sparsethick`, proved unconditionally by greedy fiber deletion).
- Algorithm 1 (`findDenseSubcube`) and the projection lemma (`sparse_projection_lemma`,
  Lemma `lemma: sparseprojection`, proved unconditionally by counting over uniform random
  subsets `A_i ⊆ B` on `I \ I'`).
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Communication Finset

section Squares

variable {s : ℕ} {B : Type*} [DecidableEq B]

/-- Partial tuples `Fin s → Option B` supported on a coordinate subset `I ⊆ Fin s`. -/
def IsSupportedOn (I : Finset (Fin s)) (z : Fin s → Option B) : Prop :=
  ∀ i : Fin s, (z i).isSome ↔ i ∈ I

omit [DecidableEq B] in
theorem isSupportedOn_iff {I : Finset (Fin s)} {z : Fin s → Option B} :
    IsSupportedOn I z ↔ ∀ i : Fin s, (z i).isSome ↔ i ∈ I := by
  rw [IsSupportedOn]

/-- A total tuple `x : Fin s → B` agrees with partial tuple `z` on `I`. -/
def AgreesOn (I : Finset (Fin s)) (x : Fin s → B) (z : Fin s → Option B) : Prop :=
  ∀ i ∈ I, z i = some (x i)

omit [DecidableEq B] in
theorem agreesOn_iff {I : Finset (Fin s)} {x : Fin s → B} {z : Fin s → Option B} :
    AgreesOn I x z ↔ ∀ i ∈ I, z i = some (x i) := by
  rw [AgreesOn]

/-- A square `Q = (I, S, A)` (`deterministic.tex:28-37`) consisting of unrestricted coordinates
`I ⊆ Fin s`, partial tuples `S ⊆ B^I` represented as `I`-supported maps `Fin s → Option B`,
and avoiding subsets `A_i ⊆ B` for fixed coordinates `i ∉ I`. -/
@[ext] structure Square (s : ℕ) (B : Type*) where
  /-- Unrestricted coordinate set `I ⊆ Fin s`. -/
  coords : Finset (Fin s)
  /-- Set `S` of partial tuples supported on `coords`. -/
  vals : Finset (Fin s → Option B)
  /-- Every partial tuple in `vals` is supported on `coords`. -/
  supported : ∀ z ∈ vals, IsSupportedOn coords z
  /-- Subsets `A_i ⊆ B` separating Alice (`x_i ∈ A_i`) and Bob (`y_i ∉ A_i`) on `i ∉ coords`. -/
  avoid : Fin s → Finset B

/-- A square `Q = (I, S, A)` lies in rectangle `X × Y` (`deterministic.tex:32-36`). -/
def Square.InRect (Q : Square s B) (X Y : Set (Fin s → B)) : Prop :=
  ∀ z ∈ Q.vals,
    (∃ x ∈ X, AgreesOn Q.coords x z ∧ ∀ i ∉ Q.coords, x i ∈ Q.avoid i) ∧
    (∃ y ∈ Y, AgreesOn Q.coords y z ∧ ∀ i ∉ Q.coords, y i ∉ Q.avoid i)

omit [DecidableEq B] in
theorem Square.inRect_iff {Q : Square s B} {X Y : Set (Fin s → B)} :
    Q.InRect X Y ↔
      ∀ z ∈ Q.vals,
        (∃ x ∈ X, AgreesOn Q.coords x z ∧ ∀ i ∉ Q.coords, x i ∈ Q.avoid i) ∧
        (∃ y ∈ Y, AgreesOn Q.coords y z ∧ ∀ i ∉ Q.coords, y i ∉ Q.avoid i) := by
  rw [Square.InRect]

/-- Erase coordinate `i` from a partial tuple. -/
def eraseCoord (i : Fin s) (z : Fin s → Option B) : Fin s → Option B :=
  Function.update z i none

omit [DecidableEq B] in
theorem eraseCoord_apply (i : Fin s) (z : Fin s → Option B) (j : Fin s) :
    eraseCoord i z j = if j = i then none else z j := by
  by_cases hj : j = i
  · subst hj; simp [eraseCoord]
  · simp [eraseCoord, hj]

/-- Coordinate projection `S_{-i}` (`deterministic.tex:65-72`). -/
def projErase (i : Fin s) (S : Finset (Fin s → Option B)) : Finset (Fin s → Option B) :=
  S.image (eraseCoord i)

theorem mem_projErase_iff {i : Fin s} {S : Finset (Fin s → Option B)} {z : Fin s → Option B} :
    z ∈ projErase i S ↔ ∃ w ∈ S, eraseCoord i w = z := by
  rw [projErase, Finset.mem_image]

omit [DecidableEq B] in
/-- Support preservation under `eraseCoord`. -/
theorem isSupportedOn_eraseCoord {I : Finset (Fin s)} {z : Fin s → Option B}
    (hz : IsSupportedOn I z) (i : Fin s) :
    IsSupportedOn (I.erase i) (eraseCoord i z) := by
  intro j
  by_cases hji : j = i
  · subst hji; simp [eraseCoord]
  · simp [eraseCoord, hji, hz j]

/-- Fiber of partial tuples in `S` agreeing with `z` outside coordinate `i`. -/
def fiberAt (S : Finset (Fin s → Option B)) (i : Fin s) (z : Fin s → Option B) :
    Finset (Fin s → Option B) :=
  S.filter fun z' ↦ eraseCoord i z' = eraseCoord i z

theorem mem_fiberAt_iff {S : Finset (Fin s → Option B)} {i : Fin s} {z z' : Fin s → Option B} :
    z' ∈ fiberAt S i z ↔ z' ∈ S ∧ ∀ j : Fin s, j ≠ i → z' j = z j := by
  rw [fiberAt, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have := congrFun h j
    simpa [eraseCoord, hj] using this
  · by_cases hj : j = i
    · subst hj; simp [eraseCoord]
    · simp [eraseCoord, hj, h j hj]

/-- Thickness of a partial-tuple family `S` on `I` (`deterministic.tex:42-48`): `S` is nonempty
and every fiber along every coordinate `i ∈ I` has size at least `r`. -/
def IsThick (I : Finset (Fin s)) (S : Finset (Fin s → Option B)) (r : ℝ) : Prop :=
  S.Nonempty ∧ ∀ i ∈ I, ∀ z ∈ S, r ≤ ((fiberAt S i z).card : ℝ)

theorem isThick_iff {I : Finset (Fin s)} {S : Finset (Fin s → Option B)} {r : ℝ} :
    IsThick I S r ↔ S.Nonempty ∧ ∀ i ∈ I, ∀ z ∈ S, r ≤ ((fiberAt S i z).card : ℝ) := by
  rw [IsThick]

/-- Lemma 5.5 (`lemma: full-range`, `deterministic.tex:52-58`): if `S` is `r`-thick with `r ≥ 2`,
then for every target pattern `t : Fin s → Bool`, there exist `x, y ∈ S` such that on every
`i ∈ I`, `x i = y i ↔ t i = true`. -/
theorem full_range {I : Finset (Fin s)} {S : Finset (Fin s → Option B)} {r : ℝ}
    (hS : IsThick I S r) (hr : 2 ≤ r) (t : Fin s → Bool) :
    ∃ x ∈ S, ∃ y ∈ S, ∀ i ∈ I, (x i = y i) ↔ t i = true := by
  classical
  obtain ⟨x, hx⟩ := hS.1
  let Z0 : Finset (Fin s) := I.filter fun i ↦ t i = false
  -- Inductively flip coordinates in `U ⊆ Z0` away from `x` while preserving `I \ U`.
  have hbuild : ∀ U : Finset (Fin s), U ⊆ Z0 →
      ∃ y ∈ S, (∀ i ∈ U, y i ≠ x i) ∧ (∀ i ∈ I, i ∉ U → y i = x i) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨x, hx, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ _ ↦ rfl⟩
    | @insert a U ha ih =>
      intro hsub
      have haZ : a ∈ Z0 := hsub (Finset.mem_insert_self a U)
      have haI : a ∈ I := (Finset.mem_filter.mp haZ).1
      obtain ⟨y, hyS, hyne, hyeq⟩ := ih ((Finset.subset_insert a U).trans hsub)
      have hcard : 2 ≤ (fiberAt S a y).card := by
        have h1 : (2 : ℝ) ≤ ((fiberAt S a y).card : ℝ) := hr.trans (hS.2 a haI y hyS)
        exact_mod_cast h1
      have hy_mem : y ∈ fiberAt S a y := mem_fiberAt_iff.mpr ⟨hyS, fun _ _ ↦ rfl⟩
      have hex : ∃ y' ∈ fiberAt S a y, y' ≠ y := by
        by_contra hnone
        push Not at hnone
        have hsub1 : fiberAt S a y ⊆ {y} := fun w hw ↦ Finset.mem_singleton.mpr (hnone w hw)
        have hle1 : (fiberAt S a y).card ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
        omega
      obtain ⟨y', hy'f, hy'ne⟩ := hex
      obtain ⟨hy'S, hy'agree⟩ := mem_fiberAt_iff.mp hy'f
      have hy'a : y' a ≠ y a := by
        intro heqa
        apply hy'ne
        funext j
        by_cases hja : j = a
        · subst hja; exact heqa
        · exact hy'agree j hja
      have hya_eq : y a = x a := hyeq a haI ha
      refine ⟨y', hy'S, fun i hi ↦ ?_, fun i hi hnot ↦ ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiU
        · rwa [hya_eq] at hy'a
        · have hia : i ≠ a := fun h ↦ ha (h ▸ hiU)
          rw [hy'agree i hia]
          exact hyne i hiU
      · have hia : i ≠ a := fun h ↦ hnot (h ▸ Finset.mem_insert_self a U)
        have hiU : i ∉ U := fun h ↦ hnot (Finset.mem_insert_of_mem h)
        rw [hy'agree i hia]
        exact hyeq i hi hiU
  obtain ⟨y, hyS, hyne, hyeq⟩ := hbuild Z0 Subset.rfl
  refine ⟨x, hx, y, hyS, fun i hi ↦ ?_⟩
  cases hti : t i
  · simp only [Bool.false_eq_true, iff_false]
    have hiZ : i ∈ Z0 := Finset.mem_filter.mpr ⟨hi, hti⟩
    exact (hyne i hiZ).symm
  · simp only [iff_true]
    have hiZ : i ∉ Z0 := by simp [Z0, hti]
    exact (hyeq i hi hiZ).symm

/-- Corollary 5.6 (`lemma:monochromatic`, `deterministic.tex:61-63`): if rectangle `X × Y`
contains an `r`-thick square `(I, S, A)` with `I ≠ ∅` and `r ≥ 2`, then `X × Y` contains both a
`no`-instance and a `yes`-instance of `s-UEQUAL`, hence is not monochromatic. -/
theorem thick_square_not_monochromatic {X Y : Set (Fin s → B)} {Q : Square s B} {r : ℝ}
    (hQ : Q.InRect X Y) (hI : Q.coords.Nonempty) (hthick : IsThick Q.coords Q.vals r)
    (hr : 2 ≤ r) :
    (∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ sUEQUALNo s B) ∧
      (∃ x ∈ X, ∃ y ∈ Y, (x, y) ∈ sUEQUALYes s B) := by
  classical
  constructor
  · -- `No` instance using `t ≡ false`.
    obtain ⟨z₁, hz₁, z₂, hz₂, hdiff⟩ := full_range hthick hr (fun _ ↦ false)
    obtain ⟨⟨x, hxX, hxA, hxAv⟩, _⟩ := hQ z₁ hz₁
    obtain ⟨_, ⟨y, hyY, hyA, hyAv⟩⟩ := hQ z₂ hz₂
    refine ⟨x, hxX, y, hyY, mem_sUEQUALNo_iff.mpr fun i ↦ ?_⟩
    by_cases hi : i ∈ Q.coords
    · intro heq
      dsimp only at heq
      have h1 := hxA i hi
      have h2 := hyA i hi
      have hz : z₁ i = z₂ i := by rw [h1, h2, heq]
      have hfalse := (hdiff i hi).mp hz
      exact Bool.noConfusion hfalse
    · intro heq
      dsimp only at heq
      exact hyAv i hi (heq ▸ hxAv i hi)
  · -- `Yes` instance witnessed at `ℓ ∈ Q.coords` using `t = (· == ℓ)`.
    obtain ⟨ℓ, hℓ⟩ := hI
    obtain ⟨z₁, hz₁, z₂, hz₂, hpat⟩ := full_range hthick hr (fun i ↦ decide (i = ℓ))
    obtain ⟨⟨x, hxX, hxA, hxAv⟩, _⟩ := hQ z₁ hz₁
    obtain ⟨_, ⟨y, hyY, hyA, hyAv⟩⟩ := hQ z₂ hz₂
    refine ⟨x, hxX, y, hyY, mem_sUEQUALYes_iff.mpr ⟨ℓ, ?_, fun i hne ↦ ?_⟩⟩
    · have hz : z₁ ℓ = z₂ ℓ := (hpat ℓ hℓ).mpr (by simp)
      have h1 := hxA ℓ hℓ
      have h2 := hyA ℓ hℓ
      rw [h1, h2] at hz
      exact Option.some.inj hz
    · by_cases hi : i ∈ Q.coords
      · intro heq
        dsimp only at heq
        have hz : z₁ i = z₂ i := by rw [hxA i hi, hyA i hi, heq]
        have htrue := (hpat i hi).mp hz
        simp [hne] at htrue
      · intro heq
        dsimp only at heq
        exact hyAv i hi (heq ▸ hxAv i hi)

/-! ## Average degree, Fact `fact: trans`, and the Thickness Lemma (`lemma: sparsethick`) -/

/-- `S` has average degree `α` on `I` (`deterministic.tex:65-72`): for every `i ∈ I`,
`|S| ≥ α · |S_{-i}|`. -/
def HasAvgDegree (I : Finset (Fin s)) (S : Finset (Fin s → Option B)) (α : ℝ) : Prop :=
  ∀ i ∈ I, α * ((projErase i S).card : ℝ) ≤ (S.card : ℝ)

theorem hasAvgDegree_iff {I : Finset (Fin s)} {S : Finset (Fin s → Option B)} {α : ℝ} :
    HasAvgDegree I S α ↔ ∀ i ∈ I, α * ((projErase i S).card : ℝ) ≤ (S.card : ℝ) := by
  rw [HasAvgDegree]

/-- Fact 5.8 (`fact: trans`, `deterministic.tex:75-78`): if `S` has average degree `α` and
`S' ⊆ S` satisfies `|S'| ≥ β · |S|` (`α, β > 0`), then `S'` has average degree `α · β`. -/
theorem hasAvgDegree_subset {I : Finset (Fin s)} {S S' : Finset (Fin s → Option B)} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hS : HasAvgDegree I S α) (hsub : S' ⊆ S)
    (hcard : β * (S.card : ℝ) ≤ (S'.card : ℝ)) :
    HasAvgDegree I S' (α * β) := by
  intro i hi
  have hproj : ((projErase i S').card : ℝ) ≤ ((projErase i S).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hsub)
  calc α * β * ((projErase i S').card : ℝ)
      = β * (α * ((projErase i S').card : ℝ)) := by ring
    _ ≤ β * (α * ((projErase i S).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hproj hα) hβ
    _ ≤ β * (S.card : ℝ) := mul_le_mul_of_nonneg_left (hS i hi) hβ
    _ ≤ (S'.card : ℝ) := hcard

/-- Lemma 5.9 (Thickness lemma, `lemma: sparsethick`, `deterministic.tex:81-84`, after
Loff–Mukhopadhyay 2019): if `I ≠ ∅`, `S` is nonempty with average degree `α > 0`, and
`0 < δ < 1`, then there is a `(δ * α / s)`-thick subset `S' ⊆ S` with `|S'| ≥ (1 - δ) · |S|`. -/
theorem thickness_lemma {I : Finset (Fin s)} {S : Finset (Fin s → Option B)} {α δ : ℝ}
    (hI : I.Nonempty) (hSne : S.Nonempty) (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdeg : HasAvgDegree I S α) :
    ∃ S' ⊆ S, IsThick I S' (δ * α / (s : ℝ)) ∧ (1 - δ) * (S.card : ℝ) ≤ (S'.card : ℝ) := by
  classical
  have hs_pos : 0 < s := by
    obtain ⟨i, _⟩ := hI
    exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  set r := δ * α / (s : ℝ)
  -- Track the set `D ⊆ I ×ˢ univ` of deleted `(i, y)` fibers alongside remaining set `S'`.
  -- Invariant: `S' ⊆ S`, every `(i, y) ∈ D` has `i ∈ I`, `y ∈ projErase i S`, `y ∉ projErase i S'`,
  -- and `(S.card - S'.card : ℝ) ≤ D.card * r` (strictly `<` whenever `D.Nonempty`).
  have hstep : ∀ (n : ℕ) (S' : Finset (Fin s → Option B))
      (D : Finset (Fin s × (Fin s → Option B))),
      S'.card ≤ n → S' ⊆ S →
      (∀ p ∈ D, p.1 ∈ I ∧ p.2 ∈ projErase p.1 S ∧ p.2 ∉ projErase p.1 S') →
      ((S.card : ℝ) - (S'.card : ℝ) ≤ (D.card : ℝ) * r) →
      (∀ i ∈ I, ∀ z ∈ S', r ≤ ((fiberAt S' i z).card : ℝ)) ∨
        ∃ S'' ⊆ S, (∀ i ∈ I, ∀ z ∈ S'', r ≤ ((fiberAt S'' i z).card : ℝ)) ∧
          (1 - δ) * (S.card : ℝ) ≤ (S''.card : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro S' _ hle _ _ _
      left
      intro i _ z hz
      have h0 : S'.card = 0 := Nat.eq_zero_of_le_zero hle
      exact False.elim (Finset.notMem_empty z (Finset.card_eq_zero.mp h0 ▸ hz))
    | succ m ih =>
      intro S' D hle hsub hD hdel
      by_cases hgood : ∀ i ∈ I, ∀ z ∈ S', r ≤ ((fiberAt S' i z).card : ℝ)
      · exact Or.inl hgood
      · right
        push Not at hgood
        obtain ⟨i, hiI, z, hzS', hlt⟩ := hgood
        let F := fiberAt S' i z
        let S1 := S' \ F
        let D1 := insert (i, eraseCoord i z) D
        have hF_sub : F ⊆ S' := Finset.filter_subset _ _
        have hF_pos : 0 < F.card :=
          Finset.card_pos.mpr ⟨z, mem_fiberAt_iff.mpr ⟨hzS', fun _ _ ↦ rfl⟩⟩
        have hS1_card : S1.card + F.card = S'.card := Finset.card_sdiff_add_card_eq_card hF_sub
        have hS1_le : S1.card ≤ m := by omega
        have hS1_sub : S1 ⊆ S := Finset.sdiff_subset.trans hsub
        have hnot_in_D : (i, eraseCoord i z) ∉ D := by
          intro hmem
          have hnot := (hD _ hmem).2.2
          exact hnot (Finset.mem_image.mpr ⟨z, hzS', rfl⟩)
        have hD1 : ∀ p ∈ D1, p.1 ∈ I ∧ p.2 ∈ projErase p.1 S ∧ p.2 ∉ projErase p.1 S1 := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpD
          · refine ⟨hiI, Finset.mem_image.mpr ⟨z, hsub hzS', rfl⟩, fun hmem ↦ ?_⟩
            obtain ⟨w, hwS1, hweq⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_sdiff] at hwS1
            exact hwS1.2 (Finset.mem_filter.mpr ⟨hwS1.1, hweq⟩)
          · obtain ⟨h1, h2, h3⟩ := hD p hpD
            exact ⟨h1, h2, fun hmem ↦ h3 (Finset.image_subset_image Finset.sdiff_subset hmem)⟩
        have hdel1 : (S.card : ℝ) - (S1.card : ℝ) ≤ (D1.card : ℝ) * r := by
          rw [Finset.card_insert_of_notMem hnot_in_D, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          have hdiff : (S'.card : ℝ) - (S1.card : ℝ) = (F.card : ℝ) := by
            have : (S1.card : ℝ) + (F.card : ℝ) = (S'.card : ℝ) := by exact_mod_cast hS1_card
            linarith
          linarith
        -- Bound `D1.card` using `D1 ⊆ I.sigma (fun i ↦ projErase i S)`.
        have hD1_bound : (D1.card : ℝ) * r ≤ δ * (S.card : ℝ) := by
          have hcard_D1 : D1.card ≤ ∑ j ∈ I, (projErase j S).card := by
            let f : (Fin s × (Fin s → Option B)) → Σ j : Fin s, (Fin s → Option B) :=
              fun p ↦ ⟨p.1, p.2⟩
            have hsub_sig : D1.image f ⊆ I.sigma fun j ↦ projErase j S := by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              exact Finset.mem_sigma.mpr ⟨(hD1 p hp).1, (hD1 p hp).2.1⟩
            have hinj : Set.InjOn f D1 := by
              intro p₁ _ p₂ _ heq
              cases p₁; cases p₂
              simp only [f, Sigma.mk.injEq, heq_eq_eq] at heq
              exact Prod.ext heq.1 heq.2
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub_sig).trans_eq (Finset.card_sigma _ _)
          have hsum_le :
              (∑ j ∈ I, ((projErase j S).card : ℝ)) * α ≤ (I.card : ℝ) * (S.card : ℝ) := by
            rw [Finset.sum_mul]
            calc ∑ j ∈ I, ((projErase j S).card : ℝ) * α
                ≤ ∑ _j ∈ I, (S.card : ℝ) := Finset.sum_le_sum fun j hj ↦ by
                  rw [mul_comm]; exact hdeg j hj
              _ = (I.card : ℝ) * (S.card : ℝ) := by simp
          have hI_le_s : (I.card : ℝ) ≤ (s : ℝ) := by
            exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin s)
          have hD1_r : (D1.card : ℝ) ≤ ∑ j ∈ I, ((projErase j S).card : ℝ) := by
            exact_mod_cast hcard_D1
          have h1 : (D1.card : ℝ) * α ≤ (s : ℝ) * (S.card : ℝ) := by
            calc (D1.card : ℝ) * α
                ≤ (∑ j ∈ I, ((projErase j S).card : ℝ)) * α :=
                  mul_le_mul_of_nonneg_right hD1_r hα.le
              _ ≤ (I.card : ℝ) * (S.card : ℝ) := hsum_le
              _ ≤ (s : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_right hI_le_s (Nat.cast_nonneg _)
          have h2 : (D1.card : ℝ) * (δ * α / (s : ℝ)) = δ * ((D1.card : ℝ) * α / (s : ℝ)) := by ring
          rw [show r = δ * α / (s : ℝ) from rfl, h2]
          have h3 : (D1.card : ℝ) * α / (s : ℝ) ≤ (S.card : ℝ) := by
            rw [div_le_iff₀ hs_rpos]; linarith
          exact mul_le_mul_of_nonneg_left h3 hδ0.le
        rcases ih S1 D1 hS1_le hS1_sub hD1 hdel1 with hgood1 | ⟨S'', hS''sub, hS''good, hS''card⟩
        · exact ⟨S1, hS1_sub, hgood1, by linarith⟩
        · exact ⟨S'', hS''sub, hS''good, hS''card⟩
  rcases hstep S.card S ∅ le_rfl Subset.rfl (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
      (by simp) with hgood | ⟨S', hS'sub, hS'good, hS'card⟩
  · exact ⟨S, Subset.rfl, ⟨hSne, hgood⟩, by
      have : 0 ≤ δ * (S.card : ℝ) := by positivity
      linarith⟩
  · have hS'ne : S'.Nonempty := by
      have hpos : (0 : ℝ) < (S'.card : ℝ) := by
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
        have h1 : 0 < (1 - δ) * (S.card : ℝ) := mul_pos (by linarith) hSpos
        linarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    exact ⟨S', hS'sub, ⟨hS'ne, hS'good⟩, hS'card⟩

/-! ## Algorithm 1 and Projection Lemma (`lemma: sparseprojection`, `deterministic.tex:89-139`) -/

/-- Algorithm 1 (`alg:finding`, `deterministic.tex:100-115`): iteratively project out coordinates
`i ∈ I'` with `|S̃| ≤ γ · |S̃_{-i}|` until average degree `γ` is reached. -/
theorem findDenseSubcube {I : Finset (Fin s)} {S : Finset (Fin s → Option B)} {γ : ℝ}
    (hγ : 0 < γ) (hsupp : ∀ z ∈ S, IsSupportedOn I z)
    (hsize : γ ^ I.card < (S.card : ℝ)) :
    ∃ (I' : Finset (Fin s)) (S' : Finset (Fin s → Option B)),
      I' ⊆ I ∧ I'.Nonempty ∧
      (∀ z ∈ S', IsSupportedOn I' z) ∧
      (∀ z ∈ S', ∃ w ∈ S, ∀ i ∈ I', w i = z i) ∧
      HasAvgDegree I' S' γ ∧
      (S.card : ℝ) ≤ γ ^ (I.card - I'.card) * (S'.card : ℝ) ∧
      (¬HasAvgDegree I S γ → I'.card < I.card) := by
  classical
  -- Induction on `I.card`.
  induction hn : I.card generalizing I S with
  | zero =>
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hn
    subst hI0
    have hcard_le : S.card ≤ 1 := by
      have hsub : S ⊆ {fun _ ↦ none} := by
        intro z hz
        rw [Finset.mem_singleton]
        funext i
        have hi := (hsupp z hz i).not.mpr (Finset.notMem_empty i)
        cases hzi : z i <;> simp_all
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.card_empty, pow_zero] at hsize
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    linarith
  | succ m ih =>
    by_cases hdeg : HasAvgDegree I S γ
    · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨I, S, Subset.rfl, hIne, hsupp, fun z hz ↦ ⟨z, hz, fun _ _ ↦ rfl⟩, hdeg,
        by rw [hn, Nat.sub_self, pow_zero, one_mul], fun h ↦ False.elim (h hdeg)⟩
    · unfold HasAvgDegree at hdeg
      push Not at hdeg
      obtain ⟨i, hiI, hlt⟩ := hdeg
      let I1 := I.erase i
      let S1 := projErase i S
      have hcard1 : I1.card = m := by
        dsimp [I1]
        rw [Finset.card_erase_of_mem hiI, hn]
        omega
      have hsupp1 : ∀ z ∈ S1, IsSupportedOn I1 z := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact isSupportedOn_eraseCoord (hsupp w hw) i
      have hsize1 : γ ^ I1.card < (S1.card : ℝ) := by
        have h1 : γ * γ ^ m < γ * (S1.card : ℝ) := by
          rw [← pow_succ', ← hn]
          exact hsize.trans hlt
        rw [hcard1]
        exact lt_of_mul_lt_mul_left h1 hγ.le
      obtain ⟨I', S', hI'sub, hI'ne, hI'supp, hI'lift, hI'deg, hI'card, _⟩ :=
        ih hsupp1 hsize1 hcard1
      have hleI' : I'.card ≤ m := hcard1 ▸ Finset.card_le_card hI'sub
      refine ⟨I', S', hI'sub.trans (Finset.erase_subset i I), hI'ne, hI'supp, fun z hz ↦ ?_,
        hI'deg, ?_, fun _ ↦ by omega⟩
      · obtain ⟨w1, hw1, hagree⟩ := hI'lift z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw1
        refine ⟨w, hw, fun j hj ↦ ?_⟩
        have hji : j ≠ i := (Finset.mem_erase.mp (hI'sub hj)).1
        simpa [eraseCoord, hji] using hagree j hj
      · have hexp : m + 1 - I'.card = (m - I'.card) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
        calc (S.card : ℝ) ≤ γ * (S1.card : ℝ) := hlt.le
          _ ≤ γ * (γ ^ (m - I'.card) * (S'.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hI'card hγ.le

/-- Helper counting bound for the random-subset step in Lemma `lemma: sparseprojection`:
on an `r`-thick set `S` supported on `I`, for fixed `z` matching some `w ∈ S` on `I' ⊆ I`,
the fraction of random subsets `A : (I \ I') → (B → Bool)` for which there exists `w ∈ S`
matching `z` on `I'` and satisfying `A i (w i) = true` for all `i ∈ I \ I'` is at least
`1 - |I \ I'| · 2^(-r)`. -/
private theorem good_subset_fraction_ge [Fintype B] {I I' : Finset (Fin s)}
    {S : Finset (Fin s → Option B)} {r : ℝ}
    (_hI' : I' ⊆ I) (hsupp : ∀ w ∈ S, IsSupportedOn I w) (hthick : IsThick I S r)
    (hr : 0 ≤ r) {z : Fin s → Option B} (hz : ∃ w ∈ S, ∀ j ∈ I', w j = z j) :
    (1 - ((I \ I').card : ℝ) * (2 : ℝ) ^ (-r)) *
        (Fintype.card ((i : {i : Fin s // i ∈ I \ I'}) → (B → Bool)) : ℝ) ≤
      ((Finset.univ.filter fun A : {i : Fin s // i ∈ I \ I'} → (B → Bool) ↦
        ∃ w ∈ S, (∀ j ∈ I', w j = z j) ∧
          ∀ i : {i : Fin s // i ∈ I \ I'}, ∃ b : B, w i.1 = some b ∧ A i b = true).card : ℝ) := by
  classical
  -- Induct on `D ⊆ I \ I'`: for any `D` disjoint from `I'`, bound the good count over
  -- `D → B → Bool`.
  suffices hgen : ∀ D : Finset (Fin s), D ⊆ I → Disjoint D I' →
      (1 - (D.card : ℝ) * (2 : ℝ) ^ (-r)) *
          (Fintype.card ({i : Fin s // i ∈ D} → (B → Bool)) : ℝ) ≤
        ((Finset.univ.filter fun A : {i : Fin s // i ∈ D} → (B → Bool) ↦
          ∃ w ∈ S, (∀ j ∈ I', w j = z j) ∧
            ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A i b = true).card : ℝ) by
    exact hgen (I \ I') Finset.sdiff_subset Finset.sdiff_disjoint
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    have hflt : (Finset.univ.filter fun A : {i : Fin s // i ∈ (∅ : Finset (Fin s))} → (B → Bool) ↦
        ∃ w ∈ S, (∀ j ∈ I', w j = z j) ∧
          ∀ i : {i : Fin s // i ∈ (∅ : Finset (Fin s))},
            ∃ b : B, w i.1 = some b ∧ A i b = true) = Finset.univ := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨w, hwS, hwz⟩ := hz
      exact ⟨w, hwS, hwz, fun ⟨_, hi⟩ ↦ False.elim (Finset.notMem_empty _ hi)⟩
    rw [hflt, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, one_mul, Finset.card_univ]
  | @insert a D ha ih =>
    intro hsub hdisj
    have haI : a ∈ I := hsub (Finset.mem_insert_self a D)
    have haI' : a ∉ I' := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a D)
    have hih := ih ((Finset.subset_insert a D).trans hsub)
      (hdisj.mono_left (Finset.subset_insert a D))
    -- Equivalence splitting `({i // i ∈ insert a D} → B → Bool)` into
    -- `(B → Bool) × ({i // i ∈ D} → B → Bool)`.
    let e : ({i : Fin s // i ∈ insert a D} → (B → Bool)) ≃
        (B → Bool) × ({i : Fin s // i ∈ D} → (B → Bool)) :=
      { toFun := fun A ↦ (A ⟨a, Finset.mem_insert_self a D⟩,
          fun i ↦ A ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦
          if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun A ↦ by
          funext ⟨j, hj⟩
          by_cases hja : j = a
          · subst hja; simp
          · simp [hja]
        right_inv := fun ⟨f, A'⟩ ↦
          Prod.ext (funext fun b ↦ by simp)
            (funext fun i ↦ funext fun b ↦ by
              have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
              simp [hne]) }
    let goodD := Finset.univ.filter fun A' : {i : Fin s // i ∈ D} → (B → Bool) ↦
      ∃ w ∈ S, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A' i b = true
    let goodIns := Finset.univ.filter fun A : {i : Fin s // i ∈ insert a D} → (B → Bool) ↦
      ∃ w ∈ S, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ insert a D}, ∃ b : B, w i.1 = some b ∧ A i b = true
    -- For each `A' ∈ goodD`, pick one witness `w' ∈ S`, and count functions `f : B → Bool`
    -- hitting its `a`-fiber.
    have hfiber_count : ∀ A' ∈ goodD,
        (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) ≤
          ((Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card : ℝ) := by
      intro A' hA'
      obtain ⟨w', hw'S, hw'z, hw'D⟩ := (Finset.mem_filter.mp hA').2
      let Fb : Finset B := Finset.univ.filter fun b : B ↦ Function.update w' a (some b) ∈ S
      have hFb_card : (fiberAt S a w').card ≤ Fb.card := by
        refine Finset.card_le_card_of_injOn (fun w ↦ (w a).getD (Classical.choice
            (by
              have hsome := (hsupp w' hw'S a).mpr haI
              exact ⟨Option.get _ hsome⟩))) ?_ ?_
        · intro w hw
          obtain ⟨hwS, hwag⟩ := mem_fiberAt_iff.mp (Finset.mem_coe.mp hw)
          have hsome : (w a).isSome := (hsupp w hwS a).mpr haI
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
          simp only [Finset.mem_coe, Fb, Finset.mem_filter, Finset.mem_univ, true_and, hb,
            Option.getD_some]
          have heq : Function.update w' a (some b) = w := by
            funext j
            by_cases hja : j = a
            · subst hja; simp [hb]
            · simp [hja, (hwag j hja).symm]
          rwa [heq]
        · intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨hw₁S, hw₁ag⟩ := mem_fiberAt_iff.mp (Finset.mem_coe.mp hw₁)
          obtain ⟨hw₂S, hw₂ag⟩ := mem_fiberAt_iff.mp (Finset.mem_coe.mp hw₂)
          obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp ((hsupp w₁ hw₁S a).mpr haI)
          obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp ((hsupp w₂ hw₂S a).mpr haI)
          simp only [hb₁, hb₂, Option.getD_some] at heq
          funext j
          by_cases hja : j = a
          · subst hja; rw [hb₁, hb₂, heq]
          · exact (hw₁ag j hja).trans (hw₂ag j hja).symm
      have hr_le_Fb : r ≤ (Fb.card : ℝ) :=
        (hthick.2 a haI w' hw'S).trans (by exact_mod_cast hFb_card)
      -- Every `f : B → Bool` with `∃ b ∈ Fb, f b = true` makes `e.symm (f, A') ∈ goodIns`.
      have hsub_f : (Finset.univ.filter fun f : B → Bool ↦ ∃ b ∈ Fb, f b = true) ⊆
          Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns := by
        intro f hf
        obtain ⟨b, hbFb, hfb⟩ := (Finset.mem_filter.mp hf).2
        have hw_in : Function.update w' a (some b) ∈ S := (Finset.mem_filter.mp hbFb).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodIns]
        refine ⟨Function.update w' a (some b), hw_in, fun j hj ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
        · have hja : j ≠ a := fun h ↦ haI' (h ▸ hj)
          simp [hja, hw'z j hj]
        · by_cases hia : i = a
          · subst hia
            exact ⟨b, by simp, by simp [e, hfb]⟩
          · have hiD : i ∈ D := (Finset.mem_insert.mp hi).resolve_left hia
            obtain ⟨b', hb'w, hb'A⟩ := hw'D ⟨i, hiD⟩
            exact ⟨b', by simp [hia, hb'w], by simp [e, hia, hb'A]⟩
      -- Complement count: `#{f | ∀ b ∈ Fb, f b = false} = 2 ^ (|B| - |Fb|)`.
      let badF := Finset.univ.filter fun f : B → Bool ↦ ∀ b ∈ Fb, f b = false
      have hbad_card : badF.card = 2 ^ (Fintype.card B - Fb.card) := by
        let g : {b : B // b ∉ Fb} → Bool := fun _ ↦ false
        have hbij : badF.card = Fintype.card ({b : B // b ∉ Fb} → Bool) := by
          refine Finset.card_bij (fun f _ b ↦ f b.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro f₁ hf₁ f₂ hf₂ heq
            have h1 := (Finset.mem_filter.mp hf₁).2
            have h2 := (Finset.mem_filter.mp hf₂).2
            funext b
            by_cases hb : b ∈ Fb
            · exact (h1 b hb).trans (h2 b hb).symm
            · exact congrFun heq ⟨b, hb⟩
          · intro h _
            refine ⟨fun b ↦ if hb : b ∈ Fb then false else h ⟨b, hb⟩, ?_, ?_⟩
            · simp only [badF, Finset.mem_filter, Finset.mem_univ, true_and]
              intro b hb; simp [hb]
            · funext ⟨b, hb⟩; simp [hb]
        rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
          Fintype.card_coe]
      have hgood_plus_bad :
          (Finset.univ.filter fun f : B → Bool ↦ ∃ b ∈ Fb, f b = true).card + badF.card =
            Fintype.card (B → Bool) := by
        have hcompl : (Finset.univ.filter fun f : B → Bool ↦ ∃ b ∈ Fb, f b = true) =
            Finset.univ \ badF := by
          ext f
          simp only [badF, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨b, hb, hfb⟩ hall
            have := hall b hb
            rw [hfb] at this
            exact Bool.noConfusion this
          · intro hnot
            push Not at hnot
            obtain ⟨b, hb, hfb⟩ := hnot
            exact ⟨b, hb, by cases h : f b <;> simp_all⟩
        rw [hcompl, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have hcard_fun : (Fintype.card (B → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card B := by
        rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
      have hbad_le : (badF.card : ℝ) ≤ (2 : ℝ) ^ (-r) * (Fintype.card (B → Bool) : ℝ) := by
        rw [hbad_card, hcard_fun]
        have hFb_le : Fb.card ≤ Fintype.card B := Finset.card_le_univ Fb
        have hpow_eq : ((2 ^ (Fintype.card B - Fb.card) : ℕ) : ℝ) =
            (2 : ℝ) ^ (-(Fb.card : ℝ)) * (2 : ℝ) ^ Fintype.card B := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hsub_cast : ((Fintype.card B - Fb.card : ℕ) : ℝ) =
              (Fintype.card B : ℝ) - (Fb.card : ℝ) := Nat.cast_sub hFb_le
          linarith
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      have hcard_sub : ((Finset.univ.filter fun f : B → Bool ↦ ∃ b ∈ Fb, f b = true).card : ℝ) ≤
          ((Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_f
      have hsum_r : ((Finset.univ.filter fun f : B → Bool ↦ ∃ b ∈ Fb, f b = true).card : ℝ) +
          (badF.card : ℝ) = (Fintype.card (B → Bool) : ℝ) := by exact_mod_cast hgood_plus_bad
      linarith
    -- Sum `hfiber_count` over all `A' ∈ goodD` to lower bound `goodIns.card`.
    have hcard_ins :
        (∑ A' ∈ goodD, (Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card) ≤
          goodIns.card := by
      have hbij :
          (∑ A' ∈ goodD, (Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card) =
            (goodD.sigma fun A' ↦
              Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card :=
        (Finset.card_sigma _ _).symm
      rw [hbij]
      refine Finset.card_le_card_of_injOn (fun p ↦ e.symm (p.2, p.1)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp
        exact hp.2
      · intro p₁ _ p₂ _ heq
        have hp := e.symm.injective heq
        cases p₁; cases p₂
        simp only [Prod.mk.injEq] at hp
        cases hp.1; cases hp.2; rfl
    have hcard_prod :
        (Fintype.card ({i : Fin s // i ∈ insert a D} → (B → Bool)) : ℝ) =
          (Fintype.card (B → Bool) : ℝ) *
            (Fintype.card ({i : Fin s // i ∈ D} → (B → Bool)) : ℝ) := by
      rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; rfl
    have hsum_le :
        (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) * (goodD.card : ℝ) ≤
          (goodIns.card : ℝ) := by
      calc (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) * (goodD.card : ℝ)
          = ∑ _A' ∈ goodD, (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) := by
            simp [mul_comm]
        _ ≤ ∑ A' ∈ goodD,
              ((Finset.univ.filter fun f : B → Bool ↦ e.symm (f, A') ∈ goodIns).card : ℝ) :=
            Finset.sum_le_sum hfiber_count
        _ ≤ (goodIns.card : ℝ) := by exact_mod_cast hcard_ins
    have h1r_nn : 0 ≤ 1 - (2 : ℝ) ^ (-r) := by
      have h2r : (2 : ℝ) ^ (-r) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : -r ≤ 0)
      linarith
    have hcomb :
        (1 - (2 : ℝ) ^ (-r)) * (1 - (D.card : ℝ) * (2 : ℝ) ^ (-r)) ≥
          1 - ((insert a D).card : ℝ) * (2 : ℝ) ^ (-r) := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hprod_nn : 0 ≤ (D.card : ℝ) * ((2 : ℝ) ^ (-r)) ^ 2 := by positivity
      nlinarith
    calc (1 - ((insert a D).card : ℝ) * (2 : ℝ) ^ (-r)) *
            (Fintype.card ({i : Fin s // i ∈ insert a D} → (B → Bool)) : ℝ)
        ≤ ((1 - (2 : ℝ) ^ (-r)) * (1 - (D.card : ℝ) * (2 : ℝ) ^ (-r))) *
            ((Fintype.card (B → Bool) : ℝ) *
              (Fintype.card ({i : Fin s // i ∈ D} → (B → Bool)) : ℝ)) := by
          rw [hcard_prod]
          exact mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) *
            ((1 - (D.card : ℝ) * (2 : ℝ) ^ (-r)) *
              (Fintype.card ({i : Fin s // i ∈ D} → (B → Bool)) : ℝ)) := by ring
      _ ≤ (1 - (2 : ℝ) ^ (-r)) * (Fintype.card (B → Bool) : ℝ) * (goodD.card : ℝ) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ ≤ (goodIns.card : ℝ) := hsum_le

/-- Lemma 5.10 (Projection lemma, `lemma: sparseprojection`, `deterministic.tex:89-139`):
if `Q = (I, S, A)` is an `r`-thick square in `X × Y` with `|S| > (3 α)^|I|` and
`20 · |I| ≤ 2^r` (e.g. `r = 10 log₂ n` for `n ≥ 2`, `|I| ≤ n`), then there is a square
`Q' = (I', S', A')` in `X × Y` with `I' ⊆ I`, `I' ≠ ∅`, average degree `2 α`, and
`|S'| ≥ 0.9 · (3 α)^(|I'| - |I|) · |S|`. -/
theorem sparse_projection_lemma [Finite B] {X Y : Set (Fin s → B)} {Q : Square s B} {α r : ℝ}
    (hQ : Q.InRect X Y) (hα : 0 < α) (hr : 0 ≤ r)
    (hthick : IsThick Q.coords Q.vals r)
    (hsize : (3 * α) ^ Q.coords.card < (Q.vals.card : ℝ))
    (hr_large : 20 * (Q.coords.card : ℝ) ≤ (2 : ℝ) ^ r) :
    ∃ Q' : Square s B, Q'.InRect X Y ∧ Q'.coords ⊆ Q.coords ∧ Q'.coords.Nonempty ∧
      HasAvgDegree Q'.coords Q'.vals (2 * α) ∧
      (9 / 10 : ℝ) * (Q.vals.card : ℝ) ≤
        (3 * α) ^ (Q.coords.card - Q'.coords.card) * (Q'.vals.card : ℝ) ∧
      (¬HasAvgDegree Q.coords Q.vals (3 * α) → Q'.coords.card < Q.coords.card) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨I', St, hI'sub, hI'ne, hStsupp, hStlift, hStdeg, hStcard, hI'lt⟩ :=
    findDenseSubcube (by positivity : 0 < 3 * α) Q.supported hsize
  -- For each choice `A : {i // i ∈ Q.coords \ I'} → B → Bool`, define the induced square `Q_A`.
  let D := Q.coords \ I'
  let avoidOf (A : {i : Fin s // i ∈ D} → (B → Bool)) (i : Fin s) : Finset B :=
    if h : i ∈ D then Finset.univ.filter fun b ↦ A ⟨i, h⟩ b = true else Q.avoid i
  let SOf (A : {i : Fin s // i ∈ D} → (B → Bool)) : Finset (Fin s → Option B) :=
    St.filter fun z ↦
      (∃ w ∈ Q.vals, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A i b = true) ∧
      (∃ w ∈ Q.vals, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A i b = false)
  -- For each `z ∈ St`, bound the number of `A` where `z ∈ SOf A` using `good_subset_fraction_ge`
  -- twice (for `A` and its bitwise complement `fun i b ↦ !A i b`).
  set N := Fintype.card ({i : Fin s // i ∈ D} → (B → Bool))
  have hN_pos : 0 < N := Fintype.card_pos
  have hD_bound : 2 * (D.card : ℝ) * (2 : ℝ) ^ (-r) ≤ (1 / 10 : ℝ) := by
    have hD_le : (D.card : ℝ) ≤ (Q.coords.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hinv : (2 : ℝ) ^ (-r) = ((2 : ℝ) ^ r)⁻¹ := Real.rpow_neg (by norm_num) r
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ h2r_pos]
    linarith
  have hz_avg : ∀ z ∈ St,
      (9 / 10 : ℝ) * (N : ℝ) ≤
        ((Finset.univ.filter fun A : {i : Fin s // i ∈ D} → (B → Bool) ↦ z ∈ SOf A).card : ℝ) := by
    intro z hz
    let P1 (A : {i : Fin s // i ∈ D} → (B → Bool)) : Prop :=
      ∃ w ∈ Q.vals, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A i b = true
    let P2 (A : {i : Fin s // i ∈ D} → (B → Bool)) : Prop :=
      ∃ w ∈ Q.vals, (∀ j ∈ I', w j = z j) ∧
        ∀ i : {i : Fin s // i ∈ D}, ∃ b : B, w i.1 = some b ∧ A i b = false
    have h1 := good_subset_fraction_ge hI'sub Q.supported hthick hr (hStlift z hz)
    -- By the involution `A ↦ !A`, `#{A | P2 A} = #{A | P1 A}`.
    have h2_eq : (Finset.univ.filter P2).card = (Finset.univ.filter P1).card := by
      refine Finset.card_bij (fun A _ i b ↦ !(A i b)) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1, P2] at hA ⊢
        obtain ⟨w, hw, hwz, hall⟩ := hA
        exact ⟨w, hw, hwz, fun i ↦ let ⟨b, hbw, hbf⟩ := hall i; ⟨b, hbw, by simp [hbf]⟩⟩
      · intro A₁ _ A₂ _ heq
        funext i b
        have h := congrFun (congrFun heq i) b
        cases h1 : A₁ i b <;> cases h2 : A₂ i b <;> simp_all
      · intro A hA
        refine ⟨fun i b ↦ !(A i b), ?_, by funext i b; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1, P2] at hA ⊢
        obtain ⟨w, hw, hwz, hall⟩ := hA
        exact ⟨w, hw, hwz, fun i ↦ let ⟨b, hbw, hbt⟩ := hall i; ⟨b, hbw, by simp [hbt]⟩⟩
    -- Union bound: `#{P1 ∧ P2} ≥ #{P1} + #{P2} - N`.
    have hinter_eq : (Finset.univ.filter fun A ↦ z ∈ SOf A) =
        (Finset.univ.filter P1) ∩ (Finset.univ.filter P2) := by
      ext A; simp [SOf, hz, P1, P2]
    have hcard_inter : (Finset.univ.filter P1).card + (Finset.univ.filter P2).card ≤
        ((Finset.univ.filter P1) ∩ (Finset.univ.filter P2)).card + N := by
      have hu := Finset.card_union_add_card_inter (Finset.univ.filter P1) (Finset.univ.filter P2)
      have hle : ((Finset.univ.filter P1) ∪ (Finset.univ.filter P2)).card ≤ N :=
        Finset.card_le_univ _
      omega
    rw [hinter_eq]
    have hcard_r : ((Finset.univ.filter P1).card : ℝ) + ((Finset.univ.filter P2).card : ℝ) ≤
        (((Finset.univ.filter P1) ∩ (Finset.univ.filter P2)).card : ℝ) + (N : ℝ) := by
      exact_mod_cast hcard_inter
    rw [h2_eq] at hcard_r
    have h1' : (1 - (D.card : ℝ) * (2 : ℝ) ^ (-r)) * (N : ℝ) ≤
        ((Finset.univ.filter P1).card : ℝ) := h1
    nlinarith
  -- Average over `A` to pick one choice with `|SOf A| ≥ (9 / 10) · |St|`.
  have hsum_all : (9 / 10 : ℝ) * (N : ℝ) * (St.card : ℝ) ≤
      ∑ A : {i : Fin s // i ∈ D} → (B → Bool), ((SOf A).card : ℝ) := by
    have hswap :
        ∑ z ∈ St,
            ((Finset.univ.filter fun A : {i : Fin s // i ∈ D} → (B → Bool) ↦
              z ∈ SOf A).card : ℝ) =
          ∑ A : {i : Fin s // i ∈ D} → (B → Bool), ((SOf A).card : ℝ) := by
      have hnat :
          ∑ z ∈ St,
              (Finset.univ.filter fun A : {i : Fin s // i ∈ D} → (B → Bool) ↦
                z ∈ SOf A).card =
            ∑ A : {i : Fin s // i ∈ D} → (B → Bool), (SOf A).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        have hsub : SOf A ⊆ St := Finset.filter_subset _ _
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      exact_mod_cast hnat
    rw [← hswap]
    calc (9 / 10 : ℝ) * (N : ℝ) * (St.card : ℝ)
        = ∑ _z ∈ St, (9 / 10 : ℝ) * (N : ℝ) := by simp [mul_comm]
      _ ≤ ∑ z ∈ St, ((Finset.univ.filter fun A ↦ z ∈ SOf A).card : ℝ) :=
          Finset.sum_le_sum hz_avg
  obtain ⟨A, _, hA_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset ({i : Fin s // i ∈ D} → (B → Bool))) (fun A ↦ (SOf A).card)
    Finset.univ_nonempty
  have hA_size : (9 / 10 : ℝ) * (St.card : ℝ) ≤ ((SOf A).card : ℝ) := by
    have hle : ∑ A' : {i : Fin s // i ∈ D} → (B → Bool), ((SOf A').card : ℝ) ≤
        (N : ℝ) * ((SOf A).card : ℝ) := by
      calc ∑ A' : {i : Fin s // i ∈ D} → (B → Bool), ((SOf A').card : ℝ)
          ≤ ∑ _A' : {i : Fin s // i ∈ D} → (B → Bool), ((SOf A).card : ℝ) :=
            Finset.sum_le_sum fun A' _ ↦ by exact_mod_cast hA_max A' (Finset.mem_univ A')
        _ = (N : ℝ) * ((SOf A).card : ℝ) := by simp [N]
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    nlinarith
  let Q' : Square s B :=
    { coords := I'
      vals := SOf A
      supported := fun z hz ↦ hStsupp z (Finset.filter_subset _ _ hz)
      avoid := avoidOf A }
  have hQ'_in : Q'.InRect X Y := by
    intro z hz
    obtain ⟨_, ⟨w₁, hw₁, hw₁z, hw₁A⟩, ⟨w₂, hw₂, hw₂z, hw₂A⟩⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨x, hxX, hxA, hxAv⟩, _⟩ := hQ w₁ hw₁
    obtain ⟨_, ⟨y, hyY, hyA, hyAv⟩⟩ := hQ w₂ hw₂
    refine ⟨⟨x, hxX, fun i hi ↦ (hw₁z i hi).symm.trans (hxA i (hI'sub hi)), fun i hi ↦ ?_⟩,
            ⟨y, hyY, fun i hi ↦ (hw₂z i hi).symm.trans (hyA i (hI'sub hi)), fun i hi ↦ ?_⟩⟩
    · by_cases hiQ : i ∈ Q.coords
      · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiQ, hi⟩
        obtain ⟨b, hbw, hbA⟩ := hw₁A ⟨i, hiD⟩
        have hxb : x i = b := Option.some.inj ((hxA i hiQ).symm.trans hbw)
        simp [Q', avoidOf, hiD, hxb, hbA]
      · have hiD : i ∉ D := fun h ↦ hiQ (Finset.mem_sdiff.mp h).1
        simp [Q', avoidOf, hiD, hxAv i hiQ]
    · by_cases hiQ : i ∈ Q.coords
      · have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiQ, hi⟩
        obtain ⟨b, hbw, hbA⟩ := hw₂A ⟨i, hiD⟩
        have hyb : y i = b := Option.some.inj ((hyA i hiQ).symm.trans hbw)
        simp [Q', avoidOf, hiD, hyb, hbA]
      · have hiD : i ∉ D := fun h ↦ hiQ (Finset.mem_sdiff.mp h).1
        simp [Q', avoidOf, hiD, hyAv i hiQ]
  have hQ'_deg : HasAvgDegree Q'.coords Q'.vals (2 * α) := by
    have hdeg27 := hasAvgDegree_subset (by positivity : 0 ≤ 3 * α) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      hStdeg (Finset.filter_subset _ _) hA_size
    intro i hi
    have h := hdeg27 i hi
    have hle : 2 * α ≤ 3 * α * (9 / 10) := by linarith
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans h
  have hQ'_card : (9 / 10 : ℝ) * (Q.vals.card : ℝ) ≤
      (3 * α) ^ (Q.coords.card - Q'.coords.card) * (Q'.vals.card : ℝ) := by
    calc (9 / 10 : ℝ) * (Q.vals.card : ℝ)
        ≤ (9 / 10 : ℝ) * ((3 * α) ^ (Q.coords.card - I'.card) * (St.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hStcard (by norm_num)
      _ = (3 * α) ^ (Q.coords.card - I'.card) * ((9 / 10 : ℝ) * (St.card : ℝ)) := by ring
      _ ≤ (3 * α) ^ (Q.coords.card - I'.card) * ((SOf A).card : ℝ) :=
          mul_le_mul_of_nonneg_left hA_size (by positivity)
  exact ⟨Q', hQ'_in, hI'sub, hI'ne, hQ'_deg, hQ'_card, hI'lt⟩

end Squares

end Papers.arxiv_2309_13517
