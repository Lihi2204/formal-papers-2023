module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "$\gamma$-Chiral is same as
   Chiral", arXiv:2311.12899, https://arxiv.org/abs/2311.12899v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12899.Defs
public import Mathlib.Data.List.TFAE

/-!
# Equivalence of Chirality, $\gamma$-Chirality, and Weak $\gamma$-Chirality

This module establishes all main theorems of Shrinit Singh's "$\gamma$-Chiral is same as Chiral"
(`arXiv:2311.12899`), showing that word chirality, group chirality, and (for finite groups) weak
chirality are independent of the choice of anti-automorphism $\gamma$.

## Main declarations

* **Automorphism invariance of verbal images**:
  - `wordValues_mulAut_freeGroup`, `image_mulAut_wordValues`, `wordValues_eq_of_mulAut`.
* **Equivalence of word chirality and $\gamma$-chirality**:
  - `wordValues_mulAntiAut_eq_wordValues_inv`, `isChiralWord_iff_isGammaChiralWord_of_freeGroup`,
    `isChiralWord_iff_isGammaChiralWord`, `isGammaChiralWord_iff_of_mulAntiAut`,
    `isChiralWord_iff_exists_isGammaChiralWord`, `isChiralWord_iff_forall_isGammaChiralWord`,
    `isChiralWord_tfae`.
* **Equivalence of group chirality and $\gamma$-chirality**:
  - `image_mulAntiAut_wordValues_eq_wordValues_inv`, `range_twistedEvalWord_eq_wordValues_inv`,
    `isChiralGroup_iff_isGammaChiralGroup`, `isGammaChiralGroup_iff_of_mulAntiAut`,
    `isChiralGroup_iff_exists_isGammaChiralGroup`, `isChiralGroup_iff_forall_isGammaChiralGroup`,
    `isChiralGroup_tfae`.
* **Fibre bijections and invariance of weak $\gamma$-chirality**:
  - `wordFiberMulAutEquiv`, `wordFiberMulAutEquiv_apply`, `wordFiberMulAutEquiv_symm_apply`,
    `twistedWordFiberEquiv`, `twistedWordFiberEquiv_apply`, `twistedWordFiberEquiv_symm_apply`,
    `ncard_twistedWordFiber_eq_ncard_wordFiber_inv`, `card_toFinset_twistedWordFiber_eq`,
    `card_toFinset_twistedWordFiber_congr`.
  - `isWeaklyGammaChiralPair_iff_isWeaklyChiralPair`,
    `isWeaklyGammaChiralPair_iff_of_mulAntiAut`,
    `isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup`,
    `isWeaklyGammaChiralGroup_iff_of_mulAntiAut`,
    `isWeaklyChiralGroup_iff_exists_isWeaklyGammaChiralGroup`,
    `isWeaklyChiralGroup_iff_forall_isWeaklyGammaChiralGroup`,
    `isWeaklyChiralGroup_tfae`, `IsGammaChiralGroup.isWeaklyGammaChiralGroup`,
    `IsChiralGroup.isWeaklyChiralGroup`,
    `not_isGammaChiralGroup_and_isWeaklyGammaChiralGroup_iff`.

## Source correspondence

* `SS_Zerowork.tex`:
  - Lemma `\label{lem}` (lines 100–112): `wordValues_mulAut_freeGroup`, `image_mulAut_wordValues`,
    `wordValues_eq_of_mulAut`.
  - Theorem `\label{thm: thm1}` (lines 113–125) and Goal (line 94):
    `wordValues_mulAntiAut_eq_wordValues_inv`, `isChiralWord_iff_isGammaChiralWord_of_freeGroup`,
    `isChiralWord_iff_isGammaChiralWord`, `isGammaChiralWord_iff_of_mulAntiAut`,
    `isChiralWord_iff_exists_isGammaChiralWord`, `isChiralWord_iff_forall_isGammaChiralWord`,
    `isChiralWord_tfae`.
  - Group chirality equivalence (lines 127–132) and Goal (line 94):
    `image_mulAntiAut_wordValues_eq_wordValues_inv`, `range_twistedEvalWord_eq_wordValues_inv`,
    `isChiralGroup_iff_isGammaChiralGroup`, `isGammaChiralGroup_iff_of_mulAntiAut`,
    `isChiralGroup_iff_exists_isGammaChiralGroup`, `isChiralGroup_iff_forall_isGammaChiralGroup`,
    `isChiralGroup_tfae`.
  - Remark (lines 138–140) and Final Paragraph (lines 142–143):
    `wordFiberMulAutEquiv`, `twistedWordFiberEquiv`,
    `ncard_twistedWordFiber_eq_ncard_wordFiber_inv`, `card_toFinset_twistedWordFiber_eq`,
    `card_toFinset_twistedWordFiber_congr`, `isWeaklyGammaChiralPair_iff_isWeaklyChiralPair`,
    `isWeaklyGammaChiralPair_iff_of_mulAntiAut`,
    `isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup`,
    `isWeaklyGammaChiralGroup_iff_of_mulAntiAut`, `isWeaklyChiralGroup_tfae`,
    `IsGammaChiralGroup.isWeaklyGammaChiralGroup`, `IsChiralGroup.isWeaklyChiralGroup`,
    `not_isGammaChiralGroup_and_isWeaklyGammaChiralGroup_iff`.

All statements in this module are proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_12899

/-! ### 1. Automorphism Invariance of Verbal Images -/

section AutomorphismInvariance

private theorem evalWord_monoidHom_freeGroup {G : Type*} [Group G] {α β : Type*}
    (φ : FreeGroup α →* FreeGroup β) (u : FreeGroup α) (g : β → G) :
    FreeGroup.evalWord (φ u) g =
      FreeGroup.evalWord u (fun a ↦ FreeGroup.evalWord (φ (FreeGroup.of a)) g) := by
  have hhom :
      (FreeGroup.lift g).comp φ =
        FreeGroup.lift (fun a ↦ FreeGroup.evalWord (φ (FreeGroup.of a)) g) := by
    ext a
    simp [FreeGroup.evalWord_def]
  exact DFunLike.congr_fun hhom u

private theorem wordValues_monoidHom_subset (G : Type*) [Group G] {α β : Type*}
    (φ : FreeGroup α →* FreeGroup β) (w : FreeGroup α) :
    Group.wordValues G (φ w) ⊆ Group.wordValues G w := by
  rintro x hx
  rw [Group.mem_wordValues_iff] at hx ⊢
  obtain ⟨g, rfl⟩ := hx
  exact ⟨fun a ↦ FreeGroup.evalWord (φ (FreeGroup.of a)) g,
    (evalWord_monoidHom_freeGroup φ w g).symm⟩

/-- Automorphisms of a free group `FreeGroup α` preserve verbal images `Group.wordValues G w`
in every group `G`. -/
theorem wordValues_mulAut_freeGroup (G : Type*) [Group G] {α : Type*}
    (θ : MulAut (FreeGroup α)) (w : FreeGroup α) :
    Group.wordValues G (θ w) = Group.wordValues G w := by
  refine Set.Subset.antisymm (wordValues_monoidHom_subset G θ.toMonoidHom w) ?_
  have hback := wordValues_monoidHom_subset G θ.symm.toMonoidHom (θ w)
  simpa using hback

/-- Automorphisms of a group `G` preserve every verbal image `Group.wordValues G w` setwise. -/
theorem image_mulAut_wordValues {G : Type*} [Group G] {α : Type*} (ζ : MulAut G)
    (w : FreeGroup α) :
    ζ '' Group.wordValues G w = Group.wordValues G w :=
  MulEquiv.image_wordValues ζ w

/-- Combined automorphism invariance of verbal images: for any automorphisms `θ` of
`FreeGroup (Fin d)` and `ζ` of `G`, the verbal images of `w` and `θ w` in `G` agree with
`ζ '' Group.wordValues G w`. -/
theorem wordValues_eq_of_mulAut (G : Type*) [Group G] {d : ℕ}
    (θ : MulAut (FreeGroup (Fin d))) (ζ : MulAut G) (w : FreeGroup (Fin d)) :
    Group.wordValues G w = Group.wordValues G (θ w) ∧
      Group.wordValues G (θ w) = ζ '' Group.wordValues G w :=
  ⟨(wordValues_mulAut_freeGroup G θ w).symm,
    (wordValues_mulAut_freeGroup G θ w).trans (image_mulAut_wordValues ζ w).symm⟩

end AutomorphismInvariance

/-! ### 2. Equivalence of Word Chirality and `γ`-Chirality -/

section WordChiralityEquivalence

/-- For any anti-automorphism `γ` of `FreeGroup α` and any group `G`, the verbal image of `γ w`
in `G` equals the verbal image of `w⁻¹`. -/
theorem wordValues_mulAntiAut_eq_wordValues_inv (G : Type*) [Group G] {α : Type*}
    (γ : MulAntiAut (FreeGroup α)) (w : FreeGroup α) :
    Group.wordValues G (γ w) = Group.wordValues G w⁻¹ := by
  have h : mulAntiAutToMulAut γ w⁻¹ = γ w := by
    rw [mulAntiAutToMulAut_apply, inv_inv]
  rw [← h]
  exact wordValues_mulAut_freeGroup G (mulAntiAutToMulAut γ) w⁻¹

/-- For any alphabet `α` and anti-automorphism `γ` of `FreeGroup α`, a word `w : FreeGroup α`
is chiral iff it is `γ`-chiral. -/
theorem isChiralWord_iff_isGammaChiralWord_of_freeGroup {α : Type*} (w : FreeGroup α)
    (γ : MulAntiAut (FreeGroup α)) :
    IsChiralWord w ↔ IsGammaChiralWord γ w := by
  rw [isChiralWord_iff_exists_wordValues_ne, isGammaChiralWord_iff]
  simp only [wordValues_mulAntiAut_eq_wordValues_inv]

/-- A word `w : FreeGroup (Fin d)` is chiral iff it is `γ`-chiral for a given anti-automorphism
`γ : MulAntiAut (FreeGroup (Fin d))`. -/
theorem isChiralWord_iff_isGammaChiralWord {d : ℕ} (w : FreeGroup (Fin d))
    (γ : MulAntiAut (FreeGroup (Fin d))) :
    IsChiralWord w ↔ IsGammaChiralWord γ w :=
  isChiralWord_iff_isGammaChiralWord_of_freeGroup w γ

/-- `γ`-chirality of a word `w : FreeGroup α` does not depend on the anti-automorphism `γ`. -/
theorem isGammaChiralWord_iff_of_mulAntiAut {α : Type*} (w : FreeGroup α)
    (γ₁ γ₂ : MulAntiAut (FreeGroup α)) :
    IsGammaChiralWord γ₁ w ↔ IsGammaChiralWord γ₂ w :=
  (isChiralWord_iff_isGammaChiralWord_of_freeGroup w γ₁).symm.trans
    (isChiralWord_iff_isGammaChiralWord_of_freeGroup w γ₂)

/-- A word `w : FreeGroup (Fin d)` is chiral iff it is `γ`-chiral for some anti-automorphism
`γ : MulAntiAut (FreeGroup (Fin d))`. -/
theorem isChiralWord_iff_exists_isGammaChiralWord {d : ℕ} (w : FreeGroup (Fin d)) :
    IsChiralWord w ↔ ∃ γ : MulAntiAut (FreeGroup (Fin d)), IsGammaChiralWord γ w :=
  ⟨fun h ↦ ⟨MulAntiAut.inv (FreeGroup (Fin d)),
      (isChiralWord_iff_isGammaChiralWord w (MulAntiAut.inv (FreeGroup (Fin d)))).mp h⟩,
    fun ⟨γ, hγ⟩ ↦ (isChiralWord_iff_isGammaChiralWord w γ).mpr hγ⟩

/-- A word `w : FreeGroup (Fin d)` is chiral iff it is `γ`-chiral for every anti-automorphism
`γ : MulAntiAut (FreeGroup (Fin d))`. -/
theorem isChiralWord_iff_forall_isGammaChiralWord {d : ℕ} (w : FreeGroup (Fin d)) :
    IsChiralWord w ↔ ∀ γ : MulAntiAut (FreeGroup (Fin d)), IsGammaChiralWord γ w :=
  ⟨fun h γ ↦ (isChiralWord_iff_isGammaChiralWord w γ).mp h,
    fun h ↦ (isChiralWord_iff_isGammaChiralWord w (MulAntiAut.inv (FreeGroup (Fin d)))).mpr
      (h (MulAntiAut.inv (FreeGroup (Fin d))))⟩

/-- Three-way equivalence for words `w : FreeGroup (Fin d)`: `w` is chiral, `w` is `γ`-chiral
for some anti-automorphism `γ`, and `w` is `γ`-chiral for all anti-automorphisms `γ`. -/
theorem isChiralWord_tfae {d : ℕ} (w : FreeGroup (Fin d)) :
    List.TFAE
      [IsChiralWord w,
        ∃ γ : MulAntiAut (FreeGroup (Fin d)), IsGammaChiralWord γ w,
        ∀ γ : MulAntiAut (FreeGroup (Fin d)), IsGammaChiralWord γ w] := by
  tfae_have 1 ↔ 2 := isChiralWord_iff_exists_isGammaChiralWord w
  tfae_have 1 ↔ 3 := isChiralWord_iff_forall_isGammaChiralWord w
  tfae_finish

end WordChiralityEquivalence

/-! ### 3. Equivalence of Group Chirality and `γ`-Chirality -/

section GroupChiralityEquivalence

/-- For any anti-automorphism `γ` of `G` and word `w : FreeGroup α`, the image
`γ '' Group.wordValues G w` equals `Group.wordValues G w⁻¹`. -/
theorem image_mulAntiAut_wordValues_eq_wordValues_inv {G : Type*} [Group G] {α : Type*}
    (γ : MulAntiAut G) (w : FreeGroup α) :
    γ '' Group.wordValues G w = Group.wordValues G w⁻¹ := by
  open scoped Pointwise in
  calc
    (γ : G → G) '' Group.wordValues G w
        = ((mulAntiAutToMulAut γ : G → G) ∘ Inv.inv) '' Group.wordValues G w := by
      refine Set.image_congr fun x _ ↦ ?_
      simp
    _ = (mulAntiAutToMulAut γ : G → G) '' (Inv.inv '' Group.wordValues G w) :=
      Set.image_comp _ _ _
    _ = (mulAntiAutToMulAut γ : G → G) '' (Group.wordValues G w)⁻¹ := by
      rw [Set.image_inv_eq_inv]
    _ = (mulAntiAutToMulAut γ : G → G) '' Group.wordValues G w⁻¹ := by
      rw [wordValues_inv]
    _ = Group.wordValues G w⁻¹ := image_mulAut_wordValues (mulAntiAutToMulAut γ) w⁻¹

/-- For any anti-automorphism `γ` of `G` and word `w : FreeGroup α`, the range of the twisted
word evaluation map `twistedEvalWord γ w` equals `Group.wordValues G w⁻¹`. -/
theorem range_twistedEvalWord_eq_wordValues_inv {G : Type*} [Group G] {α : Type*}
    (γ : MulAntiAut G) (w : FreeGroup α) :
    Set.range (twistedEvalWord γ w) = Group.wordValues G w⁻¹ :=
  (range_twistedEvalWord γ w).trans (image_mulAntiAut_wordValues_eq_wordValues_inv γ w)

/-- A group `G` is chiral iff it is `γ`-chiral for a given anti-automorphism
`γ : MulAntiAut G`. -/
theorem isChiralGroup_iff_isGammaChiralGroup {G : Type*} [Group G] (γ : MulAntiAut G) :
    IsChiralGroup G ↔ IsGammaChiralGroup γ := by
  rw [isChiralGroup_iff_exists_wordValues_ne, isGammaChiralGroup_iff_wordValues]
  simp only [image_mulAntiAut_wordValues_eq_wordValues_inv]

/-- `γ`-chirality of a group `G` does not depend on the anti-automorphism `γ`. -/
theorem isGammaChiralGroup_iff_of_mulAntiAut {G : Type*} [Group G] (γ₁ γ₂ : MulAntiAut G) :
    IsGammaChiralGroup γ₁ ↔ IsGammaChiralGroup γ₂ :=
  (isChiralGroup_iff_isGammaChiralGroup γ₁).symm.trans
    (isChiralGroup_iff_isGammaChiralGroup γ₂)

/-- A group `G` is chiral iff it is `γ`-chiral for some anti-automorphism `γ : MulAntiAut G`. -/
theorem isChiralGroup_iff_exists_isGammaChiralGroup (G : Type*) [Group G] :
    IsChiralGroup G ↔ ∃ γ : MulAntiAut G, IsGammaChiralGroup γ :=
  ⟨fun h ↦ ⟨MulAntiAut.inv G, (isChiralGroup_iff_isGammaChiralGroup (MulAntiAut.inv G)).mp h⟩,
    fun ⟨γ, hγ⟩ ↦ (isChiralGroup_iff_isGammaChiralGroup γ).mpr hγ⟩

/-- A group `G` is chiral iff it is `γ`-chiral for every anti-automorphism `γ : MulAntiAut G`. -/
theorem isChiralGroup_iff_forall_isGammaChiralGroup (G : Type*) [Group G] :
    IsChiralGroup G ↔ ∀ γ : MulAntiAut G, IsGammaChiralGroup γ :=
  ⟨fun h γ ↦ (isChiralGroup_iff_isGammaChiralGroup γ).mp h,
    fun h ↦ (isChiralGroup_iff_isGammaChiralGroup (MulAntiAut.inv G)).mpr
      (h (MulAntiAut.inv G))⟩

/-- Three-way equivalence for groups `G`: `G` is chiral, `G` is `γ`-chiral for some
anti-automorphism `γ`, and `G` is `γ`-chiral for all anti-automorphisms `γ`. -/
theorem isChiralGroup_tfae (G : Type*) [Group G] :
    List.TFAE
      [IsChiralGroup G,
        ∃ γ : MulAntiAut G, IsGammaChiralGroup γ,
        ∀ γ : MulAntiAut G, IsGammaChiralGroup γ] := by
  tfae_have 1 ↔ 2 := isChiralGroup_iff_exists_isGammaChiralGroup G
  tfae_have 1 ↔ 3 := isChiralGroup_iff_forall_isGammaChiralGroup G
  tfae_finish

end GroupChiralityEquivalence

/-! ### 4. Invariance of Weak `γ`-Chirality -/

section WeakChiralityInvariance

/-- Explicit bijection `wordFiber w y ≃ wordFiber w (σ y)` induced by postcomposing valuations
with an automorphism `σ : MulAut G`, valid for every group `G` and alphabet `α`. -/
def wordFiberMulAutEquiv {G : Type*} [Group G] {α : Type*} (σ : MulAut G)
    (w : FreeGroup α) (y : G) :
    wordFiber w y ≃ wordFiber w (σ y) where
  toFun x :=
    ⟨σ ∘ x.1, by
      have h := FreeGroup.map_evalWord σ.toMonoidHom w x.1
      change σ (FreeGroup.evalWord w x.1) = FreeGroup.evalWord w (σ ∘ x.1) at h
      rw [mem_wordFiber_iff, ← h, mem_wordFiber_iff.mp x.2]⟩
  invFun x :=
    ⟨σ.symm ∘ x.1, by
      have h := FreeGroup.map_evalWord σ.symm.toMonoidHom w x.1
      change σ.symm (FreeGroup.evalWord w x.1) = FreeGroup.evalWord w (σ.symm ∘ x.1) at h
      rw [mem_wordFiber_iff, ← h, mem_wordFiber_iff.mp x.2]
      exact σ.symm_apply_apply y⟩
  left_inv x := Subtype.ext (funext fun a ↦ σ.symm_apply_apply (x.1 a))
  right_inv x := Subtype.ext (funext fun a ↦ σ.apply_symm_apply (x.1 a))

/-- Applying `wordFiberMulAutEquiv σ w y` sends `x` to `σ ∘ x`. -/
@[simp]
theorem wordFiberMulAutEquiv_apply {G : Type*} [Group G] {α : Type*} (σ : MulAut G)
    (w : FreeGroup α) (y : G) (x : wordFiber w y) :
    (wordFiberMulAutEquiv σ w y x : α → G) = σ ∘ x :=
  rfl

/-- Applying `(wordFiberMulAutEquiv σ w y).symm` sends `x` to `σ.symm ∘ x`. -/
@[simp]
theorem wordFiberMulAutEquiv_symm_apply {G : Type*} [Group G] {α : Type*} (σ : MulAut G)
    (w : FreeGroup α) (y : G) (x : wordFiber w (σ y)) :
    ((wordFiberMulAutEquiv σ w y).symm x : α → G) = σ.symm ∘ x :=
  rfl

/-- Explicit bijection `twistedWordFiber γ w g ≃ wordFiber w g⁻¹` between the `γ`-twisted fibre
at `g` and the untwisted fibre at `g⁻¹`, valid for every group `G` and alphabet `α`. -/
def twistedWordFiberEquiv {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : G) :
    twistedWordFiber γ w g ≃ wordFiber w g⁻¹ :=
  let e := wordFiberMulAutEquiv (mulAntiAutToMulAut γ) w (γ.symm g)
  have h₁ : twistedWordFiber γ w g = wordFiber w (γ.symm g) :=
    twistedWordFiber_eq_wordFiber_symm γ w g
  have h₂ : wordFiber w ((mulAntiAutToMulAut γ) (γ.symm g)) = wordFiber w g⁻¹ := by
    rw [mulAntiAutToMulAut_apply, MulAntiAut.map_inv, γ.apply_symm_apply]
  { toFun := fun x ↦ ⟨(e ⟨x.1, h₁ ▸ x.2⟩).1, h₂ ▸ (e ⟨x.1, h₁ ▸ x.2⟩).2⟩
    invFun := fun x ↦
      ⟨(e.symm ⟨x.1, h₂.symm ▸ x.2⟩).1, h₁.symm ▸ (e.symm ⟨x.1, h₂.symm ▸ x.2⟩).2⟩
    left_inv := fun x ↦
      Subtype.ext (funext fun a ↦ (mulAntiAutToMulAut γ).symm_apply_apply (x.1 a))
    right_inv := fun x ↦
      Subtype.ext (funext fun a ↦ (mulAntiAutToMulAut γ).apply_symm_apply (x.1 a)) }

/-- Applying `twistedWordFiberEquiv γ w g` sends `x` to `mulAntiAutToMulAut γ ∘ x`. -/
@[simp]
theorem twistedWordFiberEquiv_apply {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : G) (x : twistedWordFiber γ w g) :
    (twistedWordFiberEquiv γ w g x : α → G) = mulAntiAutToMulAut γ ∘ x :=
  rfl

/-- Applying `(twistedWordFiberEquiv γ w g).symm` sends `x` to
`(mulAntiAutToMulAut γ).symm ∘ x`. -/
@[simp]
theorem twistedWordFiberEquiv_symm_apply {G : Type*} [Group G] {α : Type*} (γ : MulAntiAut G)
    (w : FreeGroup α) (g : G) (x : wordFiber w g⁻¹) :
    ((twistedWordFiberEquiv γ w g).symm x : α → G) = (mulAntiAutToMulAut γ).symm ∘ x :=
  rfl

/-- The `γ`-twisted fibre at `g` and the untwisted fibre at `g⁻¹` have the same `Set.ncard` in
every group `G` and over every alphabet `α`. -/
theorem ncard_twistedWordFiber_eq_ncard_wordFiber_inv {G : Type*} [Group G] {α : Type*}
    (γ : MulAntiAut G) (w : FreeGroup α) (g : G) :
    (twistedWordFiber γ w g).ncard = (wordFiber w g⁻¹).ncard := by
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (twistedWordFiberEquiv γ w g)

/-- For a finite group `G` and `w : FreeGroup (Fin d)`, the finite cardinality of the
`γ`-twisted fibre at `g` equals that of the untwisted fibre at `g⁻¹`. -/
theorem card_toFinset_twistedWordFiber_eq {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ : MulAntiAut G) (w : FreeGroup (Fin d)) (g : G) :
    (Set.toFinite (twistedWordFiber γ w g)).toFinset.card =
      (Set.toFinite (wordFiber w g⁻¹)).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card, ← Set.ncard_eq_toFinset_card]
  exact ncard_twistedWordFiber_eq_ncard_wordFiber_inv γ w g

/-- For a finite group `G` and `w : FreeGroup (Fin d)`, the cardinality of the `γ`-twisted
fibre at `g` is independent of the anti-automorphism `γ`. -/
theorem card_toFinset_twistedWordFiber_congr {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ₁ γ₂ : MulAntiAut G) (w : FreeGroup (Fin d)) (g : G) :
    (Set.toFinite (twistedWordFiber γ₁ w g)).toFinset.card =
      (Set.toFinite (twistedWordFiber γ₂ w g)).toFinset.card :=
  (card_toFinset_twistedWordFiber_eq γ₁ w g).trans
    (card_toFinset_twistedWordFiber_eq γ₂ w g).symm

/-- A pair `(G, w)` of a finite group `G` and `w : FreeGroup (Fin d)` is weakly `γ`-chiral iff
it is weakly chiral. -/
theorem isWeaklyGammaChiralPair_iff_isWeaklyChiralPair {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ : MulAntiAut G) (w : FreeGroup (Fin d)) :
    IsWeaklyGammaChiralPair γ w ↔ IsWeaklyChiralPair G w := by
  rw [isWeaklyGammaChiralPair_iff, isWeaklyChiralPair_iff]
  simp only [card_toFinset_twistedWordFiber_eq]

/-- Weak `γ`-chirality of a pair `(G, w)` is independent of the anti-automorphism `γ`. -/
theorem isWeaklyGammaChiralPair_iff_of_mulAntiAut {G : Type*} [Group G] [Finite G] {d : ℕ}
    (γ₁ γ₂ : MulAntiAut G) (w : FreeGroup (Fin d)) :
    IsWeaklyGammaChiralPair γ₁ w ↔ IsWeaklyGammaChiralPair γ₂ w :=
  (isWeaklyGammaChiralPair_iff_isWeaklyChiralPair γ₁ w).trans
    (isWeaklyGammaChiralPair_iff_isWeaklyChiralPair γ₂ w).symm

/-- A finite group `G` is weakly `γ`-chiral iff it is weakly chiral. -/
theorem isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup {G : Type*} [Group G] [Finite G]
    (γ : MulAntiAut G) :
    IsWeaklyGammaChiralGroup γ ↔ IsWeaklyChiralGroup G := by
  simp only [isWeaklyGammaChiralGroup_iff, isWeaklyChiralGroup_iff,
    isWeaklyGammaChiralPair_iff_isWeaklyChiralPair]

/-- Weak `γ`-chirality of a finite group `G` does not depend on the anti-automorphism `γ`. -/
theorem isWeaklyGammaChiralGroup_iff_of_mulAntiAut {G : Type*} [Group G] [Finite G]
    (γ₁ γ₂ : MulAntiAut G) :
    IsWeaklyGammaChiralGroup γ₁ ↔ IsWeaklyGammaChiralGroup γ₂ :=
  (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ₁).trans
    (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ₂).symm

/-- A finite group `G` is weakly chiral iff it is weakly `γ`-chiral for some anti-automorphism
`γ : MulAntiAut G`. -/
theorem isWeaklyChiralGroup_iff_exists_isWeaklyGammaChiralGroup (G : Type*) [Group G] [Finite G] :
    IsWeaklyChiralGroup G ↔ ∃ γ : MulAntiAut G, IsWeaklyGammaChiralGroup γ :=
  ⟨fun h ↦ ⟨MulAntiAut.inv G,
      (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup (MulAntiAut.inv G)).mpr h⟩,
    fun ⟨γ, hγ⟩ ↦ (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ).mp hγ⟩

/-- A finite group `G` is weakly chiral iff it is weakly `γ`-chiral for every anti-automorphism
`γ : MulAntiAut G`. -/
theorem isWeaklyChiralGroup_iff_forall_isWeaklyGammaChiralGroup (G : Type*) [Group G] [Finite G] :
    IsWeaklyChiralGroup G ↔ ∀ γ : MulAntiAut G, IsWeaklyGammaChiralGroup γ :=
  ⟨fun h γ ↦ (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ).mpr h,
    fun h ↦ (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup (MulAntiAut.inv G)).mp
      (h (MulAntiAut.inv G))⟩

/-- Three-way equivalence for finite groups `G`: `G` is weakly chiral, `G` is weakly `γ`-chiral
for some anti-automorphism `γ`, and `G` is weakly `γ`-chiral for all anti-automorphisms `γ`. -/
theorem isWeaklyChiralGroup_tfae (G : Type*) [Group G] [Finite G] :
    List.TFAE
      [IsWeaklyChiralGroup G,
        ∃ γ : MulAntiAut G, IsWeaklyGammaChiralGroup γ,
        ∀ γ : MulAntiAut G, IsWeaklyGammaChiralGroup γ] := by
  tfae_have 1 ↔ 2 := isWeaklyChiralGroup_iff_exists_isWeaklyGammaChiralGroup G
  tfae_have 1 ↔ 3 := isWeaklyChiralGroup_iff_forall_isWeaklyGammaChiralGroup G
  tfae_finish

/-- Every chiral finite group is weakly chiral. -/
theorem IsChiralGroup.isWeaklyChiralGroup {G : Type*} [Group G] [Finite G]
    (h : IsChiralGroup G) : IsWeaklyChiralGroup G := by
  rw [isChiralGroup_iff] at h
  obtain ⟨d, w, hnot⟩ := h
  push Not at hnot
  obtain ⟨g, hg_mem, hg_inv_not⟩ := hnot
  refine ⟨d, w, g, ?_⟩
  obtain ⟨x, hx⟩ := hg_mem
  have hpos : 0 < (Set.toFinite (wordFiber w g)).toFinset.card :=
    Finset.card_pos.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
  have hzero : (Set.toFinite (wordFiber w g⁻¹)).toFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.Finite.mem_toFinset, mem_wordFiber_iff] at hy
    exact hg_inv_not ⟨y, hy⟩
  omega

/-- Every `γ`-chiral finite group is weakly `γ`-chiral. -/
theorem IsGammaChiralGroup.isWeaklyGammaChiralGroup {G : Type*} [Group G] [Finite G]
    {γ : MulAntiAut G} (h : IsGammaChiralGroup γ) : IsWeaklyGammaChiralGroup γ :=
  (isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ).mpr
    ((isChiralGroup_iff_isGammaChiralGroup γ).mpr h).isWeaklyChiralGroup

/-- The combination of `γ`-achirality and weak `γ`-chirality for a finite group `G` is
invariant across all anti-automorphisms `γ : MulAntiAut G` (and equivalent to ordinary achirality
and weak chirality). -/
theorem not_isGammaChiralGroup_and_isWeaklyGammaChiralGroup_iff {G : Type*} [Group G] [Finite G]
    (γ : MulAntiAut G) :
    (¬ IsGammaChiralGroup γ ∧ IsWeaklyGammaChiralGroup γ) ↔
      (¬ IsChiralGroup G ∧ IsWeaklyChiralGroup G) := by
  rw [← isChiralGroup_iff_isGammaChiralGroup γ,
    isWeaklyGammaChiralGroup_iff_isWeaklyChiralGroup γ]

end WeakChiralityInvariance

end Papers.arxiv_2311_12899
