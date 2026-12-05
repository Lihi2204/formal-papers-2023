module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayberk Tosun, Martín Hötzel Escardó, "Patch
   Locale of a Spectral Locale in Univalent Type Theory", arXiv:2301.04728 (v1),
   https://arxiv.org/abs/2301.04728v1, DOI: https://doi.org/10.46298/entics.10808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04728.BasesAndSpectral

import Mathlib.Data.Finset.Lattice.Fold

/-!
# The Clopen Boolean Subalgebra, Extension Lemma, and Constructive DNF/CNF Normal Form

Formalizes the algebraic and order-theoretic engine underlying Subsection 7.2 of Tosun and Escardó,
*Patch Locale of a Spectral Locale in Univalent Type Theory* (`arXiv:2301.04728v1`): the Boolean
algebra of clopen elements of a frame, the extension lemma (`lem:extension`) for bounded lattice
homomorphisms from an embedded Boolean algebra containing all compact opens, and the constructive
DNF/CNF normal-form monotonicity transfer theorem used to define the free Boolean extension of a
distributive lattice homomorphism.

## Main declarations

- `ClopenSubalgebra`: the Boolean algebra of clopen elements of a frame `L`, together with its
  canonical bounded lattice embedding `ClopenSubalgebra.coeHom`.
- `exists_compact_le_sup`: compact binary-join factorization in compactly generated frames.
- `extensionFrameHom`, `extensionFrameHom_apply`, `extensionFrameHom_comp`,
  `existsUnique_frameHom_extension`, `existsUnique_frameHom_extension_of_isSpectralFrame`: unique
  frame homomorphism extension of a bounded lattice homomorphism from an embedded Boolean algebra
  containing all compact opens (`lem:extension`).
- `dnfEval`, `listInf`, `dnfEval_listInf`, `cnfClauses`, `cnfEval`, `dnfEval_eq_cnfEval`,
  `dnfEval_mono_of_orderReflecting`: constructive DNF/CNF normal form and order-reflection transfer
  proving well-definedness of the clopen patch extension map.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`):
  - `subsec:universal` (`lem:extension`): `exists_compact_le_sup`, `extensionFrameHom`,
    `existsUnique_frameHom_extension`, `existsUnique_frameHom_extension_of_isSpectralFrame`.
  - `subsec:universal` (`thm:main`, algebraic normal-form engine): `ClopenSubalgebra`, `dnfEval`,
    `listInf`, `cnfClauses`, `cnfEval`, `dnfEval_eq_cnfEval`, `dnfEval_mono_of_orderReflecting`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open Order

/-! ### Boolean algebra of clopen elements -/

/-- The Boolean algebra of clopen (complemented) elements of a frame `L`. -/
structure ClopenSubalgebra (L : Type*) [Order.Frame L] where
  /-- The underlying open of `L`. -/
  val : L
  /-- Proof that `val` is clopen (`Order.RatherBelow val val`). -/
  isClopen : IsClopen val

namespace ClopenSubalgebra

section Instances

variable {L : Type*} [Order.Frame L]

theorem val_injective : Function.Injective (val : ClopenSubalgebra L → L) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ rfl; rfl

@[ext] lemma ext {a b : ClopenSubalgebra L} (h : a.val = b.val) : a = b :=
  val_injective h

instance instPartialOrder : PartialOrder (ClopenSubalgebra L) :=
  PartialOrder.lift val val_injective

@[simp] lemma le_iff {a b : ClopenSubalgebra L} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

instance instTop : Top (ClopenSubalgebra L) := ⟨⟨⊤, isClopen_top⟩⟩
instance instBot : Bot (ClopenSubalgebra L) := ⟨⟨⊥, isClopen_bot⟩⟩
instance instMax : Max (ClopenSubalgebra L) :=
  ⟨fun a b ↦ ⟨a.val ⊔ b.val, a.isClopen.sup b.isClopen⟩⟩
instance instMin : Min (ClopenSubalgebra L) :=
  ⟨fun a b ↦ ⟨a.val ⊓ b.val, a.isClopen.inf b.isClopen⟩⟩
instance instCompl : Compl (ClopenSubalgebra L) := ⟨fun a ↦ ⟨a.valᶜ, a.isClopen.compl.1⟩⟩

@[simp] lemma top_val : (⊤ : ClopenSubalgebra L).val = ⊤ := rfl
@[simp] lemma bot_val : (⊥ : ClopenSubalgebra L).val = ⊥ := rfl
@[simp] lemma sup_val (a b : ClopenSubalgebra L) : (a ⊔ b).val = a.val ⊔ b.val := rfl
@[simp] lemma inf_val (a b : ClopenSubalgebra L) : (a ⊓ b).val = a.val ⊓ b.val := rfl
@[simp] lemma compl_val (a : ClopenSubalgebra L) : aᶜ.val = a.valᶜ := rfl

instance instDistribLattice : DistribLattice (ClopenSubalgebra L) :=
  val_injective.distribLattice val .rfl .rfl sup_val inf_val

instance instBooleanAlgebra : BooleanAlgebra (ClopenSubalgebra L) where
  __ := instDistribLattice
  compl := (·ᶜ)
  top := ⊤
  bot := ⊥
  le_top _ := le_top
  bot_le _ := bot_le
  inf_compl_le_bot a := inf_compl_eq_bot.le
  top_le_sup_compl a := by
    change ⊤ ≤ a.val ⊔ a.valᶜ
    rw [sup_comm, (isClopen_iff_compl_sup a.val).mp a.isClopen]

/-- The canonical bounded lattice embedding `ClopenSubalgebra L → L`. -/
def coeHom : BoundedLatticeHom (ClopenSubalgebra L) L where
  toFun := val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, grind =] lemma coeHom_apply (a : ClopenSubalgebra L) : coeHom a = a.val := rfl

theorem coeHom_injective : Function.Injective (coeHom (L := L)) := val_injective

end Instances

end ClopenSubalgebra

/-! ### Extension lemma (`lem:extension`) -/

section ExtensionLemma

variable {L L' B : Type*} [Order.Frame L] [Order.Frame L'] [BooleanAlgebra B]

/-- In a compactly generated frame, every compact open below a binary join `x ⊔ y` lies below
`c₁ ⊔ c₂` for compact opens `c₁ ≤ x` and `c₂ ≤ y`. -/
theorem exists_compact_le_sup [IsCompactlyGenerated L] {c x y : L}
    (hc : IsCompactElement c) (hle : c ≤ x ⊔ y) :
    ∃ c₁ c₂ : L, IsCompactElement c₁ ∧ IsCompactElement c₂ ∧ c₁ ≤ x ∧ c₂ ≤ y ∧ c ≤ c₁ ⊔ c₂ := by
  let S₁ : Set L := {a : L | IsCompactElement a ∧ a ≤ x}
  let S₂ : Set L := {b : L | IsCompactElement b ∧ b ≤ y}
  let D : Set L := {d : L | ∃ a ∈ S₁, ∃ b ∈ S₂, d = a ⊔ b}
  have hD_ne : D.Nonempty := ⟨⊥, ⊥, ⟨by simp, bot_le⟩, ⊥, ⟨by simp, bot_le⟩, by simp⟩
  have hD_dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨a₁, ⟨ha₁c, ha₁x⟩, b₁, ⟨hb₁c, hb₁y⟩, rfl⟩
      _ ⟨a₂, ⟨ha₂c, ha₂x⟩, b₂, ⟨hb₂c, hb₂y⟩, rfl⟩
    refine ⟨(a₁ ⊔ a₂) ⊔ (b₁ ⊔ b₂),
      ⟨a₁ ⊔ a₂, ⟨ha₁c.sup ha₂c, sup_le ha₁x ha₂x⟩,
       b₁ ⊔ b₂, ⟨hb₁c.sup hb₂c, sup_le hb₁y hb₂y⟩, rfl⟩,
      sup_le_sup le_sup_left le_sup_left, sup_le_sup le_sup_right le_sup_right⟩
  have hxy : x ⊔ y ≤ sSup D := by
    refine sup_le ?_ ?_
    · rw [← sSup_compact_le_eq x]
      exact sSup_le fun a ha ↦ le_sSup ⟨a, ha, ⊥, ⟨by simp, bot_le⟩, (sup_bot_eq a).symm⟩
    · rw [← sSup_compact_le_eq y]
      exact sSup_le fun b hb ↦ le_sSup ⟨⊥, ⟨by simp, bot_le⟩, b, hb, (bot_sup_eq b).symm⟩
  obtain ⟨_, ⟨a, ⟨hac, hax⟩, b, ⟨hbc, hby⟩, rfl⟩, hcab⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le c).mp hc D hD_ne hD_dir (hle.trans hxy)
  exact ⟨a, b, hac, hbc, hax, hby, hcab⟩

private lemma boundedLatticeHom_le_iff_of_injective (η : BoundedLatticeHom B L)
    (hη_inj : Function.Injective η) {a b : B} : η a ≤ η b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono η h⟩
  have hinf : η (a ⊓ b) = η a := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (hη_inj hinf)

private lemma isCompactElement_boundedLatticeHom_of_isCompactFrame
    (hL_comp : IsCompactFrame L) (η : BoundedLatticeHom B L) (b : B) :
    IsCompactElement (η b) := by
  have hcl : IsClopen (η b) := by
    rw [isClopen_iff_exists_isCompl]
    exact ⟨η bᶜ, IsCompl.of_eq (by rw [← map_inf, inf_compl_eq_bot, map_bot])
      (by rw [← map_sup, sup_compl_eq_top, map_top])⟩
  exact (wayBelow_self_iff_isCompactElement).mp (ratherBelow_implies_wayBelow hL_comp hcl)

/-- Extension of a bounded lattice homomorphism `h : BoundedLatticeHom B L'` along an injective
bounded lattice embedding `η : BoundedLatticeHom B L` from a Boolean algebra `B` containing all
compact opens of a compact, compactly generated frame `L`. -/
def extensionFrameHom (hL_comp : IsCompactFrame L) [IsCompactlyGenerated L]
    (η : BoundedLatticeHom B L) (hη_inj : Function.Injective η)
    (hη_comp : ∀ c : L, IsCompactElement c → ∃ b : B, η b = c)
    (h : BoundedLatticeHom B L') : FrameHom L L' :=
  let f : L → L' := fun x ↦ ⨆ (b : B) (_ : η b ≤ x), h b
  have hf_mono : Monotone f := fun _ _ hxy ↦
    iSup₂_le fun b hbx ↦ le_iSup₂ (f := fun b' (_ : η b' ≤ _) ↦ h b') b (hbx.trans hxy)
  have hf_bot : f ⊥ = ⊥ := by
    refine le_antisymm (iSup₂_le fun b hb ↦ ?_) bot_le
    have hbe : η b = η ⊥ := by rw [map_bot]; exact le_bot_iff.mp hb
    rw [hη_inj hbe, map_bot]
  have hf_sup : ∀ x y : L, f (x ⊔ y) = f x ⊔ f y := fun x y ↦ by
    refine le_antisymm ?_ (sup_le (hf_mono le_sup_left) (hf_mono le_sup_right))
    refine iSup₂_le fun b hble ↦ ?_
    have hbc : IsCompactElement (η b) :=
      isCompactElement_boundedLatticeHom_of_isCompactFrame hL_comp η b
    obtain ⟨c₁, c₂, hc₁, hc₂, hx, hy, hbc₁₂⟩ := exists_compact_le_sup hbc hble
    obtain ⟨b₁, rfl⟩ := hη_comp c₁ hc₁
    obtain ⟨b₂, rfl⟩ := hη_comp c₂ hc₂
    have hb_le : b ≤ b₁ ⊔ b₂ :=
      (boundedLatticeHom_le_iff_of_injective η hη_inj).mp (by rw [map_sup]; exact hbc₁₂)
    calc h b ≤ h (b₁ ⊔ b₂) := OrderHomClass.mono h hb_le
      _ = h b₁ ⊔ h b₂ := map_sup h b₁ b₂
      _ ≤ f x ⊔ f y := sup_le_sup
        (le_iSup₂ (f := fun b' (_ : η b' ≤ x) ↦ h b') b₁ hx)
        (le_iSup₂ (f := fun b' (_ : η b' ≤ y) ↦ h b') b₂ hy)
  have hf_dir : ∀ D : Set L, D.Nonempty → DirectedOn (· ≤ ·) D → f (sSup D) = sSup (f '' D) := by
    intro D hD_ne hD_dir
    refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hde⟩ ↦ hde ▸ hf_mono (le_sSup hd))
    refine iSup₂_le fun b hb ↦ ?_
    have hbc : IsCompactElement (η b) :=
      isCompactElement_boundedLatticeHom_of_isCompactFrame hL_comp η b
    obtain ⟨d, hd, hbd⟩ := (isCompactElement_iff_le_of_directed_sSup_le (η b)).mp
      hbc D hD_ne hD_dir hb
    exact (le_iSup₂ (f := fun b' (_ : η b' ≤ d) ↦ h b') b hbd).trans (le_sSup ⟨d, hd, rfl⟩)
  { toFun := f
    map_top' := by
      refine le_antisymm le_top ?_
      have h1 : h ⊤ ≤ f ⊤ := le_iSup₂ (f := fun b (_ : η b ≤ ⊤) ↦ h b) ⊤ le_top
      rwa [map_top] at h1
    map_inf' := fun x y ↦ by
      refine le_antisymm (le_inf (hf_mono inf_le_left) (hf_mono inf_le_right)) ?_
      change (⨆ (b₁ : B) (_ : η b₁ ≤ x), h b₁) ⊓ (⨆ (b₂ : B) (_ : η b₂ ≤ y), h b₂) ≤ f (x ⊓ y)
      rw [iSup_inf_eq]
      refine iSup_le fun b₁ ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hb₁ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun b₂ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hb₂ ↦ ?_
      rw [← map_inf h b₁ b₂]
      refine le_iSup₂ (f := fun b (_ : η b ≤ x ⊓ y) ↦ h b) (b₁ ⊓ b₂) ?_
      rw [map_inf]
      exact inf_le_inf hb₁ hb₂
    map_sSup' := fun S ↦ by
      classical
      let D : Set L := {d : L | ∃ F : Finset L, ↑F ⊆ S ∧ d = F.sup id}
      have hD_ne : D.Nonempty := ⟨⊥, ∅, by simp⟩
      have hD_dir : DirectedOn (· ≤ ·) D := by
        rintro _ ⟨F₁, h₁, rfl⟩ _ ⟨F₂, h₂, rfl⟩
        refine ⟨(F₁ ∪ F₂).sup id, ⟨F₁ ∪ F₂, ?_, rfl⟩,
          Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
        rw [Finset.coe_union]
        exact Set.union_subset h₁ h₂
      have hS_eq : sSup S = sSup D := by
        refine le_antisymm (sSup_le fun s hs ↦ le_sSup ⟨{s}, by simpa using hs, by simp⟩)
          (sSup_le fun _ ⟨F, hFS, hFd⟩ ↦ hFd ▸ Finset.sup_le fun a ha ↦ le_sSup (hFS ha))
      have hf_finset : ∀ F : Finset L, f (F.sup id) = F.sup f := by
        intro F
        induction F using Finset.induction_on with
        | empty => simpa using hf_bot
        | @insert a s _ ih =>
          rw [Finset.sup_insert, Finset.sup_insert, id_eq, hf_sup, ih]
      refine le_antisymm ?_ (sSup_le fun _ ⟨s, hs, hse⟩ ↦ hse ▸ hf_mono (le_sSup hs))
      rw [hS_eq, hf_dir D hD_ne hD_dir]
      refine sSup_le fun _ ⟨_, ⟨F, hFS, rfl⟩, hde⟩ ↦ hde ▸ ?_
      rw [hf_finset F]
      exact Finset.sup_le fun a ha ↦ le_sSup ⟨a, hFS ha, rfl⟩ }

/-- Pointwise evaluation formula for `extensionFrameHom`. -/
theorem extensionFrameHom_apply (hL_comp : IsCompactFrame L) [IsCompactlyGenerated L]
    (η : BoundedLatticeHom B L) (hη_inj : Function.Injective η)
    (hη_comp : ∀ c : L, IsCompactElement c → ∃ b : B, η b = c)
    (h : BoundedLatticeHom B L') (x : L) :
    extensionFrameHom hL_comp η hη_inj hη_comp h x = ⨆ (b : B) (_ : η b ≤ x), h b := rfl

/-- `extensionFrameHom` extends `h` along `η`. -/
@[simp, grind =]
theorem extensionFrameHom_comp (hL_comp : IsCompactFrame L) [IsCompactlyGenerated L]
    (η : BoundedLatticeHom B L) (hη_inj : Function.Injective η)
    (hη_comp : ∀ c : L, IsCompactElement c → ∃ b : B, η b = c)
    (h : BoundedLatticeHom B L') (b : B) :
    extensionFrameHom hL_comp η hη_inj hη_comp h (η b) = h b := by
  rw [extensionFrameHom_apply]
  refine le_antisymm (iSup₂_le fun b' hb' ↦
    OrderHomClass.mono h ((boundedLatticeHom_le_iff_of_injective η hη_inj).mp hb')) ?_
  exact le_iSup₂ (f := fun b' (_ : η b' ≤ η b) ↦ h b') b le_rfl

/-- Extension lemma: for any compact, compactly generated frame `L`, frame `L'`, and Boolean
algebra `B` embedded via `η : BoundedLatticeHom B L` containing all compact opens of `L`, every
bounded lattice homomorphism `h : BoundedLatticeHom B L'` extends uniquely to a frame homomorphism
`g : FrameHom L L'` satisfying `∀ b, g (η b) = h b`. -/
theorem existsUnique_frameHom_extension (hL_comp : IsCompactFrame L) [IsCompactlyGenerated L]
    (η : BoundedLatticeHom B L) (hη_inj : Function.Injective η)
    (hη_comp : ∀ c : L, IsCompactElement c → ∃ b : B, η b = c)
    (h : BoundedLatticeHom B L') :
    ∃! g : FrameHom L L', ∀ b : B, g (η b) = h b := by
  refine ⟨extensionFrameHom hL_comp η hη_inj hη_comp h,
    extensionFrameHom_comp hL_comp η hη_inj hη_comp h, fun g hg ↦ ?_⟩
  ext x
  have hx : x = ⨆ (b : B) (_ : η b ≤ x), η b := by
    refine le_antisymm ?_ (iSup₂_le fun _ hb ↦ hb)
    conv_lhs => rw [← sSup_compact_le_eq x]
    refine sSup_le fun c ⟨hc, hcx⟩ ↦ ?_
    obtain ⟨b, rfl⟩ := hη_comp c hc
    exact le_iSup₂ (f := fun b' (_ : η b' ≤ x) ↦ η b') b hcx
  conv_lhs => rw [hx]
  rw [extensionFrameHom_apply, map_iSup]
  refine iSup_congr fun b ↦ ?_
  rw [map_iSup]
  exact iSup_congr fun _ ↦ hg b

/-- Spectral-frame specialization of the extension lemma (`lem:extension`). -/
theorem existsUnique_frameHom_extension_of_isSpectralFrame
    (hL : IsSpectralFrame L)
    (η : BoundedLatticeHom B L) (hη_inj : Function.Injective η)
    (hη_comp : ∀ c : L, IsCompactElement c → ∃ b : B, η b = c)
    (h : BoundedLatticeHom B L') :
    ∃! g : FrameHom L L', ∀ b : B, g (η b) = h b := by
  have : IsCompactlyGenerated L := hL.isCompactlyGenerated
  exact existsUnique_frameHom_extension hL.isCompactFrame η hη_inj hη_comp h

end ExtensionLemma

/-! ### Constructive DNF/CNF normal form for the free Boolean extension -/

section FreeBooleanDNF

variable {K ℬ ℬ₁ ℬ₂ : Type*}
variable [DistribLattice K] [BoundedOrder K]
variable [BooleanAlgebra ℬ] [BooleanAlgebra ℬ₁] [BooleanAlgebra ℬ₂]

/-- Evaluate a list of pairs `(a, b) : K × K` as a disjunctive normal form
`⨆_{(a, b) ∈ l} (φ a ⊓ (φ b)ᶜ)` in a Boolean algebra `ℬ`. -/
def dnfEval (φ : BoundedLatticeHom K ℬ) (l : List (K × K)) : ℬ :=
  l.foldr (fun p x ↦ (φ p.1 ⊓ (φ p.2)ᶜ) ⊔ x) ⊥

@[simp] lemma dnfEval_nil (φ : BoundedLatticeHom K ℬ) : dnfEval φ [] = ⊥ := rfl

@[simp] lemma dnfEval_cons (φ : BoundedLatticeHom K ℬ) (p : K × K) (l : List (K × K)) :
    dnfEval φ (p :: l) = (φ p.1 ⊓ (φ p.2)ᶜ) ⊔ dnfEval φ l := rfl

@[simp] lemma dnfEval_append (φ : BoundedLatticeHom K ℬ) (l₁ l₂ : List (K × K)) :
    dnfEval φ (l₁ ++ l₂) = dnfEval φ l₁ ⊔ dnfEval φ l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih => simp [ih, sup_assoc]

/-- Pairwise meet of two DNF lists, satisfying `dnfEval φ (listInf l₁ l₂) = dnfEval φ l₁ ⊓
dnfEval φ l₂`. -/
def listInf (l₁ l₂ : List (K × K)) : List (K × K) :=
  l₁.flatMap fun p ↦ l₂.map fun q ↦ (p.1 ⊓ q.1, p.2 ⊔ q.2)

theorem dnfEval_listInf (φ : BoundedLatticeHom K ℬ) (l₁ l₂ : List (K × K)) :
    dnfEval φ (listInf l₁ l₂) = dnfEval φ l₁ ⊓ dnfEval φ l₂ := by
  induction l₁ with
  | nil => simp [listInf]
  | cons p l₁ ih =>
    have hmap : ∀ l : List (K × K),
        dnfEval φ (l.map fun q ↦ (p.1 ⊓ q.1, p.2 ⊔ q.2)) = (φ p.1 ⊓ (φ p.2)ᶜ) ⊓ dnfEval φ l := by
      intro l
      induction l with
      | nil => simp
      | cons q l ihl =>
        simp only [List.map_cons, dnfEval_cons, ihl, map_inf, map_sup, compl_sup, inf_sup_left]
        congr 1
        ac_rfl
    simp only [listInf, List.flatMap_cons, dnfEval_append, dnfEval_cons, hmap, inf_sup_right]
    rw [← listInf, ih]

/-- Dual conjunctive normal form clause list for a DNF list `l : List (K × K)`. -/
def cnfClauses : List (K × K) → List (K × K)
  | [] => [(⊥, ⊤)]
  | p :: l =>
    (cnfClauses l).map (fun q ↦ (p.1 ⊔ q.1, q.2)) ++
      (cnfClauses l).map (fun q ↦ (q.1, p.2 ⊓ q.2))

/-- Evaluate a list of clauses `(u, v) : K × K` as a conjunctive normal form
`⨅_{(u, v) ∈ l} (φ u ⊔ (φ v)ᶜ)` in a Boolean algebra `ℬ`. -/
def cnfEval (φ : BoundedLatticeHom K ℬ) (l : List (K × K)) : ℬ :=
  l.foldr (fun q x ↦ (φ q.1 ⊔ (φ q.2)ᶜ) ⊓ x) ⊤

@[simp] lemma cnfEval_nil (φ : BoundedLatticeHom K ℬ) : cnfEval φ [] = ⊤ := rfl

@[simp] lemma cnfEval_cons (φ : BoundedLatticeHom K ℬ) (q : K × K) (l : List (K × K)) :
    cnfEval φ (q :: l) = (φ q.1 ⊔ (φ q.2)ᶜ) ⊓ cnfEval φ l := rfl

@[simp] lemma cnfEval_append (φ : BoundedLatticeHom K ℬ) (l₁ l₂ : List (K × K)) :
    cnfEval φ (l₁ ++ l₂) = cnfEval φ l₁ ⊓ cnfEval φ l₂ := by
  induction l₁ with
  | nil => simp
  | cons q l₁ ih => simp [ih, inf_assoc]

/-- Exact equivalence between `dnfEval φ l` and `cnfEval φ (cnfClauses l)` for any bounded lattice
homomorphism `φ : BoundedLatticeHom K ℬ` into a Boolean algebra `ℬ`. -/
theorem dnfEval_eq_cnfEval (φ : BoundedLatticeHom K ℬ) (l : List (K × K)) :
    dnfEval φ l = cnfEval φ (cnfClauses l) := by
  induction l with
  | nil => simp [cnfClauses]
  | cons p l ih =>
    have hmap1 : ∀ cs : List (K × K),
        cnfEval φ (cs.map fun q ↦ (p.1 ⊔ q.1, q.2)) = φ p.1 ⊔ cnfEval φ cs := by
      intro cs
      induction cs with
      | nil => simp
      | cons q cs ihc =>
        simp only [List.map_cons, cnfEval_cons, ihc, map_sup, sup_inf_left, sup_assoc]
    have hmap2 : ∀ cs : List (K × K),
        cnfEval φ (cs.map fun q ↦ (q.1, p.2 ⊓ q.2)) = (φ p.2)ᶜ ⊔ cnfEval φ cs := by
      intro cs
      induction cs with
      | nil => simp
      | cons q cs ihc =>
        simp only [List.map_cons, cnfEval_cons, ihc, map_inf, compl_inf, sup_inf_left]
        congr 1
        ac_rfl
    rw [dnfEval_cons, ih, sup_inf_right, cnfClauses, cnfEval_append, hmap1, hmap2]

private lemma le_cnfEval_iff (φ : BoundedLatticeHom K ℬ) (x : ℬ) (l : List (K × K)) :
    x ≤ cnfEval φ l ↔ ∀ q ∈ l, x ≤ φ q.1 ⊔ (φ q.2)ᶜ := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [cnfEval_cons, le_inf_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma inf_compl_le_sup_compl_iff {a b u v : ℬ} :
    a ⊓ bᶜ ≤ u ⊔ vᶜ ↔ a ⊓ v ≤ u ⊔ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a ⊓ v = (a ⊓ v) ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = ((a ⊓ v) ⊓ b) ⊔ ((a ⊓ bᶜ) ⊓ v) := by rw [inf_sup_left]; congr 1; ac_rfl
      _ ≤ b ⊔ ((u ⊔ vᶜ) ⊓ v) := sup_le_sup inf_le_right (inf_le_inf_right v h)
      _ = b ⊔ (u ⊓ v) := by rw [inf_sup_right, compl_inf_eq_bot, sup_bot_eq]
      _ ≤ u ⊔ b := by rw [sup_comm]; exact sup_le_sup_right inf_le_left b
  · calc a ⊓ bᶜ = (a ⊓ bᶜ) ⊓ (v ⊔ vᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = ((a ⊓ v) ⊓ bᶜ) ⊔ ((a ⊓ bᶜ) ⊓ vᶜ) := by rw [inf_sup_left]; congr 1; ac_rfl
      _ ≤ ((u ⊔ b) ⊓ bᶜ) ⊔ vᶜ := sup_le_sup (inf_le_inf_right bᶜ h) inf_le_right
      _ = (u ⊓ bᶜ) ⊔ vᶜ := by rw [inf_sup_right, inf_compl_eq_bot, sup_bot_eq]
      _ ≤ u ⊔ vᶜ := sup_le_sup_right inf_le_left vᶜ

/-- Monotonicity transfer for DNF expressions: if `φ₁ : BoundedLatticeHom K ℬ₁` is
order-reflecting, then `dnfEval φ₁ l₁ ≤ dnfEval φ₁ l₂` implies `dnfEval φ₂ l₁ ≤ dnfEval φ₂ l₂`
for any bounded lattice homomorphism `φ₂ : BoundedLatticeHom K ℬ₂`. -/
theorem dnfEval_mono_of_orderReflecting
    (φ₁ : BoundedLatticeHom K ℬ₁) (hφ₁ : ∀ a b : K, φ₁ a ≤ φ₁ b → a ≤ b)
    (φ₂ : BoundedLatticeHom K ℬ₂) {l₁ l₂ : List (K × K)}
    (hle : dnfEval φ₁ l₁ ≤ dnfEval φ₁ l₂) :
    dnfEval φ₂ l₁ ≤ dnfEval φ₂ l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rw [dnfEval_cons, sup_le_iff] at hle ⊢
    refine ⟨?_, ih hle.2⟩
    rw [dnfEval_eq_cnfEval, le_cnfEval_iff] at hle ⊢
    intro q hq
    have h1 := hle.1 q hq
    rw [inf_compl_le_sup_compl_iff, ← map_inf, ← map_sup] at h1 ⊢
    exact OrderHomClass.mono φ₂ (hφ₁ _ _ h1)

end FreeBooleanDNF

end Papers.arxiv_2301_04728
