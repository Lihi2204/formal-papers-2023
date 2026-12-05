module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Semigroups
   of transformations whose characters belong to a given semigroup", arXiv:2310.19414,
   https://arxiv.org/abs/2310.19414. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.UnitRegular
public import Papers.arxiv_2310_19414.Basic

/-!
# Green's Relations on Partition-Preserving Transformation Semigroups

Characterization of Green's relations $\mathcal{L}$, $\mathcal{R}$, $\mathcal{D}$, and
$\mathcal{J}$ on $T(X, \mathcal{P})$ and $T_{\mathbb{S}(I)}(X, \mathcal{P})$ for a submonoid
$\mathbb{S}(I) \le (\mathrm{End}(I))^{\mathrm{op}}$, together with the full transformation monoid
summary on $(\mathrm{End}(X))^{\mathrm{op}}$, $E$-preserving maps, and a separation witness.

## Main declarations

- `endOp_green_characterizations`: summary of Green's relations $\mathcal{L}$,
  $\mathcal{R}$, $\mathcal{J}$, and $\mathcal{D}$ on $(\mathrm{End}(X))^{\mathrm{op}}$.
- `greenLLE_charSubmonoid_iff`, `greenL_charSubmonoid_iff`,
  `Papers.arxiv_2310_19414.greenL_equivPreserving_iff_exists_block_subset`: characterizations of
  $\le_{\mathcal{L}}$ and $\mathcal{L}$ on $T_{\mathbb{S}(I)}(X, \mathcal{P})$ and
  $T(X, \mathcal{P})$.
- `greenRLE_charSubmonoid_iff`, `greenR_charSubmonoid_iff`,
  `Papers.arxiv_2310_19414.greenR_equivPreserving_iff_ker_char_and_ker`: characterizations of
  $\le_{\mathcal{R}}$ and $\mathcal{R}$ on $T_{\mathbb{S}(I)}(X, \mathcal{P})$ and
  $T(X, \mathcal{P})$.
- `Papers.arxiv_2310_19414.greenLLE_charHom_map`, `Papers.arxiv_2310_19414.greenL_charHom_map`,
  `Papers.arxiv_2310_19414.greenRLE_charHom_map`, `Papers.arxiv_2310_19414.greenR_charHom_map`,
  `greenLLE_charMonoidHom_map`, `greenL_charMonoidHom_map`,
  `greenRLE_charMonoidHom_map`, `greenR_charMonoidHom_map`: preservation of
  $\mathcal{L}$ and $\mathcal{R}$ along `charHom` and `charMonoidHom`.
- `Papers.arxiv_2310_19414.kerClassesMeet`, `Papers.arxiv_2310_19414.kerClassesMeet_def`,
  `Papers.arxiv_2310_19414.mem_kerClassesMeet_iff`,
  `Papers.arxiv_2310_19414.kerClassesMeet_univ`, `Papers.arxiv_2310_19414.greenD_charSubmonoid_iff`,
  `greenD_equivPreserving_iff`: kernel-class intersection sets $\pi_A(f)$ and
  characterizations of $\mathcal{D}$ on $T_{\mathbb{S}(I)}(X, \mathcal{P})$ and $T(X, \mathcal{P})$.
- `greenJLE_charSubmonoid_iff`, `greenJ_charSubmonoid_iff`,
  `IsRelPreservingOn`, `isRelPreservingOn_iff_block_subset`,
  `IsRelPreservingTo`, `isRelPreservingTo_iff_block_subset`,
  `Papers.arxiv_2310_19414.greenJ_equivPreserving_iff`: characterizations of $\le_{\mathcal{J}}$ and
  $\mathcal{J}$ on $T_{\mathbb{S}(I)}(X, \mathcal{P})$ and $T(X, \mathcal{P})$, and $E$-preserving
  maps.
- `Papers.arxiv_2310_19414.fin4TwoBlock`, `Papers.arxiv_2310_19414.fin4TwoBlockPartition`,
  `Papers.arxiv_2310_19414.fin4Swap`,
  `Papers.arxiv_2310_19414.fin4SwapSubmonoid`,
  `Papers.arxiv_2310_19414.exists_greenD_not_greenL_not_greenR_fin4TwoBlock`:
  concrete separation witness on `Fin 4` showing $\mathcal{D}$ does not imply $\mathcal{L}$ or
  $\mathcal{R}$ in $T_{\mathbb{S}(I)}(X, \mathcal{P})$.

## Source correspondence

- `main.tex` (Section 5):
  - Theorem `\label{green-Tx}`: `endOp_green_characterizations`
  - Lemma `\label{l-lemma}`: `greenLLE_charSubmonoid_iff`
  - Theorem `\label{l-green}`: `greenL_charSubmonoid_iff`
  - Section 5 Proposition (Pei/Sarkar–Singh $\mathcal{L}$ on $T(X, \mathcal{P})$):
    `greenL_equivPreserving_iff_exists_block_subset`
  - Lemma `\label{r-lemma}`: `greenRLE_charSubmonoid_iff`
  - Theorem `\label{r-green}`: `greenR_charSubmonoid_iff`
  - Section 5 Corollary ($\mathcal{R}$ on $T(X, \mathcal{P})$):
    `greenR_equivPreserving_iff_ker_char_and_ker`
  - Lemma `\label{k-bg-k-sm}`: `greenLLE_charHom_map`, `greenL_charHom_map`,
    `greenRLE_charHom_map`, `greenR_charHom_map`, `greenLLE_charMonoidHom_map`,
    `greenL_charMonoidHom_map`, `greenRLE_charMonoidHom_map`, `greenR_charMonoidHom_map`
  - Theorem `\label{d-green}`: `kerClassesMeet`, `greenD_charSubmonoid_iff`
  - Section 5 Proposition ($\mathcal{D}$ on $T(X, \mathcal{P})$): `greenD_equivPreserving_iff`
  - Lemma `\label{j-lemma}`: `greenJLE_charSubmonoid_iff`
  - Theorem `\label{j-green}`: `greenJ_charSubmonoid_iff`
  - Section 5 $E$-preserving maps and Proposition ($\mathcal{J}$ on $T(X, \mathcal{P})$):
    `IsRelPreservingOn`, `isRelPreservingOn_iff_block_subset`, `IsRelPreservingTo`,
    `isRelPreservingTo_iff_block_subset`, `greenJ_equivPreserving_iff`
-/

@[expose] public section

namespace Papers.arxiv_2310_19414

open Semigroup

section EndOpGreenCharacterizations

/-- Summary of Green's relations $\mathcal{L}$, $\mathcal{R}$, $\mathcal{J}$, and $\mathcal{D}$ on
the full transformation monoid $(\mathrm{End}(X))^{\mathrm{op}}$. -/
theorem endOp_green_characterizations (X : Type*) (f g : Function.End X) :
    (GreenLLE (MulOpposite.op f) (MulOpposite.op g) ↔ Set.range f ⊆ Set.range g) ∧
      (GreenL (MulOpposite.op f) (MulOpposite.op g) ↔ Set.range f = Set.range g) ∧
      (GreenRLE (MulOpposite.op f) (MulOpposite.op g) ↔ Setoid.ker g ≤ Setoid.ker f) ∧
      (GreenR (MulOpposite.op f) (MulOpposite.op g) ↔ Setoid.ker f = Setoid.ker g) ∧
      (GreenJLE (MulOpposite.op f) (MulOpposite.op g) ↔
        Cardinal.mk (Set.range f) ≤ Cardinal.mk (Set.range g)) ∧
      (GreenJ (MulOpposite.op f) (MulOpposite.op g) ↔
        Cardinal.mk (Set.range f) = Cardinal.mk (Set.range g)) ∧
      (GreenD (MulOpposite.op f) (MulOpposite.op g) ↔
        GreenJ (MulOpposite.op f) (MulOpposite.op g)) :=
  ⟨endOp_greenLLE_iff_range_subset, endOp_greenL_iff_range_eq,
    endOp_greenRLE_iff_ker_le, endOp_greenR_iff_ker_eq,
    endOp_greenJLE_iff_card_range_le, endOp_greenJ_iff_card_range_eq,
    endOp_greenD_iff_greenJ⟩

end EndOpGreenCharacterizations

section GreenL

variable {X I : Type*} {P : I → Set X}

private lemma mk_charSubmonoid_of_mem_block {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} (α : S) (hFun : X → X)
    (hmem : ∀ x : X, hFun x ∈ P (α.1.unop (hs.index x))) :
    ∃ h : charSubmonoid hs S,
      (∀ x : X, equivPreservingFun h.1 x = hFun x) ∧ partitionChar hs h.1 = α.1 := by
  have hrel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (hFun x) (hFun y) := fun x y hxy ↦ by
    change hs.index (hFun x) = hs.index (hFun y)
    rw [hs.mem_iff_index_eq.mp (hmem x), hs.mem_iff_index_eq.mp (hmem y)]
    exact congrArg α.1.unop hxy
  let h₀ : equivPreserving hs.setoid := mkEquivPreserving hs.setoid hFun hrel
  have hchar : partitionChar hs h₀ = α.1 := MulOpposite.unop_injective (funext fun i ↦ by
    rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
    simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hmem (hs.some i)))
  have hS : h₀ ∈ charSubmonoid hs S := by
    rw [mem_charSubmonoid_iff, hchar]; exact α.2
  exact ⟨⟨h₀, hS⟩, fun x ↦ equivPreservingFun_mkEquivPreserving (E := hs.setoid) hFun hrel x,
    hchar⟩

private lemma range_eq_of_greenL_charSubmonoid {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (hL : GreenL f g) :
    Set.range (equivPreservingFun f.1) = Set.range (equivPreservingFun g.1) := by
  have hEnd : GreenL f.1.1 g.1.1 :=
    (hL.map (charSubmonoid hs S).subtype.toMulHom).map
      (equivPreserving hs.setoid).subtype.toMulHom
  have hEnd' : GreenL (MulOpposite.op f.1.1.unop) (MulOpposite.op g.1.1.unop) := by
    simpa only [MulOpposite.op_unop] using hEnd
  exact endOp_greenL_iff_range_eq.mp hEnd'

private lemma ker_le_of_greenRLE_charSubmonoid {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (hR : GreenRLE f g) :
    Setoid.ker (equivPreservingFun g.1) ≤ Setoid.ker (equivPreservingFun f.1) := by
  have hEnd : GreenRLE f.1.1 g.1.1 :=
    (hR.map (charSubmonoid hs S).subtype.toMulHom).map
      (equivPreserving hs.setoid).subtype.toMulHom
  have hEnd' : GreenRLE (MulOpposite.op f.1.1.unop) (MulOpposite.op g.1.1.unop) := by
    simpa only [MulOpposite.op_unop] using hEnd
  exact endOp_greenRLE_iff_ker_le.mp hEnd'

private lemma ker_eq_of_greenR_charSubmonoid {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (hR : GreenR f g) :
    Setoid.ker (equivPreservingFun f.1) = Setoid.ker (equivPreservingFun g.1) :=
  le_antisymm (ker_le_of_greenRLE_charSubmonoid hR.2) (ker_le_of_greenRLE_charSubmonoid hR.1)

/-- Characterization of Green's $\le_{\mathcal{L}}$ preorder in $T_{\mathbb{S}(I)}(X, \mathcal{P})$
when $\mathbb{S}(I)$ is a submonoid. -/
theorem greenLLE_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenLLE f g ↔
      ∃ α : S, partitionChar hs f.1 = α.1 * partitionChar hs g.1 ∧
        ∀ i : I, equivPreservingFun f.1 '' P i ⊆ equivPreservingFun g.1 '' P (α.1.unop i) := by
  classical
  rw [greenLLE_monoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    have hf1 : h.1 * g.1 = f.1 := congrArg Subtype.val hh
    refine ⟨charMonoidHom hs S h, ?_, fun i y ⟨x, hx, hy⟩ ↦ ?_⟩
    · rw [coe_charMonoidHom_apply, ← partitionChar_mul, hf1]
    · refine ⟨equivPreservingFun h.1 x, apply_mem_block_of_partitionChar hs h.1 hx, ?_⟩
      simpa only [← hf1, equivPreservingFun_mul] using hy
  · rintro ⟨α, -, himg⟩
    have hspec : ∀ x : X,
        ∃ y ∈ P (α.1.unop (hs.index x)),
          equivPreservingFun g.1 y = equivPreservingFun f.1 x :=
      fun x ↦ himg (hs.index x) ⟨x, hs.mem_index x, rfl⟩
    let hFun : X → X := fun x ↦ Classical.choose (hspec x)
    obtain ⟨h, hh_eval, -⟩ := mk_charSubmonoid_of_mem_block α hFun
      (fun x ↦ (Classical.choose_spec (hspec x)).1)
    refine ⟨h, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
    change equivPreservingFun (h.1 * g.1) x = equivPreservingFun f.1 x
    rw [equivPreservingFun_mul, hh_eval x]
    exact (Classical.choose_spec (hspec x)).2

/-- Characterization of Green's $\mathcal{L}$-relation in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when
$\mathbb{S}(I)$ is a submonoid. -/
theorem greenL_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenL f g ↔
      ∃ α β : S,
        partitionChar hs f.1 = α.1 * partitionChar hs g.1 ∧
        partitionChar hs g.1 = β.1 * partitionChar hs f.1 ∧
        ∀ i : I,
          equivPreservingFun f.1 '' P i ⊆ equivPreservingFun g.1 '' P (α.1.unop i) ∧
          equivPreservingFun g.1 '' P i ⊆ equivPreservingFun f.1 '' P (β.1.unop i) := by
  rw [greenL_iff, greenLLE_charSubmonoid_iff, greenLLE_charSubmonoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨α, hα₁, hα₂⟩, ⟨β, hβ₁, hβ₂⟩⟩
    exact ⟨α, β, hα₁, hβ₁, fun i ↦ ⟨hα₂ i, hβ₂ i⟩⟩
  · rintro ⟨α, β, hα, hβ, himg⟩
    exact ⟨⟨α, hα, fun i ↦ (himg i).1⟩, ⟨β, hβ, fun i ↦ (himg i).2⟩⟩

/-- Characterization of Green's $\mathcal{L}$-relation in $T(X, \mathcal{P})$ via block-image
inclusions. -/
theorem greenL_equivPreserving_iff_exists_block_subset (hs : IndexedPartition P)
    {f g : equivPreserving hs.setoid} :
    GreenL f g ↔
      ∀ i : I,
        (∃ j : I, equivPreservingFun f '' P i ⊆ equivPreservingFun g '' P j) ∧
        (∃ k : I, equivPreservingFun g '' P i ⊆ equivPreservingFun f '' P k) := by
  classical
  rw [← (charSubmonoidTopMulEquiv hs).symm.greenL_iff, greenL_charSubmonoid_iff]
  simp only [charSubmonoidTopMulEquiv_symm_apply]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨α, β, -, -, himg⟩ i
    exact ⟨⟨α.1.unop i, (himg i).1⟩, ⟨β.1.unop i, (himg i).2⟩⟩
  · choose j hj using fun i ↦ (h i).1
    choose k hk using fun i ↦ (h i).2
    let α : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op j, Submonoid.mem_top _⟩
    let β : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op k, Submonoid.mem_top _⟩
    refine ⟨α, β, MulOpposite.unop_injective (funext fun i ↦ ?_),
      MulOpposite.unop_injective (funext fun i ↦ ?_), fun i ↦ ⟨hj i, hk i⟩⟩
    · obtain ⟨y, hy, hyfx⟩ := hj i ⟨hs.some i, hs.some_mem i, rfl⟩
      rw [partitionChar_apply, ← hyfx, MulOpposite.unop_mul]
      exact hs.mem_iff_index_eq.mp (apply_mem_block_of_partitionChar hs g hy)
    · obtain ⟨y, hy, hygx⟩ := hk i ⟨hs.some i, hs.some_mem i, rfl⟩
      rw [partitionChar_apply, ← hygx, MulOpposite.unop_mul]
      exact hs.mem_iff_index_eq.mp (apply_mem_block_of_partitionChar hs f hy)

end GreenL

section GreenR

variable {X I : Type*} {P : I → Set X}

/-- Characterization of Green's $\le_{\mathcal{R}}$ preorder in $T_{\mathbb{S}(I)}(X, \mathcal{P})$
when $\mathbb{S}(I)$ is a submonoid. -/
theorem greenRLE_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenRLE f g ↔
      GreenRLE (charMonoidHom hs S f) (charMonoidHom hs S g) ∧
        Setoid.ker (equivPreservingFun g.1) ≤ Setoid.ker (equivPreservingFun f.1) := by
  classical
  refine ⟨fun hR ↦ ⟨hR.map (charMonoidHom hs S).toMulHom,
      ker_le_of_greenRLE_charSubmonoid hR⟩, fun ⟨hchar, hker⟩ ↦ ?_⟩
  obtain ⟨β, hβ⟩ := greenRLE_monoid_iff.mp hchar
  have hchar_eq : partitionChar hs g.1 * β.1 = partitionChar hs f.1 := by
    simpa only [Submonoid.coe_mul, coe_charMonoidHom_apply] using congrArg Subtype.val hβ
  let hFun : X → X := fun x ↦
    if hx : x ∈ Set.range (equivPreservingFun g.1) then
      equivPreservingFun f.1 (Classical.choose hx)
    else hs.some (β.1.unop (hs.index x))
  have hmem : ∀ x : X, hFun x ∈ P (β.1.unop (hs.index x)) := fun x ↦ by
    by_cases hx : x ∈ Set.range (equivPreservingFun g.1)
    · have hgx : equivPreservingFun g.1 (Classical.choose hx) = x := Classical.choose_spec hx
      have hx_idx : hs.index x =
          (partitionChar hs g.1).unop (hs.index (Classical.choose hx)) := by
        calc hs.index x = hs.index (equivPreservingFun g.1 (Classical.choose hx)) :=
              congrArg hs.index hgx.symm
          _ = (partitionChar hs g.1).unop (hs.index (Classical.choose hx)) :=
              hs.mem_iff_index_eq.mp (apply_mem_block_of_partitionChar hs g.1 (hs.mem_index _))
      have hβ_eq : β.1.unop (hs.index x) =
          (partitionChar hs f.1).unop (hs.index (Classical.choose hx)) := by
        calc β.1.unop (hs.index x)
            = β.1.unop ((partitionChar hs g.1).unop (hs.index (Classical.choose hx))) :=
              congrArg β.1.unop hx_idx
          _ = (partitionChar hs g.1 * β.1).unop (hs.index (Classical.choose hx)) := rfl
          _ = (partitionChar hs f.1).unop (hs.index (Classical.choose hx)) := by rw [hchar_eq]
      simpa only [hFun, hx, ↓reduceDIte, hβ_eq] using
        apply_mem_block_of_partitionChar hs f.1 (hs.mem_index (Classical.choose hx))
    · simpa only [hFun, hx, ↓reduceDIte] using hs.some_mem _
  obtain ⟨h, hh_eval, -⟩ := mk_charSubmonoid_of_mem_block β hFun hmem
  refine greenRLE_monoid_iff.mpr ⟨h, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
  change equivPreservingFun (g.1 * h.1) x = equivPreservingFun f.1 x
  have hxg : equivPreservingFun g.1 x ∈ Set.range (equivPreservingFun g.1) := ⟨x, rfl⟩
  rw [equivPreservingFun_mul, hh_eval]
  simp only [hFun, hxg, ↓reduceDIte]
  exact hker (Classical.choose_spec hxg)

/-- Characterization of Green's $\mathcal{R}$-relation in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when
$\mathbb{S}(I)$ is a submonoid. -/
theorem greenR_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenR f g ↔
      GreenR (charMonoidHom hs S f) (charMonoidHom hs S g) ∧
        Setoid.ker (equivPreservingFun f.1) = Setoid.ker (equivPreservingFun g.1) := by
  rw [greenR_iff, greenR_iff, greenRLE_charSubmonoid_iff, greenRLE_charSubmonoid_iff,
    le_antisymm_iff]
  tauto

/-- Characterization of Green's $\mathcal{R}$-relation in $T(X, \mathcal{P})$ via kernel partitions
of characters and transformations. -/
theorem greenR_equivPreserving_iff_ker_char_and_ker (hs : IndexedPartition P)
    {f g : equivPreserving hs.setoid} :
    GreenR f g ↔
      (Setoid.ker (partitionChar hs f).unop).classes =
        (Setoid.ker (partitionChar hs g).unop).classes ∧
      (Setoid.ker (equivPreservingFun f)).classes =
        (Setoid.ker (equivPreservingFun g)).classes := by
  rw [← (charSubmonoidTopMulEquiv hs).symm.greenR_iff, greenR_charSubmonoid_iff]
  simp only [charSubmonoidTopMulEquiv_symm_apply]
  have hchar :
      GreenR (charMonoidHom hs ⊤ ((charSubmonoidTopMulEquiv hs).symm f))
          (charMonoidHom hs ⊤ ((charSubmonoidTopMulEquiv hs).symm g)) ↔
        (Setoid.ker (partitionChar hs f).unop).classes =
          (Setoid.ker (partitionChar hs g).unop).classes := by
    rw [← (Submonoid.topEquiv : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) ≃* _).greenR_iff]
    change GreenR (partitionChar hs f) (partitionChar hs g) ↔ _
    simpa only [MulOpposite.op_unop] using
      (endOp_greenR_iff_classes_eq (α := (partitionChar hs f).unop)
        (β := (partitionChar hs g).unop))
  exact and_congr hchar Setoid.classes_inj

end GreenR

section CharHomGreenMap

variable {X I : Type*} {P : I → Set X}

/-- The character semigroup homomorphism `Semigroup.charHom` preserves `GreenLLE`. -/
theorem greenLLE_charHom_map {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f g : charSubsemigroup hs S} (h : GreenLLE f g) :
    GreenLLE (charHom hs S f) (charHom hs S g) := h.map (charHom hs S)

/-- The character semigroup homomorphism `Semigroup.charHom` preserves `GreenL`. -/
theorem greenL_charHom_map {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f g : charSubsemigroup hs S} (h : GreenL f g) :
    GreenL (charHom hs S f) (charHom hs S g) := h.map (charHom hs S)

/-- The character semigroup homomorphism `Semigroup.charHom` preserves `GreenRLE`. -/
theorem greenRLE_charHom_map {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f g : charSubsemigroup hs S} (h : GreenRLE f g) :
    GreenRLE (charHom hs S f) (charHom hs S g) := h.map (charHom hs S)

/-- The character semigroup homomorphism `Semigroup.charHom` preserves `GreenR`. -/
theorem greenR_charHom_map {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f g : charSubsemigroup hs S} (h : GreenR f g) :
    GreenR (charHom hs S f) (charHom hs S g) := h.map (charHom hs S)

/-- The character monoid homomorphism `Semigroup.charMonoidHom` preserves `GreenLLE`. -/
theorem greenLLE_charMonoidHom_map {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (h : GreenLLE f g) :
    GreenLLE (charMonoidHom hs S f) (charMonoidHom hs S g) := h.map (charMonoidHom hs S).toMulHom

/-- The character monoid homomorphism `Semigroup.charMonoidHom` preserves `GreenL`. -/
theorem greenL_charMonoidHom_map {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (h : GreenL f g) :
    GreenL (charMonoidHom hs S f) (charMonoidHom hs S g) := h.map (charMonoidHom hs S).toMulHom

/-- The character monoid homomorphism `Semigroup.charMonoidHom` preserves `GreenRLE`. -/
theorem greenRLE_charMonoidHom_map {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (h : GreenRLE f g) :
    GreenRLE (charMonoidHom hs S f) (charMonoidHom hs S g) := h.map (charMonoidHom hs S).toMulHom

/-- The character monoid homomorphism `Semigroup.charMonoidHom` preserves `GreenR`. -/
theorem greenR_charMonoidHom_map {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} (h : GreenR f g) :
    GreenR (charMonoidHom hs S f) (charMonoidHom hs S g) := h.map (charMonoidHom hs S).toMulHom

end CharHomGreenMap

section GreenD

variable {X I : Type*} {P : I → Set X}

/-- The collection $\pi_A(f)$ of kernel classes of $f : X \to X$ meeting a subset $A \subseteq X$.
-/
def kerClassesMeet {X : Type*} (f : X → X) (A : Set X) : Set (Set X) :=
  {M ∈ (Setoid.ker f).classes | (M ∩ A).Nonempty}

/-- Definitional unfolding of `Semigroup.kerClassesMeet`. -/
lemma kerClassesMeet_def {X : Type*} (f : X → X) (A : Set X) :
    kerClassesMeet f A = {M ∈ (Setoid.ker f).classes | (M ∩ A).Nonempty} := rfl

/-- Membership characterization for `Semigroup.kerClassesMeet`. -/
@[simp, grind =] theorem mem_kerClassesMeet_iff {X : Type*} {f : X → X} {A M : Set X} :
    M ∈ kerClassesMeet f A ↔ M ∈ (Setoid.ker f).classes ∧ (M ∩ A).Nonempty := Iff.rfl

/-- Every kernel class meets `Set.univ`, so `kerClassesMeet f Set.univ = (Setoid.ker f).classes`. -/
theorem kerClassesMeet_univ {X : Type*} (f : X → X) :
    kerClassesMeet f Set.univ = (Setoid.ker f).classes := by
  ext M
  simp only [mem_kerClassesMeet_iff, Set.inter_univ, and_iff_left_iff_imp]
  intro hM
  exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦ Setoid.empty_notMem_classes (hempty ▸ hM)

private lemma setoid_classes_nonempty {r : Setoid X} {M : Set X} (hM : M ∈ r.classes) :
    M.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hempty ↦ Setoid.empty_notMem_classes (hempty ▸ hM)

private lemma ker_preimage_singleton_mem_classes (f : X → X) {y : X} (hy : y ∈ Set.range f) :
    f ⁻¹' {y} ∈ (Setoid.ker f).classes := by
  obtain ⟨x, rfl⟩ := hy; exact (Setoid.ker f).mem_classes x

private noncomputable def equivClassesRange (f : X → X) :
    (Setoid.ker f).classes ≃ Set.range f where
  toFun M := ⟨f (Classical.choose (setoid_classes_nonempty M.2)), _, rfl⟩
  invFun y := ⟨f ⁻¹' {y.1}, ker_preimage_singleton_mem_classes f y.2⟩
  left_inv M := Subtype.ext (by
    have hx := Classical.choose_spec (setoid_classes_nonempty M.2)
    exact Setoid.eq_of_mem_classes (ker_preimage_singleton_mem_classes f ⟨_, rfl⟩)
      (rfl : f _ = f _) M.2 hx)
  right_inv y := Subtype.ext (Classical.choose_spec (y.2 : (f ⁻¹' {y.1}).Nonempty))

private lemma equivClassesRange_apply_eq {f : X → X} (M : (Setoid.ker f).classes) {x : X}
    (hx : x ∈ M.1) : (equivClassesRange f M).1 = f x :=
  (Setoid.rel_iff_exists_classes (Setoid.ker f)).mpr
    ⟨M.1, M.2, Classical.choose_spec (setoid_classes_nonempty M.2), hx⟩

private def setSubtypeEquivOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterization of Green's $\mathcal{D}$-relation in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when
$\mathbb{S}(I)$ is a submonoid. -/
theorem greenD_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenD f g ↔
      ∃ (α β γ : S)
        (φ : (Setoid.ker (equivPreservingFun f.1)).classes ≃
          (Setoid.ker (equivPreservingFun g.1)).classes),
        partitionChar hs f.1 = α.1 * γ.1 ∧
        γ.1 = β.1 * partitionChar hs f.1 ∧
        GreenR γ (charMonoidHom hs S g) ∧
        (∀ i : I, ∀ M : (Setoid.ker (equivPreservingFun f.1)).classes,
          M.1 ∈ kerClassesMeet (equivPreservingFun f.1) (P i) →
            (φ M).1 ∈ kerClassesMeet (equivPreservingFun g.1) (P (α.1.unop i))) ∧
        (∀ i : I, ∀ N : (Setoid.ker (equivPreservingFun g.1)).classes,
          N.1 ∈ kerClassesMeet (equivPreservingFun g.1) (P i) →
            (φ.symm N).1 ∈ kerClassesMeet (equivPreservingFun f.1) (P (β.1.unop i))) := by
  classical
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨h, hfh, hhg⟩ := greenD_iff.mp hD
    obtain ⟨α, β, hα, hβ, himg⟩ := greenL_charSubmonoid_iff.mp hfh
    obtain ⟨hγR, hker⟩ := greenR_charSubmonoid_iff.mp hhg
    have hrange :
        Set.range (equivPreservingFun f.1) = Set.range (equivPreservingFun h.1) :=
      range_eq_of_greenL_charSubmonoid hfh
    let φ :
        (Setoid.ker (equivPreservingFun f.1)).classes ≃
          (Setoid.ker (equivPreservingFun g.1)).classes :=
      (equivClassesRange (equivPreservingFun f.1)).trans
        ((setSubtypeEquivOfEq hrange).trans
          ((equivClassesRange (equivPreservingFun h.1)).symm.trans
            (setSubtypeEquivOfEq (congrArg Setoid.classes hker))))
    refine ⟨α, β, charMonoidHom hs S h, φ, hα, hβ, hγR, fun i M hM ↦ ?_, fun i N hN ↦ ?_⟩
    · obtain ⟨-, x, hxM, hxPi⟩ := mem_kerClassesMeet_iff.mp hM
      obtain ⟨x', hx'P, hx'⟩ := (himg i).1 ⟨x, hxPi, rfl⟩
      refine mem_kerClassesMeet_iff.mpr ⟨(φ M).2, x', ?_, hx'P⟩
      exact ((equivClassesRange_apply_eq M hxM).trans hx'.symm).symm
    · have hN_h : N.1 ∈ (Setoid.ker (equivPreservingFun h.1)).classes :=
        (congrArg Setoid.classes hker).symm ▸ N.2
      obtain ⟨-, x, hxN, hxPi⟩ := mem_kerClassesMeet_iff.mp hN
      obtain ⟨x', hx'P, hx'⟩ := (himg i).2 ⟨x, hxPi, rfl⟩
      refine mem_kerClassesMeet_iff.mpr ⟨(φ.symm N).2, x', ?_, hx'P⟩
      exact ((equivClassesRange_apply_eq ⟨N.1, hN_h⟩ hxN).trans hx'.symm).symm
  · rintro ⟨α, β, γ, φ, h1, h2, hR, hM, hN⟩
    let clsG (x : X) : (Setoid.ker (equivPreservingFun g.1)).classes :=
      ⟨{z : X | Setoid.ker (equivPreservingFun g.1) z x},
        (Setoid.ker (equivPreservingFun g.1)).mem_classes x⟩
    have hφ_nonempty : ∀ x : X,
        ((φ.symm (clsG x)).1 ∩ P (β.1.unop (hs.index x))).Nonempty := fun x ↦
      (mem_kerClassesMeet_iff.mp (hN (hs.index x) (clsG x)
        (mem_kerClassesMeet_iff.mpr ⟨(clsG x).2, x, rfl, hs.mem_index x⟩))).2
    let hFun : X → X := fun x ↦ equivPreservingFun f.1 (Classical.choose (hφ_nonempty x))
    have hFun_eq_of_mem : ∀ {x z : X}, z ∈ (φ.symm (clsG x)).1 →
        hFun x = equivPreservingFun f.1 z := fun {x z} hz ↦
      (Setoid.rel_iff_exists_classes (Setoid.ker (equivPreservingFun f.1))).mpr
        ⟨(φ.symm (clsG x)).1, (φ.symm (clsG x)).2, (Classical.choose_spec (hφ_nonempty x)).1, hz⟩
    have hmem : ∀ x : X, hFun x ∈ P (γ.1.unop (hs.index x)) := fun x ↦ by
      have hγ_unop : γ.1.unop (hs.index x) =
          (partitionChar hs f.1).unop (β.1.unop (hs.index x)) := by rw [h2]; rfl
      rw [hγ_unop]
      exact apply_mem_block_of_partitionChar hs f.1 (Classical.choose_spec (hφ_nonempty x)).2
    obtain ⟨h, hh_eval, hh_char⟩ := mk_charSubmonoid_of_mem_block γ hFun hmem
    have hker : Setoid.ker (equivPreservingFun h.1) = Setoid.ker (equivPreservingFun g.1) := by
      ext x₁ x₂
      change equivPreservingFun h.1 x₁ = equivPreservingFun h.1 x₂ ↔
        equivPreservingFun g.1 x₁ = equivPreservingFun g.1 x₂
      rw [hh_eval x₁, hh_eval x₂]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · let w₁ := Classical.choose (hφ_nonempty x₁)
        let w₂ := Classical.choose (hφ_nonempty x₂)
        have hw₁ : w₁ ∈ (φ.symm (clsG x₁)).1 := (Classical.choose_spec (hφ_nonempty x₁)).1
        have hw₂ : w₂ ∈ (φ.symm (clsG x₂)).1 := (Classical.choose_spec (hφ_nonempty x₂)).1
        obtain ⟨a, ha⟩ := (φ.symm (clsG x₂)).2
        have hmem₂ : Setoid.ker (equivPreservingFun f.1) w₂ a := by rw [ha] at hw₂; exact hw₂
        have hmem₁ : w₁ ∈ (φ.symm (clsG x₂)).1 := by
          rw [ha]; exact (heq : Setoid.ker (equivPreservingFun f.1) w₁ w₂).trans hmem₂
        have hcls_f : φ.symm (clsG x₁) = φ.symm (clsG x₂) := Subtype.ext <|
          Setoid.eq_of_mem_classes (φ.symm (clsG x₁)).2 hw₁ (φ.symm (clsG x₂)).2 hmem₁
        exact (φ.symm.injective hcls_f ▸ (rfl : equivPreservingFun g.1 x₁ = _) :
          x₁ ∈ (clsG x₂).1)
      · have hcls_g : clsG x₁ = clsG x₂ := Subtype.ext <|
          Setoid.eq_of_mem_classes (clsG x₁).2 (rfl : equivPreservingFun g.1 x₁ = _)
            (clsG x₂).2 heq
        have hmem₂ : Classical.choose (hφ_nonempty x₂) ∈ (φ.symm (clsG x₁)).1 := by
          rw [hcls_g]; exact (Classical.choose_spec (hφ_nonempty x₂)).1
        exact hFun_eq_of_mem hmem₂
    have hhg : GreenR h g := greenR_charSubmonoid_iff.mpr
      ⟨(Subtype.ext (by rw [coe_charMonoidHom_apply, hh_char]) :
        charMonoidHom hs S h = γ) ▸ hR, hker⟩
    have hfh : GreenL f h := by
      refine greenL_charSubmonoid_iff.mpr
        ⟨α, β, by rw [hh_char, h1], by rw [hh_char, h2], fun i ↦ ⟨?_, ?_⟩⟩
      · rintro _ ⟨x, hx, rfl⟩
        let clsF : (Setoid.ker (equivPreservingFun f.1)).classes :=
          ⟨{z : X | Setoid.ker (equivPreservingFun f.1) z x},
            (Setoid.ker (equivPreservingFun f.1)).mem_classes x⟩
        obtain ⟨-, z, hzφ, hzP⟩ := mem_kerClassesMeet_iff.mp
          (hM i clsF (mem_kerClassesMeet_iff.mpr ⟨clsF.2, x, rfl, hx⟩))
        have hGz : clsG z = φ clsF := Subtype.ext <|
          Setoid.eq_of_mem_classes (clsG z).2 (rfl : equivPreservingFun g.1 z = _) (φ clsF).2 hzφ
        have hx_cls : x ∈ (φ.symm (clsG z)).1 := by rw [hGz, Equiv.symm_apply_apply]; rfl
        exact ⟨z, hzP, (hh_eval z).trans (hFun_eq_of_mem hx_cls)⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [hh_eval x]
        refine ⟨Classical.choose (hφ_nonempty x), ?_, rfl⟩
        rw [← hs.mem_iff_index_eq.mp hx]
        exact (Classical.choose_spec (hφ_nonempty x)).2
    exact greenD_iff.mpr ⟨h, hfh, hhg⟩

/-- Characterization of Green's $\mathcal{D}$-relation in $T(X, \mathcal{P})$ via kernel-class
bijections and character $\mathcal{L}/\mathcal{R}$ witnesses. -/
theorem greenD_equivPreserving_iff (hs : IndexedPartition P)
    {f g : equivPreserving hs.setoid} :
    GreenD f g ↔
      ∃ (γ : (Function.End I)ᵐᵒᵖ)
        (φ : (Setoid.ker (equivPreservingFun f)).classes ≃
          (Setoid.ker (equivPreservingFun g)).classes),
        GreenL (partitionChar hs f) γ ∧
        GreenR γ (partitionChar hs g) ∧
        ∀ i : I,
          (∃ j : I, γ.unop j = (partitionChar hs f).unop i ∧
            ∀ M : (Setoid.ker (equivPreservingFun f)).classes,
              M.1 ∈ kerClassesMeet (equivPreservingFun f) (P i) →
                (φ M).1 ∈ kerClassesMeet (equivPreservingFun g) (P j)) ∧
          (∃ k : I, (partitionChar hs f).unop k = γ.unop i ∧
            ∀ N : (Setoid.ker (equivPreservingFun g)).classes,
              N.1 ∈ kerClassesMeet (equivPreservingFun g) (P i) →
                (φ.symm N).1 ∈ kerClassesMeet (equivPreservingFun f) (P k)) := by
  classical
  rw [← (charSubmonoidTopMulEquiv hs).symm.greenD_iff, greenD_charSubmonoid_iff]
  simp only [charSubmonoidTopMulEquiv_symm_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, β, γ, φ, h1, h2, hR, hM, hN⟩
    have hL : GreenL (partitionChar hs f) γ.1 :=
      greenL_monoid_iff.mpr ⟨⟨α.1, h1.symm⟩, ⟨β.1, h2.symm⟩⟩
    have hR' : GreenR γ.1 (partitionChar hs g) :=
      hR.map (Submonoid.topEquiv : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) ≃* _).toMulHom
    refine ⟨γ.1, φ, hL, hR', fun i ↦ ⟨⟨α.1.unop i, ?_, hM i⟩, ⟨β.1.unop i, ?_, hN i⟩⟩⟩
    · exact congrArg (fun δ : (Function.End I)ᵐᵒᵖ ↦ δ.unop i) h1.symm
    · exact (congrArg (fun δ : (Function.End I)ᵐᵒᵖ ↦ δ.unop i) h2).symm
  · rintro ⟨γ, φ, -, hR, hBlocks⟩
    choose j hj using fun i ↦ (hBlocks i).1
    choose k hk using fun i ↦ (hBlocks i).2
    let α : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op j, Submonoid.mem_top _⟩
    let β : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op k, Submonoid.mem_top _⟩
    let γ' : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨γ, Submonoid.mem_top _⟩
    have hR' : GreenR γ' (charMonoidHom hs ⊤ ((charSubmonoidTopMulEquiv hs).symm g)) := by
      rw [← (Submonoid.topEquiv : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) ≃* _).greenR_iff]
      exact hR
    refine ⟨α, β, γ', φ,
      MulOpposite.unop_injective (funext fun i ↦ (hj i).1.symm),
      MulOpposite.unop_injective (funext fun i ↦ (hk i).1.symm),
      hR', fun i ↦ (hj i).2, fun i ↦ (hk i).2⟩

end GreenD

section GreenJ

variable {X I : Type*} {P : I → Set X}

/-- Characterization of Green's $\le_{\mathcal{J}}$ preorder in $T_{\mathbb{S}(I)}(X, \mathcal{P})$
when $\mathbb{S}(I)$ is a submonoid. -/
theorem greenJLE_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenJLE f g ↔
      ∃ (α β : S) (φ : Set.range (equivPreservingFun g.1) → X),
        (∀ i : I, ∀ y ∈ equivPreservingFun f.1 '' P i,
          ∃ x ∈ P (α.1.unop i), φ ⟨equivPreservingFun g.1 x, ⟨x, rfl⟩⟩ = y) ∧
        (∀ i ∈ Set.range (partitionChar hs g.1).unop,
          ∀ z : Set.range (equivPreservingFun g.1), z.1 ∈ P i → φ z ∈ P (β.1.unop i)) := by
  classical
  rw [greenJLE_monoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h₁, h₂, hh⟩
    have hf1 : h₁.1 * g.1 * h₂.1 = f.1 := congrArg Subtype.val hh
    let φ : Set.range (equivPreservingFun g.1) → X := fun z ↦ equivPreservingFun h₂.1 z.1
    refine ⟨charMonoidHom hs S h₁, charMonoidHom hs S h₂, φ, ?_, ?_⟩
    · rintro i _ ⟨w, hw, rfl⟩
      refine ⟨equivPreservingFun h₁.1 w, apply_mem_block_of_partitionChar hs h₁.1 hw, ?_⟩
      change equivPreservingFun h₂.1 (equivPreservingFun g.1 (equivPreservingFun h₁.1 w)) =
        equivPreservingFun f.1 w
      rw [← equivPreservingFun_mul, ← equivPreservingFun_mul, ← mul_assoc, hf1]
    · intro i _ z hz
      exact apply_mem_block_of_partitionChar hs h₂.1 hz
  · rintro ⟨α, β, φ, h1, h2⟩
    have hspec₁ : ∀ x : X,
        ∃ y ∈ P (α.1.unop (hs.index x)),
          φ ⟨equivPreservingFun g.1 y, ⟨y, rfl⟩⟩ = equivPreservingFun f.1 x :=
      fun x ↦ h1 (hs.index x) (equivPreservingFun f.1 x) ⟨x, hs.mem_index x, rfl⟩
    let h₁Fun : X → X := fun x ↦ Classical.choose (hspec₁ x)
    obtain ⟨h₁, hh₁_eval, -⟩ := mk_charSubmonoid_of_mem_block α h₁Fun
      (fun x ↦ (Classical.choose_spec (hspec₁ x)).1)
    let h₂Fun : X → X := fun z ↦
      if hz : z ∈ Set.range (equivPreservingFun g.1) then φ ⟨z, hz⟩
      else hs.some (β.1.unop (hs.index z))
    have hmem₂ : ∀ z : X, h₂Fun z ∈ P (β.1.unop (hs.index z)) := fun z ↦ by
      by_cases hz : z ∈ Set.range (equivPreservingFun g.1)
      · have ⟨w, hw⟩ := hz
        have hidx : hs.index z = (partitionChar hs g.1).unop (hs.index w) :=
          hw ▸ hs.mem_iff_index_eq.mp (apply_mem_block_of_partitionChar hs g.1 (hs.mem_index w))
        simpa only [h₂Fun, hz, ↓reduceDIte] using
          h2 (hs.index z) ⟨hs.index w, hidx.symm⟩ ⟨z, hz⟩ (hs.mem_index z)
      · simpa only [h₂Fun, hz, ↓reduceDIte] using hs.some_mem _
    obtain ⟨h₂, hh₂_eval, -⟩ := mk_charSubmonoid_of_mem_block β h₂Fun hmem₂
    refine ⟨h₁, h₂, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
    change equivPreservingFun (h₁.1 * g.1 * h₂.1) x = equivPreservingFun f.1 x
    rw [equivPreservingFun_mul, equivPreservingFun_mul, hh₁_eval x, hh₂_eval]
    have hgx : equivPreservingFun g.1 (h₁Fun x) ∈ Set.range (equivPreservingFun g.1) :=
      ⟨h₁Fun x, rfl⟩
    simpa only [h₂Fun, hgx, ↓reduceDIte] using (Classical.choose_spec (hspec₁ x)).2

/-- Characterization of Green's $\mathcal{J}$-relation in $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when
$\mathbb{S}(I)$ is a submonoid. -/
theorem greenJ_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f g : charSubmonoid hs S} :
    GreenJ f g ↔
      ∃ (α β γ δ : S)
        (φ : Set.range (equivPreservingFun g.1) → X)
        (ψ : Set.range (equivPreservingFun f.1) → X),
        (∀ i : I,
          (∀ y ∈ equivPreservingFun f.1 '' P i,
            ∃ x ∈ P (α.1.unop i), φ ⟨equivPreservingFun g.1 x, ⟨x, rfl⟩⟩ = y) ∧
          (∀ y ∈ equivPreservingFun g.1 '' P i,
            ∃ x ∈ P (γ.1.unop i), ψ ⟨equivPreservingFun f.1 x, ⟨x, rfl⟩⟩ = y)) ∧
        (∀ i ∈ Set.range (partitionChar hs g.1).unop,
          ∀ z : Set.range (equivPreservingFun g.1), z.1 ∈ P i → φ z ∈ P (β.1.unop i)) ∧
        (∀ j ∈ Set.range (partitionChar hs f.1).unop,
          ∀ z : Set.range (equivPreservingFun f.1), z.1 ∈ P j → ψ z ∈ P (δ.1.unop j)) := by
  rw [greenJ_iff, greenJLE_charSubmonoid_iff, greenJLE_charSubmonoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨α, β, φ, hφ₁, hφ₂⟩, ⟨γ, δ, ψ, hψ₁, hψ₂⟩⟩
    exact ⟨α, β, γ, δ, φ, ψ, fun i ↦ ⟨hφ₁ i, hψ₁ i⟩, hφ₂, hψ₂⟩
  · rintro ⟨α, β, γ, δ, φ, ψ, h1, h2, h3⟩
    exact ⟨⟨α, β, φ, fun i ↦ (h1 i).1, h2⟩, ⟨γ, δ, ψ, fun i ↦ (h1 i).2, h3⟩⟩

/-- Predicate expressing that a map `φ : Y → Z` between subsets of `X` preserves the equivalence
relation `E`. -/
def IsRelPreservingOn {X : Type*} (E : Setoid X) {Y Z : Set X} (φ : Y → Z) : Prop :=
  ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x).1 (φ y).1

/-- Definitional unfolding of `Semigroup.IsRelPreservingOn`. -/
lemma isRelPreservingOn_def {X : Type*} (E : Setoid X) {Y Z : Set X} (φ : Y → Z) :
    IsRelPreservingOn E φ = ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x).1 (φ y).1 := rfl

/-- Simp characterization of `Semigroup.IsRelPreservingOn`. -/
@[simp, grind =] theorem isRelPreservingOn_iff {X : Type*} {E : Setoid X} {Y Z : Set X}
    {φ : Y → Z} :
    IsRelPreservingOn E φ ↔ ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x).1 (φ y).1 := Iff.rfl

/-- Predicate expressing that a map `φ : Y → X` from a subset `Y ⊆ X` preserves the equivalence
relation `E`. -/
def IsRelPreservingTo {X : Type*} (E : Setoid X) {Y : Set X} (φ : Y → X) : Prop :=
  ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x) (φ y)

/-- Definitional unfolding of `Semigroup.IsRelPreservingTo`. -/
lemma isRelPreservingTo_def {X : Type*} (E : Setoid X) {Y : Set X} (φ : Y → X) :
    IsRelPreservingTo E φ = ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x) (φ y) := rfl

/-- Simp characterization of `Semigroup.IsRelPreservingTo`. -/
@[simp, grind =] theorem isRelPreservingTo_iff {X : Type*} {E : Setoid X} {Y : Set X}
    {φ : Y → X} :
    IsRelPreservingTo E φ ↔ ∀ ⦃x y : Y⦄, E x.1 y.1 → E (φ x) (φ y) := Iff.rfl

/-- Block-inclusion characterization of `Semigroup.IsRelPreservingTo` for an indexed partition. -/
theorem isRelPreservingTo_iff_block_subset (hs : IndexedPartition P) {Y : Set X} {φ : Y → X} :
    IsRelPreservingTo hs.setoid φ ↔
      ∀ i : I, ∃ j : I, φ '' {y : Y | y.1 ∈ P i} ⊆ P j := by
  classical
  rw [isRelPreservingTo_iff]
  refine ⟨fun h i ↦ ?_, fun h x y hxy ↦ ?_⟩
  · by_cases hex : ∃ y₀ : Y, y₀.1 ∈ P i
    · obtain ⟨y₀, hy₀⟩ := hex
      refine ⟨hs.index (φ y₀), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hrel : hs.setoid y.1 y₀.1 :=
        (hs.mem_iff_index_eq.mp hy).trans (hs.mem_iff_index_eq.mp hy₀).symm
      exact hs.mem_iff_index_eq.mpr (h hrel)
    · refine ⟨i, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (hex ⟨y, hy⟩).elim
  · obtain ⟨j, hj⟩ := h (hs.index x.1)
    have hx_mem : φ x ∈ P j := hj ⟨x, hs.mem_index x.1, rfl⟩
    have hy_mem : φ y ∈ P j := hj ⟨y, hs.mem_iff_index_eq.mpr hxy.symm, rfl⟩
    exact (hs.mem_iff_index_eq.mp hx_mem).trans (hs.mem_iff_index_eq.mp hy_mem).symm

/-- Block-inclusion characterization of `Semigroup.IsRelPreservingOn` for an indexed partition. -/
theorem isRelPreservingOn_iff_block_subset (hs : IndexedPartition P) {Y Z : Set X} {φ : Y → Z} :
    IsRelPreservingOn hs.setoid φ ↔
      ∀ i : I, ∃ j : I, Subtype.val '' (φ '' {y : Y | y.1 ∈ P i}) ⊆ P j ∩ Z := by
  have hrel : IsRelPreservingOn hs.setoid φ ↔ IsRelPreservingTo hs.setoid (Subtype.val ∘ φ) :=
    Iff.rfl
  rw [hrel, isRelPreservingTo_iff_block_subset hs]
  refine forall_congr' fun i ↦ exists_congr fun j ↦ ?_
  rw [Set.image_image]
  refine ⟨fun h _ ⟨y, hy, hyeq⟩ ↦ ⟨h ⟨y, hy, hyeq⟩, hyeq ▸ (φ y).2⟩,
    fun h _ ⟨y, hy, hyeq⟩ ↦ (h ⟨y, hy, hyeq⟩).1⟩

/-- Characterization of Green's $\mathcal{J}$-relation in $T(X, \mathcal{P})$ via $E$-preserving
maps. -/
theorem greenJ_equivPreserving_iff (hs : IndexedPartition P)
    {f g : equivPreserving hs.setoid} :
    GreenJ f g ↔
      ∃ (φ : Set.range (equivPreservingFun g) → X)
        (ψ : Set.range (equivPreservingFun f) → X),
        IsRelPreservingTo hs.setoid φ ∧
        IsRelPreservingTo hs.setoid ψ ∧
        ∀ i : I,
          (∃ j : I, ∀ y ∈ equivPreservingFun f '' P i,
            ∃ x ∈ P j, φ ⟨equivPreservingFun g x, ⟨x, rfl⟩⟩ = y) ∧
          (∃ k : I, ∀ y ∈ equivPreservingFun g '' P i,
            ∃ x ∈ P k, ψ ⟨equivPreservingFun f x, ⟨x, rfl⟩⟩ = y) := by
  classical
  rw [← (charSubmonoidTopMulEquiv hs).symm.greenJ_iff, greenJ_charSubmonoid_iff]
  simp only [charSubmonoidTopMulEquiv_symm_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, β, γ, δ, φ, ψ, h1, h2, h3⟩
    refine ⟨φ, ψ, fun z₁ z₂ hz ↦ ?_, fun z₁ z₂ hz ↦ ?_,
      fun i ↦ ⟨⟨α.1.unop i, (h1 i).1⟩, ⟨γ.1.unop i, (h1 i).2⟩⟩⟩
    · obtain ⟨x₁, hx₁⟩ := z₁.2
      let i := (partitionChar hs g).unop (hs.index x₁)
      have hz₁_mem : z₁.1 ∈ P i :=
        hx₁ ▸ apply_mem_block_of_partitionChar hs g (hs.mem_index x₁)
      have hz₂_mem : z₂.1 ∈ P i :=
        hs.mem_iff_index_eq.mpr ((hs.mem_iff_index_eq.mp hz₁_mem) ▸ hz.symm)
      exact (hs.mem_iff_index_eq.mp (h2 i ⟨hs.index x₁, rfl⟩ z₁ hz₁_mem)).trans
        (hs.mem_iff_index_eq.mp (h2 i ⟨hs.index x₁, rfl⟩ z₂ hz₂_mem)).symm
    · obtain ⟨x₁, hx₁⟩ := z₁.2
      let i := (partitionChar hs f).unop (hs.index x₁)
      have hz₁_mem : z₁.1 ∈ P i :=
        hx₁ ▸ apply_mem_block_of_partitionChar hs f (hs.mem_index x₁)
      have hz₂_mem : z₂.1 ∈ P i :=
        hs.mem_iff_index_eq.mpr ((hs.mem_iff_index_eq.mp hz₁_mem) ▸ hz.symm)
      exact (hs.mem_iff_index_eq.mp (h3 i ⟨hs.index x₁, rfl⟩ z₁ hz₁_mem)).trans
        (hs.mem_iff_index_eq.mp (h3 i ⟨hs.index x₁, rfl⟩ z₂ hz₂_mem)).symm
  · rintro ⟨φ, ψ, hφ, hψ, hBlocks⟩
    choose αFun hα using fun i ↦ (hBlocks i).1
    choose γFun hγ using fun i ↦ (hBlocks i).2
    choose βFun hβ using (isRelPreservingTo_iff_block_subset hs).mp hφ
    choose δFun hδ using (isRelPreservingTo_iff_block_subset hs).mp hψ
    let α : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op αFun, Submonoid.mem_top _⟩
    let β : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op βFun, Submonoid.mem_top _⟩
    let γ : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op γFun, Submonoid.mem_top _⟩
    let δ : (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) := ⟨MulOpposite.op δFun, Submonoid.mem_top _⟩
    refine ⟨α, β, γ, δ, φ, ψ, fun i ↦ ⟨hα i, hγ i⟩,
      fun i _ z hz ↦ hβ i ⟨z, hz, rfl⟩, fun j _ z hz ↦ hδ j ⟨z, hz, rfl⟩⟩

end GreenJ

section Witnesses

/-- Two-block partition `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def fin4TwoBlock (i : Fin 2) : Set (Fin 4) := {x : Fin 4 | x.val / 2 = i.val}

/-- Definitional unfolding of `Semigroup.fin4TwoBlock`. -/
lemma fin4TwoBlock_def (i : Fin 2) :
    fin4TwoBlock i = {x : Fin 4 | x.val / 2 = i.val} := rfl

/-- Simp membership characterization of `Semigroup.fin4TwoBlock`. -/
@[simp, grind =] theorem mem_fin4TwoBlock_iff {i : Fin 2} {x : Fin 4} :
    x ∈ fin4TwoBlock i ↔ x.val / 2 = i.val := Iff.rfl

/-- `IndexedPartition` witness for `Semigroup.fin4TwoBlock`. -/
def fin4TwoBlockPartition : IndexedPartition fin4TwoBlock where
  eq_of_mem {x i j} hi hj := Fin.ext ((mem_fin4TwoBlock_iff.mp hi).symm.trans
    (mem_fin4TwoBlock_iff.mp hj))
  some i := ⟨2 * i.val, by omega⟩
  some_mem i := by change (2 * i.val) / 2 = i.val; omega
  index x := ⟨x.val / 2, by omega⟩
  mem_index _ := rfl

/-- The swap transformation on `Fin 2` inside `(Function.End (Fin 2))ᵐᵒᵖ`. -/
def fin4Swap : (Function.End (Fin 2))ᵐᵒᵖ := MulOpposite.op (fun i : Fin 2 ↦ 1 - i)

/-- Definitional unfolding of `Semigroup.fin4Swap`. -/
lemma fin4Swap_def : fin4Swap = MulOpposite.op (fun i : Fin 2 ↦ 1 - i) := rfl

/-- The two-element submonoid `{1, swap}` of `(Function.End (Fin 2))ᵐᵒᵖ`. -/
def fin4SwapSubmonoid : Submonoid (Function.End (Fin 2))ᵐᵒᵖ where
  carrier := {α | α = 1 ∨ α = fin4Swap}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (MulOpposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl))

/-- Definitional unfolding of `Semigroup.fin4SwapSubmonoid`. -/
lemma fin4SwapSubmonoid_def :
    (fin4SwapSubmonoid : Set (Function.End (Fin 2))ᵐᵒᵖ) = {α | α = 1 ∨ α = fin4Swap} := rfl

/-- Membership characterization for `Semigroup.fin4SwapSubmonoid`. -/
@[simp, grind =] theorem mem_fin4SwapSubmonoid_iff {α : (Function.End (Fin 2))ᵐᵒᵖ} :
    α ∈ fin4SwapSubmonoid ↔ α = 1 ∨ α = fin4Swap := Iff.rfl

private def mkFin4Char (fn : Fin 4 → Fin 4)
    (hrel : ∀ x y : Fin 4, x.val / 2 = y.val / 2 → (fn x).val / 2 = (fn y).val / 2)
    (α : fin4SwapSubmonoid)
    (hchar : ∀ i : Fin 2, (fn (fin4TwoBlockPartition.some i)).val / 2 = (α.1.unop i).val) :
    charSubmonoid fin4TwoBlockPartition fin4SwapSubmonoid :=
  let hrel' : ∀ ⦃x y : Fin 4⦄, fin4TwoBlockPartition.setoid x y →
      fin4TwoBlockPartition.setoid (fn x) (fn y) := fun x y hxy ↦
    Fin.ext (hrel x y (congrArg Fin.val hxy))
  let h₀ := mkEquivPreserving fin4TwoBlockPartition.setoid fn hrel'
  have hc : partitionChar fin4TwoBlockPartition h₀ = α.1 :=
    MulOpposite.unop_injective (funext fun i ↦ Fin.ext (by
      rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
      exact hchar i))
  ⟨h₀, mem_charSubmonoid_iff.mpr (hc ▸ α.2)⟩

/-- Intended-domain separation witness on `Fin 4` with two-block partition `{0, 1}, {2, 3}` and
$S = \{1, \mathrm{swap}\}$: there exist $f, g \in T_S(\mathrm{Fin}\ 4, \mathcal{P})$ with
`GreenD f g`, `¬ GreenL f g`, and `¬ GreenR f g`. -/
theorem exists_greenD_not_greenL_not_greenR_fin4TwoBlock :
    ∃ f g : charSubmonoid fin4TwoBlockPartition fin4SwapSubmonoid,
      GreenD f g ∧ ¬ GreenL f g ∧ ¬ GreenR f g := by
  let s1 : fin4SwapSubmonoid := ⟨1, OneMemClass.one_mem _⟩
  let sSwap : fin4SwapSubmonoid := ⟨fin4Swap, mem_fin4SwapSubmonoid_iff.mpr (Or.inr rfl)⟩
  let f := mkFin4Char (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2) (by decide) s1 (by decide)
  let g := mkFin4Char (fun | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3) (by decide) s1 (by decide)
  let h := mkFin4Char (fun | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 1) (by decide) sSwap (by decide)
  let u := mkFin4Char (fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 0) (by decide) sSwap (by decide)
  let z := mkFin4Char (fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1) (by decide) sSwap (by decide)
  have huh : u * h = f := Subtype.ext (equivPreserving_ext fun x ↦ by fin_cases x <;> rfl)
  have hhf : h * f = h := Subtype.ext (equivPreserving_ext fun x ↦ by fin_cases x <;> rfl)
  have hgh : g * h = h := Subtype.ext (equivPreserving_ext fun x ↦ by fin_cases x <;> rfl)
  have hhz : h * z = g := Subtype.ext (equivPreserving_ext fun x ↦ by fin_cases x <;> rfl)
  refine ⟨f, g, ⟨h, ⟨huh ▸ greenLLE_mul_left u h, hhf ▸ greenLLE_mul_left h f⟩,
      ⟨hgh ▸ greenRLE_mul_right g h, hhz ▸ greenRLE_mul_right h z⟩⟩,
    fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have h1 : (1 : Fin 4) ∈ Set.range (equivPreservingFun f.1) := ⟨1, rfl⟩
    rw [range_eq_of_greenL_charSubmonoid hL] at h1
    obtain ⟨x, hx⟩ := h1
    fin_cases x <;> exact absurd hx (by decide)
  · have hg01 : Setoid.ker (equivPreservingFun g.1) 0 1 := rfl
    rw [← ker_eq_of_greenR_charSubmonoid hR] at hg01
    change equivPreservingFun f.1 0 = equivPreservingFun f.1 1 at hg01
    exact absurd hg01 (by decide)

end Witnesses

end Papers.arxiv_2310_19414
