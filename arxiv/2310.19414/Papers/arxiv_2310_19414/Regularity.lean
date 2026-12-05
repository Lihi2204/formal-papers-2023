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
# Regularity, Idempotents, and Inverse Subsemigroups of $T_{\mathbb{S}(I)}(X, \mathcal{P})$

Theory of von Neumann regular elements, regular semigroups, idempotent elements, and inverse
semigroups for the partition-preserving transformation semigroup $T_{\mathbb{S}(I)}(X, \mathcal{P})$
with characters in $\mathbb{S}(I) \le (\mathrm{End}(I))^{\mathrm{op}}$.

## Main declarations

- `isVonNeumannRegularElem_charSubsemigroup_iff`: characterization of von Neumann
  regular elements in $T_{\mathbb{S}(I)}(X, \mathcal{P})$.
- `isVonNeumannRegularElem_equivPreserving_iff_block_subset`: Pei's characterization of
  regular elements in $T(X, \mathcal{P})$ derived via character regularity.
- `Papers.arxiv_2310_19414.isRegular_charSubsemigroup_iff`: necessary and sufficient condition for
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ to be a regular semigroup.
- `isRegular_charSubsemigroup_of_group_like`, `permInvOpHom`,
  `Papers.arxiv_2310_19414.isRegular_charSubsemigroup_of_subgroup_perm`: regularity of
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ when $\mathbb{S}(I)$ is group-like or the image of a
  subgroup of $\mathrm{Sym}(I)$.
- `isRegular_equivPreserving_partition_iff`: Pei's global regularity theorem for
  $T(X, \mathcal{P})$ in terms of `Papers.arxiv_2310_19414.IsTrivialPartition`.
- `isIdempotentElem_charSubsemigroup_iff`: characterization of idempotent elements in
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$.
- `hasUniqueInverses_charSubsemigroup_iff`: necessary and sufficient condition for
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ to be an inverse semigroup.
- `Papers.arxiv_2310_19414.fin3TwoBlock`, `Papers.arxiv_2310_19414.fin3TwoBlockPartition`,
  `Papers.arxiv_2310_19414.fin2ConstOne`,
  `fin2IdOrConstOneSubsemigroup`, `fin2ConstOneSubsemigroup`,
  `Papers.arxiv_2310_19414.not_isTrivialPartition_fin3TwoBlock`,
  `Papers.arxiv_2310_19414.not_isRegular_equivPreserving_fin3TwoBlock`,
  `Papers.arxiv_2310_19414.isRegular_and_not_hasUniqueInverses_fin3TwoBlock_idOrConstOne`,
  `hasUniqueInverses_and_isRegular_fin3TwoBlock_constOne`: concrete witnesses on `Fin 3`
  with partition `{{0, 1}, {2}}` separating regularity of $T(X, \mathcal{P})$, regularity of
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$, and the inverse semigroup property.

## Source correspondence

- `main.tex` (Section 3):
  - Theorem `\label{regular-element}`: `isVonNeumannRegularElem_charSubsemigroup_iff`
  - Proposition (Pei 2005 Corollary 2.3): `isVonNeumannRegularElem_equivPreserving_iff_block_subset`
  - Theorem `\label{regular-semigroup}`: `isRegular_charSubsemigroup_iff`
  - Corollary `\label{group-SI-regular-TSIPX}`: `isRegular_charSubsemigroup_of_group_like`,
    `permInvOpHom`, `isRegular_charSubsemigroup_of_subgroup_perm`
  - Proposition `\label{regular-TXP}`: `isRegular_equivPreserving_partition_iff`
  - Proposition `\label{idmpotent}`: `isIdempotentElem_charSubsemigroup_iff`
  - Theorem `\label{inverse-semigroup}`: `hasUniqueInverses_charSubsemigroup_iff`
-/

@[expose] public section

namespace Papers.arxiv_2310_19414

open Semigroup

section Helpers

private lemma two_le_cardinal_set_iff {α : Type*} {s : Set α} :
    (2 : Cardinal) ≤ Cardinal.mk ↑s ↔ ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  rw [Cardinal.two_le_iff]
  exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩

private lemma not_two_le_cardinal_set_iff {α : Type*} {s : Set α} :
    ¬ (2 : Cardinal) ≤ Cardinal.mk ↑s ↔ s.Subsingleton := by
  rw [Cardinal.two_le_iff_one_lt, not_lt, Cardinal.mk_le_one_iff_set_subsingleton]

private lemma cardinal_block_eq_one_iff {X I : Type*} {P : I → Set X}
    (hs : IndexedPartition P) (i : I) :
    Cardinal.mk ↑(P i) = 1 ↔ (P i).Subsingleton := by
  refine ⟨fun h ↦ Cardinal.mk_le_one_iff_set_subsingleton.mp h.le, fun hsub ↦ ?_⟩
  exact Cardinal.mk_set_eq_one_iff.mpr ⟨hs.some i, Set.eq_singleton_iff_unique_mem.mpr
    ⟨hs.some_mem i, fun _ hx ↦ hsub hx (hs.some_mem i)⟩⟩

private def mkCharMember {X I : Type*} {P : I → Set X} (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} (α : S) (g : X → X)
    (hg : ∀ x : X, g x ∈ P (α.1.unop (hs.index x))) : charSubsemigroup hs S :=
  let hg_rel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (g x) (g y) := fun x y hxy ↦ by
    change hs.index (g x) = hs.index (g y)
    rw [hs.mem_iff_index_eq.mp (hg x), hs.mem_iff_index_eq.mp (hg y)]
    exact congrArg α.1.unop hxy
  let f₀ : equivPreserving hs.setoid := mkEquivPreserving hs.setoid g hg_rel
  have hf_char : partitionChar hs f₀ = α.1 := MulOpposite.unop_injective (funext fun i ↦ by
    rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
    simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hg (hs.some i)))
  ⟨f₀, mem_charSubsemigroup_iff.mpr (hf_char ▸ α.2)⟩

private lemma mkCharMember_apply {X I : Type*} {P : I → Set X} (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} (α : S) (g : X → X)
    (hg : ∀ x : X, g x ∈ P (α.1.unop (hs.index x))) (x : X) :
    equivPreservingFun (mkCharMember hs α g hg).1 x = g x := rfl

private lemma partitionChar_mkCharMember {X I : Type*} {P : I → Set X} (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} (α : S) (g : X → X)
    (hg : ∀ x : X, g x ∈ P (α.1.unop (hs.index x))) :
    partitionChar hs (mkCharMember hs α g hg).1 = α.1 :=
  MulOpposite.unop_injective (funext fun i ↦ by
    rw [partitionChar_apply, mkCharMember_apply]
    simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hg (hs.some i)))

private lemma charHom_mkCharMember {X I : Type*} {P : I → Set X} (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} (α : S) (g : X → X)
    (hg : ∀ x : X, g x ∈ P (α.1.unop (hs.index x))) :
    charHom hs S (mkCharMember hs α g hg) = α :=
  Subtype.ext (partitionChar_mkCharMember hs α g hg)

private lemma equivPreservingFun_sub_mul {X : Type*} {E : Setoid X}
    {S : Subsemigroup (equivPreserving E)} (a b : S) (x : X) :
    equivPreservingFun (a * b).1 x = equivPreservingFun b.1 (equivPreservingFun a.1 x) := rfl

end Helpers

section Regularity

variable {X I : Type*} {P : I → Set X}

/-- Characterization of von Neumann regular elements in $T_{\mathbb{S}(I)}(X, \mathcal{P})$:
$f$ is regular iff there exists $\alpha \in \mathbb{S}(I)$ with
$\chi^{(f)} \alpha \chi^{(f)} = \chi^{(f)}$ and
$P_i \cap \mathrm{range}(f) \subseteq f(P_{\alpha(i)})$ for all
$i \in \mathrm{range}(\chi^{(f)})$. -/
theorem isVonNeumannRegularElem_charSubsemigroup_iff {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f : charSubsemigroup hs S} :
    IsVonNeumannRegularElem f ↔
      ∃ α : S, partitionChar hs f.1 * α.1 * partitionChar hs f.1 = partitionChar hs f.1 ∧
        ∀ i ∈ Set.range (partitionChar hs f.1).unop,
          P i ∩ Set.range (equivPreservingFun f.1) ⊆ equivPreservingFun f.1 '' P (α.1.unop i) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨α, hα_reg, hα_sub⟩ ↦ ?_⟩
  · refine ⟨charHom hs S g, ?_, fun i _ y ⟨hyi, x, hfx⟩ ↦ ?_⟩
    · have hmul : f.1 * g.1 * f.1 = f.1 := congrArg Subtype.val hg.eq
      have hchar := congrArg (partitionChar hs) hmul
      simpa only [partitionChar_mul, coe_charHom_apply] using hchar
    · refine ⟨equivPreservingFun g.1 y, ?_, ?_⟩
      · simpa only [coe_charHom_apply] using apply_mem_block_of_partitionChar hs g.1 hyi
      · have hmul : f.1 * g.1 * f.1 = f.1 := congrArg Subtype.val hg.eq
        simpa only [← hfx, equivPreservingFun_mul] using
          congrArg (fun γ ↦ equivPreservingFun γ x) hmul
  · have hmem_range : ∀ {y : X}, y ∈ Set.range (equivPreservingFun f.1) →
        hs.index y ∈ Set.range (partitionChar hs f.1).unop := by
      rintro y ⟨w, rfl⟩
      refine ⟨hs.index w, ?_⟩
      exact (hs.mem_iff_index_eq.mp
        (apply_mem_block_of_partitionChar hs f.1 (hs.mem_index w))).symm
    have hex_pre : ∀ y : X, y ∈ Set.range (equivPreservingFun f.1) →
        ∃ x' ∈ P (α.1.unop (hs.index y)), equivPreservingFun f.1 x' = y := fun y hy ↦
      hα_sub (hs.index y) (hmem_range hy) ⟨hs.mem_index y, hy⟩
    let gFun : X → X := fun y ↦
      if hy : y ∈ Set.range (equivPreservingFun f.1) then Classical.choose (hex_pre y hy)
      else hs.some (α.1.unop (hs.index y))
    have hgFun_mem : ∀ y : X, gFun y ∈ P (α.1.unop (hs.index y)) := fun y ↦ by
      by_cases hy : y ∈ Set.range (equivPreservingFun f.1)
      · simpa only [gFun, hy, ↓reduceDIte] using (Classical.choose_spec (hex_pre y hy)).1
      · simpa only [gFun, hy, ↓reduceDIte] using hs.some_mem (α.1.unop (hs.index y))
    let g : charSubsemigroup hs S := mkCharMember hs α gFun hgFun_mem
    refine ⟨g, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
    have hy : equivPreservingFun f.1 x ∈ Set.range (equivPreservingFun f.1) := ⟨x, rfl⟩
    rw [equivPreservingFun_sub_mul, equivPreservingFun_sub_mul, mkCharMember_apply]
    simp only [gFun, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hex_pre (equivPreservingFun f.1 x) hy)).2

/-- Pei's characterization of regular elements in $T(X, \mathcal{P})$ via block-image inclusions,
derived from the character-subsemigroup criterion with $\mathbb{S}(I) = \top$. -/
theorem isVonNeumannRegularElem_equivPreserving_iff_block_subset (hs : IndexedPartition P)
    {f : equivPreserving hs.setoid} :
    IsVonNeumannRegularElem f ↔
      ∀ i : I, ∃ j : I, P i ∩ Set.range (equivPreservingFun f) ⊆ equivPreservingFun f '' P j := by
  classical
  rw [← (charSubsemigroupTopMulEquiv hs).symm.isVonNeumannRegularElem_iff,
    isVonNeumannRegularElem_charSubsemigroup_iff, charSubsemigroupTopMulEquiv_symm_apply]
  refine ⟨fun ⟨α, _, hα⟩ i ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi : i ∈ Set.range (partitionChar hs f).unop
    · exact ⟨α.1.unop i, hα i hi⟩
    · refine ⟨i, fun y ⟨hyi, x, hx⟩ ↦ False.elim (hi ⟨hs.index x, ?_⟩)⟩
      exact hs.eq_of_mem (hx ▸ apply_mem_block_of_partitionChar hs f (hs.mem_index x)) hyi
  · choose j hj using h
    refine ⟨⟨MulOpposite.op j, Subsemigroup.mem_top _⟩,
      MulOpposite.unop_injective (funext fun k ↦ ?_), fun i _ ↦ hj i⟩
    have hfk : equivPreservingFun f (hs.some k) ∈
        P ((partitionChar hs f).unop k) ∩ Set.range (equivPreservingFun f) :=
      ⟨apply_mem_block_of_partitionChar hs f (hs.some_mem k), hs.some k, rfl⟩
    obtain ⟨x, hxP, hfx⟩ := hj ((partitionChar hs f).unop k) hfk
    have hfx_mem : equivPreservingFun f (hs.some k) ∈
        P ((partitionChar hs f).unop (j ((partitionChar hs f).unop k))) :=
      hfx ▸ apply_mem_block_of_partitionChar hs f hxP
    have hjk : (partitionChar hs f).unop (j ((partitionChar hs f).unop k)) =
        (partitionChar hs f).unop k :=
      hs.eq_of_mem hfx_mem (apply_mem_block_of_partitionChar hs f (hs.some_mem k))
    exact hjk

/-- Necessary and sufficient condition for $T_{\mathbb{S}(I)}(X, \mathcal{P})$ to be a regular
semigroup: $\mathbb{S}(I)$ is regular, and every index whose preimage under some
$\alpha \in \mathbb{S}(I)$ has cardinality at least $2$ corresponds to a singleton block. -/
theorem isRegular_charSubsemigroup_iff (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    IsRegular (charSubsemigroup hs S) ↔
      IsRegular S ∧ ∀ α : S, ∀ i : I,
        2 ≤ Cardinal.mk ↑(α.1.unop ⁻¹' {i}) → Cardinal.mk ↑(P i) = 1 := by
  classical
  refine ⟨fun hreg ↦ ⟨IsRegular.of_surjective hreg (charHom hs S) (charHom_surjective hs S),
      fun α j hj ↦ ?_⟩, fun ⟨hSreg, hcard⟩ f ↦ ?_⟩
  · by_contra hne1
    have hnsub : ¬ (P j).Subsingleton := fun hsub ↦
      hne1 ((cardinal_block_eq_one_iff hs j).mpr hsub)
    obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ : ∃ y₁ ∈ P j, ∃ y₂ ∈ P j, y₁ ≠ y₂ := by
      by_contra h; push Not at h; exact hnsub fun _ hx _ hy ↦ h _ hx _ hy
    obtain ⟨ℓ, hℓ, k, hk, hℓk⟩ := two_le_cardinal_set_iff.mp hj
    let fFun : X → X := fun x ↦
      if hs.index x = ℓ then y₁
      else if hs.index x ∈ α.1.unop ⁻¹' {j} then y₂
      else hs.some (α.1.unop (hs.index x))
    have hfFun_mem : ∀ x : X, fFun x ∈ P (α.1.unop (hs.index x)) := fun x ↦ by
      by_cases hxℓ : hs.index x = ℓ
      · have hxj : α.1.unop (hs.index x) = j := by rw [hxℓ]; exact hℓ
        rw [hxj]; simp only [fFun, hxℓ, ↓reduceIte]; exact hy₁
      · by_cases hxj : hs.index x ∈ α.1.unop ⁻¹' {j}
        · have hxjeq : α.1.unop (hs.index x) = j := hxj
          rw [hxjeq]; simp only [fFun, hxℓ, hxj, ↓reduceIte]; exact hy₂
        · simp only [fFun, hxℓ, hxj, ↓reduceIte]; exact hs.some_mem _
    let f : charSubsemigroup hs S := mkCharMember hs α fFun hfFun_mem
    obtain ⟨β, -, hβ_sub⟩ := isVonNeumannRegularElem_charSubsemigroup_iff.mp (hreg f)
    have hchar_f : (partitionChar hs f.1).unop = α.1.unop :=
      congrArg MulOpposite.unop (partitionChar_mkCharMember hs α fFun hfFun_mem)
    have hj_range : j ∈ Set.range (partitionChar hs f.1).unop := ⟨ℓ, by rw [hchar_f]; exact hℓ⟩
    have hy₁_in : y₁ ∈ P j ∩ Set.range (equivPreservingFun f.1) :=
      ⟨hy₁, hs.some ℓ, by
        simp only [f, mkCharMember_apply, fFun, hs.index_some, ↓reduceIte]⟩
    have hy₂_in : y₂ ∈ P j ∩ Set.range (equivPreservingFun f.1) :=
      ⟨hy₂, hs.some k, by
        have hkℓ : hs.index (hs.some k) ≠ ℓ := by rw [hs.index_some]; exact hℓk.symm
        have hkj : hs.index (hs.some k) ∈ α.1.unop ⁻¹' {j} := by rw [hs.index_some]; exact hk
        simp only [f, mkCharMember_apply, fFun, hkℓ, hkj, ↓reduceIte]⟩
    obtain ⟨x₁, hx₁, hfx₁⟩ := hβ_sub j hj_range hy₁_in
    obtain ⟨x₂, hx₂, hfx₂⟩ := hβ_sub j hj_range hy₂_in
    have hidx : hs.index x₁ = hs.index x₂ :=
      (hs.mem_iff_index_eq.mp hx₁).trans (hs.mem_iff_index_eq.mp hx₂).symm
    have hf_eq : equivPreservingFun f.1 x₁ = equivPreservingFun f.1 x₂ := by
      simp only [f, mkCharMember_apply, fFun, hidx]
    exact hyne (hfx₁.symm.trans (hf_eq.trans hfx₂))
  · rw [isVonNeumannRegularElem_charSubsemigroup_iff]
    let α : S := charHom hs S f
    obtain ⟨β, hβ⟩ := hSreg α
    have hβ_eq : partitionChar hs f.1 * β.1 * partitionChar hs f.1 = partitionChar hs f.1 :=
      congrArg Subtype.val hβ.eq
    refine ⟨β, hβ_eq, fun i ⟨k, hk⟩ y ⟨hyi, x, hfx⟩ ↦ ?_⟩
    have hfib : β.1.unop i ∈ (partitionChar hs f.1).unop ⁻¹' {i} := by
      have hEval := congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop k) hβ_eq
      change (partitionChar hs f.1).unop (β.1.unop ((partitionChar hs f.1).unop k)) =
        (partitionChar hs f.1).unop k at hEval
      rw [hk] at hEval
      exact hEval
    by_cases h2 : 2 ≤ Cardinal.mk ↑((partitionChar hs f.1).unop ⁻¹' {i})
    · have hsub : (P i).Subsingleton :=
        (cardinal_block_eq_one_iff hs i).mp (hcard α i h2)
      have hmem := apply_mem_block_of_partitionChar hs f.1 (hs.some_mem (β.1.unop i))
      rw [show (partitionChar hs f.1).unop (β.1.unop i) = i from hfib] at hmem
      exact ⟨hs.some (β.1.unop i), hs.some_mem _, hsub hmem hyi⟩
    · have hsub : ((partitionChar hs f.1).unop ⁻¹' {i}).Subsingleton :=
        not_two_le_cardinal_set_iff.mp h2
      have hxfib : hs.index x ∈ (partitionChar hs f.1).unop ⁻¹' {i} :=
        hs.eq_of_mem (hfx ▸ apply_mem_block_of_partitionChar hs f.1 (hs.mem_index x)) hyi
      have hxidx : hs.index x = β.1.unop i := hsub hxfib hfib
      exact ⟨x, hs.mem_iff_index_eq.mpr hxidx, hfx⟩

/-- If $\mathbb{S}(I)$ contains $\mathrm{id}_I$ and every element of $\mathbb{S}(I)$ has a
two-sided inverse in $\mathbb{S}(I)$, then $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is regular. -/
theorem isRegular_charSubsemigroup_of_group_like (hs : IndexedPartition P)
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} (h1 : (1 : (Function.End I)ᵐᵒᵖ) ∈ S)
    (hinv : ∀ α ∈ S, ∃ β ∈ S, α * β = 1 ∧ β * α = 1) :
    IsRegular (charSubsemigroup hs S) := by
  classical
  let instGrp : Group S :=
    { one := ⟨1, h1⟩
      inv := fun α ↦ ⟨Classical.choose (hinv α.1 α.2), (Classical.choose_spec (hinv α.1 α.2)).1⟩
      one_mul := fun α ↦ Subtype.ext (one_mul α.1)
      mul_one := fun α ↦ Subtype.ext (mul_one α.1)
      inv_mul_cancel := fun α ↦ Subtype.ext (Classical.choose_spec (hinv α.1 α.2)).2.2 }
  have hSreg : IsRegular S :=
    @Monoid.IsUnitRegular.isRegular S instGrp.toMonoid (@Group.isUnitRegular S instGrp)
  refine (isRegular_charSubsemigroup_iff hs S).mpr ⟨hSreg, fun α i hi ↦ ?_⟩
  obtain ⟨β, _, hαβ, _⟩ := hinv α.1 α.2
  have hinj : Function.Injective α.1.unop := fun j₁ j₂ hj ↦ by
    have h1j : ∀ j : I, β.unop (α.1.unop j) = j := fun j ↦
      congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop j) hαβ
    rw [← h1j j₁, ← h1j j₂, hj]
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := two_le_cardinal_set_iff.mp hi
  exact False.elim (hne (hinj (hj₁.trans hj₂.symm)))

/-- Monoid homomorphism `Equiv.Perm I →* (Function.End I)ᵐᵒᵖ` sending a permutation $e$ to
`MulOpposite.op (⇑e⁻¹)`, converting composition order on `Equiv.Perm I` into diagram-order
multiplication in `(Function.End I)ᵐᵒᵖ`. -/
def permInvOpHom (I : Type*) : Equiv.Perm I →* (Function.End I)ᵐᵒᵖ where
  toFun e := MulOpposite.op (⇑e⁻¹)
  map_one' := MulOpposite.unop_injective rfl
  map_mul' e₁ e₂ := MulOpposite.unop_injective (funext fun i ↦ by
    change ((e₁ * e₂)⁻¹ : Equiv.Perm I) i = (e₂⁻¹ : Equiv.Perm I) ((e₁⁻¹ : Equiv.Perm I) i)
    simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply])

/-- Definitional unfolding of `Semigroup.permInvOpHom`. -/
lemma permInvOpHom_def (I : Type*) (e : Equiv.Perm I) :
    permInvOpHom I e = MulOpposite.op (⇑e⁻¹) := rfl

/-- Evaluation of `Semigroup.permInvOpHom`. -/
@[simp, grind =] theorem permInvOpHom_apply (I : Type*) (e : Equiv.Perm I) :
    permInvOpHom I e = MulOpposite.op (⇑e⁻¹) := rfl

/-- If $\mathbb{S}(I)$ is the image of a subgroup $G \le \mathrm{Sym}(I)$ under
`Semigroup.permInvOpHom I`, then $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is regular. -/
theorem isRegular_charSubsemigroup_of_subgroup_perm (hs : IndexedPartition P)
    (G : Subgroup (Equiv.Perm I)) :
    IsRegular (charSubsemigroup hs
      (Subsemigroup.map (permInvOpHom I).toMulHom G.toSubmonoid.toSubsemigroup)) := by
  refine isRegular_charSubsemigroup_of_group_like hs ?_ ?_
  · exact ⟨1, G.one_mem, map_one (permInvOpHom I)⟩
  · rintro _ ⟨e, heG, rfl⟩
    refine ⟨permInvOpHom I e⁻¹, Subsemigroup.mem_map_of_mem _ (G.inv_mem heG), ?_, ?_⟩
    · change permInvOpHom I e * permInvOpHom I e⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    · change permInvOpHom I e⁻¹ * permInvOpHom I e = 1
      rw [← map_mul, inv_mul_cancel, map_one]

/-- $T(X, \mathcal{P})$ is a regular semigroup iff $\mathcal{P}$ is a trivial partition. -/
theorem isRegular_equivPreserving_partition_iff (hs : IndexedPartition P) :
    IsRegular (equivPreserving hs.setoid) ↔ IsTrivialPartition hs :=
  isRegular_equivPreserving_iff.trans (isTrivialPartition_iff_setoid_eq_bot_or_top).symm

end Regularity

section IdempotentsAndInverse

variable {X I : Type*} {P : I → Set X}

/-- Characterization of idempotent elements in $T_{\mathbb{S}(I)}(X, \mathcal{P})$: $f$ is
idempotent iff $\chi^{(f)}$ is idempotent in $\mathbb{S}(I)$, $f$ restricts to an idempotent on
each block $P_i$ with $i \in \mathrm{range}(\chi^{(f)})$, and
$f(P_i) \subseteq f(P_{\chi^{(f)}(i)})$ for every $i \notin \mathrm{range}(\chi^{(f)})$. -/
theorem isIdempotentElem_charSubsemigroup_iff {hs : IndexedPartition P}
    {S : Subsemigroup (Function.End I)ᵐᵒᵖ} {f : charSubsemigroup hs S} :
    IsIdempotentElem f ↔
      IsIdempotentElem (charHom hs S f) ∧
        (∀ i ∈ Set.range (partitionChar hs f.1).unop, ∀ x ∈ P i,
          equivPreservingFun f.1 x ∈ P i ∧
            equivPreservingFun f.1 (equivPreservingFun f.1 x) = equivPreservingFun f.1 x) ∧
        (∀ i ∉ Set.range (partitionChar hs f.1).unop,
          equivPreservingFun f.1 '' P i ⊆
            equivPreservingFun f.1 '' P ((partitionChar hs f.1).unop i)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hchar, hrange, hnotrange⟩ ↦ ?_⟩
  · have hchar_idem : IsIdempotentElem (charHom hs S f) := by
      rw [isIdempotentElem_iff, ← map_mul, hf.eq]
    have hff : ∀ x : X, equivPreservingFun f.1 (equivPreservingFun f.1 x) =
        equivPreservingFun f.1 x := fun x ↦ by
      rw [← equivPreservingFun_sub_mul f f x, hf.eq]
    refine ⟨hchar_idem, fun i ⟨k, hk⟩ x hx ↦ ⟨?_, hff x⟩,
      fun i _ _ ⟨x, hx, hy⟩ ↦ ⟨equivPreservingFun f.1 x,
        apply_mem_block_of_partitionChar hs f.1 hx, hy ▸ hff x⟩⟩
    have hfix : (partitionChar hs f.1).unop i = i := by
      have hEval := congrArg (fun γ : S ↦ γ.1.unop k) hchar_idem.eq
      change (partitionChar hs f.1).unop ((partitionChar hs f.1).unop k) =
        (partitionChar hs f.1).unop k at hEval
      rwa [hk] at hEval
    exact hfix ▸ apply_mem_block_of_partitionChar hs f.1 hx
  · refine Subtype.ext (equivPreserving_ext fun x ↦ ?_)
    let i : I := hs.index x
    let j : I := (partitionChar hs f.1).unop i
    have hj_range : j ∈ Set.range (partitionChar hs f.1).unop := ⟨i, rfl⟩
    have hy_mem : equivPreservingFun f.1 x ∈ equivPreservingFun f.1 '' P j := by
      by_cases hi : i ∈ Set.range (partitionChar hs f.1).unop
      · obtain ⟨k, hk⟩ := hi
        have hfix : j = i := by
          have hEval := congrArg (fun γ : S ↦ γ.1.unop k) hchar.eq
          change (partitionChar hs f.1).unop ((partitionChar hs f.1).unop k) =
            (partitionChar hs f.1).unop k at hEval
          simpa only [j, hk] using hEval
        exact hfix ▸ ⟨x, hs.mem_index x, rfl⟩
      · exact hnotrange i hi ⟨x, hs.mem_index x, rfl⟩
    obtain ⟨z, hz, hfz⟩ := hy_mem
    rw [equivPreservingFun_sub_mul, ← hfz]
    exact (hrange j hj_range z hz).2

/-- Necessary and sufficient condition for $T_{\mathbb{S}(I)}(X, \mathcal{P})$ to be an inverse
semigroup (`Semigroup.HasUniqueInverses`): $\mathbb{S}(I)$ is an inverse semigroup, and for every
idempotent $\alpha \in E(\mathbb{S}(I))$ and every $i \in \mathrm{range}(\alpha)$, the block
$P_i$ is a singleton. -/
theorem hasUniqueInverses_charSubsemigroup_iff (hs : IndexedPartition P)
    (S : Subsemigroup (Function.End I)ᵐᵒᵖ) :
    HasUniqueInverses (charSubsemigroup hs S) ↔
      HasUniqueInverses S ∧
        ∀ α : S, IsIdempotentElem α → ∀ i ∈ Set.range α.1.unop, Cardinal.mk ↑(P i) = 1 := by
  classical
  refine ⟨fun hU ↦ ⟨HasUniqueInverses.of_surjective hU (charHom hs S) (charHom_surjective hs S),
      fun α hα j ⟨k, hk⟩ ↦ ?_⟩, fun ⟨hSU, hcard⟩ ↦ ?_⟩
  · by_contra hne1
    have hnsub : ¬ (P j).Subsingleton := fun hsub ↦
      hne1 ((cardinal_block_eq_one_iff hs j).mpr hsub)
    obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ P j, ∃ z ∈ P j, y ≠ z := by
      by_contra h; push Not at h; exact hnsub fun _ hx _ hy' ↦ h _ hx _ hy'
    have hαj : α.1.unop j = j := by
      have hEval := congrArg (fun γ : S ↦ γ.1.unop k) hα.eq
      change α.1.unop (α.1.unop k) = α.1.unop k at hEval
      rwa [hk] at hEval
    let fFun : X → X := fun x ↦
      if α.1.unop (hs.index x) = j then y else hs.some (α.1.unop (hs.index x))
    let gFun : X → X := fun x ↦
      if α.1.unop (hs.index x) = j then z else hs.some (α.1.unop (hs.index x))
    have hfFun_mem : ∀ x : X, fFun x ∈ P (α.1.unop (hs.index x)) := fun x ↦ by
      by_cases hx : α.1.unop (hs.index x) = j
      · simpa only [fFun, hx, ↓reduceIte] using hy
      · simp only [fFun, hx, ↓reduceIte]; exact hs.some_mem _
    have hgFun_mem : ∀ x : X, gFun x ∈ P (α.1.unop (hs.index x)) := fun x ↦ by
      by_cases hx : α.1.unop (hs.index x) = j
      · simpa only [gFun, hx, ↓reduceIte] using hz
      · simp only [gFun, hx, ↓reduceIte]; exact hs.some_mem _
    let f : charSubsemigroup hs S := mkCharMember hs α fFun hfFun_mem
    let g : charSubsemigroup hs S := mkCharMember hs α gFun hgFun_mem
    have hα_idem : ∀ i : I, α.1.unop (α.1.unop i) = α.1.unop i := fun i ↦
      congrArg (fun γ : S ↦ γ.1.unop i) hα.eq
    have hf_idem : IsIdempotentElem f := Subtype.ext (equivPreserving_ext fun x ↦ by
      rw [equivPreservingFun_sub_mul, mkCharMember_apply, mkCharMember_apply]
      by_cases hx : α.1.unop (hs.index x) = j
      · simp only [fFun, hx, ↓reduceIte, hs.mem_iff_index_eq.mp hy, hαj]
      · simp only [fFun, hx, ↓reduceIte, hs.index_some, hα_idem])
    have hg_idem : IsIdempotentElem g := Subtype.ext (equivPreserving_ext fun x ↦ by
      rw [equivPreservingFun_sub_mul, mkCharMember_apply, mkCharMember_apply]
      by_cases hx : α.1.unop (hs.index x) = j
      · simp only [gFun, hx, ↓reduceIte, hs.mem_iff_index_eq.mp hz, hαj]
      · simp only [gFun, hx, ↓reduceIte, hs.index_some, hα_idem])
    have hcomm := (hasUniqueInverses_iff_isRegular_and_comm.mp hU).2 hf_idem hg_idem
    have hy_eval := congrArg (fun γ : charSubsemigroup hs S ↦ equivPreservingFun γ.1 y) hcomm
    have hfg_y : equivPreservingFun (f * g).1 y = z := by
      rw [equivPreservingFun_sub_mul, mkCharMember_apply, mkCharMember_apply]
      simp only [fFun, gFun, hs.mem_iff_index_eq.mp hy, hαj, ↓reduceIte]
    have hgf_y : equivPreservingFun (g * f).1 y = y := by
      rw [equivPreservingFun_sub_mul, mkCharMember_apply, mkCharMember_apply]
      simp only [fFun, gFun, hs.mem_iff_index_eq.mp hy, hs.mem_iff_index_eq.mp hz, hαj, ↓reduceIte]
    exact hyz (hgf_y.symm.trans (hy_eval.symm.trans hfg_y))
  · obtain ⟨hSreg, hScomm⟩ := hasUniqueInverses_iff_isRegular_and_comm.mp hSU
    refine hasUniqueInverses_iff_isRegular_and_comm.mpr ⟨?_, fun f g hf hg ↦ ?_⟩
    · refine (isRegular_charSubsemigroup_iff hs S).mpr ⟨hSreg, fun α i hi ↦ ?_⟩
      obtain ⟨j, hj, -, _, _⟩ := two_le_cardinal_set_iff.mp hi
      obtain ⟨γ, hγ⟩ := hSreg α
      have hγα_idem : IsIdempotentElem (γ * α) := hγ.isIdempotentElem_mul_left
      have hj_range : i ∈ Set.range (γ * α).1.unop := by
        refine ⟨α.1.unop j, ?_⟩
        have hEval := congrArg (fun δ : S ↦ δ.1.unop j) hγ.eq
        change (γ * α).1.unop (α.1.unop j) = α.1.unop j at hEval
        rw [hEval]; exact hj
      exact hcard (γ * α) hγα_idem i hj_range
    · have hf_char : IsIdempotentElem (charHom hs S f) := by
        rw [isIdempotentElem_iff, ← map_mul, hf.eq]
      have hg_char : IsIdempotentElem (charHom hs S g) := by
        rw [isIdempotentElem_iff, ← map_mul, hg.eq]
      have hchar_comm : partitionChar hs (f.1 * g.1) = partitionChar hs (g.1 * f.1) := by
        have hcomm_char := congrArg Subtype.val (hScomm hf_char hg_char)
        simpa only [MulMemClass.coe_mul, coe_charHom_apply, ← partitionChar_mul] using hcomm_char
      refine Subtype.ext (equivPreserving_ext fun x ↦ ?_)
      let i : I := hs.index x
      let j : I := (partitionChar hs (f.1 * g.1)).unop i
      have hj_range : j ∈ Set.range (charHom hs S g).1.unop := by
        refine ⟨(partitionChar hs f.1).unop i, ?_⟩
        change (partitionChar hs g.1).unop ((partitionChar hs f.1).unop i) =
          (partitionChar hs (f.1 * g.1)).unop i
        rw [partitionChar_mul]; rfl
      have hsub : (P j).Subsingleton :=
        (cardinal_block_eq_one_iff hs j).mp (hcard (charHom hs S g) hg_char j hj_range)
      have hfg_mem : equivPreservingFun (f * g).1 x ∈ P j :=
        apply_mem_block_of_partitionChar hs (f.1 * g.1) (hs.mem_index x)
      have hgf_mem : equivPreservingFun (g * f).1 x ∈ P j := by
        change equivPreservingFun (g.1 * f.1) x ∈ P ((partitionChar hs (f.1 * g.1)).unop i)
        rw [hchar_comm]
        exact apply_mem_block_of_partitionChar hs (g.1 * f.1) (hs.mem_index x)
      exact hsub hfg_mem hgf_mem

end IdempotentsAndInverse

section Witnesses

/-- Two-block partition `{{0, 1}, {2}}` of `Fin 3` indexed by `Fin 2`. -/
def fin3TwoBlock : Fin 2 → Set (Fin 3) := fun i ↦ {x : Fin 3 | x.val / 2 = i.val}

/-- Definitional unfolding of `Semigroup.fin3TwoBlock`. -/
lemma fin3TwoBlock_def (i : Fin 2) :
    fin3TwoBlock i = {x : Fin 3 | x.val / 2 = i.val} := rfl

/-- Membership characterization for `Semigroup.fin3TwoBlock`. -/
@[simp, grind =] theorem mem_fin3TwoBlock_iff {i : Fin 2} {x : Fin 3} :
    x ∈ fin3TwoBlock i ↔ x.val / 2 = i.val := Iff.rfl

/-- `IndexedPartition` structure for `Semigroup.fin3TwoBlock`. -/
def fin3TwoBlockPartition : IndexedPartition fin3TwoBlock where
  eq_of_mem {x i j} hi hj := Fin.ext ((mem_fin3TwoBlock_iff.mp hi).symm.trans
    (mem_fin3TwoBlock_iff.mp hj))
  some i := ⟨2 * i.val, by omega⟩
  some_mem i := by rw [mem_fin3TwoBlock_iff]; dsimp only; omega
  index x := ⟨x.val / 2, by omega⟩
  mem_index x := by rw [mem_fin3TwoBlock_iff]

/-- The constant map `fun _ ↦ 1` in `(Function.End (Fin 2))ᵐᵒᵖ`. -/
def fin2ConstOne : (Function.End (Fin 2))ᵐᵒᵖ := MulOpposite.op fun _ : Fin 2 ↦ (1 : Fin 2)

/-- Definitional unfolding of `Semigroup.fin2ConstOne`. -/
lemma fin2ConstOne_def :
    fin2ConstOne = MulOpposite.op (fun _ : Fin 2 ↦ (1 : Fin 2)) := rfl

/-- Pointwise evaluation of `Semigroup.fin2ConstOne`. -/
@[simp, grind =] theorem fin2ConstOne_apply (i : Fin 2) : fin2ConstOne.unop i = 1 := rfl

/-- The 2-element band `{1, fin2ConstOne}` in `(Function.End (Fin 2))ᵐᵒᵖ`. -/
def fin2IdOrConstOneSubsemigroup : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ where
  carrier := {α | α = 1 ∨ α = fin2ConstOne}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul fin2ConstOne)
    · exact Or.inr (mul_one fin2ConstOne)
    · exact Or.inr (MulOpposite.unop_injective (funext fun i ↦ by
        change fin2ConstOne.unop (fin2ConstOne.unop i) = 1
        simp only [fin2ConstOne_apply]))

/-- Definitional unfolding of `Semigroup.fin2IdOrConstOneSubsemigroup`. -/
lemma fin2IdOrConstOneSubsemigroup_def :
    (fin2IdOrConstOneSubsemigroup : Set (Function.End (Fin 2))ᵐᵒᵖ) =
      {α | α = 1 ∨ α = fin2ConstOne} := rfl

/-- Membership characterization for `Semigroup.fin2IdOrConstOneSubsemigroup`. -/
@[simp, grind =] theorem mem_fin2IdOrConstOneSubsemigroup_iff {α : (Function.End (Fin 2))ᵐᵒᵖ} :
    α ∈ fin2IdOrConstOneSubsemigroup ↔ α = 1 ∨ α = fin2ConstOne := Iff.rfl

/-- The singleton subsemigroup `{fin2ConstOne}` in `(Function.End (Fin 2))ᵐᵒᵖ`. -/
def fin2ConstOneSubsemigroup : Subsemigroup (Function.End (Fin 2))ᵐᵒᵖ where
  carrier := {α | α = fin2ConstOne}
  mul_mem' := by
    rintro a b rfl rfl
    exact MulOpposite.unop_injective (funext fun i ↦ by
      change fin2ConstOne.unop (fin2ConstOne.unop i) = 1
      simp only [fin2ConstOne_apply])

/-- Definitional unfolding of `Semigroup.fin2ConstOneSubsemigroup`. -/
lemma fin2ConstOneSubsemigroup_def :
    (fin2ConstOneSubsemigroup : Set (Function.End (Fin 2))ᵐᵒᵖ) = {α | α = fin2ConstOne} := rfl

/-- Membership characterization for `Semigroup.fin2ConstOneSubsemigroup`. -/
@[simp, grind =] theorem mem_fin2ConstOneSubsemigroup_iff {α : (Function.End (Fin 2))ᵐᵒᵖ} :
    α ∈ fin2ConstOneSubsemigroup ↔ α = fin2ConstOne := Iff.rfl

private lemma fin3TwoBlock_one_eq_singleton : fin3TwoBlock 1 = ({2} : Set (Fin 3)) := by
  ext x
  rw [mem_fin3TwoBlock_iff, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- The partition `{{0, 1}, {2}}` on `Fin 3` is nontrivial. -/
theorem not_isTrivialPartition_fin3TwoBlock :
    ¬ IsTrivialPartition fin3TwoBlockPartition := by
  rw [not_isTrivialPartition_iff]
  refine ⟨⟨0, 0, mem_fin3TwoBlock_iff.mpr (by decide),
    1, mem_fin3TwoBlock_iff.mpr (by decide), by decide⟩, ⟨⟨0, 1, by decide⟩⟩⟩

/-- On `Fin 3` with partition `{{0, 1}, {2}}`, $T(X, \mathcal{P})$ is not regular. -/
theorem not_isRegular_equivPreserving_fin3TwoBlock :
    ¬ IsRegular (equivPreserving fin3TwoBlockPartition.setoid) :=
  fun h ↦ not_isTrivialPartition_fin3TwoBlock
    ((isRegular_equivPreserving_partition_iff fin3TwoBlockPartition).mp h)

/-- With $\mathbb{S}(I) = \{\mathrm{id}, \mathrm{const}_1\}$ on `Fin 2` and partition
`{{0, 1}, {2}}` on `Fin 3`, $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is regular but not an inverse
semigroup. -/
theorem isRegular_and_not_hasUniqueInverses_fin3TwoBlock_idOrConstOne :
    IsRegular (charSubsemigroup fin3TwoBlockPartition fin2IdOrConstOneSubsemigroup) ∧
      ¬ HasUniqueInverses
        (charSubsemigroup fin3TwoBlockPartition fin2IdOrConstOneSubsemigroup) := by
  refine ⟨(isRegular_charSubsemigroup_iff fin3TwoBlockPartition fin2IdOrConstOneSubsemigroup).mpr
      ⟨fun α ↦ ⟨α, ?_⟩, fun α i hi ↦ ?_⟩, fun hU ↦ ?_⟩
  · rw [isInnerInverse_iff]
    rcases mem_fin2IdOrConstOneSubsemigroup_iff.mp α.2 with h1 | hc
    · exact Subtype.ext (by simp only [MulMemClass.coe_mul, h1, mul_one])
    · exact Subtype.ext (MulOpposite.unop_injective (funext fun j ↦ by
        change α.1.unop (α.1.unop (α.1.unop j)) = α.1.unop j
        simp only [hc, fin2ConstOne_apply]))
  · rcases mem_fin2IdOrConstOneSubsemigroup_iff.mp α.2 with h1 | hc
    · have hsub : (α.1.unop ⁻¹' {i}).Subsingleton := fun j₁ hj₁ j₂ hj₂ ↦ by
        have h1j : ∀ j : Fin 2, α.1.unop j = j := fun j ↦ by rw [h1]; rfl
        exact (h1j j₁).symm.trans (hj₁.trans hj₂.symm |>.trans (h1j j₂))
      exact False.elim (not_two_le_cardinal_set_iff.mpr hsub hi)
    · fin_cases i
      · have hsub : (α.1.unop ⁻¹' {(0 : Fin 2)}).Subsingleton := fun j hmem ↦ by
          have hj1 : α.1.unop j = 1 := by rw [hc, fin2ConstOne_apply]
          exact False.elim (by revert hmem; change α.1.unop j = 0 → _; rw [hj1]; decide)
        exact False.elim (not_two_le_cardinal_set_iff.mpr hsub hi)
      · change Cardinal.mk ↑(fin3TwoBlock 1) = 1
        rw [fin3TwoBlock_one_eq_singleton, Cardinal.mk_singleton]
  · have hcond := ((hasUniqueInverses_charSubsemigroup_iff fin3TwoBlockPartition
      fin2IdOrConstOneSubsemigroup).mp hU).2
    let idS : fin2IdOrConstOneSubsemigroup :=
      ⟨1, mem_fin2IdOrConstOneSubsemigroup_iff.mpr (Or.inl rfl)⟩
    have hid_idem : IsIdempotentElem idS := Subtype.ext (mul_one 1)
    have h0_range : (0 : Fin 2) ∈ Set.range idS.1.unop := ⟨0, rfl⟩
    have hsub : (fin3TwoBlock 0).Subsingleton :=
      (cardinal_block_eq_one_iff fin3TwoBlockPartition 0).mp (hcond idS hid_idem 0 h0_range)
    have h01 : (0 : Fin 3) = 1 :=
      hsub (mem_fin3TwoBlock_iff.mpr (by decide)) (mem_fin3TwoBlock_iff.mpr (by decide))
    exact absurd h01 (by decide)

/-- With $\mathbb{S}(I) = \{\mathrm{const}_1\}$ on `Fin 2` and partition `{{0, 1}, {2}}` on
`Fin 3`, $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is an inverse semigroup (and hence regular). -/
theorem hasUniqueInverses_and_isRegular_fin3TwoBlock_constOne :
    HasUniqueInverses (charSubsemigroup fin3TwoBlockPartition fin2ConstOneSubsemigroup) ∧
      IsRegular (charSubsemigroup fin3TwoBlockPartition fin2ConstOneSubsemigroup) := by
  have hU :
      HasUniqueInverses (charSubsemigroup fin3TwoBlockPartition fin2ConstOneSubsemigroup) := by
    refine (hasUniqueInverses_charSubsemigroup_iff fin3TwoBlockPartition
      fin2ConstOneSubsemigroup).mpr ⟨fun α ↦ ?_, fun α _ i hi ↦ ?_⟩
    · let c : fin2ConstOneSubsemigroup :=
        ⟨fin2ConstOne, mem_fin2ConstOneSubsemigroup_iff.mpr rfl⟩
      have hαc : α = c := Subtype.ext (mem_fin2ConstOneSubsemigroup_iff.mp α.2)
      have hc_idem : c * c * c = c := Subtype.ext (MulOpposite.unop_injective (funext fun j ↦ by
        change c.1.unop (c.1.unop (c.1.unop j)) = c.1.unop j
        simp only [c, fin2ConstOne_apply]))
      refine ⟨c, ?_, fun β _ ↦ Subtype.ext (mem_fin2ConstOneSubsemigroup_iff.mp β.2)⟩
      dsimp only
      rw [hαc, isSemigroupInverse_iff]
      exact ⟨hc_idem, hc_idem⟩
    · obtain ⟨j, hj⟩ := hi
      have hi1 : i = 1 := by
        rw [← hj, mem_fin2ConstOneSubsemigroup_iff.mp α.2, fin2ConstOne_apply]
      rw [hi1, fin3TwoBlock_one_eq_singleton, Cardinal.mk_singleton]
  exact ⟨hU, (hasUniqueInverses_iff_isRegular_and_comm.mp hU).1⟩

end Witnesses

end Papers.arxiv_2310_19414
