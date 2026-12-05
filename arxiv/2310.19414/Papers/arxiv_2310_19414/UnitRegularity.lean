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
# Unit-Regularity of $T_{\mathbb{S}(I)}(X, \mathcal{P})$ and $T(X, \mathcal{P})$

Unit-regular elements and global unit-regularity for the partition-preserving transformation
monoid $T_{\mathbb{S}(I)}(X, \mathcal{P})$ (when $\mathbb{S}(I)$ is a submonoid of
$(\mathrm{End}(I))^{\mathrm{op}}$) and for the full partition-preserving monoid
$T(X, \mathcal{P})$, together with a concrete non-degenerate witness on a nontrivial two-block
partition of `Fin 4`.

## Main declarations

- `collapseCard_blockRestrict`, `deficitCard_blockRestrict`,
  `Papers.arxiv_2310_19414.isTransversal_ker_blockRestrict_comp`,
  `Papers.arxiv_2310_19414.exists_blockMap_collapseCard_ne_deficitCard`,
  `Papers.arxiv_2310_19414.isUnitRegular_top_endOp_iff_finite`,
  `isUnitRegular_equivPreserving_of_isTrivialPartition`: bridges connecting restricted
  block mappings, kernel transversals, collapse vs. range-deficiency cardinals, and
  D'Alarcao's unit-regularity theorem for full transformation monoids.
- `isUnitRegularElem_charSubmonoid_iff`: characterization of unit-regular elements in
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$.
- `Papers.arxiv_2310_19414.isUnitRegular_charSubmonoid_iff`: characterization of when
  $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is a unit-regular monoid.
- `isUnitRegular_equivPreserving_iff`: characterization of when $T(X, \mathcal{P})$ is
  unit-regular ($X$ is finite and $\mathcal{P}$ is trivial).
- `fin2PermSubmonoid`, `nontrivial_fin2PermSubmonoid`,
  `Papers.arxiv_2310_19414.fin2PermSubmonoid_ne_top`,
  `exists_unitRegular_charSubmonoid_not_isTrivialPartition`: concrete non-degenerate
  witness showing $T_{\mathbb{S}(I)}(X, \mathcal{P})$ can be unit-regular (and not a group) even
  when $\mathcal{P}$ is nontrivial and $T(X, \mathcal{P})$ fails unit-regularity.

## Source correspondence

- `main.tex` (Section 4):
  - Lemma `\label{lm-transveral}`: `Function.range_comp_isTransversal_ker`,
    `Papers.arxiv_2310_19414.isTransversal_ker_blockRestrict_comp`
  - Theorem `\label{uregular-element}`: `isUnitRegularElem_charSubmonoid_iff`
  - Lemma `\label{cf-not-df}`: `Function.exists_collapseCard_ne_deficitCard`,
    `Papers.arxiv_2310_19414.exists_blockMap_collapseCard_ne_deficitCard`
  - Theorem `\label{uregular-semigroup}`: `Papers.arxiv_2310_19414.isUnitRegular_charSubmonoid_iff`
  - Proposition `\label{pr-unit-reg-of-Tx}`: `Semigroup.isUnitRegular_endOp_iff_finite`,
    `Papers.arxiv_2310_19414.isUnitRegular_top_endOp_iff_finite`,
    `Papers.arxiv_2310_19414.isUnitRegular_equivPreserving_of_isTrivialPartition`
  - Proposition `\label{uregular-TXP}`: `Papers.arxiv_2310_19414.isUnitRegular_equivPreserving_iff`
-/

@[expose] public section

namespace Papers.arxiv_2310_19414

open Semigroup

section BlockRestrictionBridges

variable {X I : Type*} {P : I → Set X}

/-- The collapse cardinal of a restricted block map $P_j \to P_i$ induced by
$f \in T(X, \mathcal{P})$ equals the collapse cardinal of
`Set.domRestrict (P j) (equivPreservingFun f)`. -/
theorem collapseCard_blockRestrict {hs : IndexedPartition P} (f : equivPreserving hs.setoid)
    {j i : I} (hsub : equivPreservingFun f '' P j ⊆ P i) :
    Function.collapseCard
        (fun x : P j ↦ (⟨equivPreservingFun f x.1, hsub ⟨x.1, x.2, rfl⟩⟩ : P i)) =
      Function.collapseCard (Set.domRestrict (P j) (equivPreservingFun f)) := by
  let φ : P j → P i := fun x ↦ ⟨equivPreservingFun f x.1, hsub ⟨x.1, x.2, rfl⟩⟩
  let ψ : P j → X := Set.domRestrict (P j) (equivPreservingFun f)
  have hker : Setoid.ker φ = Setoid.ker ψ := Setoid.ext fun x y ↦ Subtype.ext_iff
  have hT : (Setoid.ker φ).IsTransversal
      (Set.range (Quotient.out : Quotient (Setoid.ker ψ) → P j)) :=
    hker ▸ Setoid.isTransversal_range_out (Setoid.ker ψ)
  exact (Function.collapseCard_eq_cardinal_compl hT).trans
    (Function.collapseCard_eq_cardinal_compl (Setoid.isTransversal_range_out (Setoid.ker ψ))).symm

/-- The range-deficiency cardinal of a restricted block map $P_j \to P_i$ induced by
$f \in T(X, \mathcal{P})$ equals the cardinality of $P_i \setminus f(P_j)$. -/
theorem deficitCard_blockRestrict {hs : IndexedPartition P} (f : equivPreserving hs.setoid)
    {j i : I} (hsub : equivPreservingFun f '' P j ⊆ P i) :
    Function.deficitCard
        (fun x : P j ↦ (⟨equivPreservingFun f x.1, hsub ⟨x.1, x.2, rfl⟩⟩ : P i)) =
      Cardinal.mk ↑(P i \ equivPreservingFun f '' P j) := by
  rw [Function.deficitCard_def]
  exact Cardinal.mk_congr
    { toFun := fun y ↦ ⟨y.1.1, y.1.2, fun ⟨x, hx, hfx⟩ ↦ y.2 ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun ⟨x, hx⟩ ↦ z.2.2 ⟨x.1, x.2, congrArg Subtype.val hx⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Whenever $f g f = f$ in $T(X, \mathcal{P})$ with $f(P_j) \subseteq P_i$ and
$g(P_i) \subseteq P_j$, the range of the composite restricted block map is a transversal of the
kernel of the restricted block map of $f$. -/
theorem isTransversal_ker_blockRestrict_comp {hs : IndexedPartition P}
    {f g : equivPreserving hs.setoid} (hfg : f * g * f = f) {j i : I}
    (hsub_f : equivPreservingFun f '' P j ⊆ P i)
    (hsub_g : equivPreservingFun g '' P i ⊆ P j) :
    (Setoid.ker
        (fun x : P j ↦ (⟨equivPreservingFun f x.1, hsub_f ⟨x.1, x.2, rfl⟩⟩ : P i))).IsTransversal
      (Set.range
        ((fun y : P i ↦ (⟨equivPreservingFun g y.1, hsub_g ⟨y.1, y.2, rfl⟩⟩ : P j)) ∘
          (fun x : P j ↦ (⟨equivPreservingFun f x.1, hsub_f ⟨x.1, x.2, rfl⟩⟩ : P i)))) :=
  Function.range_comp_isTransversal_ker fun x ↦ Subtype.ext <| by
    simpa only [equivPreservingFun_mul] using congrArg (fun γ ↦ equivPreservingFun γ x.1) hfg

/-- Whenever two blocks $P_j, P_i$ of an indexed partition have unequal cardinalities or either is
infinite, there exists a block map $P_j \to P_i$ whose collapse cardinal differs from its
range-deficiency cardinal. -/
theorem exists_blockMap_collapseCard_ne_deficitCard (hs : IndexedPartition P) (j i : I)
    (h : Cardinal.mk ↑(P j) ≠ Cardinal.mk ↑(P i) ∨ Infinite ↑(P j) ∨ Infinite ↑(P i)) :
    ∃ hmap : P j → P i, Function.collapseCard hmap ≠ Function.deficitCard hmap := by
  have : Nonempty ↑(P j) := ⟨hs.some j, hs.some_mem j⟩
  have : Nonempty ↑(P i) := ⟨hs.some i, hs.some_mem i⟩
  exact Function.exists_collapseCard_ne_deficitCard h

/-- The top submonoid `(⊤ : Submonoid (Function.End I)ᵐᵒᵖ)` is unit-regular iff `I` is finite. -/
theorem isUnitRegular_top_endOp_iff_finite {I : Type*} :
    Monoid.IsUnitRegular (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) ↔ Finite I :=
  (MulEquiv.isUnitRegular_iff (Submonoid.topEquiv :
    (⊤ : Submonoid (Function.End I)ᵐᵒᵖ) ≃* (Function.End I)ᵐᵒᵖ)).trans
    isUnitRegular_endOp_iff_finite

/-- For a trivial indexed partition `hs`, `equivPreserving hs.setoid` is unit-regular iff `X` is
finite. -/
theorem isUnitRegular_equivPreserving_of_isTrivialPartition {hs : IndexedPartition P}
    (htriv : IsTrivialPartition hs) :
    Monoid.IsUnitRegular (equivPreserving hs.setoid) ↔ Finite X :=
  (MulEquiv.isUnitRegular_iff (equivPreservingMulEquivEndOpOfIsTrivialPartition htriv)).trans
    isUnitRegular_endOp_iff_finite

end BlockRestrictionBridges

section UnitRegularElements

variable {X I : Type*} {P : I → Set X}

private lemma char_inv_apply_eq {hs : IndexedPartition P} {f : equivPreserving hs.setoid}
    {α : (Function.End I)ᵐᵒᵖ}
    (hchar : partitionChar hs f * α * partitionChar hs f = partitionChar hs f)
    {k i : I} (hk : (partitionChar hs f).unop k = i) :
    (partitionChar hs f).unop (α.unop i) = i := by
  have hmul : (partitionChar hs f * α * partitionChar hs f).unop k =
      (partitionChar hs f).unop k :=
    congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop k) hchar
  change (partitionChar hs f).unop (α.unop ((partitionChar hs f).unop k)) =
      (partitionChar hs f).unop k at hmul
  rwa [hk] at hmul

private lemma blockEquiv_of_collapseCard_eq_deficitCard {hs : IndexedPartition P}
    (f : equivPreserving hs.setoid) {i j : I} (hsub : equivPreservingFun f '' P j ⊆ P i)
    (hcol : Function.collapseCard (Set.domRestrict (P j) (equivPreservingFun f)) =
      Cardinal.mk ↑(P i \ equivPreservingFun f '' P j)) :
    ∃ e : P i ≃ P j,
      ∀ w : P i, w.1 ∈ equivPreservingFun f '' P j → equivPreservingFun f (e w).1 = w.1 := by
  classical
  let φ : P j → P i := fun x ↦ ⟨equivPreservingFun f x.1, hsub ⟨x.1, x.2, rfl⟩⟩
  have hcd : Function.collapseCard φ = Function.deficitCard φ :=
    (collapseCard_blockRestrict f hsub).trans (hcol.trans (deficitCard_blockRestrict f hsub).symm)
  let T : Set ↑(P j) := Set.range (Quotient.out : Quotient (Setoid.ker φ) → P j)
  have hcompl : Cardinal.mk ↑((Set.range φ)ᶜ : Set ↑(P i)) = Cardinal.mk ↑(Tᶜ : Set ↑(P j)) := by
    rw [← Function.deficitCard_def, ← Function.collapseCard_def, hcd]
  obtain ⟨e₂⟩ := Cardinal.eq.mp hcompl
  let e₁ : ↑(Set.range φ) ≃ ↑T :=
    (Setoid.quotientKerEquivRange φ).symm.trans
      (Equiv.ofInjective (Quotient.out : Quotient (Setoid.ker φ) → P j) Quotient.out_injective)
  let e : P i ≃ P j :=
    (Equiv.Set.sumCompl (Set.range φ)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl T))
  refine ⟨e, fun w ⟨x, hx, hfx⟩ ↦ ?_⟩
  let z₀ : P j := ⟨x, hx⟩
  have hmem : w ∈ Set.range φ := ⟨z₀, Subtype.ext hfx⟩
  have hsum : (Equiv.Set.sumCompl (Set.range φ)).symm w = Sum.inl ⟨w, hmem⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_mem hmem
  have he_apply : e w = (e₁ ⟨w, hmem⟩).1 := by
    simp only [e, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
  have hq : (Setoid.quotientKerEquivRange φ).symm ⟨w, hmem⟩ = Quotient.mk (Setoid.ker φ) z₀ :=
    (Setoid.quotientKerEquivRange φ).symm_apply_eq.mpr (Subtype.ext (Subtype.ext hfx.symm))
  have he₁_eq : (e₁ ⟨w, hmem⟩).1 = (Quotient.mk (Setoid.ker φ) z₀).out := by
    simp only [e₁, Equiv.trans_apply, hq]; rfl
  have hker : φ (Quotient.mk (Setoid.ker φ) z₀).out = φ z₀ := Setoid.ker_apply_mk_out z₀
  rw [he_apply, he₁_eq]
  exact (congrArg Subtype.val hker).trans hfx

/-- Characterization of unit-regular elements in $T_{\mathbb{S}(I)}(X, \mathcal{P})$: an element
$f \in T_{\mathbb{S}(I)}(X, \mathcal{P})$ is unit-regular iff there exists
$\alpha \in U(\mathbb{S}(I))$ satisfying $\chi^{(f)} \alpha \chi^{(f)} = \chi^{(f)}$, the
range-containment condition $P_i \cap \mathrm{range}(f) \subseteq f(P_{i\alpha})$ for
$i \in \mathrm{range}(\chi^{(f)})$, cardinal equality $|P_i| = |P_{i\alpha}|$ for all $i \in I$,
and collapse-vs-deficiency equality on $f_{\upharpoonright P_{i\alpha}}$ for all
$i \in \mathrm{range}(\chi^{(f)})$. -/
theorem isUnitRegularElem_charSubmonoid_iff {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} {f : charSubmonoid hs S} :
    Monoid.IsUnitRegularElem f ↔
      ∃ α : Sˣ,
        partitionChar hs f.1 * α.1 * partitionChar hs f.1 = partitionChar hs f.1 ∧
        (∀ i ∈ Set.range (partitionChar hs f.1).unop,
          P i ∩ Set.range (equivPreservingFun f.1) ⊆ equivPreservingFun f.1 '' P (α.1.1.unop i)) ∧
        (∀ i : I, Cardinal.mk ↑(P i) = Cardinal.mk ↑(P (α.1.1.unop i))) ∧
        (∀ i ∈ Set.range (partitionChar hs f.1).unop,
          Function.collapseCard (Set.domRestrict (P (α.1.1.unop i)) (equivPreservingFun f.1)) =
            Cardinal.mk ↑(P i \ equivPreservingFun f.1 '' P (α.1.1.unop i))) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨α, hchar, hrange, hcard, hcd⟩ ↦ ?_⟩
  · let α : Sˣ := Units.map (charMonoidHom hs S) g
    have hg_val : f.1 * (g : charSubmonoid hs S).1 * f.1 = f.1 :=
      congrArg (fun γ : charSubmonoid hs S ↦ γ.1) hg
    have hg_unit : IsUnit (g : charSubmonoid hs S).1 :=
      (isUnit_charSubmonoid_iff.mp g.isUnit).1
    have hg_block : ∀ i : I,
        Function.Bijective (inducedBlockMap hs (g : charSubmonoid hs S).1 i) :=
      ((isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char hs).mp hg_unit).1
    have hα_eq : (α.1 : (Function.End I)ᵐᵒᵖ) = partitionChar hs (g : charSubmonoid hs S).1 := rfl
    have hchar_f : partitionChar hs f.1 * α.1.1 * partitionChar hs f.1 = partitionChar hs f.1 := by
      rw [hα_eq, ← partitionChar_mul, ← partitionChar_mul, hg_val]
    refine ⟨α, hchar_f, ?_, ?_, ?_⟩
    · intro i _ y ⟨hyi, x, hfx⟩
      refine ⟨equivPreservingFun (g : charSubmonoid hs S).1 y, ?_, ?_⟩
      · simpa only [hα_eq] using apply_mem_block_of_partitionChar hs _ hyi
      · simpa only [equivPreservingFun_mul, hfx] using
          congrArg (fun γ ↦ equivPreservingFun γ x) hg_val
    · intro i
      exact Cardinal.mk_congr (Equiv.ofBijective
        (inducedBlockMap hs (g : charSubmonoid hs S).1 i) (hg_block i))
    · rintro i ⟨k, hk⟩
      have hsub_f : equivPreservingFun f.1 '' P (α.1.1.unop i) ⊆ P i :=
        (partitionChar_eq_iff hs).mp (char_inv_apply_eq hchar_f hk)
      have hsub_g : equivPreservingFun (g : charSubmonoid hs S).1 '' P i ⊆ P (α.1.1.unop i) := by
        simpa only [hα_eq] using image_subset_of_partitionChar hs (g : charSubmonoid hs S).1 i
      let φ : P (α.1.1.unop i) → P i :=
        fun x ↦ ⟨equivPreservingFun f.1 x.1, hsub_f ⟨x.1, x.2, rfl⟩⟩
      let ψ : P i → P (α.1.1.unop i) :=
        fun y ↦ ⟨equivPreservingFun (g : charSubmonoid hs S).1 y.1, hsub_g ⟨y.1, y.2, rfl⟩⟩
      have hα_unop : (partitionChar hs (g : charSubmonoid hs S).1).unop i = α.1.1.unop i :=
        congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop i) hα_eq.symm
      have hψ_bij : Function.Bijective ψ := by
        refine ⟨fun y₁ y₂ hy ↦ (hg_block i).1 (Subtype.ext (congrArg Subtype.val hy)), fun z ↦ ?_⟩
        have hz_mem : z.1 ∈ P ((partitionChar hs (g : charSubmonoid hs S).1).unop i) := by
          rw [hα_unop]; exact z.2
        obtain ⟨y, hy⟩ := (hg_block i).2 ⟨z.1, hz_mem⟩
        exact ⟨y, Subtype.ext (congrArg Subtype.val hy)⟩
      let eψ : P i ≃ P (α.1.1.unop i) := Equiv.ofBijective ψ hψ_bij
      have hT : (Setoid.ker φ).IsTransversal (Set.range (ψ ∘ φ)) :=
        isTransversal_ker_blockRestrict_comp hg_val hsub_f hsub_g
      have hcol : Function.collapseCard φ =
          Cardinal.mk ↑((Set.range (ψ ∘ φ))ᶜ : Set ↑(P (α.1.1.unop i))) :=
        Function.collapseCard_eq_cardinal_compl hT
      have hcompl : Cardinal.mk ↑((Set.range (ψ ∘ φ))ᶜ : Set ↑(P (α.1.1.unop i))) =
          Function.deficitCard φ := by
        rw [Function.deficitCard_def]
        symm
        refine Cardinal.mk_congr
          { toFun := fun y ↦ ⟨eψ y.1, fun ⟨x, hx⟩ ↦ y.2 ⟨x, eψ.injective hx⟩⟩
            invFun := fun z ↦ ⟨eψ.symm z.1, fun ⟨x, hx⟩ ↦ z.2 ⟨x, eψ.eq_symm_apply.mp hx⟩⟩
            left_inv := fun y ↦ Subtype.ext (eψ.symm_apply_apply y.1)
            right_inv := fun z ↦ Subtype.ext (eψ.apply_symm_apply z.1) }
      rw [← collapseCard_blockRestrict f.1 hsub_f, hcol, hcompl,
        deficitCard_blockRestrict f.1 hsub_f]
  · have hbij_block : ∀ i : I,
        ∃ e : P i ≃ P (α.1.1.unop i),
          i ∈ Set.range (partitionChar hs f.1).unop →
            ∀ w : P i, w.1 ∈ equivPreservingFun f.1 '' P (α.1.1.unop i) →
              equivPreservingFun f.1 (e w).1 = w.1 := fun i ↦ by
      by_cases hi : i ∈ Set.range (partitionChar hs f.1).unop
      · obtain ⟨k, hk⟩ := hi
        have hsub : equivPreservingFun f.1 '' P (α.1.1.unop i) ⊆ P i :=
          (partitionChar_eq_iff hs).mp (char_inv_apply_eq hchar hk)
        obtain ⟨e, he⟩ := blockEquiv_of_collapseCard_eq_deficitCard f.1 hsub (hcd i ⟨k, hk⟩)
        exact ⟨e, fun _ ↦ he⟩
      · obtain ⟨e⟩ := Cardinal.eq.mp (hcard i)
        exact ⟨e, fun hmem ↦ (hi hmem).elim⟩
    choose e he using hbij_block
    obtain ⟨u, hu_eval, _⟩ := exists_unitEquiv_charSubmonoid_of_bijective hs α e
    refine ⟨u, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
    simp only [Submonoid.coe_mul, equivPreservingFun_mul]
    let y := equivPreservingFun f.1 x
    let i := hs.index y
    have hy_mem : y ∈ P i := hs.mem_index y
    have hy_char : y ∈ P ((partitionChar hs f.1).unop (hs.index x)) :=
      apply_mem_block_of_partitionChar hs f.1 (hs.mem_index x)
    have hi_eq : i = (partitionChar hs f.1).unop (hs.index x) := hs.eq_of_mem hy_mem hy_char
    have hi_range : i ∈ Set.range (partitionChar hs f.1).unop := ⟨hs.index x, hi_eq.symm⟩
    have hy_img : y ∈ equivPreservingFun f.1 '' P (α.1.1.unop i) :=
      hrange i hi_range ⟨hy_mem, x, rfl⟩
    have hu_y : equivPreservingFun (u : charSubmonoid hs S).1 y = (e i ⟨y, hy_mem⟩ : X) :=
      hu_eval i ⟨y, hy_mem⟩
    change equivPreservingFun f.1 (equivPreservingFun (u : charSubmonoid hs S).1 y) = y
    rw [hu_y]
    exact he i hi_range ⟨y, hy_mem⟩ hy_img

end UnitRegularElements

section UnitRegularSemigroups

variable {X I : Type*} {P : I → Set X}

private lemma exists_charSubmonoid_of_blockMap {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} (α : S) (j : I) (h : P j → P (α.1.unop j)) :
    ∃ f : charSubmonoid hs S,
      partitionChar hs f.1 = α.1 ∧
        ∀ x : P j, equivPreservingFun f.1 x.1 = (h x : X) := by
  classical
  let g : X → X := fun x ↦
    if hx : x ∈ P j then (h ⟨x, hx⟩ : X) else hs.some (α.1.unop (hs.index x))
  have hg_mem : ∀ x : X, g x ∈ P (α.1.unop (hs.index x)) := fun x ↦ by
    by_cases hx : x ∈ P j
    · have hj : hs.index x = j := hs.mem_iff_index_eq.mp hx
      simpa only [g, hx, ↓reduceDIte, hj] using (h ⟨x, hx⟩).2
    · simp only [g, hx, ↓reduceDIte, hs.some_mem]
  have hg_rel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (g x) (g y) := fun x y hxy ↦ by
    change hs.index (g x) = hs.index (g y)
    rw [hs.mem_iff_index_eq.mp (hg_mem x), hs.mem_iff_index_eq.mp (hg_mem y)]
    exact congrArg α.1.unop hxy
  let f₀ : equivPreserving hs.setoid := mkEquivPreserving hs.setoid g hg_rel
  have hf_char : partitionChar hs f₀ = α.1 := MulOpposite.unop_injective (funext fun i ↦ by
    rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
    simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hg_mem (hs.some i)))
  let f : charSubmonoid hs S := ⟨f₀, mem_charSubmonoid_iff.mpr (hf_char ▸ α.2)⟩
  refine ⟨f, hf_char, fun x ↦ ?_⟩
  change g x.1 = (h x : X)
  simp only [g, x.2, ↓reduceDIte]

private lemma not_isUnitRegular_of_exists_blockMap_ne {hs : IndexedPartition P}
    {S : Submonoid (Function.End I)ᵐᵒᵖ} (hreg : Monoid.IsUnitRegular (charSubmonoid hs S))
    (α : Sˣ) (j : I) (h : P j → P (α.1.1.unop j))
    (hne : Function.collapseCard h ≠ Function.deficitCard h) : False := by
  obtain ⟨f, hf_char, hf_eval⟩ := exists_charSubmonoid_of_blockMap (hs := hs) α.1 j h
  obtain ⟨β, hchar, -, -, hcd⟩ := isUnitRegularElem_charSubmonoid_iff.mp (hreg f)
  have hmul_S : α.1 * β.1 * α.1 = α.1 := Subtype.ext (by
    change α.1.1 * β.1.1 * α.1.1 = α.1.1
    rw [← hf_char]; exact hchar)
  have hβ_eq : β.1 = (↑α⁻¹ : S) := by
    calc β.1 = ↑α⁻¹ * (α.1 * β.1 * α.1) * ↑α⁻¹ := by
          simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left]
      _ = (↑α⁻¹ : S) := by rw [hmul_S, Units.inv_mul, one_mul]
  let k : I := α.1.1.unop j
  have hk_range : k ∈ Set.range (partitionChar hs f.1).unop :=
    ⟨j, congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop j) hf_char⟩
  have hβk : β.1.1.unop k = j := by
    have hmul1 : α.1.1 * β.1.1 = 1 :=
      congrArg Subtype.val (show α.1 * β.1 = 1 by rw [hβ_eq, Units.mul_inv])
    have h1 := congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop j) hmul1
    change β.1.1.unop (α.1.1.unop j) = j at h1
    exact h1
  have hcd_k := hcd k hk_range
  rw [hβk] at hcd_k
  have hsub : equivPreservingFun f.1 '' P j ⊆ P k := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf_eval ⟨x, hx⟩]
    exact (h ⟨x, hx⟩).2
  have hphi : (fun x : P j ↦ (⟨equivPreservingFun f.1 x.1, hsub ⟨x.1, x.2, rfl⟩⟩ : P k)) = h :=
    funext fun x ↦ Subtype.ext (hf_eval x)
  have heq : Function.collapseCard h = Function.deficitCard h := by
    rw [← hphi, collapseCard_blockRestrict f.1 hsub, deficitCard_blockRestrict f.1 hsub]
    exact hcd_k
  exact hne heq

/-- Characterization of when $T_{\mathbb{S}(I)}(X, \mathcal{P})$ is a unit-regular monoid: iff
$\mathbb{S}(I)$ is unit-regular, every unit $\alpha \in U(\mathbb{S}(I))$ preserves block
cardinalities $|P_i| = |P_{i\alpha}|$, every block $P_i$ is finite, and any block $P_i$ having at
least two preimage indices under some $\beta \in \mathbb{S}(I)$ is a singleton. -/
theorem isUnitRegular_charSubmonoid_iff (hs : IndexedPartition P)
    (S : Submonoid (Function.End I)ᵐᵒᵖ) :
    Monoid.IsUnitRegular (charSubmonoid hs S) ↔
      Monoid.IsUnitRegular S ∧
      (∀ α : Sˣ, ∀ i : I, Cardinal.mk ↑(P i) = Cardinal.mk ↑(P (α.1.1.unop i))) ∧
      (∀ i : I, Finite ↑(P i)) ∧
      (∀ β : S, ∀ i : I, 2 ≤ Cardinal.mk ↑(β.1.unop ⁻¹' {i}) → Cardinal.mk ↑(P i) = 1) := by
  classical
  refine ⟨fun hreg ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨hS, hcard, hfin, hsingle⟩ f ↦ ?_⟩
  · exact Monoid.IsUnitRegular.of_surjective hreg (charMonoidHom hs S)
      (charMonoidHom_surjective hs S)
  · intro α j
    by_contra hne
    obtain ⟨h, hcd⟩ := exists_blockMap_collapseCard_ne_deficitCard hs j (α.1.1.unop j)
      (Or.inl hne)
    exact not_isUnitRegular_of_exists_blockMap_ne hreg α j h hcd
  · intro j
    by_contra hnotfin
    have hinf : Infinite ↑(P j) := not_finite_iff_infinite.mp hnotfin
    obtain ⟨h, hcd⟩ := exists_blockMap_collapseCard_ne_deficitCard hs j ((1 : Sˣ).1.1.unop j)
      (Or.inr (Or.inl hinf))
    exact not_isUnitRegular_of_exists_blockMap_ne hreg (1 : Sˣ) j h hcd
  · intro β i hpre
    by_contra hne1
    have hnot_sub : ¬ Subsingleton ↑(P i) := fun hsub ↦
      hne1 (Cardinal.eq_one_iff_unique.mpr ⟨hsub, ⟨hs.some i, hs.some_mem i⟩⟩)
    have : Nontrivial ↑(P i) := not_subsingleton_iff_nontrivial.mp hnot_sub
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, hyne⟩ := exists_pair_ne ↑(P i)
    have hyne' : y₁ ≠ y₂ := fun heq ↦ hyne (Subtype.ext heq)
    obtain ⟨⟨l, hl⟩, ⟨k, hk⟩, hlne⟩ := Cardinal.two_le_iff.mp hpre
    have hlne' : l ≠ k := fun heq ↦ hlne (Subtype.ext heq)
    have hl_eq : β.1.unop l = i := hl
    have hk_eq : β.1.unop k = i := hk
    let g₀ : I → X := fun t ↦
      if t = l then y₁ else if t = k then y₂ else hs.some (β.1.unop t)
    let g : X → X := fun x ↦ g₀ (hs.index x)
    have hg_mem : ∀ x : X, g x ∈ P (β.1.unop (hs.index x)) := fun x ↦ by
      dsimp only [g, g₀]
      split_ifs with h1 h2
      · rw [h1, hl_eq]; exact hy₁
      · rw [h2, hk_eq]; exact hy₂
      · exact hs.some_mem _
    have hg_rel : ∀ ⦃x y : X⦄, hs.setoid x y → hs.setoid (g x) (g y) := fun x y hxy ↦ by
      change hs.index (g x) = hs.index (g y)
      rw [hs.mem_iff_index_eq.mp (hg_mem x), hs.mem_iff_index_eq.mp (hg_mem y)]
      exact congrArg β.1.unop hxy
    let f₀ : equivPreserving hs.setoid := mkEquivPreserving hs.setoid g hg_rel
    have hf_char : partitionChar hs f₀ = β.1 := MulOpposite.unop_injective (funext fun t ↦ by
      rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
      simpa only [hs.index_some] using hs.mem_iff_index_eq.mp (hg_mem (hs.some t)))
    let f : charSubmonoid hs S := ⟨f₀, mem_charSubmonoid_iff.mpr (hf_char ▸ β.2)⟩
    obtain ⟨α, -, hrange, -, -⟩ := isUnitRegularElem_charSubmonoid_iff.mp (hreg f)
    have hi_range : i ∈ Set.range (partitionChar hs f.1).unop :=
      ⟨l, (congrArg (fun γ : (Function.End I)ᵐᵒᵖ ↦ γ.unop l) hf_char).trans hl_eq⟩
    have hy1_mem : y₁ ∈ P i ∩ Set.range (equivPreservingFun f.1) := by
      refine ⟨hy₁, hs.some l, ?_⟩
      change g (hs.some l) = y₁
      simp only [g, g₀, hs.index_some, ↓reduceIte]
    have hy2_mem : y₂ ∈ P i ∩ Set.range (equivPreservingFun f.1) := by
      refine ⟨hy₂, hs.some k, ?_⟩
      change g (hs.some k) = y₂
      simp only [g, g₀, hs.index_some, hlne'.symm, ↓reduceIte]
    obtain ⟨x₁, hx₁P, hx₁⟩ := hrange i hi_range hy1_mem
    obtain ⟨x₂, hx₂P, hx₂⟩ := hrange i hi_range hy2_mem
    have hidx12 : hs.index x₁ = hs.index x₂ :=
      (hs.mem_iff_index_eq.mp hx₁P).trans (hs.mem_iff_index_eq.mp hx₂P).symm
    have heq12 : equivPreservingFun f.1 x₁ = equivPreservingFun f.1 x₂ :=
      congrArg g₀ hidx12
    exact hyne' (hx₁.symm.trans (heq12.trans hx₂))
  · let β : S := ⟨partitionChar hs f.1, f.2⟩
    obtain ⟨α, hα⟩ := hS β
    have hchar : partitionChar hs f.1 * α.1.1 * partitionChar hs f.1 = partitionChar hs f.1 :=
      congrArg Subtype.val hα
    refine isUnitRegularElem_charSubmonoid_iff.mpr ⟨α, hchar, ?_, hcard α, ?_⟩
    · rintro i ⟨k, hk⟩ y ⟨hyi, x, hfx⟩
      have hj : (partitionChar hs f.1).unop (α.1.1.unop i) = i := char_inv_apply_eq hchar hk
      let j := α.1.1.unop i
      have ht : (partitionChar hs f.1).unop (hs.index x) = i := by
        have hx1 : equivPreservingFun f.1 x ∈ P ((partitionChar hs f.1).unop (hs.index x)) :=
          apply_mem_block_of_partitionChar hs f.1 (hs.mem_index x)
        exact hs.eq_of_mem (hfx.symm ▸ hx1) hyi
      by_cases hsub : Subsingleton ↑(β.1.unop ⁻¹' {i})
      · have htj : hs.index x = j := congrArg Subtype.val
          (@Subsingleton.elim _ hsub ⟨hs.index x, ht⟩ ⟨j, hj⟩)
        exact ⟨x, hs.mem_iff_index_eq.mpr htj, hfx⟩
      · have : Nontrivial ↑(β.1.unop ⁻¹' {i}) := not_subsingleton_iff_nontrivial.mp hsub
        obtain ⟨a, b, hab⟩ := exists_pair_ne ↑(β.1.unop ⁻¹' {i})
        have hPi1 : Cardinal.mk ↑(P i) = 1 :=
          hsingle β i (Cardinal.two_le_iff.mpr ⟨a, b, hab⟩)
        obtain ⟨hPi_sub, -⟩ := Cardinal.eq_one_iff_unique.mp hPi1
        have hfj_mem : equivPreservingFun f.1 (hs.some j) ∈ P i :=
          (partitionChar_eq_iff hs).mp hj ⟨hs.some j, hs.some_mem j, rfl⟩
        have hy_eq : equivPreservingFun f.1 (hs.some j) = y := congrArg Subtype.val
          (@Subsingleton.elim _ hPi_sub ⟨_, hfj_mem⟩ ⟨y, hyi⟩)
        exact ⟨hs.some j, hs.some_mem j, hy_eq⟩
    · rintro i ⟨k, hk⟩
      have hj : (partitionChar hs f.1).unop (α.1.1.unop i) = i := char_inv_apply_eq hchar hk
      have hsub : equivPreservingFun f.1 '' P (α.1.1.unop i) ⊆ P i :=
        (partitionChar_eq_iff hs).mp hj
      let φ : P (α.1.1.unop i) → P i :=
        fun x ↦ ⟨equivPreservingFun f.1 x.1, hsub ⟨x.1, x.2, rfl⟩⟩
      have : Finite ↑(P (α.1.1.unop i)) := hfin _
      have hcol_def := Function.collapseCard_eq_deficitCard_of_finite (hcard α i).symm φ
      rw [← collapseCard_blockRestrict f.1 hsub, ← deficitCard_blockRestrict f.1 hsub]
      exact hcol_def

end UnitRegularSemigroups

section FullPartitionTransformationMonoid

variable {X I : Type*} {P : I → Set X}

/-- Characterization of when the full partition-preserving monoid $T(X, \mathcal{P})$ is
unit-regular: if and only if $X$ is finite and $\mathcal{P}$ is a trivial partition. -/
theorem isUnitRegular_equivPreserving_iff (hs : IndexedPartition P) :
    Monoid.IsUnitRegular (equivPreserving hs.setoid) ↔ Finite X ∧ IsTrivialPartition hs := by
  refine ⟨fun hreg ↦ ⟨?_, ?_⟩, fun ⟨hfinX, htriv⟩ ↦
    (isUnitRegular_equivPreserving_of_isTrivialPartition htriv).mpr hfinX⟩
  · have htop : Monoid.IsUnitRegular (charSubmonoid hs ⊤) :=
      (MulEquiv.isUnitRegular_iff (charSubmonoidTopMulEquiv hs)).mpr hreg
    obtain ⟨hS, -, hfin_blocks, -⟩ := (isUnitRegular_charSubmonoid_iff hs ⊤).mp htop
    have : Finite I := isUnitRegular_top_endOp_iff_finite.mp hS
    have : ∀ i : I, Finite ↑(P i) := hfin_blocks
    exact Finite.of_injective
      (fun x : X ↦ (⟨hs.index x, ⟨x, hs.mem_index x⟩⟩ : Σ i : I, P i))
      fun _ _ h ↦ congrArg (fun p : Σ i : I, P i ↦ p.2.1) h
  · exact isTrivialPartition_iff_setoid_eq_bot_or_top.mpr
      (isRegular_equivPreserving_iff.mp hreg.isRegular)

end FullPartitionTransformationMonoid

section Witnesses

private def fin4TwoBlockLocal (i : Fin 2) : Set (Fin 4) := {x : Fin 4 | x.val / 2 = i.val}

private lemma mem_fin4TwoBlockLocal_iff {i : Fin 2} {x : Fin 4} :
    x ∈ fin4TwoBlockLocal i ↔ x.val / 2 = i.val := Iff.rfl

private def fin4TwoBlockLocalPartition : IndexedPartition fin4TwoBlockLocal where
  eq_of_mem hxi hxj := Fin.ext (hxi.symm.trans hxj)
  some i := ⟨2 * i.val, by omega⟩
  some_mem i := by rw [mem_fin4TwoBlockLocal_iff]; dsimp only; omega
  index x := ⟨x.val / 2, by omega⟩
  mem_index _ := rfl

/-- The permutation submonoid `IsUnit.submonoid (Function.End (Fin 2))ᵐᵒᵖ` on `Fin 2`. -/
def fin2PermSubmonoid : Submonoid (Function.End (Fin 2))ᵐᵒᵖ :=
  IsUnit.submonoid (Function.End (Fin 2))ᵐᵒᵖ

/-- Definitional unfolding of `Semigroup.fin2PermSubmonoid`. -/
lemma fin2PermSubmonoid_def :
    fin2PermSubmonoid = IsUnit.submonoid (Function.End (Fin 2))ᵐᵒᵖ := rfl

/-- Membership characterization for `Semigroup.fin2PermSubmonoid`. -/
@[simp, grind =] theorem mem_fin2PermSubmonoid_iff {γ : (Function.End (Fin 2))ᵐᵒᵖ} :
    γ ∈ fin2PermSubmonoid ↔ IsUnit γ :=
  IsUnit.mem_submonoid_iff γ

/-- `fin2PermSubmonoid` is nontrivial (contains both `1` and the swap on `Fin 2`). -/
theorem nontrivial_fin2PermSubmonoid : Nontrivial fin2PermSubmonoid := by
  let sw : (Function.End (Fin 2))ᵐᵒᵖ :=
    MulOpposite.op (⇑(Equiv.swap (0 : Fin 2) 1) : Function.End (Fin 2))
  have hsw_mem : sw ∈ fin2PermSubmonoid :=
    mem_fin2PermSubmonoid_iff.mpr
      (isUnit_endOp_iff_bijective.mpr (Equiv.swap (0 : Fin 2) 1).bijective)
  refine ⟨⟨⟨1, fin2PermSubmonoid.one_mem⟩, ⟨sw, hsw_mem⟩, fun h ↦ ?_⟩⟩
  have h0 : (0 : Fin 2) = 1 :=
    congrArg (fun γ : fin2PermSubmonoid ↦ γ.1.unop 0) h
  exact absurd h0 (by decide)

/-- `fin2PermSubmonoid` is a proper submonoid of `(Function.End (Fin 2))ᵐᵒᵖ`. -/
theorem fin2PermSubmonoid_ne_top : fin2PermSubmonoid ≠ ⊤ := by
  intro h
  let c0 : Function.End (Fin 2) := fun _ ↦ 0
  have hmem : MulOpposite.op c0 ∈ fin2PermSubmonoid := h ▸ Submonoid.mem_top _
  have hbij : Function.Bijective c0 :=
    isUnit_endOp_iff_bijective.mp (mem_fin2PermSubmonoid_iff.mp hmem)
  have h01 : (0 : Fin 2) = 1 := hbij.1 rfl
  exact absurd h01 (by decide)

private lemma not_isTrivialPartition_fin4TwoBlockLocal :
    ¬ IsTrivialPartition fin4TwoBlockLocalPartition :=
  not_isTrivialPartition_iff.mpr
    ⟨⟨0, 0, mem_fin4TwoBlockLocal_iff.mpr (by decide),
      1, mem_fin4TwoBlockLocal_iff.mpr (by decide), by decide⟩, ⟨0, 1, by decide⟩⟩

private lemma not_isUnitRegular_equivPreserving_fin4TwoBlockLocal :
    ¬ Monoid.IsUnitRegular (equivPreserving fin4TwoBlockLocalPartition.setoid) := by
  rw [isUnitRegular_equivPreserving_iff]
  exact fun ⟨_, htriv⟩ ↦ not_isTrivialPartition_fin4TwoBlockLocal htriv

private def fin4TwoBlockLocalEquivFin2 (i : Fin 2) : ↑(fin4TwoBlockLocal i) ≃ Fin 2 where
  toFun x := ⟨x.1.val - 2 * i.val, by
    have hx : x.1.val / 2 = i.val := mem_fin4TwoBlockLocal_iff.mp x.2
    omega⟩
  invFun k := ⟨⟨2 * i.val + k.val, by omega⟩, by
    rw [mem_fin4TwoBlockLocal_iff]; dsimp only; omega⟩
  left_inv x := Subtype.ext (Fin.ext (by
    have hx : x.1.val / 2 = i.val := mem_fin4TwoBlockLocal_iff.mp x.2
    dsimp only; omega))
  right_inv k := Fin.ext (by dsimp only; omega)

private lemma isUnitRegular_charSubmonoid_fin4TwoBlockLocal_fin2Perm :
    Monoid.IsUnitRegular (charSubmonoid fin4TwoBlockLocalPartition fin2PermSubmonoid) := by
  rw [isUnitRegular_charSubmonoid_iff]
  refine ⟨fun γ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ inferInstance, fun β i hcard ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mem_fin2PermSubmonoid_iff.mp γ.2
    have hinv_mem : (↑u⁻¹ : (Function.End (Fin 2))ᵐᵒᵖ) ∈ fin2PermSubmonoid :=
      mem_fin2PermSubmonoid_iff.mpr u⁻¹.isUnit
    exact IsUnit.isUnitRegularElem
      ⟨{ val := γ
         inv := ⟨↑u⁻¹, hinv_mem⟩
         val_inv := Subtype.ext
           (show γ.1 * (↑u⁻¹ : (Function.End (Fin 2))ᵐᵒᵖ) = 1 by rw [← hu, u.mul_inv])
         inv_val := Subtype.ext
           (show (↑u⁻¹ : (Function.End (Fin 2))ᵐᵒᵖ) * γ.1 = 1 by rw [← hu, u.inv_mul]) }, rfl⟩
  · exact (Cardinal.mk_congr (fin4TwoBlockLocalEquivFin2 _)).trans
      (Cardinal.mk_congr (fin4TwoBlockLocalEquivFin2 _)).symm
  · have hunit : IsUnit β.1 := mem_fin2PermSubmonoid_iff.mp β.2
    have hbij : Function.Bijective β.1.unop :=
      isUnit_endOp_iff_bijective.mp (by simpa only [MulOpposite.op_unop] using hunit)
    obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp hcard
    exact absurd (Subtype.ext (hbij.1 (a.2.trans b.2.symm))) hab

/-- Concrete non-degenerate witness on `Fin 4` showing that $T_{\mathbb{S}(I)}(X, \mathcal{P})$ can
be unit-regular (and contain non-unit elements) even when $\mathcal{P}$ is nontrivial and
$T(X, \mathcal{P})$ is not unit-regular. -/
theorem exists_unitRegular_charSubmonoid_not_isTrivialPartition :
    ∃ (P : Fin 2 → Set (Fin 4)) (hs : IndexedPartition P),
      ¬ IsTrivialPartition hs ∧
      ¬ Monoid.IsUnitRegular (equivPreserving hs.setoid) ∧
      Monoid.IsUnitRegular (charSubmonoid hs fin2PermSubmonoid) ∧
      ∃ f : charSubmonoid hs fin2PermSubmonoid, ¬ IsUnit f ∧ Monoid.IsUnitRegularElem f := by
  let g : Fin 4 → Fin 4 := fun x ↦ ⟨2 * (x.val / 2), by omega⟩
  have hg_rel : ∀ ⦃x y : Fin 4⦄,
      fin4TwoBlockLocalPartition.setoid x y → fin4TwoBlockLocalPartition.setoid (g x) (g y) :=
    fun x y hxy ↦ by
      have hval : x.val / 2 = y.val / 2 := congrArg Fin.val hxy
      exact Fin.ext (by change (2 * (x.val / 2)) / 2 = (2 * (y.val / 2)) / 2; omega)
  let f₀ : equivPreserving fin4TwoBlockLocalPartition.setoid :=
    mkEquivPreserving fin4TwoBlockLocalPartition.setoid g hg_rel
  have hf_char : partitionChar fin4TwoBlockLocalPartition f₀ = 1 :=
    MulOpposite.unop_injective (funext fun i ↦ Fin.ext (by
      rw [partitionChar_apply, equivPreservingFun_mkEquivPreserving]
      change (2 * ((2 * i.val) / 2)) / 2 = i.val; omega))
  let f : charSubmonoid fin4TwoBlockLocalPartition fin2PermSubmonoid :=
    ⟨f₀, mem_charSubmonoid_iff.mpr (hf_char ▸ fin2PermSubmonoid.one_mem)⟩
  refine ⟨fin4TwoBlockLocal, fin4TwoBlockLocalPartition,
    not_isTrivialPartition_fin4TwoBlockLocal,
    not_isUnitRegular_equivPreserving_fin4TwoBlockLocal,
    isUnitRegular_charSubmonoid_fin4TwoBlockLocal_fin2Perm,
    f, fun hf_unit ↦ ?_, isUnitRegular_charSubmonoid_fin4TwoBlockLocal_fin2Perm f⟩
  have hbij := ((isUnit_equivPreserving_iff_forall_bijective_blockMap_and_bijective_char
    fin4TwoBlockLocalPartition).mp (isUnit_charSubmonoid_iff.mp hf_unit).1).1 0
  have h01 : equivPreservingFun f₀ (0 : Fin 4) = equivPreservingFun f₀ 1 := by
    simp only [f₀, equivPreservingFun_mkEquivPreserving, g]; decide
  have heq : (0 : Fin 4) = 1 := congrArg Subtype.val
    (hbij.1 (Subtype.ext h01 :
      inducedBlockMap fin4TwoBlockLocalPartition f₀ 0
        ⟨0, mem_fin4TwoBlockLocal_iff.mpr (by decide)⟩ =
        inducedBlockMap fin4TwoBlockLocalPartition f₀ 0
          ⟨1, mem_fin4TwoBlockLocal_iff.mpr (by decide)⟩))
  exact absurd heq (by decide)

end Witnesses

end Papers.arxiv_2310_19414
