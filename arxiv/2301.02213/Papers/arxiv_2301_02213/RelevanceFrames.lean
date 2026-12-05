module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.Defs
public import Mathlib.Order.Birkhoff
public import Mathlib.Order.Irreducible
public import Mathlib.Order.PrimeIdeal

import Mathlib.Order.PrimeSeparator

/-!
# Relevance Frames and Canonical Extensions of Weakening Relation Algebras

Join-irreducible elements, the dual-complement operation $\hat{a} = {\sim}\kappa(a)$ in finite
algebras, relevance frames $\mathcal{F} = (F, I, \le, R, \hat{\ })$, duality between finite
bounded cyclic involutive unital $d\ell$-magmas and finite relevance frames, and the prime-filter
canonical extension $\mathcal{F}(\mathcal{A})$.

## Main declarations

- `kappa`, `jiHat`, `SupIrred.jiHat`, `jiHat_le_iff`, `jiHat_jiHat`: join-irreducible complement
  operation $\hat{a} = {\sim}\bigsqcup \{t \mid \neg(a \le t)\}$ on finite algebras.
- `exists_joinIrred_label`, `joinIrred_label_swap`: unique join-irreducible labels of pairs in a
  representation of a finite algebra and their behavior under coordinate swap.
- `RelevanceFrame`, `relevanceFrameAlgebra`: Kripke/relevance frames and their complex algebras
  on `LowerSet F`.
- `finRelevanceFrame`, `finAlgIsoLowerSet`: relevance frame of join-irreducibles of a finite
  algebra and the isomorphism $\mathcal{A} \cong \mathcal{O}(\mathcal{J}(\mathcal{A}))$.
- `PrimeFilterCarrier`, `primeFilterFrame`, `canonicalExtensionHom`,
  `isRepresentable_of_isRepresentable_canonicalExtension`: prime-filter relevance frame and
  injective canonical extension embedding.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 3
(`main.tex:293-446`):
- Proposition 3 (`prop:labelirr`, `main.tex:301-309`): `exists_joinIrred_label`.
- Proposition 4 (`prop:jitildaji`, `main.tex:321-328`): `SupIrred.jiHat`, `jiHat_le_iff`.
- Proposition 5 (`main.tex:330-336`): `jiHat_jiHat`, `joinIrred_label_swap`.
- Definition 6 (`def:frame`, `main.tex:384-395`): `RelevanceFrame`.
- Proposition 6 (`main.tex:397-407`): `relevanceFrameAlgebra`.
- Proposition 7 (`main.tex:409-415`) & Proposition 8 (`main.tex:417-423`): `finRelevanceFrame`,
  `finAlgIsoLowerSet`, `supIrredLowerSet_I_iff`, `supIrredLowerSet_R_iff`, `supIrredLowerSet_hat`.
- Proposition 9 (`main.tex:427-434`): `PrimeFilterCarrier`, `primeFilterFrame`.
- Proposition 10 (`main.tex:440-446`): `canonicalExtensionHom`, `canonicalExtensionHom_injective`,
  `isRepresentable_of_isRepresentable_canonicalExtension`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u v

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Join-Irreducibles and the Operation $\hat{a}$ in Finite Algebras -/

section JoinIrreducibles

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] [Finite A]

/-- In a finite algebra, $\kappa(s) = \bigsqcup \{t \in A \mid \neg(s \le t)\}$. -/
@[expose] noncomputable def kappa (s : A) : A :=
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidablePred fun t : A ↦ ¬(s ≤ t) := Classical.decPred _
  Finset.univ.sup fun t : A ↦ if ¬(s ≤ t) then t else ⊥

/-- Every element `t` not above `s` lies below `kappa s`. -/
theorem le_kappa {s t : A} (ht : ¬(s ≤ t)) : t ≤ kappa s := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidablePred fun u : A ↦ ¬(s ≤ u) := Classical.decPred _
  have hle := Finset.le_sup (f := fun u : A ↦ if ¬(s ≤ u) then u else ⊥) (Finset.mem_univ t)
  simp only [ht, not_false_eq_true, ↓reduceIte] at hle
  exact hle

/-- Characterization of upper bounds of `kappa s`. -/
theorem kappa_le_iff {s u : A} : kappa s ≤ u ↔ ∀ t : A, ¬(s ≤ t) → t ≤ u := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidablePred fun t : A ↦ ¬(s ≤ t) := Classical.decPred _
  unfold kappa
  rw [Finset.sup_le_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t _ ↦ ?_⟩
  · have h1 := h t (Finset.mem_univ t)
    simp only [ht, not_false_eq_true, ↓reduceIte] at h1
    exact h1
  · by_cases hst : s ≤ t
    · simp [hst]
    · simp only [hst, not_false_eq_true, ↓reduceIte]
      exact h t hst

/-- `kappa` is order-preserving. -/
theorem kappa_mono : Monotone (kappa : A → A) :=
  fun _ _ hs ↦ kappa_le_iff.mpr fun _ ht ↦ le_kappa fun h ↦ ht (hs.trans h)

/-- A join-irreducible element `a` is not below `kappa a`. -/
theorem SupIrred.not_le_kappa {a : A} (ha : SupIrred a) : ¬(a ≤ kappa a) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidablePred fun t : A ↦ ¬(a ≤ t) := Classical.decPred _
  intro hle
  unfold kappa at hle
  obtain ⟨t, _, hat⟩ := ha.supPrime.le_finset_sup.mp hle
  by_cases h : a ≤ t
  · simp only [h, not_true_eq_false, ↓reduceIte, le_bot_iff] at hat
    exact ha.ne_bot hat
  · simp only [h, not_false_eq_true, ↓reduceIte] at hat

/-- For join-irreducible `a`, `t ≤ kappa a` holds if and only if `¬(a ≤ t)`. -/
theorem SupIrred.le_kappa_iff {a : A} (ha : SupIrred a) {t : A} : t ≤ kappa a ↔ ¬(a ≤ t) :=
  ⟨fun htk hat ↦ SupIrred.not_le_kappa ha (hat.trans htk), le_kappa⟩

/-- For join-irreducible `a`, `kappa a` is meet-irreducible. -/
theorem SupIrred.infIrred_kappa {a : A} (ha : SupIrred a) : InfIrred (kappa a) := by
  refine ⟨?_, fun b c hbc ↦ ?_⟩
  · rw [isMax_iff_eq_top]
    intro htop
    exact SupIrred.not_le_kappa ha (htop ▸ le_top)
  · have hle : b ⊓ c ≤ kappa a := hbc.le
    rw [SupIrred.le_kappa_iff ha, le_inf_iff, not_and_or,
      ← SupIrred.le_kappa_iff ha, ← SupIrred.le_kappa_iff ha] at hle
    exact hle.imp (fun hb ↦ hb.antisymm (hbc ▸ inf_le_left))
      (fun hc ↦ hc.antisymm (hbc ▸ inf_le_right))

/-- In a finite algebra, $\hat{a} = {\sim}\kappa(a)$ for any element $a$. -/
@[expose] noncomputable def jiHat (a : A) : A := ~(kappa a)

/-- Definitional unfolding of `jiHat`. -/
theorem jiHat_def (a : A) : jiHat a = ~(kappa a) := rfl

/-- Proposition 4 (`prop:jitildaji`): if `a` is join-irreducible, so is `jiHat a`. -/
theorem SupIrred.jiHat {a : A} (ha : SupIrred a) : SupIrred (jiHat a) := by
  obtain ⟨hmax, hinf⟩ := SupIrred.infIrred_kappa ha
  refine ⟨fun hmin ↦ hmax fun x hx ↦ tilde_le_tilde_iff.mp (hmin (tilde_anti hx)),
    fun b c hbc ↦ ?_⟩
  have h1 : ~b ⊓ ~c = kappa a :=
    tilde_injective (by rw [tilde_inf, tilde_tilde, tilde_tilde]; exact hbc)
  rcases hinf h1 with hb | hc
  · exact Or.inl (tilde_injective (hb.trans (tilde_tilde _).symm))
  · exact Or.inr (tilde_injective (hc.trans (tilde_tilde _).symm))

/-- For join-irreducible `a` and any `s : A`, `jiHat a ≤ s ↔ ¬(a ≤ ~s)`. -/
theorem jiHat_le_iff {a : A} (ha : SupIrred a) (s : A) : jiHat a ≤ s ↔ ¬(a ≤ ~s) :=
  tilde_le_iff_tilde_le.trans (SupIrred.le_kappa_iff ha)

/-- Proposition 5 (involution): `jiHat (jiHat a) = a` for any join-irreducible `a`. -/
theorem jiHat_jiHat {a : A} (ha : SupIrred a) : jiHat (jiHat a) = a := by
  have hiff : ∀ s : A, jiHat (jiHat a) ≤ s ↔ a ≤ s := fun s ↦ by
    rw [jiHat_le_iff (SupIrred.jiHat ha) s, jiHat_le_iff ha (~s), not_not, tilde_tilde]
  exact le_antisymm ((hiff a).mpr le_rfl) ((hiff (jiHat (jiHat a))).mp le_rfl)

/-- `jiHat` is order-reversing on `A`. -/
theorem jiHat_anti : Antitone (jiHat : A → A) :=
  fun _ _ h ↦ tilde_anti (kappa_mono h)

/-- On join-irreducibles, `jiHat` reverses the order: `jiHat b ≤ jiHat a ↔ a ≤ b`. -/
theorem jiHat_le_jiHat_iff {a b : A} (ha : SupIrred a) (hb : SupIrred b) :
    jiHat b ≤ jiHat a ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ jiHat_anti h⟩
  have h' := jiHat_anti h
  rwa [jiHat_jiHat ha, jiHat_jiHat hb] at h'

/-! ### Join-Irreducible Labels in Representations -/

/-- Proposition 3 (`prop:labelirr`): in a representation `h` of a finite algebra `A`, every pair
`(x, y) ∈ h ⊤` has a unique join-irreducible label `a` with `Set.Ici a = {s | (x, y) ∈ h s}`. -/
theorem exists_joinIrred_label {X : Type v} [PartialOrder X]
    {h : Hom A (WeakeningRel X)} (_hh : IsRepresentation h)
    {x y : X} (hxy : (x, y) ∈ h ⊤) :
    ∃! a : A, SupIrred a ∧ Set.Ici a = {s : A | (x, y) ∈ h s} := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S : Finset A := Finset.univ.filter fun s : A ↦ (x, y) ∈ h s
  let a : A := S.inf id
  have ha_mem : (x, y) ∈ h a := by
    suffices ∀ T : Finset A, (∀ t ∈ T, (x, y) ∈ h t) → (x, y) ∈ h (T.inf id) from
      this S fun t ht ↦ (Finset.mem_filter.mp ht).2
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      rw [Finset.inf_empty]
      exact hxy
    | @insert u T _ ih =>
      intro hT
      rw [Finset.inf_insert, id_eq, h.map_inf]
      exact ⟨hT u (Finset.mem_insert_self u T), ih fun t ht ↦ hT t (Finset.mem_insert_of_mem ht)⟩
  have ha_ne_bot : a ≠ ⊥ := by
    intro hbot
    rw [hbot, h.map_bot] at ha_mem
    exact ha_mem
  have ha_ici : Set.Ici a = {s : A | (x, y) ∈ h s} := by
    ext s
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    exact ⟨fun has ↦ h.monotone has ha_mem, fun hs ↦
      Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)⟩
  have ha_irred : SupIrred a := by
    refine ⟨fun hmin ↦ ha_ne_bot hmin.eq_bot, fun b c hbc ↦ ?_⟩
    have hmem : (x, y) ∈ h (b ⊔ c) := hbc ▸ ha_mem
    rw [h.map_sup] at hmem
    rcases hmem with hb | hc
    · exact Or.inl (le_antisymm (hbc ▸ le_sup_left) (Set.mem_Ici.mp (ha_ici ▸ hb)))
    · exact Or.inr (le_antisymm (hbc ▸ le_sup_right) (Set.mem_Ici.mp (ha_ici ▸ hc)))
  refine ⟨a, ⟨ha_irred, ha_ici⟩, fun a' ⟨_, ha'_ici⟩ ↦ ?_⟩
  have h_eq : Set.Ici a' = Set.Ici a := ha'_ici.trans ha_ici.symm
  exact le_antisymm
    (Set.mem_Ici.mp (h_eq ▸ Set.mem_Ici.mpr le_rfl))
    (Set.mem_Ici.mp (h_eq.symm ▸ Set.mem_Ici.mpr le_rfl))

/-- Proposition 5 (label swap): if `(x, y) ∈ h ⊤` has join-irreducible label `a`, then
`(y, x) ∈ h ⊤` has join-irreducible label `jiHat a`. -/
theorem joinIrred_label_swap {X : Type v} [PartialOrder X]
    {h : Hom A (WeakeningRel X)} (_hh : IsRepresentation h)
    {x y : X} {a : A}
    (ha : SupIrred a ∧ Set.Ici a = {s : A | (x, y) ∈ h s}) :
    SupIrred (jiHat a) ∧ Set.Ici (jiHat a) = {s : A | (y, x) ∈ h s} := by
  refine ⟨SupIrred.jiHat ha.1, ?_⟩
  ext s
  simp only [Set.mem_Ici, Set.mem_ofPred_eq, jiHat_le_iff ha.1 s]
  have h1 : a ≤ ~s ↔ (x, y) ∈ h (~s) := by
    change ~s ∈ Set.Ici a ↔ _
    rw [ha.2]
    rfl
  rw [h1, h.map_tilde s, WeakeningRel.mem_tilde, not_not]

end JoinIrreducibles

/-! ### Relevance Frames and Their Complex Algebras -/

/-- Definition 6 (`def:frame`): a *relevance frame* $\mathcal{F} = (F, I, \le, R, \hat{\ })$ is a
poset $(F, \le)$ equipped with an identity predicate $I$, a ternary composition relation $R$, and
an order-reversing involution $\hat{\ }$ satisfying the unit and monotonicity axioms. -/
structure RelevanceFrame (F : Type u) extends PartialOrder F where
  /-- Identity predicate $I \subseteq F$. -/
  I : F → Prop
  /-- Ternary composition relation $R \subseteq F^3$. -/
  R : F → F → F → Prop
  /-- Order-reversing involution $\hat{\ } : F \to F$. -/
  hat : F → F
  /-- Involutivity of `hat`. -/
  hat_hat : ∀ a : F, hat (hat a) = a
  /-- Order-reversal of `hat`. -/
  hat_anti : ∀ a b : F, a ≤ b ↔ hat b ≤ hat a
  /-- Left unit law. -/
  le_iff_exists_I_left : ∀ a b : F, a ≤ b ↔ ∃ e : F, I e ∧ R a e b
  /-- Right unit law. -/
  le_iff_exists_I_right : ∀ a b : F, a ≤ b ↔ ∃ e : F, I e ∧ R a b e
  /-- Downward closure of `R` in the first argument. -/
  r_down_first : ∀ a b c d : F, a ≤ b → R b c d → R a c d
  /-- Upward closure of `R` in the second argument. -/
  r_up_second : ∀ a b c d : F, b ≤ c → R a b d → R a c d
  /-- Upward closure of `R` in the third argument. -/
  r_up_third : ∀ a b c d : F, c ≤ d → R a b c → R a b d

section FrameAlgebra

variable {F : Type u} [instPO : PartialOrder F]

/-- Identity lower set $1 = \{a \in F \mid \exists e,\, I(e) \wedge a \le e\}$. -/
@[expose] def relevanceFrameOne (ℱ : RelevanceFrame F) : LowerSet F where
  carrier := {a : F | ∃ e : F, ℱ.I e ∧ a ≤ e}
  lower' _ _ ha'a h := by
    obtain ⟨e, he, hae⟩ := h
    exact ⟨e, he, ha'a.trans hae⟩

/-- Membership characterization for `relevanceFrameOne`. -/
@[simp]
theorem mem_relevanceFrameOne (ℱ : RelevanceFrame F) (a : F) :
    a ∈ relevanceFrameOne ℱ ↔ ∃ e : F, ℱ.I e ∧ a ≤ e := Iff.rfl

/-- Cyclic involution ${\sim} S = \{a \in F \mid \hat{a} \notin S\}$ on lower sets. -/
@[expose] def relevanceFrameTilde (ℱ : RelevanceFrame F)
    (hpo : ℱ.toPartialOrder = instPO := by rfl) (S : LowerSet F) : LowerSet F where
  carrier := {a : F | ℱ.hat a ∉ S}
  lower' _ _ ha'a ha hhat := by
    have hhat' : ℱ.toPartialOrder.le (ℱ.hat _) (ℱ.hat _) :=
      (ℱ.hat_anti _ _).mp (hpo ▸ ha'a)
    exact ha (S.lower (hpo ▸ hhat') hhat)

/-- Membership characterization for `relevanceFrameTilde`. -/
@[simp]
theorem mem_relevanceFrameTilde (ℱ : RelevanceFrame F)
    {hpo : ℱ.toPartialOrder = instPO} (S : LowerSet F) (a : F) :
    a ∈ relevanceFrameTilde ℱ hpo S ↔ ℱ.hat a ∉ S := Iff.rfl

/-- Composition $S ; T = \{a \in F \mid \exists b \in S,\, \exists c \in T,\, R(a, b, c)\}$ on
lower sets. -/
@[expose] def relevanceFrameMul (ℱ : RelevanceFrame F)
    (hpo : ℱ.toPartialOrder = instPO := by rfl) (S T : LowerSet F) : LowerSet F where
  carrier := {a : F | ∃ b ∈ S, ∃ c ∈ T, ℱ.R a b c}
  lower' _ _ ha'a h := by
    obtain ⟨b, hb, c, hc, habc⟩ := h
    exact ⟨b, hb, c, hc, ℱ.r_down_first _ _ _ _ (hpo ▸ ha'a) habc⟩

/-- Membership characterization for `relevanceFrameMul`. -/
@[simp]
theorem mem_relevanceFrameMul (ℱ : RelevanceFrame F)
    {hpo : ℱ.toPartialOrder = instPO} (S T : LowerSet F) (a : F) :
    a ∈ relevanceFrameMul ℱ hpo S T ↔ ∃ b ∈ S, ∃ c ∈ T, ℱ.R a b c := Iff.rfl

/-- Proposition 6: the lattice of lower sets `LowerSet F` of a relevance frame `ℱ` forms a
bounded cyclic involutive unital $d\ell$-magma. -/
@[expose, instance_reducible]
def relevanceFrameAlgebra (ℱ : RelevanceFrame F)
    (hpo : ℱ.toPartialOrder = instPO := by rfl) :
    CyclicInvolutiveUnitalDLatticeMagma (LowerSet F) where
  toDistribLattice :=
    { toLattice := CompleteLattice.toConditionallyCompleteLattice.toLattice
      le_sup_inf _ _ _ _ h :=
        h.1.elim Or.inl fun hy ↦ h.2.elim Or.inl fun hz ↦ Or.inr ⟨hy, hz⟩ }
  toBoundedOrder :=
    { top := ⊤
      bot := ⊥
      le_top _ _ _ := Set.mem_univ _
      bot_le _ _ h := False.elim h }
  mul S T := relevanceFrameMul ℱ hpo S T
  one := relevanceFrameOne ℱ
  tilde S := relevanceFrameTilde ℱ hpo S
  sup_mul_sup S T U V := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameMul ℱ hpo (S ⊔ T) (U ⊔ V) ↔
      a ∈ relevanceFrameMul ℱ hpo S U ⊔ relevanceFrameMul ℱ hpo S V ⊔
        relevanceFrameMul ℱ hpo T U ⊔ relevanceFrameMul ℱ hpo T V
    simp only [mem_relevanceFrameMul, LowerSet.mem_sup_iff]
    constructor
    · rintro ⟨b, hbS | hbT, c, hcU | hcV, habc⟩
      · exact Or.inl (Or.inl (Or.inl ⟨b, hbS, c, hcU, habc⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨b, hbS, c, hcV, habc⟩))
      · exact Or.inl (Or.inr ⟨b, hbT, c, hcU, habc⟩)
      · exact Or.inr ⟨b, hbT, c, hcV, habc⟩
    · rintro (((⟨b, hbS, c, hcU, habc⟩ | ⟨b, hbS, c, hcV, habc⟩) |
        ⟨b, hbT, c, hcU, habc⟩) | ⟨b, hbT, c, hcV, habc⟩)
      · exact ⟨b, Or.inl hbS, c, Or.inl hcU, habc⟩
      · exact ⟨b, Or.inl hbS, c, Or.inr hcV, habc⟩
      · exact ⟨b, Or.inr hbT, c, Or.inl hcU, habc⟩
      · exact ⟨b, Or.inr hbT, c, Or.inr hcV, habc⟩
  mul_bot S := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameMul ℱ hpo S ⊥ ↔ False
    simp [mem_relevanceFrameMul]
  bot_mul S := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameMul ℱ hpo ⊥ S ↔ False
    simp [mem_relevanceFrameMul]
  mul_one S := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameMul ℱ hpo S (relevanceFrameOne ℱ) ↔ a ∈ S
    simp only [mem_relevanceFrameMul, mem_relevanceFrameOne]
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨b, hb, c, ⟨e, he, hce⟩, habc⟩
      have hab : ℱ.toPartialOrder.le a b :=
        (ℱ.le_iff_exists_I_right a b).mpr
          ⟨e, he, ℱ.r_up_third a b c e (hpo ▸ hce) habc⟩
      exact S.lower (hpo ▸ hab) hb
    · obtain ⟨e, he, haae⟩ :=
        (ℱ.le_iff_exists_I_right a a).mp (hpo ▸ (le_rfl : a ≤ a))
      exact ⟨a, ha, e, ⟨e, he, le_rfl⟩, haae⟩
  one_mul S := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameMul ℱ hpo (relevanceFrameOne ℱ) S ↔ a ∈ S
    simp only [mem_relevanceFrameMul, mem_relevanceFrameOne]
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨b, ⟨e, he, hbe⟩, c, hc, habc⟩
      have hac : ℱ.toPartialOrder.le a c :=
        (ℱ.le_iff_exists_I_left a c).mpr
          ⟨e, he, ℱ.r_up_second a b e c (hpo ▸ hbe) habc⟩
      exact S.lower (hpo ▸ hac) hc
    · obtain ⟨e, he, haea⟩ :=
        (ℱ.le_iff_exists_I_left a a).mp (hpo ▸ (le_rfl : a ≤ a))
      exact ⟨e, ⟨e, he, le_rfl⟩, a, ha, haea⟩
  tilde_tilde S := by
    apply SetLike.ext
    intro a
    simp only [mem_relevanceFrameTilde, ℱ.hat_hat, not_not]
  tilde_inf S T := by
    apply SetLike.ext
    intro a
    change a ∈ relevanceFrameTilde ℱ hpo (S ⊓ T) ↔
      a ∈ relevanceFrameTilde ℱ hpo S ⊔ relevanceFrameTilde ℱ hpo T
    simp only [mem_relevanceFrameTilde, LowerSet.mem_inf_iff, LowerSet.mem_sup_iff,
      not_and_or]

end FrameAlgebra

/-! ### Finite Duality Between Algebras and Relevance Frames -/

section FiniteDuality

private theorem finset_sup_mul {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {ι : Type*} (s : Finset ι) (f : ι → A) (u : A) :
    (s.sup f) * u = s.sup (fun i ↦ f i * u) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert,
      CyclicInvolutiveUnitalDLatticeMagma.sup_mul, ih]

private theorem mul_finset_sup {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {ι : Type*} (u : A) (s : Finset ι) (f : ι → A) :
    u * (s.sup f) = s.sup (fun i ↦ u * f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert,
      CyclicInvolutiveUnitalDLatticeMagma.mul_sup, ih]

/-- Proposition 7 (frame of a finite algebra): the join-irreducibles `{a : A // SupIrred a}` of a
finite bounded cyclic involutive unital $d\ell$-magma form a relevance frame. -/
@[expose] noncomputable def finRelevanceFrame (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [Finite A] :
    RelevanceFrame {a : A // SupIrred a} where
  toPartialOrder := inferInstance
  I a := a.1 ≤ 1
  R a b c := a.1 ≤ b.1 * c.1
  hat a := ⟨jiHat a.1, SupIrred.jiHat a.2⟩
  hat_hat a := Subtype.ext (jiHat_jiHat a.2)
  hat_anti a b := (jiHat_le_jiHat_iff a.2 b.2).symm
  le_iff_exists_I_left a b := by
    refine ⟨fun hab ↦ ?_, fun ⟨e, he, haeb⟩ ↦
      haeb.trans ((mul_le_mul_right he b.1).trans_eq
        (CyclicInvolutiveUnitalDLatticeMagma.one_mul b.1))⟩
    obtain ⟨s, hs_sup, hs_irred⟩ := exists_supIrred_decomposition (1 : A)
    have hle : a.1 ≤ s.sup (fun x ↦ x * b.1) := by
      rw [← finset_sup_mul]
      change a.1 ≤ (s.sup id) * b.1
      rw [hs_sup, CyclicInvolutiveUnitalDLatticeMagma.one_mul]
      exact hab
    obtain ⟨e, he_mem, haeb⟩ := a.2.supPrime.le_finset_sup.mp hle
    exact ⟨⟨e, hs_irred he_mem⟩, hs_sup ▸ Finset.le_sup (f := id) he_mem, haeb⟩
  le_iff_exists_I_right a b := by
    refine ⟨fun hab ↦ ?_, fun ⟨e, he, habe⟩ ↦
      habe.trans ((mul_le_mul_left b.1 he).trans_eq
        (CyclicInvolutiveUnitalDLatticeMagma.mul_one b.1))⟩
    obtain ⟨s, hs_sup, hs_irred⟩ := exists_supIrred_decomposition (1 : A)
    have hle : a.1 ≤ s.sup (fun x ↦ b.1 * x) := by
      rw [← mul_finset_sup]
      change a.1 ≤ b.1 * (s.sup id)
      rw [hs_sup, CyclicInvolutiveUnitalDLatticeMagma.mul_one]
      exact hab
    obtain ⟨e, he_mem, habe⟩ := a.2.supPrime.le_finset_sup.mp hle
    exact ⟨⟨e, hs_irred he_mem⟩, hs_sup ▸ Finset.le_sup (f := id) he_mem, habe⟩
  r_down_first _ _ _ _ hab hbcd := (Subtype.coe_le_coe.mpr hab).trans hbcd
  r_up_second _ _ _ d hbc habd := habd.trans (mul_le_mul_right (Subtype.coe_le_coe.mpr hbc) d.1)
  r_up_third _ b _ _ hcd habc := habc.trans (mul_le_mul_left b.1 (Subtype.coe_le_coe.mpr hcd))

/-- Proposition 7 & Proposition 8: Birkhoff order isomorphism `A ≃o LowerSet {a // SupIrred a}`
is a full isomorphism of bounded cyclic involutive unital $d\ell$-magmas for finite `A`. -/
noncomputable def finAlgIsoLowerSet (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [Finite A] :
    @Hom A (LowerSet {a : A // SupIrred a}) _ (relevanceFrameAlgebra (finRelevanceFrame A)) :=
  let _ : CyclicInvolutiveUnitalDLatticeMagma (LowerSet {a : A // SupIrred a}) :=
    relevanceFrameAlgebra (finRelevanceFrame A)
  { toFun := fun s ↦ ⟨{a : {a : A // SupIrred a} | a.1 ≤ s},
      fun _ _ hba has ↦ (Subtype.coe_le_coe.mpr hba).trans has⟩
    map_inf' := fun _ _ ↦ by
      apply SetLike.ext
      intro a
      exact le_inf_iff
    map_sup' := fun _ _ ↦ by
      apply SetLike.ext
      intro a
      exact a.2.supPrime.le_sup
    map_bot' := by
      apply SetLike.ext
      intro a
      simp [a.2.ne_bot]
    map_top' := by
      apply SetLike.ext
      intro a
      simp
    map_mul' := fun s t ↦ by
      apply SetLike.ext
      intro a
      change a.1 ≤ s * t ↔
        ∃ b : {x : A // SupIrred x}, b.1 ≤ s ∧
          ∃ c : {x : A // SupIrred x}, c.1 ≤ t ∧ a.1 ≤ b.1 * c.1
      refine ⟨fun hast ↦ ?_, fun ⟨b, hbs, c, hct, habc⟩ ↦ habc.trans (mul_le_mul hbs hct)⟩
      obtain ⟨s₁, hs₁_sup, hs₁_irred⟩ := exists_supIrred_decomposition s
      obtain ⟨s₂, hs₂_sup, hs₂_irred⟩ := exists_supIrred_decomposition t
      have h1 : a.1 ≤ s₁.sup (fun b ↦ b * t) := by
        rw [← finset_sup_mul]
        change a.1 ≤ (s₁.sup id) * t
        rw [hs₁_sup]
        exact hast
      obtain ⟨b, hb_mem, hab⟩ := a.2.supPrime.le_finset_sup.mp h1
      have h2 : a.1 ≤ s₂.sup (fun c ↦ b * c) := by
        rw [← mul_finset_sup]
        change a.1 ≤ b * (s₂.sup id)
        rw [hs₂_sup]
        exact hab
      obtain ⟨c, hc_mem, habc⟩ := a.2.supPrime.le_finset_sup.mp h2
      exact ⟨⟨b, hs₁_irred hb_mem⟩, hs₁_sup ▸ Finset.le_sup (f := id) hb_mem,
        ⟨c, hs₂_irred hc_mem⟩, hs₂_sup ▸ Finset.le_sup (f := id) hc_mem, habc⟩
    map_one' := by
      apply SetLike.ext
      intro a
      change a.1 ≤ 1 ↔ ∃ e : {x : A // SupIrred x}, e.1 ≤ 1 ∧ a ≤ e
      exact ⟨fun ha1 ↦ ⟨a, ha1, le_rfl⟩,
        fun ⟨e, he1, hae⟩ ↦ (Subtype.coe_le_coe.mpr hae).trans he1⟩
    map_tilde' := fun s ↦ by
      apply SetLike.ext
      intro a
      change a.1 ≤ ~s ↔ ¬(jiHat a.1 ≤ s)
      rw [jiHat_le_iff a.2 s, le_tilde_iff_le_tilde, not_not] }

/-- Bijectivity of `finAlgIsoLowerSet` (exhibiting the two-sided isomorphism with
`LowerSet {a : A // SupIrred a}`). -/
theorem finAlgIsoLowerSet_bijective (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [Finite A] :
    Function.Bijective (finAlgIsoLowerSet A) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have heq : (finAlgIsoLowerSet A : A → LowerSet {a : A // SupIrred a}) =
      OrderIso.lowerSetSupIrred := by
    ext s a
    rfl
  rw [heq]
  exact (OrderIso.lowerSetSupIrred (α := A)).bijective

/-- Proposition 8 (identity correspondence): for a finite relevance frame `ℱ` with downward-closed
identity `I`, `OrderIso.supIrredLowerSet` preserves `I`. -/
theorem supIrredLowerSet_I_iff {F : Type u} [PartialOrder F]
    (ℱ : RelevanceFrame F) [Finite F] (hpo : ℱ.toPartialOrder = ‹PartialOrder F›)
    (hI : ∀ a b : F, a ≤ b → ℱ.I b → ℱ.I a) (x : F) :
    let alg := relevanceFrameAlgebra ℱ hpo
    have : Finite (LowerSet F) :=
      Finite.of_injective (fun S : LowerSet F ↦ (S : Set F)) SetLike.coe_injective
    (@finRelevanceFrame (LowerSet F) alg _).I
      (OrderIso.supIrredLowerSet x) ↔ ℱ.I x := by
  change LowerSet.Iic x ≤ relevanceFrameOne ℱ ↔ ℱ.I x
  rw [LowerSet.Iic_le, mem_relevanceFrameOne]
  exact ⟨fun ⟨e, he, hxe⟩ ↦ hI x e hxe he, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Proposition 8 (composition correspondence): for any finite relevance frame `ℱ`,
`OrderIso.supIrredLowerSet` preserves `R`. -/
theorem supIrredLowerSet_R_iff {F : Type u} [PartialOrder F]
    (ℱ : RelevanceFrame F) [Finite F] (hpo : ℱ.toPartialOrder = ‹PartialOrder F›)
    (x y z : F) :
    let alg := relevanceFrameAlgebra ℱ hpo
    have : Finite (LowerSet F) :=
      Finite.of_injective (fun S : LowerSet F ↦ (S : Set F)) SetLike.coe_injective
    (@finRelevanceFrame (LowerSet F) alg _).R
      (OrderIso.supIrredLowerSet x) (OrderIso.supIrredLowerSet y)
      (OrderIso.supIrredLowerSet z) ↔ ℱ.R x y z := by
  change LowerSet.Iic x ≤ relevanceFrameMul ℱ hpo (LowerSet.Iic y) (LowerSet.Iic z) ↔ ℱ.R x y z
  rw [LowerSet.Iic_le, mem_relevanceFrameMul]
  refine ⟨?_, fun hxyz ↦ ⟨y, le_rfl, z, le_rfl, hxyz⟩⟩
  rintro ⟨b, hby, c, hcz, hxbc⟩
  exact ℱ.r_up_third x y c z (hpo ▸ hcz) (ℱ.r_up_second x b y c (hpo ▸ hby) hxbc)

/-- Proposition 8 (involution correspondence): for any finite relevance frame `ℱ`,
`OrderIso.supIrredLowerSet` commutes with `hat`. -/
theorem supIrredLowerSet_hat {F : Type u} [PartialOrder F]
    (ℱ : RelevanceFrame F) [Finite F] (hpo : ℱ.toPartialOrder = ‹PartialOrder F›)
    (x : F) :
    let alg := relevanceFrameAlgebra ℱ hpo
    have : Finite (LowerSet F) :=
      Finite.of_injective (fun S : LowerSet F ↦ (S : Set F)) SetLike.coe_injective
    (@finRelevanceFrame (LowerSet F) alg _).hat
      (OrderIso.supIrredLowerSet x) = OrderIso.supIrredLowerSet (ℱ.hat x) := by
  let _ : Finite (LowerSet F) :=
    Finite.of_injective (fun S : LowerSet F ↦ (S : Set F)) SetLike.coe_injective
  apply Subtype.ext
  apply SetLike.ext
  intro y
  change ℱ.hat y ∉ @kappa (LowerSet F) (relevanceFrameAlgebra ℱ hpo) _ (LowerSet.Iic x) ↔
    y ≤ ℱ.hat x
  have hmem_kappa : ∀ S : LowerSet F,
      S ≤ @kappa (LowerSet F) (relevanceFrameAlgebra ℱ hpo) _ (LowerSet.Iic x) ↔
        ¬(LowerSet.Iic x ≤ S) :=
    @SupIrred.le_kappa_iff (LowerSet F) (relevanceFrameAlgebra ℱ hpo) _ _
      (LowerSet.supIrred_Iic x)
  have hnot_le : ¬(LowerSet.Iic x ≤ LowerSet.Iic (ℱ.hat y)) ↔ ¬(x ≤ ℱ.hat y) := by
    rw [LowerSet.Iic_le, LowerSet.mem_Iic_iff]
  have hy_mem :
      ℱ.hat y ∈ @kappa (LowerSet F) (relevanceFrameAlgebra ℱ hpo) _ (LowerSet.Iic x) ↔
        LowerSet.Iic (ℱ.hat y) ≤
          @kappa (LowerSet F) (relevanceFrameAlgebra ℱ hpo) _ (LowerSet.Iic x) :=
    LowerSet.Iic_le.symm
  rw [hy_mem, hmem_kappa, hnot_le, not_not]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (ℱ.hat_anti x (ℱ.hat y)).mp (hpo ▸ h)
    rw [ℱ.hat_hat] at h'
    exact hpo ▸ h'
  · have h' := (ℱ.hat_anti y (ℱ.hat x)).mp (hpo ▸ h)
    rw [ℱ.hat_hat] at h'
    exact hpo ▸ h'

/-- Concrete $3$-element chain relevance frame on `Fin 3` ($0 < 1 < 2$, $I = \{1\}$,
$\hat{0} = 2, \hat{1} = 1, \hat{2} = 0$) showing that `def:frame` allows non-downward-closed
`I`. In the complex algebra on `LowerSet (Fin 3)`, $1 = {\downarrow}1 = \{0, 1\}$, so
${\downarrow}0 \le 1$, whereas $0 \notin I$. -/
def threeEltNonDownFrame : RelevanceFrame (Fin 3) where
  le a b := decide (a ≤ b) = true
  lt a b := decide (a ≤ b) = true ∧ ¬(decide (b ≤ a) = true)
  le_refl := by decide
  le_trans := by decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by decide
  I a := a = 1
  R a b c :=
    decide ((b = 1 ∧ a ≤ c) ∨ (c = 1 ∧ a ≤ b) ∨ (b = 2 ∧ c = 2) ∨
      (a = 0 ∧ (b = 2 ∨ c = 2))) = true
  hat
    | 0 => 2
    | 1 => 1
    | 2 => 0
  hat_hat := by decide
  hat_anti := by decide
  le_iff_exists_I_left := by decide
  le_iff_exists_I_right := by decide
  r_down_first := by decide
  r_up_second := by decide
  r_up_third := by decide

/-- Counterexample showing that without downward closure of `ℱ.I`, the literal `main.tex:417`
frame-to-algebra-to-frame round-trip fails on `I`: in `threeEltNonDownFrame`,
`OrderIso.supIrredLowerSet 0` satisfies `I` in `finRelevanceFrame (LowerSet (Fin 3))` even though
`¬ threeEltNonDownFrame.I 0`. -/
theorem not_supIrredLowerSet_I_iff_without_downwardClosed :
    ∃ (F : Type) (_ : PartialOrder F) (ℱ : RelevanceFrame F) (_ : Finite F)
      (hpo : ℱ.toPartialOrder = ‹PartialOrder F›) (x : F),
      let alg := relevanceFrameAlgebra ℱ hpo
      have : Finite (LowerSet F) :=
        Finite.of_injective (fun S : LowerSet F ↦ (S : Set F)) SetLike.coe_injective
      ¬ ((@finRelevanceFrame (LowerSet F) alg _).I (OrderIso.supIrredLowerSet x) ↔ ℱ.I x) := by
  let po := threeEltNonDownFrame.toPartialOrder
  have hpo : threeEltNonDownFrame.toPartialOrder = po := rfl
  let instFinLS : Finite (@LowerSet (Fin 3) po.toLE) :=
    Finite.of_injective (fun S : @LowerSet (Fin 3) po.toLE ↦ (S : Set (Fin 3)))
      SetLike.coe_injective
  refine ⟨Fin 3, po, threeEltNonDownFrame, inferInstance, hpo, 0, ?_⟩
  dsimp only
  intro hIff
  have h1 :
      (@finRelevanceFrame (@LowerSet (Fin 3) po.toLE)
        (@relevanceFrameAlgebra (Fin 3) po threeEltNonDownFrame hpo) instFinLS).I
        (@OrderIso.supIrredLowerSet (Fin 3) po inferInstance (0 : Fin 3)) := by
    change @LowerSet.Iic (Fin 3) po.toPreorder (0 : Fin 3) ≤
      @relevanceFrameOne (Fin 3) po threeEltNonDownFrame
    intro z hz
    change decide (z ≤ 0) = true at hz
    have hzt : threeEltNonDownFrame.le z 1 := by
      change decide (z ≤ 1) = true
      fin_cases z
      · decide
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
    exact ⟨1, rfl, hzt⟩
  have hFalse : threeEltNonDownFrame.I 0 := hIff.mp h1
  change (0 : Fin 3) = 1 at hFalse
  exact absurd hFalse (by decide)

end FiniteDuality

/-! ### Prime-Filter Relevance Frame and Canonical Extension -/

section CanonicalExtension

/-- Carrier of the prime-filter relevance frame $\mathcal{F}(\mathcal{A})$: prime order filters
on `A`, ordered by reverse set inclusion $U \le_{\mathcal{F}} V \iff V \subseteq U$. -/
structure PrimeFilterCarrier (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    Type u where
  /-- Underlying order filter. -/
  filter : Order.PFilter A
  /-- Primality witness. -/
  isPrime : filter.IsPrime

namespace PrimeFilterCarrier

variable {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]

instance : SetLike (PrimeFilterCarrier A) A where
  coe U := (U.filter : Set A)
  coe_injective U V h := by
    cases U
    cases V
    dsimp only at h
    congr
    exact SetLike.ext' h

instance (U : PrimeFilterCarrier A) : U.filter.IsPrime := U.isPrime

/-- Extensionality for `PrimeFilterCarrier A`. -/
@[ext]
theorem ext {U V : PrimeFilterCarrier A} (h : ∀ a : A, a ∈ U ↔ a ∈ V) : U = V :=
  SetLike.ext h

instance : PartialOrder (PrimeFilterCarrier A) where
  le U V := (V : Set A) ⊆ U
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hUV hVW := hVW.trans hUV
  le_antisymm _ _ hUV hVU := SetLike.ext' (hVU.antisymm hUV)

/-- Ordering characterization in `PrimeFilterCarrier A`: `U ≤ V ↔ (V : Set A) ⊆ U`. -/
@[simp]
theorem le_iff {U V : PrimeFilterCarrier A} : U ≤ V ↔ (V : Set A) ⊆ U := Iff.rfl

/-- Upward closure of membership in `PrimeFilterCarrier A`. -/
theorem mem_of_le {U : PrimeFilterCarrier A} {a b : A} (hab : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  U.filter.mem_of_le hab ha

/-- Meet closure of membership in `PrimeFilterCarrier A`. -/
theorem inf_mem {U : PrimeFilterCarrier A} {a b : A} (ha : a ∈ U) (hb : b ∈ U) : a ⊓ b ∈ U :=
  U.filter.inf_mem ha hb

/-- Top belongs to every prime filter. -/
theorem top_mem (U : PrimeFilterCarrier A) : (⊤ : A) ∈ U :=
  U.filter.top_mem

/-- A prime filter does not contain `⊥`. -/
theorem bot_notMem (U : PrimeFilterCarrier A) : (⊥ : A) ∉ U := by
  let pair := U.isPrime.toPrimePair
  have hbot : (⊥ : A) ∈ pair.I := Order.Ideal.bot_mem pair.I
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I, Set.mem_compl_iff] at hbot
  exact hbot

/-- In a prime filter, `a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U`. -/
theorem sup_mem_iff (U : PrimeFilterCarrier A) (a b : A) : a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (U.mem_of_le le_sup_left) (U.mem_of_le le_sup_right)⟩
  by_contra hcon
  push Not at hcon
  let pair := U.isPrime.toPrimePair
  have haI : a ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.1
  have hbI : b ∈ pair.I := by rw [← SetLike.mem_coe, ← pair.compl_F_eq_I]; exact hcon.2
  have habI : a ⊔ b ∈ pair.I := pair.I.sup_mem haI hbI
  rw [← SetLike.mem_coe, ← pair.compl_F_eq_I, Set.mem_compl_iff, SetLike.mem_coe] at habI
  exact habI hab

/-- The dual prime filter $\hat{U} = \{{\sim} s \mid s \notin U\} = \{t \mid {\sim} t \notin U\}$
of a prime filter `U`. -/
def hat (U : PrimeFilterCarrier A) : PrimeFilterCarrier A :=
  let F_hat : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {t : A | ~t ∉ U})
      ⟨⊤, by simp only [Set.mem_ofPred_eq, tilde_top]; exact U.bot_notMem⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        simp only [Set.mem_ofPred_eq, tilde_inf, U.sup_mem_iff] at hx hy ⊢
        push Not
        exact ⟨hx, hy⟩, inf_le_left, inf_le_right⟩)
      (fun {x y} hxy hx hty ↦ hx (U.mem_of_le (tilde_anti hxy) hty))
  let I_hat : Order.Ideal A :=
    { carrier := {t : A | ~t ∈ U}
      lower' := fun _ _ hxy hy ↦ U.mem_of_le (tilde_anti hxy) hy
      nonempty' := ⟨⊥, by simp only [Set.mem_ofPred_eq, tilde_bot]; exact U.top_mem⟩
      directed' := fun x hx y hy ↦ ⟨x ⊔ y, by
        simp only [Set.mem_ofPred_eq, tilde_sup]
        exact U.inf_mem hx hy, le_sup_left, le_sup_right⟩ }
  let pair : Order.Ideal.PrimePair A :=
    { I := I_hat
      F := F_hat
      isCompl_I_F := by
        have hcompl : (I_hat : Set A)ᶜ = (F_hat : Set A) := by
          ext t
          change ¬(~t ∈ U) ↔ ~t ∉ U
          exact Iff.rfl
        rw [← hcompl]
        exact isCompl_compl }
  ⟨F_hat, pair.F_isPrime⟩

/-- Membership characterization for `PrimeFilterCarrier.hat`. -/
@[simp]
theorem mem_hat (U : PrimeFilterCarrier A) (t : A) : t ∈ U.hat ↔ ~t ∉ U := Iff.rfl

/-- Explicit set characterization $\hat{U} = \{{\sim} s \mid s \notin U\}$. -/
theorem coe_hat (U : PrimeFilterCarrier A) : (U.hat : Set A) = {~s | s ∉ U} := by
  ext t
  simp only [SetLike.mem_coe, mem_hat, Set.mem_ofPred_eq]
  exact ⟨fun ht ↦ ⟨~t, ht, tilde_tilde t⟩,
    fun ⟨s, hs, hst⟩ ↦ hst ▸ (tilde_tilde s).symm ▸ hs⟩

end PrimeFilterCarrier

private theorem exists_primeFilter_extending {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (F : Order.PFilter A) (I : Order.Ideal A) (hFI : Disjoint (F : Set A) (I : Set A)) :
    ∃ U : PrimeFilterCarrier A, (F : Set A) ⊆ U ∧ Disjoint (U : Set A) (I : Set A) := by
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let pair := hJprime.toPrimePair
  refine ⟨⟨pair.F, pair.F_isPrime⟩, ?_, ?_⟩
  · intro x hx
    change x ∈ pair.F
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
    exact Set.disjoint_left.mp hFJ hx
  · exact pair.disjoint.symm.mono_right hIJ

/-- Proposition 9 (`main.tex:427-434`): the prime filters of a bounded cyclic involutive unital
$d\ell$-magma `A` form a relevance frame `primeFilterFrame A`. -/
@[expose] def primeFilterFrame (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    RelevanceFrame (PrimeFilterCarrier A) where
  toPartialOrder := inferInstance
  I U := 1 ∈ U
  R U V W := ∀ v ∈ V, ∀ w ∈ W, v * w ∈ U
  hat := PrimeFilterCarrier.hat
  hat_hat U := by
    ext t
    simp [tilde_tilde]
  hat_anti U V := by
    simp only [PrimeFilterCarrier.le_iff, Set.subset_def, SetLike.mem_coe,
      PrimeFilterCarrier.mem_hat]
    refine ⟨fun h t htU htV ↦ htU (h (~t) htV), fun h s hsV ↦ ?_⟩
    by_contra hsU
    have h1 := h (~s) (by rwa [tilde_tilde])
    rw [tilde_tilde] at h1
    exact h1 hsV
  le_iff_exists_I_left U V := by
    refine ⟨fun hUV ↦ ?_, fun ⟨E, h1E, hEVU⟩ v hvV ↦
      CyclicInvolutiveUnitalDLatticeMagma.one_mul v ▸ hEVU 1 h1E v hvV⟩
    let I₀ : Order.Ideal A :=
      { carrier := {e : A | ∃ v ∈ V, e * v ∉ U}
        lower' := fun _ _ he'e ⟨v, hv, hev⟩ ↦
          ⟨v, hv, fun he'v ↦ hev (U.mem_of_le (mul_le_mul_right he'e v) he'v)⟩
        nonempty' := by
          obtain ⟨v₀, hv₀⟩ := V.filter.nonempty
          exact ⟨⊥, v₀, hv₀, by rw [bot_mul]; exact U.bot_notMem⟩
        directed' := fun e₁ ⟨v₁, hv₁, he₁v₁⟩ e₂ ⟨v₂, hv₂, he₂v₂⟩ ↦ by
          refine ⟨e₁ ⊔ e₂, ⟨v₁ ⊓ v₂, V.inf_mem hv₁ hv₂, ?_⟩, le_sup_left, le_sup_right⟩
          rw [CyclicInvolutiveUnitalDLatticeMagma.sup_mul, U.sup_mem_iff]
          push Not
          exact ⟨fun h ↦ he₁v₁ (U.mem_of_le (mul_le_mul_left e₁ inf_le_left) h),
            fun h ↦ he₂v₂ (U.mem_of_le (mul_le_mul_left e₂ inf_le_right) h)⟩ }
    have hdisj : Disjoint (Order.PFilter.principal (1 : A) : Set A) (I₀ : Set A) := by
      rw [Set.disjoint_left]
      rintro e heF ⟨v, hvV, hevU⟩
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at heF
      exact hevU (U.mem_of_le ((CyclicInvolutiveUnitalDLatticeMagma.one_mul v).symm.trans_le
        (mul_le_mul_right heF v)) (hUV hvV))
    obtain ⟨E, hFE, hEI⟩ := exists_primeFilter_extending (Order.PFilter.principal 1) I₀ hdisj
    refine ⟨E, hFE (Order.PFilter.mem_principal.mpr le_rfl), fun e heE v hvV ↦ ?_⟩
    by_contra hevU
    exact Set.disjoint_left.mp hEI heE ⟨v, hvV, hevU⟩
  le_iff_exists_I_right U V := by
    refine ⟨fun hUV ↦ ?_, fun ⟨E, h1E, hVEU⟩ v hvV ↦
      CyclicInvolutiveUnitalDLatticeMagma.mul_one v ▸ hVEU v hvV 1 h1E⟩
    let I₀ : Order.Ideal A :=
      { carrier := {e : A | ∃ v ∈ V, v * e ∉ U}
        lower' := fun _ _ he'e ⟨v, hv, hve⟩ ↦
          ⟨v, hv, fun hve' ↦ hve (U.mem_of_le (mul_le_mul_left v he'e) hve')⟩
        nonempty' := by
          obtain ⟨v₀, hv₀⟩ := V.filter.nonempty
          exact ⟨⊥, v₀, hv₀, by rw [mul_bot]; exact U.bot_notMem⟩
        directed' := fun e₁ ⟨v₁, hv₁, hv₁e₁⟩ e₂ ⟨v₂, hv₂, hv₂e₂⟩ ↦ by
          refine ⟨e₁ ⊔ e₂, ⟨v₁ ⊓ v₂, V.inf_mem hv₁ hv₂, ?_⟩, le_sup_left, le_sup_right⟩
          rw [CyclicInvolutiveUnitalDLatticeMagma.mul_sup, U.sup_mem_iff]
          push Not
          exact ⟨fun h ↦ hv₁e₁ (U.mem_of_le (mul_le_mul_right inf_le_left e₁) h),
            fun h ↦ hv₂e₂ (U.mem_of_le (mul_le_mul_right inf_le_right e₂) h)⟩ }
    have hdisj : Disjoint (Order.PFilter.principal (1 : A) : Set A) (I₀ : Set A) := by
      rw [Set.disjoint_left]
      rintro e heF ⟨v, hvV, hveU⟩
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at heF
      exact hveU (U.mem_of_le ((CyclicInvolutiveUnitalDLatticeMagma.mul_one v).symm.trans_le
        (mul_le_mul_left v heF)) (hUV hvV))
    obtain ⟨E, hFE, hEI⟩ := exists_primeFilter_extending (Order.PFilter.principal 1) I₀ hdisj
    refine ⟨E, hFE (Order.PFilter.mem_principal.mpr le_rfl), fun v hvV e heE ↦ ?_⟩
    by_contra hveU
    exact Set.disjoint_left.mp hEI heE ⟨v, hvV, hveU⟩
  r_down_first _ _ _ _ hU'U hUVW v hv w hw := hU'U (hUVW v hv w hw)
  r_up_second _ _ _ _ hVV' hUVW v hv w hw := hUVW v (hVV' hv) w hw
  r_up_third _ _ _ _ hWW' hUVW v hv w hw := hUVW v hv w (hWW' hw)

/-- Canonical complex-algebra instance on `LowerSet (PrimeFilterCarrier A)`. -/
instance instCyclicInvolutiveUnitalDLatticeMagmaLowerSetPrimeFilter
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    CyclicInvolutiveUnitalDLatticeMagma (LowerSet (PrimeFilterCarrier A)) :=
  relevanceFrameAlgebra (primeFilterFrame A)

/-- Proposition 10 (embedding): the canonical extension homomorphism
$a \mapsto \{U \in \mathcal{F}(\mathcal{A}) \mid a \in U\}$ from `A` into the complex algebra
of `primeFilterFrame A`. -/
def canonicalExtensionHom (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    Hom A (LowerSet (PrimeFilterCarrier A)) where
  toFun a := ⟨{U : PrimeFilterCarrier A | a ∈ U}, fun _ _ hUV haU ↦ hUV haU⟩
  map_inf' _ _ := by
    apply SetLike.ext
    intro U
    exact Order.PFilter.inf_mem_iff
  map_sup' a b := by
    apply SetLike.ext
    intro U
    exact U.sup_mem_iff a b
  map_bot' := by
    apply SetLike.ext
    intro U
    exact iff_of_false U.bot_notMem LowerSet.notMem_bot
  map_top' := by
    apply SetLike.ext
    intro U
    exact iff_of_true U.top_mem LowerSet.mem_top
  map_mul' a b := by
    apply SetLike.ext
    intro U
    change a * b ∈ U ↔ ∃ V : PrimeFilterCarrier A,
      a ∈ V ∧ ∃ W : PrimeFilterCarrier A, b ∈ W ∧ ∀ v ∈ V, ∀ w ∈ W, v * w ∈ U
    refine ⟨fun habU ↦ ?_, fun ⟨V, haV, W, hbW, hVWU⟩ ↦ hVWU a haV b hbW⟩
    let I₁ : Order.Ideal A :=
      { carrier := {v : A | v * b ∉ U}
        lower' := fun _ _ hv'v hvb hvb' ↦ hvb (U.mem_of_le (mul_le_mul_right hv'v b) hvb')
        nonempty' := ⟨⊥, by
          change ⊥ * b ∉ U
          rw [bot_mul]
          exact U.bot_notMem⟩
        directed' := fun v₁ hv₁ v₂ hv₂ ↦ by
          refine ⟨v₁ ⊔ v₂, ?_, le_sup_left, le_sup_right⟩
          change (v₁ ⊔ v₂) * b ∉ U
          rw [CyclicInvolutiveUnitalDLatticeMagma.sup_mul, U.sup_mem_iff]
          push Not
          exact ⟨hv₁, hv₂⟩ }
    have hdisj₁ : Disjoint (Order.PFilter.principal a : Set A) (I₁ : Set A) := by
      rw [Set.disjoint_left]
      intro v hvF hvbU
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hvF
      exact hvbU (U.mem_of_le (mul_le_mul_right hvF b) habU)
    obtain ⟨V, hFV, hVI⟩ := exists_primeFilter_extending (Order.PFilter.principal a) I₁ hdisj₁
    have hVbU : ∀ v ∈ V, v * b ∈ U := by
      intro v hvV
      by_contra hvbU
      exact Set.disjoint_left.mp hVI hvV hvbU
    let I₂ : Order.Ideal A :=
      { carrier := {w : A | ∃ v ∈ V, v * w ∉ U}
        lower' := fun _ _ hw'w ⟨v, hv, hvw⟩ ↦
          ⟨v, hv, fun hvw' ↦ hvw (U.mem_of_le (mul_le_mul_left v hw'w) hvw')⟩
        nonempty' := by
          obtain ⟨v₀, hv₀⟩ := V.filter.nonempty
          exact ⟨⊥, v₀, hv₀, by rw [mul_bot]; exact U.bot_notMem⟩
        directed' := fun w₁ ⟨v₁, hv₁, hv₁w₁⟩ w₂ ⟨v₂, hv₂, hv₂w₂⟩ ↦ by
          refine ⟨w₁ ⊔ w₂, ⟨v₁ ⊓ v₂, V.inf_mem hv₁ hv₂, ?_⟩, le_sup_left, le_sup_right⟩
          rw [CyclicInvolutiveUnitalDLatticeMagma.mul_sup, U.sup_mem_iff]
          push Not
          exact ⟨fun h ↦ hv₁w₁ (U.mem_of_le (mul_le_mul_right inf_le_left w₁) h),
            fun h ↦ hv₂w₂ (U.mem_of_le (mul_le_mul_right inf_le_right w₂) h)⟩ }
    have hdisj₂ : Disjoint (Order.PFilter.principal b : Set A) (I₂ : Set A) := by
      rw [Set.disjoint_left]
      rintro w hwF ⟨v, hvV, hvwU⟩
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hwF
      exact hvwU (U.mem_of_le (mul_le_mul_left v hwF) (hVbU v hvV))
    obtain ⟨W, hFW, hWI⟩ := exists_primeFilter_extending (Order.PFilter.principal b) I₂ hdisj₂
    refine ⟨V, hFV (Order.PFilter.mem_principal.mpr le_rfl),
      W, hFW (Order.PFilter.mem_principal.mpr le_rfl), ?_⟩
    intro v hvV w hwW
    by_contra hvwU
    exact Set.disjoint_left.mp hWI hwW ⟨v, hvV, hvwU⟩
  map_one' := by
    apply SetLike.ext
    intro U
    change (1 : A) ∈ U ↔ ∃ E : PrimeFilterCarrier A, (1 : A) ∈ E ∧ (E : Set A) ⊆ U
    exact ⟨fun h1U ↦ ⟨U, h1U, Set.Subset.rfl⟩, fun ⟨E, h1E, hEU⟩ ↦ hEU h1E⟩
  map_tilde' a := by
    apply SetLike.ext
    intro U
    change ~a ∈ U ↔ ¬(~a ∉ U)
    exact not_not.symm

/-- Evaluation of `canonicalExtensionHom`. -/
@[simp]
theorem mem_canonicalExtensionHom {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (a : A) (U : PrimeFilterCarrier A) :
    U ∈ canonicalExtensionHom A a ↔ a ∈ U := Iff.rfl

/-- Proposition 10 (injectivity): `canonicalExtensionHom A` is injective. -/
theorem canonicalExtensionHom_injective (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    Function.Injective (canonicalExtensionHom A) := by
  intro a b hab
  have hle : ∀ x y : A, canonicalExtensionHom A x = canonicalExtensionHom A y → x ≤ y := by
    intro x y hxy
    by_contra hnle
    have hdisj :
        Disjoint (Order.PFilter.principal x : Set A) (Order.Ideal.principal y : Set A) := by
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hzx
      rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hzy
      exact hnle (hzx.trans hzy)
    obtain ⟨U, hFU, hUI⟩ :=
      exists_primeFilter_extending (Order.PFilter.principal x) (Order.Ideal.principal y) hdisj
    have hxU : U ∈ canonicalExtensionHom A x := hFU (Order.PFilter.mem_principal.mpr le_rfl)
    rw [hxy] at hxU
    exact Set.disjoint_left.mp hUI hxU Order.Ideal.mem_principal_self
  exact le_antisymm (hle a b hab) (hle b a hab.symm)

/-- Proposition 10 (representation transfer): if the canonical extension of `A` is representable,
then `A` is representable. -/
theorem isRepresentable_of_isRepresentable_canonicalExtension
    (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : IsRepresentable (LowerSet (PrimeFilterCarrier A))) :
    IsRepresentable A := by
  obtain ⟨X, instPO, rep, hrep⟩ := h
  refine ⟨X, instPO, rep.comp (canonicalExtensionHom A), ?_, ?_⟩
  · exact hrep.injective.comp (canonicalExtensionHom_injective A)
  · simp only [Hom.comp_apply, (canonicalExtensionHom A).map_top]
    exact hrep.top_equivalence

end CanonicalExtension

end Papers.arxiv_2301_02213
