module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "An extension of Birkhoff's
   representation theorem to infinite distributive lattices", arXiv:2303.04267 (v2),
   https://arxiv.org/abs/2303.04267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.Lattice.MetricLattice.Basic
public import PaperLib.Order.UpperLower.FiniteLowerSet
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Extension of Birkhoff's Representation Theorem to Locally Finite Distributive Lattices

This module formalizes under standard Lean axioms the finite and locally finite order-ideal
representation theorems from Dale R. Worley, *An extension of Birkhoff's representation theorem to
infinite distributive lattices*, arXiv:2303.04267v2:

1. **Join-irreducibility and exclusion of $\hat{0}$**: characterization of join-irreducible elements
   (`SupIrred`) in a join-semilattice with bottom as elements not expressible as the join of a
   finite set of strictly smaller elements (`supIrred_iff_not_exists_finset_lt_sup_eq`, and the
   bottom-free nonempty-finset form `supIrred_iff_not_isMin_and_not_exists_nonempty_finset_sup'`),
   together with the weak binary join-irreducibility predicate (`IsWeakJoinIrred`, aliasing
   `Order.IsWeakSupIrred`) showing why including $\bot$ produces two distinct minimal ideals
   ($\varnothing$ and $\{\bot\}$), prevents the canonical map $x \mapsto \{p \mid p \le x\}$ from
   attaining $\varnothing$ even on infinite lattices (`weakJoinIrredLowerSet_ne_bot`), and increases
   the number of order ideals of a finite distributive lattice from $|L|$ to $|L| + 1$
   (`natCard_lowerSet_isWeakJoinIrred`, `isEmpty_orderIso_lowerSet_isWeakJoinIrred`).
2. **Finite Birkhoff representation (Theorem 1)**: canonical order isomorphism
   `birkhoffFiniteOrderIso : L ≃o LowerSet {x : L // SupIrred x}` for every nonempty finite
   distributive lattice $L$, synthesizing the least element internally without requiring an
   `[OrderBot L]`, `[Fintype L]`, or `[DecidableEq L]` hypothesis.
3. **Extended Birkhoff representation (Theorem 2) for locally finite distributive lattices with
   $\hat{0}$**: canonical order isomorphism
   `birkhoffExtensionOrderIso : L ≃o FiniteLowerSet {x : L // SupIrred x}` onto the canonical
   lattice `Order.FiniteLowerSet` of finite order ideals
   (`PaperLib.Order.UpperLower.FiniteLowerSet`), both in typeclass form
   (`birkhoffExtensionOrderIso`), explicit interval-finiteness and bottom
   hypothesis form (`birkhoffExtensionOfFiniteIcc`), and Mathlib subtype form
   (`birkhoffExtensionSubtypeOrderIso`), sending $x \mapsto \{p \in \mathcal{J}(L) \mid p \le x\}$
   with inverse $S \mapsto \bigvee S$, together with classification up to order isomorphism by
   join-irreducible subposets (`nonempty_orderIso_iff_supIrred_of_locallyFinite`).
4. **Motivating combinatorial archetypes**: Young's lattice and the lattice of shifted shapes as
   finite order ideals of the positive quadrant and octant are formalized in
   `Papers.arxiv_2303_04267.Archetypes`.

## Main declarations

- `Papers.arxiv_2303_04267.FiniteLowerSet`
- `Papers.arxiv_2303_04267.supIrred_iff_not_exists_finset_lt_sup_eq`,
  `Papers.arxiv_2303_04267.supIrred_iff_not_isMin_and_not_exists_nonempty_finset_sup'`,
  `Papers.arxiv_2303_04267.exists_empty_finset_lt_sup_eq_bot`
- `Papers.arxiv_2303_04267.IsWeakJoinIrred`,
  `Papers.arxiv_2303_04267.bot_ne_Iic_bot_isWeakJoinIrred`,
  `Papers.arxiv_2303_04267.bot_mem_weakJoinIrred_le`,
  `Papers.arxiv_2303_04267.weakJoinIrredLowerSet_ne_bot`,
  `Papers.arxiv_2303_04267.natCard_lowerSet_isWeakJoinIrred`,
  `Papers.arxiv_2303_04267.isEmpty_orderIso_lowerSet_isWeakJoinIrred`
- `Papers.arxiv_2303_04267.birkhoffFiniteOrderIso`,
  `Papers.arxiv_2303_04267.birkhoffFiniteOrderIso_symm_apply`
- `Papers.arxiv_2303_04267.birkhoffExtensionOrderIso`,
  `Papers.arxiv_2303_04267.birkhoffExtensionOfFiniteIcc`,
  `Papers.arxiv_2303_04267.birkhoffExtensionSubtypeOrderIso`,
  `Papers.arxiv_2303_04267.nonempty_orderIso_iff_supIrred_of_locallyFinite`

## Source correspondence

- `main.tex`, Theorem 1 (lines 46–61):
  `birkhoffFiniteOrderIso`, `birkhoffFiniteOrderIso_def`, `mem_birkhoffFiniteOrderIso_iff`,
  `coe_birkhoffFiniteOrderIso_apply`, `birkhoffFiniteOrderIso_symm_apply`,
  `birkhoffFiniteOrderIso_bot`, `birkhoffFiniteOrderIso_sup`, `birkhoffFiniteOrderIso_inf`.
- `main.tex`, $\hat{0}$ join-irreducibility remark (lines 63–70):
  `supIrred_iff_not_exists_finset_lt_sup_eq`,
  `supIrred_iff_not_isMin_and_not_exists_nonempty_finset_sup'`,
  `exists_empty_finset_lt_sup_eq_bot`,
  `IsWeakJoinIrred`, `isWeakJoinIrred_def`, `isWeakJoinIrred_iff`,
  `isWeakJoinIrred_of_supIrred`, `isWeakJoinIrred_bot`,
  `bot_ne_Iic_bot_isWeakJoinIrred`, `bot_mem_weakJoinIrred_le`, `weakJoinIrredLowerSet_ne_bot`,
  `lowerSetIsWeakJoinIrredOrderIsoWithBot`, `natCard_lowerSet_isWeakJoinIrred`,
  `isEmpty_orderIso_lowerSet_isWeakJoinIrred`.
- `main.tex`, finite order ideals and motivating Young/shifted-shape
  archetypes (lines 72–89): `FiniteLowerSet` (`Order.FiniteLowerSet` in
  `PaperLib.Order.UpperLower.FiniteLowerSet`) and `Papers.arxiv_2303_04267.Archetypes`.
- `main.tex`, Theorem 2 (lines 92–142):
  `birkhoffExtensionOrderIso`, `mem_birkhoffExtensionOrderIso_iff`,
  `coe_birkhoffExtensionOrderIso_apply`, `birkhoffExtensionOrderIso_symm_apply`,
  `birkhoffExtensionOrderIso_bot`, `birkhoffExtensionOrderIso_sup`, `birkhoffExtensionOrderIso_inf`,
  `birkhoffExtensionOfFiniteIcc`, `mem_birkhoffExtensionOfFiniteIcc_iff`,
  `birkhoffExtensionOfFiniteIcc_symm_apply`, `birkhoffExtensionSubtypeOrderIso`,
  `birkhoffExtensionSubtypeOrderIso_def`, `coe_birkhoffExtensionSubtypeOrderIso_apply`,
  `mem_birkhoffExtensionSubtypeOrderIso_iff`, `birkhoffExtensionSubtypeOrderIso_symm_apply`,
  `orderIsoOfSupIrredOrderIsoOfLocallyFinite`, `nonempty_orderIso_iff_supIrred_of_locallyFinite`.
-/

public section

namespace Papers.arxiv_2303_04267

/-- Alias for the canonical lattice `Order.FiniteLowerSet` of finite order ideals of a poset. -/
abbrev FiniteLowerSet := Order.FiniteLowerSet

/-! ### Join-irreducibility and exclusion of $\bot$ -/

section JoinIrreducibilityAndBot

/-- The least element $\bot$ of a join-semilattice is the join of the empty finite set of strictly
smaller elements, witnessing that $\bot$ is a zero-ary join and hence not join-irreducible. -/
theorem exists_empty_finset_lt_sup_eq_bot {L : Type*} [SemilatticeSup L] [OrderBot L] :
    (∀ y ∈ (∅ : Finset L), y < (⊥ : L)) ∧ (∅ : Finset L).sup id = ⊥ :=
  ⟨fun _ hy ↦ absurd hy (Finset.notMem_empty _), Finset.sup_empty⟩

/-- In a join-semilattice $L$ with least element $\bot$, an element $x \in L$ is join-irreducible
(`SupIrred x`) if and only if $x$ cannot be expressed as the join of a finite set of strictly
smaller elements. In particular, $\bot = \bigvee \varnothing$ is excluded because $S = \varnothing$
has zero elements. -/
theorem supIrred_iff_not_exists_finset_lt_sup_eq {L : Type*} [SemilatticeSup L] [OrderBot L]
    {x : L} :
    SupIrred x ↔ ¬ ∃ S : Finset L, (∀ y ∈ S, y < x) ∧ S.sup id = x := by
  refine ⟨fun hx ⟨S, hlt, hsup⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hyS, hyx⟩ := hx.finset_sup_eq hsup
    exact (hlt y hyS).ne hyx
  · by_contra hx
    rw [not_supIrred] at hx
    rcases hx with hmin | ⟨a, b, hab, ha, hb⟩
    · rw [hmin.eq_bot] at h
      exact h ⟨∅, exists_empty_finset_lt_sup_eq_bot⟩
    · classical
      refine h ⟨{a, b}, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyb
        · exact ha
        · exact (Finset.mem_singleton.mp hyb) ▸ hb
      · rw [Finset.sup_insert, Finset.sup_singleton]
        exact hab

/-- In any join-semilattice $L$ (without assuming `[OrderBot L]`), an element $x \in L$ is
join-irreducible (`SupIrred x`) if and only if $x$ is not minimal and cannot be expressed as the
join of a nonempty finite set of strictly smaller elements. -/
theorem supIrred_iff_not_isMin_and_not_exists_nonempty_finset_sup' {L : Type*} [SemilatticeSup L]
    {x : L} :
    SupIrred x ↔
      ¬ IsMin x ∧ ¬ ∃ (S : Finset L) (hS : S.Nonempty), (∀ y ∈ S, y < x) ∧ S.sup' hS id = x := by
  refine ⟨fun hx ↦ ⟨hx.not_isMin, ?_⟩, fun ⟨hnmin, h⟩ ↦ ?_⟩
  · rintro ⟨S, hS, hlt, hsup⟩
    have hex : S.sup' hS id = x → ∃ y ∈ S, y = x := by
      refine Finset.sup'_induction (p := fun z ↦ z = x → ∃ y ∈ S, y = x) hS id
        ?_ (fun y hy hyx ↦ ⟨y, hy, hyx⟩)
      rintro a ha b hb hab
      rcases hx.2 hab with rfl | rfl
      · exact ha rfl
      · exact hb rfl
    obtain ⟨y, hyS, hyx⟩ := hex hsup
    exact (hlt y hyS).ne hyx
  · by_contra hx
    rw [not_supIrred] at hx
    rcases hx with hmin | ⟨a, b, hab, ha, hb⟩
    · exact hnmin hmin
    · classical
      refine h ⟨{a, b}, Finset.insert_nonempty a {b}, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyb
        · exact ha
        · exact (Finset.mem_singleton.mp hyb) ▸ hb
      · rw [Finset.sup'_insert (Finset.singleton_nonempty b), Finset.sup'_singleton]
        exact hab

/-- Binary join-irreducibility without excluding minimal elements (aliasing `Order.IsWeakSupIrred`):
every binary join decomposition $a \sqcup b = x$ has $a = x$ or $b = x$. Unlike `SupIrred`, the
least element $\bot$ satisfies this predicate. -/
abbrev IsWeakJoinIrred {L : Type*} [SemilatticeSup L] (x : L) : Prop :=
  PaperLib.Order.IsWeakSupIrred x

/-- Definitional unfolding of `IsWeakJoinIrred`. -/
lemma isWeakJoinIrred_def {L : Type*} [SemilatticeSup L] (x : L) :
    IsWeakJoinIrred x = (∀ a b : L, a ⊔ b = x → a = x ∨ b = x) := rfl

/-- Characterization of `IsWeakJoinIrred`. -/
@[simp, grind =] theorem isWeakJoinIrred_iff {L : Type*} [SemilatticeSup L] {x : L} :
    IsWeakJoinIrred x ↔ ∀ a b : L, a ⊔ b = x → a = x ∨ b = x := Iff.rfl

/-- Every `SupIrred` element satisfies `IsWeakJoinIrred`. -/
theorem isWeakJoinIrred_of_supIrred {L : Type*} [SemilatticeSup L] {x : L} (hx : SupIrred x) :
    IsWeakJoinIrred x := hx.2

/-- In a join-semilattice with least element $\bot$, an element $x$ is join-irreducible (`SupIrred`)
if and only if $x \neq \bot$ and `IsWeakJoinIrred x`. -/
theorem supIrred_iff_ne_bot_and_isWeakJoinIrred {L : Type*} [SemilatticeSup L] [OrderBot L]
    {x : L} : SupIrred x ↔ x ≠ ⊥ ∧ IsWeakJoinIrred x :=
  ⟨fun h ↦ ⟨h.ne_bot, h.2⟩, fun ⟨hne, hw⟩ ↦ ⟨not_isMin_iff_ne_bot.mpr hne, hw⟩⟩

/-- The least element $\bot$ satisfies binary join-irreducibility (`IsWeakJoinIrred ⊥`). -/
theorem isWeakJoinIrred_bot {L : Type*} [SemilatticeSup L] [OrderBot L] :
    IsWeakJoinIrred (⊥ : L) := PaperLib.Order.isWeakSupIrred_bot

/-- In a join-semilattice with $\bot$, an element satisfies `IsWeakJoinIrred` if and only if it is
either $\bot$ or `SupIrred`. -/
theorem isWeakJoinIrred_iff_eq_bot_or_supIrred {L : Type*} [SemilatticeSup L] [OrderBot L]
    {x : L} : IsWeakJoinIrred x ↔ x = ⊥ ∨ SupIrred x := by
  by_cases hx : x = ⊥
  · subst hx; simp
  · simp [hx, supIrred_iff_ne_bot_and_isWeakJoinIrred]

/-- If $\bot$ is included among the join-irreducibles via `IsWeakJoinIrred`, the empty ideal $\bot$
and the singleton ideal $\{\bot\}$ (`LowerSet.Iic ⟨⊥, isWeakJoinIrred_bot⟩`) are distinct order
ideals. -/
theorem bot_ne_Iic_bot_isWeakJoinIrred (L : Type*) [SemilatticeSup L] [OrderBot L] :
    (⊥ : LowerSet {x : L // IsWeakJoinIrred x}) ≠
      LowerSet.Iic ⟨(⊥ : L), isWeakJoinIrred_bot⟩ :=
  (LowerSet.Iic_ne_bot (a := (⟨⊥, isWeakJoinIrred_bot⟩ : {x : L // IsWeakJoinIrred x}))).symm

/-- In any join-semilattice with $\bot$, $\bot$ belongs to the candidate weak-join-irreducible
ideal $\{p \in L \mid \mathrm{IsWeakJoinIrred}\, p \wedge p \le x\}$ for every $x \in L$. -/
theorem bot_mem_weakJoinIrred_le {L : Type*} [SemilatticeSup L] [OrderBot L] (x : L) :
    (⟨⊥, isWeakJoinIrred_bot⟩ : {p : L // IsWeakJoinIrred p}) ∈
      ({p : {p : L // IsWeakJoinIrred p} | p.1 ≤ x} : Set {p : L // IsWeakJoinIrred p}) :=
  bot_le

/-- For any join-semilattice $L$ with $\bot$ (finite or infinite), the candidate ideal map
$x \mapsto \{p \in L \mid \mathrm{IsWeakJoinIrred}\, p \wedge p \le x\}$ never attains the empty
ideal $\bot$ (in particular failing to map $\bot \mapsto \varnothing$). -/
theorem weakJoinIrredLowerSet_ne_bot {L : Type*} [SemilatticeSup L] [OrderBot L] (x : L) :
    (⟨{p : {p : L // IsWeakJoinIrred p} | p.1 ≤ x},
      fun _ _ hqp (hp : _ ≤ x) ↦ le_trans hqp hp⟩ :
      LowerSet {p : L // IsWeakJoinIrred p}) ≠ ⊥ := by
  intro hbot
  have hmem : (⟨⊥, isWeakJoinIrred_bot⟩ : {p : L // IsWeakJoinIrred p}) ∈
      (⊥ : LowerSet {p : L // IsWeakJoinIrred p}) := by
    rw [← hbot]
    exact bot_mem_weakJoinIrred_le x
  exact LowerSet.notMem_bot hmem

/-- Adjoins $\bot$ to an order ideal $I$ of join-irreducible elements to obtain a nonempty order
ideal of `{x : L // IsWeakJoinIrred x}`. -/
def insertBotLowerSet {L : Type*} [SemilatticeSup L] [OrderBot L]
    (I : LowerSet {x : L // SupIrred x}) : LowerSet {x : L // IsWeakJoinIrred x} where
  carrier := {w : {x : L // IsWeakJoinIrred x} |
    ∀ hw : w.1 ≠ ⊥,
      (⟨w.1, supIrred_iff_ne_bot_and_isWeakJoinIrred.mpr ⟨hw, w.2⟩⟩ :
        {x : L // SupIrred x}) ∈ I}
  lower' u _ hvu hu hv' :=
    have hu_ne : u.1 ≠ ⊥ := fun h0 ↦ hv' (le_bot_iff.mp (h0 ▸ hvu))
    I.lower hvu (hu hu_ne)

/-- Canonical order isomorphism `LowerSet {x : L // IsWeakJoinIrred x} ≃o
WithBot (LowerSet {x : L // SupIrred x})`: the empty ideal maps to $\bot$, while every nonempty
order ideal of `{x : L // IsWeakJoinIrred x}` contains $\bot$ and restricts to an order ideal of
`{x : L // SupIrred x}`. -/
noncomputable def lowerSetIsWeakJoinIrredOrderIsoWithBot (L : Type*) [SemilatticeSup L]
    [OrderBot L] :
    LowerSet {x : L // IsWeakJoinIrred x} ≃o WithBot (LowerSet {x : L // SupIrred x}) where
  toFun J := by
    classical
    exact if J = ⊥ then ⊥
      else ↑(⟨{p : {x : L // SupIrred x} |
          (⟨p.1, isWeakJoinIrred_of_supIrred p.2⟩ : {x : L // IsWeakJoinIrred x}) ∈ J},
        fun _ _ hqp hp ↦ J.lower hqp hp⟩ : LowerSet {x : L // SupIrred x})
  invFun o := WithBot.recBotCoe ⊥ insertBotLowerSet o
  left_inv J := by
    classical
    dsimp only
    split_ifs with hJ
    · rw [WithBot.recBotCoe_bot, hJ]
    · rw [WithBot.recBotCoe_coe]
      ext w
      change (∀ hw : w.1 ≠ ⊥, w ∈ J) ↔ w ∈ J
      by_cases hw : w.1 = ⊥
      · simp only [hw, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_iff]
        obtain ⟨z, hz⟩ := LowerSet.coe_nonempty.mpr hJ
        have hle : w ≤ z := by change w.1 ≤ z.1; rw [hw]; exact bot_le
        exact J.lower hle hz
      · exact ⟨fun h ↦ h hw, fun h _ ↦ h⟩
  right_inv o := by
    classical
    induction o with
    | bot =>
      dsimp only
      rw [WithBot.recBotCoe_bot, ite_eq_left rfl]
    | coe I =>
      dsimp only
      rw [WithBot.recBotCoe_coe]
      have hne : insertBotLowerSet I ≠ ⊥ := by
        intro hbot
        have hmem : (⟨⊥, isWeakJoinIrred_bot⟩ : {x : L // IsWeakJoinIrred x}) ∈
            (⊥ : LowerSet {x : L // IsWeakJoinIrred x}) := by
          rw [← hbot]
          exact fun hw ↦ absurd rfl hw
        exact LowerSet.notMem_bot hmem
      rw [ite_eq_right hne]
      congr 1
      ext p
      exact ⟨fun h ↦ h p.2.ne_bot, fun h _ ↦ h⟩
  map_rel_iff' {J₁ J₂} := by
    classical
    change (if J₁ = ⊥ then (⊥ : WithBot (LowerSet {x : L // SupIrred x})) else _) ≤
        (if J₂ = ⊥ then ⊥ else _) ↔ J₁ ≤ J₂
    split_ifs with h₁ h₂ h₂
    · simp [h₁, h₂]
    · simp [h₁]
    · simp only [le_bot_iff, WithBot.coe_ne_bot, false_iff]
      rw [h₂, le_bot_iff]
      exact h₁
    · rw [WithBot.coe_le_coe]
      refine ⟨fun h w hw ↦ ?_, fun h p hp ↦ h hp⟩
      by_cases hw0 : w.1 = ⊥
      · obtain ⟨z, hz⟩ := LowerSet.coe_nonempty.mpr h₂
        have hle : w ≤ z := by change w.1 ≤ z.1; rw [hw0]; exact bot_le
        exact J₂.lower hle hz
      · exact @h ⟨w.1, supIrred_iff_ne_bot_and_isWeakJoinIrred.mpr ⟨hw0, w.2⟩⟩ hw

private def withBotEquivOption (α : Type*) : WithBot α ≃ Option α where
  toFun x := WithBot.recBotCoe none some x
  invFun o := o.elim ⊥ fun a ↦ ↑a
  left_inv x := by induction x <;> rfl
  right_inv o := by cases o <;> rfl

/-- For every finite distributive lattice $L$ with $\bot$, including $\bot$ via `IsWeakJoinIrred`
produces $|L| + 1$ order ideals rather than $|L|$. -/
theorem natCard_lowerSet_isWeakJoinIrred (L : Type*) [DistribLattice L] [OrderBot L] [Finite L] :
    Nat.card (LowerSet {x : L // IsWeakJoinIrred x}) = Nat.card L + 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  have e₁ : LowerSet {x : L // IsWeakJoinIrred x} ≃ Option L :=
    (lowerSetIsWeakJoinIrredOrderIsoWithBot L).toEquiv.trans
      ((OrderIso.withBotCongr (OrderIso.lowerSetSupIrredOfFinite L).symm).toEquiv.trans
        (withBotEquivOption L))
  let _ : Fintype (LowerSet {x : L // IsWeakJoinIrred x}) := Fintype.ofEquiv (Option L) e₁.symm
  rw [Nat.card_congr e₁, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- No finite distributive lattice $L$ with $\bot$ is order-isomorphic to the lattice of order
ideals of `{x : L // IsWeakJoinIrred x}`, confirming that $\bot$ must be excluded from the poset of
join-irreducible elements. -/
theorem isEmpty_orderIso_lowerSet_isWeakJoinIrred (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : IsEmpty (L ≃o LowerSet {x : L // IsWeakJoinIrred x}) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_lowerSet_isWeakJoinIrred] at hcard
  omega

end JoinIrreducibilityAndBot

/-! ### Finite Birkhoff representation -/

section FiniteBirkhoff

/-- **Birkhoff's Representation Theorem for Finite Distributive Lattices**: any nonempty finite
distributive lattice $L$ is canonically order-isomorphic to the lattice of lower sets (order ideals)
of its poset of join-irreducible elements `{x : L // SupIrred x}`, sending $x$ to
$\{p \in \mathcal{J}(L) \mid p \le x\}$. -/
noncomputable def birkhoffFiniteOrderIso (L : Type*) [DistribLattice L] [Finite L] [Nonempty L] :
    L ≃o LowerSet {x : L // SupIrred x} :=
  let _ : Fintype L := Fintype.ofFinite L
  let _ : OrderBot L := Fintype.toOrderBot L
  OrderIso.lowerSetSupIrredOfFinite L

/-- Definitional unfolding of `birkhoffFiniteOrderIso`. -/
lemma birkhoffFiniteOrderIso_def (L : Type*) [DistribLattice L] [Finite L] [Nonempty L] :
    birkhoffFiniteOrderIso L =
      (let _ : Fintype L := Fintype.ofFinite L
      let _ : OrderBot L := Fintype.toOrderBot L
      OrderIso.lowerSetSupIrredOfFinite L) := by
  unfold birkhoffFiniteOrderIso
  rfl

/-- A join-irreducible element $p$ belongs to `birkhoffFiniteOrderIso L x` if and only if
$p \le x$. -/
@[simp, grind =] theorem mem_birkhoffFiniteOrderIso_iff {L : Type*} [DistribLattice L] [Finite L]
    [Nonempty L] {x : L} {p : {x : L // SupIrred x}} :
    p ∈ birkhoffFiniteOrderIso L x ↔ p.1 ≤ x := by
  rw [birkhoffFiniteOrderIso_def]
  let _ : Fintype L := Fintype.ofFinite L
  let _ : OrderBot L := Fintype.toOrderBot L
  exact OrderIso.mem_lowerSetSupIrredOfFinite_iff L x p

/-- Underlying set of `birkhoffFiniteOrderIso L x`. -/
@[simp, grind =] theorem coe_birkhoffFiniteOrderIso_apply (L : Type*) [DistribLattice L] [Finite L]
    [Nonempty L] (x : L) :
    (birkhoffFiniteOrderIso L x : Set {x : L // SupIrred x}) = {p | p.1 ≤ x} := by
  ext p
  exact mem_birkhoffFiniteOrderIso_iff

/-- Agreement of `birkhoffFiniteOrderIso L` with `OrderIso.lowerSetSupIrredOfFinite L` when $L$
carries an `OrderBot` instance. -/
theorem birkhoffFiniteOrderIso_eq_lowerSetSupIrredOfFinite (L : Type*) [DistribLattice L]
    [OrderBot L] [Finite L] :
    birkhoffFiniteOrderIso L = OrderIso.lowerSetSupIrredOfFinite L := by
  ext x p
  change p ∈ birkhoffFiniteOrderIso L x ↔ p ∈ OrderIso.lowerSetSupIrredOfFinite L x
  rw [mem_birkhoffFiniteOrderIso_iff, OrderIso.mem_lowerSetSupIrredOfFinite_iff]

/-- Inverse of `birkhoffFiniteOrderIso`, sending each order ideal $S$ of join-irreducible elements
to $\bigvee S$. -/
@[simp, grind =] theorem birkhoffFiniteOrderIso_symm_apply (L : Type*) [DistribLattice L]
    [OrderBot L] [Finite L] (S : LowerSet {x : L // SupIrred x}) :
    (birkhoffFiniteOrderIso L).symm S =
      (S : Set {x : L // SupIrred x}).toFinite.toFinset.sup Subtype.val := by
  rw [birkhoffFiniteOrderIso_eq_lowerSetSupIrredOfFinite]
  exact OrderIso.lowerSetSupIrredOfFinite_symm_apply L S

/-- `birkhoffFiniteOrderIso` maps the least element $\bot$ to the empty order ideal $\bot$. -/
theorem birkhoffFiniteOrderIso_bot (L : Type*) [DistribLattice L] [OrderBot L] [Finite L] :
    birkhoffFiniteOrderIso L ⊥ = ⊥ :=
  (birkhoffFiniteOrderIso L).map_bot

/-- `birkhoffFiniteOrderIso` preserves binary joins. -/
theorem birkhoffFiniteOrderIso_sup (L : Type*) [DistribLattice L] [Finite L] [Nonempty L]
    (x y : L) :
    birkhoffFiniteOrderIso L (x ⊔ y) = birkhoffFiniteOrderIso L x ⊔ birkhoffFiniteOrderIso L y :=
  (birkhoffFiniteOrderIso L).map_sup x y

/-- `birkhoffFiniteOrderIso` preserves binary meets. -/
theorem birkhoffFiniteOrderIso_inf (L : Type*) [DistribLattice L] [Finite L] [Nonempty L]
    (x y : L) :
    birkhoffFiniteOrderIso L (x ⊓ y) = birkhoffFiniteOrderIso L x ⊓ birkhoffFiniteOrderIso L y :=
  (birkhoffFiniteOrderIso L).map_inf x y

end FiniteBirkhoff

/-! ### Extended Birkhoff representation for locally finite distributive lattices with $\bot$ -/

section BirkhoffExtension

/-- For any element $x$ in a locally finite join-semilattice $L$ with $\bot$, the set of
join-irreducible elements $\le x$ is finite because it injects into the finite interval
`[⊥, x]`. -/
lemma finite_supIrred_le {L : Type*} [SemilatticeSup L] [LocallyFiniteOrder L] [OrderBot L]
    (x : L) : ({p : {a : L // SupIrred a} | p.1 ≤ x} : Set {a : L // SupIrred a}).Finite :=
  ((Set.finite_Icc (⊥ : L) x).preimage Subtype.val_injective.injOn).subset
    fun _ hp ↦ ⟨bot_le, hp⟩

/-- **Extension of Birkhoff's Representation Theorem**: if a distributive lattice $L$ is locally
finite and has a least element $\bot$, then $L$ is canonically order-isomorphic to the lattice of
finite order ideals `FiniteLowerSet {x : L // SupIrred x}` of its poset of join-irreducible
elements, sending $x \in L$ to $\{p \in \mathcal{J}(L) \mid p \le x\}$ with inverse
$S \mapsto \bigvee S$. -/
noncomputable def birkhoffExtensionOrderIso (L : Type*) [DistribLattice L] [LocallyFiniteOrder L]
    [OrderBot L] : L ≃o FiniteLowerSet {x : L // SupIrred x} where
  toFun x :=
    Order.FiniteLowerSet.ofSet {p : {a : L // SupIrred a} | p.1 ≤ x}
      (fun _ _ hqp (hp : _ ≤ x) ↦ le_trans hqp hp) (finite_supIrred_le x)
  invFun S := S.finite_coe.toFinset.sup Subtype.val
  left_inv x := by
    refine le_antisymm
      (Finset.sup_le fun p hp ↦
        Order.FiniteLowerSet.mem_ofSet.mp ((Set.Finite.mem_toFinset _).mp hp)) ?_
    obtain ⟨I, rfl, hI⟩ := exists_supIrred_decomposition x
    exact Finset.sup_le fun p hpI ↦
      Finset.le_sup (f := Subtype.val) (b := ⟨p, hI hpI⟩)
        ((Set.Finite.mem_toFinset _).mpr
          (Order.FiniteLowerSet.mem_ofSet.mpr (Finset.le_sup (f := id) hpI)))
  right_inv S := by
    apply SetLike.ext
    intro p
    dsimp only
    refine Order.FiniteLowerSet.mem_ofSet.trans ?_
    change p.1 ≤ S.finite_coe.toFinset.sup Subtype.val ↔ p ∈ S
    rw [p.2.supPrime.le_finset_sup]
    exact ⟨fun ⟨q, hq, hpq⟩ ↦ S.lower hpq ((Set.Finite.mem_toFinset _).mp hq),
      fun hpS ↦ ⟨p, (Set.Finite.mem_toFinset _).mpr hpS, le_rfl⟩⟩
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun hxy p hp ↦
      Order.FiniteLowerSet.mem_ofSet.mpr ((Order.FiniteLowerSet.mem_ofSet.mp hp).trans hxy)⟩
    obtain ⟨I, rfl, hI⟩ := exists_supIrred_decomposition x
    exact Finset.sup_le fun p hpI ↦
      Order.FiniteLowerSet.mem_ofSet.mp
        (h (x := ⟨p, hI hpI⟩) (Order.FiniteLowerSet.mem_ofSet.mpr (Finset.le_sup (f := id) hpI)))

/-- A join-irreducible element $p$ belongs to `birkhoffExtensionOrderIso L x` if and only if
$p \le x$. -/
@[simp, grind =] theorem mem_birkhoffExtensionOrderIso_iff {L : Type*} [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] {x : L} {p : {x : L // SupIrred x}} :
    p ∈ birkhoffExtensionOrderIso L x ↔ p.1 ≤ x :=
  Order.FiniteLowerSet.mem_ofSet

/-- Carrier set of `birkhoffExtensionOrderIso L x`. -/
@[simp, grind =] theorem coe_birkhoffExtensionOrderIso_apply (L : Type*) [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] (x : L) :
    (birkhoffExtensionOrderIso L x : Set {x : L // SupIrred x}) = {p | p.1 ≤ x} := by
  ext p
  exact mem_birkhoffExtensionOrderIso_iff

/-- Inverse of `birkhoffExtensionOrderIso`, sending a finite order ideal $S$ of join-irreducible
elements to $\bigvee S$. -/
@[simp, grind =] theorem birkhoffExtensionOrderIso_symm_apply (L : Type*) [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] (S : FiniteLowerSet {x : L // SupIrred x}) :
    (birkhoffExtensionOrderIso L).symm S = S.finite_coe.toFinset.sup Subtype.val := by
  unfold birkhoffExtensionOrderIso
  rfl

/-- `birkhoffExtensionOrderIso` maps $\bot$ to the empty finite order ideal $\bot$. -/
theorem birkhoffExtensionOrderIso_bot (L : Type*) [DistribLattice L] [LocallyFiniteOrder L]
    [OrderBot L] : birkhoffExtensionOrderIso L ⊥ = ⊥ :=
  (birkhoffExtensionOrderIso L).map_bot

/-- `birkhoffExtensionOrderIso` preserves binary joins. -/
theorem birkhoffExtensionOrderIso_sup (L : Type*) [DistribLattice L] [LocallyFiniteOrder L]
    [OrderBot L] (x y : L) :
    birkhoffExtensionOrderIso L (x ⊔ y) =
      birkhoffExtensionOrderIso L x ⊔ birkhoffExtensionOrderIso L y :=
  (birkhoffExtensionOrderIso L).map_sup x y

/-- `birkhoffExtensionOrderIso` preserves binary meets. -/
theorem birkhoffExtensionOrderIso_inf (L : Type*) [DistribLattice L] [LocallyFiniteOrder L]
    [OrderBot L] (x y : L) :
    birkhoffExtensionOrderIso L (x ⊓ y) =
      birkhoffExtensionOrderIso L x ⊓ birkhoffExtensionOrderIso L y :=
  (birkhoffExtensionOrderIso L).map_inf x y

/-- Explicit `Prop`-hypothesis formulation of the extended Birkhoff representation theorem: if a
distributive lattice $L$ has finite closed intervals (`∀ x y, (Set.Icc x y).Finite`) and admits a
least element (`∃ bot, ∀ x, bot ≤ x`), then $L$ is canonically order-isomorphic to
`FiniteLowerSet {x : L // SupIrred x}`. -/
noncomputable def birkhoffExtensionOfFiniteIcc (L : Type*) [DistribLattice L]
    (hFin : ∀ x y : L, (Set.Icc x y).Finite) (hBot : ∃ bot : L, ∀ x : L, bot ≤ x) :
    L ≃o FiniteLowerSet {x : L // SupIrred x} :=
  let _ : LocallyFiniteOrder L := LocallyFiniteOrder.ofFiniteIcc hFin
  let _ : OrderBot L := { bot := hBot.choose, bot_le := hBot.choose_spec }
  birkhoffExtensionOrderIso L

/-- A join-irreducible element $p$ belongs to `birkhoffExtensionOfFiniteIcc L hFin hBot x` if and
only if $p \le x$. -/
@[simp, grind =] theorem mem_birkhoffExtensionOfFiniteIcc_iff {L : Type*} [DistribLattice L]
    {hFin : ∀ x y : L, (Set.Icc x y).Finite} {hBot : ∃ bot : L, ∀ x : L, bot ≤ x}
    {x : L} {p : {x : L // SupIrred x}} :
    p ∈ birkhoffExtensionOfFiniteIcc L hFin hBot x ↔ p.1 ≤ x := by
  let instFin : LocallyFiniteOrder L := LocallyFiniteOrder.ofFiniteIcc hFin
  let instBot : OrderBot L := { bot := hBot.choose, bot_le := hBot.choose_spec }
  unfold birkhoffExtensionOfFiniteIcc
  exact mem_birkhoffExtensionOrderIso_iff

/-- Inverse of `birkhoffExtensionOfFiniteIcc`, sending a finite order ideal $S$ of
join-irreducible elements to $\bigvee S$. -/
@[simp, grind =] theorem birkhoffExtensionOfFiniteIcc_symm_apply {L : Type*} [DistribLattice L]
    {hFin : ∀ x y : L, (Set.Icc x y).Finite} {hBot : ∃ bot : L, ∀ x : L, bot ≤ x}
    (S : FiniteLowerSet {x : L // SupIrred x}) :
    (birkhoffExtensionOfFiniteIcc L hFin hBot).symm S =
      let _ : OrderBot L := { bot := hBot.choose, bot_le := hBot.choose_spec }
      S.finite_coe.toFinset.sup Subtype.val := by
  let instFin : LocallyFiniteOrder L := LocallyFiniteOrder.ofFiniteIcc hFin
  let instBot : OrderBot L := { bot := hBot.choose, bot_le := hBot.choose_spec }
  unfold birkhoffExtensionOfFiniteIcc
  exact birkhoffExtensionOrderIso_symm_apply L S

/-- Direct Mathlib-subtype formulation of the extended Birkhoff representation theorem, using
`{I : LowerSet {x : L // SupIrred x} // (I : Set {x : L // SupIrred x}).Finite}` directly without
any custom wrapper type in the signature. -/
noncomputable def birkhoffExtensionSubtypeOrderIso (L : Type*) [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] :
    L ≃o {I : LowerSet {x : L // SupIrred x} // (I : Set {x : L // SupIrred x}).Finite} :=
  (birkhoffExtensionOrderIso L).trans (Order.FiniteLowerSet.orderIsoSubtype {x : L // SupIrred x})

/-- Definitional unfolding of `birkhoffExtensionSubtypeOrderIso`. -/
lemma birkhoffExtensionSubtypeOrderIso_def (L : Type*) [DistribLattice L] [LocallyFiniteOrder L]
    [OrderBot L] :
    birkhoffExtensionSubtypeOrderIso L =
      (birkhoffExtensionOrderIso L).trans
        (Order.FiniteLowerSet.orderIsoSubtype {x : L // SupIrred x}) := by
  unfold birkhoffExtensionSubtypeOrderIso
  rfl

/-- Underlying `LowerSet` of `birkhoffExtensionSubtypeOrderIso L x`. -/
@[simp, grind =] theorem coe_birkhoffExtensionSubtypeOrderIso_apply (L : Type*) [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] (x : L) :
    ((birkhoffExtensionSubtypeOrderIso L x).1 : Set {x : L // SupIrred x}) = {p | p.1 ≤ x} := by
  rw [birkhoffExtensionSubtypeOrderIso_def, OrderIso.trans_apply,
    Order.FiniteLowerSet.coe_orderIsoSubtype_apply, Order.FiniteLowerSet.coe_toLowerSet,
    coe_birkhoffExtensionOrderIso_apply]

/-- Membership characterization for `birkhoffExtensionSubtypeOrderIso L x`. -/
@[simp, grind =] theorem mem_birkhoffExtensionSubtypeOrderIso_iff {L : Type*} [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L] {x : L} {p : {x : L // SupIrred x}} :
    p ∈ (birkhoffExtensionSubtypeOrderIso L x).1 ↔ p.1 ≤ x := by
  rw [birkhoffExtensionSubtypeOrderIso_def, OrderIso.trans_apply,
    Order.FiniteLowerSet.coe_orderIsoSubtype_apply, Order.FiniteLowerSet.mem_toLowerSet,
    mem_birkhoffExtensionOrderIso_iff]

/-- Inverse of `birkhoffExtensionSubtypeOrderIso`, sending a finite `LowerSet` $I$ of
join-irreducibles to $\bigvee I$. -/
@[simp, grind =] theorem birkhoffExtensionSubtypeOrderIso_symm_apply (L : Type*) [DistribLattice L]
    [LocallyFiniteOrder L] [OrderBot L]
    (I : {I : LowerSet {x : L // SupIrred x} // (I : Set {x : L // SupIrred x}).Finite}) :
    (birkhoffExtensionSubtypeOrderIso L).symm I = I.2.toFinset.sup Subtype.val := by
  rw [birkhoffExtensionSubtypeOrderIso_def, OrderIso.symm_trans_apply,
    birkhoffExtensionOrderIso_symm_apply]
  have hset : (((Order.FiniteLowerSet.orderIsoSubtype {x : L // SupIrred x}).symm I :
      FiniteLowerSet {x : L // SupIrred x}) : Set {x : L // SupIrred x}) = (I.1 : Set _) := by
    rw [← Order.FiniteLowerSet.coe_toLowerSet,
      Order.FiniteLowerSet.toLowerSet_orderIsoSubtype_symm_apply]
  congr 1
  ext p
  simp [hset]

/-- Any order isomorphism between the join-irreducible subposets of two locally finite distributive
lattices with $\bot$ lifts canonically to an order isomorphism between the lattices themselves. -/
noncomputable def orderIsoOfSupIrredOrderIsoOfLocallyFinite {L₁ L₂ : Type*}
    [DistribLattice L₁] [LocallyFiniteOrder L₁] [OrderBot L₁]
    [DistribLattice L₂] [LocallyFiniteOrder L₂] [OrderBot L₂]
    (e : {x : L₁ // SupIrred x} ≃o {y : L₂ // SupIrred y}) : L₁ ≃o L₂ :=
  (birkhoffExtensionOrderIso L₁).trans
    ((Order.FiniteLowerSet.map e).trans (birkhoffExtensionOrderIso L₂).symm)

/-- Two locally finite distributive lattices with $\bot$ are order-isomorphic if and only if their
posets of join-irreducible elements (`SupIrred`) are order-isomorphic. -/
theorem nonempty_orderIso_iff_supIrred_of_locallyFinite {L₁ L₂ : Type*}
    [DistribLattice L₁] [LocallyFiniteOrder L₁] [OrderBot L₁]
    [DistribLattice L₂] [LocallyFiniteOrder L₂] [OrderBot L₂] :
    Nonempty (L₁ ≃o L₂) ↔ Nonempty ({x : L₁ // SupIrred x} ≃o {y : L₂ // SupIrred y}) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.supIrredCongr⟩, fun ⟨e⟩ ↦ ⟨orderIsoOfSupIrredOrderIsoOfLocallyFinite e⟩⟩

end BirkhoffExtension

end Papers.arxiv_2303_04267
