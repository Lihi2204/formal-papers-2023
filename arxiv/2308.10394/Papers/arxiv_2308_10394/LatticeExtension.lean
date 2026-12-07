module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10394.Fence
public import Papers.arxiv_2308_10394.BlockPartition
public import Papers.arxiv_2308_10394.PosetConstruction
public import Papers.arxiv_2308_10394.AutomorphismGroup
public import Papers.arxiv_2308_10394.Cardinality

import Mathlib.Basic.Finite.Sum

/-!
# Three-Element Extension `L` of `U_{G ⋊ {{1,...,n}}}` (`main.tex:1386-1409`)

Formalizes the 3-element extension `ExtendedRepElem hn G` obtained from
`RepElem G (trivialBlockSystem hn G).toPartitions` by adjoining `bot`, `center`, and `top` with
`F < center < T` and `G < center < T`. Proves the cardinality `(n + 1) * |G| + 3 * n + 3`,
disproves the lattice claim for all `n ≥ 1` and `G ≤ S_n`, proves `Aut(ExtendedRepElem hn G) ≃* G`
for `2 ≤ n`, and exhibits the `n = 1` counterexample (`|Aut| = 2 ≠ 1`). All proofs use only
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_10394

section Carrier

variable {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))

/-- Three-element extension of `RepElem G (trivialBlockSystem hn G).toPartitions` adjoining
bottom (`bot`), center (`center`), and top (`top`). -/
inductive ExtendedRepElem {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) : Type
  | bot : ExtendedRepElem hn G
  | base (x : RepElem G (trivialBlockSystem hn G).toPartitions) : ExtendedRepElem hn G
  | center : ExtendedRepElem hn G
  | top : ExtendedRepElem hn G

/-- Equivalence between `ExtendedRepElem hn G` and `RepElem G ... ⊕ Fin 3`. -/
def extendedRepElemEquivSum :
    ExtendedRepElem hn G ≃ RepElem G (trivialBlockSystem hn G).toPartitions ⊕ Fin 3 where
  toFun | .bot => .inr 0 | .base x => .inl x | .center => .inr 1 | .top => .inr 2
  invFun
    | .inl x => .base x
    | .inr ⟨0, _⟩ => .bot | .inr ⟨1, _⟩ => .center | .inr ⟨_ + 2, _⟩ => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨i, h⟩
    · rfl
    · match i with | 0 | 1 | 2 => rfl | _ + 3 => exact absurd h (by omega)

@[simp] theorem extendedRepElemEquivSum_bot :
    extendedRepElemEquivSum hn G .bot = Sum.inr 0 := by simp [extendedRepElemEquivSum]
@[simp] theorem extendedRepElemEquivSum_base
    (x : RepElem G (trivialBlockSystem hn G).toPartitions) :
    extendedRepElemEquivSum hn G (.base x) = Sum.inl x := by simp [extendedRepElemEquivSum]
@[simp] theorem extendedRepElemEquivSum_center :
    extendedRepElemEquivSum hn G .center = Sum.inr 1 := by simp [extendedRepElemEquivSum]
@[simp] theorem extendedRepElemEquivSum_top :
    extendedRepElemEquivSum hn G .top = Sum.inr 2 := by simp [extendedRepElemEquivSum]

/-- Finiteness of `ExtendedRepElem hn G`. -/
instance instFiniteExtendedRepElem : Finite (ExtendedRepElem hn G) :=
  Finite.of_equiv _ (extendedRepElemEquivSum hn G).symm

/-- Cardinality of the 3-element extension: `|L| = (n + 1) * |G| + 3n + 3`. -/
theorem card_extendedRepElem :
    Nat.card (ExtendedRepElem hn G) = (n + 1) * Nat.card G + 3 * n + 3 := by
  rw [Nat.card_congr (extendedRepElemEquivSum hn G), Nat.card_sum, Nat.card_fin,
    repElem_card_trivial hn G]

end Carrier

section Order

variable {n : ℕ} {hn : 0 < n} {G : Subgroup (Equiv.Perm (Fin n))}

/-- Transitive-closure order on `ExtendedRepElem hn G`: `bot` is bottom, `top` is top,
`F ∪ G < center < T`, and `base x ≤ base y` iff `x ≤ y` in `RepElem` or `x ∈ F ∪ G`, `y ∈ T`. -/
def ExtendedRepElem.le : ExtendedRepElem hn G → ExtendedRepElem hn G → Prop
  | .bot, _ => True | _, .top => True
  | .base x, .base y => x ≤ y ∨
      (((∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ)) ∧ ∃ t : Fin n, y = .dom t)
  | .base x, .center => (∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ)
  | .center, .base y => ∃ t : Fin n, y = .dom t
  | .center, .center => True | _, _ => False

private theorem fg_ne_dom {x : RepElem G (trivialBlockSystem hn G).toPartitions} {t : Fin n}
    (hfg : (∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ)) (ht : x = .dom t) :
    False := by subst ht; rcases hfg with ⟨_, h⟩ | ⟨_, h⟩ <;> injection h

private theorem base_fg_of_le {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hxy : x ≤ y) (hy : (∃ a : Fence n, y = .fence a) ∨ (∃ θ : G, y = .group θ)) :
    (∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ) := by
  rcases hy with ⟨b, rfl⟩ | ⟨θ, rfl⟩ <;> rcases x with a | θ' | ⟨B, μ, j⟩ | t <;>
    first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | exact False.elim (by simp at hxy)

private theorem base_dom_of_le {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hxy : x ≤ y) (hx : ∃ t : Fin n, x = .dom t) : ∃ t : Fin n, y = .dom t := by
  obtain ⟨t, rfl⟩ := hx; rcases y with a | θ | ⟨B, μ, j⟩ | t' <;>
    first | exact ⟨_, rfl⟩ | exact False.elim (by simp at hxy)

/-- Partial order on `ExtendedRepElem hn G`. -/
instance instPartialOrderExtendedRepElem : PartialOrder (ExtendedRepElem hn G) where
  le := ExtendedRepElem.le
  le_refl x := by cases x <;> first | trivial | exact Or.inl le_rfl
  le_trans x y z hxy hyz := by
    rcases x with _ | a | _ | _ <;> rcases y with _ | b | _ | _ <;> rcases z with _ | c | _ | _
    all_goals try trivial
    · exact hxy.elim (fun h ↦ hyz.elim (fun h' ↦ Or.inl (le_trans h h'))
        fun ⟨hb, hc⟩ ↦ Or.inr ⟨base_fg_of_le h hb, hc⟩) fun ⟨ha, t, ht⟩ ↦ hyz.elim
        (fun h' ↦ Or.inr ⟨ha, base_dom_of_le h' ⟨t, ht⟩⟩) fun ⟨hb, _⟩ ↦
        False.elim (fg_ne_dom hb ht)
    · exact hxy.elim (fun h ↦ base_fg_of_le h hyz) fun ⟨_, _, ht⟩ ↦ False.elim (fg_ne_dom hyz ht)
    · exact Or.inr ⟨hxy, hyz⟩
    · exact hyz.elim (fun h ↦ base_dom_of_le h hxy) fun ⟨hb, _⟩ ↦
        let ⟨_, ht⟩ := hxy; False.elim (fg_ne_dom hb ht)
  le_antisymm x y hxy hyx := by
    rcases x with _ | a | _ | _ <;> rcases y with _ | b | _ | _
    all_goals try first | rfl | exact False.elim hxy | exact False.elim hyx
    · rcases hxy with hxy | ⟨ha, ⟨t, rfl⟩⟩
      · rcases hyx with hyx | ⟨hb, ⟨s, rfl⟩⟩
        · exact congrArg ExtendedRepElem.base (le_antisymm hxy hyx)
        · rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> exact False.elim (by
            first | exact not_repElem_dom_le_fence s _ (h ▸ hxy)
                  | exact not_repElem_dom_le_group s _ (h ▸ hxy))
      · rcases hyx with hyx | ⟨hb, _⟩
        · rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact False.elim (by
            first | exact not_repElem_dom_le_fence t _ hyx
                  | exact not_repElem_dom_le_group t _ hyx)
        · exact False.elim (fg_ne_dom hb rfl)
    · obtain ⟨_, rfl⟩ := hyx; exact False.elim (fg_ne_dom hxy rfl)
    · obtain ⟨_, rfl⟩ := hxy; exact False.elim (fg_ne_dom hyx rfl)

@[simp] theorem extendedRepElem_bot_le (x : ExtendedRepElem hn G) :
    (ExtendedRepElem.bot : ExtendedRepElem hn G) ≤ x := by cases x <;> trivial
@[simp] theorem extendedRepElem_le_top (x : ExtendedRepElem hn G) :
    x ≤ (ExtendedRepElem.top : ExtendedRepElem hn G) := by cases x <;> trivial
@[simp] theorem extendedRepElem_top_le_iff (x : ExtendedRepElem hn G) :
    (ExtendedRepElem.top : ExtendedRepElem hn G) ≤ x ↔ x = .top := by
  cases x <;> simp [LE.le, ExtendedRepElem.le]
@[simp] theorem extendedRepElem_le_bot_iff (x : ExtendedRepElem hn G) :
    x ≤ (ExtendedRepElem.bot : ExtendedRepElem hn G) ↔ x = .bot := by
  cases x <;> simp [LE.le, ExtendedRepElem.le]
@[simp] theorem extendedRepElem_base_le_base_iff
    (x y : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) ≤ .base y ↔ x ≤ y ∨
      (((∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ)) ∧
        ∃ t : Fin n, y = .dom t) := by rfl
@[simp] theorem extendedRepElem_base_le_center_iff
    (x : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) ≤ .center ↔
      (∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ) := by rfl
@[simp] theorem extendedRepElem_center_le_base_iff
    (y : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.center : ExtendedRepElem hn G) ≤ .base y ↔
      ∃ t : Fin n, y = .dom t := by rfl
@[simp] theorem not_extendedRepElem_lt_bot (x : ExtendedRepElem hn G) : ¬ x < .bot := by
  rw [lt_iff_le_not_ge, extendedRepElem_le_bot_iff]; rintro ⟨rfl, h⟩; exact h le_rfl
@[simp] theorem not_extendedRepElem_top_lt (x : ExtendedRepElem hn G) :
    ¬ (ExtendedRepElem.top : ExtendedRepElem hn G) < x := by
  rw [lt_iff_le_not_ge, extendedRepElem_top_le_iff]; rintro ⟨rfl, h⟩; exact h le_rfl
@[simp] theorem extendedRepElem_bot_lt_iff (x : ExtendedRepElem hn G) :
    (ExtendedRepElem.bot : ExtendedRepElem hn G) < x ↔ x ≠ .bot := by
  rw [lt_iff_le_not_ge, extendedRepElem_le_bot_iff]; simp
@[simp] theorem extendedRepElem_lt_top_iff (x : ExtendedRepElem hn G) :
    x < (ExtendedRepElem.top : ExtendedRepElem hn G) ↔ x ≠ .top := by
  rw [lt_iff_le_not_ge, extendedRepElem_top_le_iff]; simp
@[simp] theorem extendedRepElem_base_lt_center_iff
    (x : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) < .center ↔
      (∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ) := by
  rw [lt_iff_le_not_ge, extendedRepElem_base_le_center_iff, extendedRepElem_center_le_base_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, fun ⟨_, ht⟩ ↦ fg_ne_dom hx ht⟩⟩
@[simp] theorem extendedRepElem_center_lt_base_iff
    (y : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.center : ExtendedRepElem hn G) < .base y ↔ ∃ t : Fin n, y = .dom t := by
  rw [lt_iff_le_not_ge, extendedRepElem_center_le_base_iff, extendedRepElem_base_le_center_iff]
  exact ⟨And.left, fun ⟨t, ht⟩ ↦ ⟨⟨t, ht⟩, fun hfg ↦ fg_ne_dom hfg ht⟩⟩

private theorem base_le_nonDom_iff {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hnd : ∀ t : Fin n, y ≠ .dom t) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) ≤ .base y ↔ x ≤ y :=
  (extendedRepElem_base_le_base_iff x y).trans
    ⟨fun h ↦ h.elim id fun ⟨_, t, ht⟩ ↦ False.elim (hnd t ht), Or.inl⟩

private theorem base_nonFG_le_iff {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hnfg : ¬ ((∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ))) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) ≤ .base y ↔ x ≤ y :=
  (extendedRepElem_base_le_base_iff x y).trans
    ⟨fun h ↦ h.elim id fun ⟨hfg, _⟩ ↦ False.elim (hnfg hfg), Or.inl⟩

private theorem base_dom_le_iff {t : Fin n}
    {y : RepElem G (trivialBlockSystem hn G).toPartitions} :
    (ExtendedRepElem.base (.dom t) : ExtendedRepElem hn G) ≤ .base y ↔ y = .dom t := by
  rw [base_nonFG_le_iff (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> injection h)]
  refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  obtain ⟨t', rfl⟩ := base_dom_of_le hxy ⟨t, rfl⟩
  rw [repElem_dom_le_dom_iff] at hxy; exact congrArg RepElem.dom hxy.symm

theorem extendedRepElem_base_lt_base_of_lt
    {x y : RepElem G (trivialBlockSystem hn G).toPartitions} (hxy : x < y) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) < .base y := by
  rw [lt_iff_le_not_ge, extendedRepElem_base_le_base_iff, extendedRepElem_base_le_base_iff]
  exact ⟨Or.inl hxy.le, fun h ↦ h.elim hxy.not_ge fun ⟨hy, _, ht⟩ ↦
    fg_ne_dom (base_fg_of_le hxy.le hy) ht⟩

private theorem base_lt_nonDom_iff {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hnd : ∀ t : Fin n, y ≠ .dom t) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) < .base y ↔ x < y :=
  ⟨fun h ↦ lt_of_le_not_ge ((base_le_nonDom_iff hnd).mp h.le)
    fun h' ↦ h.not_ge ((extendedRepElem_base_le_base_iff _ _).mpr (Or.inl h')),
    extendedRepElem_base_lt_base_of_lt⟩

private theorem base_nonFG_lt_iff {x y : RepElem G (trivialBlockSystem hn G).toPartitions}
    (hnfg : ¬ ((∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ))) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) < .base y ↔ x < y :=
  ⟨fun h ↦ lt_of_le_not_ge ((base_nonFG_le_iff hnfg).mp h.le)
    fun h' ↦ h.not_ge ((extendedRepElem_base_le_base_iff _ _).mpr (Or.inl h')),
    extendedRepElem_base_lt_base_of_lt⟩

theorem extendedRepElem_base_le_base_iff_of_isPretransitive [MulAction.IsPretransitive G (Fin n)]
    (x y : RepElem G (trivialBlockSystem hn G).toPartitions) :
    (ExtendedRepElem.base x : ExtendedRepElem hn G) ≤ .base y ↔ x ≤ y := by
  rw [extendedRepElem_base_le_base_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨hx, t, ht⟩ ↦ ?_, Or.inl⟩
  subst ht; rcases hx with ⟨a, rfl⟩ | ⟨θ, rfl⟩
  · cases a with
    | lower i => obtain ⟨θ, hg⟩ := MulAction.exists_smul_eq G i t
                 exact (repElem_fence_lower_le_dom_iff i t).mpr ⟨i, Or.inl rfl, θ.1, θ.2, hg⟩
    | upper k => obtain ⟨θ, hg⟩ := MulAction.exists_smul_eq G k t
                 exact (repElem_fence_upper_le_dom_iff k t).mpr ⟨θ.1, θ.2, hg⟩
  · exact repElem_group_le_dom θ t

/-- Generating comparabilities of the 3-element extension `ExtendedRepElem hn G`
(`main.tex:1386-1409`): the partial order on `U_{G ⋊ {T}}`, bottom `0`, top `1`, and the
center relations `F < c < T` and `G < c < T`. -/
inductive ExtendedRepElem.GenRel : ExtendedRepElem hn G → ExtendedRepElem hn G → Prop
  | base {x y : RepElem G (trivialBlockSystem hn G).toPartitions} (h : x ≤ y) :
      GenRel (.base x) (.base y)
  | bot_le (x : ExtendedRepElem hn G) : GenRel .bot x
  | le_top (x : ExtendedRepElem hn G) : GenRel x .top
  | fence_center (a : Fence n) : GenRel (.base (.fence a)) .center
  | group_center (θ : G) : GenRel (.base (.group θ)) .center
  | center_dom (t : Fin n) : GenRel .center (.base (.dom t))

private theorem extendedRepElem_genRel_le {x y : ExtendedRepElem hn G}
    (h : ExtendedRepElem.GenRel x y) : x ≤ y := by
  cases h with
  | base h => exact (extendedRepElem_base_le_base_iff _ _).mpr (Or.inl h)
  | bot_le _ => exact extendedRepElem_bot_le _
  | le_top _ => exact extendedRepElem_le_top _
  | fence_center a => exact (extendedRepElem_base_le_center_iff _).mpr (Or.inl ⟨a, rfl⟩)
  | group_center θ => exact (extendedRepElem_base_le_center_iff _).mpr (Or.inr ⟨θ, rfl⟩)
  | center_dom t => exact (extendedRepElem_center_le_base_iff _).mpr ⟨t, rfl⟩

/-- The partial order on `ExtendedRepElem hn G` coincides with the reflexive-transitive closure
of the generating comparabilities from `main.tex:1386-1409`. -/
theorem extendedRepElem_le_iff_reflTransGen (x y : ExtendedRepElem hn G) :
    x ≤ y ↔ Relation.ReflTransGen ExtendedRepElem.GenRel x y := by
  constructor
  · intro hxy
    rcases x with _ | a | _ | _ <;> rcases y with _ | b | _ | _
    · exact .single (.bot_le _)
    · exact .single (.bot_le _)
    · exact .single (.bot_le _)
    · exact .single (.bot_le _)
    · exact False.elim hxy
    · rcases (extendedRepElem_base_le_base_iff a b).mp hxy with hab | ⟨ha, t, rfl⟩
      · exact .single (.base hab)
      · rcases ha with ⟨f, rfl⟩ | ⟨θ, rfl⟩
        · exact .tail (.single (.fence_center f)) (.center_dom t)
        · exact .tail (.single (.group_center θ)) (.center_dom t)
    · rcases (extendedRepElem_base_le_center_iff a).mp hxy with ⟨f, rfl⟩ | ⟨θ, rfl⟩
      · exact .single (.fence_center f)
      · exact .single (.group_center θ)
    · exact .single (.le_top _)
    · exact False.elim hxy
    · obtain ⟨t, rfl⟩ := (extendedRepElem_center_le_base_iff b).mp hxy
      exact .single (.center_dom t)
    · exact .refl
    · exact .single (.le_top _)
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact .single (.le_top _)
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans ih (extendedRepElem_genRel_le hstep)

end Order

section NotLattice

/-- Disproof of the paper's lattice claim (`main.tex:1390`) for every `n ≥ 1` and `G ≤ S_n`. -/
theorem extendedRepElem_not_isLUB {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    ¬ ∃ s : ExtendedRepElem hn G,
      IsLUB {ExtendedRepElem.base (.fence (.upper ⟨0, hn⟩)), .base (.group 1)} s := by
  rintro ⟨s, hup, hleast⟩
  let B₀ : ↥(trivialBlockSystem hn G).toPartitions.1 :=
    ⟨Set.univ, mem_trivialBlockSystem_univ hn G⟩
  let μ₀ : ↥(restrictedSet G B₀.1) := ⟨restrictToBlock B₀.1 1,
    mem_restrictedSet_iff.mpr ⟨1, G.one_mem, fun x ↦ restrictToBlock_apply B₀.1 1 x⟩⟩
  let d₀ : ExtendedRepElem hn G := .base (.restrict B₀ μ₀ ⟨⟨0, hn⟩, Set.mem_univ _⟩)
  have hu : (ExtendedRepElem.base (.fence (.upper ⟨0, hn⟩)) : ExtendedRepElem hn G) ≤ s :=
    hup (Set.mem_insert _ _)
  have hg : (ExtendedRepElem.base (.group 1) : ExtendedRepElem hn G) ≤ s :=
    hup (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hsc : s ≤ .center := hleast (by rintro x (rfl | rfl) <;> simp)
  have hsd : s ≤ d₀ := hleast (by
    rintro x (rfl | rfl) <;>
      exact (base_le_nonDom_iff (fun _ h ↦ by injection h)).mpr (by simp [μ₀]))
  rcases s with _ | x | _ | _
  · simp at hu
  · rcases (extendedRepElem_base_le_center_iff x).mp hsc with ⟨a, rfl⟩ | ⟨θ, rfl⟩
    · exact not_repElem_group_le_fence 1 a ((base_le_nonDom_iff (fun _ h ↦ by injection h)).mp hg)
    · exact not_repElem_fence_le_group (.upper ⟨0, hn⟩) θ
        ((base_le_nonDom_iff (fun _ h ↦ by injection h)).mp hu)
  · obtain ⟨_, ht⟩ :=
      (extendedRepElem_center_le_base_iff (.restrict B₀ μ₀ ⟨⟨0, hn⟩, Set.mem_univ _⟩)).mp hsd
    injection ht
  · simp at hsc

/-- No `Lattice` structure on `ExtendedRepElem hn G` realizes its partial order. -/
theorem extendedRepElem_no_lattice {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    ¬ ∃ L : Lattice (ExtendedRepElem hn G),
      L.toPartialOrder = instPartialOrderExtendedRepElem := by
  rintro ⟨L, hL⟩
  let u₀ : ExtendedRepElem hn G := .base (.fence (.upper ⟨0, hn⟩))
  let g₁ : ExtendedRepElem hn G := .base (.group 1)
  refine extendedRepElem_not_isLUB hn G ⟨@Max.max _ ⟨L.sup⟩ u₀ g₁,
    by rintro x (rfl | rfl)
       · exact hL ▸ @le_sup_left _ L.toSemilatticeSup u₀ g₁
       · exact hL ▸ @le_sup_right _ L.toSemilatticeSup u₀ g₁,
    fun c hc ↦ hL ▸ @sup_le _ L.toSemilatticeSup u₀ g₁ c
      (hL ▸ hc (Set.mem_insert _ _)) (hL ▸ hc (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

end NotLattice

section Automorphism

section ForwardExt

variable {n : ℕ} {hn : 0 < n} {G : Subgroup (Equiv.Perm (Fin n))}

/-- Poset automorphism `ExtendedRepElem hn G → ExtendedRepElem hn G` extending `phiFun σ`. -/
def extPhiFun (σ : G) : ExtendedRepElem hn G → ExtendedRepElem hn G
  | .bot => .bot | .base x => .base (phiFun σ x) | .center => .center | .top => .top

@[simp] theorem extPhiFun_bot (σ : G) : extPhiFun (hn := hn) σ .bot = .bot := by simp [extPhiFun]
@[simp] theorem extPhiFun_base (σ : G) (x : RepElem G (trivialBlockSystem hn G).toPartitions) :
    extPhiFun (hn := hn) σ (.base x) = .base (phiFun σ x) := by simp [extPhiFun]
@[simp] theorem extPhiFun_center (σ : G) :
    extPhiFun (hn := hn) σ .center = .center := by simp [extPhiFun]
@[simp] theorem extPhiFun_top (σ : G) : extPhiFun (hn := hn) σ .top = .top := by simp [extPhiFun]
@[simp] theorem extPhiFun_one (x : ExtendedRepElem hn G) :
    extPhiFun (1 : G) x = x := by cases x <;> simp
theorem extPhiFun_mul (σ₁ σ₂ : G) (x : ExtendedRepElem hn G) :
    extPhiFun (σ₁ * σ₂) x = extPhiFun σ₁ (extPhiFun σ₂ x) := by cases x <;> simp [phiFun_mul]

private theorem phiFun_preserves_fg {σ : G}
    {x : RepElem G (trivialBlockSystem hn G).toPartitions} :
    ((∃ a : Fence n, x = .fence a) ∨ (∃ θ : G, x = .group θ)) →
      (∃ a : Fence n, phiFun σ x = .fence a) ∨ (∃ θ : G, phiFun σ x = .group θ) := by
  rintro (⟨a, rfl⟩ | ⟨θ, rfl⟩) <;> simp

theorem extPhiFun_mono (σ : G) : Monotone (extPhiFun (hn := hn) σ) := by
  intro x y hxy
  rcases x with _ | a | _ | _ <;> rcases y with _ | b | _ | _ <;>
    simp only [extPhiFun_bot, extPhiFun_base, extPhiFun_center, extPhiFun_top] at hxy ⊢
  all_goals try exact extendedRepElem_bot_le _
  all_goals try exact extendedRepElem_le_top _
  all_goals try (rw [extendedRepElem_le_bot_iff] at hxy; cases hxy)
  all_goals try (rw [extendedRepElem_top_le_iff] at hxy; cases hxy)
  · rw [extendedRepElem_base_le_base_iff] at hxy ⊢
    exact hxy.elim (fun h ↦ Or.inl (phiFun_mono σ h))
      fun ⟨ha, t, ht⟩ ↦ by subst ht; exact Or.inr ⟨phiFun_preserves_fg ha, ⟨σ.1 t, by simp⟩⟩
  · exact phiFun_preserves_fg ((extendedRepElem_base_le_center_iff a).mp hxy)
  · obtain ⟨t, rfl⟩ := (extendedRepElem_center_le_base_iff b).mp hxy; exact ⟨σ.1 t, by simp⟩
  · exact le_rfl

/-- Order automorphism of `ExtendedRepElem hn G` induced by `σ : G`. -/
def extPhiOrderIso (σ : G) : ExtendedRepElem hn G ≃o ExtendedRepElem hn G where
  toFun := extPhiFun σ
  invFun := extPhiFun σ⁻¹
  left_inv x := by rw [← extPhiFun_mul, inv_mul_cancel, extPhiFun_one]
  right_inv x := by rw [← extPhiFun_mul, mul_inv_cancel, extPhiFun_one]
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' := extPhiFun_mono (hn := hn) σ⁻¹ h
    change extPhiFun σ⁻¹ (extPhiFun σ x) ≤ extPhiFun σ⁻¹ (extPhiFun σ y) at h'
    rwa [← extPhiFun_mul, ← extPhiFun_mul, inv_mul_cancel, extPhiFun_one, extPhiFun_one] at h',
    fun h ↦ extPhiFun_mono σ h⟩

@[simp] theorem extPhiOrderIso_apply (σ : G) (x : ExtendedRepElem hn G) :
    extPhiOrderIso (hn := hn) σ x = extPhiFun σ x := by rfl

/-- Group homomorphism `G →* (ExtendedRepElem hn G ≃o ExtendedRepElem hn G)`. -/
def extPhiHom (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    G →* (ExtendedRepElem hn G ≃o ExtendedRepElem hn G) where
  toFun := extPhiOrderIso
  map_one' := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; exact extPhiFun_mul σ₁ σ₂ x

@[simp] theorem extPhiHom_apply (σ : G) (x : ExtendedRepElem hn G) :
    extPhiHom hn G σ x = extPhiFun σ x := by rfl

end ForwardExt

section LayerInvariance

variable {n : ℕ} {hn : 0 < n} {G : Subgroup (Equiv.Perm (Fin n))}

private theorem apply_ne_of_symm {α : Type*} [LE α] {Ψ : α ≃o α} {x y z : α}
    (h : Ψ x = y) (hy : Ψ.symm y = z) (hne : x ≠ z) : False :=
  hne (by rw [← hy, ← h, Ψ.symm_apply_apply])

theorem ext_apply_bot (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) : Ψ .bot = .bot :=
  le_antisymm ((Ψ.le_iff_le.mpr (extendedRepElem_bot_le (Ψ.symm .bot))).trans_eq
    (Ψ.apply_symm_apply _)) (extendedRepElem_bot_le _)

theorem ext_apply_top (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) : Ψ .top = .top :=
  le_antisymm (extendedRepElem_le_top _) ((Ψ.apply_symm_apply _).symm.trans_le
    (Ψ.le_iff_le.mpr (extendedRepElem_le_top (Ψ.symm .top))))

private theorem ext_isLowerCover_top_iff (x : ExtendedRepElem hn G) :
    (x < .top ∧ ¬ ∃ z : ExtendedRepElem hn G, x < z ∧ z < .top) ↔
      ∃ t : Fin n, x = .base (.dom t) := by
  rcases x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.center, by simp, by simp⟩), by rintro ⟨_, h⟩; cases h⟩
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.center, by simp, by simp⟩), by rintro ⟨_, h⟩; cases h⟩
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.center, by simp, by simp⟩), by rintro ⟨_, h⟩; cases h⟩
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.base (.dom (μ.1 j)),
      extendedRepElem_base_lt_base_of_lt (by simp), by simp⟩), by rintro ⟨_, h⟩; cases h⟩
  · refine ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ ⟨by simp, fun ⟨z, hxz, hztop⟩ ↦ ?_⟩⟩
    rcases z with _ | y | _ | _
    · exact not_extendedRepElem_lt_bot _ hxz
    · obtain rfl := base_dom_le_iff.mp hxz.le; exact hxz.ne rfl
    · exact fg_ne_dom ((extendedRepElem_base_le_center_iff (.dom t)).mp hxz.le) rfl
    · exact not_extendedRepElem_top_lt _ hztop
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.base (.dom ⟨0, hn⟩), by simp, by simp⟩),
      by rintro ⟨_, h⟩; cases h⟩
  · exact ⟨fun h ↦ False.elim (h.1.ne rfl), by rintro ⟨_, h⟩; cases h⟩

theorem ext_exists_dom_of_apply_dom (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (t : Fin n) : ∃ t' : Fin n, Ψ (.base (.dom t)) = .base (.dom t') := by
  have hcov := (ext_isLowerCover_top_iff (hn := hn) (G := G) (.base (.dom t))).mpr ⟨t, rfl⟩
  rw [← ext_isLowerCover_top_iff]
  refine ⟨by rw [← ext_apply_top Ψ, Ψ.lt_iff_lt]; exact hcov.1, fun ⟨z, hz1, hz2⟩ ↦ hcov.2
    ⟨Ψ.symm z, by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply]; exact hz1,
      by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, ext_apply_top Ψ]; exact hz2⟩⟩

private noncomputable def extRestrictPermFun (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (t : Fin n) : Fin n := (ext_exists_dom_of_apply_dom Ψ t).choose

private theorem extRestrictPermFun_spec (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (t : Fin n) : Ψ (.base (.dom t)) = .base (.dom (extRestrictPermFun Ψ t)) :=
  (ext_exists_dom_of_apply_dom Ψ t).choose_spec

/-- Restriction homomorphism `Ψ ↦ Ψ|_T` from `Aut(ExtendedRepElem hn G)` to
`Equiv.Perm (Fin n)`. -/
noncomputable def extRestrictToPermHom (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) :
    (ExtendedRepElem hn G ≃o ExtendedRepElem hn G) →* Equiv.Perm (Fin n) where
  toFun Ψ :=
    { toFun := extRestrictPermFun Ψ, invFun := extRestrictPermFun Ψ.symm
      left_inv := fun t ↦ RepElem.dom.inj (ExtendedRepElem.base.inj (by
        rw [← extRestrictPermFun_spec Ψ.symm, ← extRestrictPermFun_spec Ψ, Ψ.symm_apply_apply]))
      right_inv := fun t ↦ RepElem.dom.inj (ExtendedRepElem.base.inj (by
        rw [← extRestrictPermFun_spec Ψ, ← extRestrictPermFun_spec Ψ.symm, Ψ.apply_symm_apply])) }
  map_one' := Equiv.ext fun t ↦ RepElem.dom.inj (ExtendedRepElem.base.inj (by
    change ExtendedRepElem.base (.dom (extRestrictPermFun 1 t)) = .base (.dom t)
    rw [← extRestrictPermFun_spec]; rfl))
  map_mul' Ψ₁ Ψ₂ := Equiv.ext fun t ↦ RepElem.dom.inj (ExtendedRepElem.base.inj (by
    change ExtendedRepElem.base (.dom (extRestrictPermFun (Ψ₁ * Ψ₂) t)) =
      .base (.dom (extRestrictPermFun Ψ₁ (extRestrictPermFun Ψ₂ t)))
    rw [← extRestrictPermFun_spec Ψ₁, ← extRestrictPermFun_spec Ψ₂,
      ← extRestrictPermFun_spec (Ψ₁ * Ψ₂)]; rfl))

theorem extRestrictToPermHom_apply_dom (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (t : Fin n) : Ψ (.base (.dom t)) = .base (.dom (extRestrictToPermHom hn G Ψ t)) :=
  extRestrictPermFun_spec Ψ t

@[simp] theorem extRestrictToPermHom_extPhiHom (σ : G) :
    extRestrictToPermHom hn G (extPhiHom hn G σ) = σ.1 :=
  Equiv.ext fun t ↦ RepElem.dom.inj (ExtendedRepElem.base.inj
    ((extRestrictToPermHom_apply_dom (extPhiHom hn G σ) t).symm.trans (by simp)))

private theorem ext_minimal_above_bot_iff (x : ExtendedRepElem hn G) :
    (.bot < x ∧ ¬ ∃ z : ExtendedRepElem hn G, .bot < z ∧ z < x) ↔
      (∃ i : Fin n, x = .base (.fence (.lower i))) ∨ (∃ θ : G, x = .base (.group θ)) := by
  rcases x with _ | x | _ | _
  · simp
  · constructor
    · rintro ⟨_, hm⟩
      have hmin : IsMin x := isMin_iff_forall_not_lt.mpr fun z hz ↦
        hm ⟨.base z, by simp, extendedRepElem_base_lt_base_of_lt hz⟩
      simpa using (isMin_repElem_iff x).mp hmin
    · intro h; refine ⟨by simp, ?_⟩
      have hx : (∃ i : Fin n, x = .fence (.lower i)) ∨ (∃ θ : G, x = .group θ) :=
        h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, ExtendedRepElem.base.inj hi⟩)
          fun ⟨θ, hθ⟩ ↦ Or.inr ⟨θ, ExtendedRepElem.base.inj hθ⟩
      rintro ⟨_ | y | _ | _, hb, hz⟩
      · exact not_extendedRepElem_lt_bot _ hb
      · refine (isMin_iff_forall_not_lt.mp ((isMin_repElem_iff x).mpr hx)) y
          ((base_lt_nonDom_iff fun t ht ↦ fg_ne_dom ?_ ht).mp hz)
        exact hx.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨_, hi⟩) (fun ⟨θ, hθ⟩ ↦ Or.inr ⟨θ, hθ⟩)
      · obtain ⟨_, ht⟩ := (extendedRepElem_center_le_base_iff x).mp hz.le
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> injection ht
      · exact not_extendedRepElem_top_lt _ hz
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.base (.group 1), by simp, by simp⟩),
      by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> injection h⟩
  · exact ⟨fun h ↦ False.elim (h.2 ⟨.center, by simp, by simp⟩),
      by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> injection h⟩

private theorem ext_minimal_above_bot_apply
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) (x : ExtendedRepElem hn G) :
    (.bot < Ψ x ∧ ¬ ∃ z, .bot < z ∧ z < Ψ x) ↔ (.bot < x ∧ ¬ ∃ z, .bot < z ∧ z < x) := by
  refine ⟨fun h ↦ ⟨?_, fun ⟨z, hz1, hz2⟩ ↦ h.2 ⟨Ψ z, ?_, Ψ.lt_iff_lt.mpr hz2⟩⟩,
    fun h ↦ ⟨?_, fun ⟨z, hz1, hz2⟩ ↦ h.2 ⟨Ψ.symm z, ?_, ?_⟩⟩⟩
  · have hlt := Ψ.symm.lt_iff_lt.mpr h.1; rwa [ext_apply_bot Ψ.symm, Ψ.symm_apply_apply] at hlt
  · rw [← ext_apply_bot Ψ, Ψ.lt_iff_lt]; exact hz1
  · rw [← ext_apply_bot Ψ, Ψ.lt_iff_lt]; exact h.1
  · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, ext_apply_bot Ψ]; exact hz1
  · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply]; exact hz2

private theorem ext_not_four_chain_below_top_of_group (θ : G) :
    ¬ ∃ b c d : ExtendedRepElem hn G,
      ExtendedRepElem.base (.group θ) < b ∧ b < c ∧ c < d ∧ d < .top := by
  have hno : ∀ {t : Fin n} {z : ExtendedRepElem hn G},
      ExtendedRepElem.base (.dom t) < z → z < .top → False := fun {t z} htz hztop ↦
    ((ext_isLowerCover_top_iff (hn := hn) (G := G) (.base (.dom t))).mpr ⟨t, rfl⟩).2
      ⟨z, htz, hztop⟩
  rintro ⟨b, c, d, h1, h2, h3, h4⟩
  rcases b with _ | b' | _ | _
  · exact not_extendedRepElem_lt_bot _ h1
  · have hb1 : RepElem.group θ < b' :=
      (base_lt_nonDom_iff fun t ht ↦ by subst ht; exact hno (lt_trans h2 h3) h4).mp h1
    rcases c with _ | c' | _ | _
    · exact not_extendedRepElem_lt_bot _ h2
    · have hc1 : b' < c' :=
        (base_lt_nonDom_iff fun t ht ↦ by subst ht; exact hno h3 h4).mp h2
      have hcnfg : ¬ ((∃ a : Fence n, c' = .fence a) ∨ ∃ θ' : G, c' = .group θ') := by
        rintro (⟨a, rfl⟩ | ⟨θ', rfl⟩)
        · exact not_repElem_group_lt_fence θ a (lt_trans hb1 hc1)
        · exact not_repElem_group_lt_group θ θ' (lt_trans hb1 hc1)
      rcases d with _ | d' | _ | _
      · exact not_extendedRepElem_lt_bot _ h3
      · exact not_exists_four_chain_of_group θ
          ⟨b', c', d', hb1, hc1, (base_nonFG_lt_iff hcnfg).mp h3⟩
      · exact hcnfg ((extendedRepElem_base_le_center_iff c').mp h3.le)
      · exact not_extendedRepElem_top_lt _ h4
    · rcases (extendedRepElem_base_lt_center_iff b').mp h2 with ⟨a, rfl⟩ | ⟨θ', rfl⟩
      · exact not_repElem_group_lt_fence θ a hb1
      · exact not_repElem_group_lt_group θ θ' hb1
    · exact not_extendedRepElem_top_lt _ h3
  · rcases c with _ | y' | _ | _
    · exact not_extendedRepElem_lt_bot _ h2
    · obtain ⟨t, rfl⟩ := (extendedRepElem_center_lt_base_iff y').mp h2; exact hno h3 h4
    · exact h2.ne rfl
    · exact not_extendedRepElem_top_lt _ h3
  · exact not_extendedRepElem_top_lt _ h2

theorem ext_exists_lower_of_apply_lower (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (i : Fin n) : ∃ i' : Fin n, Ψ (.base (.fence (.lower i))) = .base (.fence (.lower i')) := by
  have hmin := (ext_minimal_above_bot_apply Ψ (.base (.fence (.lower i)))).mpr
    ((ext_minimal_above_bot_iff _).mpr (Or.inl ⟨i, rfl⟩))
  rcases (ext_minimal_above_bot_iff _).mp hmin with ⟨i', hi'⟩ | ⟨θ', hθ'⟩
  · exact ⟨i', hi'⟩
  · obtain ⟨b, c, d, h1, h2, h3⟩ :=
      exists_four_chain_of_fence_lower (G := G) (p := (trivialBlockSystem hn G).toPartitions) i
    exact False.elim (ext_not_four_chain_below_top_of_group θ' ⟨Ψ (.base b), Ψ (.base c),
      Ψ (.base d), by rw [← hθ', Ψ.lt_iff_lt]; exact extendedRepElem_base_lt_base_of_lt h1,
      Ψ.lt_iff_lt.mpr (extendedRepElem_base_lt_base_of_lt h2),
      Ψ.lt_iff_lt.mpr (extendedRepElem_base_lt_base_of_lt h3),
      by rw [← ext_apply_top Ψ, Ψ.lt_iff_lt]; simp⟩)

theorem ext_exists_group_of_apply_group (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (θ : G) : ∃ θ' : G, Ψ (.base (.group θ)) = .base (.group θ') := by
  have hmin := (ext_minimal_above_bot_apply Ψ (.base (.group θ))).mpr
    ((ext_minimal_above_bot_iff _).mpr (Or.inr ⟨θ, rfl⟩))
  rcases (ext_minimal_above_bot_iff _).mp hmin with ⟨i', hi'⟩ | ⟨θ', hθ'⟩
  · obtain ⟨b, c, d, h1, h2, h3⟩ :=
      exists_four_chain_of_fence_lower (G := G) (p := (trivialBlockSystem hn G).toPartitions) i'
    exact False.elim (ext_not_four_chain_below_top_of_group θ ⟨Ψ.symm (.base b), Ψ.symm (.base c),
      Ψ.symm (.base d),
      by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, hi']; exact extendedRepElem_base_lt_base_of_lt h1,
      by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
         exact extendedRepElem_base_lt_base_of_lt h2,
      by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
         exact extendedRepElem_base_lt_base_of_lt h3,
      by rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, ext_apply_top Ψ]; simp⟩)
  · exact ⟨θ', hθ'⟩

theorem ext_exists_upper_of_apply_upper (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (i : Fin n) : ∃ i' : Fin n, Ψ (.base (.fence (.upper i))) = .base (.fence (.upper i')) := by
  have hngp : ∀ θ : G,
      ¬ (ExtendedRepElem.base (.group θ) : ExtendedRepElem hn G) < .base (.fence (.upper i)) :=
    fun θ h ↦ not_repElem_group_le_fence θ (.upper i)
      ((base_le_nonDom_iff (fun _ h' ↦ by injection h')).mp h.le)
  rcases h : Ψ (.base (.fence (.upper i))) with _ | ((j | k) | θ | ⟨B, μ, j⟩ | t) | _ | _
  · exact False.elim (apply_ne_of_symm h (ext_apply_bot Ψ.symm) (by simp))
  · obtain ⟨j', hj'⟩ := ext_exists_lower_of_apply_lower Ψ.symm j
    exact False.elim (apply_ne_of_symm h hj' (by simp))
  · exact ⟨k, rfl⟩
  · obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ.symm θ
    exact False.elim (apply_ne_of_symm h hθ' (by simp))
  · obtain ⟨θ, hθ, hμ⟩ := mem_restrictedSet_iff.mp μ.2
    obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ.symm ⟨θ, hθ⟩
    refine False.elim (hngp θ' ?_); rw [← hθ', ← Ψ.lt_iff_lt, Ψ.apply_symm_apply, h]
    exact extendedRepElem_base_lt_base_of_lt ((repElem_group_lt_restrict_iff ⟨θ, hθ⟩ B μ j).mpr
      (funext fun x ↦ (hμ x).trans (restrictToBlock_apply B.1 θ x).symm))
  · obtain ⟨t', ht'⟩ := ext_exists_dom_of_apply_dom Ψ.symm t
    exact False.elim (apply_ne_of_symm h ht' (by simp))
  · obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ.symm 1
    refine False.elim (hngp θ' ?_); rw [← hθ', ← Ψ.lt_iff_lt, Ψ.apply_symm_apply, h]; simp
  · exact False.elim (apply_ne_of_symm h (ext_apply_top Ψ.symm) (by simp))

theorem ext_exists_fence_of_apply_fence (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (a : Fence n) : ∃ b : Fence n, Ψ (.base (.fence a)) = .base (.fence b) := by
  cases a with
  | lower i => obtain ⟨i', hi'⟩ := ext_exists_lower_of_apply_lower Ψ i; exact ⟨.lower i', hi'⟩
  | upper i => obtain ⟨i', hi'⟩ := ext_exists_upper_of_apply_upper Ψ i; exact ⟨.upper i', hi'⟩

/-- Restriction of `Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G` to `Fence n`. -/
noncomputable def extFenceRestrictOrderIso (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) :
    Fence n ≃o Fence n where
  toFun a := (ext_exists_fence_of_apply_fence Ψ a).choose
  invFun b := (ext_exists_fence_of_apply_fence Ψ.symm b).choose
  left_inv a := RepElem.fence.inj (ExtendedRepElem.base.inj (by
    rw [← (ext_exists_fence_of_apply_fence Ψ.symm _).choose_spec,
      ← (ext_exists_fence_of_apply_fence Ψ a).choose_spec, Ψ.symm_apply_apply]))
  right_inv b := RepElem.fence.inj (ExtendedRepElem.base.inj (by
    rw [← (ext_exists_fence_of_apply_fence Ψ _).choose_spec,
      ← (ext_exists_fence_of_apply_fence Ψ.symm b).choose_spec, Ψ.apply_symm_apply]))
  map_rel_iff' {a b} := by
    have hbase : ∀ x y : Fence n,
        (ExtendedRepElem.base (.fence x) : ExtendedRepElem hn G) ≤ .base (.fence y) ↔ x ≤ y :=
      fun x y ↦ (base_le_nonDom_iff (fun _ h ↦ by injection h)).trans
        (repElem_fence_le_fence_iff x y)
    change (ext_exists_fence_of_apply_fence Ψ a).choose ≤
      (ext_exists_fence_of_apply_fence Ψ b).choose ↔ a ≤ b
    rw [← hbase, ← (ext_exists_fence_of_apply_fence Ψ a).choose_spec,
      ← (ext_exists_fence_of_apply_fence Ψ b).choose_spec, Ψ.le_iff_le, hbase]

@[simp] theorem ext_apply_fence_eq (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (a : Fence n) : Ψ (.base (.fence a)) = .base (.fence a) :=
  (ext_exists_fence_of_apply_fence Ψ a).choose_spec.trans
    (congrArg (fun x ↦ ExtendedRepElem.base (.fence x))
      (fence_orderIso_apply (extFenceRestrictOrderIso Ψ) a))

private theorem ext_apply_center_or_restrict (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (x : ExtendedRepElem hn G) (hx_bot : x ≠ .bot) (hx_f : ∀ a, x ≠ .base (.fence a))
    (hx_g : ∀ θ, x ≠ .base (.group θ)) (hx_d : ∀ t, x ≠ .base (.dom t)) (hx_top : x ≠ .top) :
    Ψ x = .center ∨ ∃ B μ j, Ψ x = .base (.restrict B μ j) := by
  rcases h : Ψ x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _
  · exact False.elim (apply_ne_of_symm h (ext_apply_bot Ψ.symm) hx_bot)
  · obtain ⟨a', ha'⟩ := ext_exists_fence_of_apply_fence Ψ.symm a
    exact False.elim (apply_ne_of_symm h ha' (hx_f a'))
  · obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ.symm θ
    exact False.elim (apply_ne_of_symm h hθ' (hx_g θ'))
  · exact Or.inr ⟨B, μ, j, rfl⟩
  · obtain ⟨t', ht'⟩ := ext_exists_dom_of_apply_dom Ψ.symm t
    exact False.elim (apply_ne_of_symm h ht' (hx_d t'))
  · exact Or.inl rfl
  · exact False.elim (apply_ne_of_symm h (ext_apply_top Ψ.symm) hx_top)

theorem ext_apply_center_eq (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) : Ψ .center = .center := by
  rcases ext_apply_center_or_restrict Ψ .center
      (by simp) (by simp) (by simp) (by simp) (by simp) with hc | ⟨B, μ, j, h⟩
  · exact hc
  · exfalso; let k : Fin n := if j.1.val = 0 then ⟨1, hn2⟩ else ⟨0, hn⟩
    have hkj : k ≠ j.1 := fun heq ↦ by
      have hval := congrArg Fin.val heq; dsimp [k] at hval; split_ifs at hval with h0
      · simp [h0] at hval
      · exact h0 hval.symm
    have hlt : (ExtendedRepElem.base (.fence (.upper k)) : ExtendedRepElem hn G) <
        .base (.restrict B μ j) := by
      rw [← ext_apply_fence_eq Ψ (.upper k), ← h, Ψ.lt_iff_lt]; simp
    exact hkj ((repElem_fence_upper_le_restrict_iff k B μ j).mp
      ((base_le_nonDom_iff (fun _ h' ↦ by injection h')).mp hlt.le))

theorem ext_exists_restrict_same_block (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (B : ↥(trivialBlockSystem hn G).toPartitions.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    ∃ ν : ↥(restrictedSet G B.1), Ψ (.base (.restrict B μ j)) = .base (.restrict B ν j) := by
  rcases ext_apply_center_or_restrict Ψ (.base (.restrict B μ j))
      (by simp) (by simp) (by simp) (by simp) (by simp) with hc | ⟨B', μ', j', h⟩
  · exact False.elim (apply_ne_of_symm hc (ext_apply_center_eq hn2 Ψ.symm) (by simp))
  · have hlt : (ExtendedRepElem.base (.fence (.upper j.1)) : ExtendedRepElem hn G) <
        .base (.restrict B' μ' j') := by
      rw [← ext_apply_fence_eq Ψ (.upper j.1), ← h, Ψ.lt_iff_lt]
      exact extendedRepElem_base_lt_base_of_lt (by simp)
    have hj : j.1 = j'.1 := (repElem_fence_upper_le_restrict_iff j.1 B' μ' j').mp
      ((base_le_nonDom_iff (fun _ h' ↦ by injection h')).mp hlt.le)
    have hBeq : B' = B := Subtype.ext (Setoid.eq_of_mem_eqv_class
      (trivialBlockSystem hn G).toPartitions.2.2 B'.2 j'.2 B.2 (hj ▸ j.2))
    subst hBeq; cases Subtype.ext hj.symm; exact ⟨μ', h⟩

private theorem ext_apply_group_eval_at (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) (θ θ' : G)
    (hθ' : Ψ (.base (.group θ)) = .base (.group θ')) (k : Fin n) :
    θ'.1 k = extRestrictToPermHom hn G Ψ (θ.1 k) := by
  let B₀ : ↥(trivialBlockSystem hn G).toPartitions.1 :=
    ⟨Set.univ, mem_trivialBlockSystem_univ hn G⟩
  let μ : ↥(restrictedSet G B₀.1) := ⟨restrictToBlock B₀.1 θ.1,
    mem_restrictedSet_iff.mpr ⟨θ.1, θ.2, fun x ↦ restrictToBlock_apply B₀.1 θ.1 x⟩⟩
  obtain ⟨ν, hν⟩ := ext_exists_restrict_same_block hn2 Ψ B₀ μ ⟨k, Set.mem_univ k⟩
  have h1 : (ExtendedRepElem.base (.group θ') : ExtendedRepElem hn G) <
      .base (.restrict B₀ ν ⟨k, Set.mem_univ k⟩) := by
    rw [← hθ', ← hν, Ψ.lt_iff_lt]; exact extendedRepElem_base_lt_base_of_lt (by simp [μ])
  have hνeq : ν.1 = restrictToBlock B₀.1 θ'.1 := (repElem_group_le_restrict_iff _ _ _ _).mp
    ((base_le_nonDom_iff (fun _ h' ↦ by injection h')).mp h1.le)
  have h2 : (ExtendedRepElem.base (.restrict B₀ ν ⟨k, Set.mem_univ k⟩) : ExtendedRepElem hn G) <
      .base (.dom (extRestrictToPermHom hn G Ψ (μ.1 ⟨k, Set.mem_univ k⟩))) := by
    rw [← hν, ← extRestrictToPermHom_apply_dom Ψ (μ.1 ⟨k, Set.mem_univ k⟩), Ψ.lt_iff_lt]
    exact extendedRepElem_base_lt_base_of_lt (by simp)
  have hval : ν.1 ⟨k, Set.mem_univ k⟩ = extRestrictToPermHom hn G Ψ (μ.1 ⟨k, Set.mem_univ k⟩) :=
    (repElem_restrict_le_dom_iff _ _ _ _).mp ((base_nonFG_le_iff (by
      rintro (⟨_, h'⟩ | ⟨_, h'⟩) <;> injection h')).mp h2.le)
  have hνk : ν.1 ⟨k, Set.mem_univ k⟩ = θ'.1 k := by rw [hνeq, restrictToBlock_apply]
  have hμk : μ.1 ⟨k, Set.mem_univ k⟩ = θ.1 k := restrictToBlock_apply B₀.1 θ.1 _
  rw [← hνk, hval, hμk]

theorem ext_mem_G_of_restrict (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) : extRestrictToPermHom hn G Ψ ∈ G := by
  obtain ⟨θ₁, hθ₁⟩ := ext_exists_group_of_apply_group Ψ 1
  have heq : extRestrictToPermHom hn G Ψ = θ₁.1 := Equiv.ext fun k ↦ by
    simpa using (ext_apply_group_eval_at hn2 Ψ 1 θ₁ hθ₁ k).symm
  exact heq ▸ θ₁.2

private theorem ext_apply_group_eq (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) (θ : G) :
    Ψ (.base (.group θ)) =
      .base (.group (⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩ * θ)) := by
  obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ θ
  rw [hθ']; congr 2
  exact Subtype.ext (Equiv.ext fun k ↦ ext_apply_group_eval_at hn2 Ψ θ θ' hθ' k)

private theorem ext_apply_restrict_eq (hn2 : 2 ≤ n)
    (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (B : ↥(trivialBlockSystem hn G).toPartitions.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    Ψ (.base (.restrict B μ j)) =
      .base (.restrict B
        (phiRestrict ⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩ μ) j) := by
  let σ : G := ⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩
  obtain ⟨θ₀, hθ₀, hμ⟩ := mem_restrictedSet_iff.mp μ.2
  have hμeq : μ.1 = restrictToBlock B.1 θ₀ :=
    funext fun x ↦ (hμ x).trans (restrictToBlock_apply B.1 θ₀ x).symm
  obtain ⟨ν, hν⟩ := ext_exists_restrict_same_block hn2 Ψ B μ j
  have hlt : (ExtendedRepElem.base (.group (σ * ⟨θ₀, hθ₀⟩)) : ExtendedRepElem hn G) <
      .base (.restrict B ν j) := by
    rw [← ext_apply_group_eq hn2 Ψ ⟨θ₀, hθ₀⟩, ← hν, Ψ.lt_iff_lt]
    exact extendedRepElem_base_lt_base_of_lt (by simp [hμeq])
  have hνeq : ν.1 = restrictToBlock B.1 (σ * ⟨θ₀, hθ₀⟩).1 :=
    (repElem_group_le_restrict_iff _ _ _ _).mp
      ((base_le_nonDom_iff (fun _ h' ↦ by injection h')).mp hlt.le)
  exact hν.trans (congrArg (fun ν' ↦ ExtendedRepElem.base (.restrict B ν' j))
    (Subtype.ext (funext fun x ↦ by
      rw [hνeq, restrictToBlock_apply, phiRestrict_apply, hμ x]; rfl)))

theorem ext_eq_extPhiHom (hn2 : 2 ≤ n) (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) :
    Ψ = extPhiHom hn G ⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩ := by
  let σ : G := ⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩
  ext x; rcases x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _
  · exact (ext_apply_bot Ψ).trans (extPhiFun_bot σ).symm
  · exact (ext_apply_fence_eq Ψ a).trans (by simp)
  · exact (ext_apply_group_eq hn2 Ψ θ).trans (by simp)
  · exact (ext_apply_restrict_eq hn2 Ψ B μ j).trans (by simp)
  · exact (extRestrictToPermHom_apply_dom Ψ t).trans (by simp)
  · exact (ext_apply_center_eq hn2 Ψ).trans (extPhiFun_center σ).symm
  · exact (ext_apply_top Ψ).trans (extPhiFun_top σ).symm

end LayerInvariance

/-- For `2 ≤ n`, the automorphism group of the 3-element extension `ExtendedRepElem hn G` is
isomorphic to `G` via restriction `Ψ ↦ Ψ|_T`. -/
noncomputable def extendedRepElemAutEquiv {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    (ExtendedRepElem hn G ≃o ExtendedRepElem hn G) ≃* G where
  toFun Ψ := ⟨extRestrictToPermHom hn G Ψ, ext_mem_G_of_restrict hn2 Ψ⟩
  invFun := extPhiHom hn G
  left_inv Ψ := (ext_eq_extPhiHom hn2 Ψ).symm
  right_inv σ := Subtype.ext (extRestrictToPermHom_extPhiHom σ)
  map_mul' Ψ₁ Ψ₂ := Subtype.ext (map_mul (extRestrictToPermHom hn G) Ψ₁ Ψ₂)

@[simp] theorem extendedRepElemAutEquiv_coe {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G) :
    (extendedRepElemAutEquiv hn hn2 G Ψ : Equiv.Perm (Fin n)) =
      extRestrictToPermHom hn G Ψ := by rfl

theorem extendedRepElemAutEquiv_apply_dom {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (Ψ : ExtendedRepElem hn G ≃o ExtendedRepElem hn G)
    (t : Fin n) : Ψ (.base (.dom t)) = .base (.dom ((extendedRepElemAutEquiv hn hn2 G Ψ).1 t)) :=
  extRestrictToPermHom_apply_dom Ψ t

@[simp] theorem extendedRepElemAutEquiv_symm_apply {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (σ : G) :
    (extendedRepElemAutEquiv hn hn2 G).symm σ = extPhiHom hn G σ := by rfl

@[simp] theorem extendedRepElemAutEquiv_extPhiHom {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {G : Subgroup (Equiv.Perm (Fin n))} (σ : G) :
    extendedRepElemAutEquiv hn hn2 G (extPhiHom hn G σ) = σ :=
  Subtype.ext (extRestrictToPermHom_extPhiHom σ)

end Automorphism

section NOneCounterexample

private abbrev ExtOne := ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1)))

private def B01 :
    ↥(trivialBlockSystem (by decide : 0 < 1)
      (⊤ : Subgroup (Equiv.Perm (Fin 1)))).toPartitions.1 :=
  ⟨Set.univ, mem_trivialBlockSystem_univ (by decide : 0 < 1) ⊤⟩

private def mu01 : ↥(restrictedSet (⊤ : Subgroup (Equiv.Perm (Fin 1))) B01.1) :=
  ⟨restrictToBlock B01.1 1,
    mem_restrictedSet_iff.mpr ⟨1, Subgroup.one_mem _, fun x ↦ restrictToBlock_apply B01.1 1 x⟩⟩

private def d01 : ExtOne := .base (.restrict B01 mu01 ⟨0, Set.mem_univ _⟩)

private theorem n_one_restrict_eq
    (B : ↥(trivialBlockSystem (by decide : 0 < 1)
      (⊤ : Subgroup (Equiv.Perm (Fin 1)))).toPartitions.1)
    (μ : ↥(restrictedSet (⊤ : Subgroup (Equiv.Perm (Fin 1))) B.1)) (j : ↥B.1) :
    (ExtendedRepElem.base (.restrict B μ j) : ExtOne) = d01 := by
  rcases B with ⟨B, hB⟩
  have hB' : B = B01.1 := by
    rw [InvariantBlockSystem.coe_toPartitions, trivialBlockSystem_blocks] at hB; exact hB
  subst hB'; obtain ⟨θ, _, hμ⟩ := mem_restrictedSet_iff.mp μ.2
  have hθ : θ = 1 := Subsingleton.elim θ 1; subst hθ
  have hμeq : μ = mu01 := Subtype.ext (funext fun x ↦ by
    rw [hμ x]; simp [mu01, restrictToBlock_apply])
  subst hμeq; have hj : j = ⟨0, Set.mem_univ _⟩ := Subtype.ext (Fin.eq_zero j.1); subst hj; rfl

private def swapCenterRestrictFun : ExtOne → ExtOne
  | .center => d01 | .base (.restrict _ _ _) => .center | x => x

private theorem swapCenterRestrictFun_invol (x : ExtOne) :
    swapCenterRestrictFun (swapCenterRestrictFun x) = x := by
  rcases x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _ <;>
    first | rfl | exact (n_one_restrict_eq B μ j).symm

private theorem swapCenterRestrictFun_eq_self {x : ExtOne} (hx1 : x ≠ .center) (hx2 : x ≠ d01) :
    swapCenterRestrictFun x = x := by
  rcases x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _ <;>
    first | rfl | exact False.elim (hx1 rfl) | exact False.elim (hx2 (n_one_restrict_eq B μ j))

private theorem n_one_le_d01_iff {x : ExtOne} (hx1 : x ≠ .center) (hx2 : x ≠ d01) :
    x ≤ d01 ↔ x ≤ .center := by
  rcases x with _ | ((i | k) | θ | ⟨B, μ, j⟩ | t) | _ | _
  · simp
  · simp [d01, Fin.eq_zero i]
  · simp [d01, Fin.eq_zero k]
  · rw [Subsingleton.elim θ 1]; simp [d01, mu01]
  · exact False.elim (hx2 (n_one_restrict_eq B μ j))
  · simp [d01]
  · exact False.elim (hx1 rfl)
  · simp [d01]

private theorem n_one_d01_le_iff {y : ExtOne} (hy1 : y ≠ .center) (hy2 : y ≠ d01) :
    d01 ≤ y ↔ .center ≤ y := by
  rcases y with _ | ((i | k) | θ | ⟨B, μ, j⟩ | t) | _ | _
  · simp [d01]
  · simp [d01]
  · simp [d01]
  · simp [d01]
  · exact False.elim (hy2 (n_one_restrict_eq B μ j))
  · simp [d01, mu01, Fin.eq_zero t]
  · exact False.elim (hy1 rfl)
  · simp

private theorem swapCenterRestrictFun_mono : Monotone swapCenterRestrictFun := by
  intro x y hxy
  by_cases hx1 : x = .center <;> by_cases hx2 : x = d01 <;>
    by_cases hy1 : y = .center <;> by_cases hy2 : y = d01
  all_goals try exact False.elim (by cases hx1.symm.trans hx2)
  all_goals try exact False.elim (by cases hy1.symm.trans hy2)
  · subst hx1 hy1; exact le_rfl
  · subst hx1 hy2; obtain ⟨_, ht⟩ := (extendedRepElem_center_le_base_iff _).mp hxy; injection ht
  · subst hx1; rw [show swapCenterRestrictFun .center = d01 from rfl,
      swapCenterRestrictFun_eq_self hy1 hy2]; exact (n_one_d01_le_iff hy1 hy2).mpr hxy
  · subst hx2 hy1; rcases (extendedRepElem_base_le_center_iff _).mp hxy with ⟨_, ht⟩ | ⟨_, ht⟩ <;>
      injection ht
  · subst hx2 hy2; exact le_rfl
  · subst hx2; rw [show swapCenterRestrictFun d01 = .center from rfl,
      swapCenterRestrictFun_eq_self hy1 hy2]; exact (n_one_d01_le_iff hy1 hy2).mp hxy
  · subst hy1; rw [swapCenterRestrictFun_eq_self hx1 hx2]
    exact (n_one_le_d01_iff hx1 hx2).mpr hxy
  · subst hy2; rw [swapCenterRestrictFun_eq_self hx1 hx2]; exact (n_one_le_d01_iff hx1 hx2).mp hxy
  · rw [swapCenterRestrictFun_eq_self hx1 hx2, swapCenterRestrictFun_eq_self hy1 hy2]; exact hxy

/-- Concrete nontrivial order automorphism at `n = 1`, `G = ⊤` swapping `.center` and `d₀`. -/
def swapCenterRestrict :
    ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1))) ≃o
      ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1))) where
  toFun := swapCenterRestrictFun
  invFun := swapCenterRestrictFun
  left_inv := swapCenterRestrictFun_invol
  right_inv := swapCenterRestrictFun_invol
  map_rel_iff' {x y} := ⟨fun h ↦ by
    have h' := swapCenterRestrictFun_mono h
    change swapCenterRestrictFun (swapCenterRestrictFun x) ≤
      swapCenterRestrictFun (swapCenterRestrictFun y) at h'
    rwa [swapCenterRestrictFun_invol, swapCenterRestrictFun_invol] at h',
    fun h ↦ swapCenterRestrictFun_mono h⟩

theorem swapCenterRestrict_ne_one : swapCenterRestrict ≠ 1 := fun h ↦ by
  have hc : swapCenterRestrict .center = .center := congrArg (fun e ↦ e .center) h; cases hc

/-- Counterexample at `n = 1`: `|Aut(ExtendedRepElem (0 < 1) ⊤)| = 2`, whereas `|S₁| = 1`. -/
theorem card_aut_n_one :
    Nat.card (ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1))) ≃o
      ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1)))) = 2 := by
  have hmem : ∀ Ψ : ExtOne ≃o ExtOne, Ψ = 1 ∨ Ψ = swapCenterRestrict := by
    intro Ψ
    have hfix : ∀ x : ExtOne, x ≠ .center → x ≠ d01 → Ψ x = x := by
      intro x hx1 hx2; rcases x with _ | (a | θ | ⟨B, μ, j⟩ | t) | _ | _
      · exact ext_apply_bot Ψ
      · exact ext_apply_fence_eq Ψ a
      · obtain ⟨θ', hθ'⟩ := ext_exists_group_of_apply_group Ψ θ; rw [hθ', Subsingleton.elim θ' θ]
      · exact False.elim (hx2 (n_one_restrict_eq B μ j))
      · obtain ⟨t', ht'⟩ := ext_exists_dom_of_apply_dom Ψ t
        rw [ht', Fin.eq_zero t', Fin.eq_zero t]
      · exact False.elim (hx1 rfl)
      · exact ext_apply_top Ψ
    have hswap : ∀ y : ExtOne, y = .center ∨ y = d01 → Ψ y = .center ∨ Ψ y = d01 := by
      intro y hy; by_contra h; rw [not_or] at h
      have hyz := Ψ.injective (hfix (Ψ y) h.1 h.2)
      rcases hy with rfl | rfl <;> [exact h.1 hyz; exact h.2 hyz]
    rcases hswap .center (Or.inl rfl) with hcc | hcd
    · left; ext x; by_cases hx1 : x = .center
      · exact hx1 ▸ hcc
      · by_cases hx2 : x = d01
        · rcases hswap d01 (Or.inr rfl) with hdc | hdd
          · exact False.elim (by cases Ψ.injective (hdc.trans hcc.symm))
          · exact hx2 ▸ hdd
        · exact hfix x hx1 hx2
    · right; ext x; by_cases hx1 : x = .center
      · exact hx1 ▸ hcd
      · by_cases hx2 : x = d01
        · rcases hswap d01 (Or.inr rfl) with hdc | hdd
          · exact hx2 ▸ hdc
          · exact False.elim (by cases Ψ.injective (hdd.trans hcd.symm))
        · exact (hfix x hx1 hx2).trans (swapCenterRestrictFun_eq_self hx1 hx2).symm
  let e : (ExtOne ≃o ExtOne) ≃ Bool :=
    { toFun := fun Ψ ↦ by classical exact if Ψ = 1 then true else false
      invFun := fun b ↦ if b then 1 else swapCenterRestrict
      left_inv := fun Ψ ↦ by
        classical rcases hmem Ψ with rfl | rfl <;> simp [swapCenterRestrict_ne_one]
      right_inv := fun b ↦ by classical cases b <;> simp [swapCenterRestrict_ne_one] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- At `n = 1`, `Aut(ExtendedRepElem (0 < 1) ⊤)` is not isomorphic to `⊤ = S₁`. -/
theorem no_mulEquiv_aut_n_one :
    ¬ Nonempty ((ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1))) ≃o
      ExtendedRepElem (by decide : 0 < 1) (⊤ : Subgroup (Equiv.Perm (Fin 1)))) ≃*
      (⊤ : Subgroup (Equiv.Perm (Fin 1)))) := by
  rintro ⟨e⟩
  have h1 := Nat.card_congr e.toEquiv; rw [card_aut_n_one, Nat.card_unique] at h1; omega

end NOneCounterexample

section Witness

/-- Non-vacuity witness at `n = 3`, `G = ⊤ = S₃`: the 3-element extension has `36` elements,
is not a lattice, and has automorphism group isomorphic to `S₃`. -/
theorem witness_extendedRepElem_s3 :
    Nat.card (ExtendedRepElem (by decide : 0 < 3) (⊤ : Subgroup (Equiv.Perm (Fin 3)))) = 36 ∧
      (¬ ∃ L : Lattice (ExtendedRepElem (by decide : 0 < 3)
          (⊤ : Subgroup (Equiv.Perm (Fin 3)))),
        L.toPartialOrder = instPartialOrderExtendedRepElem) ∧
      Nonempty ((ExtendedRepElem (by decide : 0 < 3) (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃o
          ExtendedRepElem (by decide : 0 < 3) (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ≃*
        (⊤ : Subgroup (Equiv.Perm (Fin 3)))) := by
  refine ⟨?_, extendedRepElem_no_lattice (by decide : 0 < 3) ⊤,
    ⟨extendedRepElemAutEquiv (by decide : 0 < 3) (by decide : 2 ≤ 3) ⊤⟩⟩
  rw [card_extendedRepElem, s3_trivial_repres_card.2.1]

end Witness

end Papers.arxiv_2308_10394
