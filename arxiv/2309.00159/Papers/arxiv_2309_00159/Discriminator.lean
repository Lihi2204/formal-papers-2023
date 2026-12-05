module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Duentsch, Rafal Gruszczynski, Paula
   Menchon, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.CongruenceIntersection
public import Papers.arxiv_2309_00159.Defs

/-!
# Discriminator Term, Werner Simplicity, and Product Non-Closure of Betweenness Algebras

This module formalizes the second half of Section 6 (Items 6.12–6.17) of Ivo Düntsch,
Rafał Gruszczyński, and Paula Menchón, *Betweenness algebras* (`arXiv:2309.00159v1`), under
standard Lean axioms:

- Equivalence of the weak betweenness axiom `(ABTW)` with the intersecting weak mixed-algebra
  condition `cond5ForD` in the presence of `(ABT0)`, `(ABT2)`, and `(ABT3)`.
- The 8-element complex PS-algebra separating `cond5ForD` (together with `(ABT1_f)`, `(ABT1_g)`,
  `(ABT2^s)`, and `(ABT3)`) from the binary weak mixed-algebra axiom `(wMIA)`.
- Characterization of when $d(a) = f(a, a) \sqcup -g(a, a)$ is the unary discriminator on $A$,
  both unconditionally via `cond5ForD` and under `(ABT0)`, `(ABT2)`, `(ABT3)` via `(ABTW)`.
- Universal-algebraic formalization of the ternary discriminator term
  $t(x, y, z) = (d(x \triangle y) \sqcap x) \sqcup (-d(x \triangle y) \sqcap z)$ over the
  first-order algebraic language `psLanguage` of binary PS-algebras, connecting weak betweenness
  algebras and betweenness algebras to `FirstOrder.Language.IsDiscriminatorTermOn` and Werner's
  simplicity theorem (`FirstOrder.Language.IsDiscriminatorTermOn.isSimpleStructure`), and
  establishing that neither weak betweenness algebras nor betweenness algebras are closed under
  direct products.

## Main declarations

- `Papers.arxiv_2309_00159.lem_for_d`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessAlgebra.cond5ForD`,
  `Papers.arxiv_2309_00159.wMIA.cond5ForD`: equivalence of `ABTW` and `cond5ForD` under
  `ABT0`, `ABT2`, `ABT3`, and implications from `IsWeakBetweennessAlgebra` and `wMIA`.
- `Papers.arxiv_2309_00159.table1RelF`, `Papers.arxiv_2309_00159.table1RelG`,
  `Papers.arxiv_2309_00159.table1Algebra`, `Papers.arxiv_2309_00159.table1Algebra_abt1f`,
  `Papers.arxiv_2309_00159.table1Algebra_abt1g`,
  `Papers.arxiv_2309_00159.table1Algebra_abt2s`,
  `Papers.arxiv_2309_00159.table1Algebra_abt3`,
  `Papers.arxiv_2309_00159.table1Algebra_cond5ForD`,
  `Papers.arxiv_2309_00159.table1Algebra_isWeakBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.table1Algebra_not_wMIA`: the 8-element PS-algebra on `Set (Fin 3)`
  satisfying `(ABT1_f)`, `(ABT1_g)`, `(ABT2^s)`, `(ABT3)`, and `cond5ForD` while refuting `wMIA`.
- `Papers.arxiv_2309_00159.IsUnaryDiscriminator`, `Papers.arxiv_2309_00159.diagDiscTerm`,
  `Papers.arxiv_2309_00159.cond5ForD_iff_diag`,
  `Papers.arxiv_2309_00159.lem_unaryDiscriminator_iff`,
  `Papers.arxiv_2309_00159.thm_unaryDiscriminator_iff_ABTW`: unary discriminator API and
  characterizations via `cond5ForD` and `ABTW`.
- `Papers.arxiv_2309_00159.PSFuncSym`, `Papers.arxiv_2309_00159.psLanguage`,
  `Papers.arxiv_2309_00159.PSAlgebra.toStructure`,
  `Papers.arxiv_2309_00159.psDiscriminatorTerm`,
  `Papers.arxiv_2309_00159.realize_psDiscriminatorTerm`,
  `Papers.arxiv_2309_00159.isDiscriminatorTermOn_psDiscriminatorTerm_iff`: algebraic language,
  structure interpretation, and ternary discriminator term for binary PS-algebras.
- `Papers.arxiv_2309_00159.cor_wdisc`,
  `Papers.arxiv_2309_00159.IsWeakBetweennessAlgebra.isSimpleStructure`,
  `Papers.arxiv_2309_00159.not_isSimpleStructure_prod`,
  `Papers.arxiv_2309_00159.not_isWeakBetweennessAlgebra_prod`,
  `Papers.arxiv_2309_00159.prop_weak_b_not_closed_products`,
  `Papers.arxiv_2309_00159.cor_disc`,
  `Papers.arxiv_2309_00159.IsBetweennessAlgebra.isSimpleStructure`: discriminator and simplicity
  corollaries for weak betweenness and betweenness algebras, and non-closure under products.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`), Section 6:
  - Lemma 6.12 (`\label{lem:for-d}`, lines 957–973): `lem_for_d`,
    `IsWeakBetweennessAlgebra.cond5ForD`.
  - Lines 975–1005 & Table 1: `wMIA.cond5ForD`, `table1RelF`, `table1RelG`,
    `table1Algebra`, `table1Algebra_suff_one_two`, `table1Algebra_suff_two_one`,
    `table1Algebra_poss_one_two`, `table1Algebra_poss_one_zero`, `table1Algebra_poss_two_zero`,
    `table1Algebra_poss_singleton_self`, `table1Algebra_abt1f`, `table1Algebra_abt1g`,
    `table1Algebra_abt2s`, `table1Algebra_abt0`, `table1Algebra_abt2`, `table1Algebra_abt3`,
    `table1Algebra_cond5ForD`, `table1Algebra_isWeakBetweennessAlgebra`,
    `table1Algebra_not_wMIA`.
  - Lines 1010–1046 & Lemma 6.13: `IsUnaryDiscriminator`, `diagDiscTerm`, `cond5ForD_iff_diag`,
    `lem_unaryDiscriminator_iff`.
  - Theorem 6.14 (lines 1048–1055): `thm_unaryDiscriminator_iff_ABTW`.
  - Corollary 6.15 (`\label{cor:wdisc}`, lines 1057–1061): `cor_wdisc`,
    `IsWeakBetweennessAlgebra.isSimpleStructure`.
  - Proposition 6.16 (lines 1063–1065): `not_isSimpleStructure_prod`,
    `not_isWeakBetweennessAlgebra_prod`, `prop_weak_b_not_closed_products`.
  - Corollary 6.17 (`\label{cor:disc}`, lines 1070–1072): `cor_disc`,
    `IsBetweennessAlgebra.isSimpleStructure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_00159

/-! ### Boolean algebra helpers -/

private lemma le_of_inf_compl_eq_bot_disc {A : Type*} [BooleanAlgebra A] {x y : A}
    (h : x ⊓ yᶜ = ⊥) : x ≤ y := by
  calc
    x = x ⊓ (y ⊔ yᶜ) := by simp
    _ = (x ⊓ y) ⊔ (x ⊓ yᶜ) := inf_sup_left x y yᶜ
    _ = x ⊓ y := by rw [h, sup_bot_eq]
    _ ≤ y := inf_le_right

private lemma le_iff_sup_compl_eq_top {A : Type*} [BooleanAlgebra A] {x y : A} :
    x ≤ y ↔ y ⊔ xᶜ = ⊤ := by
  refine ⟨fun h ↦ top_unique ?_, fun h ↦ ?_⟩
  · calc
      ⊤ = x ⊔ xᶜ := sup_compl_eq_top.symm
      _ ≤ y ⊔ xᶜ := sup_le_sup_right h xᶜ
  · calc
      x = x ⊓ ⊤ := (inf_top_eq x).symm
      _ = x ⊓ (y ⊔ xᶜ) := by rw [h]
      _ = (x ⊓ y) ⊔ (x ⊓ xᶜ) := inf_sup_left x y xᶜ
      _ = x ⊓ y := by simp
      _ ≤ y := inf_le_right

private lemma symmDiff_eq_bot_iff {A : Type*} [BooleanAlgebra A] {x y : A} :
    (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) = ⊥ ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  obtain ⟨h1, h2⟩ := sup_eq_bot_iff.mp h
  have hxy : x ≤ y := le_of_inf_compl_eq_bot_disc h1
  have hyx : y ≤ x := le_of_inf_compl_eq_bot_disc (by rwa [inf_comm] at h2)
  exact le_antisymm hxy hyx

/-! ### Equivalence of `(ABTW)` and `cond5ForD` -/

private lemma cond5ForD_of_abt0_of_abtw {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h0 : ABT0 𝔄) (hw : ABTW 𝔄) : cond5ForD 𝔄 := by
  rw [cond5ForD_iff]
  intro a b hab
  have hinf_le : a ⊓ b ≤ 𝔄.poss a b := (abt0_iff_inf_le_poss 𝔄).mp h0 a b
  have hsuff_diag : 𝔄.suff (a ⊓ b) (a ⊓ b) ≤ a ⊓ b := abtw_iff.mp hw (a ⊓ b) hab
  have hsuff_anti : 𝔄.suff a b ≤ 𝔄.suff (a ⊓ b) (a ⊓ b) := 𝔄.suff_anti inf_le_left inf_le_right
  exact hsuff_anti.trans (hsuff_diag.trans hinf_le)

/-- Every weak betweenness algebra satisfies the intersecting weak mixed-algebra condition
`cond5ForD` (`∀ a b, a ⊓ b ≠ ⊥ → g(a, b) ≤ f(a, b)`). -/
theorem IsWeakBetweennessAlgebra.cond5ForD {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsWeakBetweennessAlgebra 𝔄) : cond5ForD 𝔄 := by
  rw [isWeakBetweennessAlgebra_iff] at h
  exact cond5ForD_of_abt0_of_abtw h.1 h.2.2.2.2

/-- In any PS-algebra satisfying `(ABT0)`, `(ABT2)`, and `(ABT3)`, the weak betweenness axiom
`(ABTW)` holds if and only if `cond5ForD` holds. -/
theorem lem_for_d {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h0 : ABT0 𝔄) (h2 : ABT2 𝔄) (h3 : ABT3 𝔄) :
    ABTW 𝔄 ↔ cond5ForD 𝔄 := by
  refine ⟨cond5ForD_of_abt0_of_abtw h0, fun h5 ↦ abtw_iff.mpr fun a ha ↦ ?_⟩
  have h3a : 𝔄.poss a (aᶜ ⊓ 𝔄.suff a a) ≤ aᶜ := by
    have h' := abt3_iff.mp h3 a aᶜ
    rwa [compl_compl, inf_comm] at h'
  have hbot_in : a ⊓ 𝔄.poss a (aᶜ ⊓ 𝔄.suff a a) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left a h3a).trans inf_compl_eq_bot.le)
  have hbot_prod : (aᶜ ⊓ 𝔄.suff a a) ⊓ 𝔄.poss a a = ⊥ := le_bot_iff.mp <| by
    calc
      (aᶜ ⊓ 𝔄.suff a a) ⊓ 𝔄.poss a a ≤ 𝔄.poss (a ⊓ 𝔄.poss a (aᶜ ⊓ 𝔄.suff a a)) a :=
        abt2_iff.mp h2 a (aᶜ ⊓ 𝔄.suff a a) a
      _ = 𝔄.poss ⊥ a := by rw [hbot_in]
      _ = ⊥ := 𝔄.poss_bot_left a
  have hgf : 𝔄.suff a a ≤ 𝔄.poss a a :=
    cond5ForD_iff.mp h5 a a (by simpa using ha)
  refine le_of_inf_compl_eq_bot_disc (le_bot_iff.mp ?_)
  calc
    𝔄.suff a a ⊓ aᶜ = aᶜ ⊓ 𝔄.suff a a := inf_comm _ _
    _ ≤ (aᶜ ⊓ 𝔄.suff a a) ⊓ 𝔄.poss a a := le_inf le_rfl (inf_le_right.trans hgf)
    _ = ⊥ := hbot_prod

/-- The binary weak mixed-algebra condition `wMIA` implies `cond5ForD` in every PS-algebra. -/
theorem wMIA.cond5ForD {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h : wMIA 𝔄) :
    cond5ForD 𝔄 := by
  rw [wMIA_iff] at h
  rw [cond5ForD_iff]
  intro a b hab
  have ha : a ≠ ⊥ := fun ha0 ↦ hab (by simp [ha0])
  have hb : b ≠ ⊥ := fun hb0 ↦ hab (by simp [hb0])
  exact h a b ha hb

/-! ### Separation of `cond5ForD` from `wMIA`: the 8-element PS-algebra on `Set (Fin 3)` -/

/-- Possibility accessibility relation on `Fin 3` (with atoms `a = {0}`, `b = {1}`, `c = {2}`)
underlying the 8-element separation PS-algebra: `x = y ∨ u = x ∨ u = y`. -/
def table1RelF (x u y : Fin 3) : Prop := x = y ∨ u = x ∨ u = y

lemma table1RelF_def (x u y : Fin 3) :
    table1RelF x u y = (x = y ∨ u = x ∨ u = y) := Eq.refl _

@[simp, grind =] theorem table1RelF_iff {x u y : Fin 3} :
    table1RelF x u y ↔ x = y ∨ u = x ∨ u = y := Iff.rfl

/-- Sufficiency accessibility relation on `Fin 3` underlying the 8-element separation PS-algebra:
`(x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1)`. -/
def table1RelG (x u y : Fin 3) : Prop :=
  (x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1)

lemma table1RelG_def (x u y : Fin 3) :
    table1RelG x u y = ((x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1)) := Eq.refl _

@[simp, grind =] theorem table1RelG_iff {x u y : Fin 3} :
    table1RelG x u y ↔ (x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1) := Iff.rfl

/-- The 8-element binary PS-algebra on `Set (Fin 3)` (with atoms `a = {0}`, `b = {1}`, `c = {2}`)
generated as `twoRelComplexPS table1RelF table1RelG`, satisfying `(ABT1_f)`, `(ABT1_g)`,
`(ABT2^s)`, `(ABT3)`, and `cond5ForD`, while failing `wMIA`. -/
def table1Algebra : PSAlgebra (Set (Fin 3)) :=
  twoRelComplexPS table1RelF table1RelG

lemma table1Algebra_def :
    table1Algebra = twoRelComplexPS table1RelF table1RelG := Eq.refl _

@[simp, grind =] theorem table1Algebra_poss :
    table1Algebra.poss = possBetw table1RelF :=
  twoRelComplexPS_poss table1RelF table1RelG

@[simp, grind =] theorem table1Algebra_suff :
    table1Algebra.suff = suffBetw table1RelG :=
  twoRelComplexPS_suff table1RelF table1RelG

/-- In `table1Algebra`, `g({1}, {2}) = {0}` (`g(b, c) = a`). -/
theorem table1Algebra_suff_one_two : table1Algebra.suff {1} {2} = {0} := by
  ext u; simp only [table1Algebra_suff, mem_suffBetw_iff, Set.mem_singleton_iff, table1RelG_iff,
    forall_eq]; decide +revert

/-- In `table1Algebra`, `g({2}, {1}) = {0}` (`g(c, b) = a`). -/
theorem table1Algebra_suff_two_one : table1Algebra.suff {2} {1} = {0} := by
  ext u; simp only [table1Algebra_suff, mem_suffBetw_iff, Set.mem_singleton_iff, table1RelG_iff,
    forall_eq]; decide +revert

/-- In `table1Algebra`, `f({1}, {2}) = {1, 2}` (`f(b, c) = bc`). -/
theorem table1Algebra_poss_one_two : table1Algebra.poss {1} {2} = {1, 2} := by
  ext u; simp only [table1Algebra_poss, mem_possBetw_iff, Set.mem_singleton_iff, table1RelF_iff,
    exists_eq_left, Set.mem_insert_iff]; decide +revert

/-- In `table1Algebra`, `f({1}, {0}) = {0, 1}` (`f(b, a) = ab`). -/
theorem table1Algebra_poss_one_zero : table1Algebra.poss {1} {0} = {0, 1} := by
  ext u; simp only [table1Algebra_poss, mem_possBetw_iff, Set.mem_singleton_iff, table1RelF_iff,
    exists_eq_left, Set.mem_insert_iff]; decide +revert

/-- In `table1Algebra`, `f({2}, {0}) = {0, 2}` (`f(c, a) = ac`). -/
theorem table1Algebra_poss_two_zero : table1Algebra.poss {2} {0} = {0, 2} := by
  ext u; simp only [table1Algebra_poss, mem_possBetw_iff, Set.mem_singleton_iff, table1RelF_iff,
    exists_eq_left, Set.mem_insert_iff]; decide +revert

/-- In `table1Algebra`, `f({u}, {u}) = univ` for every atom `{u}` of `Set (Fin 3)`. -/
theorem table1Algebra_poss_singleton_self (u : Fin 3) :
    table1Algebra.poss {u} {u} = Set.univ := by ext v; simp

/-- `table1Algebra` satisfies possibility symmetry `(ABT1_f)`. -/
theorem table1Algebra_abt1f : ABT1f table1Algebra := by
  rw [abt1f_iff]
  intro X Y u hu
  simp only [table1Algebra_poss, mem_possBetw_iff, table1RelF_iff] at hu ⊢
  obtain ⟨x, hx, y, hy, rfl | rfl | rfl⟩ := hu
  · exact ⟨x, hy, x, hx, Or.inl rfl⟩
  · exact ⟨y, hy, u, hx, Or.inr (Or.inr rfl)⟩
  · exact ⟨u, hy, x, hx, Or.inr (Or.inl rfl)⟩

/-- `table1Algebra` satisfies sufficiency symmetry `(ABT1_g)`. -/
theorem table1Algebra_abt1g : ABT1g table1Algebra := by
  rw [abt1g_iff]
  intro X Y u hu
  simp only [table1Algebra_suff, mem_suffBetw_iff, table1RelG_iff] at hu ⊢
  intro y hy x hx
  rcases hu x hx y hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- `table1Algebra` satisfies the strong left-reflexivity axiom `(ABT2^s)`. -/
theorem table1Algebra_abt2s : ABT2s table1Algebra := by
  rw [abt2s_iff]
  intro X Y hY u hu
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY
  simp only [table1Algebra_poss, mem_possBetw_iff, table1RelF_iff]
  exact ⟨u, hu, y, hy, Or.inr (Or.inl rfl)⟩

/-- `table1Algebra` satisfies `(ABT0)`. -/
theorem table1Algebra_abt0 : ABT0 table1Algebra :=
  ABT2s_imp_ABT0 table1Algebra_abt2s

/-- `table1Algebra` satisfies `(ABT2)`. -/
theorem table1Algebra_abt2 : ABT2 table1Algebra :=
  ABT2s_imp_ABT2 table1Algebra_abt2s

private lemma not_table1RelG_diag (z u : Fin 3) : ¬ table1RelG z u z := by
  rw [table1RelG_iff]
  rintro (⟨rfl, _, h⟩ | ⟨rfl, _, h⟩) <;> exact absurd h (by decide)

/-- `table1Algebra` satisfies algebraic antisymmetry `(ABT3)`. -/
theorem table1Algebra_abt3 : ABT3 table1Algebra := by
  rw [abt3_iff]
  intro X Y u hu
  by_cases hYc : Yᶜ = ∅
  · have hY : Y = Set.univ := compl_eq_bot.mp hYc
    rw [hY]
    exact Set.mem_univ u
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hYc
    simp only [table1Algebra_poss, table1Algebra_suff, mem_possBetw_iff,
      Set.mem_inter_iff, mem_suffBetw_iff] at hu
    obtain ⟨x, hx, v, ⟨hv_suff, hvY⟩, hrel⟩ := hu
    have hxvz := table1RelG_iff.mp (hv_suff x hx z hz)
    rcases table1RelF_iff.mp hrel with rfl | rfl | rfl
    · rcases hxvz with ⟨h1, h0, _⟩ | ⟨h2, h0, _⟩
      · exact absurd (h1.symm.trans h0) (by decide)
      · exact absurd (h2.symm.trans h0) (by decide)
    · by_contra huY
      exact not_table1RelG_diag u v (hv_suff u hx u huY)
    · exact hvY

/-- `table1Algebra` satisfies the intersecting weak mixed-algebra condition `cond5ForD`. -/
theorem table1Algebra_cond5ForD : cond5ForD table1Algebra := by
  rw [cond5ForD_iff]
  intro X Y hXY u hu
  obtain ⟨z, hzX, hzY⟩ := Set.nonempty_iff_ne_empty.mpr hXY
  simp only [table1Algebra_suff, mem_suffBetw_iff] at hu
  exact (not_table1RelG_diag z u (hu z hzX z hzY)).elim

/-- `table1Algebra` is a weak betweenness algebra. -/
theorem table1Algebra_isWeakBetweennessAlgebra : IsWeakBetweennessAlgebra table1Algebra := by
  rw [isWeakBetweennessAlgebra_iff]
  exact ⟨table1Algebra_abt0, table1Algebra_abt1f, table1Algebra_abt1g, table1Algebra_abt2,
    (lem_for_d table1Algebra_abt0 table1Algebra_abt2 table1Algebra_abt3).mpr
      table1Algebra_cond5ForD⟩

/-- `table1Algebra` refutes `wMIA` since `g({1}, {2}) = {0}` is not contained in
`f({1}, {2}) = {1, 2}`. -/
theorem table1Algebra_not_wMIA : ¬ wMIA table1Algebra := by
  rw [wMIA_iff]
  intro hw
  have hsub : table1Algebra.suff {1} {2} ≤ table1Algebra.poss {1} {2} :=
    hw {1} {2} (Set.singleton_ne_empty 1) (Set.singleton_ne_empty 2)
  rw [table1Algebra_suff_one_two, table1Algebra_poss_one_two] at hsub
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub (Set.mem_singleton 0)
  simp at h0

/-! ### Unary discriminator and diagonal discriminator characterizations -/

/-- Predicate asserting that `d : A → A` is the unary discriminator on a Boolean algebra `A`,
sending `⊥` to `⊥` and every nonzero element to `⊤`. -/
def IsUnaryDiscriminator {A : Type*} [BooleanAlgebra A] (d : A → A) : Prop :=
  d ⊥ = ⊥ ∧ ∀ a : A, a ≠ ⊥ → d a = ⊤

lemma isUnaryDiscriminator_def {A : Type*} [BooleanAlgebra A] (d : A → A) :
    IsUnaryDiscriminator d = (d ⊥ = ⊥ ∧ ∀ a : A, a ≠ ⊥ → d a = ⊤) := Eq.refl _

@[simp, grind =] theorem isUnaryDiscriminator_iff {A : Type*} [BooleanAlgebra A] {d : A → A} :
    IsUnaryDiscriminator d ↔ d ⊥ = ⊥ ∧ ∀ a : A, a ≠ ⊥ → d a = ⊤ := Iff.rfl

/-- Diagonal unary discriminator candidate $d(a) = f(a, a) \sqcup -g(a, a)$ of a binary
PS-algebra `𝔄`. -/
def diagDiscTerm {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) (a : A) : A :=
  𝔄.poss a a ⊔ (𝔄.suff a a)ᶜ

lemma diagDiscTerm_def {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    diagDiscTerm 𝔄 = fun a ↦ 𝔄.poss a a ⊔ (𝔄.suff a a)ᶜ := Eq.refl _

@[simp, grind =] theorem diagDiscTerm_apply {A : Type*} [BooleanAlgebra A]
    (𝔄 : PSAlgebra A) (a : A) :
    diagDiscTerm 𝔄 a = 𝔄.poss a a ⊔ (𝔄.suff a a)ᶜ := Eq.refl _

/-- In every binary PS-algebra `𝔄`, `diagDiscTerm 𝔄 ⊥ = ⊥`. -/
theorem diagDiscTerm_bot {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    diagDiscTerm 𝔄 ⊥ = ⊥ := by
  simp

/-- By antitonicity of `suff` and monotonicity of `poss`, `cond5ForD 𝔄` is equivalent to the
diagonal condition `∀ a, a ≠ ⊥ → 𝔄.suff a a ≤ 𝔄.poss a a`. -/
theorem cond5ForD_iff_diag {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    cond5ForD 𝔄 ↔ ∀ a : A, a ≠ ⊥ → 𝔄.suff a a ≤ 𝔄.poss a a := by
  rw [cond5ForD_iff]
  refine ⟨fun h a ha ↦ h a a (by simpa using ha), fun h a b hab ↦ ?_⟩
  exact (𝔄.suff_anti inf_le_left inf_le_right).trans
    ((h (a ⊓ b) hab).trans (𝔄.poss_mono inf_le_left inf_le_right))

/-- For any binary PS-algebra `𝔄`, `diagDiscTerm 𝔄` is the unary discriminator on `A` if and only
if `𝔄` satisfies `cond5ForD`. -/
theorem lem_unaryDiscriminator_iff {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A) :
    IsUnaryDiscriminator (diagDiscTerm 𝔄) ↔ cond5ForD 𝔄 := by
  rw [isUnaryDiscriminator_iff, cond5ForD_iff]
  refine ⟨fun ⟨_, hd⟩ a b hab ↦ ?_, fun h5 ↦ ⟨diagDiscTerm_bot 𝔄, fun a ha ↦ ?_⟩⟩
  · have htop : 𝔄.poss (a ⊓ b) (a ⊓ b) ⊔ (𝔄.suff (a ⊓ b) (a ⊓ b))ᶜ = ⊤ := hd (a ⊓ b) hab
    have hdiag : 𝔄.suff (a ⊓ b) (a ⊓ b) ≤ 𝔄.poss (a ⊓ b) (a ⊓ b) :=
      le_iff_sup_compl_eq_top.mpr htop
    exact (𝔄.suff_anti inf_le_left inf_le_right).trans
      (hdiag.trans (𝔄.poss_mono inf_le_left inf_le_right))
  · rw [diagDiscTerm_apply]
    exact le_iff_sup_compl_eq_top.mp (h5 a a (by simpa using ha))

/-- In any binary PS-algebra `𝔄` satisfying `(ABT0)`, `(ABT2)`, and `(ABT3)`, `diagDiscTerm 𝔄`
is the unary discriminator on `A` if and only if `𝔄` satisfies `(ABTW)`. -/
theorem thm_unaryDiscriminator_iff_ABTW {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h0 : ABT0 𝔄) (h2 : ABT2 𝔄) (h3 : ABT3 𝔄) :
    IsUnaryDiscriminator (diagDiscTerm 𝔄) ↔ ABTW 𝔄 :=
  (lem_unaryDiscriminator_iff 𝔄).trans (lem_for_d h0 h2 h3).symm

/-! ### Universal-algebraic discriminator term, Werner simplicity, and products -/

/-- Function symbols of the algebraic signature of binary PS-algebras: Boolean constants `⊥, ⊤`,
complement `ᶜ`, binary join `⊔` and meet `⊓`, and the binary operators `poss` and `suff`. -/
inductive PSFuncSym : ℕ → Type
  /-- Nullary bottom constant symbol `⊥`. -/
  | bot : PSFuncSym 0
  /-- Nullary top constant symbol `⊤`. -/
  | top : PSFuncSym 0
  /-- Unary Boolean complement symbol `ᶜ`. -/
  | compl : PSFuncSym 1
  /-- Binary Boolean join symbol `⊔`. -/
  | sup : PSFuncSym 2
  /-- Binary Boolean meet symbol `⊓`. -/
  | inf : PSFuncSym 2
  /-- Binary possibility operator symbol `f`. -/
  | poss : PSFuncSym 2
  /-- Binary sufficiency operator symbol `g`. -/
  | suff : PSFuncSym 2
  deriving DecidableEq

/-- First-order algebraic language of binary PS-algebras (with empty relation symbols). -/
@[expose] def psLanguage : FirstOrder.Language.{0, 0} where
  Functions := PSFuncSym
  Relations _ := Empty

lemma psLanguage_def :
    psLanguage = { Functions := PSFuncSym, Relations := fun _ ↦ Empty } := Eq.refl _

/-- `psLanguage` is an algebraic language (it has empty relation symbols at every arity). -/
instance instIsAlgebraicPSLanguage : psLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `psLanguage`-structure associated with a binary PS-algebra `𝔄 : PSAlgebra A`. -/
@[instance_reducible] def PSAlgebra.toStructure {A : Type*} [BooleanAlgebra A]
    (𝔄 : PSAlgebra A) : psLanguage.Structure A where
  funMap {n} sym args := match n, sym with
    | 0, .bot => ⊥
    | 0, .top => ⊤
    | 1, .compl => (args 0)ᶜ
    | 2, .sup => args 0 ⊔ args 1
    | 2, .inf => args 0 ⊓ args 1
    | 2, .poss => 𝔄.poss (args 0) (args 1)
    | 2, .suff => 𝔄.suff (args 0) (args 1)
  RelMap {_} r _ := r.elim

private def psCompl {α : Type*} (t : psLanguage.Term α) : psLanguage.Term α :=
  .func PSFuncSym.compl ![t]

private def psSup {α : Type*} (t₁ t₂ : psLanguage.Term α) : psLanguage.Term α :=
  .func PSFuncSym.sup ![t₁, t₂]

private def psInf {α : Type*} (t₁ t₂ : psLanguage.Term α) : psLanguage.Term α :=
  .func PSFuncSym.inf ![t₁, t₂]

private def psPoss {α : Type*} (t₁ t₂ : psLanguage.Term α) : psLanguage.Term α :=
  .func PSFuncSym.poss ![t₁, t₂]

private def psSuff {α : Type*} (t₁ t₂ : psLanguage.Term α) : psLanguage.Term α :=
  .func PSFuncSym.suff ![t₁, t₂]

private def psSymmDiff {α : Type*} (t₁ t₂ : psLanguage.Term α) : psLanguage.Term α :=
  psSup (psInf t₁ (psCompl t₂)) (psInf (psCompl t₁) t₂)

private def psDiagDisc {α : Type*} (t : psLanguage.Term α) : psLanguage.Term α :=
  psSup (psPoss t t) (psCompl (psSuff t t))

/-- Explicit ternary discriminator term
$t(x, y, z) = (d(x \triangle y) \sqcap x) \sqcup (-d(x \triangle y) \sqcap z)$ in `psLanguage`,
where $x \triangle y = (x \sqcap -y) \sqcup (-x \sqcap y)$ and
$d(u) = f(u, u) \sqcup -g(u, u)$. -/
def psDiscriminatorTerm : psLanguage.Term (Fin 3) :=
  psSup
    (psInf (psDiagDisc (psSymmDiff (.var 0) (.var 1))) (.var 0))
    (psInf (psCompl (psDiagDisc (psSymmDiff (.var 0) (.var 1)))) (.var 2))

/-- Evaluation of `psDiscriminatorTerm` in `𝔄.toStructure` at `![x, y, z]`. -/
@[simp] theorem realize_psDiscriminatorTerm {A : Type*} [BooleanAlgebra A] (𝔄 : PSAlgebra A)
    (x y z : A) :
    @FirstOrder.Language.Term.realize psLanguage A 𝔄.toStructure (Fin 3) ![x, y, z]
        psDiscriminatorTerm =
      (diagDiscTerm 𝔄 ((x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)) ⊓ x) ⊔
        ((diagDiscTerm 𝔄 ((x ⊓ yᶜ) ⊔ (xᶜ ⊓ y)))ᶜ ⊓ z) :=
  Eq.trans rfl rfl

/-- `psDiscriminatorTerm` realizes the ternary discriminator on `𝔄.toStructure` if and only if
`diagDiscTerm 𝔄` is the unary discriminator on `A`. -/
theorem isDiscriminatorTermOn_psDiscriminatorTerm_iff {A : Type*} [BooleanAlgebra A]
    (𝔄 : PSAlgebra A) :
    @FirstOrder.Language.IsDiscriminatorTermOn psLanguage A 𝔄.toStructure psDiscriminatorTerm ↔
      IsUnaryDiscriminator (diagDiscTerm 𝔄) := by
  let _ : psLanguage.Structure A := 𝔄.toStructure
  rw [FirstOrder.Language.isDiscriminatorTermOn_iff, isUnaryDiscriminator_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ⟨diagDiscTerm_bot 𝔄, fun a ha ↦ ?_⟩,
    fun ⟨hbot, htop⟩ ↦ ⟨fun x z ↦ ?_, fun x y z hxy ↦ ?_⟩⟩
  · have h1 : diagDiscTerm 𝔄 a ⊓ a = a := by
      simpa [realize_psDiscriminatorTerm] using hne a ⊥ ⊥ ha
    have hac_ne : aᶜ ≠ ⊤ := fun htop_c ↦ ha (compl_eq_top.mp htop_c)
    have h2 : diagDiscTerm 𝔄 a ⊓ aᶜ = aᶜ := by
      simpa [realize_psDiscriminatorTerm] using hne aᶜ ⊤ ⊥ hac_ne
    exact top_unique
      (sup_compl_eq_top (x := a) ▸ sup_le (inf_eq_right.mp h1) (inf_eq_right.mp h2))
  · have hsd : (x ⊓ xᶜ) ⊔ (xᶜ ⊓ x) = ⊥ := by simp
    rw [realize_psDiscriminatorTerm, hsd, hbot]; simp
  · have hsd_ne : (x ⊓ yᶜ) ⊔ (xᶜ ⊓ y) ≠ ⊥ := symmDiff_eq_bot_iff.not.mpr hxy
    rw [realize_psDiscriminatorTerm, htop _ hsd_ne]; simp

/-- Every weak betweenness algebra is a discriminator algebra: `diagDiscTerm 𝔄` is the unary
discriminator on `A` and `psDiscriminatorTerm` is a ternary discriminator term on
`𝔄.toStructure`. -/
theorem cor_wdisc {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsWeakBetweennessAlgebra 𝔄) :
    IsUnaryDiscriminator (diagDiscTerm 𝔄) ∧
      @FirstOrder.Language.IsDiscriminatorTermOn psLanguage A 𝔄.toStructure
        psDiscriminatorTerm := by
  have hd : IsUnaryDiscriminator (diagDiscTerm 𝔄) :=
    (lem_unaryDiscriminator_iff 𝔄).mpr h.cond5ForD
  exact ⟨hd, (isDiscriminatorTermOn_psDiscriminatorTerm_iff 𝔄).mpr hd⟩

/-- By Werner's theorem for discriminator algebras, every nontrivial weak betweenness algebra is
a simple `psLanguage`-structure. -/
theorem IsWeakBetweennessAlgebra.isSimpleStructure {A : Type*} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h : IsWeakBetweennessAlgebra 𝔄) :
    @FirstOrder.Language.IsSimpleStructure psLanguage A 𝔄.toStructure := by
  let _ : psLanguage.Structure A := 𝔄.toStructure
  exact (cor_wdisc h).2.isSimpleStructure

/-- First-projection congruence on the direct product `(𝔄.prod 𝔅).toStructure` of two binary
PS-algebras. -/
private def fstProjCongruence {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) :
    @FirstOrder.Language.Congruence psLanguage (A × B) (𝔄.prod 𝔅).toStructure := by
  let _ : psLanguage.Structure (A × B) := (𝔄.prod 𝔅).toStructure
  exact
    { toSetoid := ⟨fun p q ↦ p.1 = q.1, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
      fun_equiv' := fun {n} sym {xs ys} hxy ↦ match n, sym with
        | 0, .bot => rfl
        | 0, .top => rfl
        | 1, .compl => congrArg compl (hxy 0)
        | 2, .sup => congrArg₂ (· ⊔ ·) (hxy 0) (hxy 1)
        | 2, .inf => congrArg₂ (· ⊓ ·) (hxy 0) (hxy 1)
        | 2, .poss => by
          change ((𝔄.prod 𝔅).poss (xs 0) (xs 1)).1 = ((𝔄.prod 𝔅).poss (ys 0) (ys 1)).1
          rw [PSAlgebra.prod_poss_apply, PSAlgebra.prod_poss_apply]
          exact congrArg₂ 𝔄.poss (hxy 0) (hxy 1)
        | 2, .suff => by
          change ((𝔄.prod 𝔅).suff (xs 0) (xs 1)).1 = ((𝔄.prod 𝔅).suff (ys 0) (ys 1)).1
          rw [PSAlgebra.prod_suff_apply, PSAlgebra.prod_suff_apply]
          exact congrArg₂ 𝔄.suff (hxy 0) (hxy 1) }

/-- The direct product `𝔄.prod 𝔅` of any two nontrivial binary PS-algebras is not a simple
`psLanguage`-structure, as witnessed by the first-projection congruence. -/
theorem not_isSimpleStructure_prod {A B : Type*} [BooleanAlgebra A] [Nontrivial A]
    [BooleanAlgebra B] [Nontrivial B] (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) :
    ¬ @FirstOrder.Language.IsSimpleStructure psLanguage (A × B) (𝔄.prod 𝔅).toStructure := by
  let _ : psLanguage.Structure (A × B) := (𝔄.prod 𝔅).toStructure
  intro hS
  let θ : psLanguage.Congruence (A × B) := fstProjCongruence 𝔄 𝔅
  rcases hS.eq_bot_or_eq_top θ with hbot | htop
  · have hrel : θ (⊥, ⊥) (⊥, ⊤) := rfl
    rw [hbot, FirstOrder.Language.Congruence.bot_rel] at hrel
    exact bot_ne_top (congrArg Prod.snd hrel)
  · have hrel : (⊤ : psLanguage.Congruence (A × B)) (⊥, ⊥) (⊤, ⊥) :=
      FirstOrder.Language.Congruence.top_rel _ _
    rw [← htop] at hrel
    exact bot_ne_top (hrel : (⊥ : A) = ⊤)

/-- The direct product `𝔄.prod 𝔅` of any two nontrivial binary PS-algebras is never a weak
betweenness algebra. -/
theorem not_isWeakBetweennessAlgebra_prod {A B : Type*} [BooleanAlgebra A] [Nontrivial A]
    [BooleanAlgebra B] [Nontrivial B] (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) :
    ¬ IsWeakBetweennessAlgebra (𝔄.prod 𝔅) :=
  fun h ↦ not_isSimpleStructure_prod 𝔄 𝔅 h.isSimpleStructure

/-- The class of weak betweenness algebras is not closed under direct products. -/
theorem prop_weak_b_not_closed_products :
    ∃ (A B : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A)
      (_ : BooleanAlgebra B) (_ : Nontrivial B) (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B),
      IsWeakBetweennessAlgebra 𝔄 ∧ IsWeakBetweennessAlgebra 𝔅 ∧
        ¬ IsWeakBetweennessAlgebra (𝔄.prod 𝔅) := by
  have hnt : Nontrivial (Set (Fin 3)) := ⟨⟨∅, {0}, (Set.singleton_ne_empty 0).symm⟩⟩
  exact ⟨Set (Fin 3), Set (Fin 3), inferInstance, hnt, inferInstance, hnt,
    table1Algebra, table1Algebra, table1Algebra_isWeakBetweennessAlgebra,
    table1Algebra_isWeakBetweennessAlgebra,
    not_isWeakBetweennessAlgebra_prod table1Algebra table1Algebra⟩

/-- Every betweenness algebra is a discriminator algebra: `diagDiscTerm 𝔄` is the unary
discriminator on `A` and `psDiscriminatorTerm` is a ternary discriminator term on
`𝔄.toStructure`. -/
theorem cor_disc {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h : IsBetweennessAlgebra 𝔄) :
    IsUnaryDiscriminator (diagDiscTerm 𝔄) ∧
      @FirstOrder.Language.IsDiscriminatorTermOn psLanguage A 𝔄.toStructure
        psDiscriminatorTerm :=
  cor_wdisc (prop_b_algebra_is_weak_b h)

/-- Every nontrivial betweenness algebra is a simple `psLanguage`-structure. -/
theorem IsBetweennessAlgebra.isSimpleStructure {A : Type*} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h : IsBetweennessAlgebra 𝔄) :
    @FirstOrder.Language.IsSimpleStructure psLanguage A 𝔄.toStructure :=
  (prop_b_algebra_is_weak_b h).isSimpleStructure

/-- The direct product `𝔄.prod 𝔅` of any two nontrivial binary PS-algebras is never a betweenness
algebra. -/
theorem not_isBetweennessAlgebra_prod {A B : Type*} [BooleanAlgebra A] [Nontrivial A]
    [BooleanAlgebra B] [Nontrivial B] (𝔄 : PSAlgebra A) (𝔅 : PSAlgebra B) :
    ¬ IsBetweennessAlgebra (𝔄.prod 𝔅) :=
  fun h ↦ not_isWeakBetweennessAlgebra_prod 𝔄 𝔅 (prop_b_algebra_is_weak_b h)

end Papers.arxiv_2309_00159
