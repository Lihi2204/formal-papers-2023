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

public import Papers.arxiv_2309_00159.Representation
public import Papers.arxiv_2309_00159.SufficiencyAtoms

/-!
# Representable Betweenness Algebras, Non-Representability, and Mixed Algebras

This module formalizes Section 8 (`\label{sec:BetAlg-BetComplAlg}`, lines 1258–1376, excluding
the ordered-frame examples on $(\mathbb{N}, \le)$, $(\mathbb{Z}, \le)$, and $(\mathbb{Q}, \le)$)
of Ivo Düntsch, Rafał Gruszczyński, and Paula Menchón, *Betweenness algebras*
(`arXiv:2309.00159v1`), investigating the relationship between abstract betweenness algebras
($\mathsf{A_{btw}}$), representable betweenness algebras ($\mathsf{C_{btw}}$), full complex
betweenness algebras, and binary mixed algebras (MIAs) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.isFullComplexBetweennessAlgebra_fullComplexPS`,
  `Papers.arxiv_2309_00159.isRepresentableBetweennessAlgebra_subalgebra`,
  `Papers.arxiv_2309_00159.canonQ_fullComplexPS_principalPoint_iff`,
  `Papers.arxiv_2309_00159.canonS_fullComplexPS_principalPoint_iff`,
  `Papers.arxiv_2309_00159.principalPoint_embeds_into_canonQ_and_canonS`: class inclusions
  for $\mathsf{C_{btw}} \subseteq \mathsf{A_{btw}}$ and principal-ultrafilter embedding of any
  ternary frame into both canonical relations of its full complex PS-algebra.
- `Papers.arxiv_2309_00159.ex82Algebra0`, `Papers.arxiv_2309_00159.ex82Algebra1`,
  `Papers.arxiv_2309_00159.ex82Algebra0EquivUnit`,
  `Papers.arxiv_2309_00159.ex82Algebra0_hom_surjective`,
  `Papers.arxiv_2309_00159.ex82Algebra0_not_proper_subalgebra`,
  `Papers.arxiv_2309_00159.ex_QnotS`,
  `Papers.arxiv_2309_00159.ex82Algebra1_not_isFullComplexBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.exists_psEquiv_ex82Algebra_of_card_eq_two`: classification and
  canonical-frame / subalgebra / representability properties of the two-element betweenness
  algebras $\mathfrak{A}_0$ and $\mathfrak{A}_1$.
- `Papers.arxiv_2309_00159.botTopPSSubalgebra`, `Papers.arxiv_2309_00159.thm_CmNotSubalg`,
  `Papers.arxiv_2309_00159.ex82Algebra1_isRepresentableBetweennessAlgebra`: every betweenness
  algebra with `4 ≤ #A` contains an isomorphic copy of $\mathfrak{A}_1$ as its `{⊥, ⊤}`
  PS-subalgebra, whence $\mathfrak{A}_1$ is representable while full b-complex algebras are not
  closed under subalgebras.
- `Papers.arxiv_2309_00159.ex84RelF`, `Papers.arxiv_2309_00159.ex84RelG`,
  `Papers.arxiv_2309_00159.ex84Algebra`,
  `Papers.arxiv_2309_00159.ex84Algebra_isStrongBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.ex84Algebra_isBetweennessAlgebra`,
  `Papers.arxiv_2309_00159.ex84Algebra_not_injective_psHom`,
  `Papers.arxiv_2309_00159.ex_non_b_representable`,
  `Papers.arxiv_2309_00159.exists_betweennessAlgebra_not_representable`: eight-element
  betweenness algebra on `Set (Fin 3)` that cannot be embedded into the full complex algebra of
  any betweenness frame, establishing $\mathsf{C_{btw}} \subsetneq \mathsf{A_{btw}}$.
- `Papers.arxiv_2309_00159.lem_Q_eq_S_princ`,
  `Papers.arxiv_2309_00159.isBinaryMIA_fullComplexPS_of_finite`: coincidence of canonical
  possibility and sufficiency relations on principal ultrafilters of $2^U$ and the binary MIA
  property of finite full complex PS-algebras.
- `Papers.arxiv_2309_00159.no_infinite_fullComplex_isBinaryMIA`,
  `Papers.arxiv_2309_00159.no_infinite_subalgebra_fullComplex_isBinaryMIA`,
  `Papers.arxiv_2309_00159.th_no_infinite_b_MIAS`: non-existence of infinite full complex
  betweenness MIAs, infinite complex-subalgebra MIAs, and arbitrary infinite betweenness MIAs.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`), Section 8
  (`\label{sec:BetAlg-BetComplAlg}`, lines 1258–1376):
  - Definition 8.1 & frame embedding (lines 1261–1268, 1306):
    `IsRepresentableBetweennessAlgebra.isBetweennessAlgebra`,
    `IsFullComplexBetweennessAlgebra.isBetweennessAlgebra`,
    `isFullComplexBetweennessAlgebra_fullComplexPS`,
    `isRepresentableBetweennessAlgebra_subalgebra`,
    `canonQ_fullComplexPS_principalPoint_iff`,
    `canonS_fullComplexPS_principalPoint_iff`,
    `principalPoint_embeds_into_canonQ_and_canonS`.
  - Example 8.2 (`\label{ex:QnotS}`, lines 1271–1297): `two_elem_betweenness_ops`,
    `ex82Algebra0`, `ex82Algebra0_isStrongBetweennessAlgebra`, `ex82Algebra0EquivUnit`,
    `ex82Algebra0_isFullComplexBetweennessAlgebra`, `ex82Algebra0_isBinaryMIA`,
    `ex82Algebra0_hom_surjective`, `ex82Algebra0_not_proper_subalgebra`,
    `ex82Algebra1`, `ex82Algebra1_isStrongBetweennessAlgebra`, `ex_QnotS`,
    `ex82Algebra1_not_psEquiv_fullComplexPS`,
    `ex82Algebra1_not_isFullComplexBetweennessAlgebra`,
    `ex82Algebra1_isRepresentableBetweennessAlgebra`,
    `exists_psEquiv_ex82Algebra_of_card_eq_two`.
  - Theorem 8.3 (`\label{thm:CmNotSubalg}`, lines 1299–1304): `botTopPSSubalgebra`,
    `thm_CmNotSubalg`.
  - Example 8.4 (`\label{ex:non-b-representable}`, lines 1308–1328): `ex84RelF`, `ex84RelG`,
    `ex84Algebra`, `ex84Algebra_poss_atoms`, `ex84Algebra_suff_atoms`,
    `ex84Algebra_isStrongBetweennessAlgebra`, `ex84Algebra_isBetweennessAlgebra`,
    `ex84Algebra_not_injective_psHom`, `ex_non_b_representable`,
    `exists_betweennessAlgebra_not_representable`.
  - Binary MIA characterization & Proposition 8.5 (`\label{lem:Q=Sprinc}`, lines 1330–1344):
    `isBinaryMIA_iff_forall`, `lem_Q_eq_S_princ`, `canonQ_iff_canonS_of_principalPoint`,
    `isBinaryMIA_fullComplexPS_of_finite`,
    `IsFullComplexBetweennessAlgebra.isBinaryMIA_of_finite`,
    `exists_finite_representable_not_isBinaryMIA`.
  - Theorem 8.7 (`\label{th:no-infinite-b-MIAS}`, lines 1356–1376):
    `no_infinite_fullComplex_isBinaryMIA`, `no_infinite_subalgebra_fullComplex_isBinaryMIA`,
    `th_no_infinite_b_MIAS`, `finite_of_isBetweennessAlgebra_of_isBinaryMIA`.
-/

public section

namespace Papers.arxiv_2309_00159

open Cardinal

universe u v

/-! ### Internal cardinal and two-relation complex lifting helpers -/

private lemma one_lt_two_card : (1 : Cardinal.{u}) < 2 := by simp

private lemma two_le_card_of_nontrivial (A : Type u) [BooleanAlgebra A] [Nontrivial A] :
    2 ≤ #A := by
  let emb : ULift.{u} Bool → A := fun b ↦ cond b.down ⊤ ⊥
  have hinj : Function.Injective emb := by
    rintro ⟨b₁⟩ ⟨b₂⟩ h
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (bot_ne_top h)
    · exact False.elim (bot_ne_top h.symm)
    · rfl
  have hmk : #(ULift.{u} Bool) = 2 := by simp
  exact hmk ▸ Cardinal.mk_le_of_injective hinj

private lemma abt1f_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h1 : BT1 Q) :
    ABT1f (twoRelComplexPS Q S) := by
  rw [abt1f_iff]
  intro X Y u hu
  rw [twoRelComplexPS_poss, mem_possBetw_iff] at hu ⊢
  obtain ⟨u₁, hu₁, u₂, hu₂, hQ⟩ := hu
  exact ⟨u₂, hu₂, u₁, hu₁, bt1_iff.mp h1 u₁ u u₂ hQ⟩

private lemma abt1g_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h1 : BT1 S) :
    ABT1g (twoRelComplexPS Q S) := by
  rw [abt1g_iff]
  intro X Y u hu
  rw [twoRelComplexPS_suff, mem_suffBetw_iff] at hu ⊢
  exact fun u₁ hu₁ u₂ hu₂ ↦ bt1_iff.mp h1 u₂ u u₁ (hu u₂ hu₂ u₁ hu₁)

private lemma abt2s_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop} (h2s : BT2s Q) :
    ABT2s (twoRelComplexPS Q S) := by
  rw [abt2s_iff]
  intro X Y hY u₁ hu₁
  obtain ⟨u, huY⟩ := Set.nonempty_iff_ne_empty.mpr hY
  rw [twoRelComplexPS_poss, mem_possBetw_iff]
  exact ⟨u₁, hu₁, u, huY, bt2s_iff.mp h2s u₁ u⟩

private lemma abt3_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop}
    (h3 : ∀ u₁ u₂ u₃ : W, Q u₁ u₂ u₃ → S u₁ u₃ u₂ → u₂ = u₃) :
    ABT3 (twoRelComplexPS Q S) := by
  rw [abt3_iff]
  intro X Y u hu
  rw [twoRelComplexPS_poss, twoRelComplexPS_suff, mem_possBetw_iff] at hu
  obtain ⟨u₁, hu₁X, u₂, ⟨hu₂S, hu₂Y⟩, hQ⟩ := hu
  by_contra huY
  exact huY (h3 u₁ u u₂ hQ (mem_suffBetw_iff.mp hu₂S u₁ hu₁X u huY) ▸ hu₂Y)

private lemma wMIA_twoRelComplexPS {W : Type*} {Q S : W → W → W → Prop}
    (hle : ∀ u₁ u₂ u₃ : W, S u₁ u₂ u₃ → Q u₁ u₂ u₃) :
    wMIA (twoRelComplexPS Q S) := by
  rw [wMIA_iff]
  intro X Y hX hY u₂ hu₂
  obtain ⟨u₁, hu₁⟩ := Set.nonempty_iff_ne_empty.mpr hX
  obtain ⟨u₃, hu₃⟩ := Set.nonempty_iff_ne_empty.mpr hY
  rw [twoRelComplexPS_suff, mem_suffBetw_iff] at hu₂
  rw [twoRelComplexPS_poss, mem_possBetw_iff]
  exact ⟨u₁, hu₁, u₃, hu₃, hle u₁ u₂ u₃ (hu₂ u₁ hu₁ u₃ hu₃)⟩

/-! ### Representability classes and principal-ultrafilter frame embedding -/

/-- Every representable betweenness algebra is a betweenness algebra ($\mathsf{C_{btw}} \subseteq
\mathsf{A_{btw}}$). -/
theorem IsRepresentableBetweennessAlgebra.isBetweennessAlgebra {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h : IsRepresentableBetweennessAlgebra 𝔄) : IsBetweennessAlgebra 𝔄 :=
  (isRepresentableBetweennessAlgebra_iff.mp h).1

/-- Every full complex betweenness algebra is a betweenness algebra. -/
theorem IsFullComplexBetweennessAlgebra.isBetweennessAlgebra {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h : IsFullComplexBetweennessAlgebra 𝔄) : IsBetweennessAlgebra 𝔄 :=
  (isFullComplexBetweennessAlgebra_iff.mp h).1

/-- For any nonempty betweenness frame `(U, B)`, `fullComplexPS B` is a full complex betweenness
algebra. -/
theorem isFullComplexBetweennessAlgebra_fullComplexPS {U : Type u} [Nonempty U]
    {B : U → U → U → Prop} (hB : IsBetweennessRel B) :
    IsFullComplexBetweennessAlgebra (fullComplexPS B) :=
  isFullComplexBetweennessAlgebra_iff.mpr
    ⟨th_full_complex_is_BTA hB, U, inferInstance, B, hB, ⟨PSEquiv.refl (fullComplexPS B)⟩⟩

/-- Every PS-subalgebra of `fullComplexPS B` for a nonempty betweenness frame `(U, B)` is a
representable betweenness algebra. -/
theorem isRepresentableBetweennessAlgebra_subalgebra {U : Type u} [Nonempty U]
    {B : U → U → U → Prop} (hB : IsBetweennessRel B) (S : PSSubalgebra (fullComplexPS B)) :
    IsRepresentableBetweennessAlgebra S.toPSAlgebra :=
  isRepresentableBetweennessAlgebra_iff.mpr
    ⟨S.isBetweennessAlgebra (th_full_complex_is_BTA hB), U, inferInstance, B, hB,
      S, ⟨PSEquiv.refl S.toPSAlgebra⟩⟩

/-- `IsRepresentableBetweennessAlgebra` is invariant under PS-algebra isomorphism within the same
universe. -/
theorem PSEquiv.isRepresentableBetweennessAlgebra_iff {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    IsRepresentableBetweennessAlgebra 𝔄 ↔ IsRepresentableBetweennessAlgebra 𝔅 := by
  rw [Papers.arxiv_2309_00159.isRepresentableBetweennessAlgebra_iff,
    Papers.arxiv_2309_00159.isRepresentableBetweennessAlgebra_iff, e.isBetweennessAlgebra_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun U ↦ exists_congr fun _ ↦ exists_congr fun R ↦ and_congr_right fun _ ↦
      exists_congr fun S ↦ ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- `IsFullComplexBetweennessAlgebra` is invariant under PS-algebra isomorphism within the same
universe. -/
theorem PSEquiv.isFullComplexBetweennessAlgebra_iff {A B : Type u} [BooleanAlgebra A]
    [BooleanAlgebra B] {𝔄 : PSAlgebra A} {𝔅 : PSAlgebra B} (e : PSEquiv 𝔄 𝔅) :
    IsFullComplexBetweennessAlgebra 𝔄 ↔ IsFullComplexBetweennessAlgebra 𝔅 := by
  rw [Papers.arxiv_2309_00159.isFullComplexBetweennessAlgebra_iff,
    Papers.arxiv_2309_00159.isFullComplexBetweennessAlgebra_iff, e.isBetweennessAlgebra_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun U ↦ exists_congr fun _ ↦ exists_congr fun R ↦ and_congr_right fun _ ↦
      ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- For any ternary relation `B : U → U → U → Prop` and points `x, y, z : U`, the canonical
possibility relation of `fullComplexPS B` holds on the principal ultrafilters of `x, y, z` if and
only if `B x y z` holds. -/
theorem canonQ_fullComplexPS_principalPoint_iff {U : Type*}
    (B : U → U → U → Prop) (x y z : U) :
    canonQ (fullComplexPS B) (StoneSpectrum.principalPoint x)
      (StoneSpectrum.principalPoint y) (StoneSpectrum.principalPoint z) ↔ B x y z := by
  rw [canonQ_iff]
  refine ⟨fun h ↦ ?_, fun hB X hX Z hZ ↦ ?_⟩
  · have hy := h {x} (StoneSpectrum.mem_principalPoint_iff.mpr (Set.mem_singleton x))
      {z} (StoneSpectrum.mem_principalPoint_iff.mpr (Set.mem_singleton z))
    rw [StoneSpectrum.mem_principalPoint_iff, fullComplexPS_poss, mem_possBetw_iff] at hy
    obtain ⟨x', hx', z', hz', hB⟩ := hy
    rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hz'] at hB
  · rw [StoneSpectrum.mem_principalPoint_iff] at hX hZ
    rw [StoneSpectrum.mem_principalPoint_iff, fullComplexPS_poss, mem_possBetw_iff]
    exact ⟨x, hX, z, hZ, hB⟩

/-- For any ternary relation `B : U → U → U → Prop` and points `x, y, z : U`, the canonical
sufficiency relation of `fullComplexPS B` holds on the principal ultrafilters of `x, y, z` if and
only if `B x y z` holds. -/
theorem canonS_fullComplexPS_principalPoint_iff {U : Type*}
    (B : U → U → U → Prop) (x y z : U) :
    canonS (fullComplexPS B) (StoneSpectrum.principalPoint x)
      (StoneSpectrum.principalPoint y) (StoneSpectrum.principalPoint z) ↔ B x y z := by
  rw [canonS_iff]
  refine ⟨fun ⟨X, hX, Z, hZ, hy⟩ ↦ ?_, fun hB ↦ ?_⟩
  · rw [StoneSpectrum.mem_principalPoint_iff] at hX hZ
    rw [StoneSpectrum.mem_principalPoint_iff, fullComplexPS_suff] at hy
    exact mem_suffBetw_iff.mp hy x hX z hZ
  · refine ⟨{x}, StoneSpectrum.mem_principalPoint_iff.mpr (Set.mem_singleton x),
      {z}, StoneSpectrum.mem_principalPoint_iff.mpr (Set.mem_singleton z), ?_⟩
    rw [StoneSpectrum.mem_principalPoint_iff, fullComplexPS_suff, mem_suffBetw_iff]
    intro x' hx' z' hz'
    rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hz']

/-- The principal-ultrafilter map `StoneSpectrum.principalPoint : U → StoneSpectrum (Set U)` is
injective and embeds any ternary relation `B` isomorphically onto its induced restriction inside
both `canonQ (fullComplexPS B)` and `canonS (fullComplexPS B)`. -/
theorem principalPoint_embeds_into_canonQ_and_canonS {U : Type*} (B : U → U → U → Prop) :
    Function.Injective (StoneSpectrum.principalPoint (W := U)) ∧
      (∀ x y z : U,
        canonQ (fullComplexPS B) (StoneSpectrum.principalPoint x)
          (StoneSpectrum.principalPoint y) (StoneSpectrum.principalPoint z) ↔ B x y z) ∧
      (∀ x y z : U,
        canonS (fullComplexPS B) (StoneSpectrum.principalPoint x)
          (StoneSpectrum.principalPoint y) (StoneSpectrum.principalPoint z) ↔ B x y z) :=
  ⟨StoneSpectrum.principalPoint_injective U,
    canonQ_fullComplexPS_principalPoint_iff B,
    canonS_fullComplexPS_principalPoint_iff B⟩

/-! ### Two-element betweenness algebras $\mathfrak{A}_0$ and $\mathfrak{A}_1$ -/

/-- In any PS-algebra satisfying `ABT0`, `poss ⊤ ⊤ = ⊤`. -/
theorem ABT0.poss_top_top {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} (h0 : ABT0 𝔄) :
    𝔄.poss ⊤ ⊤ = ⊤ :=
  top_unique (abt0_iff.mp h0 ⊤)

/-- In any betweenness algebra, `poss ⊤ ⊤ = ⊤`. -/
theorem IsBetweennessAlgebra.poss_top_top {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) : 𝔄.poss ⊤ ⊤ = ⊤ :=
  (isBetweennessAlgebra_iff.mp h𝔄).1.poss_top_top

/-- In any betweenness algebra on a two-element Boolean algebra (`#A = 2`), normality and
co-normality fix `poss` and `suff` whenever an argument is `⊥`, `ABT0` gives `poss ⊤ ⊤ = ⊤`,
and `suff ⊤ ⊤` is either `⊤` or `⊥`. -/
theorem two_elem_betweenness_ops {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : #A = 2) :
    (∀ a : A, 𝔄.poss ⊥ a = ⊥ ∧ 𝔄.poss a ⊥ = ⊥ ∧ 𝔄.suff ⊥ a = ⊤ ∧ 𝔄.suff a ⊥ = ⊤) ∧
      𝔄.poss ⊤ ⊤ = ⊤ ∧ (𝔄.suff ⊤ ⊤ = ⊤ ∨ 𝔄.suff ⊤ ⊤ = ⊥) := by
  have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (hcard ▸ one_lt_two_card)
  refine ⟨fun a ↦ ⟨𝔄.poss_bot_left a, 𝔄.poss_bot_right a, 𝔄.suff_bot_left a,
      𝔄.suff_bot_right a⟩, h𝔄.poss_top_top, ?_⟩
  exact (card_eq_two_iff_forall_eq_bot_or_top.mp hcard (𝔄.suff ⊤ ⊤)).symm

private lemma isBinaryPossibilityOp_boolAnd :
    IsBinaryPossibilityOp (fun x y : Bool ↦ x && y) := by
  rw [isBinaryPossibilityOp_iff]
  refine ⟨fun y ↦ rfl, fun x ↦ Bool.and_false x, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · cases x₁ <;> cases x₂ <;> cases y <;> rfl
  · cases x <;> cases y₁ <;> cases y₂ <;> rfl

/-- The two-element betweenness algebra $\mathfrak{A}_0$ on `Bool` with `poss x y = (x && y)` and
`suff x y = true` (`g(1, 1) = 1`). -/
def ex82Algebra0 : PSAlgebra Bool where
  poss x y := x && y
  suff _ _ := true
  isPoss := isBinaryPossibilityOp_boolAnd
  isSuff := by
    rw [isBinarySufficiencyOp_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma ex82Algebra0_poss_def : ex82Algebra0.poss = fun x y : Bool ↦ x && y := Eq.refl _

lemma ex82Algebra0_suff_def : ex82Algebra0.suff = fun _ _ : Bool ↦ true := Eq.refl _

@[simp, grind =] theorem ex82Algebra0_poss_apply (x y : Bool) :
    ex82Algebra0.poss x y = (x && y) := Eq.refl _

@[simp, grind =] theorem ex82Algebra0_suff_apply (x y : Bool) :
    ex82Algebra0.suff x y = true := Eq.refl _

/-- `ex82Algebra0` is a strong betweenness algebra. -/
theorem ex82Algebra0_isStrongBetweennessAlgebra : IsStrongBetweennessAlgebra ex82Algebra0 := by
  rw [isStrongBetweennessAlgebra_iff, abt1f_iff, abt1g_iff, abt2s_iff, abt3_iff, wMIA_iff]
  refine ⟨fun x y ↦ ?_, fun _ _ ↦ le_rfl, fun a b hb ↦ ?_, fun x y ↦ ?_, fun x y hx hy ↦ ?_⟩
  · cases x <;> cases y <;> decide
  · cases a <;> cases b <;> simp_all
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> simp_all

/-- `ex82Algebra0` is a betweenness algebra. -/
theorem ex82Algebra0_isBetweennessAlgebra : IsBetweennessAlgebra ex82Algebra0 :=
  prop_strong_b_algebra_is_b_algebra ex82Algebra0_isStrongBetweennessAlgebra

/-- PS-algebra homomorphism from `ex82Algebra0` to `fullComplexPS (fun _ _ _ : Unit ↦ True)`
sending `false` to `∅` and `true` to `Set.univ`. -/
def ex82Algebra0HomUnit :
    PSHom ex82Algebra0 (fullComplexPS (fun _ _ _ : Unit ↦ True)) where
  toFun b := cond b Set.univ ∅
  map_sup' x y := by cases x <;> cases y <;> simp
  map_inf' x y := by cases x <;> cases y <;> simp
  map_top' := rfl
  map_bot' := rfl
  map_poss' x y := by
    cases x <;> cases y <;> (ext u; simp)
  map_suff' x y := by
    cases x <;> cases y <;> (ext u; simp)

@[simp, grind =] theorem ex82Algebra0HomUnit_apply (b : Bool) :
    ex82Algebra0HomUnit b = cond b Set.univ ∅ := Eq.refl _

/-- `ex82Algebra0HomUnit` is bijective. -/
theorem ex82Algebra0HomUnit_bijective : Function.Bijective ex82Algebra0HomUnit := by
  refine ⟨fun b₁ b₂ h ↦ ?_, fun X ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (Set.empty_ne_univ h)
    · exact False.elim (Set.empty_ne_univ h.symm)
    · rfl
  · rcases card_eq_two_iff_forall_eq_bot_or_top.mp erratum2_unitComplex_properties.2.1 X with
      rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- Explicit PS-algebra isomorphism between `ex82Algebra0` and the smallest full complex
betweenness algebra `fullComplexPS (fun _ _ _ : Unit ↦ True)`. -/
noncomputable def ex82Algebra0EquivUnit :
    PSEquiv ex82Algebra0 (fullComplexPS (fun _ _ _ : Unit ↦ True)) :=
  PSEquiv.ofBijective ex82Algebra0HomUnit ex82Algebra0HomUnit_bijective

lemma ex82Algebra0EquivUnit_def :
    ex82Algebra0EquivUnit =
      PSEquiv.ofBijective ex82Algebra0HomUnit ex82Algebra0HomUnit_bijective := Eq.refl _

@[simp, grind =] theorem ex82Algebra0EquivUnit_apply (b : Bool) :
    ex82Algebra0EquivUnit b = cond b Set.univ ∅ := by
  rw [ex82Algebra0EquivUnit_def, PSEquiv.ofBijective_apply, ex82Algebra0HomUnit_apply]

/-- `ex82Algebra0` is a full complex betweenness algebra. -/
theorem ex82Algebra0_isFullComplexBetweennessAlgebra :
    IsFullComplexBetweennessAlgebra ex82Algebra0 :=
  isFullComplexBetweennessAlgebra_iff.mpr
    ⟨ex82Algebra0_isBetweennessAlgebra, Unit, inferInstance, fun _ _ _ ↦ True,
      erratum2_unitRel_isStrongBetweennessRel.isBetweennessRel, ⟨ex82Algebra0EquivUnit⟩⟩

private lemma isAtom_bool_true : IsAtom (true : Bool) := by
  refine ⟨by decide, fun b hb ↦ ?_⟩
  cases b
  · rfl
  · exact False.elim (lt_irrefl true hb)

/-- The unique ultrafilter `{true}` of `Bool`. -/
def boolUltrafilter : StoneSpectrum Bool :=
  StoneSpectrum.ofAtom true isAtom_bool_true

@[simp, grind =] theorem mem_boolUltrafilter_iff {b : Bool} :
    b ∈ boolUltrafilter ↔ b = true := by
  change b ∈ StoneSpectrum.ofAtom true isAtom_bool_true ↔ b = true
  rw [StoneSpectrum.mem_ofAtom_iff]
  cases b <;> decide

/-- Every ultrafilter on `Bool` equals `boolUltrafilter`. -/
theorem eq_boolUltrafilter (U : StoneSpectrum Bool) : U = boolUltrafilter := by
  refine SetLike.ext fun b ↦ ?_
  rw [mem_boolUltrafilter_iff]
  cases b
  · exact ⟨fun h ↦ False.elim (U.bot_notMem h), fun h ↦ False.elim (Bool.false_ne_true h)⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ U.top_mem⟩

/-- Both canonical relations of `ex82Algebra0` hold universally on `StoneSpectrum Bool`. -/
theorem canonQ_and_canonS_ex82Algebra0 (U₁ U₂ U₃ : StoneSpectrum Bool) :
    canonQ ex82Algebra0 U₁ U₂ U₃ ∧ canonS ex82Algebra0 U₁ U₂ U₃ := by
  rw [eq_boolUltrafilter U₁, eq_boolUltrafilter U₂, eq_boolUltrafilter U₃]
  refine ⟨canonQ_iff.mpr fun x hx z hz ↦ ?_,
    canonS_iff.mpr ⟨true, mem_boolUltrafilter_iff.mpr rfl,
      true, mem_boolUltrafilter_iff.mpr rfl, mem_boolUltrafilter_iff.mpr rfl⟩⟩
  rw [mem_boolUltrafilter_iff] at hx hz ⊢
  rw [hx, hz]
  rfl

/-- `ex82Algebra0` is a binary mixed algebra (`canonQ ex82Algebra0 = canonS ex82Algebra0`). -/
theorem ex82Algebra0_isBinaryMIA : IsBinaryMIA ex82Algebra0 := by
  rw [isBinaryMIA_iff]
  ext U₁ U₂ U₃
  obtain ⟨hQ, hS⟩ := canonQ_and_canonS_ex82Algebra0 U₁ U₂ U₃
  exact ⟨fun _ ↦ hS, fun _ ↦ hQ⟩

/-- Every PS-algebra homomorphism from `ex82Algebra0` into a nontrivial betweenness algebra `𝔄`
is surjective and forces `#A = 2`. -/
theorem ex82Algebra0_hom_surjective {A : Type u} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) (φ : PSHom ex82Algebra0 𝔄) :
    Function.Surjective φ := by
  have htop_bool : (⊤ : Bool) = true := rfl
  have hsuff_top : 𝔄.suff ⊤ ⊤ = ⊤ := by
    calc
      𝔄.suff ⊤ ⊤ = 𝔄.suff (φ ⊤) (φ ⊤) := by rw [φ.map_top]
      _ = φ (ex82Algebra0.suff ⊤ ⊤) := (φ.map_suff ⊤ ⊤).symm
      _ = φ ⊤ := by rw [htop_bool, ex82Algebra0_suff_apply]
      _ = ⊤ := φ.map_top
  have hatom_top : IsAtom (⊤ : A) := by
    have hinf_ne : (⊤ : A) ⊓ ⊤ ≠ ⊥ := by simp [top_ne_bot]
    have h := (h𝔄.suff_eq_inf_and_isAtom (hsuff_top.symm ▸ top_ne_bot) hinf_ne).2
    rwa [top_inf_eq] at h
  have hcard : #A = 2 := isAtom_top_iff_card_eq_two.mp hatom_top
  intro x
  rcases card_eq_two_iff_forall_eq_bot_or_top.mp hcard x with rfl | rfl
  · exact ⟨⊥, φ.map_bot⟩
  · exact ⟨⊤, φ.map_top⟩

/-- `ex82Algebra0` is never a proper PS-subalgebra of any nontrivial betweenness algebra `𝔄`: if
`S : PSSubalgebra 𝔄` has `S.toPSAlgebra` isomorphic to `ex82Algebra0`, then `(S : Set A) =
Set.univ` and `#A = 2`. -/
theorem ex82Algebra0_not_proper_subalgebra {A : Type u} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) (S : PSSubalgebra 𝔄)
    (he : Nonempty (PSEquiv ex82Algebra0 S.toPSAlgebra)) :
    (S : Set A) = Set.univ ∧ #A = 2 := by
  obtain ⟨e⟩ := he
  have hsurj := ex82Algebra0_hom_surjective h𝔄 (S.subtypeHom.comp e.toPSHom)
  have huniv : (S : Set A) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨b, hb⟩ := hsurj x
      rw [PSHom.comp_apply, PSSubalgebra.subtypeHom_apply, PSEquiv.toPSHom_apply] at hb
      exact hb ▸ (e b).2
  refine ⟨huniv, card_eq_two_iff_forall_eq_bot_or_top.mpr fun x ↦ ?_⟩
  obtain ⟨b, hb⟩ := hsurj x
  cases b
  · exact Or.inl (hb.symm.trans (S.subtypeHom.comp e.toPSHom).map_bot)
  · exact Or.inr (hb.symm.trans (S.subtypeHom.comp e.toPSHom).map_top)

/-- The two-element betweenness algebra $\mathfrak{A}_1$ on `Bool` with `poss x y = (x && y)` and
`suff x y = !(x && y)` (`g(1, 1) = 0`). -/
def ex82Algebra1 : PSAlgebra Bool where
  poss x y := x && y
  suff x y := !(x && y)
  isPoss := isBinaryPossibilityOp_boolAnd
  isSuff := by
    rw [isBinarySufficiencyOp_iff]
    refine ⟨fun _ ↦ rfl, fun x ↦ by cases x <;> rfl, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · cases x₁ <;> cases x₂ <;> cases y <;> rfl
    · cases x <;> cases y₁ <;> cases y₂ <;> rfl

lemma ex82Algebra1_poss_def : ex82Algebra1.poss = fun x y : Bool ↦ x && y := Eq.refl _

lemma ex82Algebra1_suff_def : ex82Algebra1.suff = fun x y : Bool ↦ !(x && y) := Eq.refl _

@[simp, grind =] theorem ex82Algebra1_poss_apply (x y : Bool) :
    ex82Algebra1.poss x y = (x && y) := Eq.refl _

@[simp, grind =] theorem ex82Algebra1_suff_apply (x y : Bool) :
    ex82Algebra1.suff x y = !(x && y) := Eq.refl _

/-- `ex82Algebra1` is a strong betweenness algebra. -/
theorem ex82Algebra1_isStrongBetweennessAlgebra : IsStrongBetweennessAlgebra ex82Algebra1 := by
  rw [isStrongBetweennessAlgebra_iff, abt1f_iff, abt1g_iff, abt2s_iff, abt3_iff, wMIA_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun a b hb ↦ ?_, fun x y ↦ ?_, fun x y hx hy ↦ ?_⟩
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> decide
  · cases a <;> cases b <;> simp_all
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> simp_all

/-- `ex82Algebra1` is a betweenness algebra. -/
theorem ex82Algebra1_isBetweennessAlgebra : IsBetweennessAlgebra ex82Algebra1 :=
  prop_strong_b_algebra_is_b_algebra ex82Algebra1_isStrongBetweennessAlgebra

/-- On the unique ultrafilter `boolUltrafilter = {true}` of `Bool`, `canonQ ex82Algebra1` holds
while `canonS ex82Algebra1` fails. -/
theorem canonQ_and_not_canonS_ex82Algebra1 :
    canonQ ex82Algebra1 boolUltrafilter boolUltrafilter boolUltrafilter ∧
      ¬ canonS ex82Algebra1 boolUltrafilter boolUltrafilter boolUltrafilter := by
  refine ⟨canonQ_iff.mpr fun x hx z hz ↦ ?_, fun hS ↦ ?_⟩
  · rw [mem_boolUltrafilter_iff] at hx hz ⊢
    rw [hx, hz]
    rfl
  · obtain ⟨x, hx, z, hz, hsuff⟩ := canonS_iff.mp hS
    rw [mem_boolUltrafilter_iff] at hx hz hsuff
    rw [hx, hz] at hsuff
    exact Bool.false_ne_true hsuff

/-- `ex82Algebra1` is not a binary mixed algebra (`canonQ ex82Algebra1 ≠ canonS ex82Algebra1`). -/
theorem ex_QnotS : ¬ IsBinaryMIA ex82Algebra1 := by
  rw [isBinaryMIA_iff]
  intro heq
  obtain ⟨hQ, hnS⟩ := canonQ_and_not_canonS_ex82Algebra1
  exact hnS (heq ▸ hQ)

/-- For every nonempty 3-frame `(U, B)` satisfying `BT0`, there is no PS-algebra isomorphism
between `ex82Algebra1` and `fullComplexPS B`. -/
theorem ex82Algebra1_not_psEquiv_fullComplexPS {U : Type u} [hU : Nonempty U]
    {B : U → U → U → Prop} (h0 : BT0 B) :
    IsEmpty (PSEquiv ex82Algebra1 (fullComplexPS B)) := by
  refine ⟨fun e ↦ ?_⟩
  have hsub : ∀ u₁ u₂ : U, u₁ = u₂ := by
    intro u₁ u₂
    by_contra hne
    have h01 : (∅ : Set U) ≠ {u₁} := (Set.singleton_ne_empty u₁).symm
    have h02 : (∅ : Set U) ≠ {u₂} := (Set.singleton_ne_empty u₂).symm
    have h12 : ({u₁} : Set U) ≠ {u₂} := fun h ↦ hne (Set.singleton_eq_singleton_iff.mp h)
    have hb01 : e.symm ∅ ≠ e.symm {u₁} := fun h ↦ h01 (e.symm.injective h)
    have hb02 : e.symm ∅ ≠ e.symm {u₂} := fun h ↦ h02 (e.symm.injective h)
    have hb12 : e.symm {u₁} ≠ e.symm {u₂} := fun h ↦ h12 (e.symm.injective h)
    revert hb01 hb02 hb12
    cases e.symm ∅ <;> cases e.symm {u₁} <;> cases e.symm {u₂} <;> decide
  obtain ⟨u₀⟩ := hU
  have _ : Nonempty U := ⟨u₀⟩
  have hsuff_univ : (fullComplexPS B).suff Set.univ Set.univ = Set.univ := by
    ext v
    simp only [fullComplexPS_suff, mem_suffBetw_iff, Set.mem_univ, iff_true]
    intro x _ y _
    rw [hsub x u₀, hsub v u₀, hsub y u₀]
    exact bt0_iff.mp h0 u₀
  have himg : (∅ : Set U) = Set.univ := by
    calc
      (∅ : Set U) = e false := (map_bot e).symm
      _ = e (ex82Algebra1.suff true true) := rfl
      _ = (fullComplexPS B).suff (e true) (e true) := e.map_suff true true
      _ = (fullComplexPS B).suff Set.univ Set.univ := by
        rw [show e true = Set.univ from map_top e]
      _ = Set.univ := hsuff_univ
  exact Set.empty_ne_univ himg

/-- `ex82Algebra1` is not a full complex betweenness algebra. -/
theorem ex82Algebra1_not_isFullComplexBetweennessAlgebra :
    ¬ IsFullComplexBetweennessAlgebra ex82Algebra1 := by
  intro h
  obtain ⟨_, U, hU, B, hB, ⟨e⟩⟩ := isFullComplexBetweennessAlgebra_iff.mp h
  exact (ex82Algebra1_not_psEquiv_fullComplexPS (hU := hU) (isBetweennessRel_iff.mp hB).1).false e

/-- Explicit PS-algebra isomorphism from `ex82Algebra0` to any two-element betweenness algebra `𝔄`
satisfying `𝔄.suff ⊤ ⊤ = ⊤`. -/
noncomputable def psEquivEx82Algebra0OfCardEqTwo {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : #A = 2) (htop : 𝔄.suff ⊤ ⊤ = ⊤) :
    PSEquiv ex82Algebra0 𝔄 := by
  have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (hcard ▸ one_lt_two_card)
  refine PSEquiv.ofBijective
    { toFun := fun b ↦ cond b ⊤ ⊥
      map_sup' := fun x y ↦ by cases x <;> cases y <;> simp
      map_inf' := fun x y ↦ by cases x <;> cases y <;> simp
      map_top' := rfl
      map_bot' := rfl
      map_poss' := fun x y ↦ by
        cases x <;> cases y <;> simp [h𝔄.poss_top_top]
      map_suff' := fun x y ↦ by
        cases x <;> cases y <;> simp [htop] }
    ⟨fun b₁ b₂ h ↦ ?_, fun x ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (bot_ne_top h)
    · exact False.elim (bot_ne_top h.symm)
    · rfl
  · rcases card_eq_two_iff_forall_eq_bot_or_top.mp hcard x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- Explicit PS-algebra isomorphism from `ex82Algebra1` to any two-element betweenness algebra `𝔄`
satisfying `𝔄.suff ⊤ ⊤ = ⊥`. -/
noncomputable def psEquivEx82Algebra1OfCardEqTwo {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : #A = 2) (hbot : 𝔄.suff ⊤ ⊤ = ⊥) :
    PSEquiv ex82Algebra1 𝔄 := by
  have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (hcard ▸ one_lt_two_card)
  refine PSEquiv.ofBijective
    { toFun := fun b ↦ cond b ⊤ ⊥
      map_sup' := fun x y ↦ by cases x <;> cases y <;> simp
      map_inf' := fun x y ↦ by cases x <;> cases y <;> simp
      map_top' := rfl
      map_bot' := rfl
      map_poss' := fun x y ↦ by
        cases x <;> cases y <;> simp [h𝔄.poss_top_top]
      map_suff' := fun x y ↦ by
        cases x <;> cases y <;> simp [hbot] }
    ⟨fun b₁ b₂ h ↦ ?_, fun x ↦ ?_⟩
  · cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (bot_ne_top h)
    · exact False.elim (bot_ne_top h.symm)
    · rfl
  · rcases card_eq_two_iff_forall_eq_bot_or_top.mp hcard x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- Complete classification of two-element betweenness algebras: every betweenness algebra `𝔄` on
a Boolean algebra with `#A = 2` is isomorphic either to `ex82Algebra0` or to `ex82Algebra1`. -/
theorem exists_psEquiv_ex82Algebra_of_card_eq_two {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : #A = 2) :
    Nonempty (PSEquiv 𝔄 ex82Algebra0) ∨ Nonempty (PSEquiv 𝔄 ex82Algebra1) := by
  rcases (two_elem_betweenness_ops h𝔄 hcard).2.2 with htop | hbot
  · exact Or.inl ⟨(psEquivEx82Algebra0OfCardEqTwo h𝔄 hcard htop).symm⟩
  · exact Or.inr ⟨(psEquivEx82Algebra1OfCardEqTwo h𝔄 hcard hbot).symm⟩

/-! ### Constant subalgebra copy of $\mathfrak{A}_1$ in algebras with at least four elements -/

/-- The `{⊥, ⊤}` PS-subalgebra of any nontrivial betweenness algebra `𝔄`. -/
def botTopPSSubalgebra {A : Type u} [BooleanAlgebra A] [Nontrivial A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) : PSSubalgebra 𝔄 where
  toBooleanSubalgebra :=
    { carrier := {⊥, ⊤}
      supClosed' := by
        rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
      infClosed' := by
        rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
      compl_mem' := by
        rintro _ (rfl | rfl) <;> simp
      bot_mem' := Set.mem_insert ⊥ {⊤} }
  poss_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [h𝔄.poss_top_top]
  suff_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · by_cases hcard : #A = 2
      · rcases (two_elem_betweenness_ops h𝔄 hcard).2.2 with htop | hbot
        · exact Or.inr htop
        · exact Or.inl hbot
      · have hlt : 2 < #A := lt_of_le_of_ne (two_le_card_of_nontrivial A) (Ne.symm hcard)
        exact Or.inl (h𝔄.suff_top_top_eq_bot_of_two_lt_card hlt)

@[simp, grind =] theorem coe_botTopPSSubalgebra {A : Type u} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) :
    (botTopPSSubalgebra h𝔄 : Set A) = {⊥, ⊤} := Eq.refl _

@[simp, grind =] theorem mem_botTopPSSubalgebra_iff {A : Type u} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} {h𝔄 : IsBetweennessAlgebra 𝔄} {x : A} :
    x ∈ botTopPSSubalgebra h𝔄 ↔ x = ⊥ ∨ x = ⊤ := by
  change x ∈ ({⊥, ⊤} : Set A) ↔ x = ⊥ ∨ x = ⊤
  simp

/-- The `{⊥, ⊤}` PS-subalgebra of any nontrivial betweenness algebra has cardinal `2`. -/
theorem card_botTopPSSubalgebra {A : Type u} [BooleanAlgebra A] [Nontrivial A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) :
    #(botTopPSSubalgebra h𝔄) = 2 := by
  refine card_eq_two_iff_forall_eq_bot_or_top.mpr fun ⟨x, hx⟩ ↦ ?_
  rcases mem_botTopPSSubalgebra_iff.mp hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every betweenness algebra `𝔄` with at least four elements (`4 ≤ #A`) contains an isomorphic
copy of `ex82Algebra1` as its `{⊥, ⊤}` PS-subalgebra. -/
theorem thm_CmNotSubalg {A : Type u} [BooleanAlgebra A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) (hcard : 4 ≤ #A) :
    ∃ S : PSSubalgebra 𝔄,
      (S : Set A) = {⊥, ⊤} ∧ Nonempty (PSEquiv ex82Algebra1 S.toPSAlgebra) := by
  have hlt : 2 < #A := four_le_card_iff_two_lt_card.mp hcard
  have _ : Nontrivial A := Cardinal.one_lt_iff_nontrivial.mp (one_lt_two_card.trans hlt)
  let S : PSSubalgebra 𝔄 := botTopPSSubalgebra h𝔄
  have hS_alg : IsBetweennessAlgebra S.toPSAlgebra := S.isBetweennessAlgebra h𝔄
  have hS_card : #S = 2 := card_botTopPSSubalgebra h𝔄
  refine ⟨S, rfl, ?_⟩
  cases exists_psEquiv_ex82Algebra_of_card_eq_two hS_alg hS_card with
  | inl h₀ =>
    obtain ⟨e₀⟩ := h₀
    exfalso
    have hcard_eq : #A = 2 := (ex82Algebra0_not_proper_subalgebra h𝔄 S ⟨e₀.symm⟩).2
    exact hlt.ne' hcard_eq
  | inr h₁ =>
    obtain ⟨e₁⟩ := h₁
    exact ⟨e₁.symm⟩

/-- `ex82Algebra1` is a representable betweenness algebra (isomorphic to the `{∅, Set.univ}`
subalgebra of `fullComplexPS (fun a b c : Bool ↦ a = b ∧ b = c)`), showing simultaneously that the
class of full complex betweenness algebras is not closed under PS-subalgebras. -/
theorem ex82Algebra1_isRepresentableBetweennessAlgebra :
    IsRepresentableBetweennessAlgebra ex82Algebra1 := by
  let B : Bool → Bool → Bool → Prop := fun a b c ↦ a = b ∧ b = c
  have hB : IsBetweennessRel B :=
    isBetweennessRel_iff.mpr
      ⟨bt0_iff.mpr fun _ ↦ ⟨rfl, rfl⟩,
       bt1_iff.mpr fun _ _ _ h ↦ ⟨h.2.symm, h.1.symm⟩,
       bt2_iff.mpr fun _ _ _ h ↦ ⟨rfl, h.1⟩,
       bt3_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.1.symm.trans h₂.1⟩
  have hcard : 4 ≤ #(Set Bool) := by
    refine four_le_card_iff_two_lt_card.mpr (two_lt_card_iff_exists_ne_bot_ne_top.mpr ?_)
    refine ⟨{false}, Set.singleton_ne_empty false, fun huniv ↦ ?_⟩
    have hmem : true ∈ ({false} : Set Bool) := huniv.symm ▸ Set.mem_univ true
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hmem).symm
  obtain ⟨S, -, ⟨e⟩⟩ := thm_CmNotSubalg (th_full_complex_is_BTA hB) hcard
  exact e.isRepresentableBetweennessAlgebra_iff.mpr
    (isRepresentableBetweennessAlgebra_subalgebra hB S)

/-! ### Non-representable eight-element betweenness algebra on `Set (Fin 3)` -/

/-- Possibility relation on `Fin 3` generating the `8 × 8` possibility table of the
non-representable eight-element betweenness algebra (atoms `0 ↔ a`, `1 ↔ b`, `2 ↔ c`). -/
def ex84RelF (x y z : Fin 3) : Prop :=
  (x = z ∧ y = x) ∨ (x ≠ z ∧ (x = 0 ∨ z = 0)) ∨ (x ≠ z ∧ x ≠ 0 ∧ z ≠ 0 ∧ y ≠ 0)

lemma ex84RelF_def (x y z : Fin 3) :
    ex84RelF x y z =
      ((x = z ∧ y = x) ∨ (x ≠ z ∧ (x = 0 ∨ z = 0)) ∨
        (x ≠ z ∧ x ≠ 0 ∧ z ≠ 0 ∧ y ≠ 0)) := Eq.refl _

@[simp, grind =] theorem ex84RelF_iff {x y z : Fin 3} :
    ex84RelF x y z ↔
      (x = z ∧ y = x) ∨ (x ≠ z ∧ (x = 0 ∨ z = 0)) ∨
        (x ≠ z ∧ x ≠ 0 ∧ z ≠ 0 ∧ y ≠ 0) := Iff.rfl

/-- Sufficiency relation on `Fin 3` generating the `8 × 8` sufficiency table of the
non-representable eight-element betweenness algebra (atoms `0 ↔ a`, `1 ↔ b`, `2 ↔ c`). -/
def ex84RelG (x y z : Fin 3) : Prop :=
  y = 0 ∧ ((x = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0))

lemma ex84RelG_def (x y z : Fin 3) :
    ex84RelG x y z =
      (y = 0 ∧ ((x = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0))) := Eq.refl _

@[simp, grind =] theorem ex84RelG_iff {x y z : Fin 3} :
    ex84RelG x y z ↔
      y = 0 ∧ ((x = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0)) := Iff.rfl

/-- The eight-element betweenness PS-algebra `twoRelComplexPS ex84RelF ex84RelG` on
`Set (Fin 3)` that is not embeddable into the full complex algebra of any betweenness frame. -/
def ex84Algebra : PSAlgebra (Set (Fin 3)) :=
  twoRelComplexPS ex84RelF ex84RelG

lemma ex84Algebra_def : ex84Algebra = twoRelComplexPS ex84RelF ex84RelG := Eq.refl _

@[simp, grind =] theorem ex84Algebra_poss :
    ex84Algebra.poss = possBetw ex84RelF := by
  rw [ex84Algebra_def, twoRelComplexPS_poss]

@[simp, grind =] theorem ex84Algebra_suff :
    ex84Algebra.suff = suffBetw ex84RelG := by
  rw [ex84Algebra_def, twoRelComplexPS_suff]

@[simp] theorem ex84Algebra_suff_zero_zero : ex84Algebra.suff {0} {0} = {0} := by
  ext y; fin_cases y <;> simp

@[simp] theorem ex84Algebra_suff_zero_one : ex84Algebra.suff {0} {1} = {0} := by
  ext y; fin_cases y <;> simp

@[simp] theorem ex84Algebra_suff_zero_two : ex84Algebra.suff {0} {2} = ∅ := by
  ext y; fin_cases y <;> simp

@[simp] theorem ex84Algebra_poss_zero_two : ex84Algebra.poss {0} {2} = Set.univ := by
  ext y; fin_cases y <;> simp

@[simp] theorem ex84Algebra_poss_one_two : ex84Algebra.poss {1} {2} = {1, 2} := by
  ext y; fin_cases y <;> simp

/-- Complete verification of all nine atom-pair entries of `ex84Algebra.poss` on `{0}`, `{1}`, and
`{2}` (which by normality and binary additivity determine the entire `8 × 8` possibility
table). -/
theorem ex84Algebra_poss_atoms :
    ex84Algebra.poss {0} {0} = {0} ∧
      ex84Algebra.poss {0} {1} = Set.univ ∧
      ex84Algebra.poss {0} {2} = Set.univ ∧
      ex84Algebra.poss {1} {0} = Set.univ ∧
      ex84Algebra.poss {1} {1} = {1} ∧
      ex84Algebra.poss {1} {2} = {1, 2} ∧
      ex84Algebra.poss {2} {0} = Set.univ ∧
      ex84Algebra.poss {2} {1} = {1, 2} ∧
      ex84Algebra.poss {2} {2} = {2} := by
  refine ⟨?_, ?_, ex84Algebra_poss_zero_two, ?_, ?_, ex84Algebra_poss_one_two, ?_, ?_, ?_⟩ <;>
    (ext y; fin_cases y <;> simp)

/-- Complete verification of all nine atom-pair entries of `ex84Algebra.suff` on `{0}`, `{1}`, and
`{2}` (which by co-normality and binary co-additivity determine the entire `8 × 8` sufficiency
table). -/
theorem ex84Algebra_suff_atoms :
    ex84Algebra.suff {0} {0} = {0} ∧
      ex84Algebra.suff {0} {1} = {0} ∧
      ex84Algebra.suff {0} {2} = ∅ ∧
      ex84Algebra.suff {1} {0} = {0} ∧
      ex84Algebra.suff {1} {1} = ∅ ∧
      ex84Algebra.suff {1} {2} = ∅ ∧
      ex84Algebra.suff {2} {0} = ∅ ∧
      ex84Algebra.suff {2} {1} = ∅ ∧
      ex84Algebra.suff {2} {2} = ∅ := by
  refine ⟨ex84Algebra_suff_zero_zero, ex84Algebra_suff_zero_one, ex84Algebra_suff_zero_two,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext y; fin_cases y <;> simp)

/-- `ex84Algebra` is a strong betweenness algebra on `Set (Fin 3)`. -/
theorem ex84Algebra_isStrongBetweennessAlgebra : IsStrongBetweennessAlgebra ex84Algebra := by
  rw [ex84Algebra_def, isStrongBetweennessAlgebra_iff]
  refine ⟨abt1f_twoRelComplexPS ?_, abt1g_twoRelComplexPS ?_, abt2s_twoRelComplexPS ?_,
    abt3_twoRelComplexPS ?_, wMIA_twoRelComplexPS ?_⟩
  · rw [bt1_iff]; intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  · rw [bt1_iff]; intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  · rw [bt2s_iff]; intro x y; fin_cases x <;> fin_cases y <;> simp
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  · intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp

/-- `ex84Algebra` is a betweenness algebra on `Set (Fin 3)`. -/
theorem ex84Algebra_isBetweennessAlgebra : IsBetweennessAlgebra ex84Algebra :=
  prop_strong_b_algebra_is_b_algebra ex84Algebra_isStrongBetweennessAlgebra

/-- For every betweenness frame `(U, B)` in any universe `v`, no PS-algebra homomorphism from
`ex84Algebra` into `fullComplexPS B` is injective. -/
theorem ex84Algebra_not_injective_psHom {U : Type v} {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) (φ : PSHom ex84Algebra (fullComplexPS B)) :
    ¬ Function.Injective φ := by
  intro hφ
  have h0_ne : φ {0} ≠ ∅ := fun h ↦
    Set.singleton_ne_empty (0 : Fin 3) (hφ (h.trans φ.map_bot.symm))
  have hsuff00 : (fullComplexPS B).suff (φ {0}) (φ {0}) = φ {0} := by
    rw [← φ.map_suff, ex84Algebra_suff_zero_zero]
  have h00_inf : φ {0} ∩ φ {0} ≠ ∅ := by simpa using h0_ne
  have hatom0 : IsAtom (φ {0}) := by
    have h := ((th_full_complex_is_BTA hB).suff_eq_inf_and_isAtom
      (hsuff00.symm ▸ h0_ne) h00_inf).2
    simpa using h
  obtain ⟨x, hx⟩ := Set.isAtom_iff.mp hatom0
  have hposs02 : possBetw B (φ {0}) (φ {2}) = Set.univ := by
    rw [← fullComplexPS_poss, ← φ.map_poss, ex84Algebra_poss_zero_two]
    exact φ.map_top
  have hsuff02 : suffBetw B (φ {0}) (φ {2}) = ∅ := by
    rw [← fullComplexPS_suff, ← φ.map_suff, ex84Algebra_suff_zero_two]
    exact φ.map_bot
  have hx_mem : x ∈ suffBetw B (φ {0}) (φ {2}) := by
    rw [mem_suffBetw_iff]
    intro x' hx' y _
    have hx'_eq : x' = x := Set.mem_singleton_iff.mp (hx ▸ hx')
    have hy_poss : y ∈ possBetw B (φ {0}) (φ {2}) := hposs02.symm ▸ Set.mem_univ y
    obtain ⟨x'', hx'', z, _, hBxyz⟩ := mem_possBetw_iff.mp hy_poss
    have hx''_eq : x'' = x := Set.mem_singleton_iff.mp (hx ▸ hx'')
    rw [hx''_eq] at hBxyz
    rw [hx'_eq]
    exact bt2_iff.mp (isBetweennessRel_iff.mp hB).2.2.1 x y z hBxyz
  rw [hsuff02] at hx_mem
  exact Set.notMem_empty x hx_mem

/-- `ex84Algebra` is not a representable betweenness algebra. -/
theorem ex_non_b_representable : ¬ IsRepresentableBetweennessAlgebra ex84Algebra := by
  rw [isRepresentableBetweennessAlgebra_iff_exists_injective]
  rintro ⟨_, U, _, B, hB, φ, hφ⟩
  exact ex84Algebra_not_injective_psHom hB φ hφ

/-- Strict inclusion $\mathsf{C_{btw}} \subsetneq \mathsf{A_{btw}}$: there exists a nontrivial
betweenness algebra that is not representable over any betweenness frame. -/
theorem exists_betweennessAlgebra_not_representable :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A) (𝔄 : PSAlgebra A),
      IsBetweennessAlgebra 𝔄 ∧ ¬ IsRepresentableBetweennessAlgebra 𝔄 :=
  ⟨Set (Fin 3), inferInstance, inferInstance, ex84Algebra,
    ex84Algebra_isBetweennessAlgebra, ex_non_b_representable⟩

/-! ### Binary mixed algebras and principal-ultrafilter equality -/

/-- Pointwise ultrafilter characterization of binary mixed algebras: `IsBinaryMIA 𝔄` holds iff
`∀ x ∈ U₁, ∀ z ∈ U₃, 𝔄.poss x z ∈ U₂` is equivalent to `∃ x ∈ U₁, ∃ z ∈ U₃, 𝔄.suff x z ∈ U₂`
for all `U₁, U₂, U₃ : StoneSpectrum A`. -/
theorem isBinaryMIA_iff_forall {A : Type*} [BooleanAlgebra A] {𝔄 : PSAlgebra A} :
    IsBinaryMIA 𝔄 ↔
      ∀ U₁ U₂ U₃ : StoneSpectrum A,
        (∀ x ∈ U₁, ∀ z ∈ U₃, 𝔄.poss x z ∈ U₂) ↔
          ∃ x ∈ U₁, ∃ z ∈ U₃, 𝔄.suff x z ∈ U₂ := by
  rw [isBinaryMIA_iff]
  refine ⟨fun h U₁ U₂ U₃ ↦ ?_, fun h ↦ funext fun U₁ ↦ funext fun U₂ ↦ funext fun U₃ ↦ propext ?_⟩
  · rw [← canonQ_iff, ← canonS_iff, h]
  · rw [canonQ_iff, canonS_iff]
    exact h U₁ U₂ U₃

/-- On principal ultrafilters `U₁, U₂, U₃` of `Set U`, `canonQ (fullComplexPS B) U₁ U₂ U₃` implies
`canonS (fullComplexPS B) U₁ U₂ U₃` for every ternary relation `B`. -/
theorem lem_Q_eq_S_princ {U : Type*} (B : U → U → U → Prop)
    {U₁ U₂ U₃ : StoneSpectrum (Set U)}
    (h₁ : ∃ x : U, U₁ = StoneSpectrum.principalPoint x)
    (h₂ : ∃ y : U, U₂ = StoneSpectrum.principalPoint y)
    (h₃ : ∃ z : U, U₃ = StoneSpectrum.principalPoint z) :
    canonQ (fullComplexPS B) U₁ U₂ U₃ → canonS (fullComplexPS B) U₁ U₂ U₃ := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  obtain ⟨z, rfl⟩ := h₃
  rw [canonQ_fullComplexPS_principalPoint_iff, canonS_fullComplexPS_principalPoint_iff]
  exact id

/-- On principal ultrafilters `U₁, U₂, U₃` of `Set U`, `canonQ (fullComplexPS B)` and
`canonS (fullComplexPS B)` coincide. -/
theorem canonQ_iff_canonS_of_principalPoint {U : Type*} (B : U → U → U → Prop)
    {U₁ U₂ U₃ : StoneSpectrum (Set U)}
    (h₁ : ∃ x : U, U₁ = StoneSpectrum.principalPoint x)
    (h₂ : ∃ y : U, U₂ = StoneSpectrum.principalPoint y)
    (h₃ : ∃ z : U, U₃ = StoneSpectrum.principalPoint z) :
    canonQ (fullComplexPS B) U₁ U₂ U₃ ↔ canonS (fullComplexPS B) U₁ U₂ U₃ :=
  ⟨lem_Q_eq_S_princ B h₁ h₂ h₃, canonS_le_canonQ_fullComplexPS B U₁ U₂ U₃⟩

/-- For any finite type `U` and ternary relation `B : U → U → U → Prop`, `fullComplexPS B` is a
binary mixed algebra (`canonQ (fullComplexPS B) = canonS (fullComplexPS B)`). -/
theorem isBinaryMIA_fullComplexPS_of_finite {U : Type*} [Finite U] (B : U → U → U → Prop) :
    IsBinaryMIA (fullComplexPS B) := by
  rw [isBinaryMIA_iff]
  ext U₁ U₂ U₃
  exact canonQ_iff_canonS_of_principalPoint B
    (StoneSpectrum.exists_eq_principalPoint_of_finite U₁)
    (StoneSpectrum.exists_eq_principalPoint_of_finite U₂)
    (StoneSpectrum.exists_eq_principalPoint_of_finite U₃)

/-- Every finite full complex betweenness algebra is a binary mixed algebra. -/
theorem IsFullComplexBetweennessAlgebra.isBinaryMIA_of_finite {A : Type u} [BooleanAlgebra A]
    [Finite A] {𝔄 : PSAlgebra A} (h : IsFullComplexBetweennessAlgebra 𝔄) :
    IsBinaryMIA 𝔄 := by
  obtain ⟨_, U, _, B, _, ⟨e⟩⟩ := isFullComplexBetweennessAlgebra_iff.mp h
  have _ : Finite (Set U) := Finite.of_equiv A e.toRelIso.toEquiv
  have _ : Finite U :=
    Finite.of_injective (fun u : U ↦ ({u} : Set U)) fun _ _ hu ↦
      Set.singleton_eq_singleton_iff.mp hu
  exact e.isBinaryMIA_iff.mpr (isBinaryMIA_fullComplexPS_of_finite B)

/-- Witness that finite representable betweenness algebras need not be binary mixed algebras,
exhibited by `ex82Algebra1` on `Bool`. -/
theorem exists_finite_representable_not_isBinaryMIA :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Finite A) (𝔄 : PSAlgebra A),
      IsRepresentableBetweennessAlgebra 𝔄 ∧ ¬ IsBinaryMIA 𝔄 :=
  ⟨Bool, inferInstance, inferInstance, ex82Algebra1,
    ex82Algebra1_isRepresentableBetweennessAlgebra, ex_QnotS⟩

/-! ### Non-existence of infinite betweenness mixed algebras -/

private lemma infinite_coe_of_mem_nonprincipal {U : Type*} {𝔄 : PSAlgebra (Set U)}
    {S : PSSubalgebra 𝔄} {U₀ : StoneSpectrum S} (hU₀ : ∀ a : S, IsAtom a → a ∉ U₀)
    {w : S} (hw : w ∈ U₀) : (w : Set U).Infinite := by
  intro hfin
  have hnot : ∀ n : ℕ, ∀ v : S, ∀ hv : (v : Set U).Finite,
      hv.toFinset.card = n → v ∉ U₀ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv hcard hv_mem
      have hv_ne : v ≠ ⊥ := fun h0 ↦ U₀.bot_notMem (h0 ▸ hv_mem)
      have hnot_atom : ¬ IsAtom v := fun hat ↦ hU₀ v hat hv_mem
      have hex : ∃ c : S, c < v ∧ c ≠ ⊥ := by
        by_contra hall
        push Not at hall
        exact hnot_atom ⟨hv_ne, hall⟩
      obtain ⟨c, hcv, hc_ne⟩ := hex
      let d : S := v ⊓ cᶜ
      have hsup : c ⊔ d = v := by
        calc
          c ⊔ (v ⊓ cᶜ) = (c ⊔ v) ⊓ (c ⊔ cᶜ) := sup_inf_left c v cᶜ
          _ = v ⊓ ⊤ := by rw [sup_eq_right.mpr hcv.le, sup_compl_eq_top]
          _ = v := inf_top_eq v
      rcases U₀.sup_mem_iff.mp (hsup ▸ hv_mem) with hc_mem | hd_mem
      · have hc_ssub : (c : Set U) ⊂ (v : Set U) := hcv
        have hc_fin : (c : Set U).Finite := hv.subset hc_ssub.subset
        have hc_lt : hc_fin.toFinset.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card
            ((Set.Finite.toFinset_ssubset_toFinset).mpr hc_ssub)
        exact ih _ hc_lt c hc_fin rfl hc_mem
      · have hc_nonempty : (c : Set U).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hc_ne (Subtype.ext h0)
        obtain ⟨u, hu_c⟩ := hc_nonempty
        have hu_v : u ∈ (v : Set U) := hcv.le hu_c
        have hd_ssub : (d : Set U) ⊂ (v : Set U) := by
          refine ⟨Set.inter_subset_left, fun hsub ↦ ?_⟩
          exact (hsub hu_v).2 hu_c
        have hd_fin : (d : Set U).Finite := hv.subset hd_ssub.subset
        have hd_lt : hd_fin.toFinset.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card
            ((Set.Finite.toFinset_ssubset_toFinset).mpr hd_ssub)
        exact ih _ hd_lt d hd_fin rfl hd_mem
  exact hnot hfin.toFinset.card w hfin rfl hw

/-- No infinite full complex betweenness algebra is a binary mixed algebra. -/
theorem no_infinite_fullComplex_isBinaryMIA {U : Type*} [Infinite U] {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) : ¬ IsBinaryMIA (fullComplexPS B) := by
  intro hmia
  have _ : Infinite (Set U) :=
    Infinite.of_injective (fun u : U ↦ ({u} : Set U)) fun _ _ hu ↦
      Set.singleton_eq_singleton_iff.mp hu
  obtain ⟨U₀, hU₀⟩ := StoneSpectrum.exists_not_isAtom_mem_of_infinite (B := Set U)
  have h𝔄 : IsBetweennessAlgebra (fullComplexPS B) := th_full_complex_is_BTA hB
  have hQ : canonQ (fullComplexPS B) U₀ U₀ U₀ := bt0_iff.mp (lem_cmp h𝔄).1 U₀
  have hS : canonS (fullComplexPS B) U₀ U₀ U₀ := (isBinaryMIA_iff.mp hmia) ▸ hQ
  obtain ⟨X, hX, Y, hY, hsuff⟩ := canonS_iff.mp hS
  have hsuff_ne : (fullComplexPS B).suff X Y ≠ ⊥ := fun h0 ↦ U₀.bot_notMem (h0 ▸ hsuff)
  have hXY_mem : X ⊓ Y ∈ U₀ := U₀.inf_mem_iff.mpr ⟨hX, hY⟩
  have hXY_ne : X ⊓ Y ≠ ⊥ := fun h0 ↦ U₀.bot_notMem (h0 ▸ hXY_mem)
  have hatom : IsAtom (X ⊓ Y) := (h𝔄.suff_eq_inf_and_isAtom hsuff_ne hXY_ne).2
  exact hU₀ (X ⊓ Y) hatom hXY_mem

/-- No infinite PS-subalgebra of a full complex betweenness algebra is a binary mixed algebra. -/
theorem no_infinite_subalgebra_fullComplex_isBinaryMIA {U : Type*} {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) (S : PSSubalgebra (fullComplexPS B)) [Infinite S] :
    ¬ IsBinaryMIA S.toPSAlgebra := by
  intro hmia
  have h𝔄 : IsBetweennessAlgebra (fullComplexPS B) := th_full_complex_is_BTA hB
  have hS : IsBetweennessAlgebra S.toPSAlgebra := S.isBetweennessAlgebra h𝔄
  obtain ⟨U₀, hU₀⟩ := StoneSpectrum.exists_not_isAtom_mem_of_infinite (B := S)
  have hQ : canonQ S.toPSAlgebra U₀ U₀ U₀ := bt0_iff.mp (lem_cmp hS).1 U₀
  have hS_rel : canonS S.toPSAlgebra U₀ U₀ U₀ := (isBinaryMIA_iff.mp hmia) ▸ hQ
  obtain ⟨X, hX, Y, hY, hsuff⟩ := canonS_iff.mp hS_rel
  have hsuff_ne_S : S.toPSAlgebra.suff X Y ≠ ⊥ := fun h0 ↦ U₀.bot_notMem (h0 ▸ hsuff)
  have hsuff_ne : (fullComplexPS B).suff (X : Set U) (Y : Set U) ≠ ∅ := by
    rw [← S.coe_toPSAlgebra_suff X Y]
    exact fun h0 ↦ hsuff_ne_S (Subtype.ext h0)
  have hXY_inf : ((X ⊓ Y : S) : Set U).Infinite :=
    infinite_coe_of_mem_nonprincipal hU₀ (U₀.inf_mem_iff.mpr ⟨hX, hY⟩)
  have hXY_coe : ((X ⊓ Y : S) : Set U) = (X : Set U) ∩ (Y : Set U) := rfl
  rw [hXY_coe] at hXY_inf
  have hXY_ne : (X : Set U) ∩ (Y : Set U) ≠ ∅ := hXY_inf.nonempty.ne_empty
  have hatom : IsAtom ((X : Set U) ∩ (Y : Set U)) :=
    (h𝔄.suff_eq_inf_and_isAtom hsuff_ne hXY_ne).2
  obtain ⟨u, hu⟩ := Set.isAtom_iff.mp hatom
  rw [hu] at hXY_inf
  exact hXY_inf (Set.finite_singleton u)

/-- No infinite betweenness algebra is a binary mixed algebra. -/
theorem th_no_infinite_b_MIAS {A : Type u} [BooleanAlgebra A] [Infinite A] {𝔄 : PSAlgebra A}
    (h𝔄 : IsBetweennessAlgebra 𝔄) : ¬ IsBinaryMIA 𝔄 := by
  intro hmia
  obtain ⟨_, U, _, B, hB, S, ⟨e⟩⟩ :=
    isRepresentableBetweennessAlgebra_iff.mp (h𝔄.isRepresentable_of_isBinaryMIA hmia)
  have _ : Infinite S := Infinite.of_injective e e.injective
  exact no_infinite_subalgebra_fullComplex_isBinaryMIA hB S (e.isBinaryMIA_iff.mp hmia)

/-- Every betweenness algebra that is a binary mixed algebra has a finite carrier. -/
theorem finite_of_isBetweennessAlgebra_of_isBinaryMIA {A : Type u} [BooleanAlgebra A]
    {𝔄 : PSAlgebra A} (h𝔄 : IsBetweennessAlgebra 𝔄) (hmia : IsBinaryMIA 𝔄) :
    Finite A := by
  by_contra hnot
  rw [not_finite_iff_infinite] at hnot
  exact th_no_infinite_b_MIAS h𝔄 hmia

end Papers.arxiv_2309_00159
