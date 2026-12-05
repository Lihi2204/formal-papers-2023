module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Gégény, Sándor Radeleczki, "On the
   lattice of fuzzy rough sets", arXiv:2309.04280 (v1), https://arxiv.org/abs/2309.04280.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04280.EquivalenceClasses
public import Mathlib.Data.Fin.VecNotation

/-!
# Characterization of Fuzzy Rough Sets and Factor-Poset Example (`arXiv:2309.04280v1`, §4.9 & §5)

This module formalizes Section 5 and Example 4.9 of Gégény and Radeleczki (`arXiv:2309.04280v1`):

1. **Fixed-point sets and fuzzy rough sets (`rough.tex:311–313, 1061–1071, 1378`)**:
   $\mathrm{Fix}(\underline{\theta})$, $\mathrm{Fix}(\overline{\theta})$, their coincidence
   `lowerFix T.resid θ = upperFix T θ` when $T$ is a left-continuous t-norm and $\theta$ is a
   $T$-similarity relation, and the family $\mathcal{FR}(U, \theta)$ of fuzzy rough sets
   $(\underline{\theta}_J(f), \overline{\theta}_T(f))$.
2. **Theorem 5.1 (`rough.tex:1073–1189`)**: necessary and sufficient conditions
   for a pair $(F, G)$ over a finite-range $T$-similarity relation satisfying Condition `(ID)` to
   arise as $F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(f)$ for a finite-range
   fuzzy set $f \in \mathcal{F}(U)$, proved via the three-priority representative selection over
   maximal $\varepsilon(G)$ classes.
3. **Example 4.9 (`rough.tex:874–1038`)**: complete verification on `Fin 6`
   of the similarity relation $\theta$ (Figure 1), upper and lower approximations $F$ and $G$
   (Table 1), induced quasiorders $R(F)$ and $\varrho(G)$, factor sets $U / E(F)$ and
   $U / \varepsilon(G)$, factor partial orders, and maximal classes — including the verification
   for Figure 2 and `rough.tex:1036` showing that $E_3 = \{d\}$ and $\mathcal{E}_3 = \{d\}$ are
   isolated maximal classes (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2309_04280.lowerFix`, `Papers.arxiv_2309_04280.upperFix`,
  `Papers.arxiv_2309_04280.lowerFix_eq_upperFix_resid`,
  `Papers.arxiv_2309_04280.exFactor_lowerFix_ne_upperFix`.
- `Papers.arxiv_2309_04280.fuzzyRoughSetOf`, `Papers.arxiv_2309_04280.fuzzyRoughSets`.
- `Papers.arxiv_2309_04280.exists_finite_range_eq_fuzzyApproxs_iff`,
  `Papers.arxiv_2309_04280.mem_fuzzyRoughSets_finite_range_iff`,
  `Papers.arxiv_2309_04280.mem_fuzzyRoughSets_iff_of_finite` (Theorem 5.1).
- `Papers.arxiv_2309_04280.kleeneDienesImplication_eq_anImplication`,
  `Papers.arxiv_2309_04280.isConditionC_godel_kleeneDienes`.
- `Papers.arxiv_2309_04280.exFactorRel`, `Papers.arxiv_2309_04280.exFactorSet`,
  `Papers.arxiv_2309_04280.isSimilarity_exFactorRel`,
  `Papers.arxiv_2309_04280.exFactor_upperApprox_eq`,
  `Papers.arxiv_2309_04280.exFactor_lowerApprox_eq`,
  `Papers.arxiv_2309_04280.upperQuasiorder_exFactor_iff`,
  `Papers.arxiv_2309_04280.lowerQuasiorder_exFactor_iff`,
  `Papers.arxiv_2309_04280.upperClasses_exFactor`,
  `Papers.arxiv_2309_04280.lowerClasses_exFactor`,
  `Papers.arxiv_2309_04280.upperFactorLE_exFactor_iff`,
  `Papers.arxiv_2309_04280.lowerFactorLE_exFactor_iff`,
  `Papers.arxiv_2309_04280.isMaxUpperClass_exFactor_iff`,
  `Papers.arxiv_2309_04280.isMaxLowerClass_exFactor_iff` (Example 4.9).

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 311–313, 1378: Definition 2.1 (`fuzzyRoughSetOf`, `fuzzyRoughSets`).
  - Lines 874–1038: Example 4.9, Figures 1–2, Table 1.
  - Lines 1061–1071: $\mathrm{Fix}(\underline{\theta})$, $\mathrm{Fix}(\overline{\theta})$, and
    their coincidence for R-implicators (`lowerFix`, `upperFix`, `lowerFix_eq_upperFix_resid`).
  - Lines 1073–1189: Theorem 5.1 (`exists_finite_range_eq_fuzzyApproxs_iff`).
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

section FixedPointsAndFuzzyRoughSets

variable {U : Type*}

/-- Fixed-point set $\mathrm{Fix}(\underline{\theta}) = \{f \in \mathcal{F}(U) \mid
\underline{\theta}_J(f) = f\}$ (`rough.tex:1062`). -/
def lowerFix (J : I → I → I) (θ : U → U → I) : Set (U → I) :=
  {f : U → I | fuzzyLowerApprox J θ f = f}

/-- Definitional unfolding of `lowerFix`. -/
lemma lowerFix_def (J : I → I → I) (θ : U → U → I) :
    lowerFix J θ = {f : U → I | fuzzyLowerApprox J θ f = f} := by rfl

/-- Membership in `lowerFix J θ` holds iff `fuzzyLowerApprox J θ f = f`. -/
@[simp, grind =]
lemma mem_lowerFix_iff {J : I → I → I} {θ : U → U → I} {f : U → I} :
    f ∈ lowerFix J θ ↔ fuzzyLowerApprox J θ f = f := by rfl

/-- Fixed-point set $\mathrm{Fix}(\overline{\theta}) = \{f \in \mathcal{F}(U) \mid
\overline{\theta}_T(f) = f\}$ (`rough.tex:1063–1064`). -/
def upperFix (T : I → I → I) (θ : U → U → I) : Set (U → I) :=
  {f : U → I | fuzzyUpperApprox T θ f = f}

/-- Definitional unfolding of `upperFix`. -/
lemma upperFix_def (T : I → I → I) (θ : U → U → I) :
    upperFix T θ = {f : U → I | fuzzyUpperApprox T θ f = f} := by rfl

/-- Membership in `upperFix T θ` holds iff `fuzzyUpperApprox T θ f = f`. -/
@[simp, grind =]
lemma mem_upperFix_iff {T : I → I → I} {θ : U → U → I} {f : U → I} :
    f ∈ upperFix T θ ↔ fuzzyUpperApprox T θ f = f := by rfl

/-- Coincidence of $\mathrm{Fix}(\underline{\theta})$ and $\mathrm{Fix}(\overline{\theta})$ for a
left-continuous t-norm $T$, its residual implicator $R_T$, and a $T$-similarity relation $\theta$
(`rough.tex:1068–1071`). -/
theorem lowerFix_eq_upperFix_resid {T : TNorm} (hT : T.IsLeftContinuous) {θ : U → U → I}
    (hθ : IsTSimilarity T θ) : lowerFix T.resid θ = upperFix T θ := by
  have hres := TNorm.isLeftContinuous_iff_isResiduated.mp hT
  have hb : HasLeftNeutrality T.resid := hasLeftNeutrality_iff.mpr hres.one_resid
  have hrefl : IsFuzzyReflexive θ := (isTSimilarity_iff.mp hθ).1
  have hsymm := isFuzzySymmetric_iff.mp (isTSimilarity_iff.mp hθ).2.1
  ext f
  rw [mem_lowerFix_iff, mem_upperFix_iff]
  refine ⟨fun hL ↦ le_antisymm (fun x ↦ ?_) (self_le_fuzzyUpperApprox T hrefl f),
    fun hU ↦ le_antisymm (fuzzyLowerApprox_le_self hb hrefl f) (fun y ↦ ?_)⟩
  · rw [fuzzyUpperApprox_apply]
    refine iSup_le fun y ↦ ?_
    rw [hsymm x y, (hres.galoisConnection (θ y x)) (f y) (f x)]
    exact le_imp_of_fuzzyLowerApprox_eq hL y x
  · rw [fuzzyLowerApprox_apply]
    refine le_iInf fun x ↦ ?_
    rw [← (hres.galoisConnection (θ y x)) (f y) (f x), hsymm y x]
    exact mul_le_of_fuzzyUpperApprox_eq hU x y

/-- The fuzzy rough set $(\underline{\theta}_J(f), \overline{\theta}_T(f))$ induced by a fuzzy set
$f \in \mathcal{F}(U)$ (Definition 2.1, `rough.tex:311–313`). -/
noncomputable def fuzzyRoughSetOf (T J : I → I → I) (θ : U → U → I) (f : U → I) :
    (U → I) × (U → I) :=
  (fuzzyLowerApprox J θ f, fuzzyUpperApprox T θ f)

/-- Definitional unfolding of `fuzzyRoughSetOf`. -/
lemma fuzzyRoughSetOf_def (T J : I → I → I) (θ : U → U → I) (f : U → I) :
    fuzzyRoughSetOf T J θ f = (fuzzyLowerApprox J θ f, fuzzyUpperApprox T θ f) := by rfl

/-- First projection of `fuzzyRoughSetOf` is `fuzzyLowerApprox`. -/
@[simp, grind =]
lemma fuzzyRoughSetOf_fst (T J : I → I → I) (θ : U → U → I) (f : U → I) :
    (fuzzyRoughSetOf T J θ f).1 = fuzzyLowerApprox J θ f := by rfl

/-- Second projection of `fuzzyRoughSetOf` is `fuzzyUpperApprox`. -/
@[simp, grind =]
lemma fuzzyRoughSetOf_snd (T J : I → I → I) (θ : U → U → I) (f : U → I) :
    (fuzzyRoughSetOf T J θ f).2 = fuzzyUpperApprox T θ f := by rfl

/-- The family $\mathcal{FR}(U, \theta)$ of all fuzzy rough sets
$(\underline{\theta}_J(f), \overline{\theta}_T(f))$ in $(U, \theta)$ (`rough.tex:311–313, 1378`). -/
noncomputable def fuzzyRoughSets (T J : I → I → I) (θ : U → U → I) : Set ((U → I) × (U → I)) :=
  Set.range (fuzzyRoughSetOf T J θ)

/-- Definitional unfolding of `fuzzyRoughSets`. -/
lemma fuzzyRoughSets_def (T J : I → I → I) (θ : U → U → I) :
    fuzzyRoughSets T J θ = Set.range (fuzzyRoughSetOf T J θ) := by rfl

/-- Membership in `fuzzyRoughSets T J θ` holds iff the pair is `fuzzyRoughSetOf T J θ f` for some
$f : U \to I$. -/
@[simp, grind =]
lemma mem_fuzzyRoughSets_iff {T J : I → I → I} {θ : U → U → I} {p : (U → I) × (U → I)} :
    p ∈ fuzzyRoughSets T J θ ↔ ∃ f : U → I, fuzzyRoughSetOf T J θ f = p := by rfl

end FixedPointsAndFuzzyRoughSets

section CharacterizationTheorem

variable {U : Type*}

private def IsSelectionType1 (T : I → I → I) (θ : U → U → I) (F : U → I) (ℰ : Set U)
    (p : U) : Prop :=
  p ∈ ℰ ∧ ∀ E_M, IsMaxUpperClass T θ F E_M → p ∉ E_M

private def IsSelectionType2 (F G : U → I) (ℰ : Set U) (q : U) : Prop :=
  q ∈ ℰ ∧ G q = F q

private def IsSelectionType3 (T : I → I → I) (θ : U → U → I) (F : U → I) (ℰ : Set U)
    (r : U) : Prop :=
  r ∈ ℰ ∧ ¬ IsMaxUpperClass T θ F {r}

private lemma exists_selectionType3 {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond2 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
      ∃ u ∈ ℰ, G u = F u)
    {ℰ : Set U} (hℰ : IsMaxLowerClass J θ G ℰ)
    (hno2 : ¬ ∃ q, IsSelectionType2 F G ℰ q) :
    ∃ r, IsSelectionType3 T θ F ℰ r := by
  by_contra hno3
  have hall : ∀ a ∈ ℰ, IsMaxUpperClass T θ F {a} := fun a ha ↦ by
    by_contra hnot
    exact hno3 ⟨a, ha, hnot⟩
  rcases hcond2 ℰ hℰ hall with ⟨u, hu, hGFu⟩
  exact hno2 ⟨u, hu, hGFu⟩

private noncomputable def selectElem {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond2 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
      ∃ u ∈ ℰ, G u = F u)
    (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) : U := by
  classical
  exact
    if h1 : ∃ p, IsSelectionType1 T θ F ℰ.1 p then h1.choose
    else if h2 : ∃ q, IsSelectionType2 F G ℰ.1 q then h2.choose
    else (exists_selectionType3 hcond2 ℰ.2 h2).choose

private lemma selectElem_mem {T J : I → I → I} {θ : U → U → I} {F G : U → I}
    (hcond2 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
      ∃ u ∈ ℰ, G u = F u)
    (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) :
    selectElem hcond2 ℰ ∈ ℰ.1 := by
  classical
  dsimp only [selectElem]
  split_ifs with h1 h2
  · exact h1.choose_spec.1
  · exact h2.choose_spec.1
  · exact (exists_selectionType3 hcond2 ℰ.2 h2).choose_spec.1

private lemma not_isMaxUpperClass_singleton_selectElem {T J : I → I → I} {θ : U → U → I}
    {F G : U → I}
    (hcond2 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
      ∃ u ∈ ℰ, G u = F u)
    (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) {E_M : Set U}
    (hEM : IsMaxUpperClass T θ F E_M) (hmem : selectElem hcond2 ℰ ∈ E_M)
    (hne : G (selectElem hcond2 ℰ) ≠ F (selectElem hcond2 ℰ)) :
    ¬ IsMaxUpperClass T θ F {selectElem hcond2 ℰ} := by
  classical
  dsimp only [selectElem] at hmem hne ⊢
  split_ifs at hmem hne ⊢ with h1 h2
  · exact absurd hmem (h1.choose_spec.2 E_M hEM)
  · exact absurd h2.choose_spec.2 hne
  · exact (exists_selectionType3 hcond2 ℰ.2 h2).choose_spec.2

private lemma mem_range_selectElem_iff_of_mem {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {F G : U → I}
    (hG : fuzzyLowerApprox J θ G = G)
    (hcond2 : ∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
      ∃ u ∈ ℰ, G u = F u)
    (ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ}) {x : U} (hx : x ∈ ℰ.1) :
    x ∈ Set.range (selectElem hcond2) ↔ x = selectElem hcond2 ℰ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨ℰ, rfl⟩⟩
  rintro ⟨ℰ', rfl⟩
  have hpG := isPreorder_lowerQuasiorder_of_fix hID hθ.isTQuasiorder hG
  have hEq : ℰ'.1 = ℰ.1 := lowerClasses_eq_of_inter_nonempty hpG
    (isMaxLowerClass_iff.mp ℰ'.2).1 (isMaxLowerClass_iff.mp ℰ.2).1
    ⟨selectElem hcond2 ℰ', selectElem_mem hcond2 ℰ', hx⟩
  exact congrArg (selectElem hcond2) (Subtype.ext hEq)

private lemma exists_mem_ne_of_ne_singleton {S : Set U} {x : U} (hx : x ∈ S) (hne : S ≠ {x}) :
    ∃ y ∈ S, y ≠ x := by
  by_contra hall
  refine hne (Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hx⟩)
  rw [Set.mem_singleton_iff]
  by_contra hyx
  exact hall ⟨y, hy, hyx⟩

/-- Theorem 5.1 (`\label{thm:frs}`, `rough.tex:1073–1189`): under Condition `(ID)` and a
finite-range $T$-similarity relation $\theta$, a pair $(F, G)$ arises as
$F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(f)$ for some finite-range fuzzy set $f$
if and only if:
1. $G \in \mathrm{Fix}(\underline{\theta})$, $F \in \mathrm{Fix}(\overline{\theta})$, $G \le F$,
   and $F, G$ have finite ranges;
2. every maximal $\varepsilon(G)$ class $\mathcal{E}$ whose singleton subsets $\{a\}$ are all
   maximal $E(F)$ classes contains $u \in \mathcal{E}$ with $G(u) = F(u)$;
3. every maximal $E(F)$ class $E$ whose singleton subsets $\{a\}$ are all maximal $\varepsilon(G)$
   classes contains $v \in E$ with $G(v) = F(v)$. -/
theorem exists_finite_range_eq_fuzzyApproxs_iff {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {F G : U → I} :
    (∃ f : U → I, (Set.range f).Finite ∧ F = fuzzyUpperApprox T θ f ∧
      G = fuzzyLowerApprox J θ f) ↔
      (G ∈ lowerFix J θ ∧ F ∈ upperFix T θ ∧ G ≤ F ∧
        (Set.range F).Finite ∧ (Set.range G).Finite) ∧
      (∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
        ∃ u ∈ ℰ, G u = F u) ∧
      (∀ E, IsMaxUpperClass T θ F E → (∀ a ∈ E, IsMaxLowerClass J θ G {a}) →
        ∃ v ∈ E, G v = F v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hF, hG⟩
    have hfin := finite_range_fuzzyApproxs T J hθfin hf
    have hrefl := (isTSimilarity_iff.mp hθ).1
    refine ⟨⟨?_, ?_, ?_, hF ▸ hfin.2, hG ▸ hfin.1⟩, ?_, ?_⟩
    · rw [mem_lowerFix_iff, hG]
      exact hID.fuzzyLowerApprox_idem hθ.isTQuasiorder f
    · rw [mem_upperFix_iff, hF]
      exact hID.fuzzyUpperApprox_idem hθ.isTQuasiorder f
    · rw [hG, hF]
      exact fuzzyLowerApprox_le_fuzzyUpperApprox T hID.hasLeftNeutrality hrefl f
    · intro ℰ hmaxℰ hsingle
      rcases exists_eq_of_isMaxLowerClass_forall_singleton_maxUpper hID hθ hθfin hf hF hG
        hmaxℰ hsingle with ⟨u, hu, hGFu⟩
      exact ⟨u, hu, hGFu.symm⟩
    · intro E hmaxE hsingle
      rcases exists_eq_of_isMaxUpperClass_forall_singleton_maxLower hID hθ hθfin hf hF hG
        hmaxE hsingle with ⟨v, hv, hGFv⟩
      exact ⟨v, hv, hGFv.symm⟩
  · rintro ⟨⟨hGfix, hFfix, hGF, hFfin, hGfin⟩, hcond2, hcond3⟩
    classical
    have hG : fuzzyLowerApprox J θ G = G := mem_lowerFix_iff.mp hGfix
    have hF : fuzzyUpperApprox T θ F = F := mem_upperFix_iff.mp hFfix
    set A : Set U := Set.range (selectElem hcond2)
    set f : U → I := fun x ↦ if x ∈ A then G x else F x
    have hffin : (Set.range f).Finite := by
      refine (hGfin.union hFfin).subset ?_
      rintro _ ⟨x, rfl⟩
      dsimp only [f]
      split_ifs
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
    have hGf : G ≤ f := fun x ↦ by
      dsimp only [f]
      split_ifs
      · exact le_rfl
      · exact hGF x
    have hfF : f ≤ F := fun x ↦ by
      dsimp only [f]
      split_ifs
      · exact hGF x
      · exact le_rfl
    have hG_eq : fuzzyLowerApprox J θ f = G := by
      refine fuzzyLowerApprox_eq_of_forall_maxLowerClass_of_fix hID hθ hG hGfin hGf ?_
      intro ℰ_M hℰM
      refine ⟨selectElem hcond2 ⟨ℰ_M, hℰM⟩, selectElem_mem hcond2 ⟨ℰ_M, hℰM⟩, ?_⟩
      dsimp only [f]
      split_ifs with hmemA
      · rfl
      · exact absurd ⟨⟨ℰ_M, hℰM⟩, rfl⟩ hmemA
    have hF_eq : fuzzyUpperApprox T θ f = F := by
      refine fuzzyUpperApprox_eq_of_forall_maxUpperClass_of_fix T hθ hF hFfin hfF ?_
      intro E_M hEM
      by_contra hno
      have hsubA : ∀ x ∈ E_M, x ∈ A ∧ G x ≠ F x := fun x hx ↦ by
        by_cases hxA : x ∈ A
        · refine ⟨hxA, fun hGFx ↦ hno ⟨x, hx, ?_⟩⟩
          dsimp only [f]
          split_ifs
          exact hGFx
        · exfalso
          refine hno ⟨x, hx, ?_⟩
          dsimp only [f]
          split_ifs
          rfl
      have hex_nonsingle : ∃ ℰ : {ℰ : Set U // IsMaxLowerClass J θ G ℰ},
          selectElem hcond2 ℰ ∈ E_M ∧ ℰ.1 ≠ {selectElem hcond2 ℰ} := by
        by_contra hall_single
        have hsingle : ∀ a ∈ E_M, IsMaxLowerClass J θ G {a} := fun a ha ↦ by
          rcases (hsubA a ha).1 with ⟨ℰ, rfl⟩
          have hEq : ℰ.1 = {selectElem hcond2 ℰ} := by
            by_contra hne
            exact hall_single ⟨ℰ, ha, hne⟩
          exact hEq ▸ ℰ.2
        rcases hcond3 E_M hEM hsingle with ⟨v, hv, hGFv⟩
        exact (hsubA v hv).2 hGFv
      rcases hex_nonsingle with ⟨ℰstar, hxstar_EM, hℰstar_ne⟩
      set xstar : U := selectElem hcond2 ℰstar
      have hxstar_ℰ : xstar ∈ ℰstar.1 := selectElem_mem hcond2 ℰstar
      have hnot_max_xstar : ¬ IsMaxUpperClass T θ F {xstar} :=
        not_isMaxUpperClass_singleton_selectElem hcond2 ℰstar hEM hxstar_EM
          (hsubA xstar hxstar_EM).2
      have hEM_ne : E_M ≠ {xstar} := fun hEq ↦ hnot_max_xstar (hEq ▸ hEM)
      rcases maxUpperClass_subset_or_subset_maxLowerClass_of_fix hID hθ hF hG hEM ℰstar.2
        ⟨xstar, hxstar_EM, hxstar_ℰ⟩ with hsub1 | hsub2
      · rcases exists_mem_ne_of_ne_singleton hxstar_EM hEM_ne with ⟨y, hyEM, hy_ne⟩
        have hyA : y ∈ A := (hsubA y hyEM).1
        have hy_eq : y = xstar :=
          (mem_range_selectElem_iff_of_mem hID hθ hG hcond2 ℰstar (hsub1 hyEM)).mp hyA
        exact hy_ne hy_eq
      · rcases exists_mem_ne_of_ne_singleton hxstar_ℰ hℰstar_ne with ⟨z, hzℰ, hz_ne⟩
        have hzA : z ∈ A := (hsubA z (hsub2 hzℰ)).1
        have hz_eq : z = xstar :=
          (mem_range_selectElem_iff_of_mem hID hθ hG hcond2 ℰstar hzℰ).mp hzA
        exact hz_ne hz_eq
    exact ⟨f, hffin, hF_eq.symm, hG_eq.symm⟩

/-- Reformulation of Theorem 5.1 in terms of `fuzzyRoughSetOf`:
$(G, F) = (\underline{\theta}_J(f), \overline{\theta}_T(f))$ for a finite-range $f$ iff conditions
(1)–(3) hold. -/
theorem mem_fuzzyRoughSets_finite_range_iff {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ)
    (hθfin : (Set.range (Function.uncurry θ)).Finite) {F G : U → I} :
    (∃ f : U → I, (Set.range f).Finite ∧ fuzzyRoughSetOf T J θ f = (G, F)) ↔
      (G ∈ lowerFix J θ ∧ F ∈ upperFix T θ ∧ G ≤ F ∧
        (Set.range F).Finite ∧ (Set.range G).Finite) ∧
      (∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
        ∃ u ∈ ℰ, G u = F u) ∧
      (∀ E, IsMaxUpperClass T θ F E → (∀ a ∈ E, IsMaxLowerClass J θ G {a}) →
        ∃ v ∈ E, G v = F v) := by
  rw [← exists_finite_range_eq_fuzzyApproxs_iff hID hθ hθfin]
  refine ⟨fun ⟨f, hf, hp⟩ ↦ ⟨f, hf, (Prod.mk.inj hp).2.symm, (Prod.mk.inj hp).1.symm⟩,
    fun ⟨f, hf, hF, hG⟩ ↦ ⟨f, hf, Prod.ext hG.symm hF.symm⟩⟩

/-- Finite-universe specialization of Theorem 5.1: when `U` is finite,
$(G, F) \in \mathcal{FR}(U, \theta)$ iff $G \in \mathrm{Fix}(\underline{\theta})$,
$F \in \mathrm{Fix}(\overline{\theta})$, $G \le F$, and conditions (2)–(3) hold. -/
theorem mem_fuzzyRoughSets_iff_of_finite [Finite U] {T : TNorm} {J : I → I → I}
    (hID : IsConditionID T J) {θ : U → U → I} (hθ : IsTSimilarity T θ) {F G : U → I} :
    (G, F) ∈ fuzzyRoughSets T J θ ↔
      G ∈ lowerFix J θ ∧ F ∈ upperFix T θ ∧ G ≤ F ∧
      (∀ ℰ, IsMaxLowerClass J θ G ℰ → (∀ a ∈ ℰ, IsMaxUpperClass T θ F {a}) →
        ∃ u ∈ ℰ, G u = F u) ∧
      (∀ E, IsMaxUpperClass T θ F E → (∀ a ∈ E, IsMaxLowerClass J θ G {a}) →
        ∃ v ∈ E, G v = F v) := by
  rw [mem_fuzzyRoughSets_iff]
  have hLHS : (∃ f : U → I, fuzzyRoughSetOf T J θ f = (G, F)) ↔
      ∃ f : U → I, (Set.range f).Finite ∧ fuzzyRoughSetOf T J θ f = (G, F) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨f, Set.finite_range f, hf⟩, fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩⟩
  rw [hLHS, mem_fuzzyRoughSets_finite_range_iff hID hθ (Set.finite_range _)]
  exact ⟨fun ⟨⟨hG, hF, hGF, _, _⟩, h2, h3⟩ ↦ ⟨hG, hF, hGF, h2, h3⟩,
    fun ⟨hG, hF, hGF, h2, h3⟩ ↦ ⟨⟨hG, hF, hGF, Set.finite_range F, Set.finite_range G⟩, h2, h3⟩⟩

end CharacterizationTheorem

section Example49

/-- The Kleene–Dienes implicator $\max(1 - x, y)$ equals the $S$-implicator
`anImplication SNorm.godel FuzzyNegation.standard` (`rough.tex:317–318, 1037`). -/
theorem kleeneDienesImplication_eq_anImplication :
    kleeneDienesImplication = anImplication SNorm.godel FuzzyNegation.standard := by
  funext x y
  rw [kleeneDienesImplication_apply, anImplication_apply, SNorm.godel_apply,
    FuzzyNegation.standard_apply]

/-- The Dubois–Prade / Kleene–Dienes operator triple
`(TNorm.godel, kleeneDienesImplication, FuzzyNegation.standard)` satisfies Condition `(C)`
(`rough.tex:1037, 1198–1200`). -/
theorem isConditionC_godel_kleeneDienes :
    IsConditionC TNorm.godel kleeneDienesImplication FuzzyNegation.standard := by
  rw [isConditionC_iff]
  refine ⟨rfl, fun x ↦ ?_, kleeneDienesImplication_eq_anImplication⟩
  rw [FuzzyNegation.standard_apply, FuzzyNegation.standard_apply, unitInterval.symm_symm]

/-- The fuzzy similarity relation $\theta$ on `Fin 6` ($0 = a, 1 = b, 2 = c, 3 = d, 4 = e, 5 = f$)
from Example 4.9, Figure 1 (`\label{fig:theta2}`, `rough.tex:878–911`). -/
noncomputable def exFactorRel : Fin 6 → Fin 6 → I
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 1
  | 0, 2 | 2, 0 | 1, 2 | 2, 1 => threeQuartersUnitInterval
  | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => quarterUnitInterval
  | 4, 5 | 5, 4 => halfUnitInterval
  | _, _ => 0

/-- The fuzzy set $h$ on `Fin 6` from Example 4.9, Table 1
(`\label{tab:fuzzy2}`, `rough.tex:913–924`). -/
noncomputable def exFactorSet : Fin 6 → I :=
  ![0, 1, quarterUnitInterval, halfUnitInterval, halfUnitInterval, threeQuartersUnitInterval]

/-- Upper approximation $F = \overline{\theta}(h)$ in Example 4.9 (`rough.tex:876, 919`). -/
noncomputable def exFactorUpper : Fin 6 → I :=
  fuzzyUpperApprox TNorm.godel exFactorRel exFactorSet

/-- Definitional unfolding of `exFactorUpper`. -/
lemma exFactorUpper_def :
    exFactorUpper = fuzzyUpperApprox TNorm.godel exFactorRel exFactorSet := by rfl

/-- Lower approximation $G = \underline{\theta}(h)$ in Example 4.9 (`rough.tex:876, 920`). -/
noncomputable def exFactorLower : Fin 6 → I :=
  fuzzyLowerApprox kleeneDienesImplication exFactorRel exFactorSet

/-- Definitional unfolding of `exFactorLower`. -/
lemma exFactorLower_def :
    exFactorLower = fuzzyLowerApprox kleeneDienesImplication exFactorRel exFactorSet := by rfl

private noncomputable def val5 : Fin 5 → I :=
  ![0, quarterUnitInterval, halfUnitInterval, threeQuartersUnitInterval, 1]

private lemma strictMono_val5 : StrictMono val5 := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;>
    · rw [← Subtype.coe_lt_coe]
      dsimp only [val5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [coe_quarterUnitInterval, coe_halfUnitInterval, coe_threeQuartersUnitInterval]

private def symmIdx : Fin 5 → Fin 5
  | 0 => 4
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | 4 => 0

private lemma symm_val5 (k : Fin 5) : σ (val5 k) = val5 (symmIdx k) := by
  fin_cases k <;>
    · apply Subtype.ext
      dsimp only [val5, symmIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
      norm_num [unitInterval.coe_symm_eq, coe_quarterUnitInterval, coe_halfUnitInterval,
        coe_threeQuartersUnitInterval]

private def relIdx : Fin 6 → Fin 6 → Fin 5
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 4
  | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 3
  | 0, 3 | 3, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => 1
  | 4, 5 | 5, 4 => 2
  | _, _ => 0

private def setIdx : Fin 6 → Fin 5 := ![0, 4, 1, 2, 2, 3]
private def upperIdx : Fin 6 → Fin 5 := ![4, 4, 3, 2, 2, 3]
private def lowerIdx : Fin 6 → Fin 5 := ![0, 0, 1, 2, 2, 2]

private lemma exFactorRel_eq_val5 (x y : Fin 6) : exFactorRel x y = val5 (relIdx x y) := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma exFactorSet_eq_val5 (x : Fin 6) : exFactorSet x = val5 (setIdx x) := by
  fin_cases x <;> rfl

/-- Figure 1 verification: `exFactorRel` is a fuzzy similarity relation. -/
theorem isSimilarity_exFactorRel : IsSimilarity exFactorRel := by
  rw [isSimilarity_iff, isTSimilarity_iff, isFuzzyReflexive_iff, isFuzzySymmetric_iff,
    isTTransitive_iff]
  have hrefl : ∀ x : Fin 6, relIdx x x = 4 := by decide
  have hsymm : ∀ x y : Fin 6, relIdx x y = relIdx y x := by decide
  have htrans : ∀ x y z : Fin 6, min (relIdx x y) (relIdx y z) ≤ relIdx x z := by decide
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [exFactorRel_eq_val5, hrefl x]; rfl
  · rw [exFactorRel_eq_val5, exFactorRel_eq_val5, hsymm x y]
  · rw [TNorm.godel_apply, exFactorRel_eq_val5, exFactorRel_eq_val5, exFactorRel_eq_val5,
      ← strictMono_val5.monotone.map_min, strictMono_val5.le_iff_le]
    exact htrans x y z

private lemma exFactorUpper_eq_val5 (x : Fin 6) : exFactorUpper x = val5 (upperIdx x) := by
  have hbound : ∀ x y : Fin 6, min (relIdx x y) (setIdx y) ≤ upperIdx x := by decide
  have hattain : ∀ x : Fin 6, ∃ y : Fin 6, min (relIdx x y) (setIdx y) = upperIdx x := by decide
  rw [exFactorUpper_def, fuzzyUpperApprox_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [TNorm.godel_apply, exFactorRel_eq_val5, exFactorSet_eq_val5,
      ← strictMono_val5.monotone.map_min, strictMono_val5.le_iff_le]
    exact hbound x y
  · rcases hattain x with ⟨y, hy⟩
    refine le_iSup_of_le y ?_
    rw [TNorm.godel_apply, exFactorRel_eq_val5, exFactorSet_eq_val5,
      ← strictMono_val5.monotone.map_min, hy]

private lemma exFactorLower_eq_val5 (x : Fin 6) : exFactorLower x = val5 (lowerIdx x) := by
  have hbound : ∀ x y : Fin 6, lowerIdx x ≤ max (symmIdx (relIdx x y)) (setIdx y) := by decide
  have hattain : ∀ x : Fin 6,
      ∃ y : Fin 6, max (symmIdx (relIdx x y)) (setIdx y) = lowerIdx x := by decide
  rw [exFactorLower_def, fuzzyLowerApprox_apply]
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · rcases hattain x with ⟨y, hy⟩
    refine iInf_le_of_le y ?_
    rw [kleeneDienesImplication_apply, exFactorRel_eq_val5, symm_val5, exFactorSet_eq_val5,
      ← strictMono_val5.monotone.map_max, hy]
  · rw [kleeneDienesImplication_apply, exFactorRel_eq_val5, symm_val5, exFactorSet_eq_val5,
      ← strictMono_val5.monotone.map_max, strictMono_val5.le_iff_le]
    exact hbound x y

/-- Table 1 verification (`\label{tab:fuzzy2}`, `rough.tex:919`):
$\overline{\theta}(h) = (1, 1, 0.75, 0.5, 0.5, 0.75)$. -/
theorem exFactor_upperApprox_eq :
    fuzzyUpperApprox TNorm.godel exFactorRel exFactorSet =
      ![1, 1, threeQuartersUnitInterval, halfUnitInterval, halfUnitInterval,
        threeQuartersUnitInterval] := by
  rw [← exFactorUpper_def]
  funext x
  rw [exFactorUpper_eq_val5]
  fin_cases x <;> rfl

/-- Table 1 verification (`\label{tab:fuzzy2}`, `rough.tex:920`):
$\underline{\theta}(h) = (0, 0, 0.25, 0.5, 0.5, 0.5)$. -/
theorem exFactor_lowerApprox_eq :
    fuzzyLowerApprox kleeneDienesImplication exFactorRel exFactorSet =
      ![0, 0, quarterUnitInterval, halfUnitInterval, halfUnitInterval, halfUnitInterval] := by
  rw [← exFactorLower_def]
  funext x
  rw [exFactorLower_eq_val5]
  fin_cases x <;> rfl

private lemma exFactorUpper_fix :
    fuzzyUpperApprox TNorm.godel exFactorRel exFactorUpper = exFactorUpper := by
  rw [exFactorUpper_def]
  exact isConditionC_godel_kleeneDienes.isConditionID.fuzzyUpperApprox_idem
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorSet

private lemma exFactorLower_fix :
    fuzzyLowerApprox kleeneDienesImplication exFactorRel exFactorLower = exFactorLower := by
  rw [exFactorLower_def]
  exact isConditionC_godel_kleeneDienes.isConditionID.fuzzyLowerApprox_idem
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorSet

private lemma upperQuasiorder_exFactor_iff_idx {x y : Fin 6} :
    upperQuasiorder TNorm.godel exFactorRel exFactorUpper x y ↔ upperIdx x ≤ relIdx x y := by
  rw [upperQuasiorder_iff_le_of_conditionC isConditionC_godel_kleeneDienes isSimilarity_exFactorRel
    exFactorUpper_fix, exFactorUpper_eq_val5, exFactorRel_eq_val5, strictMono_val5.le_iff_le]

private lemma lowerQuasiorder_exFactor_iff_idx {x y : Fin 6} :
    lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower x y ↔
      symmIdx (relIdx x y) ≤ lowerIdx x := by
  rw [lowerQuasiorder_iff_ge_neg_of_conditionC isConditionC_godel_kleeneDienes
    isSimilarity_exFactorRel exFactorLower_fix, FuzzyNegation.standard_apply, exFactorRel_eq_val5,
    symm_val5, exFactorLower_eq_val5, strictMono_val5.le_iff_le]

/-- Exact characterization of the upper quasiorder $R(F)$ in Example 4.9 (`\label{ex:factor}`,
repairing Figure 2 at vertex $3 = d$). -/
theorem upperQuasiorder_exFactor_iff {x y : Fin 6} :
    upperQuasiorder TNorm.godel exFactorRel exFactorUpper x y ↔
      x = y ∨ (x ∈ ({0, 1, 2} : Set (Fin 6)) ∧ y ∈ ({0, 1} : Set (Fin 6))) ∨
        (x = 4 ∧ y = 5) := by
  rw [upperQuasiorder_exFactor_iff_idx]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y
  decide

/-- Exact characterization of the lower quasiorder $\varrho(G)$ in Example 4.9 (`\label{ex:factor}`,
repairing Figure 2 at vertex $3 = d$). -/
theorem lowerQuasiorder_exFactor_iff {x y : Fin 6} :
    lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower x y ↔
      x = y ∨ (x ∈ ({0, 1, 2} : Set (Fin 6)) ∧ y ∈ ({0, 1} : Set (Fin 6))) ∨
        (x ∈ ({4, 5} : Set (Fin 6)) ∧ y ∈ ({4, 5} : Set (Fin 6))) := by
  rw [lowerQuasiorder_exFactor_iff_idx]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x y
  decide

private def upperClassSet : Fin 5 → Set (Fin 6)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {3}
  | 3 => {4}
  | 4 => {5}

private def upperRep : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]

private lemma upperClass_exFactor_eq (a : Fin 6) :
    upperClass TNorm.godel exFactorRel exFactorUpper a =
      match a with
      | 0 | 1 => {0, 1}
      | 2 => {2}
      | 3 => {3}
      | 4 => {4}
      | 5 => {5} := by
  fin_cases a <;>
    · ext x
      rw [mem_upperClass_iff, upperEquiv_iff, upperQuasiorder_exFactor_iff_idx,
        upperQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide

private lemma upperClass_upperRep (i : Fin 5) :
    upperClass TNorm.godel exFactorRel exFactorUpper (upperRep i) = upperClassSet i := by
  fin_cases i <;> exact upperClass_exFactor_eq _

private lemma upperClassSet_inj {i j : Fin 5} :
    upperClassSet i = upperClassSet j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem := (Set.ext_iff.mp h (upperRep i)).mp
  fin_cases i <;> fin_cases j <;> simp [upperClassSet, upperRep] at hmem ⊢

/-- Equivalence classes $U / E(F) = \{E_1, E_2, E_3, E_4, E_5\}$ in Example 4.9
(`rough.tex:988–1004`), where $E_1 = \{0, 1\}$, $E_2 = \{2\}$, $E_3 = \{3\}$, $E_4 = \{4\}$, and
$E_5 = \{5\}$. -/
theorem upperClasses_exFactor :
    upperClasses TNorm.godel exFactorRel exFactorUpper = {{0, 1}, {2}, {3}, {4}, {5}} := by
  ext E
  rw [mem_upperClasses_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp [upperClass_exFactor_eq]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, upperClass_exFactor_eq 0⟩
    · exact ⟨2, upperClass_exFactor_eq 2⟩
    · exact ⟨3, upperClass_exFactor_eq 3⟩
    · exact ⟨4, upperClass_exFactor_eq 4⟩
    · exact ⟨5, upperClass_exFactor_eq 5⟩

/-- Factor-set partial order $\le_{R(F)}$ on $U / E(F)$ in Example 4.9 (`\label{ex:factor}`,
repairing the Hasse diagram in Figure 2 so that $E_3 = \{3\}$ is isolated while $E_2 < E_1$ and
$E_4 < E_5$). -/
theorem upperFactorLE_exFactor_iff {E₁ E₂ : Set (Fin 6)}
    (hE₁ : E₁ ∈ upperClasses TNorm.godel exFactorRel exFactorUpper)
    (hE₂ : E₂ ∈ upperClasses TNorm.godel exFactorRel exFactorUpper) :
    upperFactorLE TNorm.godel exFactorRel exFactorUpper E₁ E₂ ↔
      E₁ = E₂ ∨ (E₁ = {2} ∧ E₂ = {0, 1}) ∨ (E₁ = {4} ∧ E₂ = {5}) := by
  have hp := isPreorder_upperQuasiorder_of_fix TNorm.godel
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorUpper_fix
  have hmem_idx : ∀ {E : Set (Fin 6)},
      E ∈ upperClasses TNorm.godel exFactorRel exFactorUpper →
        ∃ i : Fin 5, E = upperClassSet i := by
    intro E hE
    rw [upperClasses_exFactor] at hE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  rcases hmem_idx hE₁ with ⟨i, rfl⟩
  rcases hmem_idx hE₂ with ⟨j, rfl⟩
  have hLHS : upperFactorLE TNorm.godel exFactorRel exFactorUpper
      (upperClassSet i) (upperClassSet j) ↔
      upperIdx (upperRep i) ≤ relIdx (upperRep i) (upperRep j) := by
    rw [← upperClass_upperRep i, ← upperClass_upperRep j]
    refine ⟨fun h ↦ upperQuasiorder_exFactor_iff_idx.mp
        ((upperFactorLE_iff_forall hp (mem_upperClasses_iff.mpr ⟨upperRep i, rfl⟩)
          (mem_upperClasses_iff.mpr ⟨upperRep j, rfl⟩)).mp h
          _ (mem_upperClass_self ⟨hp.refl⟩ _) _ (mem_upperClass_self ⟨hp.refl⟩ _)),
      fun h ↦ upperFactorLE_iff.mpr ⟨upperRep i, mem_upperClass_self ⟨hp.refl⟩ _,
        upperRep j, mem_upperClass_self ⟨hp.refl⟩ _, upperQuasiorder_exFactor_iff_idx.mpr h⟩⟩
  change _ ↔ upperClassSet i = upperClassSet j ∨
    (upperClassSet i = upperClassSet 1 ∧ upperClassSet j = upperClassSet 0) ∨
    (upperClassSet i = upperClassSet 3 ∧ upperClassSet j = upperClassSet 4)
  rw [hLHS, upperClassSet_inj, upperClassSet_inj, upperClassSet_inj, upperClassSet_inj,
    upperClassSet_inj]
  clear hE₁ hE₂ hLHS
  revert i j; decide

private def lowerClassSet : Fin 4 → Set (Fin 6)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {3}
  | 3 => {4, 5}

private def lowerRep : Fin 4 → Fin 6 := ![0, 2, 3, 4]

private lemma lowerClass_exFactor_eq (a : Fin 6) :
    lowerClass kleeneDienesImplication exFactorRel exFactorLower a =
      match a with
      | 0 | 1 => {0, 1}
      | 2 => {2}
      | 3 => {3}
      | 4 | 5 => {4, 5} := by
  fin_cases a <;>
    · ext x
      rw [mem_lowerClass_iff, lowerEquiv_iff, lowerQuasiorder_exFactor_iff_idx,
        lowerQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x; decide

private lemma lowerClass_lowerRep (i : Fin 4) :
    lowerClass kleeneDienesImplication exFactorRel exFactorLower (lowerRep i) =
      lowerClassSet i := by
  fin_cases i <;> exact lowerClass_exFactor_eq _

private lemma lowerClassSet_inj {i j : Fin 4} :
    lowerClassSet i = lowerClassSet j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem := (Set.ext_iff.mp h (lowerRep i)).mp
  fin_cases i <;> fin_cases j <;> simp [lowerClassSet, lowerRep] at hmem ⊢

/-- Equivalence classes $U / \varepsilon(G) = \{\mathcal{E}_1, \mathcal{E}_2, \mathcal{E}_3,
\mathcal{E}_4\}$ in Example 4.9 (`rough.tex:983–998`), where $\mathcal{E}_1 = \{0, 1\}$,
$\mathcal{E}_2 = \{2\}$, $\mathcal{E}_3 = \{3\}$, and $\mathcal{E}_4 = \{4, 5\}$. -/
theorem lowerClasses_exFactor :
    lowerClasses kleeneDienesImplication exFactorRel exFactorLower =
      {{0, 1}, {2}, {3}, {4, 5}} := by
  ext ℰ
  rw [mem_lowerClasses_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp [lowerClass_exFactor_eq]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, lowerClass_exFactor_eq 0⟩
    · exact ⟨2, lowerClass_exFactor_eq 2⟩
    · exact ⟨3, lowerClass_exFactor_eq 3⟩
    · exact ⟨4, lowerClass_exFactor_eq 4⟩

/-- Factor-set partial order $\le_{\varrho(G)}$ on $U / \varepsilon(G)$ in Example 4.9
(`\label{ex:factor}`, repairing the Hasse diagram in Figure 2 so that $\mathcal{E}_3 = \{3\}$ and
$\mathcal{E}_4 = \{4, 5\}$ are isolated while $\mathcal{E}_2 < \mathcal{E}_1$). -/
theorem lowerFactorLE_exFactor_iff {ℰ₁ ℰ₂ : Set (Fin 6)}
    (hℰ₁ : ℰ₁ ∈ lowerClasses kleeneDienesImplication exFactorRel exFactorLower)
    (hℰ₂ : ℰ₂ ∈ lowerClasses kleeneDienesImplication exFactorRel exFactorLower) :
    lowerFactorLE kleeneDienesImplication exFactorRel exFactorLower ℰ₁ ℰ₂ ↔
      ℰ₁ = ℰ₂ ∨ (ℰ₁ = {2} ∧ ℰ₂ = {0, 1}) := by
  have hp := isPreorder_lowerQuasiorder_of_fix isConditionC_godel_kleeneDienes.isConditionID
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorLower_fix
  have hmem_idx : ∀ {ℰ : Set (Fin 6)},
      ℰ ∈ lowerClasses kleeneDienesImplication exFactorRel exFactorLower →
        ∃ i : Fin 4, ℰ = lowerClassSet i := by
    intro ℰ hℰ
    rw [lowerClasses_exFactor] at hℰ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hℰ
    rcases hℰ with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  rcases hmem_idx hℰ₁ with ⟨i, rfl⟩
  rcases hmem_idx hℰ₂ with ⟨j, rfl⟩
  have hLHS : lowerFactorLE kleeneDienesImplication exFactorRel exFactorLower
      (lowerClassSet i) (lowerClassSet j) ↔
      symmIdx (relIdx (lowerRep i) (lowerRep j)) ≤ lowerIdx (lowerRep i) := by
    rw [← lowerClass_lowerRep i, ← lowerClass_lowerRep j]
    refine ⟨fun h ↦ lowerQuasiorder_exFactor_iff_idx.mp
        ((lowerFactorLE_iff_forall hp (mem_lowerClasses_iff.mpr ⟨lowerRep i, rfl⟩)
          (mem_lowerClasses_iff.mpr ⟨lowerRep j, rfl⟩)).mp h
          _ (mem_lowerClass_self ⟨hp.refl⟩ _) _ (mem_lowerClass_self ⟨hp.refl⟩ _)),
      fun h ↦ lowerFactorLE_iff.mpr ⟨lowerRep i, mem_lowerClass_self ⟨hp.refl⟩ _,
        lowerRep j, mem_lowerClass_self ⟨hp.refl⟩ _, lowerQuasiorder_exFactor_iff_idx.mpr h⟩⟩
  change _ ↔ lowerClassSet i = lowerClassSet j ∨
    (lowerClassSet i = lowerClassSet 1 ∧ lowerClassSet j = lowerClassSet 0)
  rw [hLHS, lowerClassSet_inj, lowerClassSet_inj, lowerClassSet_inj]
  clear hℰ₁ hℰ₂ hLHS
  revert i j; decide

/-- Erratum verification for Figure 2 (`\label{fig:factor2}`, `rough.tex:965–967`): vertex $3 = d$
is not $R(F)$-related to any $y \in \{0, 1, 2\} = \{a, b, c\}$ because
$F(d) = 0.5 > 0.25 = \theta(d, y)$. -/
theorem not_upperQuasiorder_exFactor_three :
    ∀ y ∈ ({0, 1, 2} : Set (Fin 6)),
      ¬ upperQuasiorder TNorm.godel exFactorRel exFactorUpper 3 y := by
  intro y hy
  rw [upperQuasiorder_exFactor_iff_idx]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> decide

/-- In particular, $(d, c) \notin R(F)$ and $E_3 \not\le_{R(F)} E_2$ in Example 4.9, refuting the
edge $E_3 < E_2$ in Figure 2 (`rough.tex:1017, 1028`). -/
theorem not_upperQuasiorder_exFactor_three_two :
    ¬ upperQuasiorder TNorm.godel exFactorRel exFactorUpper 3 2 ∧
      ¬ upperFactorLE TNorm.godel exFactorRel exFactorUpper {3} {2} := by
  have hnot : ¬ upperQuasiorder TNorm.godel exFactorRel exFactorUpper 3 2 :=
    not_upperQuasiorder_exFactor_three 2 (by simp)
  refine ⟨hnot, ?_⟩
  rw [upperFactorLE_iff]
  rintro ⟨a₁, ha₁, a₂, ha₂, hq⟩
  rw [Set.mem_singleton_iff.mp ha₁, Set.mem_singleton_iff.mp ha₂] at hq
  exact hnot hq

/-- Erratum verification for Figure 2 (`\label{fig:factor2}`, `rough.tex:956–958`): vertex $3 = d$
is not $\varrho(G)$-related to any $y \in \{0, 1, 2\} = \{a, b, c\}$ because
$G(d) = 0.5 < 0.75 = 1 - \theta(d, y)$. -/
theorem not_lowerQuasiorder_exFactor_three :
    ∀ y ∈ ({0, 1, 2} : Set (Fin 6)),
      ¬ lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower 3 y := by
  intro y hy
  rw [lowerQuasiorder_exFactor_iff_idx]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> decide

/-- In particular, $(d, c) \notin \varrho(G)$ and $\mathcal{E}_3 \not\le_{\varrho(G)} \mathcal{E}_2$
in Example 4.9, refuting the edge $\mathcal{E}_3 < \mathcal{E}_2$ in Figure 2
(`rough.tex:1005, 1014`). -/
theorem not_lowerQuasiorder_exFactor_three_two :
    ¬ lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower 3 2 ∧
      ¬ lowerFactorLE kleeneDienesImplication exFactorRel exFactorLower {3} {2} := by
  have hnot : ¬ lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower 3 2 :=
    not_lowerQuasiorder_exFactor_three 2 (by simp)
  refine ⟨hnot, ?_⟩
  rw [lowerFactorLE_iff]
  rintro ⟨b₁, hb₁, b₂, hb₂, hq⟩
  rw [Set.mem_singleton_iff.mp hb₁, Set.mem_singleton_iff.mp hb₂] at hq
  exact hnot hq

/-- Maximal $E(F)$ classes in Example 4.9 (`\label{ex:factor}`, repairing `rough.tex:1036`): the
maximal classes are $E_1 = \{0, 1\}$, $E_3 = \{3\}$, and $E_5 = \{5\}$. -/
theorem isMaxUpperClass_exFactor_iff {E : Set (Fin 6)} :
    IsMaxUpperClass TNorm.godel exFactorRel exFactorUpper E ↔
      E = {0, 1} ∨ E = {3} ∨ E = {5} := by
  have hp := isPreorder_upperQuasiorder_of_fix TNorm.godel
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorUpper_fix
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hE : E ∈ upperClasses TNorm.godel exFactorRel exFactorUpper :=
      (isMaxUpperClass_iff.mp hmax).1
    have hall := (isMaxUpperClass_iff_forall_notMem hp hE).mp hmax
    rw [upperClasses_exFactor] at hE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have h20 : upperQuasiorder TNorm.godel exFactorRel exFactorUpper 2 0 := by
        rw [upperQuasiorder_exFactor_iff_idx]; decide
      exact hall 2 (by simp) 0 (by simp) h20
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have h45 : upperQuasiorder TNorm.godel exFactorRel exFactorUpper 4 5 := by
        rw [upperQuasiorder_exFactor_iff_idx]; decide
      exact hall 4 (by simp) 5 (by simp) h45
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · have hE : ({0, 1} : Set (Fin 6)) ∈ upperClasses TNorm.godel exFactorRel exFactorUpper := by
        rw [upperClasses_exFactor]; simp
      rw [isMaxUpperClass_iff_forall_notMem hp hE]
      intro a ha z hz
      rw [upperQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide
    · have hE : ({3} : Set (Fin 6)) ∈ upperClasses TNorm.godel exFactorRel exFactorUpper := by
        rw [upperClasses_exFactor]; simp
      rw [isMaxUpperClass_iff_forall_notMem hp hE]
      intro a ha z hz
      rw [upperQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide
    · have hE : ({5} : Set (Fin 6)) ∈ upperClasses TNorm.godel exFactorRel exFactorUpper := by
        rw [upperClasses_exFactor]; simp
      rw [isMaxUpperClass_iff_forall_notMem hp hE]
      intro a ha z hz
      rw [upperQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide

/-- Maximal $\varepsilon(G)$ classes in Example 4.9 (`\label{ex:factor}`, repairing
`rough.tex:1036`): the maximal classes are $\mathcal{E}_1 = \{0, 1\}$, $\mathcal{E}_3 = \{3\}$, and
$\mathcal{E}_4 = \{4, 5\}$. -/
theorem isMaxLowerClass_exFactor_iff {ℰ : Set (Fin 6)} :
    IsMaxLowerClass kleeneDienesImplication exFactorRel exFactorLower ℰ ↔
      ℰ = {0, 1} ∨ ℰ = {3} ∨ ℰ = {4, 5} := by
  have hp := isPreorder_lowerQuasiorder_of_fix isConditionC_godel_kleeneDienes.isConditionID
    (isSimilarity_exFactorRel.isTQuasiorder TNorm.godel) exFactorLower_fix
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hℰ : ℰ ∈ lowerClasses kleeneDienesImplication exFactorRel exFactorLower :=
      (isMaxLowerClass_iff.mp hmax).1
    have hall := (isMaxLowerClass_iff_forall_notMem hp hℰ).mp hmax
    rw [lowerClasses_exFactor] at hℰ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hℰ
    rcases hℰ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have h20 : lowerQuasiorder kleeneDienesImplication exFactorRel exFactorLower 2 0 := by
        rw [lowerQuasiorder_exFactor_iff_idx]; decide
      exact hall 2 (by simp) 0 (by simp) h20
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · have hℰ : ({0, 1} : Set (Fin 6)) ∈
          lowerClasses kleeneDienesImplication exFactorRel exFactorLower := by
        rw [lowerClasses_exFactor]; simp
      rw [isMaxLowerClass_iff_forall_notMem hp hℰ]
      intro a ha z hz
      rw [lowerQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide
    · have hℰ : ({3} : Set (Fin 6)) ∈
          lowerClasses kleeneDienesImplication exFactorRel exFactorLower := by
        rw [lowerClasses_exFactor]; simp
      rw [isMaxLowerClass_iff_forall_notMem hp hℰ]
      intro a ha z hz
      rw [lowerQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide
    · have hℰ : ({4, 5} : Set (Fin 6)) ∈
          lowerClasses kleeneDienesImplication exFactorRel exFactorLower := by
        rw [lowerClasses_exFactor]; simp
      rw [isMaxLowerClass_iff_forall_notMem hp hℰ]
      intro a ha z hz
      rw [lowerQuasiorder_exFactor_iff_idx]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hz
      revert a z ha hz; decide

/-- Concrete witness for the remark on `rough.tex:1068–1071`: for the Gödel t-norm and the
Kleene–Dienes $S$-implicator over the similarity relation `exFactorRel`,
$\mathrm{Fix}(\underline{\theta}) \ne \mathrm{Fix}(\overline{\theta})$. -/
theorem exFactor_lowerFix_ne_upperFix :
    lowerFix kleeneDienesImplication exFactorRel ≠ upperFix TNorm.godel exFactorRel := by
  intro hEq
  have hmemU : exFactorUpper ∈ upperFix TNorm.godel exFactorRel :=
    mem_upperFix_iff.mpr exFactorUpper_fix
  have hmemL : fuzzyLowerApprox kleeneDienesImplication exFactorRel exFactorUpper =
      exFactorUpper :=
    mem_lowerFix_iff.mp (hEq ▸ hmemU)
  have hle : exFactorUpper 0 ≤
      kleeneDienesImplication (exFactorRel 0 2) (exFactorUpper 2) :=
    le_imp_of_fuzzyLowerApprox_eq hmemL 0 2
  rw [kleeneDienesImplication_apply, exFactorRel_eq_val5, symm_val5, exFactorUpper_eq_val5,
    exFactorUpper_eq_val5, ← strictMono_val5.monotone.map_max, strictMono_val5.le_iff_le] at hle
  exact absurd hle (by decide)

end Example49

end Papers.arxiv_2309_04280
