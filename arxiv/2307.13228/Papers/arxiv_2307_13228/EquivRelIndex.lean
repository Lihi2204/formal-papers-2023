module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.IndexOfRigidity
public import Mathlib.ModelTheory.Graph

/-!
# Variations of Rigidity: Equivalence-Relation Indexes, Transitive Theories, and Realization

Index of rigidity classifications, statement-discrepancy counterexamples, and sharp repaired
characterizations for equivalence-relation structures (`Example 3.2(2)`, `\label{ind_rig}`
item 2), indexes of rigidity for automorphism-transitive structures (including polygonometries)
and models of `1`-transitive theories (`Example 3.2(3)`, `\label{ind_rig}` item 3), and
realization of every value in `ℕ∞` (`ω + 1`) as the index of rigidity of a first-order structure
(`Proposition 3.3`), formalizing Section 3 (`main.tex:755-792`) of
S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`, under standard Lean axioms.

## Main declarations

- Equivalence-relation structures and complete `1`-types (`Example 3.2(2)`):
  `setoidStructure`, `setoidStructure_relMap`, `equivClass`, `classSizeUnion`,
  `exists_aut_setoid_of_card_eq`, `sameTypeOver_setoid_of_card_eq`,
  `exists_aut_setoid_of_encard_eq_coe`, `sameTypeOver_setoid_of_mem_classSizeUnion`,
  `definable₁_classSizeUnion`, `sameTypeOver_setoid_eq_classSizeUnion`, `mem_acl_setoid_iff`,
  `rigidityIndex_setoid_eq_sSup`.
- Sharp equivalence-relation index classifications and sufficient conditions:
  `rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite`,
  `rigidityIndex_setoid_eq_zero_of_forall_infinite`,
  `rigidityIndex_setoid_eq_one_iff`,
  `rigidityIndex_setoid_eq_one_of_dcl_nonempty`,
  `rigidityIndex_setoid_lt_top_iff`,
  `rigidityIndex_setoid_eq_top_iff`,
  `rigidityIndex_setoid_lt_top_of_bdd_finite_classes`.
- Counterexamples and full `ℕ∞` realization in equivalence-relation structures:
  `natProdFinSetoid`, `rigidityIndex_natProdFin_eq_zero`,
  `unboundedClassesSetoid`, `rigidityIndex_unboundedClasses_eq_zero`,
  `unitSumPairsSetoid`, `rigidityIndex_unitSumPairs_eq_one`,
  `finSumInfClassesSetoid`, `rigidityIndex_finSumInfClasses`,
  `sigmaFinSetoid`, `rigidityIndex_sigmaFinSetoid`.
- Transitive theories, automorphism-transitive structures, and Proposition 3.3:
  `sameTypeOver_empty_of_subsingleton_completeType`, `sameTypeOver_empty_of_aut_transitive`,
  `rigidityIndex_eq_zero_of_infinite_of_sameTypeOver_empty`,
  `rigidityIndex_eq_encard_univ_of_finite_of_sameTypeOver_empty`,
  `rigidityIndex_eq_natCard_of_finite_of_sameTypeOver_empty`,
  `rigidityIndex_eq_zero_iff_infinite_of_sameTypeOver_empty`,
  `rigidityIndex_eq_zero_iff_infinite_of_aut_transitive`,
  `rigidityIndex_eq_natCard_of_finite_of_aut_transitive`,
  `rigidityIndex_eq_zero_of_infinite_of_subsingleton_completeType`,
  `rigidityIndex_eq_natCard_of_finite_of_subsingleton_completeType`,
  `exists_infinite_equivRelStructure_rigidityIndex_eq`, `exists_structure_rigidityIndex_eq`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 3
  (`main.tex:755-792`), Example 3.2(2)–(3) (`\label{ind_rig}`, items 2–3), and Proposition 3.3.

## Formalization Notes

- Example 3.2(2) (`main.tex:755-764`): in a pure equivalence-relation structure `(M, E)`, an
  element `x` lies in `acl(∅)` iff `x` belongs to a finite `E`-class of some size `m ≥ 1` **and**
  only finitely many `E`-classes have size `m` (`mem_acl_setoid_iff`). Consequently:
  1. Infinitely many `E`-classes of exact finite size `n ≥ 1` (`natProdFinSetoid n` on
     `ℕ × Fin n`) yield `rigidityIndex = 0 ≠ n` (`rigidityIndex_natProdFin_eq_zero`), refuting
     both the "only if" direction of "`ind_rig(M) = 0` iff there are no finite `E`-classes" and
     the claim that infinitely many `E`-classes of size `n` realize `ind_rig(M) = n` (instead, one
     `E`-class of size `n` together with infinitely many infinite `E`-classes realizes `n`, see
     `rigidityIndex_finSumInfClasses`).
  2. One singleton `E`-class together with infinitely many `2`-element `E`-classes
     (`unitSumPairsSetoid` on `Unit ⊕ (ℕ × Fin 2)`) satisfies `(dcl ∅).Nonempty` and
     `rigidityIndex = 1` despite having finite `E`-classes of size `2`
     (`rigidityIndex_unitSumPairs_eq_one`).
  3. Countably many `E`-classes of each finite size `k + 1` (`unboundedClassesSetoid` on
     `Σ k : ℕ, ℕ × Fin (k + 1)`) has only finite `E`-classes of unbounded sizes yet satisfies
     `rigidityIndex = 0 < ⊤` (`rigidityIndex_unboundedClasses_eq_zero`).
  Restricting each condition to finite class sizes `m ≥ 1` whose union `classSizeUnion s m` is
  nonempty and finite yields exact `↔` characterizations
  (`rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite`,
  `rigidityIndex_setoid_eq_one_iff`, `rigidityIndex_setoid_lt_top_iff`,
  `rigidityIndex_setoid_eq_top_iff`).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Example 3.2(2): Equivalence-Relation Structures and Sharp Index Classifications -/

section EquivalenceRelationStructures

universe w

/-- First-order `Language.graph`-structure on `M` interpreting `Language.adj` as
`(s : Setoid M)`. -/
@[instance_reducible]
def setoidStructure {M : Type w} (s : Setoid M) : Language.graph.Structure M where
  RelMap | .adj, x => s.r (x 0) (x 1)

@[simp, grind =] theorem setoidStructure_relMap {M : Type w} (s : Setoid M) (x : Fin 2 → M) :
    @Structure.RelMap Language.graph M (setoidStructure s) 2 Language.adj x ↔
      s.r (x 0) (x 1) := by
  rfl

/-- The `s`-equivalence class `{y : M | s.r x y}` of `x : M`. -/
def equivClass {M : Type w} (s : Setoid M) (x : M) : Set M := {y : M | s.r x y}

theorem equivClass_def {M : Type w} (s : Setoid M) (x : M) :
    equivClass s x = {y : M | s.r x y} := by rfl

@[simp, grind =] theorem mem_equivClass_iff {M : Type w} (s : Setoid M) (x y : M) :
    y ∈ equivClass s x ↔ s.r x y := by rfl

/-- Every element belongs to its own `s`-equivalence class. -/
theorem self_mem_equivClass {M : Type w} (s : Setoid M) (x : M) : x ∈ equivClass s x := s.refl x

/-- Related elements have identical `s`-equivalence classes. -/
theorem equivClass_eq_of_rel {M : Type w} (s : Setoid M) {x y : M} (hxy : s.r x y) :
    equivClass s x = equivClass s y :=
  Set.ext fun _ ↦ ⟨fun hxz ↦ s.trans (s.symm hxy) hxz, fun hyz ↦ s.trans hxy hyz⟩

/-- The union `{x : M | (equivClass s x).encard = m}` of all `s`-equivalence classes of finite
size `m : ℕ`. -/
def classSizeUnion {M : Type w} (s : Setoid M) (m : ℕ) : Set M :=
  {x : M | (equivClass s x).encard = m}

theorem classSizeUnion_def {M : Type w} (s : Setoid M) (m : ℕ) :
    classSizeUnion s m = {x : M | (equivClass s x).encard = m} := by rfl

@[simp, grind =] theorem mem_classSizeUnion_iff {M : Type w} (s : Setoid M) (m : ℕ) (x : M) :
    x ∈ classSizeUnion s m ↔ (equivClass s x).encard = m := by rfl

/-- No equivalence class is empty, so `classSizeUnion s 0 = ∅`. -/
@[simp] theorem classSizeUnion_zero {M : Type w} (s : Setoid M) : classSizeUnion s 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h1 := Set.one_le_encard_iff_nonempty.mpr ⟨x, self_mem_equivClass s x⟩
  rw [mem_classSizeUnion_iff, Nat.cast_zero] at hx
  exact absurd (hx ▸ h1 : (1 : ℕ∞) ≤ 0) (by decide)

private lemma equivClass_subset_classSizeUnion {M : Type w} (s : Setoid M) {m : ℕ} {x : M}
    (hx : x ∈ classSizeUnion s m) : equivClass s x ⊆ classSizeUnion s m := fun _ hy ↦ by
  rw [mem_classSizeUnion_iff, ← equivClass_eq_of_rel s hy]
  exact mem_classSizeUnion_iff s m x |>.mp hx

private lemma exists_aut_setoid_of_rel {M : Type w} (s : Setoid M) {x₁ x₂ : M} (h12 : s.r x₁ x₂) :
    ∃ f : @Language.Equiv Language.graph M M (setoidStructure s) (setoidStructure s),
      @Language.Equiv.toEquiv Language.graph M M (setoidStructure s) (setoidStructure s) f x₁ =
        x₂ := by
  let _ : Language.graph.Structure M := setoidStructure s
  classical
  have hself : ∀ z : M, s.r (_root_.Equiv.swap x₁ x₂ z) z := fun z ↦ by
    by_cases hz1 : z = x₁
    · rw [hz1, _root_.Equiv.swap_apply_left]; exact s.symm h12
    · by_cases hz2 : z = x₂
      · rw [hz2, _root_.Equiv.swap_apply_right]; exact h12
      · rw [_root_.Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  exact ⟨{
    toEquiv := _root_.Equiv.swap x₁ x₂
    map_fun' := fun {_} f _ ↦ Empty.elim f
    map_rel' := fun {k} r u ↦ match k, r with
      | 2, .adj =>
        ⟨fun h ↦ s.trans (s.symm (hself (u 0))) (s.trans h (hself (u 1))),
          fun h ↦ s.trans (hself (u 0)) (s.trans h (s.symm (hself (u 1))))⟩ },
    _root_.Equiv.swap_apply_left x₁ x₂⟩

/-- Whenever the equivalence classes of `x₁` and `x₂` have equal cardinalities, there exists a
`Language.graph`-automorphism of `(M, setoidStructure s)` mapping `x₁` to `x₂`. -/
theorem exists_aut_setoid_of_card_eq {M : Type w} (s : Setoid M) {x₁ x₂ : M}
    (hcard : #(equivClass s x₁) = #(equivClass s x₂)) :
    ∃ f : @Language.Equiv Language.graph M M (setoidStructure s) (setoidStructure s),
      @Language.Equiv.toEquiv Language.graph M M (setoidStructure s) (setoidStructure s) f x₁ =
        x₂ := by
  let _ : Language.graph.Structure M := setoidStructure s
  classical
  by_cases h12 : s.r x₁ x₂
  · exact exists_aut_setoid_of_rel s h12
  · obtain ⟨e₀⟩ := Cardinal.eq.mp hcard
    let c₁ : ↥(equivClass s x₁) := ⟨x₁, self_mem_equivClass s x₁⟩
    let c₂ : ↥(equivClass s x₂) := ⟨x₂, self_mem_equivClass s x₂⟩
    let e : ↥(equivClass s x₁) ≃ ↥(equivClass s x₂) := e₀.trans (_root_.Equiv.swap (e₀ c₁) c₂)
    have he_c₁ : e c₁ = c₂ := _root_.Equiv.swap_apply_left (e₀ c₁) c₂
    have hdisj : ∀ z : M, z ∈ equivClass s x₁ → z ∈ equivClass s x₂ → False :=
      fun _ hz1 hz2 ↦ h12 (s.trans (mem_equivClass_iff s x₁ _ |>.mp hz1)
        (s.symm (mem_equivClass_iff s x₂ _ |>.mp hz2)))
    let σ : M → M := fun z ↦
      if hz1 : z ∈ equivClass s x₁ then (e ⟨z, hz1⟩).1
      else if hz2 : z ∈ equivClass s x₂ then (e.symm ⟨z, hz2⟩).1
      else z
    have hσ1 : ∀ (z : M) (hz1 : z ∈ equivClass s x₁), σ z = (e ⟨z, hz1⟩).1 := fun _ _ ↦ by
      dsimp only [σ]; split_ifs; rfl
    have hσ2 : ∀ (z : M) (hz2 : z ∈ equivClass s x₂), σ z = (e.symm ⟨z, hz2⟩).1 := fun z hz2 ↦ by
      dsimp only [σ]; split_ifs with hz1 <;> [exact (hdisj z hz1 hz2).elim; rfl]
    have hσ0 : ∀ z : M, z ∉ equivClass s x₁ → z ∉ equivClass s x₂ → σ z = z := fun _ _ _ ↦ by
      dsimp only [σ]; split_ifs; rfl
    have hinv : Function.Involutive σ := fun z ↦ by
      by_cases hz1 : z ∈ equivClass s x₁
      · rw [hσ1 z hz1, hσ2 _ (e ⟨z, hz1⟩).2]
        exact congr_arg Subtype.val (e.symm_apply_apply ⟨z, hz1⟩)
      · by_cases hz2 : z ∈ equivClass s x₂
        · rw [hσ2 z hz2, hσ1 _ (e.symm ⟨z, hz2⟩).2]
          exact congr_arg Subtype.val (e.apply_symm_apply ⟨z, hz2⟩)
        · rw [hσ0 z hz1 hz2, hσ0 z hz1 hz2]
    have hpres : ∀ a b : M, s.r a b → s.r (σ a) (σ b) := fun a b hab ↦ by
      by_cases ha1 : a ∈ equivClass s x₁
      · have hb1 : b ∈ equivClass s x₁ :=
          (mem_equivClass_iff s x₁ b).mpr (s.trans ((mem_equivClass_iff s x₁ a).mp ha1) hab)
        rw [hσ1 a ha1, hσ1 b hb1]
        exact s.trans (s.symm ((mem_equivClass_iff s x₂ _).mp (e ⟨a, ha1⟩).2))
          ((mem_equivClass_iff s x₂ _).mp (e ⟨b, hb1⟩).2)
      · by_cases ha2 : a ∈ equivClass s x₂
        · have hb2 : b ∈ equivClass s x₂ :=
            (mem_equivClass_iff s x₂ b).mpr (s.trans ((mem_equivClass_iff s x₂ a).mp ha2) hab)
          rw [hσ2 a ha2, hσ2 b hb2]
          exact s.trans (s.symm ((mem_equivClass_iff s x₁ _).mp (e.symm ⟨a, ha2⟩).2))
            ((mem_equivClass_iff s x₁ _).mp (e.symm ⟨b, hb2⟩).2)
        · rw [hσ0 a ha1 ha2, hσ0 b
            (fun hb ↦ ha1 ((mem_equivClass_iff s x₁ a).mpr
              (s.trans ((mem_equivClass_iff s x₁ b).mp hb) (s.symm hab))))
            (fun hb ↦ ha2 ((mem_equivClass_iff s x₂ a).mpr
              (s.trans ((mem_equivClass_iff s x₂ b).mp hb) (s.symm hab))))]
          exact hab
    exact ⟨{
      toEquiv := hinv.toPerm
      map_fun' := fun {_} f _ ↦ Empty.elim f
      map_rel' := fun {k} r u ↦ match k, r with
        | 2, .adj =>
          ⟨fun h ↦ by
              have h' := hpres (σ (u 0)) (σ (u 1)) h
              rwa [hinv (u 0), hinv (u 1)] at h',
            fun h ↦ hpres (u 0) (u 1) h⟩ },
      (hσ1 x₁ (self_mem_equivClass s x₁)).trans (congr_arg Subtype.val he_c₁)⟩

/-- Whenever the equivalence classes of `x₁` and `x₂` have equal cardinalities, `x₁` and `x₂`
satisfy `SameTypeOver ∅ x₁ x₂`. -/
theorem sameTypeOver_setoid_of_card_eq {M : Type w} (s : Setoid M) {x₁ x₂ : M}
    (hcard : #(equivClass s x₁) = #(equivClass s x₂)) :
    @SameTypeOver Language.graph M (setoidStructure s) ∅ x₁ x₂ := by
  let _ : Language.graph.Structure M := setoidStructure s
  obtain ⟨f, hf⟩ := exists_aut_setoid_of_card_eq s hcard
  have hf' : f x₁ = x₂ := hf
  exact hf' ▸ sameTypeOver_empty_of_aut f x₁

/-- Whenever `x₁` and `x₂` lie in equivalence classes of the same finite size `m : ℕ`, there
exists a `Language.graph`-automorphism mapping `x₁` to `x₂`. -/
theorem exists_aut_setoid_of_encard_eq_coe {M : Type w} (s : Setoid M) {m : ℕ} {x₁ x₂ : M}
    (hx₁ : (equivClass s x₁).encard = m) (hx₂ : (equivClass s x₂).encard = m) :
    ∃ f : @Language.Equiv Language.graph M M (setoidStructure s) (setoidStructure s),
      @Language.Equiv.toEquiv Language.graph M M (setoidStructure s) (setoidStructure s) f x₁ =
        x₂ := by
  have mkEquiv : ∀ {x : M}, (equivClass s x).encard = m → Nonempty (↥(equivClass s x) ≃ Fin m) :=
    fun {x} hx ↦ by
      have hf : (equivClass s x).Finite := Set.finite_of_encard_eq_coe hx
      have hc : hf.toFinset.card = m :=
        Nat.cast_inj.mp (hf.encard_eq_coe_toFinset_card.symm.trans hx)
      exact ⟨(_root_.Equiv.subtypeEquivRight fun _ ↦ hf.mem_toFinset.symm).trans
        (Fintype.equivFinOfCardEq (by simp [hc]))⟩
  obtain ⟨e₁⟩ := mkEquiv hx₁; obtain ⟨e₂⟩ := mkEquiv hx₂
  exact exists_aut_setoid_of_card_eq s (Cardinal.mk_congr (e₁.trans e₂.symm))

/-- Two elements `x₁, x₂ ∈ classSizeUnion s m` satisfy `SameTypeOver ∅ x₁ x₂`. -/
theorem sameTypeOver_setoid_of_mem_classSizeUnion {M : Type w} (s : Setoid M) {m : ℕ} {x₁ x₂ : M}
    (hx₁ : x₁ ∈ classSizeUnion s m) (hx₂ : x₂ ∈ classSizeUnion s m) :
    @SameTypeOver Language.graph M (setoidStructure s) ∅ x₁ x₂ := by
  let _ : Language.graph.Structure M := setoidStructure s
  obtain ⟨f, hf⟩ := exists_aut_setoid_of_encard_eq_coe s
    ((mem_classSizeUnion_iff s m x₁).mp hx₁) ((mem_classSizeUnion_iff s m x₂).mp hx₂)
  have hf' : f x₁ = x₂ := hf
  exact hf' ▸ sameTypeOver_empty_of_aut f x₁

/-- For every `m : ℕ`, the union `classSizeUnion s m` of all `s`-classes of exact finite size `m`
is `∅`-definable in `(M, setoidStructure s)`. -/
theorem definable₁_classSizeUnion {M : Type w} (s : Setoid M) (m : ℕ) :
    @Set.Definable₁ M ∅ Language.graph (setoidStructure s) (classSizeUnion s m) := by
  let _ : Language.graph.Structure M := setoidStructure s
  rcases m with _ | k
  · rw [classSizeUnion_zero]; exact Set.definable_empty
  · let φE : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
      BoundedFormula.rel Language.adj ![Term.var (Sum.inl (Sum.inl 0)),
        Term.var (Sum.inl (Sum.inr 0))]
    have hfib : ∀ u : Fin 1 → M,
        {y : M | φE.Realize (Sum.elim u (fun _ ↦ y))} = equivClass s (u 0) := fun u ↦ by
      ext y; simp [φE, Formula.Realize, BoundedFormula.Realize]
    have hle : ∀ r : ℕ,
        (∅ : Set M).Definable₁ Language.graph {x : M | (equivClass s x).encard ≤ r} :=
      fun r ↦ by
        rw [Set.Definable₁]; convert definable_fiber_encard_le φE r using 1; ext u; simp [hfib u]
    have heq_sdiff : classSizeUnion s (k + 1) =
        {x : M | (equivClass s x).encard ≤ (k + 1 : ℕ)} \
          {x : M | (equivClass s x).encard ≤ (k : ℕ)} := by
      ext x; simp only [mem_classSizeUnion_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨h.le, by rw [h, Nat.cast_le]; omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
      have hr1 : r ≤ k + 1 := Nat.cast_le.mp (hr ▸ h1)
      have hr2 : ¬ r ≤ k := fun hle_k ↦ h2 (hr ▸ Nat.cast_le.mpr hle_k)
      exact hr.symm.trans (congr_arg Nat.cast (by omega))
    rw [heq_sdiff]; exact (hle (k + 1)).sdiff (hle k)

/-- For any `x ∈ classSizeUnion s m`, the set of realizations in `M` of `tp(x / ∅)` equals
`classSizeUnion s m`. -/
theorem sameTypeOver_setoid_eq_classSizeUnion {M : Type w} (s : Setoid M) {m : ℕ} {x : M}
    (hx : x ∈ classSizeUnion s m) :
    {y : M | @SameTypeOver Language.graph M (setoidStructure s) ∅ x y} = classSizeUnion s m := by
  let _ : Language.graph.Structure M := setoidStructure s
  exact Set.Subset.antisymm
    (fun _ hy ↦ (mem_definable₁_iff_of_sameTypeOver (definable₁_classSizeUnion s m) hy).mp hx)
    (fun _ hy ↦ sameTypeOver_setoid_of_mem_classSizeUnion s hx hy)

/-- Algebraic closure over `∅` in `(M, setoidStructure s)`: `x ∈ acl ∅` iff `x` belongs to a
finite equivalence class of some size `m ≥ 1` and only finitely many classes have size `m`. -/
theorem mem_acl_setoid_iff {M : Type w} (s : Setoid M) {x : M} :
    x ∈ @acl Language.graph M (setoidStructure s) ∅ ↔
      ∃ m : ℕ, 1 ≤ m ∧ x ∈ classSizeUnion s m ∧ (classSizeUnion s m).Finite := by
  let _ : Language.graph.Structure M := setoidStructure s
  refine ⟨fun hx_acl ↦ ?_, fun ⟨m, _, hx, hfin⟩ ↦
    mem_acl_iff.mpr ⟨classSizeUnion s m, definable₁_classSizeUnion s m, hfin, hx⟩⟩
  have hclass_sub : equivClass s x ⊆ {y : M | Language.graph.SameTypeOver ∅ x y} := fun y hy ↦ by
    obtain ⟨f, hf⟩ := exists_aut_setoid_of_rel s ((mem_equivClass_iff s x y).mp hy)
    exact hf ▸ sameTypeOver_empty_of_aut f x
  obtain ⟨m, hm⟩ :=
    ((finite_sameTypeOver_of_mem_acl hx_acl).subset hclass_sub).exists_encard_eq_coe
  have hm_pos : 1 ≤ m := Nat.cast_le.mp
    (hm ▸ Set.one_le_encard_iff_nonempty.mpr ⟨x, self_mem_equivClass s x⟩)
  have hxm : x ∈ classSizeUnion s m := (mem_classSizeUnion_iff s m x).mpr hm
  exact ⟨m, hm_pos, hxm, (sameTypeOver_setoid_eq_classSizeUnion s hxm) ▸
    finite_sameTypeOver_of_mem_acl hx_acl⟩

/-- Exact formula for the index of rigidity of `(M, setoidStructure s)` as the supremum of
`(classSizeUnion s m).encard` over all `m ≥ 1` with `classSizeUnion s m` nonempty and finite. -/
theorem rigidityIndex_setoid_eq_sSup {M : Type w} (s : Setoid M) :
    @rigidityIndex Language.graph M (setoidStructure s) =
      sSup {(classSizeUnion s m).encard | (m : ℕ) (_ : 1 ≤ m)
        (_ : (classSizeUnion s m).Nonempty) (_ : (classSizeUnion s m).Finite)} := by
  let _ : Language.graph.Structure M := setoidStructure s
  rw [rigidityIndex_eq, rigidityIndexOver_def]; congr 1; ext k
  exact ⟨fun ⟨x, hx_acl, hk⟩ ↦
      let ⟨m, hm, hx, hfin⟩ := (mem_acl_setoid_iff s).mp hx_acl
      ⟨m, hm, ⟨x, hx⟩, hfin, (congr_arg Set.encard
        (sameTypeOver_setoid_eq_classSizeUnion s hx).symm).trans hk⟩,
    fun ⟨m, hm, ⟨x, hx⟩, hfin, hk⟩ ↦
      ⟨x, (mem_acl_setoid_iff s).mpr ⟨m, hm, hx, hfin⟩,
        (congr_arg Set.encard (sameTypeOver_setoid_eq_classSizeUnion s hx)).trans hk⟩⟩

/-- In `(M, setoidStructure s)`, `rigidityIndex = 0` if and only if for every `m ≥ 1`, the union
`classSizeUnion s m` of `s`-classes of size `m` is either empty or infinite. -/
theorem rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite {M : Type w}
    (s : Setoid M) :
    @rigidityIndex Language.graph M (setoidStructure s) = 0 ↔
      ∀ m : ℕ, 1 ≤ m → (classSizeUnion s m).Nonempty → ¬ (classSizeUnion s m).Finite := by
  let _ : Language.graph.Structure M := setoidStructure s
  rw [rigidityIndex_eq_zero_iff]
  refine ⟨fun hemp m hm ⟨x, hx⟩ hfin ↦
      Set.notMem_empty x (hemp ▸ (mem_acl_setoid_iff s).mpr ⟨m, hm, hx, hfin⟩),
    fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  obtain ⟨m, hm, hxm, hfin⟩ := (mem_acl_setoid_iff s).mp hx
  exact h m hm ⟨x, hxm⟩ hfin

/-- If `(M, s)` has no finite equivalence classes, then `rigidityIndex = 0`. -/
theorem rigidityIndex_setoid_eq_zero_of_forall_infinite {M : Type w} (s : Setoid M)
    (hinf : ∀ x : M, ¬ (equivClass s x).Finite) :
    @rigidityIndex Language.graph M (setoidStructure s) = 0 :=
  (rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite s).mpr fun m _ ⟨x, hx⟩ _ ↦
    hinf x (Set.finite_of_encard_eq_coe ((mem_classSizeUnion_iff s m x).mp hx))

/-- In `(M, setoidStructure s)`, `rigidityIndex = 1` if and only if `(dcl ∅).Nonempty` and no
finite class size `m ≥ 2` occurs with finite nonzero multiplicity. -/
theorem rigidityIndex_setoid_eq_one_iff {M : Type w} (s : Setoid M) :
    @rigidityIndex Language.graph M (setoidStructure s) = 1 ↔
      (@dcl Language.graph M (setoidStructure s) ∅).Nonempty ∧
        ∀ m : ℕ, 2 ≤ m → (classSizeUnion s m).Nonempty → ¬ (classSizeUnion s m).Finite := by
  let _ : Language.graph.Structure M := setoidStructure s
  rw [rigidityIndex_eq_one_iff]
  refine and_congr_right fun hdcl ↦ ⟨fun heq m hm ⟨x, hx⟩ hfin ↦ ?_, fun hno2 ↦ ?_⟩
  · have hx_dcl : x ∈ Language.graph.dcl M ∅ :=
      heq ▸ (mem_acl_setoid_iff s).mpr ⟨m, by omega, hx, hfin⟩
    obtain ⟨hsingle, -⟩ := mem_dcl_iff_sameTypeOver_eq_singleton.mp hx_dcl
    have hu : classSizeUnion s m = {x} :=
      (sameTypeOver_setoid_eq_classSizeUnion s hx).symm.trans hsingle
    have hle : (equivClass s x).encard ≤ ({x} : Set M).encard :=
      hu ▸ Set.encard_le_encard (equivClass_subset_classSizeUnion s hx)
    rw [(mem_classSizeUnion_iff s m x).mp hx, Set.encard_singleton] at hle
    have hm1 : m ≤ 1 := by exact_mod_cast hle
    omega
  · refine Set.Subset.antisymm (fun x hx_acl ↦ ?_) (dcl_subset_acl ∅)
    obtain ⟨a₀, ha₀_dcl⟩ := hdcl
    obtain ⟨hsingle₀, ha₀_acl⟩ := mem_dcl_iff_sameTypeOver_eq_singleton.mp ha₀_dcl
    obtain ⟨m₀, hm₀_pos, ha₀_m₀, hfin₀⟩ := (mem_acl_setoid_iff s).mp ha₀_acl
    have hm₀_lt : ¬ 2 ≤ m₀ := fun h2 ↦ hno2 m₀ h2 ⟨a₀, ha₀_m₀⟩ hfin₀
    obtain ⟨m, hm_pos, hx_m, hfin⟩ := (mem_acl_setoid_iff s).mp hx_acl
    have hm_lt : ¬ 2 ≤ m := fun h2 ↦ hno2 m h2 ⟨x, hx_m⟩ hfin
    have hm_eq : m = m₀ := by omega
    have hu₀ : classSizeUnion s m₀ = {a₀} :=
      (sameTypeOver_setoid_eq_classSizeUnion s ha₀_m₀).symm.trans hsingle₀
    exact (Set.mem_singleton_iff.mp (hu₀ ▸ hm_eq ▸ hx_m)) ▸ ha₀_dcl

/-- If `(dcl ∅).Nonempty` and no finite equivalence class of `(M, s)` has at least `2` elements,
then `rigidityIndex = 1`. -/
theorem rigidityIndex_setoid_eq_one_of_dcl_nonempty {M : Type w} (s : Setoid M)
    (hdcl : (@dcl Language.graph M (setoidStructure s) ∅).Nonempty)
    (hno2 : ∀ x : M, (equivClass s x).Finite → (equivClass s x).encard < 2) :
    @rigidityIndex Language.graph M (setoidStructure s) = 1 :=
  (rigidityIndex_setoid_eq_one_iff s).mpr ⟨hdcl, fun m hm ⟨x, hx⟩ _ ↦ by
    have hx' := (mem_classSizeUnion_iff s m x).mp hx
    have hlt : (m : ℕ∞) < 2 := hx' ▸ hno2 x (Set.finite_of_encard_eq_coe hx')
    have hm2 : m < 2 := by exact_mod_cast hlt
    omega⟩

/-- In `(M, setoidStructure s)`, `rigidityIndex < ⊤` if and only if the sizes `m ≥ 1` of finite
equivalence classes occurring with finite nonzero multiplicity are bounded above. -/
theorem rigidityIndex_setoid_lt_top_iff {M : Type w} (s : Setoid M) :
    @rigidityIndex Language.graph M (setoidStructure s) < ⊤ ↔
      ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m → (classSizeUnion s m).Nonempty → (classSizeUnion s m).Finite →
        m ≤ B := by
  classical
  rw [rigidityIndex_setoid_eq_sSup]
  refine ⟨fun hlt ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    refine ⟨B, fun m hm ⟨x, hx⟩ hfin ↦ ?_⟩
    have hle_u : (m : ℕ∞) ≤ (classSizeUnion s m).encard :=
      ((mem_classSizeUnion_iff s m x).mp hx) ▸
        Set.encard_le_encard (equivClass_subset_classSizeUnion s hx)
    have hle_sup : (classSizeUnion s m).encard ≤ (B : ℕ∞) := by
      rw [hB]; exact le_sSup ⟨m, hm, ⟨x, hx⟩, hfin, rfl⟩
    exact Nat.cast_le.mp (hle_u.trans hle_sup)
  · let fval : ℕ → ℕ :=
      fun m ↦ if (classSizeUnion s m).Finite then (classSizeUnion s m).ncard else 0
    let Mmax : ℕ := (Finset.range (B + 1)).sup fval
    refine (sSup_le ?_).trans_lt (ENat.natCast_lt_top Mmax)
    rintro _ ⟨m, hm, hne, hfin, rfl⟩
    have hsup : fval m ≤ Mmax :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (hB m hm hne hfin)))
    have hfval : fval m = (classSizeUnion s m).ncard := by dsimp only [fval]; split_ifs; rfl
    exact hfin.cast_ncard_eq ▸ Nat.cast_le.mpr (hfval ▸ hsup)

/-- In `(M, setoidStructure s)`, `rigidityIndex = ⊤` if and only if arbitrarily large finite class
sizes `m` occur with finite nonzero multiplicity. -/
theorem rigidityIndex_setoid_eq_top_iff {M : Type w} (s : Setoid M) :
    @rigidityIndex Language.graph M (setoidStructure s) = ⊤ ↔
      ∀ B : ℕ, ∃ m : ℕ, B < m ∧ (classSizeUnion s m).Nonempty ∧ (classSizeUnion s m).Finite := by
  rw [← not_lt_top_iff, rigidityIndex_setoid_lt_top_iff]; push Not
  refine forall_congr' fun B ↦ ⟨fun ⟨m, _, hne, hfin, hlt⟩ ↦ ⟨m, hlt, hne, hfin⟩,
    fun ⟨m, hlt, hne, hfin⟩ ↦ ⟨m, by omega, hne, hfin, hlt⟩⟩

/-- If finite equivalence classes of `(M, s)` have uniformly bounded cardinalities, then
`rigidityIndex < ⊤`. -/
theorem rigidityIndex_setoid_lt_top_of_bdd_finite_classes {M : Type w} (s : Setoid M)
    (hbdd : ∃ B : ℕ, ∀ x : M, (equivClass s x).Finite → (equivClass s x).encard ≤ B) :
    @rigidityIndex Language.graph M (setoidStructure s) < ⊤ := by
  obtain ⟨B, hB⟩ := hbdd
  refine (rigidityIndex_setoid_lt_top_iff s).mpr ⟨B, fun m _ ⟨x, hx⟩ _ ↦ ?_⟩
  have hx' := (mem_classSizeUnion_iff s m x).mp hx
  exact Nat.cast_le.mp (hx' ▸ hB x (Set.finite_of_encard_eq_coe hx'))

/-! ### 2. Counterexamples and Full `ℕ∞` Realization for Equivalence-Relation Structures -/

/-- Equivalence relation on `ℕ × Fin n` with classes `{k} × Fin n` of exact size `n` (`k : ℕ`). -/
def natProdFinSetoid (n : ℕ) : Setoid (ℕ × Fin n) where
  r p q := p.1 = q.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

@[simp, grind =] theorem natProdFinSetoid_rel (n : ℕ) (p q : ℕ × Fin n) :
    (natProdFinSetoid n).r p q ↔ p.1 = q.1 := by rfl

/-- For every `n ≥ 1`, `(ℕ × Fin n, natProdFinSetoid n)` has infinitely many equivalence classes
and every class is finite of exact size `n`, yet `rigidityIndex = 0 ≠ n`. -/
theorem rigidityIndex_natProdFin_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ × Fin n, (equivClass (natProdFinSetoid n) p).encard = n) ∧
      Infinite (Quotient (natProdFinSetoid n)) ∧
      @rigidityIndex Language.graph (ℕ × Fin n) (setoidStructure (natProdFinSetoid n)) = 0 ∧
      @rigidityIndex Language.graph (ℕ × Fin n) (setoidStructure (natProdFinSetoid n)) ≠ n := by
  let i0 : Fin n := ⟨0, hn⟩
  have hclass : ∀ p : ℕ × Fin n, (equivClass (natProdFinSetoid n) p).encard = n := fun p ↦ by
    have heq : equivClass (natProdFinSetoid n) p = Set.range (fun j : Fin n ↦ (p.1, j)) := by
      ext ⟨k, j⟩; simp [eq_comm]
    have hinj : Function.Injective (fun j : Fin n ↦ (p.1, j)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    rw [heq, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hquot_inf : Infinite (Quotient (natProdFinSetoid n)) :=
    Infinite.of_injective (fun k : ℕ ↦ Quotient.mk (natProdFinSetoid n) (k, i0))
      fun _ _ hab ↦ Quotient.exact hab
  have hzero : @rigidityIndex Language.graph (ℕ × Fin n)
      (setoidStructure (natProdFinSetoid n)) = 0 :=
    (rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite (natProdFinSetoid n)).mpr
      fun m _ ⟨p, hp⟩ ↦ by
        have hp' := (mem_classSizeUnion_iff (natProdFinSetoid n) m p).mp hp
        obtain rfl : m = n := Nat.cast_inj.mp (hp'.symm.trans (hclass p))
        exact (Set.infinite_of_injective_forall_mem
          (f := fun k ↦ (k, i0)) (fun _ _ h ↦ (Prod.mk.inj h).1) fun k ↦
            (mem_classSizeUnion_iff (natProdFinSetoid m) m (k, i0)).mpr
              (hclass (k, i0))).not_finite
  have hne : (0 : ℕ∞) ≠ (n : ℕ∞) := fun h ↦ by have := Nat.cast_inj.mp h; omega
  exact ⟨hclass, hquot_inf, hzero, hzero ▸ hne⟩

/-- Equivalence relation on `Σ k : ℕ, ℕ × Fin (k + 1)` with countably many classes of each finite
size `k + 1`. -/
def unboundedClassesSetoid : Setoid (Σ k : ℕ, ℕ × Fin (k + 1)) where
  r p q := p.1 = q.1 ∧ p.2.1 = q.2.1
  iseqv := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
    fun h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩

@[simp, grind =] theorem unboundedClassesSetoid_rel (p q : Σ k : ℕ, ℕ × Fin (k + 1)) :
    unboundedClassesSetoid.r p q ↔ p.1 = q.1 ∧ p.2.1 = q.2.1 := by rfl

/-- On `Σ k : ℕ, ℕ × Fin (k + 1)` equipped with `unboundedClassesSetoid`, every equivalence class
is finite and class sizes are unbounded, yet `rigidityIndex = 0 < ⊤`. -/
theorem rigidityIndex_unboundedClasses_eq_zero :
    (∀ B : ℕ, ∃ x : Σ k : ℕ, ℕ × Fin (k + 1),
        (equivClass unboundedClassesSetoid x).Finite ∧
          (B : ℕ∞) < (equivClass unboundedClassesSetoid x).encard) ∧
      @rigidityIndex Language.graph (Σ k : ℕ, ℕ × Fin (k + 1))
        (setoidStructure unboundedClassesSetoid) = 0 := by
  have hcard : ∀ x : Σ k : ℕ, ℕ × Fin (k + 1),
      (equivClass unboundedClassesSetoid x).encard = ((x.1 + 1 : ℕ) : ℕ∞) := fun ⟨k, i, j₀⟩ ↦ by
    have heq : equivClass unboundedClassesSetoid ⟨k, i, j₀⟩ =
        Set.range (fun j : Fin (k + 1) ↦ (⟨k, i, j⟩ : Σ r : ℕ, ℕ × Fin (r + 1))) := by
      ext ⟨k', i', j'⟩
      simp only [mem_equivClass_iff, unboundedClassesSetoid_rel, Set.mem_range]
      refine ⟨fun ⟨hk, hi⟩ ↦ ?_, fun ⟨_, ha⟩ ↦ by cases ha; exact ⟨rfl, rfl⟩⟩
      subst hk; subst hi; exact ⟨j', rfl⟩
    have hinj : Function.Injective
        (fun j : Fin (k + 1) ↦ (⟨k, i, j⟩ : Σ r : ℕ, ℕ × Fin (r + 1))) :=
      fun _ _ h ↦ (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    rw [heq, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨fun B ↦ ⟨⟨B, 0, 0⟩, Set.finite_of_encard_eq_coe (hcard ⟨B, 0, 0⟩),
      (hcard ⟨B, 0, 0⟩).symm ▸ Nat.cast_lt.mpr (Nat.lt_succ_self B)⟩,
    (rigidityIndex_setoid_eq_zero_iff_forall_classSizeUnion_infinite unboundedClassesSetoid).mpr
      fun m hm _ ↦ (Set.infinite_of_injective_forall_mem
        (f := fun i : ℕ ↦ (⟨m - 1, i, 0⟩ : Σ r : ℕ, ℕ × Fin (r + 1)))
        (fun _ _ h ↦ (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).1) fun i ↦
          (mem_classSizeUnion_iff unboundedClassesSetoid m ⟨m - 1, i, 0⟩).mpr
            ((hcard (⟨m - 1, i, 0⟩ : Σ r : ℕ, ℕ × Fin (r + 1))).trans
              (congr_arg Nat.cast (by dsimp; omega)))).not_finite⟩

/-- Equivalence relation on `Unit ⊕ (ℕ × Fin 2)` with one singleton class and countably many
`2`-element classes. -/
def unitSumPairsSetoid : Setoid (Unit ⊕ (ℕ × Fin 2)) where
  r x y := match x, y with
    | .inl (), .inl () => True | .inr p, .inr q => p.1 = q.1
    | .inl _, .inr _ => False | .inr _, .inl _ => False
  iseqv := ⟨fun x ↦ by cases x <;> simp, fun {x y} h ↦ by cases x <;> cases y <;> simp_all,
    fun {x y z} h1 h2 ↦ by cases x <;> cases y <;> cases z <;> simp_all⟩

theorem unitSumPairsSetoid_rel_inl_inl (u v : Unit) :
    unitSumPairsSetoid.r (.inl u) (.inl v) := by cases u; cases v; trivial

@[simp, grind =] theorem unitSumPairsSetoid_rel_inr_inr (p q : ℕ × Fin 2) :
    unitSumPairsSetoid.r (.inr p) (.inr q) ↔ p.1 = q.1 := by rfl

@[simp] theorem unitSumPairsSetoid_rel_inl_inr (u : Unit) (p : ℕ × Fin 2) :
    ¬ unitSumPairsSetoid.r (.inl u) (.inr p) := id

@[simp] theorem unitSumPairsSetoid_rel_inr_inl (p : ℕ × Fin 2) (u : Unit) :
    ¬ unitSumPairsSetoid.r (.inr p) (.inl u) := id

/-- `(Unit ⊕ (ℕ × Fin 2), unitSumPairsSetoid)` satisfies `(dcl ∅).Nonempty` and
`rigidityIndex = 1`, yet possesses finite equivalence classes of size `2`. -/
theorem rigidityIndex_unitSumPairs_eq_one :
    (@dcl Language.graph (Unit ⊕ (ℕ × Fin 2)) (setoidStructure unitSumPairsSetoid) ∅).Nonempty ∧
      (∃ x : Unit ⊕ (ℕ × Fin 2), (equivClass unitSumPairsSetoid x).Finite ∧
        (equivClass unitSumPairsSetoid x).encard = 2) ∧
      @rigidityIndex Language.graph (Unit ⊕ (ℕ × Fin 2))
        (setoidStructure unitSumPairsSetoid) = 1 := by
  let _ : Language.graph.Structure (Unit ⊕ (ℕ × Fin 2)) := setoidStructure unitSumPairsSetoid
  have hcard_inl : (equivClass unitSumPairsSetoid (Sum.inl ())).encard = 1 := by
    have heq : equivClass unitSumPairsSetoid (Sum.inl ()) = {Sum.inl ()} := by
      ext (⟨⟩ | _) <;> simp
    simp [heq]
  have hcard_inr : ∀ p : ℕ × Fin 2, (equivClass unitSumPairsSetoid (Sum.inr p)).encard = 2 :=
    fun p ↦ by
      have heq : equivClass unitSumPairsSetoid (Sum.inr p) =
          Set.range (fun j : Fin 2 ↦ (Sum.inr (p.1, j) : Unit ⊕ (ℕ × Fin 2))) := by
        ext (⟨⟩ | ⟨k, j⟩) <;> simp [eq_comm]
      have hinj : Function.Injective (fun j : Fin 2 ↦ (Sum.inr (p.1, j) : Unit ⊕ (ℕ × Fin 2))) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
      rw [heq, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
  have hu1 : classSizeUnion unitSumPairsSetoid 1 = {Sum.inl ()} := by
    ext (⟨⟩ | p) <;> simp [hcard_inl, hcard_inr]
  have hdcl_mem : Sum.inl () ∈ Language.graph.dcl (Unit ⊕ (ℕ × Fin 2)) ∅ :=
    mem_dcl_iff.mpr (hu1 ▸ definable₁_classSizeUnion unitSumPairsSetoid 1)
  have hno2 : ∀ m : ℕ, 2 ≤ m → (classSizeUnion unitSumPairsSetoid m).Nonempty →
      ¬ (classSizeUnion unitSumPairsSetoid m).Finite := fun m hm ⟨x, hx⟩ ↦ by
    have hx' := (mem_classSizeUnion_iff unitSumPairsSetoid m x).mp hx
    rcases x with ⟨⟩ | p
    · have hm1 : m = 1 := by exact_mod_cast hx'.symm.trans hcard_inl
      omega
    · obtain rfl : m = 2 := by exact_mod_cast hx'.symm.trans (hcard_inr p)
      exact (Set.infinite_of_injective_forall_mem
        (f := fun k ↦ Sum.inr (k, 0)) (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1) fun k ↦
          (mem_classSizeUnion_iff unitSumPairsSetoid 2 (Sum.inr (k, 0))).mpr
            (hcard_inr (k, 0))).not_finite
  exact ⟨⟨Sum.inl (), hdcl_mem⟩,
    ⟨Sum.inr (0, 0), Set.finite_of_encard_eq_coe (hcard_inr (0, 0)), hcard_inr (0, 0)⟩,
    (rigidityIndex_setoid_eq_one_iff unitSumPairsSetoid).mpr ⟨⟨Sum.inl (), hdcl_mem⟩, hno2⟩⟩

/-- Equivalence relation on `Fin n ⊕ (ℕ × ℕ)` with one class of size `n` (when `n ≥ 1`) and
countably many countably infinite classes. -/
def finSumInfClassesSetoid (n : ℕ) : Setoid (Fin n ⊕ (ℕ × ℕ)) where
  r x y := match x, y with
    | .inl _, .inl _ => True | .inr p, .inr q => p.1 = q.1
    | .inl _, .inr _ => False | .inr _, .inl _ => False
  iseqv := ⟨fun x ↦ by cases x <;> simp, fun {x y} h ↦ by cases x <;> cases y <;> simp_all,
    fun {x y z} h1 h2 ↦ by cases x <;> cases y <;> cases z <;> simp_all⟩

@[simp] theorem finSumInfClassesSetoid_rel_inl_inl (n : ℕ) (i j : Fin n) :
    (finSumInfClassesSetoid n).r (.inl i) (.inl j) := trivial

@[simp, grind =] theorem finSumInfClassesSetoid_rel_inr_inr (n : ℕ) (p q : ℕ × ℕ) :
    (finSumInfClassesSetoid n).r (.inr p) (.inr q) ↔ p.1 = q.1 := by rfl

@[simp] theorem finSumInfClassesSetoid_rel_inl_inr (n : ℕ) (i : Fin n) (p : ℕ × ℕ) :
    ¬ (finSumInfClassesSetoid n).r (.inl i) (.inr p) := id

@[simp] theorem finSumInfClassesSetoid_rel_inr_inl (n : ℕ) (p : ℕ × ℕ) (i : Fin n) :
    ¬ (finSumInfClassesSetoid n).r (.inr p) (.inl i) := id

/-- For every `n : ℕ`, the countably infinite equivalence-relation structure
`(Fin n ⊕ (ℕ × ℕ), finSumInfClassesSetoid n)` has `rigidityIndex = n`. -/
theorem rigidityIndex_finSumInfClasses (n : ℕ) :
    @rigidityIndex Language.graph (Fin n ⊕ (ℕ × ℕ))
      (setoidStructure (finSumInfClassesSetoid n)) = n := by
  have hinr_inf : ∀ p : ℕ × ℕ, ¬ (equivClass (finSumInfClassesSetoid n) (Sum.inr p)).Finite :=
    fun p ↦ (Set.infinite_of_injective_forall_mem
      (f := fun j ↦ Sum.inr (p.1, j)) (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)
      fun _ ↦ (mem_equivClass_iff _ _ _).mpr rfl).not_finite
  have hinl_card : ∀ i : Fin n,
      (equivClass (finSumInfClassesSetoid n) (Sum.inl i)).encard = n := fun i ↦ by
    have heq : equivClass (finSumInfClassesSetoid n) (Sum.inl i) = Set.range Sum.inl := by
      ext (j | _) <;> simp
    have hinj : Function.Injective (Sum.inl : Fin n → Fin n ⊕ ℕ × ℕ) := Sum.inl_injective
    rw [heq, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]
    exact rigidityIndex_setoid_eq_zero_of_forall_infinite (finSumInfClassesSetoid 0) fun x ↦
      match x with | .inl i => Fin.elim0 i | .inr p => hinr_inf p
  · rw [rigidityIndex_setoid_eq_sSup]
    have hun : classSizeUnion (finSumInfClassesSetoid n) n = Set.range Sum.inl := by
      ext (i | p)
      · simp [hinl_card i]
      · simp only [mem_classSizeUnion_iff, Set.mem_range, reduceCtorEq, exists_false, iff_false]
        exact fun h ↦ hinr_inf p (Set.finite_of_encard_eq_coe h)
    have hcard_un : (classSizeUnion (finSumInfClassesSetoid n) n).encard = n := by
      rw [hun,
        (Sum.inl_injective : Function.Injective (Sum.inl : Fin n → Fin n ⊕ ℕ × ℕ)).encard_range,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hset : {(classSizeUnion (finSumInfClassesSetoid n) m).encard | (m : ℕ) (_ : 1 ≤ m)
        (_ : (classSizeUnion (finSumInfClassesSetoid n) m).Nonempty)
        (_ : (classSizeUnion (finSumInfClassesSetoid n) m).Finite)} = {(n : ℕ∞)} := by
      ext k; simp only [Set.mem_singleton_iff]
      refine ⟨fun ⟨m, _, ⟨x, hx⟩, _, hk⟩ ↦ ?_, fun hk ↦ hk ▸ ⟨n, hn,
        ⟨Sum.inl ⟨0, hn⟩, (mem_classSizeUnion_iff _ _ _).mpr (hinl_card ⟨0, hn⟩)⟩,
        hun ▸ Set.finite_range Sum.inl, hcard_un⟩⟩
      have hx' := (mem_classSizeUnion_iff (finSumInfClassesSetoid n) m x).mp hx
      rcases x with i | p
      · exact hk.symm.trans ((Nat.cast_inj.mp (hx'.symm.trans (hinl_card i))) ▸ hcard_un)
      · exact (hinr_inf p (Set.finite_of_encard_eq_coe hx')).elim
    rw [hset, sSup_singleton]

/-- Equivalence relation on `SigmaFin = Σ k : ℕ, Fin (k + 1)` with one class of each positive
finite size `k + 1`. -/
def sigmaFinSetoid : Setoid SigmaFin where
  r p q := p.1 = q.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

@[simp, grind =] theorem sigmaFinSetoid_rel (p q : SigmaFin) :
    sigmaFinSetoid.r p q ↔ p.1 = q.1 := by rfl

/-- `(Σ k : ℕ, Fin (k + 1), sigmaFinSetoid)` has `rigidityIndex = ⊤`. -/
theorem rigidityIndex_sigmaFinSetoid :
    @rigidityIndex Language.graph SigmaFin (setoidStructure sigmaFinSetoid) = ⊤ := by
  have hclass : ∀ z : SigmaFin,
      (equivClass sigmaFinSetoid z).encard = ((z.1 + 1 : ℕ) : ℕ∞) := fun ⟨k, j₀⟩ ↦ by
    have heq : equivClass sigmaFinSetoid ⟨k, j₀⟩ = Set.range (Sigma.mk k) := by
      ext ⟨k', j'⟩
      simp only [mem_equivClass_iff, sigmaFinSetoid_rel, Set.mem_range]
      exact ⟨fun hk : k = k' ↦ by subst hk; exact ⟨j', rfl⟩, fun ⟨_, hi⟩ ↦ by cases hi; rfl⟩
    have hinj : Function.Injective (@Sigma.mk ℕ (fun m ↦ Fin (m + 1)) k) :=
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
    rw [heq, hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hun : ∀ k : ℕ, classSizeUnion sigmaFinSetoid (k + 1) = Set.range (Sigma.mk k) := fun k ↦ by
    ext ⟨k', j'⟩; simp only [mem_classSizeUnion_iff, hclass, Nat.cast_inj, Set.mem_range]
    refine ⟨fun h ↦ ?_, fun ⟨_, hi⟩ ↦ by cases hi; rfl⟩
    have hk : k' = k := by omega
    subst hk; exact ⟨j', rfl⟩
  exact (rigidityIndex_setoid_eq_top_iff sigmaFinSetoid).mpr fun B ↦
    ⟨B + 1, Nat.lt_succ_self B, ⟨⟨B, 0⟩, by rw [hun B]; exact ⟨0, rfl⟩⟩,
      hun B ▸ Set.finite_range (Sigma.mk B)⟩

end EquivalenceRelationStructures

/-! ### 3. Example 3.2(3) and Proposition 3.3: Transitive Theories and Full Realization -/

section TransitiveAndRealization

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- If `M` is a nonempty model of a theory `T` whose space `T.CompleteType (Fin 1)` of `1`-types
over `∅` is a subsingleton (`|S^1(T)| = 1`), then all elements of `M` realize the same complete
`1`-type over `∅`. -/
theorem sameTypeOver_empty_of_subsingleton_completeType [Nonempty M] (T : L.Theory) [M ⊨ T]
    (hS1 : Subsingleton (T.CompleteType (Fin 1))) (a b : M) :
    L.SameTypeOver (∅ : Set M) a b := by
  rw [sameTypeOver_iff, elementarilyEquivalentOnTuples_iff]; intro φ
  let g : ↥(∅ : Set M) ⊕ Unit → Fin 1 := Sum.elim (fun x ↦ x.2.elim) (fun _ ↦ 0)
  have htp : T.typeOf ![a] = T.typeOf ![b] := hS1.elim _ _
  have hreal : ∀ c : M, φ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ c)) ↔
      (φ.relabel g).Realize ![c] := fun c ↦ by
    rw [Formula.realize_relabel]
    exact Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ match p with
      | .inl x => x.2.elim | .inr () => rfl))
  rw [hreal a, hreal b, ← Theory.CompleteType.formula_mem_typeOf (T := T),
    ← Theory.CompleteType.formula_mem_typeOf (T := T), htp]

/-- If `Aut_L(M)` acts transitively on `M`, then all elements of `M` realize the same complete
`1`-type over `∅`. -/
theorem sameTypeOver_empty_of_aut_transitive (htrans : ∀ a b : M, ∃ f : M ≃[L] M, f a = b)
    (a b : M) : L.SameTypeOver (∅ : Set M) a b := by
  obtain ⟨f, rfl⟩ := htrans a b; exact sameTypeOver_empty_of_aut f a

/-- On any infinite `1`-transitive structure `M`, `rigidityIndex L M = 0`. -/
theorem rigidityIndex_eq_zero_of_infinite_of_sameTypeOver_empty [Infinite M]
    (htrans : ∀ a b : M, L.SameTypeOver (∅ : Set M) a b) : rigidityIndex L M = 0 := by
  rw [rigidityIndex_eq_zero_iff]
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  have huniv : {b : M | L.SameTypeOver (∅ : Set M) a b} = Set.univ :=
    Set.eq_univ_of_forall (htrans a)
  exact Set.infinite_univ (huniv ▸ finite_sameTypeOver_of_mem_acl ha)

/-- On any finite `1`-transitive structure `M`, `rigidityIndex L M` equals
`(Set.univ : Set M).encard`. -/
theorem rigidityIndex_eq_encard_univ_of_finite_of_sameTypeOver_empty [Finite M]
    (htrans : ∀ a b : M, L.SameTypeOver (∅ : Set M) a b) :
    rigidityIndex L M = (Set.univ : Set M).encard := by
  by_cases hne : Nonempty M
  · obtain ⟨a₀⟩ := hne
    have huniv_acl : L.acl M ∅ = Set.univ := Set.eq_univ_of_forall fun x ↦
      mem_acl_iff.mpr ⟨Set.univ, Set.definable_univ, Set.finite_univ, Set.mem_univ x⟩
    have huniv_tp : ∀ a : M, {b : M | L.SameTypeOver (∅ : Set M) a b} = Set.univ :=
      fun a ↦ Set.eq_univ_of_forall (htrans a)
    rw [rigidityIndex_eq, rigidityIndexOver_def, huniv_acl]
    have himg : ((fun a : M ↦ {b : M | L.SameTypeOver (∅ : Set M) a b}.encard) '' Set.univ) =
        {(Set.univ : Set M).encard} := by
      ext k; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff, huniv_tp]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨a₀, h.symm⟩⟩
    rw [himg, sSup_singleton]
  · have : IsEmpty M := not_nonempty_iff.mp hne
    rw [rigidityIndex_eq_zero_iff.mpr (Set.eq_empty_of_isEmpty _),
      Set.eq_empty_of_isEmpty (Set.univ : Set M), Set.encard_empty]

/-- On any finite `1`-transitive structure `M`, `rigidityIndex L M = (Nat.card M : ℕ∞)`. -/
theorem rigidityIndex_eq_natCard_of_finite_of_sameTypeOver_empty [Finite M]
    (htrans : ∀ a b : M, L.SameTypeOver (∅ : Set M) a b) :
    rigidityIndex L M = (Nat.card M : ℕ∞) := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [rigidityIndex_eq_encard_univ_of_finite_of_sameTypeOver_empty htrans, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

/-- On any nonempty `1`-transitive structure `M`, `rigidityIndex L M = 0` if and only if `M` is
infinite. -/
theorem rigidityIndex_eq_zero_iff_infinite_of_sameTypeOver_empty [Nonempty M]
    (htrans : ∀ a b : M, L.SameTypeOver (∅ : Set M) a b) :
    rigidityIndex L M = 0 ↔ Infinite M := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ rigidityIndex_eq_zero_of_infinite_of_sameTypeOver_empty htrans⟩
  by_contra hnot_inf
  have : Finite M := not_infinite_iff_finite.mp hnot_inf
  rw [rigidityIndex_eq_natCard_of_finite_of_sameTypeOver_empty htrans, Nat.cast_eq_zero] at h0
  exact Nat.card_pos.ne' h0

/-- On any nonempty structure `M` with transitive automorphism group (such as a polygonometry),
`rigidityIndex L M = 0` if and only if `M` is infinite. -/
theorem rigidityIndex_eq_zero_iff_infinite_of_aut_transitive [Nonempty M]
    (htrans : ∀ a b : M, ∃ f : M ≃[L] M, f a = b) :
    rigidityIndex L M = 0 ↔ Infinite M :=
  rigidityIndex_eq_zero_iff_infinite_of_sameTypeOver_empty (sameTypeOver_empty_of_aut_transitive
    htrans)

/-- On any finite structure `M` with transitive automorphism group (such as a finite
polygonometry), `rigidityIndex L M = (Nat.card M : ℕ∞)`. -/
theorem rigidityIndex_eq_natCard_of_finite_of_aut_transitive [Finite M]
    (htrans : ∀ a b : M, ∃ f : M ≃[L] M, f a = b) :
    rigidityIndex L M = (Nat.card M : ℕ∞) :=
  rigidityIndex_eq_natCard_of_finite_of_sameTypeOver_empty (sameTypeOver_empty_of_aut_transitive
    htrans)

/-- On any infinite model `M` of a `1`-transitive theory `T`
(`Subsingleton (T.CompleteType (Fin 1))`), `rigidityIndex L M = 0`. -/
theorem rigidityIndex_eq_zero_of_infinite_of_subsingleton_completeType [Infinite M] (T : L.Theory)
    [M ⊨ T] (hS1 : Subsingleton (T.CompleteType (Fin 1))) :
    rigidityIndex L M = 0 :=
  rigidityIndex_eq_zero_of_infinite_of_sameTypeOver_empty
    (sameTypeOver_empty_of_subsingleton_completeType T hS1)

/-- On any finite nonempty model `M` of a `1`-transitive theory `T`
(`Subsingleton (T.CompleteType (Fin 1))`), `rigidityIndex L M = (Nat.card M : ℕ∞)`. -/
theorem rigidityIndex_eq_natCard_of_finite_of_subsingleton_completeType [Nonempty M] [Finite M]
    (T : L.Theory) [M ⊨ T] (hS1 : Subsingleton (T.CompleteType (Fin 1))) :
    rigidityIndex L M = (Nat.card M : ℕ∞) :=
  rigidityIndex_eq_natCard_of_finite_of_sameTypeOver_empty
    (sameTypeOver_empty_of_subsingleton_completeType T hS1)

/-- Over the fixed single-binary-relation language `Language.graph`, every `lam : ℕ∞` (`ω + 1`)
is realized as the index of rigidity of a countably infinite equivalence-relation structure. -/
theorem exists_infinite_equivRelStructure_rigidityIndex_eq (lam : ℕ∞) :
    ∃ (M : Type) (_ : Infinite M) (_ : Countable M) (s : Setoid M),
      @rigidityIndex Language.graph M (setoidStructure s) = lam := by
  cases lam with
  | top =>
    exact ⟨SigmaFin, Infinite.of_injective (fun k : ℕ ↦ (⟨k, 0⟩ : SigmaFin))
      fun _ _ h ↦ congr_arg Sigma.fst h, inferInstance, sigmaFinSetoid,
      rigidityIndex_sigmaFinSetoid⟩
  | coe n =>
    exact ⟨Fin n ⊕ (ℕ × ℕ), inferInstance, inferInstance, finSumInfClassesSetoid n,
      rigidityIndex_finSumInfClasses n⟩

/-- For every `lam : ℕ∞` (`ω + 1`), there exists a nonempty first-order structure whose index of
rigidity equals `lam`. -/
theorem exists_structure_rigidityIndex_eq (lam : ℕ∞) :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      rigidityIndex L M = lam := by
  obtain ⟨M, hinf, -, s, hlam⟩ := exists_infinite_equivRelStructure_rigidityIndex_eq lam
  exact ⟨Language.graph, M, hinf.nonempty, setoidStructure s, hlam⟩

end TransitiveAndRealization

end Papers.arxiv_2307_13228
