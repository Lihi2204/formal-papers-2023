module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, "Conway and Doyle Can Divide
   by Three, But I Can't", arXiv:2309.11634, https://arxiv.org/abs/2309.11634, DOI:
   https://doi.org/10.1007/s00283-023-10296-0. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Syntactic Set-Theoretic Formulas in `Language.setTheory`

Paper-local `Language.setTheory` bounded formulas (`memFormula`, `bdAllMem`, `bdExMem`,
`isEmptyFormula`, `subsetFormula`, `isSingletonFormula`, `isUpairFormula`,
`isKuratowskiPairFormula`, `hasPairFormula`, `isSuccFormula`, `isTransitiveFormula`,
`isOrdinalFormula`, `isFiniteOrdinalFormula`, `isFunctionFormula`), basic `KP`/`ZF` axioms,
and realization lemmas used by `ZFTheory.lean` and `ZFSentences.lean` (`arXiv:2309.11634`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

section Helpers

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.1 < n then xs ⟨i.1, h⟩ else a := by
  refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

end Helpers

/-! ### 1. Bounded Quantifiers and Basic `ZF` Axioms -/

section CoreSyntax

/-- Bounded universal quantification `(∀ v_k ∈ t) φ` over `Language.setTheory`. -/
def bdAllMem {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : Language.setTheory.BoundedFormula α k :=
  ∀' (BoundedFormula.rel Language.setTheory.memSymb
    ![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] ⟹ φ)

/-- Bounded existential quantification `(∃ v_k ∈ t) φ` over `Language.setTheory`. -/
def bdExMem {α : Type*} {k : ℕ} (t : Language.setTheory.Term (α ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula α (k + 1)) : Language.setTheory.BoundedFormula α k :=
  ∼(bdAllMem t (∼φ))

private lemma sumElim_snoc_comp_castSucc {α M : Type*} (v : α → M) {k : ℕ}
    (xs : Fin k → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc k (fun _ ↦ M) x xs i

@[simp] theorem realize_bdAllMem {α M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    {t : Language.setTheory.Term (α ⊕ Fin k)} {φ : Language.setTheory.BoundedFormula α (k + 1)}
    {v : α → M} {xs : Fin k → M} :
    (bdAllMem t φ).Realize v xs ↔
      ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] →
        φ.Realize v (Fin.snoc xs x) := by
  simp only [bdAllMem, realize_all, realize_imp]
  refine forall_congr' fun x ↦ imp_congr ?_ Iff.rfl
  change Structure.RelMap Language.setTheory.memSymb
      (fun i ↦ (![&(Fin.last k), t.relabel (Sum.map id Fin.castSucc)] i).realize
        (Sum.elim v (Fin.snoc xs x))) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb) (funext fun i ↦ ?_))
  fin_cases i <;> simp [Term.realize_relabel, sumElim_snoc_comp_castSucc]

@[simp] theorem realize_bdExMem {α M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    {t : Language.setTheory.Term (α ⊕ Fin k)} {φ : Language.setTheory.BoundedFormula α (k + 1)}
    {v : α → M} {xs : Fin k → M} :
    (bdExMem t φ).Realize v xs ↔
      ∃ x : M, Structure.RelMap Language.setTheory.memSymb ![x, t.realize (Sum.elim v xs)] ∧
        φ.Realize v (Fin.snoc xs x) := by
  simp [bdExMem]

/-- Atomic membership formula `t₁ ∈ t₂` in `Language.setTheory`. -/
def memFormula {α : Type*} {k : ℕ} (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) :
    Language.setTheory.BoundedFormula α k :=
  BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂]

@[simp] theorem realize_memFormula {α M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (memFormula t₁ t₂).Realize v xs ↔
      Structure.RelMap Language.setTheory.memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  change Structure.RelMap Language.setTheory.memSymb
    (fun i ↦ (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  refine iff_of_eq (congrArg (Structure.RelMap Language.setTheory.memSymb) ?_)
  ext i; fin_cases i <;> rfl

/-- Extensionality axiom in `Language.setTheory`. -/
def kpExtensionality : Language.setTheory.Sentence :=
  ∀' ∀' ((∀' (memFormula (&2) (&0) ⇔ memFormula (&2) (&1))) ⟹ (&0 =' &1))
theorem kpExtensionality_def : kpExtensionality =
    ∀' ∀' ((∀' (memFormula (&2) (&0) ⇔ memFormula (&2) (&1))) ⟹ (&0 =' &1)) := rfl

/-- Empty Set axiom in `Language.setTheory`. -/
def kpEmptySet : Language.setTheory.Sentence := ∃' ∀' ∼(memFormula (&1) (&0))
theorem kpEmptySet_def : kpEmptySet = ∃' ∀' ∼(memFormula (&1) (&0)) := rfl

/-- Pairing axiom in `Language.setTheory`. -/
def kpPairing : Language.setTheory.Sentence :=
  ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1)))
theorem kpPairing_def : kpPairing =
    ∀' ∀' ∃' ∀' (memFormula (&3) (&2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1))) := rfl

/-- Union axiom in `Language.setTheory`. -/
def kpUnion : Language.setTheory.Sentence :=
  ∀' ∃' ∀' (memFormula (&2) (&1) ⇔ ∃' (memFormula (&3) (&0) ⊓ memFormula (&2) (&3)))
theorem kpUnion_def : kpUnion = ∀' ∃' ∀' (memFormula (&2) (&1) ⇔
    ∃' (memFormula (&3) (&0) ⊓ memFormula (&2) (&3))) := rfl

/-- Separation axiom schema instance in `Language.setTheory` for `φ` with `k` extra parameters. -/
def kpSeparationSentence (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : Language.setTheory.Sentence :=
  (∀' ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
    (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
      φ.liftAt 1 (k + 1)))).alls
theorem kpSeparationSentence_def (k : ℕ)
    (φ : Language.setTheory.BoundedFormula Empty (k + 2)) : kpSeparationSentence k φ =
    (∀' ∃' ∀' (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.last (k + 1)))) ⇔
      (memFormula (&(Fin.last (k + 2))) (&(Fin.castSucc (Fin.castSucc (Fin.last k)))) ⊓
        φ.liftAt 1 (k + 1)))).alls := rfl

end CoreSyntax

/-! ### 2. Syntactic Set-Theoretic Predicates and Finite Ordinals -/

section SetPredicates

/-- Formula `&0 = ∅`. -/
def isEmptyFormula : Language.setTheory.BoundedFormula Empty 1 := bdAllMem (&0) ⊥
@[simp] theorem realize_isEmptyFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) : isEmptyFormula.Realize Empty.elim ![x] ↔
      ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, x] := by
  simp [isEmptyFormula]

/-- Formula `&0 ⊆ &1`. -/
def subsetFormula : Language.setTheory.BoundedFormula Empty 2 :=
  bdAllMem (&0) (memFormula (&2) (&1))
@[simp] theorem realize_subsetFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x y : M) : subsetFormula.Realize Empty.elim ![x, y] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  simp [subsetFormula]

/-- Formula `&1 = {&0}`. -/
def isSingletonFormula : Language.setTheory.BoundedFormula Empty 2 :=
  memFormula (&0) (&1) ⊓ bdAllMem (&1) (&2 =' &0)
@[simp] theorem realize_isSingletonFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a p : M) : isSingletonFormula.Realize Empty.elim ![a, p] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = a := by
  simp only [isSingletonFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdAllMem,
    BoundedFormula.realize_bdEqual, fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨ha, hz⟩ z ↦ ⟨fun hzp ↦ hz z hzp, fun hza ↦ hza ▸ ha⟩,
    fun h ↦ ⟨(h a).2 rfl, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `&2 = {&0, &1}`. -/
def isUpairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  memFormula (&0) (&2) ⊓ memFormula (&1) (&2) ⊓ bdAllMem (&2) ((&3 =' &0) ⊔ (&3 =' &1))
@[simp] theorem realize_isUpairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b p : M) : isUpairFormula.Realize Empty.elim ![a, b, p] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = a ∨ z = b := by
  simp only [isUpairFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdAllMem,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, fin_snoc_triple, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨⟨ha, hb⟩, hz⟩ z ↦
      ⟨fun hzp ↦ hz z hzp, fun h ↦ h.elim (· ▸ ha) (· ▸ hb)⟩,
    fun h ↦ ⟨⟨(h a).2 (Or.inl rfl), (h b).2 (Or.inr rfl)⟩, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `&2 = ⟨&0, &1⟩` (Kuratowski ordered pair). -/
def isKuratowskiPairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdExMem (&2) (bdExMem (&2)
    (isSingletonFormula.substBound ![&0, &3] ⊓
     isUpairFormula.substBound ![&0, &1, &4] ⊓
     bdAllMem (&2) ((&5 =' &3) ⊔ (&5 =' &4))))
@[simp] theorem realize_isKuratowskiPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b p : M) : isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] ↔
      ∃ u v : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔ z = a) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, v] ↔ z = a ∨ z = b) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = u ∨ z = v) := by
  simp only [isKuratowskiPairFormula, realize_bdExMem, BoundedFormula.realize_inf,
    realize_bdAllMem, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_subst2, realize_subst3, realize_bvar_M, realize_isSingletonFormula_iff,
    realize_isUpairFormula_iff]
  change (∃ u, Structure.RelMap Language.setTheory.memSymb ![u, p] ∧
    ∃ v, Structure.RelMap Language.setTheory.memSymb ![v, p] ∧
      ((∀ z, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔ z = a) ∧
       (∀ z, Structure.RelMap Language.setTheory.memSymb ![z, v] ↔ z = a ∨ z = b)) ∧
      ∀ z, Structure.RelMap Language.setTheory.memSymb ![z, p] → z = u ∨ z = v) ↔ _
  exact ⟨fun ⟨u, hup, v, hvp, ⟨hu, hv⟩, hp⟩ ↦
      ⟨u, v, hu, hv, fun z ↦ ⟨fun hzp ↦ hp z hzp, by rintro (rfl | rfl) <;> assumption⟩⟩,
    fun ⟨u, v, hu, hv, hp⟩ ↦ ⟨u, (hp u).2 (Or.inl rfl), v, (hp v).2 (Or.inr rfl),
      ⟨hu, hv⟩, fun z hzp ↦ (hp z).1 hzp⟩⟩

/-- Formula `⟨&1, &2⟩ ∈ &0`. -/
def hasPairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdExMem (&0) (isKuratowskiPairFormula.substBound ![&1, &2, &3])
@[simp] theorem realize_hasPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (f x y : M) : hasPairFormula.Realize Empty.elim ![f, x, y] ↔
      ∃ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] ∧
        isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
  simp only [hasPairFormula, realize_bdExMem, realize_bvar_M, realize_subst3]; rfl

/-- Formula `&1 = &0 ∪ {&0}` (set-theoretic successor). -/
def isSuccFormula : Language.setTheory.BoundedFormula Empty 2 :=
  memFormula (&0) (&1) ⊓ subsetFormula.substBound ![&0, &1] ⊓
    bdAllMem (&1) (memFormula (&2) (&0) ⊔ (&2 =' &0))
@[simp] theorem realize_isSuccFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a s : M) : isSuccFormula.Realize Empty.elim ![a, s] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, a] ∨ z = a := by
  simp only [isSuccFormula, BoundedFormula.realize_inf, realize_memFormula, realize_subst2,
    realize_bdAllMem, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
    realize_subsetFormula_iff]
  change (Structure.RelMap Language.setTheory.memSymb ![a, s] ∧
      ∀ z, Structure.RelMap Language.setTheory.memSymb ![z, a] →
        Structure.RelMap Language.setTheory.memSymb ![z, s]) ∧
    (∀ z, Structure.RelMap Language.setTheory.memSymb ![z, s] →
      Structure.RelMap Language.setTheory.memSymb ![z, a] ∨ z = a) ↔ _
  exact ⟨fun ⟨⟨has, hsub⟩, hs⟩ z ↦
      ⟨fun hzs ↦ hs z hzs, by rintro (h | rfl) <;> [exact hsub _ h; exact has]⟩,
    fun h ↦ ⟨⟨(h a).2 (Or.inr rfl), fun z hz ↦ (h z).2 (Or.inl hz)⟩, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula asserting `&0` is a transitive set. -/
def isTransitiveFormula : Language.setTheory.BoundedFormula Empty 1 :=
  bdAllMem (&0) (bdAllMem (&1) (memFormula (&2) (&0)))
@[simp] theorem realize_isTransitiveFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (t : M) : isTransitiveFormula.Realize Empty.elim ![t] ↔
      ∀ y z : M, Structure.RelMap Language.setTheory.memSymb ![y, t] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] →
        Structure.RelMap Language.setTheory.memSymb ![z, t] := by
  simp only [isTransitiveFormula, realize_bdAllMem, realize_memFormula, realize_bvar_M]
  change (∀ y, Structure.RelMap Language.setTheory.memSymb ![y, t] →
    ∀ z, Structure.RelMap Language.setTheory.memSymb ![z, y] →
      Structure.RelMap Language.setTheory.memSymb ![z, t]) ↔ _
  exact ⟨fun h y z hy hz ↦ h y hy z hz, fun h y hy z hz ↦ h y z hy hz⟩

/-- Formula asserting `&0` is a von Neumann ordinal. -/
def isOrdinalFormula : Language.setTheory.BoundedFormula Empty 1 :=
  isTransitiveFormula ⊓ bdAllMem (&0) (isTransitiveFormula.substBound ![&1]) ⊓
    bdAllMem (&0) (bdAllMem (&0) (memFormula (&1) (&2) ⊔ (&1 =' &2) ⊔ memFormula (&2) (&1)))
theorem isOrdinalFormula_def : isOrdinalFormula =
    isTransitiveFormula ⊓ bdAllMem (&0) (isTransitiveFormula.substBound ![&1]) ⊓
      bdAllMem (&0) (bdAllMem (&0)
        (memFormula (&1) (&2) ⊔ (&1 =' &2) ⊔ memFormula (&2) (&1))) := rfl

theorem realize_isOrdinalFormula_iff {M : Type*} [Language.setTheory.Structure M] (x : M) :
    isOrdinalFormula.Realize Empty.elim ![x] ↔
      (∀ y z : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] →
        Structure.RelMap Language.setTheory.memSymb ![z, x]) ∧
      (∀ y z w : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] →
        Structure.RelMap Language.setTheory.memSymb ![w, z] →
        Structure.RelMap Language.setTheory.memSymb ![w, y]) ∧
      (∀ y z : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        Structure.RelMap Language.setTheory.memSymb ![z, x] →
        Structure.RelMap Language.setTheory.memSymb ![y, z] ∨ y = z ∨
          Structure.RelMap Language.setTheory.memSymb ![z, y]) := by
  simp only [isOrdinalFormula, BoundedFormula.realize_inf, realize_isTransitiveFormula_iff,
    realize_bdAllMem, realize_subst1, realize_bvar_M, BoundedFormula.realize_sup,
    realize_memFormula, BoundedFormula.realize_bdEqual]
  change ((∀ y z, Structure.RelMap Language.setTheory.memSymb ![y, x] →
      Structure.RelMap Language.setTheory.memSymb ![z, y] →
      Structure.RelMap Language.setTheory.memSymb ![z, x]) ∧
      ∀ y, Structure.RelMap Language.setTheory.memSymb ![y, x] →
      ∀ z w, Structure.RelMap Language.setTheory.memSymb ![z, y] →
      Structure.RelMap Language.setTheory.memSymb ![w, z] →
      Structure.RelMap Language.setTheory.memSymb ![w, y]) ∧
      (∀ y, Structure.RelMap Language.setTheory.memSymb ![y, x] →
      ∀ z, Structure.RelMap Language.setTheory.memSymb ![z, x] →
      (Structure.RelMap Language.setTheory.memSymb ![y, z] ∨ y = z) ∨
        Structure.RelMap Language.setTheory.memSymb ![z, y]) ↔ _
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun y z w hy hz hw ↦ h2 y hy z w hz hw,
      fun y z hy hz ↦ by rcases h3 y hy z hz with (h | h) | h <;> tauto⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun y hy z w hz hw ↦ h2 y z w hy hz hw⟩,
      fun y hy z hz ↦ by rcases h3 y z hy hz with h | h | h <;> tauto⟩⟩

/-- Formula asserting `&0` is a finite von Neumann ordinal. -/
def isFiniteOrdinalFormula : Language.setTheory.BoundedFormula Empty 1 :=
  isOrdinalFormula ⊓ (isEmptyFormula ⊔ bdExMem (&0) (isSuccFormula.substBound ![&1, &0])) ⊓
    bdAllMem (&0) (isEmptyFormula.substBound ![&1] ⊔
      bdExMem (&0) (isSuccFormula.substBound ![&2, &1]))

theorem realize_isFiniteOrdinalFormula_iff {M : Type*} [Language.setTheory.Structure M] (x : M) :
    isFiniteOrdinalFormula.Realize Empty.elim ![x] ↔
      isOrdinalFormula.Realize Empty.elim ![x] ∧
      ((∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, x]) ∨
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          isSuccFormula.Realize Empty.elim ![y, x]) ∧
      (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        (∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, y]) ∨
          ∃ k : M, Structure.RelMap Language.setTheory.memSymb ![k, x] ∧
            isSuccFormula.Realize Empty.elim ![k, y]) := by
  simp only [isFiniteOrdinalFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_isEmptyFormula_iff, realize_bdExMem, realize_subst1, realize_subst2, realize_bvar_M,
    realize_bdAllMem, Matrix.cons_val_zero]
  exact and_assoc

/-- Formula asserting `&0` is a single-valued set of Kuratowski pairs. -/
def isFunctionFormula : Language.setTheory.BoundedFormula Empty 1 :=
  bdAllMem (&0) (bdExMem (&1) (bdExMem (&2) (bdExMem (&2)
    (isKuratowskiPairFormula.substBound ![&3, &4, &1])))) ⊓
  bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&3) (bdAllMem (&3)
    (bdAllMem (&2) (bdAllMem (&6) (bdAllMem (&6)
      ((isKuratowskiPairFormula.substBound ![&4, &5, &1] ⊓
        isKuratowskiPairFormula.substBound ![&7, &8, &2] ⊓
        (&4 =' &7)) ⟹ (&5 =' &8)))))))))

theorem realize_isFunctionFormula_iff {M : Type*} [Language.setTheory.Structure M] (f : M) :
    isFunctionFormula.Realize Empty.elim ![f] ↔
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
        ∃ x y : M, isKuratowskiPairFormula.Realize Empty.elim ![x, y, p]) ∧
      (∀ p₁ p₂ x₁ y₁ x₂ y₂ : M,
        Structure.RelMap Language.setTheory.memSymb ![p₁, f] →
        Structure.RelMap Language.setTheory.memSymb ![p₂, f] →
        isKuratowskiPairFormula.Realize Empty.elim ![x₁, y₁, p₁] →
        isKuratowskiPairFormula.Realize Empty.elim ![x₂, y₂, p₂] → x₁ = x₂ → y₁ = y₂) := by
  simp only [isFunctionFormula, BoundedFormula.realize_inf, realize_bdAllMem, realize_bdExMem,
    realize_subst3, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_bvar_M,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
    dite_true, dite_false]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ?_, fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hkp₁ hkp₂ hx ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩⟩
  · obtain ⟨_, _, x, _, y, _, hkp⟩ := h1 p hp; exact ⟨x, y, hkp⟩
  · obtain ⟨_, v₁, _, hv₁, hpp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp₁
    obtain ⟨_, v₂, _, hv₂, hpp₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp₂
    exact h2 p₁ hp₁ p₂ hp₂ v₁ ((hpp₁ v₁).2 (Or.inr rfl)) x₁ ((hv₁ x₁).2 (Or.inl rfl))
      y₁ ((hv₁ y₁).2 (Or.inr rfl)) v₂ ((hpp₂ v₂).2 (Or.inr rfl)) x₂ ((hv₂ x₂).2 (Or.inl rfl))
      y₂ ((hv₂ y₂).2 (Or.inr rfl)) ⟨⟨hkp₁, hkp₂⟩, hx⟩
  · obtain ⟨x, y, hkp⟩ := h1 p hp
    obtain ⟨_, v, _, hv, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact ⟨v, (hpp v).2 (Or.inr rfl), x, (hv x).2 (Or.inl rfl), y, (hv y).2 (Or.inr rfl), hkp⟩
  · exact fun _ _ x₁ _ y₁ _ _ _ x₂ _ y₂ _ ⟨⟨hk₁, hk₂⟩, hx⟩ ↦
      h2 p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hk₁ hk₂ hx

private lemma isOrdinal_empty {M : Type*} [Language.setTheory.Structure M] {e : M}
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) :
    isOrdinalFormula.Realize Empty.elim ![e] :=
  (realize_isOrdinalFormula_iff e).2 ⟨fun _ _ hy ↦ absurd hy (he _),
    fun _ _ _ hy ↦ absurd hy (he _), fun _ _ hy ↦ absurd hy (he _)⟩

private lemma isOrdinal_of_mem {M : Type*} [Language.setTheory.Structure M] {x y : M}
    (hx : isOrdinalFormula.Realize Empty.elim ![x])
    (hy : Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    isOrdinalFormula.Realize Empty.elim ![y] := by
  obtain ⟨htr, htrm, htri⟩ := (realize_isOrdinalFormula_iff x).1 hx
  exact (realize_isOrdinalFormula_iff y).2 ⟨fun z w hz hw ↦ htrm y z w hy hz hw,
    fun z w u hz hw hu ↦ htrm z w u (htr y z hy hz) hw hu,
    fun z w hz hw ↦ htri z w (htr y z hy hz) (htr y w hy hw)⟩

private lemma isOrdinal_succ {M : Type*} [Language.setTheory.Structure M] {x s : M}
    (hx : isOrdinalFormula.Realize Empty.elim ![x])
    (hs : isSuccFormula.Realize Empty.elim ![x, s]) :
    isOrdinalFormula.Realize Empty.elim ![s] := by
  obtain ⟨htr, htrm, htri⟩ := (realize_isOrdinalFormula_iff x).1 hx
  rw [realize_isSuccFormula_iff] at hs
  refine (realize_isOrdinalFormula_iff s).2 ⟨fun y z hy hz ↦ (hs z).2 ?_, fun y z w hy hz hw ↦ ?_,
      fun y z hy hz ↦ ?_⟩
  · rcases (hs y).1 hy with hyx | rfl
    exacts [Or.inl (htr y z hyx hz), Or.inl hz]
  · rcases (hs y).1 hy with hyx | rfl
    exacts [htrm y z w hyx hz hw, htr z w hz hw]
  · rcases (hs y).1 hy with hyx | rfl <;> rcases (hs z).1 hz with hzx | rfl
    exacts [htri y z hyx hzx, Or.inl hyx, Or.inr (Or.inr hzx), Or.inr (Or.inl rfl)]

theorem isFiniteOrdinal_empty {M : Type*} [Language.setTheory.Structure M] {e : M}
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![e] :=
  (realize_isFiniteOrdinalFormula_iff e).2 ⟨isOrdinal_empty he, Or.inl he,
    fun _ hy ↦ absurd hy (he _)⟩

theorem isFiniteOrdinal_of_mem {M : Type*} [Language.setTheory.Structure M] {x y : M}
    (hx : isFiniteOrdinalFormula.Realize Empty.elim ![x])
    (hy : Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![y] := by
  obtain ⟨hord, _, hmem⟩ := (realize_isFiniteOrdinalFormula_iff x).1 hx
  have htr := ((realize_isOrdinalFormula_iff x).1 hord).1
  have hy_ord := isOrdinal_of_mem hord hy
  have hy_tr := ((realize_isOrdinalFormula_iff y).1 hy_ord).1
  refine (realize_isFiniteOrdinalFormula_iff y).2 ⟨hy_ord, ?_, fun z hzy ↦ ?_⟩
  · rcases hmem y hy with h0 | ⟨k, _, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, ((realize_isSuccFormula_iff k y).1 hk k).2 (Or.inr rfl), hk⟩
  · rcases hmem z (htr y z hy hzy) with h0 | ⟨k, _, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, hy_tr z k hzy (((realize_isSuccFormula_iff k z).1 hk k).2 (Or.inr rfl)), hk⟩

theorem isFiniteOrdinal_succ {M : Type*} [Language.setTheory.Structure M] {x s : M}
    (hx : isFiniteOrdinalFormula.Realize Empty.elim ![x])
    (hs : isSuccFormula.Realize Empty.elim ![x, s]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![s] := by
  obtain ⟨hord, hx0, hmem⟩ := (realize_isFiniteOrdinalFormula_iff x).1 hx
  have hs_iff := (realize_isSuccFormula_iff x s).1 hs
  refine (realize_isFiniteOrdinalFormula_iff s).2
    ⟨isOrdinal_succ hord hs, Or.inr ⟨x, (hs_iff x).2 (Or.inr rfl), hs⟩, fun y hy ↦ ?_⟩
  rcases (hs_iff y).1 hy with hyx | rfl
  · rcases hmem y hyx with h0 | ⟨k, hkx, hk⟩
    exacts [Or.inl h0, Or.inr ⟨k, (hs_iff k).2 (Or.inl hkx), hk⟩]
  · rcases hx0 with h0 | ⟨k, hkx, hk⟩
    exacts [Or.inl h0, Or.inr ⟨k, (hs_iff k).2 (Or.inl hkx), hk⟩]

end SetPredicates

end Papers.arxiv_2309_11634
