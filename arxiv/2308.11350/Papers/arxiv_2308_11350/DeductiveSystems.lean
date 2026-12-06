module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The
   intuitionistic-like logic based on a poset", arXiv:2308.11350,
   https://arxiv.org/abs/2308.11350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11350.Implication

/-!
# Deductive Systems and Induced Equivalence Relations on Bounded Posets with ACC

This module formalizes Section 5 of Ivan Chajda and Helmut Länger, *"The intuitionistic-like
logic based on a poset"* (`arXiv:2308.11350v1`), introducing deductive systems $D \subseteq 2^P
\setminus \{\emptyset\}$, substitution properties for equivalence relations on $2^P \setminus
\{\emptyset\}$ with respect to $\odot$ and $\to$, the Csákány-type binary operator $t(x, y) =
(x \to y) \odot (y \to x)$, kernels $[1]\Phi$ as deductive systems, and the
relation $\Theta(D)$ induced by a deductive system under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.NonemptySubset`: the carrier $2^P \setminus \{\emptyset\}$ of
  nonempty subsets of $P$, with `singletonNE`, `elemImpNE`, `setImpNE`, `elemConjNE`, and
  `setConjNE`.
- `Papers.arxiv_2308_11350.IsDeductiveSystem`: deductive systems of a bounded poset with ACC
  (Definition 5.1).
- `Papers.arxiv_2308_11350.IsDeductiveSystem.modus_ponens`: Modus Ponens closure in a deductive
  system (Remark 5.2).
- `Papers.arxiv_2308_11350.HasSubstConj`, `Papers.arxiv_2308_11350.HasSubstImp`,
  `Papers.arxiv_2308_11350.kernelClass`: substitution properties wrt $\odot$ and $\to$ and the
  top equivalence class $[1]\Phi$ (Definition 5.4).
- `Papers.arxiv_2308_11350.rel_singletonNE_iff_mem_kernelClass`,
  `Papers.arxiv_2308_11350.rel_singletonNE_iff_of_kernelClass_eq`,
  `Papers.arxiv_2308_11350.setOf_rel_singletonNE_eq_of_kernelClass_eq`,
  `Papers.arxiv_2308_11350.csakanyTerm_eq_singleton_top_iff`,
  `isDeductiveSystem_kernelClass`: kernel characterization, weak regularity on $P^2$ (Corollary
  5.6), the Csákány operator $t(a, b) = \{1\}
  \iff a = b$ (Proposition 5.7), and $[1]\Phi$ as a deductive system.
- `Papers.arxiv_2308_11350.inducedRel`,
  `Papers.arxiv_2308_11350.equivalence_inducedRel_singletonNE`,
  `Papers.arxiv_2308_11350.inducedRel_singletonNE_top_iff`,
  `Papers.arxiv_2308_11350.setOf_inducedRel_singletonNE_top_eq`,
  `Papers.arxiv_2308_11350.inducedRel_elemImpNE_of_inducedRel_singletonNE`: the relation
  $\Theta(E)$ induced by $E \subseteq 2^P \setminus \{\emptyset\}$ (Definition 5.9) and its
  properties when $E = D$ is a deductive system (Theorem 5.10).

## Source correspondence

- `main.tex` (Definition 5.1, lines 498–506):
  `IsDeductiveSystem`.
- `main.tex` (Remark 5.2, lines 510–512):
  `IsDeductiveSystem.modus_ponens`.
- `main.tex` (Definition 5.4, lines 589–601): `HasSubstConj`,
  `HasSubstImp`, and `kernelClass`.
- `main.tex` (Lemma 5.5, lines 605–619):
  `rel_singletonNE_iff_mem_kernelClass`.
- `main.tex` (Corollary 5.6, lines 623–625):
  `rel_singletonNE_iff_of_kernelClass_eq`, `setOf_rel_singletonNE_eq_of_kernelClass_eq`.
- `main.tex` (Proposition 5.7, lines 629–647): `csakanyTerm`,
  `csakanyTerm_eq_singleton_top_iff`.
- `main.tex` (Theorem 5.8, lines 651–669):
  `isDeductiveSystem_kernelClass`.
- `main.tex` (Definition 5.9, lines 673–679): `inducedRel`.
- `main.tex` (Theorem 5.10, lines 683–703):
  - (i) `equivalence_inducedRel_singletonNE`;
  - (ii) `inducedRel_singletonNE_top_iff`, `setOf_inducedRel_singletonNE_top_eq`;
  - (iii) `inducedRel_elemImpNE_of_inducedRel_singletonNE`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11350

/-- The type $2^P \setminus \{\emptyset\}$ of nonempty subsets of $P$. -/
@[nolint defsWithUnderscore]
abbrev NonemptySubset (P : Type*) :=
  {A : Set P // A.Nonempty}

/-- Embed an element $x \in P$ into $2^P \setminus \{\emptyset\}$ as the singleton $\{x\}$. -/
@[nolint defsWithUnderscore]
def singletonNE {P : Type*} (x : P) : NonemptySubset P :=
  ⟨{x}, Set.singleton_nonempty x⟩

lemma singletonNE_def {P : Type*} (x : P) :
    singletonNE x = ⟨{x}, Set.singleton_nonempty x⟩ := by rfl

@[simp]
lemma val_singletonNE {P : Type*} (x : P) : (singletonNE x : Set P) = {x} := by rfl

/-- `singletonNE` is injective. -/
theorem singletonNE_injective {P : Type*} : Function.Injective (singletonNE (P := P)) := by
  intro x y h
  have hval : (singletonNE x : Set P) = (singletonNE y : Set P) := congrArg Subtype.val h
  rw [val_singletonNE, val_singletonNE] at hval
  exact Set.singleton_injective hval

@[simp]
lemma singletonNE_inj {P : Type*} {x y : P} : singletonNE x = singletonNE y ↔ x = y :=
  singletonNE_injective.eq_iff

section BoundedOrderACC

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [WellFoundedGT P]

/-- Element unsharp implication $a \to b$ packaged as a nonempty subset of $P$. -/
@[nolint defsWithUnderscore]
def elemImpNE (a b : P) : NonemptySubset P :=
  ⟨elemImp a b, elemImp_nonempty a b⟩

lemma elemImpNE_def (a b : P) : elemImpNE a b = ⟨elemImp a b, elemImp_nonempty a b⟩ := by rfl

@[simp]
lemma val_elemImpNE (a b : P) : (elemImpNE a b : Set P) = elemImp a b := by rfl

/-- Subset unsharp implication $A \to B$ packaged as a nonempty subset of $P$. -/
@[nolint defsWithUnderscore]
def setImpNE (A B : NonemptySubset P) : NonemptySubset P :=
  ⟨setImp A.1 B.1, setImp_nonempty A.1 B.2⟩

lemma setImpNE_def (A B : NonemptySubset P) :
    setImpNE A B = ⟨setImp A.1 B.1, setImp_nonempty A.1 B.2⟩ := by rfl

@[simp]
lemma val_setImpNE (A B : NonemptySubset P) : (setImpNE A B : Set P) = setImp A.1 B.1 := by rfl

/-- Element unsharp conjunction $a \odot b$ packaged as a nonempty subset of $P$. -/
@[nolint defsWithUnderscore]
def elemConjNE (a b : P) : NonemptySubset P :=
  ⟨elemConj a b, elemConj_nonempty a b⟩

lemma elemConjNE_def (a b : P) : elemConjNE a b = ⟨elemConj a b, elemConj_nonempty a b⟩ := by rfl

@[simp]
lemma val_elemConjNE (a b : P) : (elemConjNE a b : Set P) = elemConj a b := by rfl

/-- Subset unsharp conjunction $A \odot B$ packaged as a nonempty subset of $P$. -/
@[nolint defsWithUnderscore]
def setConjNE (A B : NonemptySubset P) : NonemptySubset P :=
  ⟨setConj A.1 B.1, setConj_nonempty A.2 B.2⟩

lemma setConjNE_def (A B : NonemptySubset P) :
    setConjNE A B = ⟨setConj A.1 B.1, setConj_nonempty A.2 B.2⟩ := by rfl

@[simp]
lemma val_setConjNE (A B : NonemptySubset P) : (setConjNE A B : Set P) = setConj A.1 B.1 := by rfl

@[simp]
lemma setImpNE_singletonNE_singletonNE (a b : P) :
    setImpNE (singletonNE a) (singletonNE b) = elemImpNE a b := by
  apply Subtype.ext
  rw [val_setImpNE, val_singletonNE, val_singletonNE, val_elemImpNE, setImp_singleton_singleton]

@[simp]
lemma setConjNE_singletonNE_singletonNE (a b : P) :
    setConjNE (singletonNE a) (singletonNE b) = elemConjNE a b := by
  apply Subtype.ext
  rw [val_setConjNE, val_singletonNE, val_singletonNE, val_elemConjNE, setConj_singleton_singleton]

/-- Commutativity of `elemConjNE`. -/
theorem elemConjNE_comm (a b : P) : elemConjNE a b = elemConjNE b a := by
  apply Subtype.ext
  rw [val_elemConjNE, val_elemConjNE, elemConj_comm]

@[simp]
lemma elemConjNE_top_right (x : P) : elemConjNE x (⊤ : P) = singletonNE x := by
  apply Subtype.ext
  rw [val_elemConjNE, val_singletonNE, elemConj_top_right]

lemma setConjNE_singletonNE_top_right (x : P) :
    setConjNE (singletonNE x) (singletonNE (⊤ : P)) = singletonNE x := by
  rw [setConjNE_singletonNE_singletonNE, elemConjNE_top_right]

@[simp]
lemma setConjNE_singletonNE_elemImpNE (a b : P) :
    setConjNE (singletonNE a) (elemImpNE a b) = elemConjNE a b := by
  apply Subtype.ext
  rw [val_setConjNE, val_singletonNE, val_elemImpNE, val_elemConjNE, setConj_singleton_elemImp]

@[simp]
lemma setImpNE_singletonNE_top_elemImpNE (c d : P) :
    setImpNE (singletonNE (⊤ : P)) (elemImpNE c d) = elemImpNE c d := by
  apply Subtype.ext
  rw [val_setImpNE, val_singletonNE, val_elemImpNE,
    setImp_singleton_top_of_isAntichain (isAntichain_elemImp c d)]

@[simp]
lemma elemImpNE_top_left (a : P) : elemImpNE (⊤ : P) a = singletonNE a := by
  apply Subtype.ext
  rw [val_elemImpNE, val_singletonNE, elemImp_top_left]

lemma setImpNE_singletonNE_top_singletonNE (a : P) :
    setImpNE (singletonNE (⊤ : P)) (singletonNE a) = singletonNE a := by
  rw [setImpNE_singletonNE_singletonNE, elemImpNE_top_left]

@[simp]
lemma elemImpNE_self (a : P) : elemImpNE a a = singletonNE (⊤ : P) := by
  apply Subtype.ext
  rw [val_elemImpNE, val_singletonNE]
  exact (elemImp_eq_singleton_top_iff a a).mpr le_rfl

@[simp]
lemma elemImpNE_top_right (a : P) : elemImpNE a (⊤ : P) = singletonNE (⊤ : P) := by
  apply Subtype.ext
  rw [val_elemImpNE, val_singletonNE]
  exact (elemImp_eq_singleton_top_iff a ⊤).mpr le_top

@[simp]
lemma setImpNE_elemImpNE_self (c a : P) :
    setImpNE (elemImpNE c a) (elemImpNE c a) = singletonNE (⊤ : P) := by
  apply Subtype.ext
  rw [val_setImpNE, val_elemImpNE, val_singletonNE]
  exact (setImp_eq_singleton_top_iff (elemImp c a) (elemImp c a)).mpr (setLE1_refl _)

/-- A *deductive system* of a bounded poset $\mathbf P = (P, \le, \bot, \top)$ satisfying the
ascending chain condition is a subset $D \subseteq 2^P \setminus \{\emptyset\}$ containing
$\{\top\}$, closed under Modus Ponens on element implications, and preserving mutual element
implications under left and right implication contexts. -/
structure IsDeductiveSystem (D : Set (NonemptySubset P)) : Prop where
  /-- $\{\top\} \in D$. -/
  top_mem : singletonNE (⊤ : P) ∈ D
  /-- $x \to y \in D$ and $(x \to y) \to (z \to u) \in D$ imply $z \to u \in D$. -/
  imp_mp : ∀ x y z u : P,
    elemImpNE x y ∈ D → setImpNE (elemImpNE x y) (elemImpNE z u) ∈ D → elemImpNE z u ∈ D
  /-- $x \to y, y \to x \in D$ imply $(z \to x) \to (z \to y) \in D$ and
  $(x \to z) \to (y \to z) \in D$. -/
  imp_congr : ∀ x y z : P,
    elemImpNE x y ∈ D → elemImpNE y x ∈ D →
      setImpNE (elemImpNE z x) (elemImpNE z y) ∈ D ∧
        setImpNE (elemImpNE x z) (elemImpNE y z) ∈ D

/-- Every deductive system $D$ is closed under Modus Ponens on elements of $P$: if $\{x\} \in D$
and $x \to y \in D$, then $\{y\} \in D$. -/
theorem IsDeductiveSystem.modus_ponens {D : Set (NonemptySubset P)} (hD : IsDeductiveSystem D)
    {x y : P} (hx : singletonNE x ∈ D) (hxy : elemImpNE x y ∈ D) :
    singletonNE y ∈ D := by
  have h1x : elemImpNE (⊤ : P) x ∈ D := by
    rwa [elemImpNE_top_left]
  have h1x1y : setImpNE (elemImpNE (⊤ : P) x) (elemImpNE (⊤ : P) y) ∈ D := by
    rwa [elemImpNE_top_left, elemImpNE_top_left, setImpNE_singletonNE_singletonNE]
  have h1y : elemImpNE (⊤ : P) y ∈ D := hD.imp_mp ⊤ x ⊤ y h1x h1x1y
  rwa [elemImpNE_top_left] at h1y

/-- An equivalence relation $\Phi$ on $2^P \setminus \{\emptyset\}$ satisfies the *substitution
property with respect to $\odot$* if $\{\top\} \mathrel{\Phi} (x \to y)$ implies
$\{x\} \odot \{\top\} \mathrel{\Phi} \{x\} \odot (x \to y)$ for all $x, y \in P$. -/
@[nolint defsWithUnderscore]
def HasSubstConj (Φ : Setoid (NonemptySubset P)) : Prop :=
  ∀ x y : P,
    Φ (singletonNE (⊤ : P)) (elemImpNE x y) →
      Φ (setConjNE (singletonNE x) (singletonNE ⊤)) (setConjNE (singletonNE x) (elemImpNE x y))

lemma hasSubstConj_def (Φ : Setoid (NonemptySubset P)) :
    HasSubstConj Φ ↔
      ∀ x y : P,
        Φ (singletonNE (⊤ : P)) (elemImpNE x y) →
          Φ (setConjNE (singletonNE x) (singletonNE ⊤))
            (setConjNE (singletonNE x) (elemImpNE x y)) := by rfl

/-- An equivalence relation $\Phi$ on $2^P \setminus \{\emptyset\}$ satisfies the *substitution
property with respect to $\to$*. -/
structure HasSubstImp (Φ : Setoid (NonemptySubset P)) : Prop where
  /-- $\{x\} \mathrel{\Phi} \{y\} \implies (x \to x) \mathrel{\Phi} (x \to y)$. -/
  subst_self : ∀ x y : P,
    Φ (singletonNE x) (singletonNE y) → Φ (elemImpNE x x) (elemImpNE x y)
  /-- $\{x\} \mathrel{\Phi} \{y\} \implies ((z \to x) \to (z \to x)) \mathrel{\Phi}
  ((z \to x) \to (z \to y))$. -/
  subst_left : ∀ x y z : P,
    Φ (singletonNE x) (singletonNE y) →
      Φ (setImpNE (elemImpNE z x) (elemImpNE z x)) (setImpNE (elemImpNE z x) (elemImpNE z y))
  /-- $\{x\} \mathrel{\Phi} \{y\} \implies ((x \to z) \to (x \to z)) \mathrel{\Phi}
  ((x \to z) \to (y \to z))$. -/
  subst_right : ∀ x y z : P,
    Φ (singletonNE x) (singletonNE y) →
      Φ (setImpNE (elemImpNE x z) (elemImpNE x z)) (setImpNE (elemImpNE x z) (elemImpNE y z))
  /-- $\{\top\} \mathrel{\Phi} (x \to y) \implies (\{\top\} \to (z \to u)) \mathrel{\Phi}
  ((x \to y) \to (z \to u))$. -/
  subst_top_imp : ∀ x y z u : P,
    Φ (singletonNE (⊤ : P)) (elemImpNE x y) →
      Φ (setImpNE (singletonNE ⊤) (elemImpNE z u)) (setImpNE (elemImpNE x y) (elemImpNE z u))

end BoundedOrderACC

section TopKernel

variable {P : Type*} [Top P]

/-- The kernel
$[\{\top\}]\Phi = \{A \in 2^P \setminus \{\emptyset\} \mid \{\top\} \mathrel{\Phi} A\}$ of an
equivalence relation $\Phi$ on $2^P \setminus \{\emptyset\}$. -/
@[nolint defsWithUnderscore]
def kernelClass (Φ : Setoid (NonemptySubset P)) : Set (NonemptySubset P) :=
  {A : NonemptySubset P | Φ (singletonNE (⊤ : P)) A}

lemma kernelClass_def (Φ : Setoid (NonemptySubset P)) :
    kernelClass Φ = {A : NonemptySubset P | Φ (singletonNE (⊤ : P)) A} := by rfl

@[simp]
lemma mem_kernelClass_iff {Φ : Setoid (NonemptySubset P)} {A : NonemptySubset P} :
    A ∈ kernelClass Φ ↔ Φ (singletonNE (⊤ : P)) A := by rfl

end TopKernel

section Csakany

variable {P : Type*} [PartialOrder P]

/-- The Csákány-type binary operator $t(x, y) := (x \to y) \odot (y \to x)$ on $P$. -/
@[nolint defsWithUnderscore]
def csakanyTerm (x y : P) : Set P :=
  setConj (elemImp x y) (elemImp y x)

lemma csakanyTerm_def (x y : P) :
    csakanyTerm x y = setConj (elemImp x y) (elemImp y x) := by rfl

/-- In any bounded poset, $t(a, b) = \{\top\}$ if and only if $a = b$. -/
theorem csakanyTerm_eq_singleton_top_iff [BoundedOrder P] (a b : P) :
    csakanyTerm a b = {⊤} ↔ a = b := by
  constructor
  · intro ht
    have htop_mem : (⊤ : P) ∈ csakanyTerm a b := by rw [ht]; exact Set.mem_singleton ⊤
    rw [csakanyTerm_def, setConj_def] at htop_mem
    have hcone : (⊤ : P) ∈ setLowerCone (elemImp a b) (elemImp b a) :=
      maxSet_subset _ htop_mem
    obtain ⟨x, hx, y, hy, htx, hty⟩ := mem_setLowerCone_iff.mp hcone
    have hx_top : x = ⊤ := top_le_iff.mp htx
    have hy_top : y = ⊤ := top_le_iff.mp hty
    subst hx_top
    subst hy_top
    rw [elemImp_def] at hx hy
    have hab : elemImp a b = {⊤} := by
      rw [elemImp_def]
      exact maxSet_eq_singleton_top_of_mem (maxSet_subset _ hx)
    have hba : elemImp b a = {⊤} := by
      rw [elemImp_def]
      exact maxSet_eq_singleton_top_of_mem (maxSet_subset _ hy)
    exact le_antisymm ((elemImp_eq_singleton_top_iff a b).mp hab)
      ((elemImp_eq_singleton_top_iff b a).mp hba)
  · rintro rfl
    have haa : elemImp a a = {⊤} := (elemImp_eq_singleton_top_iff a a).mpr le_rfl
    rw [csakanyTerm_def, haa, setConj_singleton_singleton, elemConj_top_right]

end Csakany

section SubstitutionAndInducedRel

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [WellFoundedGT P]

/-- If $\Phi$ satisfies the substitution properties with respect to $\odot$ and $\to$, then
$\{a\} \mathrel{\Phi} \{b\}$ if and only if $a \to b, b \to a \in [\{\top\}]\Phi$. -/
theorem rel_singletonNE_iff_mem_kernelClass {Φ : Setoid (NonemptySubset P)}
    (hConj : HasSubstConj Φ) (hImp : HasSubstImp Φ) (a b : P) :
    Φ (singletonNE a) (singletonNE b) ↔
      elemImpNE a b ∈ kernelClass Φ ∧ elemImpNE b a ∈ kernelClass Φ := by
  constructor
  · intro hab
    refine ⟨?_, ?_⟩
    · have h1 := hImp.subst_self a b hab
      rw [elemImpNE_self] at h1
      exact mem_kernelClass_iff.mpr h1
    · have h2 := hImp.subst_self b a (Φ.symm hab)
      rw [elemImpNE_self] at h2
      exact mem_kernelClass_iff.mpr h2
  · rintro ⟨hab, hba⟩
    have hConj' := (hasSubstConj_def Φ).mp hConj
    have ha : Φ (singletonNE a) (elemConjNE a b) := by
      have h := hConj' a b (mem_kernelClass_iff.mp hab)
      rwa [setConjNE_singletonNE_top_right, setConjNE_singletonNE_elemImpNE] at h
    have hb : Φ (singletonNE b) (elemConjNE b a) := by
      have h := hConj' b a (mem_kernelClass_iff.mp hba)
      rwa [setConjNE_singletonNE_top_right, setConjNE_singletonNE_elemImpNE] at h
    rw [elemConjNE_comm] at hb
    exact Φ.trans ha (Φ.symm hb)

/-- Weak regularity on elements: if $\Phi$ and $\Psi$ satisfy the substitution properties with
respect to $\odot$ and $\to$ and have equal kernels $[\{\top\}]\Phi = [\{\top\}]\Psi$, then $\Phi$
and $\Psi$ agree on all singletons $\{a\}, \{b\}$ ($a, b \in P$). -/
theorem rel_singletonNE_iff_of_kernelClass_eq {Φ Ψ : Setoid (NonemptySubset P)}
    (hΦConj : HasSubstConj Φ) (hΦImp : HasSubstImp Φ)
    (hΨConj : HasSubstConj Ψ) (hΨImp : HasSubstImp Ψ)
    (hker : kernelClass Φ = kernelClass Ψ) (a b : P) :
    Φ (singletonNE a) (singletonNE b) ↔ Ψ (singletonNE a) (singletonNE b) := by
  rw [rel_singletonNE_iff_mem_kernelClass hΦConj hΦImp,
    rel_singletonNE_iff_mem_kernelClass hΨConj hΨImp, hker]

/-- Set-level form of weak regularity on $P \times P$: equal kernels imply equal restrictions
$\Phi \cap P^2 = \Psi \cap P^2$. -/
theorem setOf_rel_singletonNE_eq_of_kernelClass_eq {Φ Ψ : Setoid (NonemptySubset P)}
    (hΦConj : HasSubstConj Φ) (hΦImp : HasSubstImp Φ)
    (hΨConj : HasSubstConj Ψ) (hΨImp : HasSubstImp Ψ)
    (hker : kernelClass Φ = kernelClass Ψ) :
    {p : P × P | Φ (singletonNE p.1) (singletonNE p.2)} =
      {p : P × P | Ψ (singletonNE p.1) (singletonNE p.2)} := by
  ext ⟨a, b⟩
  exact rel_singletonNE_iff_of_kernelClass_eq hΦConj hΦImp hΨConj hΨImp hker a b

/-- If $\Phi$ is an equivalence relation on $2^P \setminus \{\emptyset\}$ satisfying the
substitution properties with respect to $\odot$ and $\to$, then its kernel $[\{\top\}]\Phi$ is a
deductive system of $\mathbf P$. -/
theorem isDeductiveSystem_kernelClass {Φ : Setoid (NonemptySubset P)}
    (hConj : HasSubstConj Φ) (hImp : HasSubstImp Φ) :
    IsDeductiveSystem (kernelClass Φ) where
  top_mem := mem_kernelClass_iff.mpr (Φ.refl (singletonNE ⊤))
  imp_mp a b c d hab habcd := by
    have h1 := hImp.subst_top_imp a b c d (mem_kernelClass_iff.mp hab)
    rw [setImpNE_singletonNE_top_elemImpNE] at h1
    exact mem_kernelClass_iff.mpr (Φ.trans (mem_kernelClass_iff.mp habcd) (Φ.symm h1))
  imp_congr a b c hab hba := by
    have hab_eq : Φ (singletonNE a) (singletonNE b) :=
      (rel_singletonNE_iff_mem_kernelClass hConj hImp a b).mpr ⟨hab, hba⟩
    refine ⟨?_, ?_⟩
    · have h1 := hImp.subst_left a b c hab_eq
      rw [setImpNE_elemImpNE_self] at h1
      exact mem_kernelClass_iff.mpr h1
    · have h2 := hImp.subst_right a b c hab_eq
      rw [setImpNE_elemImpNE_self] at h2
      exact mem_kernelClass_iff.mpr h2

/-- The binary relation $\Theta(E)$ on $2^P \setminus \{\emptyset\}$ induced by a subset
$E \subseteq 2^P \setminus \{\emptyset\}$, holding on $(A, B)$ if and only if $A \to B \in E$ and
$B \to A \in E$. -/
@[nolint defsWithUnderscore]
def inducedRel (E : Set (NonemptySubset P)) (A B : NonemptySubset P) : Prop :=
  setImpNE A B ∈ E ∧ setImpNE B A ∈ E

lemma inducedRel_def (E : Set (NonemptySubset P)) (A B : NonemptySubset P) :
    inducedRel E A B ↔ setImpNE A B ∈ E ∧ setImpNE B A ∈ E := by rfl

/-- If $D$ is a deductive system of $\mathbf P$, then the restriction of $\Theta(D)$ to singletons
is an equivalence relation on $P$. -/
theorem equivalence_inducedRel_singletonNE {D : Set (NonemptySubset P)} (hD : IsDeductiveSystem D) :
    Equivalence (fun x y : P ↦ inducedRel D (singletonNE x) (singletonNE y)) where
  refl x := by
    rw [inducedRel_def, setImpNE_singletonNE_singletonNE, elemImpNE_self]
    exact ⟨hD.top_mem, hD.top_mem⟩
  symm h := by
    rw [inducedRel_def] at h ⊢
    exact ⟨h.2, h.1⟩
  trans {a b c} hab hbc := by
    rw [inducedRel_def, setImpNE_singletonNE_singletonNE, setImpNE_singletonNE_singletonNE]
      at hab hbc ⊢
    refine ⟨?_, ?_⟩
    · have h1 := (hD.imp_congr b a c hab.2 hab.1).2
      exact hD.imp_mp b c a c hbc.1 h1
    · have h2 := (hD.imp_congr b a c hab.2 hab.1).1
      exact hD.imp_mp c b c a hbc.2 h2

/-- For every deductive system $D$ of $\mathbf P$ and every $a \in P$, $(\{\top\}, \{a\}) \in
\Theta(D)$ if and only if $\{a\} \in D$. -/
theorem inducedRel_singletonNE_top_iff {D : Set (NonemptySubset P)} (hD : IsDeductiveSystem D)
    (a : P) :
    inducedRel D (singletonNE (⊤ : P)) (singletonNE a) ↔ singletonNE a ∈ D := by
  rw [inducedRel_def, setImpNE_singletonNE_top_singletonNE, setImpNE_singletonNE_singletonNE,
    elemImpNE_top_right]
  exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, hD.top_mem⟩⟩

/-- Set-level kernel identity $[\{\top\}](\Theta(D) \cap P^2) = D \cap P$ for a deductive system
$D$ of $\mathbf P$. -/
theorem setOf_inducedRel_singletonNE_top_eq {D : Set (NonemptySubset P)}
    (hD : IsDeductiveSystem D) :
    {a : P | inducedRel D (singletonNE (⊤ : P)) (singletonNE a)} =
      {a : P | singletonNE a ∈ D} := by
  ext a
  exact inducedRel_singletonNE_top_iff hD a

/-- If $D$ is a deductive system of $\mathbf P$ and $(\{x\}, \{y\}) \in \Theta(D)$, then
$(z \to x, z \to y) \in \Theta(D)$ and $(x \to z, y \to z) \in \Theta(D)$ for all $z \in P$. -/
theorem inducedRel_elemImpNE_of_inducedRel_singletonNE {D : Set (NonemptySubset P)}
    (hD : IsDeductiveSystem D) {x y : P}
    (hxy : inducedRel D (singletonNE x) (singletonNE y)) (z : P) :
    inducedRel D (elemImpNE z x) (elemImpNE z y) ∧
      inducedRel D (elemImpNE x z) (elemImpNE y z) := by
  rw [inducedRel_def, setImpNE_singletonNE_singletonNE, setImpNE_singletonNE_singletonNE] at hxy
  exact ⟨(inducedRel_def _ _ _).mpr
      ⟨(hD.imp_congr x y z hxy.1 hxy.2).1, (hD.imp_congr y x z hxy.2 hxy.1).1⟩,
    (inducedRel_def _ _ _).mpr
      ⟨(hD.imp_congr x y z hxy.1 hxy.2).2, (hD.imp_congr y x z hxy.2 hxy.1).2⟩⟩

end SubstitutionAndInducedRel

end Papers.arxiv_2308_11350
