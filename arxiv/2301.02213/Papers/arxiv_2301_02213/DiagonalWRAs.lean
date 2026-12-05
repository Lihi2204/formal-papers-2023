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
public import PaperLib.Algebra.Universal.CongruenceIntersection

/-!
# Diagonal Weakening Relation Algebras and Ternary Discriminator Term

Formalization of the first half of Section 5 of Peter Jipsen and Jaš Šemrl,
*Representable and diagonally representable weakening relation algebras* (`arXiv:2301.02213v1`).

## Main declarations

- `IsDiagonal`, `IsRepresentableDiagonal`, `isRepresentableDiagonal_iff`: diagonal weakening
  relation algebras satisfying $1 \cdot 0 = \bot$ and characterization of representations over
  discrete posets.
- `idRel`, `idRel_inter_relComp_self_inter_relTilde_eq_empty`,
  `idRel_inter_relComp_relTilde_inter_relTilde_eq_empty`: relational identities on the diagonal
  (Lemma 3).
- `relD₁`, `relD₂`, `sdiff_nonempty_imp_relD₁_union_relD₂_nonempty`: relational difference
  witnesses along the diagonal (Lemma 4).
- `algD₁`, `algD₂`, `algDelta`, `diagDiscriminatorTerm`,
  `isDiscriminatorTermOn_of_simple_representableDiagonal`: ternary discriminator term on simple
  representable diagonal weakening relation algebras (Theorem 3).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 5
(`main.tex:623-668`):
- `main.tex:625-626`: `IsDiagonal`, `IsRepresentableDiagonal`, `isRepresentableDiagonal_iff`.
- Lemma 3 (`discvar`, `main.tex:630-641`): `idRel_inter_relComp_self_inter_relTilde_eq_empty`,
  `idRel_inter_relComp_relTilde_inter_relTilde_eq_empty`.
- Lemma 4 (`main.tex:642-655`): `relD₁`, `relD₂`, `sdiff_nonempty_imp_relD₁_union_relD₂_nonempty`.
- Theorem 3 (`main.tex:657-667`): `diagDiscriminatorTerm`,
  `isDiscriminatorTermOn_of_simple_representableDiagonal`.

## Formalization notes

None.
-/

public section

universe u v

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_2301_02213

/-! ### Diagonal Weakening Relation Algebras -/

section DiagonalAlgebras

/-- A bounded cyclic involutive unital $d\ell$-magma `A` is *diagonal* if $1 \cdot 0 = \bot$,
i.e., `1 ⊓ (~1) = ⊥`. -/
def IsDiagonal (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  (1 : A) ⊓ (~1) = ⊥

/-- Definitional unfolding of `IsDiagonal`. -/
theorem isDiagonal_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsDiagonal A = ((1 : A) ⊓ (~1) = ⊥) := by
  unfold IsDiagonal; rfl

/-- Characterization of `IsDiagonal`. -/
@[simp, grind =]
theorem isDiagonal_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsDiagonal A ↔ (1 : A) ⊓ (~1) = ⊥ := by
  unfold IsDiagonal; rfl

/-- `A` is *diagonally representable* over a single poset if it admits a representation
$h : \mathrm{Hom}\ A\ (\mathbf{wk}(X, \le))$ over a discrete poset $(X, \le)$ (where
$x \le y \leftrightarrow x = y$). -/
def IsRepresentableDiagonal (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  ∃ (X : Type u) (_ : PartialOrder X)
    (h : CyclicInvolutiveUnitalDLatticeMagma.Hom A (WeakeningRel X)),
    IsRepresentation h ∧ ∀ x y : X, x ≤ y ↔ x = y

/-- Definitional unfolding of `IsRepresentableDiagonal`. -/
theorem isRepresentableDiagonal_def (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsRepresentableDiagonal A =
      ∃ (X : Type u) (_ : PartialOrder X)
        (h : CyclicInvolutiveUnitalDLatticeMagma.Hom A (WeakeningRel X)),
        IsRepresentation h ∧ ∀ x y : X, x ≤ y ↔ x = y := by
  unfold IsRepresentableDiagonal; rfl

/-- A bounded cyclic involutive unital $d\ell$-magma admits a discrete-poset representation if
and only if it is representable and satisfies the diagonal identity $1 \cdot 0 = \bot$. -/
theorem isRepresentableDiagonal_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    IsRepresentableDiagonal A ↔ IsRepresentable A ∧ IsDiagonal A := by
  constructor
  · rintro ⟨X, instPO, h, hh, hdisc⟩
    refine ⟨⟨X, instPO, h, hh⟩, hh.injective ?_⟩
    rw [h.map_inf, h.map_tilde, h.map_one, h.map_bot]
    ext ⟨x, y⟩
    change (x, y) ∈ (1 : WeakeningRel X) ⊓ ~(1 : WeakeningRel X) ↔ (x, y) ∈ (⊥ : WeakeningRel X)
    simp only [WeakeningRel.mem_inf, WeakeningRel.mem_tilde, WeakeningRel.mem_one,
      WeakeningRel.mem_bot, hdisc]
    exact ⟨fun ⟨hxy, hyx⟩ ↦ hyx hxy.symm, False.elim⟩
  · rintro ⟨⟨X, instPO, h, hh⟩, hdiag⟩
    refine ⟨X, instPO, h, hh, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ le_rfl⟩⟩
    have h10 : h ((1 : A) ⊓ (~1)) = h ⊥ := congrArg h hdiag
    rw [h.map_inf, h.map_tilde, h.map_one, h.map_bot] at h10
    have hmem : (x, y) ∉ (1 : WeakeningRel X) ⊓ ~(1 : WeakeningRel X) := by
      rw [h10]
      exact id
    simp only [WeakeningRel.mem_inf, WeakeningRel.mem_tilde, WeakeningRel.mem_one,
      not_and, not_not] at hmem
    exact le_antisymm hxy (hmem hxy)

end DiagonalAlgebras

/-! ### Relational Identities on the Diagonal (Lemmas 3 and 4) -/

section RelationalIdentities

/-- The diagonal relation $\mathrm{id}_X = \{(x, x) \mid x \in X\}$. -/
def idRel (X : Type u) : Set (X × X) :=
  {p : X × X | p.1 = p.2}

/-- Membership characterization for `idRel`. -/
@[simp, grind =]
theorem mem_idRel {X : Type u} {p : X × X} : p ∈ idRel X ↔ p.1 = p.2 := by
  unfold idRel; rfl

/-- **Lemma 3 (part 1)**: For any binary relation $R \subseteq X^2$,
$1 \cdot (R ; (R \cdot {\sim} R)) = \bot$. -/
theorem idRel_inter_relComp_self_inter_relTilde_eq_empty {X : Type u} (R : Set (X × X)) :
    idRel X ∩ relComp R (R ∩ relTilde R) = ∅ := by
  ext ⟨x, x'⟩
  simp only [Set.mem_inter_iff, mem_idRel, mem_relComp, mem_relTilde, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨hxx, y, hxy, _, hyx⟩
  subst hxx
  exact hyx hxy

/-- **Lemma 3 (part 2)**: For any binary relation $R \subseteq X^2$,
$1 \cdot ({\sim} R ; (R \cdot {\sim} R)) = \bot$. -/
theorem idRel_inter_relComp_relTilde_inter_relTilde_eq_empty {X : Type u} (R : Set (X × X)) :
    idRel X ∩ relComp (relTilde R) (R ∩ relTilde R) = ∅ := by
  ext ⟨x, x'⟩
  simp only [Set.mem_inter_iff, mem_idRel, mem_relComp, mem_relTilde, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨hxx, y, hxy, hyx, _⟩
  subst hxx
  exact hxy hyx

/-- First relational difference witness $d_1(R, S) = 1 \cdot (R ; (S \cdot {\sim} S))$. -/
def relD₁ {X : Type u} (R S : Set (X × X)) : Set (X × X) :=
  idRel X ∩ relComp R (S ∩ relTilde S)

/-- Membership characterization for `relD₁`. -/
@[simp, grind =]
theorem mem_relD₁ {X : Type u} {R S : Set (X × X)} {p : X × X} :
    p ∈ relD₁ R S ↔ p.1 = p.2 ∧ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S ∧ (p.2, y) ∉ S := by
  unfold relD₁; simp only [Set.mem_inter_iff, mem_idRel, mem_relComp, mem_relTilde]

/-- Second relational difference witness $d_2(R, S) = 1 \cdot ({\sim} S ; (R \cdot {\sim} S))$. -/
def relD₂ {X : Type u} (R S : Set (X × X)) : Set (X × X) :=
  idRel X ∩ relComp (relTilde S) (R ∩ relTilde S)

/-- Membership characterization for `relD₂`. -/
@[simp, grind =]
theorem mem_relD₂ {X : Type u} {R S : Set (X × X)} {p : X × X} :
    p ∈ relD₂ R S ↔
      p.1 = p.2 ∧ ∃ y : X, (y, p.1) ∉ S ∧ (y, p.2) ∈ R ∧ (p.2, y) ∉ S := by
  unfold relD₂
  simp only [Set.mem_inter_iff, mem_idRel, mem_relComp, mem_relTilde]

/-- **Lemma 4**: If $R \setminus S \neq \emptyset$, then
$d_1(R, S) \cup d_2(R, S) \neq \emptyset$. -/
theorem sdiff_nonempty_imp_relD₁_union_relD₂_nonempty {X : Type u} {R S : Set (X × X)}
    (h : (R \ S).Nonempty) : (relD₁ R S ∪ relD₂ R S).Nonempty := by
  obtain ⟨⟨x, y⟩, hxyR, hxyS⟩ := h
  by_cases hyxS : (y, x) ∈ S
  · exact ⟨(x, x), Or.inl (mem_relD₁.mpr ⟨rfl, y, hxyR, hyxS, hxyS⟩)⟩
  · refine ⟨(y, y), Or.inr ?_⟩
    rw [mem_relD₂]
    exact ⟨rfl, x, hxyS, hxyR, hyxS⟩

end RelationalIdentities

/-! ### Discriminator Term on Simple Diagonal Weakening Relation Algebras (Theorem 3) -/

section DiscriminatorTerm

/-- Algebraic term $d_1(s, t) = s ; (t \cdot {\sim} t) \cdot 1$. -/
def algD₁ {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) : A :=
  s * (t ⊓ ~t) ⊓ 1

/-- Definitional unfolding of `algD₁`. -/
theorem algD₁_def {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) :
    algD₁ s t = s * (t ⊓ ~t) ⊓ 1 := by
  unfold algD₁; rfl

/-- Algebraic term $d_2(s, t) = {\sim} t ; (s \cdot {\sim} t) \cdot 1$. -/
def algD₂ {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) : A :=
  (~t) * (s ⊓ ~t) ⊓ 1

/-- Definitional unfolding of `algD₂`. -/
theorem algD₂_def {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) :
    algD₂ s t = (~t) * (s ⊓ ~t) ⊓ 1 := by
  unfold algD₂; rfl

/-- Algebraic discriminator indicator $\Delta(s, t) = \top ; ((d_1(s, t) + d_2(s, t)) +
(d_1(t, s) + d_2(t, s))) ; \top$. -/
def algDelta {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) : A :=
  ⊤ * ((algD₁ s t ⊔ algD₂ s t) ⊔ (algD₁ t s ⊔ algD₂ t s)) * ⊤

/-- Definitional unfolding of `algDelta`. -/
theorem algDelta_def {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] (s t : A) :
    algDelta s t = ⊤ * ((algD₁ s t ⊔ algD₂ s t) ⊔ (algD₁ t s ⊔ algD₂ t s)) * ⊤ := by
  unfold algDelta; rfl

/-- Formal language term for $d_1(s, t) = (s ; (t \cdot {\sim} t)) \cdot 1$. -/
def termD₁ {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  wkTermInf (wkTermMul s (wkTermInf t (wkTermTilde t))) wkTermOne

/-- Definitional unfolding of `termD₁`. -/
theorem termD₁_def {α : Type*} (s t : wkRALang.Term α) :
    termD₁ s t = wkTermInf (wkTermMul s (wkTermInf t (wkTermTilde t))) wkTermOne := by
  unfold termD₁; rfl

/-- Formal language term for $d_2(s, t) = ({\sim} t ; (s \cdot {\sim} t)) \cdot 1$. -/
def termD₂ {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  wkTermInf (wkTermMul (wkTermTilde t) (wkTermInf s (wkTermTilde t))) wkTermOne

/-- Definitional unfolding of `termD₂`. -/
theorem termD₂_def {α : Type*} (s t : wkRALang.Term α) :
    termD₂ s t = wkTermInf (wkTermMul (wkTermTilde t) (wkTermInf s (wkTermTilde t))) wkTermOne := by
  unfold termD₂; rfl

/-- Formal language term for $\Delta(s, t) = \top ; ((d_1(s, t) + d_2(s, t)) +
(d_1(t, s) + d_2(t, s))) ; \top$. -/
def termDelta {α : Type*} (s t : wkRALang.Term α) : wkRALang.Term α :=
  wkTermMul (wkTermMul wkTermTop
    (wkTermSup (wkTermSup (termD₁ s t) (termD₂ s t)) (wkTermSup (termD₁ t s) (termD₂ t s))))
    wkTermTop

/-- Definitional unfolding of `termDelta`. -/
theorem termDelta_def {α : Type*} (s t : wkRALang.Term α) :
    termDelta s t =
      wkTermMul (wkTermMul wkTermTop
        (wkTermSup (wkTermSup (termD₁ s t) (termD₂ s t)) (wkTermSup (termD₁ t s) (termD₂ t s))))
        wkTermTop := by
  unfold termDelta; rfl

/-- Realization of `termDelta s t` evaluates to `algDelta (s.realize v) (t.realize v)`. -/
@[simp, grind =]
theorem realize_termDelta {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] {α : Type*}
    (s t : wkRALang.Term α) (v : α → A) :
    (termDelta s t).realize v = algDelta (s.realize v) (t.realize v) := by
  unfold termDelta termD₁ termD₂ algDelta algD₁ algD₂
  simp

/-- The ternary discriminator term
$d(a, b, c) = (\Delta(a, b) \cdot a) + ({\sim}\Delta(a, b) \cdot c)$
in `wkRALang.Term (Fin 3)`. -/
def diagDiscriminatorTerm : wkRALang.Term (Fin 3) :=
  wkTermSup
    (wkTermInf (termDelta (Term.var 0) (Term.var 1)) (Term.var 0))
    (wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 2))

/-- Definitional unfolding of `diagDiscriminatorTerm`. -/
theorem diagDiscriminatorTerm_def :
    diagDiscriminatorTerm =
      let v0 : wkRALang.Term (Fin 3) := Term.var 0
      let v1 : wkRALang.Term (Fin 3) := Term.var 1
      let v2 : wkRALang.Term (Fin 3) := Term.var 2
      let d1ab := wkTermInf (wkTermMul v0 (wkTermInf v1 (wkTermTilde v1))) wkTermOne
      let d2ab := wkTermInf (wkTermMul (wkTermTilde v1) (wkTermInf v0 (wkTermTilde v1))) wkTermOne
      let d1ba := wkTermInf (wkTermMul v1 (wkTermInf v0 (wkTermTilde v0))) wkTermOne
      let d2ba := wkTermInf (wkTermMul (wkTermTilde v0) (wkTermInf v1 (wkTermTilde v0))) wkTermOne
      let delta := wkTermMul (wkTermMul wkTermTop
        (wkTermSup (wkTermSup d1ab d2ab) (wkTermSup d1ba d2ba))) wkTermTop
      wkTermSup (wkTermInf delta v0) (wkTermInf (wkTermTilde delta) v2) := by
  unfold diagDiscriminatorTerm termDelta termD₁ termD₂; rfl

/-- Evaluation of `diagDiscriminatorTerm` in any bounded cyclic involutive unital $d\ell$-magma. -/
@[simp, grind =]
theorem realize_diagDiscriminatorTerm {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (a b c : A) :
    diagDiscriminatorTerm.realize ![a, b, c] = (algDelta a b ⊓ a) ⊔ (~(algDelta a b) ⊓ c) := by
  unfold diagDiscriminatorTerm termDelta termD₁ termD₂ algDelta algD₁ algD₂
  simp

/-- Idempotence $\top ; \top = \top$ in any bounded cyclic involutive unital $d\ell$-magma. -/
theorem top_mul_top_eq_top {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A] :
    (⊤ : A) * ⊤ = ⊤ :=
  le_antisymm le_top (by
    simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] using
      CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul_right (le_top : (1 : A) ≤ ⊤) (⊤ : A))

/-- Monotonicity bound $s \le \top ; s ; \top$ in any bounded cyclic involutive unital
$d\ell$-magma. -/
theorem self_le_top_mul_self_mul_top {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (s : A) : s ≤ ⊤ * s * ⊤ :=
  (by
    simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] using
      CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul_right (le_top : (1 : A) ≤ ⊤) s :
      s ≤ ⊤ * s).trans
    (by
      simpa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] using
        CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul_left (⊤ * s) (le_top : (1 : A) ≤ ⊤))

/-- Left absorption $\top ; (\top ; s ; \top) = \top ; s ; \top$ under associativity. -/
theorem top_mul_central_eq {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hassoc : ∀ a b c : A, (a * b) * c = a * (b * c)) (s : A) :
    ⊤ * (⊤ * s * ⊤) = ⊤ * s * ⊤ := by
  rw [← hassoc, ← hassoc, top_mul_top_eq_top]

/-- Right absorption $(\top ; s ; \top) ; \top = \top ; s ; \top$ under associativity. -/
theorem central_mul_top_eq {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hassoc : ∀ a b c : A, (a * b) * c = a * (b * c)) (s : A) :
    (⊤ * s * ⊤) * ⊤ = ⊤ * s * ⊤ := by
  rw [hassoc, top_mul_top_eq_top]

/-- Congruence generated by a complemented central element $w$ satisfying
$\top ; w = w$, $w ; \top = w$, $w \cdot {\sim} w = \bot$, and $w + {\sim} w = \top$. -/
def centralCongruence {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (w : A) (hwTop : ⊤ * w = w) (hTopw : w * ⊤ = w)
    (hwInf : w ⊓ ~w = ⊥) (hwSup : w ⊔ ~w = ⊤) : wkRALang.Congruence A where
  r x y := x ⊓ ~w = y ⊓ ~w
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  fun_equiv' {_} f x y hxy := by
    cases f
    · rfl
    · rfl
    · rfl
    · change (~x 0) ⊓ ~w = (~y 0) ⊓ ~w
      have h0 : ~(x 0 ⊓ ~w) = ~(y 0 ⊓ ~w) := congrArg HasTilde.tilde (hxy 0)
      simp only [CyclicInvolutiveUnitalDLatticeMagma.tilde_inf,
        CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde] at h0
      simpa [inf_sup_right, hwInf] using congrArg (· ⊓ ~w) h0
    · change (x 0 ⊓ x 1) ⊓ ~w = (y 0 ⊓ y 1) ⊓ ~w
      calc (x 0 ⊓ x 1) ⊓ ~w = (x 0 ⊓ ~w) ⊓ (x 1 ⊓ ~w) := by ac_rfl
        _ = (y 0 ⊓ ~w) ⊓ (y 1 ⊓ ~w) := by rw [hxy 0, hxy 1]
        _ = (y 0 ⊓ y 1) ⊓ ~w := by ac_rfl
    · change (x 0 ⊔ x 1) ⊓ ~w = (y 0 ⊔ y 1) ⊓ ~w
      simp only [inf_sup_right, hxy 0, hxy 1]
    · change (x 0 * x 1) ⊓ ~w = (y 0 * y 1) ⊓ ~w
      have hdecomp : ∀ z : A, z = (z ⊓ w) ⊔ (z ⊓ ~w) := fun z ↦ by
        rw [← inf_sup_left, hwSup, inf_top_eq]
      have hvanL : ∀ u v : A, (u ⊓ w) * v ⊓ ~w = ⊥ := fun u v ↦ le_bot_iff.mp <|
        (le_inf (inf_le_left.trans
          ((CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul inf_le_right le_top).trans hTopw.le))
          inf_le_right).trans hwInf.le
      have hvanR : ∀ u v : A, u * (v ⊓ w) ⊓ ~w = ⊥ := fun u v ↦ le_bot_iff.mp <|
        (le_inf (inf_le_left.trans
          ((CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul le_top inf_le_right).trans hwTop.le))
          inf_le_right).trans hwInf.le
      have hmul : ∀ u₁ u₂ : A, (u₁ * u₂) ⊓ ~w = ((u₁ ⊓ ~w) * (u₂ ⊓ ~w)) ⊓ ~w := fun u₁ u₂ ↦ by
        conv_lhs => rw [hdecomp u₁, hdecomp u₂]
        rw [CyclicInvolutiveUnitalDLatticeMagma.sup_mul_sup, inf_sup_right, inf_sup_right,
          inf_sup_right, hvanL, hvanL, hvanR, bot_sup_eq, bot_sup_eq, bot_sup_eq]
      rw [hmul (x 0) (x 1), hmul (y 0) (y 1), hxy 0, hxy 1]

private lemma top_mul_self_mul_top_eq_top_of_central {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (hassoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (hsimple : IsSimpleStructure wkRALang A)
    (s : A) (hs : s ≠ ⊥)
    (hwInf : (⊤ * s * ⊤) ⊓ ~(⊤ * s * ⊤) = ⊥)
    (hwSup : (⊤ * s * ⊤) ⊔ ~(⊤ * s * ⊤) = ⊤) :
    ⊤ * s * ⊤ = ⊤ := by
  let w := ⊤ * s * ⊤
  let θ := centralCongruence w (top_mul_central_eq hassoc s) (central_mul_top_eq hassoc s)
    hwInf hwSup
  have hsθ : θ s ⊥ := by
    change s ⊓ ~w = ⊥ ⊓ ~w
    rw [bot_inf_eq, ← le_bot_iff, ← hwInf]
    exact le_inf (inf_le_left.trans (self_le_top_mul_self_mul_top s)) inf_le_right
  have htop : θ = ⊤ := (hsimple.2 θ).resolve_left fun hbot ↦ hs (by rwa [hbot] at hsθ)
  have h1 : θ ⊤ ⊥ := by rw [htop]; trivial
  change ⊤ ⊓ ~w = ⊥ ⊓ ~w at h1
  rw [top_inf_eq, bot_inf_eq] at h1
  simpa only [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde,
    CyclicInvolutiveUnitalDLatticeMagma.tilde_bot] using congrArg HasTilde.tilde h1

/-- In any simple representable weakening relation algebra, $\top ; s ; \top = \top$ whenever
$s \neq \bot$. -/
theorem top_mul_self_mul_top_eq_top_of_ne_bot {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hrep : IsRepresentable A)
    (hsimple : IsSimpleStructure wkRALang A)
    {s : A} (hs : s ≠ ⊥) : ⊤ * s * ⊤ = ⊤ := by
  obtain ⟨X, instPO, h, hh⟩ := hrep
  have hassoc : ∀ a b c : A, (a * b) * c = a * (b * c) := fun a b c ↦ hh.injective <| by
    simp only [h.map_mul, WeakeningRel.mul_assoc]
  have hcases : (⊤ * s * ⊤) = ⊥ ∨ (⊤ * s * ⊤) = ⊤ := by
    by_cases hs0 : h s = ⊥
    · left
      exact hh.injective (by simp [hs0])
    · right
      apply hh.injective
      ext ⟨x, y⟩
      change (x, y) ∈ h (⊤ * s * ⊤) ↔ (x, y) ∈ h ⊤
      simp only [h.map_mul, h.map_top, WeakeningRel.mem_mul, WeakeningRel.mem_top, true_and,
        iff_true]
      have hne : ((h s : WeakeningRel X) : Set (X × X)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hs0 (SetLike.ext' hemp)
      obtain ⟨p, hp⟩ := hne
      exact ⟨p.2, ⟨p.1, by simpa using hp⟩, trivial⟩
  rcases hcases with h0 | h1
  · exact top_mul_self_mul_top_eq_top_of_central hassoc hsimple s hs (by simp [h0]) (by simp [h0])
  · exact top_mul_self_mul_top_eq_top_of_central hassoc hsimple s hs (by simp [h1]) (by simp [h1])

private lemma map_algD₁_carrier {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {X : Type u} [PartialOrder X] (h : CyclicInvolutiveUnitalDLatticeMagma.Hom A (WeakeningRel X))
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) (a b : A) :
    ((h (algD₁ a b) : WeakeningRel X) : Set (X × X)) = relD₁ (h a) (h b) := by
  ext ⟨x, y⟩
  change (x, y) ∈ h (a * (b ⊓ ~b) ⊓ 1) ↔ _
  simp only [h.map_inf, h.map_mul, h.map_tilde, h.map_one, WeakeningRel.mem_inf,
    WeakeningRel.mem_mul, WeakeningRel.mem_tilde, WeakeningRel.mem_one, hdisc, mem_relD₁]
  exact ⟨fun ⟨⟨z, hxz, hzy, hyz⟩, hxy⟩ ↦ ⟨hxy, z, hxz, hzy, hyz⟩,
    fun ⟨hxy, z, hxz, hzy, hyz⟩ ↦ ⟨⟨z, hxz, hzy, hyz⟩, hxy⟩⟩

private lemma map_algD₂_carrier {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {X : Type u} [PartialOrder X] (h : CyclicInvolutiveUnitalDLatticeMagma.Hom A (WeakeningRel X))
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) (a b : A) :
    ((h (algD₂ a b) : WeakeningRel X) : Set (X × X)) = relD₂ (h a) (h b) := by
  ext ⟨x, y⟩
  change (x, y) ∈ h ((~b) * (a ⊓ ~b) ⊓ 1) ↔ _
  simp only [h.map_inf, h.map_mul, h.map_tilde, h.map_one, WeakeningRel.mem_inf,
    WeakeningRel.mem_mul, WeakeningRel.mem_tilde, WeakeningRel.mem_one, hdisc, mem_relD₂]
  exact ⟨fun ⟨⟨z, hzx, hzy, hyz⟩, hxy⟩ ↦ ⟨hxy, z, hzx, hzy, hyz⟩,
    fun ⟨hxy, z, hzx, hzy, hyz⟩ ↦ ⟨⟨z, hzx, hzy, hyz⟩, hxy⟩⟩

/-- On any algebra admitting a discrete-poset representation, $\Delta(a, a) = \bot$. -/
theorem algDelta_eq_bot_of_eq {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hrep : IsRepresentableDiagonal A) {a b : A} (hab : a = b) : algDelta a b = ⊥ := by
  subst hab
  obtain ⟨X, instPO, h, hh, hdisc⟩ := hrep
  apply hh.injective
  simp only [algDelta_def, h.map_mul, h.map_sup]
  have hd1 : h (algD₁ a a) = ⊥ := SetLike.ext' <|
    (map_algD₁_carrier h hdisc a a).trans (idRel_inter_relComp_self_inter_relTilde_eq_empty _)
  have hd2 : h (algD₂ a a) = ⊥ := SetLike.ext' <|
    (map_algD₂_carrier h hdisc a a).trans (idRel_inter_relComp_relTilde_inter_relTilde_eq_empty _)
  simp [hd1, hd2]

/-- On any algebra admitting a discrete-poset representation, $\Delta(a, b) = \top$ whenever
$a \neq b$. -/
theorem algDelta_eq_top_of_ne {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hrep : IsRepresentableDiagonal A)
    {a b : A} (hab : a ≠ b) : algDelta a b = ⊤ := by
  obtain ⟨X, instPO, h, hh, hdisc⟩ := hrep
  let δ := (algD₁ a b ⊔ algD₂ a b) ⊔ (algD₁ b a ⊔ algD₂ b a)
  have hδ : h δ ≠ ⊥ := by
    intro hbot
    apply hab
    apply hh.injective
    apply SetLike.ext'
    by_contra hne
    have hor : (((h a : WeakeningRel X) : Set (X × X)) \ (h b : WeakeningRel X)).Nonempty ∨
        (((h b : WeakeningRel X) : Set (X × X)) \ (h a : WeakeningRel X)).Nonempty := by
      simp only [Set.nonempty_iff_ne_empty, ne_eq, Set.sdiff_eq_empty, ← not_and_or]
      exact fun ⟨h1, h2⟩ ↦ hne (Set.Subset.antisymm h1 h2)
    rcases hor with hdiff | hdiff
    · obtain ⟨p, hp⟩ := sdiff_nonempty_imp_relD₁_union_relD₂_nonempty hdiff
      rw [← map_algD₁_carrier h hdisc a b, ← map_algD₂_carrier h hdisc a b] at hp
      have hpδ : p ∈ h δ := by
        simp only [δ, h.map_sup, WeakeningRel.mem_sup]
        exact Or.inl hp
      rw [hbot] at hpδ
      exact hpδ
    · obtain ⟨p, hp⟩ := sdiff_nonempty_imp_relD₁_union_relD₂_nonempty hdiff
      rw [← map_algD₁_carrier h hdisc b a, ← map_algD₂_carrier h hdisc b a] at hp
      have hpδ : p ∈ h δ := by
        simp only [δ, h.map_sup, WeakeningRel.mem_sup]
        exact Or.inr hp
      rw [hbot] at hpδ
      exact hpδ
  apply hh.injective
  ext ⟨x, y⟩
  change (x, y) ∈ h (⊤ * δ * ⊤) ↔ (x, y) ∈ h ⊤
  simp only [h.map_mul, h.map_top, WeakeningRel.mem_mul, WeakeningRel.mem_top, true_and, iff_true]
  have hne : ((h δ : WeakeningRel X) : Set (X × X)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hδ (SetLike.ext' hemp)
  obtain ⟨p, hp⟩ := hne
  exact ⟨p.2, ⟨p.1, by simpa using hp⟩, trivial⟩

/-- On any algebra admitting a discrete-poset representation, `diagDiscriminatorTerm` is a
ternary discriminator term. -/
theorem isDiscriminatorTermOn_of_representableDiagonal
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hrep : IsRepresentableDiagonal A) :
    IsDiscriminatorTermOn wkRALang A diagDiscriminatorTerm := by
  rw [isDiscriminatorTermOn_iff]
  refine ⟨fun a c ↦ ?_, fun a b c hab ↦ ?_⟩
  · simp [algDelta_eq_bot_of_eq hrep rfl]
  · simp [algDelta_eq_top_of_ne hrep hab]

/-- **Theorem 3**: On any simple representable diagonal weakening relation algebra,
`diagDiscriminatorTerm` is a ternary discriminator term. -/
theorem isDiscriminatorTermOn_of_simple_representableDiagonal
    {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hrep : IsRepresentableDiagonal A)
    (_hsimple : IsSimpleStructure wkRALang A) :
    IsDiscriminatorTermOn wkRALang A diagDiscriminatorTerm :=
  isDiscriminatorTermOn_of_representableDiagonal hrep

/-- Every nontrivial algebra admitting a discrete-poset representation is simple. -/
theorem isSimpleStructure_of_isRepresentableDiagonal {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] [Nontrivial A]
    (hrep : IsRepresentableDiagonal A) :
    IsSimpleStructure wkRALang A :=
  (isDiscriminatorTermOn_of_representableDiagonal hrep).isSimpleStructure

end DiscriminatorTerm

end Papers.arxiv_2301_02213
