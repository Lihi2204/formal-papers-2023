module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Catino, Marzia Mazzotta, Paola
   Stefanelli, "Solutions of the Yang-Baxter equation and strong semilattices of skew braces",
   arXiv:2307.03540, https://arxiv.org/abs/2307.03540, DOI:
   https://doi.org/10.1007/s00009-024-02611-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.WeakBrace.DualExt

/-!
# Basics on Weak Braces

Formalization of Section 1 ("Basics on weak braces") of Catino, Mazzotta, and Stefanelli,
*"Solutions of the Yang-Baxter equation and strong semilattices of skew braces"*, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lambdaFun_star_self`, `mul_neg`, `mul_eq_add_lambdaFun`, `add_eq_mul_lambdaFun_star`,
  `lemma_prop_weak`: basic weak left brace identities (`prop_weak`).
- `rhoFun_idem_eq_mul`, `lambdaFun_idem_eq_mul`, `lambdaFun_idem_eq_add`,
  `lemma_pro_dual_idemp`: action of multiplicative idempotents (`pro_dual_idemp`,
  `eq:idem+circ`).
- `IsWeakSubbrace`, `idempotentsSubbrace`, `idempotentsSubbrace_isTrivial`: weak sub-braces and
  the trivial dual weak sub-brace of idempotents $E(S)$.
- `braceDot`, `braceDot_def`, `braceDot_apply`, `braceDot_eq_lambdaFun_sub`,
  `lambdaFun_eq_braceDot_add`, `idem_braceDot`, `WeakLeftBraceHom.map_braceDot`,
  `StrongSemilattice.braceDot_mk`, `StrongSemilattice.braceDot_eq_mk_star`: the binary dot
  operation $a \cdot b = -a + a \circ b - b$ (`eq:lambda-cdot`) and its behavior on morphisms
  and strong semilattices of skew braces.
- `lemma_idemp_puntino`, `idemp_punt`: equivalence between $a \cdot b \in E(S)$,
  $a \cdot b = a^0 + b^0$, and $a + b = a \circ b$ (`idemp.puntino`), together with
  $a \cdot e = e \cdot a \in E(S)$ (`idemp_punt`).
- `mul_eq_add_braceDot_add`, `braceDot_add`, `mul_braceDot`, `prop_cdot_circ`: identities linking
  the dot operation with addition and multiplication in a dual weak brace (`prop:cdot-circ`).
- `braceDot_add_idem`, `idem_add_braceDot`, `cor_braceDot_idem_distrib`: additivity of the dot
  operation with idempotent summands.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open WeakLeftBrace AddInverseSemigroup InverseSemigroup

/-! ### 1. Basic Weak Brace and Idempotent Action Identities -/

section BasicIdentities

variable {S : Type*} [WeakLeftBrace S]

/-- Action of $\lambda_a$ on the multiplicative inverse $a^*$: $\lambda_a(a^*) = -a$. -/
theorem lambdaFun_star_self (a : S) : lambdaFun a (star a) = -a :=
  WeakLeftBrace.lambdaFun_star_self a

/-- Right additive negation under multiplication: $a \circ (-b) = a - a \circ b + a$. -/
theorem mul_neg (a b : S) : a * (-b) = a - a * b + a :=
  WeakLeftBrace.mul_neg a b

/-- Multiplicative expansion via $\lambda$: $a \circ b = a + \lambda_a(b)$. -/
theorem mul_eq_add_lambdaFun (a b : S) : a * b = a + lambdaFun a b :=
  WeakLeftBrace.mul_eq_add_lambdaFun a b

/-- Additive expansion via $\lambda$ and $a^*$: $a + b = a \circ \lambda_{a^*}(b)$. -/
theorem add_eq_mul_lambdaFun_star (a b : S) : a + b = a * lambdaFun (star a) b :=
  WeakLeftBrace.add_eq_mul_lambdaFun_star a b

/-- Bundled fundamental identities of a weak left brace. -/
theorem lemma_prop_weak (a b : S) :
    lambdaFun a (star a) = -a ∧ a * (-b) = a - a * b + a ∧ a * b = a + lambdaFun a b ∧
      a + b = a * lambdaFun (star a) b :=
  ⟨WeakLeftBrace.lambdaFun_star_self a, WeakLeftBrace.mul_neg a b,
    WeakLeftBrace.mul_eq_add_lambdaFun a b, WeakLeftBrace.add_eq_mul_lambdaFun_star a b⟩

/-- Right action of a multiplicative idempotent $e \in E(S)$: $\rho_e(a) = a \circ e$. -/
theorem rhoFun_idem_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    rhoFun e a = a * e :=
  WeakLeftBrace.rhoFun_idem_eq_mul he a

/-- Left action of an idempotent $e \in E(S)$ in multiplicative form:
$\lambda_e(a) = e \circ a$. -/
theorem lambdaFun_idem_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    lambdaFun e a = e * a :=
  WeakLeftBrace.lambdaFun_idem_eq_mul he a

/-- Left action of an idempotent $e \in E(S)$ in additive form: $\lambda_e(a) = e + a$. -/
theorem lambdaFun_idem_eq_add {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    lambdaFun e a = e + a :=
  WeakLeftBrace.lambdaFun_idem_eq_add he a

/-- Coincidence of left addition and multiplication by an idempotent: $e + a = e \circ a$. -/
theorem idem_add_eq_mul {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    e + a = e * a :=
  WeakLeftBrace.idem_add_eq_mul he a

/-- Bundled idempotent action laws in any weak left brace. -/
theorem lemma_pro_dual_idemp {e : S} (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    rhoFun e a = a * e ∧ lambdaFun e a = e * a ∧ lambdaFun e a = e + a :=
  ⟨WeakLeftBrace.rhoFun_idem_eq_mul he a, WeakLeftBrace.lambdaFun_idem_eq_mul he a,
    WeakLeftBrace.lambdaFun_idem_eq_add he a⟩

/-- Regularity and dual involution commutation of $\lambda_a$ and $\rho_a$ in a dual weak
brace. -/
theorem lambdaFun_rhoFun_dual_regular (hD : IsDual S) (a : S) :
    lambdaFun a ∘ lambdaFun (star a) ∘ lambdaFun a = lambdaFun a ∧
      lambdaFun (star a) ∘ lambdaFun a ∘ lambdaFun (star a) = lambdaFun (star a) ∧
      lambdaFun a ∘ lambdaFun (star a) = lambdaFun (star a) ∘ lambdaFun a ∧
      rhoFun a ∘ rhoFun (star a) ∘ rhoFun a = rhoFun a ∧
      rhoFun (star a) ∘ rhoFun a ∘ rhoFun (star a) = rhoFun (star a) ∧
      rhoFun a ∘ rhoFun (star a) = rhoFun (star a) ∘ rhoFun a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext x
  · simp only [Function.comp_apply, ← WeakLeftBrace.lambdaFun_mul, ← mul_assoc,
      InverseSemigroup.mul_star_mul_self]
  · simp only [Function.comp_apply, ← WeakLeftBrace.lambdaFun_mul, ← mul_assoc,
      InverseSemigroup.star_mul_self_mul_star]
  · simp only [Function.comp_apply, ← WeakLeftBrace.lambdaFun_mul, hD.mul_star_eq_star_mul]
  · simp only [Function.comp_apply, ← WeakLeftBrace.rhoFun_mul,
      InverseSemigroup.mul_star_mul_self]
  · simp only [Function.comp_apply, ← WeakLeftBrace.rhoFun_mul,
      InverseSemigroup.star_mul_self_mul_star]
  · simp only [Function.comp_apply, ← WeakLeftBrace.rhoFun_mul, hD.mul_star_eq_star_mul]

end BasicIdentities

/-! ### 2. Weak Sub-Braces and the Idempotent Sub-Brace -/

section Subbraces

variable {S : Type*} [WeakLeftBrace S]

/-- A subset $H \subseteq S$ is a **weak sub-brace** of $(S, +, \circ)$ if $E(S) \subseteq H$
and $H$ is both an additive inverse subsemigroup and a multiplicative inverse subsemigroup of
$S$. -/
def IsWeakSubbrace (H : Set S) : Prop :=
  InverseSemigroup.idempotents S ⊆ H ∧
    (∀ ⦃a b : S⦄, a ∈ H → b ∈ H → a + b ∈ H) ∧
    (∀ ⦃a : S⦄, a ∈ H → -a ∈ H) ∧
    InverseSemigroup.IsInverseSubsemigroup H

/-- Definitional unfolding of `IsWeakSubbrace`. -/
theorem isWeakSubbrace_def (H : Set S) :
    IsWeakSubbrace H =
      (InverseSemigroup.idempotents S ⊆ H ∧
        (∀ ⦃a b : S⦄, a ∈ H → b ∈ H → a + b ∈ H) ∧
        (∀ ⦃a : S⦄, a ∈ H → -a ∈ H) ∧
        InverseSemigroup.IsInverseSubsemigroup H) := by
  rfl

/-- Characterization of the weak sub-brace predicate on subsets. -/
@[simp, grind =] theorem isWeakSubbrace_iff {H : Set S} :
    IsWeakSubbrace H ↔
      InverseSemigroup.idempotents S ⊆ H ∧
        (∀ ⦃a b : S⦄, a ∈ H → b ∈ H → a + b ∈ H) ∧
        (∀ ⦃a : S⦄, a ∈ H → -a ∈ H) ∧
        InverseSemigroup.IsInverseSubsemigroup H := by
  rfl

/-- The underlying carrier of a bundled `WeakSubbrace S` satisfies `IsWeakSubbrace`. -/
theorem WeakSubbrace.isWeakSubbrace_coe (H : WeakSubbrace S) : IsWeakSubbrace (H : Set S) :=
  ⟨H.idempotents_subset, fun _ _ ha hb ↦ H.add_mem ha hb, fun _ ha ↦ H.neg_mem ha,
    InverseSemigroup.isInverseSubsemigroup_iff.mpr
      ⟨fun _ _ ha hb ↦ H.mul_mem ha hb, fun _ ha ↦ H.star_mem ha⟩⟩

/-- Equivalence between `IsWeakSubbrace H` and being the carrier of a `WeakSubbrace S`. -/
theorem isWeakSubbrace_iff_exists_weakSubbrace (H : Set S) :
    IsWeakSubbrace H ↔ ∃ K : WeakSubbrace S, (K : Set S) = H := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul := InverseSemigroup.isInverseSubsemigroup_iff.mp h.2.2.2
    exact ⟨⟨H, h.1, h.2.1, h.2.2.1, hmul.1, hmul.2⟩, rfl⟩
  · rintro ⟨K, rfl⟩
    exact WeakSubbrace.isWeakSubbrace_coe K

variable (S) in
/-- The set of idempotents $E(S)$ viewed as a weak sub-brace of $S$. -/
def idempotentsSubbrace : WeakSubbrace S := ⊥

variable (S) in
/-- Definitional equality for `idempotentsSubbrace`. -/
theorem idempotentsSubbrace_def : idempotentsSubbrace S = ⊥ := by
  rfl

variable (S) in
/-- The idempotent weak sub-brace equals the bottom element of `WeakSubbrace S`. -/
theorem idempotentsSubbrace_eq_bot : idempotentsSubbrace S = ⊥ := by
  rfl

variable (S) in
/-- The underlying set of `idempotentsSubbrace S` is `InverseSemigroup.idempotents S`. -/
@[simp, grind =] theorem coe_idempotentsSubbrace :
    (idempotentsSubbrace S : Set S) = InverseSemigroup.idempotents S :=
  WeakSubbrace.coe_bot

/-- Membership in `idempotentsSubbrace S` coincides with membership in
`InverseSemigroup.idempotents S`. -/
@[simp, grind =] theorem mem_idempotentsSubbrace {e : S} :
    e ∈ idempotentsSubbrace S ↔ e ∈ InverseSemigroup.idempotents S :=
  WeakSubbrace.mem_bot

variable (S) in
/-- The set of idempotents $E(S)$ forms a weak sub-brace of $S$. -/
theorem isWeakSubbrace_idempotents :
    IsWeakSubbrace (InverseSemigroup.idempotents S) :=
  WeakSubbrace.isWeakSubbrace_coe (idempotentsSubbrace S)

/-- On elements of `idempotentsSubbrace S`, addition and multiplication coincide. -/
theorem idempotentsSubbrace_add_eq_mul (e₁ e₂ : idempotentsSubbrace S) :
    e₁ + e₂ = e₁ * e₂ :=
  Subtype.ext (WeakLeftBrace.add_eq_mul_of_mem_idempotents
    (mem_idempotentsSubbrace.mp e₁.2) (mem_idempotentsSubbrace.mp e₂.2))

/-- In a dual weak left brace, `idempotentsSubbrace S` is itself dual. -/
theorem isDual_idempotentsSubbrace (hD : IsDual S) : IsDual (idempotentsSubbrace S) :=
  WeakSubbrace.isDual_subtype hD (idempotentsSubbrace S)

/-- In a dual weak left brace $S$, the idempotent sub-brace $E(S)$ is a trivial dual weak
sub-brace ($e_1 + e_2 = e_1 \circ e_2$). -/
theorem idempotentsSubbrace_isTrivial (hD : IsDual S) :
    IsDual (idempotentsSubbrace S) ∧
      ∀ e₁ e₂ : idempotentsSubbrace S, e₁ + e₂ = e₁ * e₂ :=
  ⟨isDual_idempotentsSubbrace hD, idempotentsSubbrace_add_eq_mul⟩

end Subbraces

/-! ### 3. The Binary Dot Operation (`braceDot`) and Idempotent Laws -/

section BraceDot

private lemma idem_eq_self_of_mem_idempotents {S : Type*} [WeakLeftBrace S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    AddInverseSemigroup.idem e = e := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [AddInverseSemigroup.idem_eq_add_neg,
    AddInverseSemigroup.neg_eq_self_of_mem_idempotents hea,
    AddInverseSemigroup.mem_idempotents_iff.mp hea]

private lemma add_idem_eq_mul_right {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (a : S)
    {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    a + e = a * e := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have hadd : a + e = e + a :=
    (AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) e
      (AddInverseSemigroup.mem_idempotents_iff.mp hea) a).symm
  have hmul : e * a = a * e := hD.toClifford e he a
  exact hadd.trans ((WeakLeftBrace.idem_add_eq_mul he a).trans hmul)

/-- The binary dot operation $a \cdot b := -a + a \circ b - b$ on a weak left brace $S$. -/
def braceDot {S : Type*} [WeakLeftBrace S] (a b : S) : S :=
  -a + a * b - b

/-- Definitional equality for `braceDot`. -/
theorem braceDot_def {S : Type*} [WeakLeftBrace S] (a b : S) :
    braceDot a b = -a + a * b - b := by
  rfl

/-- Unapplied definitional equality for `braceDot`. -/
theorem braceDot_eq_fun (S : Type*) [WeakLeftBrace S] :
    (braceDot : S → S → S) = fun a b ↦ -a + a * b - b := by
  rfl

/-- Evaluation of `braceDot`. -/
@[simp, grind =] theorem braceDot_apply {S : Type*} [WeakLeftBrace S] (a b : S) :
    braceDot a b = -a + a * b - b := by
  rfl

/-- Expression of `braceDot` in terms of $\lambda$: $a \cdot b = \lambda_a(b) - b$. -/
theorem braceDot_eq_lambdaFun_sub {S : Type*} [WeakLeftBrace S] (a b : S) :
    braceDot a b = lambdaFun a b - b := by
  rw [braceDot_apply, WeakLeftBrace.lambdaFun_apply]

private lemma braceDot_add_idem_right {S : Type*} [WeakLeftBrace S] (a b : S) :
    braceDot a b + AddInverseSemigroup.idem b = braceDot a b := by
  rw [braceDot_apply, AddInverseSemigroup.sub_eq_add_neg,
    AddInverseSemigroup.idem_eq_add_neg, add_assoc (-a + a * b), ← add_assoc (-b) b (-b),
    AddInverseSemigroup.neg_add_add_self]

/-- Expression of $\lambda_a(b)$ via the dot operation in a dual weak brace:
$\lambda_a(b) = a \cdot b + b$. -/
theorem lambdaFun_eq_braceDot_add {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (a b : S) :
    lambdaFun a b = braceDot a b + b := by
  calc lambdaFun a b
    _ = lambdaFun a b + AddInverseSemigroup.idem b :=
      (hD.lambdaFun_add_idem_right a b).symm
    _ = (-a + a * b) + (-b + b) := by
      rw [WeakLeftBrace.lambdaFun_apply, WeakLeftBrace.idem_eq_neg_add]
    _ = braceDot a b + b := by
      simp only [braceDot_apply, AddInverseSemigroup.sub_eq_add_neg, add_assoc]

/-- Associated idempotent of a dot product in a dual weak brace:
$(a \cdot b)^0 = a^0 + b^0$. -/
theorem idem_braceDot {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (a b : S) :
    AddInverseSemigroup.idem (braceDot a b) =
      AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  rw [braceDot_apply, AddInverseSemigroup.sub_eq_add_neg, WeakLeftBrace.idem_add,
    WeakLeftBrace.idem_add, WeakLeftBrace.idem_neg, WeakLeftBrace.idem_neg,
    hD.idem_mul_eq_add, ← add_assoc (AddInverseSemigroup.idem a),
    AddInverseSemigroup.idem_add_idem, add_assoc, AddInverseSemigroup.idem_add_idem]

/-- Weak left brace homomorphisms preserve `braceDot`. -/
theorem WeakLeftBraceHom.map_braceDot {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (a b : S) :
    f (braceDot a b) = braceDot (f a) (f b) := by
  rw [braceDot_apply, braceDot_apply, f.map_sub, f.map_add, f.map_neg, f.map_mul]

/-- Weak left brace isomorphisms preserve `braceDot`. -/
theorem WeakLeftBraceEquiv.map_braceDot {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) (a b : S) :
    e (braceDot a b) = braceDot (e a) (e b) := by
  simpa only [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply] using
    WeakLeftBraceHom.map_braceDot e.toWeakLeftBraceHom a b

private lemma op_heq {Y : Type*} {B : Y → Type*} (op : ∀ γ, B γ → B γ → B γ) {α β : Y}
    (h : α = β) {a₁ a₂ : B α} {b₁ b₂ : B β} (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) :
    HEq (op α a₁ a₂) (op β b₁ b₂) := by
  subst h; cases h₁; cases h₂; rfl

private lemma map_heq {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] {ℬ : StrongSemilatticeBundle Y B}
    {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : B α) :
    HEq (ℬ.map h₁ x) (ℬ.map h₂ x) := by
  subst h; rfl

private lemma map_heq_self {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] {ℬ : StrongSemilatticeBundle Y B}
    {α β : Y} (h₁ : β ≤ α) (h : β = α) (x : B α) :
    HEq (ℬ.map h₁ x) x := by
  subst h; rw [ℬ.map_refl]

/-- Fiberwise formula for `braceDot` in a strong semilattice of skew left braces. -/
theorem StrongSemilattice.braceDot_mk {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    {α β : Y} (a : B α) (b : B β) :
    braceDot (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ⟨β, b⟩ =
      ⟨α ⊓ β, SkewLeftBrace.star (ℬ.map inf_le_left a) (ℬ.map inf_le_right b)⟩ := by
  rw [braceDot_eq_lambdaFun_sub, WeakLeftBrace.StrongSemilattice.lambdaFun_apply]
  have hidx : (α ⊓ β) ⊓ β = α ⊓ β := by rw [inf_assoc, inf_idem]
  refine WeakLeftBrace.StrongSemilattice.ext hidx ?_
  rw [SkewLeftBrace.star_eq_lambdaFun_sub]
  exact op_heq (fun _ ↦ (· - ·)) hidx
    (map_heq_self (ℬ := ℬ) inf_le_left hidx
      (SkewLeftBrace.lambdaFun (ℬ.map inf_le_left a) (ℬ.map inf_le_right b)))
    (map_heq (ℬ := ℬ) inf_le_right inf_le_right hidx b)

/-- On elements in the same fiber, `braceDot` in a strong semilattice reduces to
`SkewLeftBrace.star`. -/
theorem StrongSemilattice.braceDot_eq_mk_star {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {α : Y} (a b : B α) :
    braceDot (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ⟨α, b⟩ =
      ⟨α, SkewLeftBrace.star a b⟩ := by
  rw [braceDot_apply, WeakLeftBrace.StrongSemilattice.neg_mk,
    WeakLeftBrace.StrongSemilattice.mk_mul_mk, WeakLeftBrace.StrongSemilattice.mk_add_mk,
    AddInverseSemigroup.sub_eq_add_neg, WeakLeftBrace.StrongSemilattice.neg_mk,
    WeakLeftBrace.StrongSemilattice.mk_add_mk, ← _root_.sub_eq_add_neg,
    SkewLeftBrace.star_apply]

/-- General formula for `braceDot` on arbitrary elements of `StrongSemilattice ℬ`. -/
theorem StrongSemilattice.braceDot_apply {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (x y : WeakLeftBrace.StrongSemilattice ℬ) :
    braceDot x y =
      ⟨x.idx ⊓ y.idx,
        SkewLeftBrace.star (ℬ.map inf_le_left x.val) (ℬ.map inf_le_right y.val)⟩ := by
  rcases x with ⟨α, a⟩
  rcases y with ⟨β, b⟩
  exact StrongSemilattice.braceDot_mk ℬ a b

end BraceDot

/-! ### 4. Idempotent Characterization and Dot Product Identities -/

section DualBraceDotTheory

variable {S : Type*} [WeakLeftBrace S]

/-- In a dual weak left brace, $a \circ b = a + a \cdot b + b$. -/
theorem mul_eq_add_braceDot_add (hD : IsDual S) (a b : S) :
    a * b = a + braceDot a b + b := by
  rw [WeakLeftBrace.mul_eq_add_lambdaFun, lambdaFun_eq_braceDot_add hD, add_assoc]

/-- Equivalence between $a \cdot b \in E(S)$ and $a \cdot b = a^0 + b^0$ in a dual weak
brace. -/
theorem braceDot_mem_idempotents_iff_eq_idem_add_idem (hD : IsDual S) (a b : S) :
    braceDot a b ∈ InverseSemigroup.idempotents S ↔
      braceDot a b = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← idem_eq_self_of_mem_idempotents h, idem_braceDot hD a b]
  · rw [h, ← mem_add_idempotents_iff_mem_mul_idempotents]
    exact AddInverseSemigroup.add_mem_idempotents
      (AddInverseSemigroup.idem_mem_idempotents a)
      (AddInverseSemigroup.idem_mem_idempotents b)

/-- Equivalence between $a \cdot b = a^0 + b^0$ and $a + b = a \circ b$ in a dual weak
brace. -/
theorem braceDot_eq_idem_add_idem_iff_add_eq_mul (hD : IsDual S) (a b : S) :
    braceDot a b = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b ↔ a + b = a * b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a + b
      _ = (a + AddInverseSemigroup.idem a) + (AddInverseSemigroup.idem b + b) := by
        rw [WeakLeftBrace.add_idem_self, AddInverseSemigroup.idem_add_self]
      _ = a + (AddInverseSemigroup.idem a + AddInverseSemigroup.idem b) + b := by
        simp only [add_assoc]
      _ = a + braceDot a b + b := by rw [← h]
      _ = a * b := (mul_eq_add_braceDot_add hD a b).symm
  · rw [braceDot_apply, ← h, AddInverseSemigroup.sub_eq_add_neg, ← add_assoc (-a) a b,
      add_assoc (-a + a) b (-b), ← WeakLeftBrace.idem_eq_neg_add,
      ← AddInverseSemigroup.idem_eq_add_neg]

/-- Equivalence between $a \cdot b \in E(S)$ and $a + b = a \circ b$ in a dual weak brace. -/
theorem braceDot_mem_idempotents_iff_add_eq_mul (hD : IsDual S) (a b : S) :
    braceDot a b ∈ InverseSemigroup.idempotents S ↔ a + b = a * b :=
  (braceDot_mem_idempotents_iff_eq_idem_add_idem hD a b).trans
    (braceDot_eq_idem_add_idem_iff_add_eq_mul hD a b)

/-- Threefold equivalence for idempotence of the dot product in a dual weak left brace. -/
theorem lemma_idemp_puntino (hD : IsDual S) (a b : S) :
    [ braceDot a b ∈ InverseSemigroup.idempotents S,
      braceDot a b = AddInverseSemigroup.idem a + AddInverseSemigroup.idem b,
      a + b = a * b ].TFAE := by
  tfae_have 1 ↔ 2 := braceDot_mem_idempotents_iff_eq_idem_add_idem hD a b
  tfae_have 2 ↔ 3 := braceDot_eq_idem_add_idem_iff_add_eq_mul hD a b
  tfae_finish

/-- For $e \in E(S)$ in a dual weak brace, $a \cdot e = a^0 + e$. -/
theorem braceDot_idem_eq_idem_add (hD : IsDual S) (a : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    braceDot a e = AddInverseSemigroup.idem a + e := by
  rw [(braceDot_eq_idem_add_idem_iff_add_eq_mul hD a e).mpr (add_idem_eq_mul_right hD a he),
    idem_eq_self_of_mem_idempotents he]

/-- For $e \in E(S)$ in a dual weak brace, $e \cdot a = a^0 + e$. -/
theorem idem_braceDot_eq_idem_add (hD : IsDual S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) (a : S) :
    braceDot e a = AddInverseSemigroup.idem a + e := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [(braceDot_eq_idem_add_idem_iff_add_eq_mul hD e a).mpr (WeakLeftBrace.idem_add_eq_mul he a),
    idem_eq_self_of_mem_idempotents he]
  exact AddInverseSemigroup.add_comm_of_idempotent
    (AddInverseSemigroup.mem_idempotents_iff.mp hea)
    (AddInverseSemigroup.idem_add_idem a)

/-- Commutativity and idempotence of dot products with an idempotent $e \in E(S)$ in a dual
weak brace: $a \cdot e = e \cdot a \in E(S)$. -/
theorem idemp_punt (hD : IsDual S) (a : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    braceDot a e = braceDot e a ∧ braceDot a e ∈ InverseSemigroup.idempotents S := by
  refine ⟨(braceDot_idem_eq_idem_add hD a he).trans
      (idem_braceDot_eq_idem_add hD he a).symm, ?_⟩
  exact (braceDot_mem_idempotents_iff_add_eq_mul hD a e).mpr (add_idem_eq_mul_right hD a he)

/-- Right additive expansion of `braceDot` in a dual weak brace:
$a \cdot (b + c) = a \cdot b + b + a \cdot c - b$. -/
theorem braceDot_add (hD : IsDual S) (a b c : S) :
    braceDot a (b + c) = braceDot a b + b + braceDot a c - b := by
  rw [braceDot_eq_lambdaFun_sub, WeakLeftBrace.lambdaFun_add,
    lambdaFun_eq_braceDot_add hD a b, lambdaFun_eq_braceDot_add hD a c,
    AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.neg_add_rev,
    ← add_assoc (braceDot a b + b + (braceDot a c + c)) (-c) (-b),
    add_assoc (braceDot a b + b) (braceDot a c + c) (-c),
    add_assoc (braceDot a c) c (-c), ← AddInverseSemigroup.idem_eq_add_neg,
    braceDot_add_idem_right, ← AddInverseSemigroup.sub_eq_add_neg]

/-- Multiplicative expansion on the left argument of `braceDot` in a dual weak brace:
$(a \circ b) \cdot c = a \cdot (b \cdot c) + b \cdot c + a \cdot c$. -/
theorem mul_braceDot (hD : IsDual S) (a b c : S) :
    braceDot (a * b) c = braceDot a (braceDot b c) + braceDot b c + braceDot a c := by
  rw [braceDot_eq_lambdaFun_sub, WeakLeftBrace.lambdaFun_mul,
    lambdaFun_eq_braceDot_add hD b c, WeakLeftBrace.lambdaFun_add,
    lambdaFun_eq_braceDot_add hD a (braceDot b c), lambdaFun_eq_braceDot_add hD a c,
    AddInverseSemigroup.sub_eq_add_neg,
    add_assoc (braceDot a (braceDot b c) + braceDot b c) (braceDot a c + c) (-c),
    add_assoc (braceDot a c) c (-c), ← AddInverseSemigroup.idem_eq_add_neg,
    braceDot_add_idem_right]

/-- Bundled identities linking the dot operation with addition and multiplication in a dual weak
brace. -/
theorem prop_cdot_circ (hD : IsDual S) (a b c : S) :
    a * b = a + braceDot a b + b ∧
      braceDot a (b + c) = braceDot a b + b + braceDot a c - b ∧
      braceDot (a * b) c = braceDot a (braceDot b c) + braceDot b c + braceDot a c :=
  ⟨mul_eq_add_braceDot_add hD a b, braceDot_add hD a b c, mul_braceDot hD a b c⟩

/-- Right additivity of `braceDot` with an idempotent summand $e \in E(S)$:
$a \cdot (b + e) = a \cdot b + a \cdot e$. -/
theorem braceDot_add_idem (hD : IsDual S) (a b : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    braceDot a (b + e) = braceDot a b + braceDot a e := by
  have hae : braceDot a e ∈ AddInverseSemigroup.idempotents S :=
    mem_add_idempotents_iff_mem_mul_idempotents.mpr (idemp_punt hD a he).2
  have hcomm_b : b + braceDot a e = braceDot a e + b :=
    (AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S)
      (braceDot a e) (AddInverseSemigroup.mem_idempotents_iff.mp hae) b).symm
  have hcomm_id : braceDot a e + AddInverseSemigroup.idem b =
      AddInverseSemigroup.idem b + braceDot a e :=
    AddInverseSemigroup.add_comm_of_idempotent
      (AddInverseSemigroup.mem_idempotents_iff.mp hae)
      (AddInverseSemigroup.idem_add_idem b)
  calc braceDot a (b + e)
    _ = braceDot a b + b + braceDot a e - b := braceDot_add hD a b e
    _ = braceDot a b + (b + braceDot a e) + -b := by
      rw [AddInverseSemigroup.sub_eq_add_neg, add_assoc (braceDot a b)]
    _ = braceDot a b + (braceDot a e + b) + -b := by rw [hcomm_b]
    _ = braceDot a b + braceDot a e + (b + -b) := by
      simp only [add_assoc]
    _ = braceDot a b + (braceDot a e + AddInverseSemigroup.idem b) := by
      rw [← AddInverseSemigroup.idem_eq_add_neg, add_assoc]
    _ = braceDot a b + (AddInverseSemigroup.idem b + braceDot a e) := by rw [hcomm_id]
    _ = braceDot a b + AddInverseSemigroup.idem b + braceDot a e := by rw [← add_assoc]
    _ = braceDot a b + braceDot a e := by rw [braceDot_add_idem_right]

/-- Left additivity of `braceDot` with an idempotent summand $e \in E(S)$:
$(e + a) \cdot b = e \cdot b + a \cdot b$. -/
theorem idem_add_braceDot (hD : IsDual S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) (a b : S) :
    braceDot (e + a) b = braceDot e b + braceDot a b := by
  have he_add : e ∈ AddInverseSemigroup.idempotents S :=
    mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have heb_add : braceDot e b ∈ AddInverseSemigroup.idempotents S := by
    rw [mem_add_idempotents_iff_mem_mul_idempotents, ← (idemp_punt hD b he).1]
    exact (idemp_punt hD b he).2
  have hcomm_e : e + braceDot a b = braceDot a b + e :=
    AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S)
      e (AddInverseSemigroup.mem_idempotents_iff.mp he_add) (braceDot a b)
  have hcomm_eb : braceDot a b + braceDot e b = braceDot e b + braceDot a b :=
    (AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S)
      (braceDot e b) (AddInverseSemigroup.mem_idempotents_iff.mp heb_add) (braceDot a b)).symm
  have he_abs : e + braceDot e b = braceDot e b := by
    rw [(idemp_punt hD b he).1.symm, braceDot_idem_eq_idem_add hD b he,
      AddInverseSemigroup.add_comm_of_idempotent
        (AddInverseSemigroup.idem_add_idem b)
        (AddInverseSemigroup.mem_idempotents_iff.mp he_add),
      ← add_assoc, AddInverseSemigroup.mem_idempotents_iff.mp he_add]
  calc braceDot (e + a) b
    _ = braceDot (e * a) b := by rw [WeakLeftBrace.idem_add_eq_mul he a]
    _ = braceDot e (braceDot a b) + braceDot a b + braceDot e b := mul_braceDot hD e a b
    _ = (e + AddInverseSemigroup.idem (braceDot a b)) + braceDot a b + braceDot e b := by
      rw [idem_braceDot_eq_idem_add hD he (braceDot a b),
        AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.idem_add_idem (braceDot a b))
          (AddInverseSemigroup.mem_idempotents_iff.mp he_add)]
    _ = (e + braceDot a b) + braceDot e b := by
      rw [add_assoc e (AddInverseSemigroup.idem (braceDot a b)) (braceDot a b),
        AddInverseSemigroup.idem_add_self]
    _ = braceDot a b + (e + braceDot e b) := by rw [hcomm_e, add_assoc]
    _ = braceDot a b + braceDot e b := by rw [he_abs]
    _ = braceDot e b + braceDot a b := hcomm_eb

/-- Bundled idempotent additivity laws for the dot operation in a dual weak brace. -/
theorem cor_braceDot_idem_distrib (hD : IsDual S) (a b : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) :
    braceDot a (b + e) = braceDot a b + braceDot a e ∧
      braceDot (e + a) b = braceDot e b + braceDot a b :=
  ⟨braceDot_add_idem hD a b he, idem_add_braceDot hD he a b⟩

end DualBraceDotTheory

end Papers.arxiv_2307_03540
