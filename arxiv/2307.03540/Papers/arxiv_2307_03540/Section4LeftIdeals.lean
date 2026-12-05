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
public import PaperLib.GroupTheory.Semigroup.CliffordNilpotent
public import Papers.arxiv_2307_03540.Section1Basics
public import Papers.arxiv_2307_03540.Section2StructureYBE

/-!
# Section 4: Left Ideals of Dual Weak Braces

Formalization of Section 4 ("Left ideals of dual weak braces") of Catino, Mazzotta, and
Stefanelli, *"Solutions of the Yang-Baxter equation and strong semilattices of skew braces"*,
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `LeftIdeal`, `StrongLeftIdeal`, `IsLeftIdeal`, `IsStrongLeftIdeal`,
  `star_eq_lambdaFun_star_neg`, `leftIdeal_mul_mem`, `leftIdeal_star_mem`: left ideals and
  strong left ideals, and closure under multiplicative operations.
- `StrongSemilattice.IsInvariantStrongLeftIdealFamily`, `StrongSemilattice.restrictBundle`,
  `StrongSemilattice.strongLeftIdealOrderIso`,
  `StrongSemilattice.prop_strongSemilattice_strongLeftIdeal`: structural characterization of
  strong left ideals in a strong semilattice of skew braces.
- `strongLeftIdealOfEndInvariant`, `strongLeftIdealOfEndInvariant_of_finite`: repaired versions
  of Example 2 (every full endomorphism-invariant inverse additive subsemigroup, or additive
  subsemigroup when finite, is a strong left ideal; see `Section4Counterexample` for why closure
  under `-` cannot be omitted in the infinite case).
- `fixSet`, `mem_fixSet_iff_lambdaFun`, `fixLeftIdeal`: the fixed left ideal $\mathrm{Fix}(S)$.
- `addCenter`, `leftCenter`, `leftCenterStrongLeftIdeal`: the left center $Zl(S)$ as a strong
  left ideal.
- `dotClosure`, `dotClosure_add_normal`, `lemma_ideali_1`, `lemma_ideali_2`, `lemma_ideali_3`,
  `th_prop_divorante`: dot-product closure $X \cdot Y$ and ideal characterizations.
- `dotLeftIdeal`, `dotSumLeftIdeal`, `addCommLeftIdeal`: left ideals $I \cdot J$,
  $I \cdot J + J \cdot I$, and $[I, J]_+$ constructed from ideals $I, J$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2307_03540

open PaperLib

open WeakLeftBrace AddInverseSemigroup InverseSemigroup

private lemma add_idem_mem_mul_idempotents' {S : Type*} [WeakLeftBrace S] (a : S) :
    AddInverseSemigroup.idem a ∈ InverseSemigroup.idempotents S :=
  mem_add_idempotents_iff_mem_mul_idempotents.mp (AddInverseSemigroup.idem_mem_idempotents a)

private lemma mem_add_idem' {S : Type*} [WeakLeftBrace S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) : e + e = e :=
  AddInverseSemigroup.mem_idempotents_iff.mp (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)

private lemma add_idem_comm' {S : Type*} [WeakLeftBrace S] (a b : S) :
    AddInverseSemigroup.idem a + b = b + AddInverseSemigroup.idem a :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) _
    (AddInverseSemigroup.idem_mem_idempotents a) b

private lemma mem_idem_add_comm' {S : Type*} [WeakLeftBrace S] {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) (b : S) : e + b = b + e :=
  AddInverseSemigroup.isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) _
    (mem_add_idem' he) b

private lemma add_idem_eq_mul_right' {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (a : S)
    {e : S} (he : e ∈ InverseSemigroup.idempotents S) : a + e = a * e := by
  rw [← mem_idem_add_comm' he a, WeakLeftBrace.idem_add_eq_mul he a, hD.toClifford e he a]

/-! ### 1. Left Ideals and Strong Left Ideals (`arXiv.tex:795-805`) -/

section LeftAndStrongLeftIdeals

/-- Bundled left ideals of a weak left brace (re-exported from `WeakLeftBrace.LeftIdeal`). -/
abbrev LeftIdeal (S : Type*) [WeakLeftBrace S] := WeakLeftBrace.LeftIdeal S

/-- Bundled strong left ideals of a weak left brace (re-exported from
`WeakLeftBrace.StrongLeftIdeal`). -/
abbrev StrongLeftIdeal (S : Type*) [WeakLeftBrace S] := WeakLeftBrace.StrongLeftIdeal S

variable {S : Type*} [WeakLeftBrace S]

/-- A subset $I \subseteq S$ is a **left ideal** of $S$ if $I$ is a full additive inverse
subsemigroup of $(S, +)$ and $\lambda_a(I) \subseteq I$ for all $a \in S$. -/
def IsLeftIdeal (I : Set S) : Prop :=
  InverseSemigroup.idempotents S ⊆ I ∧
    AddInverseSemigroup.IsAddInverseSubsemigroup I ∧
    ∀ a : S, ∀ ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I

/-- Definitional unfolding of `IsLeftIdeal`. -/
theorem isLeftIdeal_def (I : Set S) :
    IsLeftIdeal I =
      (InverseSemigroup.idempotents S ⊆ I ∧
        AddInverseSemigroup.IsAddInverseSubsemigroup I ∧
        ∀ a : S, ∀ ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I) := by rfl

/-- Characterization of `IsLeftIdeal`. -/
@[simp, grind =] theorem isLeftIdeal_iff {I : Set S} :
    IsLeftIdeal I ↔
      InverseSemigroup.idempotents S ⊆ I ∧
        AddInverseSemigroup.IsAddInverseSubsemigroup I ∧
        ∀ a : S, ∀ ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I := by rfl

/-- Every bundled `LeftIdeal S` satisfies `IsLeftIdeal` on its carrier. -/
theorem LeftIdeal.isLeftIdeal_coe (I : LeftIdeal S) : IsLeftIdeal (I : Set S) :=
  ⟨I.idempotents_subset',
    AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
      ⟨fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha⟩,
    fun a _ hx ↦ I.lambdaFun_mem a hx⟩

/-- Equivalence between `IsLeftIdeal I` and being the carrier of a `LeftIdeal S`. -/
theorem isLeftIdeal_iff_exists_leftIdeal (I : Set S) :
    IsLeftIdeal I ↔ ∃ L : LeftIdeal S, (L : Set S) = I := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hL⟩ ↦ hL ▸ LeftIdeal.isLeftIdeal_coe L⟩
  have hSub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp h.2.1
  exact ⟨⟨I, h.1, hSub.1, hSub.2, h.2.2⟩, rfl⟩

/-- A subset $I \subseteq S$ is a **strong left ideal** of $S$ if it is a left ideal and a normal
subsemigroup of $(S, +)$. -/
def IsStrongLeftIdeal (I : Set S) : Prop :=
  IsLeftIdeal I ∧ AddInverseSemigroup.IsNormalSubset I

/-- Definitional unfolding of `IsStrongLeftIdeal`. -/
theorem isStrongLeftIdeal_def (I : Set S) :
    IsStrongLeftIdeal I = (IsLeftIdeal I ∧ AddInverseSemigroup.IsNormalSubset I) := by rfl

/-- Characterization of `IsStrongLeftIdeal`. -/
@[simp, grind =] theorem isStrongLeftIdeal_iff {I : Set S} :
    IsStrongLeftIdeal I ↔ IsLeftIdeal I ∧ AddInverseSemigroup.IsNormalSubset I := by rfl

/-- Every bundled `StrongLeftIdeal S` satisfies `IsStrongLeftIdeal` on its carrier. -/
theorem StrongLeftIdeal.isStrongLeftIdeal_coe (I : StrongLeftIdeal S) :
    IsStrongLeftIdeal (I : Set S) :=
  ⟨LeftIdeal.isLeftIdeal_coe I.toLeftIdeal, I.isAddNormalSubset⟩

/-- Equivalence between `IsStrongLeftIdeal I` and being the carrier of a `StrongLeftIdeal S`. -/
theorem isStrongLeftIdeal_iff_exists_strongLeftIdeal (I : Set S) :
    IsStrongLeftIdeal I ↔ ∃ L : StrongLeftIdeal S, (L : Set S) = I := by
  refine ⟨fun ⟨hL, hN⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ hL ▸ StrongLeftIdeal.isStrongLeftIdeal_coe L⟩
  have hSub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp hL.2.1
  have hconj := (WeakLeftBrace.StrongLeftIdeal.isAddNormalSubset_iff_conj
    (fun _ he ↦ hL.1 (mem_add_idempotents_iff_mem_mul_idempotents.mp he))
    hSub.1 hSub.2).mp hN
  exact ⟨⟨⟨I, hL.1, hSub.1, hSub.2, hL.2.2⟩, hconj⟩, rfl⟩

/-- Explicit identity $a^- = \lambda_{a^-}(-a)$ (`arXiv.tex:804`) from `prop_weak`. -/
theorem star_eq_lambdaFun_star_neg (a : S) : star a = lambdaFun (star a) (-a) := by
  calc star a
    _ = star a * (a * star a) := by rw [← mul_assoc, InverseSemigroup.star_mul_self_mul_star]
    _ = star a * (star (star a) + (-a)) := by
        rw [star_star, WeakLeftBrace.mul_star_self, ← AddInverseSemigroup.idem_eq_add_neg,
          WeakLeftBrace.idem_eq_neg_add]
    _ = lambdaFun (star a) (-a) := (WeakLeftBrace.lambdaFun_eq_mul_star_add (star a) (-a)).symm

/-- Every left ideal is closed under multiplication: $a \circ b = a + \lambda_a(b) \in I$. -/
theorem leftIdeal_mul_mem (I : LeftIdeal S) {a b : S} (ha : a ∈ I) (hb : b ∈ I) :
    a * b ∈ I :=
  WeakLeftBrace.mul_eq_add_lambdaFun a b ▸ I.add_mem ha (I.lambdaFun_mem a hb)

/-- Every left ideal is closed under multiplicative inversion: $a^- = \lambda_{a^-}(-a) \in I$. -/
theorem leftIdeal_star_mem (I : LeftIdeal S) {a : S} (ha : a ∈ I) : star a ∈ I :=
  star_eq_lambdaFun_star_neg a ▸ I.lambdaFun_mem (star a) (I.neg_mem ha)

/-- Every left ideal of a weak left brace is a weak sub-brace (a full inverse subsemigroup of
both $(S, +)$ and $(S, \circ)$). -/
theorem leftIdeal_isWeakSubbrace (I : LeftIdeal S) : IsWeakSubbrace (I : Set S) :=
  WeakLeftBrace.LeftIdeal.coe_toWeakSubbrace I ▸ WeakSubbrace.isWeakSubbrace_coe I.toWeakSubbrace

end LeftAndStrongLeftIdeals

/-! ### 2. Structure of Strong Left Ideals in Strong Semilattices (`arXiv.tex:810-812`) -/

namespace StrongSemilattice

variable {Y : Type*} [SemilatticeInf Y] {B : Y → Type*} [∀ α, SkewLeftBrace (B α)]

/-- Compatibility of a family of strong left ideals $(K_\alpha)_{\alpha \in Y}$ with the
connecting homomorphisms $\phi_{\alpha,\beta}$ of `ℬ`. -/
def IsInvariantStrongLeftIdealFamily (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α)) : Prop :=
  (∀ α : Y, (K α).IsStrongLeftIdeal) ∧
    ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : B α⦄, x ∈ K α → ℬ.map h x ∈ K β

/-- Definitional unfolding of `IsInvariantStrongLeftIdealFamily`. -/
theorem isInvariantStrongLeftIdealFamily_def (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α)) :
    IsInvariantStrongLeftIdealFamily ℬ K =
      ((∀ α : Y, (K α).IsStrongLeftIdeal) ∧
        ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : B α⦄, x ∈ K α → ℬ.map h x ∈ K β) := by rfl

/-- Characterization of `IsInvariantStrongLeftIdealFamily`. -/
@[simp, grind =] theorem isInvariantStrongLeftIdealFamily_iff {ℬ : StrongSemilatticeBundle Y B}
    {K : ∀ α : Y, SkewLeftBrace.Subbrace (B α)} :
    IsInvariantStrongLeftIdealFamily ℬ K ↔
      (∀ α : Y, (K α).IsStrongLeftIdeal) ∧
        ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : B α⦄, x ∈ K α → ℬ.map h x ∈ K β := by rfl

/-- Compatibility for all $\beta \le \alpha$ is equivalent to compatibility for all strict
inequalities $\beta < \alpha$ (matching `arXiv.tex:811`). -/
theorem isInvariantStrongLeftIdealFamily_iff_lt (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α)) :
    IsInvariantStrongLeftIdealFamily ℬ K ↔
      (∀ α : Y, (K α).IsStrongLeftIdeal) ∧
        ∀ ⦃α β : Y⦄ (h : β < α) ⦃x : B α⦄, x ∈ K α → ℬ.map (le_of_lt h) x ∈ K β := by
  refine and_congr_right fun _ ↦ ⟨fun h _ _ hlt _ hx ↦ h (le_of_lt hlt) hx, fun h α β hle x hx ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact h hlt hx
  · rw [ℬ.map_refl]; exact hx

section Restrict

variable (ℬ : StrongSemilatticeBundle Y B) (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α))
  (hinv : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : B α⦄, x ∈ K α → ℬ.map h x ∈ K β)

/-- Restriction $\psi_{\alpha,\beta} := {\phi_{\alpha,\beta}}|_{K_\alpha} : K_\alpha \to K_\beta$
of connecting homomorphisms along an invariant subbrace family `K`. -/
def restrictHom {α β : Y} (h : β ≤ α) : SkewLeftBraceHom (K α) (K β) where
  toFun x := ⟨ℬ.map h x.1, hinv h x.2⟩
  map_zero' := Subtype.ext (ℬ.map h).map_zero
  map_add' x y := Subtype.ext ((ℬ.map h).map_add x.1 y.1)
  map_one' := Subtype.ext (ℬ.map h).map_one
  map_mul' x y := Subtype.ext ((ℬ.map h).map_mul x.1 y.1)

@[simp, grind =] theorem restrictHom_apply_val {α β : Y} (h : β ≤ α) (x : K α) :
    (restrictHom ℬ K hinv h x).val = ℬ.map h x.val := by rfl

/-- Restricted strong semilattice bundle $[Y; K_\alpha; \psi_{\alpha,\beta}]$ over an invariant
family of subbraces `K`. -/
def restrictBundle : StrongSemilatticeBundle Y (fun α ↦ K α) where
  map {_ _} h := restrictHom ℬ K hinv h
  map_refl α x := Subtype.ext (ℬ.map_refl α x.1)
  map_comp {_ _ _} h₁ h₂ x := Subtype.ext (ℬ.map_comp h₁ h₂ x.1)

@[simp, grind =] theorem restrictBundle_map_apply_val {α β : Y} (h : β ≤ α) (x : K α) :
    ((restrictBundle ℬ K hinv).map h x).val = ℬ.map h x.val := by rfl

/-- Canonical embedding $[Y; K_\alpha; \psi_{\alpha,\beta}] \hookrightarrow
[Y; B_\alpha; \phi_{\alpha,\beta}]$. -/
def restrictEmbedding :
    WeakLeftBraceHom (WeakLeftBrace.StrongSemilattice (restrictBundle ℬ K hinv))
      (WeakLeftBrace.StrongSemilattice ℬ) where
  toFun p := ⟨p.idx, p.val.val⟩
  map_add' p q := WeakLeftBrace.StrongSemilattice.ext rfl <| heq_of_eq <| by
    change ((restrictBundle ℬ K hinv).map inf_le_left p.val).val +
        ((restrictBundle ℬ K hinv).map inf_le_right q.val).val =
      ℬ.map inf_le_left p.val.val + ℬ.map inf_le_right q.val.val
    rw [restrictBundle_map_apply_val, restrictBundle_map_apply_val]
  map_mul' p q := WeakLeftBrace.StrongSemilattice.ext rfl <| heq_of_eq <| by
    change ((restrictBundle ℬ K hinv).map inf_le_left p.val).val *
        ((restrictBundle ℬ K hinv).map inf_le_right q.val).val =
      ℬ.map inf_le_left p.val.val * ℬ.map inf_le_right q.val.val
    rw [restrictBundle_map_apply_val, restrictBundle_map_apply_val]

@[simp, grind =] theorem restrictEmbedding_apply
    (p : WeakLeftBrace.StrongSemilattice (restrictBundle ℬ K hinv)) :
    restrictEmbedding ℬ K hinv p = ⟨p.idx, p.val.val⟩ := by rfl

theorem restrictEmbedding_injective : Function.Injective (restrictEmbedding ℬ K hinv) := by
  rintro ⟨α₁, ⟨x₁, _⟩⟩ ⟨α₂, ⟨x₂, _⟩⟩ h
  rw [restrictEmbedding_apply, restrictEmbedding_apply] at h
  obtain rfl : α₁ = α₂ := congrArg WeakLeftBrace.StrongSemilattice.idx h
  obtain rfl : x₁ = x₂ := WeakLeftBrace.StrongSemilattice.mk_inj_iff.mp h
  rfl

theorem range_restrictEmbedding :
    Set.range (restrictEmbedding ℬ K hinv) =
      {p : WeakLeftBrace.StrongSemilattice ℬ | p.val ∈ K p.idx} := by
  ext ⟨α, x⟩
  refine ⟨?_, fun hx ↦ ⟨⟨α, ⟨x, hx⟩⟩, restrictEmbedding_apply ℬ K hinv _⟩⟩
  rintro ⟨⟨β, ⟨y, hy⟩⟩, h⟩
  rw [restrictEmbedding_apply] at h
  obtain rfl : β = α := congrArg WeakLeftBrace.StrongSemilattice.idx h
  obtain rfl : y = x := WeakLeftBrace.StrongSemilattice.mk_inj_iff.mp h
  exact hy

end Restrict

private lemma strongSemilattice_add_conj_val (ℬ : StrongSemilatticeBundle Y B)
    (c x : WeakLeftBrace.StrongSemilattice ℬ) :
    (-c + x + c).val =
      -(ℬ.map (inf_le_right : (c.idx ⊓ x.idx) ⊓ c.idx ≤ c.idx) c.val) +
        ℬ.map ((inf_le_left : (c.idx ⊓ x.idx) ⊓ c.idx ≤ c.idx ⊓ x.idx).trans
          (inf_le_right : c.idx ⊓ x.idx ≤ x.idx)) x.val +
        ℬ.map (inf_le_right : (c.idx ⊓ x.idx) ⊓ c.idx ≤ c.idx) c.val := by
  rw [WeakLeftBrace.StrongSemilattice.add_val, WeakLeftBrace.StrongSemilattice.add_val,
    WeakLeftBrace.StrongSemilattice.neg_val, SkewLeftBraceHom.map_add, SkewLeftBraceHom.map_neg,
    SkewLeftBraceHom.map_neg, ℬ.map_comp, ℬ.map_comp]

/-- Order isomorphism between strong left ideals of `WeakLeftBrace.StrongSemilattice ℬ` and
invariant families of fiber strong left ideals $(K_\alpha)_{\alpha \in Y}$ (`arXiv.tex:810-812`).
-/
def strongLeftIdealOrderIso (ℬ : StrongSemilatticeBundle Y B) :
    StrongLeftIdeal (WeakLeftBrace.StrongSemilattice ℬ) ≃o
      {K : ∀ α : Y, SkewLeftBrace.Subbrace (B α) //
        IsInvariantStrongLeftIdealFamily ℬ K} where
  toFun L := ⟨fun α ↦
      { carrier := {a : B α | (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L}
        zero_mem' := by
          change (⟨α, 0⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← SkewLeftBrace.one_eq_zero]
          exact L.idempotent_mem ((WeakLeftBrace.StrongSemilattice.mem_idempotents_iff
            (ℬ := ℬ) (x := ⟨α, 1⟩)).mpr rfl)
        add_mem' := fun {a b} ha hb ↦ by
          change (⟨α, a + b⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.mk_add_mk]; exact L.add_mem ha hb
        neg_mem' := fun {a} ha ↦ by
          change (⟨α, -a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.neg_mk]; exact L.neg_mem ha
        mul_mem' := fun {a b} ha hb ↦ by
          change (⟨α, a * b⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.mk_mul_mk]; exact L.toLeftIdeal.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change (⟨α, a⁻¹⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.star_mk]; exact L.toLeftIdeal.star_mem ha },
    ⟨fun α ↦ (SkewLeftBrace.Subbrace.isStrongLeftIdeal_iff _).mpr
        ⟨fun a _ hx ↦ by
          change (⟨α, SkewLeftBrace.lambdaFun a _⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.mk_lambdaFun_mk]
          exact L.toLeftIdeal.lambdaFun_mem ⟨α, a⟩ hx,
        ⟨fun _ hx g ↦ by
          change (⟨α, g + _ + -g⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L
          rw [← WeakLeftBrace.StrongSemilattice.mk_add_mk,
            ← WeakLeftBrace.StrongSemilattice.mk_add_mk,
            ← WeakLeftBrace.StrongSemilattice.neg_mk]
          exact L.conj_add_mem ⟨α, g⟩ hx⟩⟩,
      fun {α β} h {a} ha ↦ by
        have hz : (⟨β, 0⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈
            InverseSemigroup.idempotents (WeakLeftBrace.StrongSemilattice ℬ) :=
          WeakLeftBrace.StrongSemilattice.mem_idempotents_iff.mpr SkewLeftBrace.one_eq_zero.symm
        have hs := L.add_mem ha (L.idempotent_mem hz)
        rwa [WeakLeftBrace.StrongSemilattice.add_of_le h, add_zero] at hs⟩⟩
  invFun K :=
    { carrier := {x : WeakLeftBrace.StrongSemilattice ℬ | x.val ∈ K.1 x.idx}
      idempotents_subset' := fun _ hx ↦ by
        dsimp
        rw [WeakLeftBrace.StrongSemilattice.mem_idempotents_iff.mp hx, SkewLeftBrace.one_eq_zero]
        exact (K.1 _).zero_mem'
      add_mem' := fun {_ _} hx hy ↦
        (K.1 _).add_mem' (K.2.2 inf_le_left hx) (K.2.2 inf_le_right hy)
      neg_mem' := fun {_} hx ↦ (K.1 _).neg_mem' hx
      lambda_mem' := fun c {_} hx ↦ by
        change (WeakLeftBrace.lambdaFun c _).val ∈ K.1 _
        rw [WeakLeftBrace.StrongSemilattice.lambdaFun_apply]
        exact (K.2.1 _).isLeftIdeal _ _ (K.2.2 inf_le_right hx)
      add_normal' := fun c {x} hx ↦ by
        change (-c + x + c).val ∈ K.1 (-c + x + c).idx
        rw [strongSemilattice_add_conj_val]
        have hconj := (K.2.1 _).addNormal.conj_mem _
          (K.2.2 ((inf_le_left : (c.idx ⊓ x.idx) ⊓ c.idx ≤ c.idx ⊓ x.idx).trans
            inf_le_right) hx)
          (-(ℬ.map (inf_le_right : (c.idx ⊓ x.idx) ⊓ c.idx ≤ c.idx) c.val))
        rwa [_root_.neg_neg, SkewLeftBrace.Subbrace.mem_toAddSubgroup] at hconj }
  left_inv _ := WeakLeftBrace.StrongLeftIdeal.ext fun ⟨_, _⟩ ↦ Iff.rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ SkewLeftBrace.Subbrace.ext fun _ ↦ Iff.rfl
  map_rel_iff' {_ _} := ⟨fun h ⟨_, _⟩ hx ↦ h _ hx, fun h _ _ hx ↦ h hx⟩

@[simp, grind =] theorem mem_strongLeftIdealOrderIso_iff (ℬ : StrongSemilatticeBundle Y B)
    (L : StrongLeftIdeal (WeakLeftBrace.StrongSemilattice ℬ)) (α : Y) (a : B α) :
    a ∈ (strongLeftIdealOrderIso ℬ L).1 α ↔
      (⟨α, a⟩ : WeakLeftBrace.StrongSemilattice ℬ) ∈ L := by rfl

@[simp, grind =] theorem mem_strongLeftIdealOrderIso_symm_iff (ℬ : StrongSemilatticeBundle Y B)
    (K : {K : ∀ α : Y, SkewLeftBrace.Subbrace (B α) //
      IsInvariantStrongLeftIdealFamily ℬ K})
    (x : WeakLeftBrace.StrongSemilattice ℬ) :
    x ∈ (strongLeftIdealOrderIso ℬ).symm K ↔ x.val ∈ K.1 x.idx := by rfl

/-- Direct forward and converse characterization of strong left ideals of a strong semilattice
of skew braces (`arXiv.tex:810-812`), using `restrictBundle` and `restrictEmbedding`. -/
theorem prop_strongSemilattice_strongLeftIdeal (ℬ : StrongSemilatticeBundle Y B) :
    (∀ (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α))
      (hK : ∀ α : Y, (K α).IsStrongLeftIdeal)
      (hlt : ∀ ⦃α β : Y⦄ (h : β < α) ⦃x : B α⦄, x ∈ K α → ℬ.map (le_of_lt h) x ∈ K β),
      IsStrongLeftIdeal (Set.range (restrictEmbedding ℬ K
        (isInvariantStrongLeftIdealFamily_iff.mp
          ((isInvariantStrongLeftIdealFamily_iff_lt ℬ K).mpr ⟨hK, hlt⟩)).2))) ∧
    (∀ L : StrongLeftIdeal (WeakLeftBrace.StrongSemilattice ℬ),
      ∃ (K : ∀ α : Y, SkewLeftBrace.Subbrace (B α))
        (_ : ∀ α : Y, (K α).IsStrongLeftIdeal)
        (hinv : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : B α⦄, x ∈ K α → ℬ.map h x ∈ K β),
        (L : Set (WeakLeftBrace.StrongSemilattice ℬ)) =
          Set.range (restrictEmbedding ℬ K hinv) ∧
        Nonempty (WeakLeftBraceEquiv
          (WeakLeftBrace.StrongSemilattice (restrictBundle ℬ K hinv)) L.toWeakSubbrace)) := by
  refine ⟨fun K hK hlt ↦ ?_, fun L ↦ ?_⟩
  · have hfam : IsInvariantStrongLeftIdealFamily ℬ K :=
      (isInvariantStrongLeftIdealFamily_iff_lt ℬ K).mpr ⟨hK, hlt⟩
    rw [range_restrictEmbedding]
    exact StrongLeftIdeal.isStrongLeftIdeal_coe ((strongLeftIdealOrderIso ℬ).symm ⟨K, hfam⟩)
  · let K := (strongLeftIdealOrderIso ℬ L).1
    have hK := isInvariantStrongLeftIdealFamily_iff.mp (strongLeftIdealOrderIso ℬ L).2
    refine ⟨K, hK.1, hK.2, (range_restrictEmbedding ℬ K hK.2).symm, ⟨?_⟩⟩
    exact
      { toFun := fun p ↦
          ⟨⟨p.idx, p.val.val⟩, (WeakLeftBrace.StrongLeftIdeal.mem_toWeakSubbrace L).mpr p.val.2⟩
        invFun := fun q ↦
          ⟨q.1.idx, ⟨q.1.val, (WeakLeftBrace.StrongLeftIdeal.mem_toWeakSubbrace L).mp q.2⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        map_add' := fun p q ↦ Subtype.ext ((restrictEmbedding ℬ K hK.2).map_add p q)
        map_mul' := fun p q ↦ Subtype.ext ((restrictEmbedding ℬ K hK.2).map_mul p q) }

end StrongSemilattice

/-! ### 3. Endomorphism-Invariant Additive Subsemigroups (`arXiv.tex:818-820`) -/

private def addPow {S : Type*} [AddSemigroup S] (a : S) : ℕ → S
  | 0 => a
  | k + 1 => addPow a k + a

private lemma addPow_mem {S : Type*} [AddSemigroup S] {I : Set S}
    (hadd : ∀ ⦃x y : S⦄, x ∈ I → y ∈ I → x + y ∈ I) {a : S} (ha : a ∈ I) (k : ℕ) :
    addPow a k ∈ I := by
  induction k with
  | zero => exact ha
  | succ _ ih => exact hadd ih ha

private lemma addPow_add_eq {S : Type*} [AddSemigroup S] (a : S) (k m : ℕ) :
    addPow a (k + m + 1) = addPow a k + addPow a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, addPow, ih, addPow, add_assoc]

section EndInvariantExample

variable {S : Type*} [WeakLeftBrace S]

/-- Inner additive conjugation $x \mapsto -a + x + a$ as an `AddHom S S` in any weak left
brace (since $(S, +)$ is an additive Clifford semigroup). -/
def innerConjAddHom (a : S) : AddHom S S where
  toFun x := -a + x + a
  map_add' x y := by
    calc -a + (x + y) + a
      _ = (-a + a + -a) + (x + y) + a := by rw [AddInverseSemigroup.neg_add_add_self]
      _ = -a + ((a + -a) + x) + y + a := by simp only [add_assoc]
      _ = -a + (x + (a + -a)) + y + a := by
          rw [← AddInverseSemigroup.idem_eq_add_neg, add_idem_comm' a x]
      _ = (-a + x + a) + (-a + y + a) := by simp only [add_assoc]

@[simp, grind =] theorem innerConjAddHom_apply (a x : S) :
    innerConjAddHom a x = -a + x + a := by rfl

/-- Repaired Example (`arXiv.tex:818-820`): every full endomorphism-invariant **inverse**
additive subsemigroup of $(S, +)$ is a strong left ideal of $S$ (see
`endInvariant_not_strongLeftIdeal_counterexample` for why closure under `-` cannot be omitted). -/
def strongLeftIdealOfEndInvariant (I : Set S)
    (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hneg : ∀ ⦃a : S⦄, a ∈ I → -a ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) : StrongLeftIdeal S where
  carrier := I
  idempotents_subset' := hE
  add_mem' := hadd
  neg_mem' := hneg
  lambda_mem' a _ hx := by
    simpa only [WeakLeftBrace.lambdaAddHom_apply] using hEnd (WeakLeftBrace.lambdaAddHom a) hx
  add_normal' a _ hx := hEnd (innerConjAddHom a) hx

@[simp, grind =] theorem coe_strongLeftIdealOfEndInvariant (I : Set S)
    (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hneg : ∀ ⦃a : S⦄, a ∈ I → -a ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) :
    (strongLeftIdealOfEndInvariant I hE hadd hneg hEnd : Set S) = I := by rfl

@[simp, grind =] theorem mem_strongLeftIdealOfEndInvariant_iff (I : Set S)
    (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hneg : ∀ ⦃a : S⦄, a ∈ I → -a ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) {x : S} :
    x ∈ strongLeftIdealOfEndInvariant I hE hadd hneg hEnd ↔ x ∈ I := by rfl

private lemma idem_addPow (a : S) (k : ℕ) :
    AddInverseSemigroup.idem (addPow a k) = AddInverseSemigroup.idem a := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [addPow, WeakLeftBrace.idem_add, ih, AddInverseSemigroup.idem_add_idem]

/-- In a finite weak left brace, additive closure of a subset $I$ automatically implies closure
under additive negation. -/
theorem neg_mem_of_add_mem_of_finite [Finite S] {I : Set S}
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I) {a : S} (ha : a ∈ I) : -a ∈ I := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (addPow a)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  rw [hd, addPow_add_eq] at hij
  have hidem : AddInverseSemigroup.idem a = addPow a d := by
    calc AddInverseSemigroup.idem a
      _ = -addPow a i + addPow a i := (idem_addPow a i).symm.trans (WeakLeftBrace.idem_eq_neg_add _)
      _ = (-addPow a i + addPow a i) + addPow a d := by
          rw [add_assoc, ← congrArg (-addPow a i + ·) hij]
      _ = addPow a d := by
          rw [← WeakLeftBrace.idem_eq_neg_add, idem_addPow, ← idem_addPow a d,
            AddInverseSemigroup.idem_add_self]
  cases d with
  | zero =>
    have hneg_eq : -a = a := by rw [addPow] at hidem; rw [← hidem, AddInverseSemigroup.neg_idem]
    rw [hneg_eq]; exact ha
  | succ m =>
    have hsum : AddInverseSemigroup.idem a = a + addPow a m := by
      have h0 := addPow_add_eq a 0 m
      rw [Nat.zero_add, addPow] at h0
      exact hidem.trans h0
    have hneg_eq : -a = addPow a m := by
      calc -a
        _ = -a + AddInverseSemigroup.idem a := by
            rw [← WeakLeftBrace.idem_neg, WeakLeftBrace.add_idem_self]
        _ = (-a + a) + addPow a m := by rw [hsum, add_assoc]
        _ = addPow a m := by
            rw [← WeakLeftBrace.idem_eq_neg_add, ← idem_addPow a m,
              AddInverseSemigroup.idem_add_self]
    rw [hneg_eq]; exact addPow_mem hadd ha m

/-- Finite variant of `strongLeftIdealOfEndInvariant` (`arXiv.tex:818-820`): when $S$ is finite,
additive closure alone yields `neg_mem`, so every full endomorphism-invariant subsemigroup of
$(S, +)$ is a strong left ideal. -/
def strongLeftIdealOfEndInvariant_of_finite [Finite S] (I : Set S)
    (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) : StrongLeftIdeal S :=
  strongLeftIdealOfEndInvariant I hE hadd (fun _ ha ↦ neg_mem_of_add_mem_of_finite hadd ha) hEnd

@[simp, grind =] theorem coe_strongLeftIdealOfEndInvariant_of_finite [Finite S]
    (I : Set S) (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) :
    (strongLeftIdealOfEndInvariant_of_finite I hE hadd hEnd : Set S) = I := by rfl

@[simp, grind =] theorem mem_strongLeftIdealOfEndInvariant_of_finite_iff [Finite S]
    (I : Set S) (hE : InverseSemigroup.idempotents S ⊆ I)
    (hadd : ∀ ⦃a b : S⦄, a ∈ I → b ∈ I → a + b ∈ I)
    (hEnd : ∀ φ : AddHom S S, ∀ ⦃x : S⦄, x ∈ I → φ x ∈ I) {x : S} :
    x ∈ strongLeftIdealOfEndInvariant_of_finite I hE hadd hEnd ↔ x ∈ I := by rfl

end EndInvariantExample

/-! ### 4. The Fixed Left Ideal $\mathrm{Fix}(S)$ (`arXiv.tex:826-847`) -/

section FixIdeal

/-- The set $\mathrm{Fix}(S) = \{b \in S \mid \forall a \in S,\, a + b = a \circ b\}$. -/
def fixSet (S : Type*) [WeakLeftBrace S] : Set S := {b : S | ∀ a : S, a + b = a * b}

/-- Definitional unfolding of `fixSet`. -/
theorem fixSet_def (S : Type*) [WeakLeftBrace S] :
    fixSet S = {b : S | ∀ a : S, a + b = a * b} := by rfl

/-- Membership characterization for `fixSet`. -/
@[simp, grind =] theorem mem_fixSet_iff {S : Type*} [WeakLeftBrace S] {b : S} :
    b ∈ fixSet S ↔ ∀ a : S, a + b = a * b := by rfl

/-- Characterization of $\mathrm{Fix}(S)$ via $\lambda_a$ (`arXiv.tex:830`):
$b \in \mathrm{Fix}(S) \iff \forall a \in S,\, \lambda_a(b) = a^0 + b$. -/
theorem mem_fixSet_iff_lambdaFun {S : Type*} [WeakLeftBrace S] {b : S} :
    b ∈ fixSet S ↔ ∀ a : S, lambdaFun a b = AddInverseSemigroup.idem a + b := by
  refine ⟨fun hb a ↦ ?_, fun h a ↦ ?_⟩
  · rw [WeakLeftBrace.lambdaFun_apply, ← hb a, ← add_assoc, ← WeakLeftBrace.idem_eq_neg_add]
  · rw [WeakLeftBrace.mul_eq_add_lambdaFun, h a, ← add_assoc, WeakLeftBrace.add_idem_self]

/-- Proposition (`arXiv.tex:826-847`): $\mathrm{Fix}(S)$ is a left ideal of any dual weak brace
$S$. -/
def fixLeftIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) : LeftIdeal S where
  carrier := fixSet S
  idempotents_subset' _ he a := add_idem_eq_mul_right' hD a he
  add_mem' {b c} hb hc a := by rw [← add_assoc, hb a, hc (a * b), hc b, mul_assoc]
  neg_mem' {b} hb a := by
    calc a + -b
      _ = a + (-b + AddInverseSemigroup.idem a) := by
          rw [← add_idem_comm' a (-b), ← add_assoc, WeakLeftBrace.add_idem_self]
      _ = a - (a + b) + a := by
          rw [WeakLeftBrace.idem_eq_neg_add, ← add_assoc (-b), ← add_assoc a,
            ← AddInverseSemigroup.neg_add_rev, ← AddInverseSemigroup.sub_eq_add_neg]
      _ = a * (-b) := by rw [hb a, ← WeakLeftBrace.mul_neg]
  lambda_mem' a {b} hb c := by
    have hlam := mem_fixSet_iff_lambdaFun.mp hb
    calc c + lambdaFun a b
      _ = c + (AddInverseSemigroup.idem c + AddInverseSemigroup.idem a) + b := by
          rw [hlam a]
          nth_rw 1 [← WeakLeftBrace.add_idem_self c]
          simp only [add_assoc]
      _ = c + (AddInverseSemigroup.idem c * AddInverseSemigroup.idem a) + b := by
          rw [WeakLeftBrace.add_eq_mul_of_mem_idempotents
            (add_idem_mem_mul_idempotents' c) (add_idem_mem_mul_idempotents' a)]
      _ = c - (c * a) + ((c * a) + b) := by
          rw [← hD.idem_mul, WeakLeftBrace.idem_eq_neg_add, ← add_assoc,
            ← AddInverseSemigroup.sub_eq_add_neg, add_assoc (c - c * a)]
      _ = c * lambdaFun a b := by
          rw [hb (c * a), AddInverseSemigroup.sub_eq_add_neg, add_assoc,
            ← WeakLeftBrace.lambdaFun_apply, WeakLeftBrace.lambdaFun_mul,
            ← WeakLeftBrace.mul_eq_add_lambdaFun]

@[simp, grind =] theorem coe_fixLeftIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    (fixLeftIdeal hD : Set S) = fixSet S := by rfl

@[simp, grind =] theorem mem_fixLeftIdeal_iff {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {b : S} : b ∈ fixLeftIdeal hD ↔ b ∈ fixSet S := by rfl

end FixIdeal

/-! ### 5. The Left Center $Zl(S)$ (`arXiv.tex:852-855`) -/

section LeftCenter

/-- The additive center $\zeta(S, +) = \{a \in S \mid \forall b \in S,\, a + b = b + a\}$. -/
def addCenter (S : Type*) [AddSemigroup S] : Set S := {a : S | ∀ b : S, a + b = b + a}

/-- Definitional unfolding of `addCenter`. -/
theorem addCenter_def (S : Type*) [AddSemigroup S] :
    addCenter S = {a : S | ∀ b : S, a + b = b + a} := by rfl

/-- Membership characterization for `addCenter`. -/
@[simp, grind =] theorem mem_addCenter_iff {S : Type*} [AddSemigroup S] {a : S} :
    a ∈ addCenter S ↔ ∀ b : S, a + b = b + a := by rfl

/-- The **left center** (or **right annihilator**) $Zl(S) := \mathrm{Fix}(S) \cap \zeta(S, +)$. -/
def leftCenter (S : Type*) [WeakLeftBrace S] : Set S := fixSet S ∩ addCenter S

/-- Definitional unfolding of `leftCenter`. -/
theorem leftCenter_def (S : Type*) [WeakLeftBrace S] :
    leftCenter S = fixSet S ∩ addCenter S := by rfl

/-- Membership characterization for `leftCenter`. -/
@[simp, grind =] theorem mem_leftCenter_iff {S : Type*} [WeakLeftBrace S] {a : S} :
    a ∈ leftCenter S ↔ a ∈ fixSet S ∧ a ∈ addCenter S := by rfl

private lemma add_idem_lambdaFun' {S : Type*} [WeakLeftBrace S] (c a : S) :
    AddInverseSemigroup.idem c + lambdaFun c a = lambdaFun c a := by
  rw [WeakLeftBrace.idem_eq_neg_add, WeakLeftBrace.lambdaFun_apply,
    ← add_assoc (-c + c) (-c), AddInverseSemigroup.neg_add_add_self]

private lemma addCenter_lambdaFun_mem {S : Type*} [WeakLeftBrace S] {a : S}
    (ha : a ∈ addCenter S) (c : S) : lambdaFun c a ∈ addCenter S := by
  intro b
  have hcb : AddInverseSemigroup.idem c + b = lambdaFun c (lambdaFun (star c) b) := by
    rw [← WeakLeftBrace.lambdaFun_mul,
      WeakLeftBrace.lambdaFun_idem_eq_add (InverseSemigroup.mul_star_self_mem_idempotents c),
      WeakLeftBrace.mul_star_self, ← WeakLeftBrace.idem_eq_neg_add]
  have hlam : lambdaFun c a + (AddInverseSemigroup.idem c + b) =
      (AddInverseSemigroup.idem c + b) + lambdaFun c a := by
    rw [hcb, ← WeakLeftBrace.lambdaFun_add, ha _, WeakLeftBrace.lambdaFun_add]
  calc lambdaFun c a + b
    _ = lambdaFun c a + (AddInverseSemigroup.idem c + b) := by
        rw [← add_assoc, ← add_idem_comm' c, add_idem_lambdaFun']
    _ = b + lambdaFun c a := by rw [hlam, add_idem_comm' c b, add_assoc, add_idem_lambdaFun']

/-- The left center $Zl(S)$ is a strong left ideal of any dual weak brace $S$
(`arXiv.tex:852-855`). -/
def leftCenterStrongLeftIdeal {S : Type*} [WeakLeftBrace S] (hD : IsDual S) :
    StrongLeftIdeal S where
  carrier := leftCenter S
  idempotents_subset' e he :=
    ⟨(fixLeftIdeal hD).idempotent_mem he, fun b ↦ mem_idem_add_comm' he b⟩
  add_mem' {a b} ha hb :=
    ⟨(fixLeftIdeal hD).add_mem ha.1 hb.1, fun c ↦ by
      rw [add_assoc, hb.2 c, ← add_assoc, ha.2 c, add_assoc]⟩
  neg_mem' {a} ha :=
    ⟨(fixLeftIdeal hD).neg_mem ha.1, fun b ↦ by
      simpa only [AddInverseSemigroup.neg_add_rev, AddInverseSemigroup.neg_neg] using
        congrArg (-·) (ha.2 (-b)).symm⟩
  lambda_mem' c {a} ha := ⟨(fixLeftIdeal hD).lambdaFun_mem c ha.1, addCenter_lambdaFun_mem ha.2 c⟩
  add_normal' c {a} ha := by
    rw [add_assoc, ha.2 c, ← add_assoc, ← WeakLeftBrace.idem_eq_neg_add]
    exact ⟨(fixLeftIdeal hD).add_mem
        ((fixLeftIdeal hD).idempotent_mem (add_idem_mem_mul_idempotents' c)) ha.1,
      fun b ↦ by rw [add_assoc, ha.2 b, ← add_assoc, add_idem_comm' c b, add_assoc]⟩

@[simp, grind =] theorem coe_leftCenterStrongLeftIdeal {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) : (leftCenterStrongLeftIdeal hD : Set S) = leftCenter S := by rfl

@[simp, grind =] theorem mem_leftCenterStrongLeftIdeal_iff {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) {a : S} : a ∈ leftCenterStrongLeftIdeal hD ↔ a ∈ leftCenter S := by rfl

end LeftCenter

/-! ### 6. The Dot Product Closure $X \cdot Y$ (`arXiv.tex:860`) -/

section DotClosure

variable {S : Type*} [WeakLeftBrace S]

private lemma subset_addClosure' {T : Type*} [AddInverseSemigroup T] {s : Set T} :
    s ⊆ AddInverseSemigroup.addClosure s := fun _ hx ↦ by
  rw [AddInverseSemigroup.addClosure_def]; exact fun _ _ hs ↦ hs hx

private lemma addClosure_subset_iff' {T : Type*} [AddInverseSemigroup T] {s U : Set T}
    (hU : AddInverseSemigroup.IsAddInverseSubsemigroup U) :
    AddInverseSemigroup.addClosure s ⊆ U ↔ s ⊆ U := by
  refine ⟨fun h ↦ subset_addClosure'.trans h, fun h x hx ↦ ?_⟩
  rw [AddInverseSemigroup.addClosure_def] at hx; exact hx U hU h

@[elab_as_elim]
private lemma addClosure_induction' {T : Type*} [AddInverseSemigroup T] {s : Set T} {p : T → Prop}
    (mem : ∀ x ∈ s, p x) (add : ∀ x y : T, p x → p y → p (x + y))
    (neg : ∀ x : T, p x → p (-x)) {x : T} (hx : x ∈ AddInverseSemigroup.addClosure s) :
    p x := by
  rw [AddInverseSemigroup.addClosure_def] at hx
  exact hx {y : T | p y} (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
    ⟨fun _ _ hx hy ↦ add _ _ hx hy, fun _ hx ↦ neg _ hx⟩) mem

/-- For $X, Y \subseteq S$, $X \cdot Y$ is the additive inverse subsemigroup of $(S, +)$ generated
by $\{x \cdot y \mid x \in X,\, y \in Y\}$ (`arXiv.tex:860`). -/
def dotClosure (X Y : Set S) : Set S :=
  AddInverseSemigroup.addClosure {z : S | ∃ x ∈ X, ∃ y ∈ Y, braceDot x y = z}

/-- Definitional unfolding of `dotClosure`. -/
theorem dotClosure_def (X Y : Set S) :
    dotClosure X Y =
      AddInverseSemigroup.addClosure {z : S | ∃ x ∈ X, ∃ y ∈ Y, braceDot x y = z} := by rfl

/-- `dotClosure X Y` is an additive inverse subsemigroup of $S$. -/
theorem isAddInverseSubsemigroup_dotClosure (X Y : Set S) :
    AddInverseSemigroup.IsAddInverseSubsemigroup (dotClosure X Y) :=
  AddInverseSemigroup.isAddInverseSubsemigroup_addClosure _

/-- Every dot product $x \cdot y$ with $x \in X$ and $y \in Y$ belongs to `dotClosure X Y`. -/
theorem braceDot_mem_dotClosure {X Y : Set S} {x y : S} (hx : x ∈ X) (hy : y ∈ Y) :
    braceDot x y ∈ dotClosure X Y :=
  subset_addClosure' ⟨x, hx, y, hy, rfl⟩

/-- Galois characterization of `dotClosure X Y ⊆ T` for additive inverse subsemigroups `T`. -/
theorem dotClosure_subset_iff {X Y T : Set S}
    (hT : AddInverseSemigroup.IsAddInverseSubsemigroup T) :
    dotClosure X Y ⊆ T ↔ ∀ x ∈ X, ∀ y ∈ Y, braceDot x y ∈ T := by
  rw [dotClosure_def, addClosure_subset_iff' hT]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy⟩

/-- Structural induction principle for membership in `dotClosure X Y`. -/
@[elab_as_elim]
theorem dotClosure_induction {X Y : Set S} {p : S → Prop}
    (mem : ∀ x ∈ X, ∀ y ∈ Y, p (braceDot x y))
    (add : ∀ u v : S, p u → p v → p (u + v))
    (neg : ∀ u : S, p u → p (-u)) {z : S} (hz : z ∈ dotClosure X Y) : p z :=
  addClosure_induction' (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact mem x hx y hy) add neg hz

/-- Monotonicity of `dotClosure` in both arguments. -/
theorem dotClosure_mono {X₁ X₂ Y₁ Y₂ : Set S} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    dotClosure X₁ Y₁ ⊆ dotClosure X₂ Y₂ :=
  (dotClosure_subset_iff (isAddInverseSubsemigroup_dotClosure X₂ Y₂)).mpr fun _ hx _ hy ↦
    braceDot_mem_dotClosure (hX hx) (hY hy)

/-- If $E(S) \subseteq X$ and $E(S) \subseteq Y$, then $E(S) \subseteq X \cdot Y$. -/
theorem idempotents_subset_dotClosure {X Y : Set S}
    (hX : InverseSemigroup.idempotents S ⊆ X) (hY : InverseSemigroup.idempotents S ⊆ Y) :
    InverseSemigroup.idempotents S ⊆ dotClosure X Y := fun e he ↦ by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  have hdot : braceDot e e = e := by
    rw [braceDot_apply, AddInverseSemigroup.sub_eq_add_neg,
      InverseSemigroup.mem_idempotents_iff.mp he,
      AddInverseSemigroup.neg_eq_self_of_mem_idempotents hea,
      AddInverseSemigroup.mem_idempotents_iff.mp hea,
      AddInverseSemigroup.mem_idempotents_iff.mp hea]
  exact hdot ▸ braceDot_mem_dotClosure (hX he) (hY he)

/-- For ideals $I, J$ of a dual weak brace $S$, `dotClosure I J` is stable under additive
conjugation $v \mapsto u + v - u$ by elements $u \in J$ (via `prop:cdot-circ`-2). -/
theorem dotClosure_add_normal (hD : IsDual S) (I J : Ideal S) :
    ∀ ⦃u : S⦄, u ∈ J → ∀ ⦃v : S⦄, v ∈ dotClosure (I : Set S) (J : Set S) →
      u + v - u ∈ dotClosure (I : Set S) (J : Set S) := by
  intro u hu v hv
  have hsub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_dotClosure (I : Set S) (J : Set S))
  refine dotClosure_induction (X := (I : Set S)) (Y := (J : Set S))
    (p := fun w ↦ u + w - u ∈ dotClosure (I : Set S) (J : Set S)) ?_ ?_ ?_ hv
  · intro x hx h hh
    have hgen := hsub.1 (hsub.2 (braceDot_mem_dotClosure hx hu))
      (braceDot_mem_dotClosure hx (J.add_mem hu hh))
    have h1 : AddInverseSemigroup.idem (u + braceDot x h - u) =
        AddInverseSemigroup.idem u + AddInverseSemigroup.idem x + AddInverseSemigroup.idem h := by
      rw [AddInverseSemigroup.sub_eq_add_neg, WeakLeftBrace.idem_add, WeakLeftBrace.idem_add,
        WeakLeftBrace.idem_neg, idem_braceDot hD x h, add_assoc,
        AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.add_mem_idempotents (AddInverseSemigroup.idem_mem_idempotents x)
            (AddInverseSemigroup.idem_mem_idempotents h))
          (AddInverseSemigroup.idem_mem_idempotents u),
        ← add_assoc, AddInverseSemigroup.idem_add_idem, add_assoc]
    have h2 : AddInverseSemigroup.idem x + AddInverseSemigroup.idem u +
        AddInverseSemigroup.idem (u + braceDot x h - u) =
        AddInverseSemigroup.idem (u + braceDot x h - u) := by
      have hid_ux : (AddInverseSemigroup.idem u + AddInverseSemigroup.idem x) +
          (AddInverseSemigroup.idem u + AddInverseSemigroup.idem x) =
          AddInverseSemigroup.idem u + AddInverseSemigroup.idem x :=
        AddInverseSemigroup.mem_idempotents_iff.mp (AddInverseSemigroup.add_mem_idempotents
          (AddInverseSemigroup.idem_mem_idempotents u)
          (AddInverseSemigroup.idem_mem_idempotents x))
      rw [h1, AddInverseSemigroup.add_comm_of_idempotent
          (AddInverseSemigroup.idem_mem_idempotents x)
          (AddInverseSemigroup.idem_mem_idempotents u),
        ← add_assoc (AddInverseSemigroup.idem u + AddInverseSemigroup.idem x), hid_ux]
    have hconj : -(braceDot x u) + braceDot x (u + h) = u + braceDot x h - u := by
      calc -(braceDot x u) + braceDot x (u + h)
        _ = (-braceDot x u + braceDot x u) + (u + braceDot x h - u) := by
            rw [braceDot_add hD x u h]
            simp only [AddInverseSemigroup.sub_eq_add_neg, add_assoc]
        _ = (AddInverseSemigroup.idem x + AddInverseSemigroup.idem u) +
              (AddInverseSemigroup.idem (u + braceDot x h - u) + (u + braceDot x h - u)) := by
            rw [← WeakLeftBrace.idem_eq_neg_add, idem_braceDot hD x u,
              AddInverseSemigroup.idem_add_self]
        _ = u + braceDot x h - u := by
            rw [← add_assoc, h2, AddInverseSemigroup.idem_add_self]
    exact hconj ▸ hgen
  · intro w₁ w₂ hw₁ hw₂
    have heq : u + (w₁ + w₂) - u = (u + w₁ - u) + (u + w₂ - u) := by
      calc u + (w₁ + w₂) - u
        _ = (u + AddInverseSemigroup.idem u) + (w₁ + w₂) - u := by
            rw [WeakLeftBrace.add_idem_self]
        _ = u + (AddInverseSemigroup.idem u + w₁) + w₂ + -u := by
            simp only [AddInverseSemigroup.sub_eq_add_neg, add_assoc]
        _ = u + (w₁ + AddInverseSemigroup.idem u) + w₂ + -u := by rw [add_idem_comm' u w₁]
        _ = (u + w₁ - u) + (u + w₂ - u) := by
            rw [WeakLeftBrace.idem_eq_neg_add]
            simp only [AddInverseSemigroup.sub_eq_add_neg, add_assoc]
    exact heq ▸ hsub.1 hw₁ hw₂
  · intro w hw
    have heq : u + (-w) - u = -(u + w - u) := by
      simp only [AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.neg_add_rev,
        AddInverseSemigroup.neg_neg, add_assoc]
    exact heq ▸ hsub.2 hw

end DotClosure

/-! ### 7. Dot-Product Characterization of Ideals (`lemma-ideali` & `th:prop-divorante`) -/

section IdealCharacterizations

variable {S : Type*} [WeakLeftBrace S]

/-- Proposition `lemma-ideali`-1 (`arXiv.tex:867`): a full additive inverse subsemigroup $L$ of
$(S, +)$ is a left ideal of $S$ if and only if $S \cdot L \subseteq L$. -/
theorem lemma_ideali_1 (hD : IsDual S) {L : Set S}
    (hE : InverseSemigroup.idempotents S ⊆ L)
    (hSub : AddInverseSemigroup.IsAddInverseSubsemigroup L) :
    (∃ I : LeftIdeal S, (I : Set S) = L) ↔ dotClosure Set.univ L ⊆ L := by
  have hSub' := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp hSub
  refine ⟨?_, fun hdot ↦ ?_⟩
  · rintro ⟨I, rfl⟩
    exact (dotClosure_subset_iff hSub).mpr fun a _ x hx ↦
      braceDot_eq_lambdaFun_sub a x ▸ I.sub_mem (I.lambdaFun_mem a hx) hx
  · refine ⟨⟨L, hE, hSub'.1, hSub'.2, fun a x hx ↦ ?_⟩, rfl⟩
    rw [lambdaFun_eq_braceDot_add hD]
    exact hSub'.1 (hdot (braceDot_mem_dotClosure (Set.mem_univ a) hx)) hx

/-- Proposition `lemma-ideali`-2 (`arXiv.tex:868`): if $I$ is an ideal of a dual weak brace $S$,
then $S \cdot I \subseteq I$ and $I \cdot S \subseteq I$. -/
theorem lemma_ideali_2 (hD : IsDual S) (I : Ideal S) :
    dotClosure Set.univ (I : Set S) ⊆ I ∧ dotClosure (I : Set S) Set.univ ⊆ I := by
  have hSub : AddInverseSemigroup.IsAddInverseSubsemigroup (I : Set S) :=
    AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
      ⟨fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha⟩
  refine ⟨(lemma_ideali_1 hD I.idempotents_subset hSub).mp ⟨I.toLeftIdeal, rfl⟩,
    (dotClosure_subset_iff hSub).mpr fun x hx a _ ↦ ?_⟩
  have hmul : a * (star a * x * a) = x * a := by
    calc a * (star a * x * a)
      _ = ((a * star a) * x) * a := by simp only [mul_assoc]
      _ = x * (a * star a * a) := by
          rw [hD.toClifford _ (InverseSemigroup.mul_star_self_mem_idempotents a) x]
          simp only [mul_assoc]
      _ = x * a := by rw [InverseSemigroup.mul_star_mul_self]
  have heq : braceDot x a = -x + (a + lambdaFun a (star a * x * a) - a) := by
    rw [braceDot_apply, ← hmul, WeakLeftBrace.mul_eq_add_lambdaFun,
      AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg, add_assoc]
  exact heq ▸ I.add_mem (I.neg_mem hx)
    (AddInverseSemigroup.sub_eq_add_neg _ a ▸
      I.conj_add_mem a (I.lambdaFun_mem a (I.mul_conj_mem hx a)))

/-- Proposition `lemma-ideali`-3 (`arXiv.tex:869`): a normal additive subsemigroup $N$ of
$(S, +)$ is an ideal of $S$ if and only if $N \cdot S \subseteq N$ and $\lambda_a(N) \subseteq N$
for every $a \in S$. -/
theorem lemma_ideali_3 (hD : IsDual S) {N : Set S} (hN : AddInverseSemigroup.IsNormalSubset N) :
    (∃ I : Ideal S, (I : Set S) = N) ↔
      dotClosure N Set.univ ⊆ N ∧ ∀ a : S, ∀ ⦃x : S⦄, x ∈ N → lambdaFun a x ∈ N := by
  refine ⟨?_, fun ⟨hdot, hlam⟩ ↦ ?_⟩
  · rintro ⟨I, rfl⟩; exact ⟨(lemma_ideali_2 hD I).2, fun a _ hx ↦ I.lambdaFun_mem a hx⟩
  · have hE : InverseSemigroup.idempotents S ⊆ N := fun _ he ↦
      hN.1 (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)
    have hadd : ∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a + b ∈ N := fun _ _ ha hb ↦
      (AddInverseSemigroup.isNormalSubset_iff_multiplicative.mp hN).mul_mem ha hb
    have hneg : ∀ ⦃a : S⦄, a ∈ N → -a ∈ N := fun _ ha ↦ hN.2.1 ha
    have hconj : ∀ a : S, ∀ ⦃x : S⦄, x ∈ N → -a + x + a ∈ N :=
      (WeakLeftBrace.StrongLeftIdeal.isAddNormalSubset_iff_conj hN.1 hadd hneg).mp hN
    refine ⟨⟨⟨⟨N, hE, hadd, hneg, hlam⟩, hconj⟩, fun a x hx ↦ ?_⟩, rfl⟩
    let c : S := star a
    have hid : c * x * star c + AddInverseSemigroup.idem c = c * x * star c := by
      calc c * x * star c + AddInverseSemigroup.idem c
        _ = AddInverseSemigroup.idem c * (c * x * star c) := by
            rw [← add_idem_comm' c, WeakLeftBrace.idem_add_eq_mul (add_idem_mem_mul_idempotents' c)]
        _ = (c * star c * c) * (x * star c) := by
            rw [WeakLeftBrace.idem_eq_mul_star_self, InverseSemigroup.idem_def]
            simp only [mul_assoc]
        _ = c * x * star c := by rw [InverseSemigroup.mul_star_mul_self, mul_assoc]
    have hexp : star a * x * a = c + lambdaFun c (x + braceDot x (star c)) - c := by
      calc star a * x * a
        _ = c * (x * star c) + (c + -c) := by
            rw [show star a * x * a = c * x * star c by simp only [c, star_star], ← hid,
              mul_assoc, AddInverseSemigroup.idem_eq_add_neg]
        _ = c + (lambdaFun c (x + lambdaFun x (star c)) - lambdaFun c (star c)) - c := by
            rw [WeakLeftBrace.mul_eq_add_lambdaFun x (star c), WeakLeftBrace.mul_eq_add_lambdaFun c,
              WeakLeftBrace.lambdaFun_star_self]
            simp only [AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.neg_neg, add_assoc]
        _ = c + lambdaFun c (x + braceDot x (star c)) - c := by
            rw [← WeakLeftBrace.lambdaFun_sub, AddInverseSemigroup.sub_eq_add_neg (x + _),
              add_assoc x, ← AddInverseSemigroup.sub_eq_add_neg, ← braceDot_eq_lambdaFun_sub]
    rw [hexp]
    have hdot_mem : braceDot x (star c) ∈ N := hdot (braceDot_mem_dotClosure hx (Set.mem_univ _))
    have hres := hconj (-c) (hlam c (hadd hx hdot_mem))
    rwa [AddInverseSemigroup.neg_neg, ← AddInverseSemigroup.sub_eq_add_neg] at hres

/-- Corollary `th:prop-divorante` (`arXiv.tex:893-895`): a normal additive subsemigroup $N$ of
$(S, +)$ is an ideal of $S$ if and only if $S \cdot N \subseteq N$ and $N \cdot S \subseteq N$. -/
theorem th_prop_divorante (hD : IsDual S) {N : Set S} (hN : AddInverseSemigroup.IsNormalSubset N) :
    (∃ I : Ideal S, (I : Set S) = N) ↔ dotClosure Set.univ N ⊆ N ∧ dotClosure N Set.univ ⊆ N := by
  have hE : InverseSemigroup.idempotents S ⊆ N := fun _ he ↦
    hN.1 (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)
  have hSub : AddInverseSemigroup.IsAddInverseSubsemigroup N :=
    AddInverseSemigroup.isAddInverseSubsemigroup_iff.mpr
      ⟨fun _ _ ha hb ↦ (AddInverseSemigroup.isNormalSubset_iff_multiplicative.mp hN).mul_mem ha hb,
        fun _ ha ↦ hN.2.1 ha⟩
  refine ⟨fun ⟨I, hI⟩ ↦ hI ▸ lemma_ideali_2 hD I, fun ⟨hL, hR⟩ ↦ ?_⟩
  obtain ⟨L, rfl⟩ := (lemma_ideali_1 hD hE hSub).mpr hL
  exact (lemma_ideali_3 hD hN).mpr ⟨hR, fun a _ hx ↦ L.lambdaFun_mem a hx⟩

end IdealCharacterizations

/-! ### 8. Left Ideals Constructed from Ideals (`arXiv.tex:900-930`) -/

section LeftIdealsFromIdeals

variable {S : Type*} [WeakLeftBrace S]

/-- Proposition (`arXiv.tex:903-930`, part 1): for ideals $I, J$ of a dual weak brace $S$,
$I \cdot J$ is a left ideal of $S$. -/
def dotLeftIdeal (hD : IsDual S) (I J : Ideal S) : LeftIdeal S where
  carrier := dotClosure (I : Set S) (J : Set S)
  idempotents_subset' := idempotents_subset_dotClosure I.idempotents_subset J.idempotents_subset
  add_mem' := (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_dotClosure (I : Set S) (J : Set S))).1
  neg_mem' := (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_dotClosure (I : Set S) (J : Set S))).2
  lambda_mem' s _ hv := by
    have hsub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
      (isAddInverseSubsemigroup_dotClosure (I : Set S) (J : Set S))
    refine dotClosure_induction (X := (I : Set S)) (Y := (J : Set S))
      (p := fun w ↦ lambdaFun s w ∈ dotClosure (I : Set S) (J : Set S)) ?_ ?_ ?_ hv
    · intro x hx h hh
      have hidem_sx : (s * x * star s) * s = s * x := by
        calc (s * x * star s) * s
          _ = s * ((star s * s) * x) := by
              rw [mul_assoc s x (star s), mul_assoc s (x * star s) s,
                mul_assoc x (star s) s,
                hD.toClifford _ (InverseSemigroup.star_mul_self_mem_idempotents s)]
          _ = s * x := by simp only [← mul_assoc, InverseSemigroup.mul_star_mul_self]
      have hlam : lambdaFun (s * x * star s) (lambdaFun s h) = lambdaFun (s * x) h := by
        rw [← WeakLeftBrace.lambdaFun_mul, hidem_sx]
      have heq : braceDot s (braceDot x h) =
          braceDot (s * x * star s) (lambdaFun s h) - braceDot x h := by
        rw [braceDot_eq_lambdaFun_sub, braceDot_eq_lambdaFun_sub, WeakLeftBrace.lambdaFun_sub,
          ← WeakLeftBrace.lambdaFun_mul, ← hlam, braceDot_eq_lambdaFun_sub,
          AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg,
          AddInverseSemigroup.sub_eq_add_neg, add_assoc]
      have hdot_mem : braceDot s (braceDot x h) ∈ dotClosure (I : Set S) (J : Set S) := by
        rw [heq, AddInverseSemigroup.sub_eq_add_neg]
        exact hsub.1 (braceDot_mem_dotClosure (I.conj_mul_mem s hx) (J.lambdaFun_mem s hh))
          (hsub.2 (braceDot_mem_dotClosure hx hh))
      rw [lambdaFun_eq_braceDot_add hD]
      exact hsub.1 hdot_mem (braceDot_mem_dotClosure hx hh)
    · intro _ _ hu hw; rw [WeakLeftBrace.lambdaFun_add]; exact hsub.1 hu hw
    · intro _ hu; rw [WeakLeftBrace.lambdaFun_neg]; exact hsub.2 hu

@[simp, grind =] theorem coe_dotLeftIdeal (hD : IsDual S) (I J : Ideal S) :
    (dotLeftIdeal hD I J : Set S) = dotClosure (I : Set S) (J : Set S) := by rfl

@[simp, grind =] theorem mem_dotLeftIdeal_iff (hD : IsDual S) (I J : Ideal S) {x : S} :
    x ∈ dotLeftIdeal hD I J ↔ x ∈ dotClosure (I : Set S) (J : Set S) := by rfl

private lemma dotClosure_swap_sum_mem (hD : IsDual S) (I J : Ideal S)
    {v u : S} (hv : v ∈ dotClosure (J : Set S) (I : Set S))
    (hu : u ∈ dotClosure (I : Set S) (J : Set S)) :
    v + u ∈ dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S) := by
  have hvJ : v ∈ J :=
    (lemma_ideali_2 hD J).2 (dotClosure_mono Set.Subset.rfl (Set.subset_univ _) hv)
  have hconj := dotClosure_add_normal hD I J hvJ hu
  have heq : (v + u - v) + v = v + u := by
    rw [AddInverseSemigroup.sub_eq_add_neg, add_assoc, add_assoc v u,
      ← WeakLeftBrace.idem_eq_neg_add, ← add_idem_comm' v u, ← add_assoc,
      WeakLeftBrace.add_idem_self]
  exact Set.mem_add.mpr ⟨v + u - v, hconj, v, hv, heq⟩

/-- Commutativity of sums of dot closures of two ideals:
$J \cdot I + I \cdot J = I \cdot J + J \cdot I$. -/
theorem dotClosure_sum_comm (hD : IsDual S) (I J : Ideal S) :
    dotClosure (J : Set S) (I : Set S) + dotClosure (I : Set S) (J : Set S) =
      dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S) :=
  Set.Subset.antisymm
    (fun _ hx ↦ let ⟨_, hv, _, hu, h⟩ := Set.mem_add.mp hx
      h ▸ dotClosure_swap_sum_mem hD I J hv hu)
    (fun _ hx ↦ let ⟨_, hu, _, hv, h⟩ := Set.mem_add.mp hx
      h ▸ dotClosure_swap_sum_mem hD J I hu hv)

/-- Proposition (`arXiv.tex:903-930`, part 2): for ideals $I, J$ of a dual weak brace $S$,
$I \cdot J + J \cdot I$ is a left ideal of $S$. -/
def dotSumLeftIdeal (hD : IsDual S) (I J : Ideal S) : LeftIdeal S where
  carrier := dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S)
  idempotents_subset' e he :=
    Set.mem_add.mpr ⟨e, (dotLeftIdeal hD I J).idempotent_mem he, e,
      (dotLeftIdeal hD J I).idempotent_mem he, mem_add_idem' he⟩
  add_mem' {_ _} hx hy := by
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨u', hu', v', hv', hvu⟩ := Set.mem_add.mp (dotClosure_swap_sum_mem hD I J hv₁ hu₂)
    exact Set.mem_add.mpr ⟨u₁ + u', (dotLeftIdeal hD I J).add_mem hu₁ hu',
      v' + v₂, (dotLeftIdeal hD J I).add_mem hv' hv₂,
      by simp only [add_assoc]; rw [← add_assoc u', hvu]; simp only [add_assoc]⟩
  neg_mem' {_} hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    rw [AddInverseSemigroup.neg_add_rev, ← dotClosure_sum_comm hD I J]
    exact Set.mem_add.mpr ⟨-v, (dotLeftIdeal hD J I).neg_mem hv,
      -u, (dotLeftIdeal hD I J).neg_mem hu, rfl⟩
  lambda_mem' a {_} hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
    exact WeakLeftBrace.lambdaFun_add a u v ▸
      Set.mem_add.mpr ⟨lambdaFun a u, (dotLeftIdeal hD I J).lambdaFun_mem a hu,
        lambdaFun a v, (dotLeftIdeal hD J I).lambdaFun_mem a hv, rfl⟩

@[simp, grind =] theorem coe_dotSumLeftIdeal (hD : IsDual S) (I J : Ideal S) :
    (dotSumLeftIdeal hD I J : Set S) =
      dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S) := by rfl

@[simp, grind =] theorem mem_dotSumLeftIdeal_iff (hD : IsDual S) (I J : Ideal S) {x : S} :
    x ∈ dotSumLeftIdeal hD I J ↔
      x ∈ dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S) := by rfl

/-- Proposition (`arXiv.tex:903-930`, part 3): for ideals $I, J$ of a weak brace $S$,
$[I, J]_+$ is a left ideal of $S$. -/
def addCommLeftIdeal (I J : Ideal S) : LeftIdeal S where
  carrier := AddInverseSemigroup.addCommClosure (I : Set S) (J : Set S)
  idempotents_subset' e he := by
    have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
    have heq : AddInverseSemigroup.addComm e e = e := by
      rw [AddInverseSemigroup.addComm_def, AddInverseSemigroup.sub_eq_add_neg,
        AddInverseSemigroup.neg_eq_self_of_mem_idempotents hea,
        AddInverseSemigroup.mem_idempotents_iff.mp hea,
        AddInverseSemigroup.mem_idempotents_iff.mp hea,
        AddInverseSemigroup.mem_idempotents_iff.mp hea]
    rw [AddInverseSemigroup.addCommClosure_def]
    exact heq ▸ subset_addClosure' ⟨e, I.idempotent_mem he, e, J.idempotent_mem he, rfl⟩
  add_mem' {_ _} ha hb := by
    rw [AddInverseSemigroup.addCommClosure_def] at ha hb ⊢
    exact (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
      (AddInverseSemigroup.isAddInverseSubsemigroup_addClosure _)).1 ha hb
  neg_mem' {_} ha := by
    rw [AddInverseSemigroup.addCommClosure_def] at ha ⊢
    exact (AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
      (AddInverseSemigroup.isAddInverseSubsemigroup_addClosure _)).2 ha
  lambda_mem' a _ hx := by
    have hsub := AddInverseSemigroup.isAddInverseSubsemigroup_iff.mp
      (AddInverseSemigroup.isAddInverseSubsemigroup_addClosure
        {z : S | ∃ u ∈ (I : Set S), ∃ v ∈ (J : Set S), AddInverseSemigroup.addComm u v = z})
    rw [AddInverseSemigroup.addCommClosure_def] at hx ⊢
    refine addClosure_induction' (p := fun w ↦
      lambdaFun a w ∈ AddInverseSemigroup.addClosure
        {z : S | ∃ u ∈ (I : Set S), ∃ v ∈ (J : Set S), AddInverseSemigroup.addComm u v = z})
      ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [← WeakLeftBrace.lambdaAddHom_apply, AddInverseSemigroup.map_addComm,
        WeakLeftBrace.lambdaAddHom_apply, WeakLeftBrace.lambdaAddHom_apply]
      exact subset_addClosure'
        ⟨lambdaFun a u, I.lambdaFun_mem a hu, lambdaFun a v, J.lambdaFun_mem a hv, rfl⟩
    · intro _ _ hu hw; rw [WeakLeftBrace.lambdaFun_add]; exact hsub.1 hu hw
    · intro _ hu; rw [WeakLeftBrace.lambdaFun_neg]; exact hsub.2 hu

@[simp, grind =] theorem coe_addCommLeftIdeal (I J : Ideal S) :
    (addCommLeftIdeal I J : Set S) =
      AddInverseSemigroup.addCommClosure (I : Set S) (J : Set S) := by rfl

@[simp, grind =] theorem mem_addCommLeftIdeal_iff (I J : Ideal S) {x : S} :
    x ∈ addCommLeftIdeal I J ↔
      x ∈ AddInverseSemigroup.addCommClosure (I : Set S) (J : Set S) := by rfl

/-- Bundled statement of the Proposition (`arXiv.tex:903-930`): for ideals $I, J$ of a dual weak
brace $S$, the sets $I \cdot J$, $I \cdot J + J \cdot I$, and $[I, J]_+$ are left ideals of $S$.
-/
theorem prop_leftIdeals_of_ideals (hD : IsDual S) (I J : Ideal S) :
    IsLeftIdeal (dotClosure (I : Set S) (J : Set S)) ∧
      IsLeftIdeal (dotClosure (I : Set S) (J : Set S) + dotClosure (J : Set S) (I : Set S)) ∧
      IsLeftIdeal (AddInverseSemigroup.addCommClosure (I : Set S) (J : Set S)) :=
  ⟨LeftIdeal.isLeftIdeal_coe (dotLeftIdeal hD I J),
    LeftIdeal.isLeftIdeal_coe (dotSumLeftIdeal hD I J),
    LeftIdeal.isLeftIdeal_coe (addCommLeftIdeal I J)⟩

end LeftIdealsFromIdeals

end Papers.arxiv_2307_03540
