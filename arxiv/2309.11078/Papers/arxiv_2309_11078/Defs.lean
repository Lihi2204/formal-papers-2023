module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulderico Dardano, Bruno Dinis, Giuseppina
   Terzo, "Assemblies as Semigroups", arXiv:2309.11078, https://arxiv.org/abs/2309.11078.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Foundations of Assemblies as Semigroups

Core definitions and structural characterizations for *Assemblies as Semigroups*
(`arXiv:2309.11078`v1, Ulderico Dardano, Bruno Dinis, Giuseppina Terzo):

- Axiom conditions $(A_1)$, $(A_2)$, $(A_3)$, the assembly class `IsAssembly`, canonical local
  identities `Assembly.e` ($x^0$) and local inverses `Assembly.s` ($x^{-1}$), uniqueness laws,
  and the magnitude/idempotent set `idempotents`.
- Strong assemblies `Assembly.IsStrongAssembly` and the repaired total-order characterization when
  idempotents commute.
- Equivalence of $(A_1) \land (A_2)$ with `Semigroup.IsUnionOfGroups` and disjoint Clifford
  components `Assembly.cliffordComponent` (repairing `(A₁')`/`(A₂')`), plus formulas `(F)` with the
  exact scope of `(xy)⁻¹ = y⁻¹x⁻¹`.
- Bands of groups (`IsBandOfGroups`), orthodox bands of groups (`IsOrthodoxBandOfGroups`),
  semilattices of groups (`IsSemilatticeOfGroups`), and the characterizations relating them to
  assemblies and Clifford semigroups.

## Source correspondence

- Section 1 (strong assembly remark): `Assembly.IsStrongAssembly`,
  `Assembly.isStrongAssembly_iff_totalOrder_of_comm`.
- Definition `\label{defassembley}`: `HasAssemblyA1`, `HasAssemblyA2`, `HasAssemblyA3`,
  `IsAssembly`, `Assembly.e`, `Assembly.s`, `Assembly.e_unique`, `Assembly.s_unique`.
- Lemma `\label{lemma1}`: `a1Id_mul_a1Id`, `a1Id_eq_self_of_idem`,
  `range_a1Id_eq_idempotents`, `hasAssemblyA1_iff_unique_absorbing`.
- Lemma `\label{A3}`: `HasAssemblyA2.of_a2Prime`, `hasAssemblyA2_iff_unique_in_component`.
- Proposition `\label{preAssembly}` & formulas `(F)`: `hasAssemblyA1_and_a2_iff_isUnionOfGroups`,
  `hasAssemblyA1_and_a2_iff_cliffordComponents`, `Assembly.mul_s`, `Assembly.s_mul`,
  `Assembly.s_s`, `Assembly.s_mul_of_e_eq`, `Assembly.s_mul_of_idem_central`.
- Theorem `\label{cliffordlike}`: `isAssembly_of_isUnionOfGroups_of_idem_comm`.
- Definition `\label{band}`: `IsBandOfGroups`, `IsOrthodoxBandOfGroups`, `IsSemilatticeOfGroups`.
- Theorem `\label{assemb}`: `IsAssembly.isBandOfGroups`,
  `isAssembly_iff_isOrthodoxBandOfGroups`.
- Corollary `\label{assemb+}`: `semilatticeOfGroups_tfae`.

## Formalization notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for compiling
counterexamples to the unamended statements of the Section 1 strong-assembly order remark, Lemma
`\label{lemma1}` (`(A₁) ↔ (A₁')`), Lemma `\label{A3}` (`(A₂) ↔ (A₂')`), Proposition
`\label{preAssembly}`(1), formula `(xy)⁻¹ = y⁻¹x⁻¹` in `(F)`, and Theorem `\label{assemb}`.
-/

@[expose] public section

namespace Papers.arxiv_2309_11078

open Semigroup

section Axioms

variable (S : Type*) [Semigroup S]

/-- Condition $(A_1)$: every $x \in S$ admits a two-sided local identity $e \in S$ that absorbs
every two-sided local identity $f \in S$ of $x$ via $ef = e = fe$. -/
def HasAssemblyA1 : Prop :=
  ∀ x : S, ∃ e : S,
    x * e = x ∧ e * x = x ∧ ∀ f : S, x * f = x → f * x = x → e * f = e ∧ f * e = e

/-- Uniquely stated variant $(A_1')$: every $x \in S$ admits a unique idempotent two-sided local
identity. (Note: inequivalent to `HasAssemblyA1` in general; see
`README.md#formalization-notes`.) -/
def HasAssemblyA1Prime : Prop :=
  ∀ x : S, ∃! e : S, (x * e = x ∧ e * x = x) ∧ e * e = e

/-- Set of idempotent elements $E(S) = \{e \in S \mid e^2 = e\}$ of a semigroup $S$. -/
def idempotents : Set S :=
  {e : S | e * e = e}

lemma idempotents_def : idempotents S = {e : S | e * e = e} := rfl

@[simp, grind =]
theorem mem_idempotents_iff {e : S} :
    e ∈ idempotents S ↔ e * e = e :=
  Iff.rfl

end Axioms

section A1API

variable {S : Type*} [Semigroup S]

/-- Uniqueness of the element $e$ witnessing `HasAssemblyA1` for $x$. -/
theorem hasAssemblyA1_unique {x e e' : S}
    (he : x * e = x ∧ e * x = x ∧ ∀ f : S, x * f = x → f * x = x → e * f = e ∧ f * e = e)
    (he' : x * e' = x ∧ e' * x = x ∧ ∀ f : S, x * f = x → f * x = x → e' * f = e' ∧ f * e' = e') :
    e' = e := by
  have h1 : e' * e = e' := (he'.2.2 e he.1 he.2.1).1
  have h2 : e' * e = e := (he.2.2 e' he'.1 he'.2.1).2
  exact h1.symm.trans h2

/-- Under `HasAssemblyA1 S`, the canonical absorbing local identity `e(x)` of $x \in S$. -/
noncomputable def a1Id (h : HasAssemblyA1 S) (x : S) : S :=
  Classical.choose (h x)

lemma a1Id_def (h : HasAssemblyA1 S) (x : S) :
    a1Id h x = Classical.choose (h x) := rfl

/-- Right local identity law $x \cdot e(x) = x$ under `HasAssemblyA1`. -/
@[simp, grind =]
theorem mul_a1Id (h : HasAssemblyA1 S) (x : S) : x * a1Id h x = x :=
  (Classical.choose_spec (h x)).1

/-- Left local identity law $e(x) \cdot x = x$ under `HasAssemblyA1`. -/
@[simp, grind =]
theorem a1Id_mul (h : HasAssemblyA1 S) (x : S) : a1Id h x * x = x :=
  (Classical.choose_spec (h x)).2.1

/-- Absorption law for any two-sided local identity $f$ of $x$ under `HasAssemblyA1`. -/
theorem a1Id_absorb (h : HasAssemblyA1 S) {x f : S} (hxf : x * f = x) (hfx : f * x = x) :
    a1Id h x * f = a1Id h x ∧ f * a1Id h x = a1Id h x :=
  (Classical.choose_spec (h x)).2.2 f hxf hfx

/-- Uniqueness characterization of `a1Id h x`. -/
theorem a1Id_unique (h : HasAssemblyA1 S) {x e : S} (hxe : x * e = x) (hex : e * x = x)
    (hab : ∀ f : S, x * f = x → f * x = x → e * f = e ∧ f * e = e) :
    e = a1Id h x :=
  hasAssemblyA1_unique (Classical.choose_spec (h x)) ⟨hxe, hex, hab⟩

/-- Every local identity `a1Id h x` is idempotent. -/
@[simp, grind =]
theorem a1Id_mul_a1Id (h : HasAssemblyA1 S) (x : S) : a1Id h x * a1Id h x = a1Id h x :=
  (a1Id_absorb h (mul_a1Id h x) (a1Id_mul h x)).1

/-- Every idempotent $e \in E(S)$ satisfies `a1Id h e = e`. -/
theorem a1Id_eq_self_of_idem (h : HasAssemblyA1 S) {e : S} (he : e * e = e) :
    a1Id h e = e := by
  have h1 : a1Id h e * e = a1Id h e := (a1Id_absorb h he he).1
  exact h1.symm.trans (a1Id_mul h e)

/-- Repaired characterization of `(A₁)`: `HasAssemblyA1 S` holds if and only if every $x \in S$
has a unique idempotent two-sided local identity that absorbs all two-sided local identities of
$x$. -/
theorem hasAssemblyA1_iff_unique_absorbing :
    HasAssemblyA1 S ↔
      ∀ x : S, ∃! e : S, (x * e = x ∧ e * x = x ∧ e * e = e) ∧
        ∀ f : S, x * f = x → f * x = x → e * f = e ∧ f * e = e := by
  constructor
  · intro h x
    refine ⟨a1Id h x, ⟨⟨mul_a1Id h x, a1Id_mul h x, a1Id_mul_a1Id h x⟩, fun _ ↦ a1Id_absorb h⟩,
      fun e' ⟨⟨hxe, hex, _⟩, hab⟩ ↦ a1Id_unique h hxe hex hab⟩
  · intro h x
    obtain ⟨e, ⟨⟨hxe, hex, _⟩, hab⟩, _⟩ := h x
    exact ⟨e, hxe, hex, hab⟩

/-- Under `HasAssemblyA1 S`, the image of `a1Id h` coincides with the set of idempotents
$E(S)$. -/
theorem range_a1Id_eq_idempotents (h : HasAssemblyA1 S) :
    Set.range (a1Id h) = idempotents S := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact a1Id_mul_a1Id h x
  · intro he
    exact ⟨e, a1Id_eq_self_of_idem h he⟩

/-- Condition $(A_2)$ assuming `HasAssemblyA1`: every $x \in S$ admits $s \in S$ with
$xs = sx = e(x)$ and $e(s) = e(x)$. -/
def HasAssemblyA2 (h : HasAssemblyA1 S) : Prop :=
  ∀ x : S, ∃ s : S, x * s = a1Id h x ∧ s * x = a1Id h x ∧ a1Id h s = a1Id h x

/-- Variant $(A_2')$ assuming `HasAssemblyA1`: every $x \in S$ admits a unique $s \in S$ with
$xs = sx = e(x)$. (Note: strictly stronger than `HasAssemblyA2` in general; see
`README.md#formalization-notes`.) -/
def HasAssemblyA2Prime (h : HasAssemblyA1 S) : Prop :=
  ∀ x : S, ∃! s : S, x * s = a1Id h x ∧ s * x = a1Id h x

/-- Uniqueness of the local inverse witnessing `HasAssemblyA2`. -/
theorem hasAssemblyA2_unique (h1 : HasAssemblyA1 S) {x s s' : S}
    (hs : x * s = a1Id h1 x ∧ s * x = a1Id h1 x ∧ a1Id h1 s = a1Id h1 x)
    (hs' : x * s' = a1Id h1 x ∧ s' * x = a1Id h1 x ∧ a1Id h1 s' = a1Id h1 x) :
    s' = s := by
  calc
    s' = s' * a1Id h1 s' := (mul_a1Id h1 s').symm
    _ = s' * a1Id h1 x := by rw [hs'.2.2]
    _ = s' * (x * s) := by rw [← hs.1]
    _ = (s' * x) * s := (mul_assoc s' x s).symm
    _ = a1Id h1 x * s := by rw [hs'.2.1]
    _ = a1Id h1 s * s := by rw [← hs.2.2]
    _ = s := a1Id_mul h1 s

/-- Under `HasAssemblyA1`, `HasAssemblyA2` is equivalent to every element having a unique inverse
in its own local-identity fiber (`xs = sx = e(x)` and `e(s) = e(x)`). -/
theorem hasAssemblyA2_iff_unique_in_component (h1 : HasAssemblyA1 S) :
    HasAssemblyA2 h1 ↔
      ∀ x : S, ∃! s : S, x * s = a1Id h1 x ∧ s * x = a1Id h1 x ∧ a1Id h1 s = a1Id h1 x := by
  constructor
  · intro h2 x
    obtain ⟨s, hs⟩ := h2 x
    exact ⟨s, hs, fun s' hs' ↦ hasAssemblyA2_unique h1 hs hs'⟩
  · intro h2 x
    obtain ⟨s, hs, _⟩ := h2 x
    exact ⟨s, hs⟩

/-- Under `HasAssemblyA1`, `(A₂')` implies `(A₂)` (the valid direction of Lemma `A3`). -/
theorem HasAssemblyA2.of_a2Prime (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2Prime h1) :
    HasAssemblyA2 h1 := by
  intro x
  obtain ⟨s, ⟨hxs, hsx⟩, huniq⟩ := h2 x
  have hes_eq : a1Id h1 x * s = s ∧ s * a1Id h1 x = s := by
    have hL : x * (a1Id h1 x * s) = a1Id h1 x := by
      rw [← mul_assoc, mul_a1Id h1 x, hxs]
    have hL' : (a1Id h1 x * s) * x = a1Id h1 x := by
      rw [mul_assoc, hsx, a1Id_mul_a1Id h1 x]
    have hR : x * (s * a1Id h1 x) = a1Id h1 x := by
      rw [← mul_assoc, hxs, a1Id_mul_a1Id h1 x]
    have hR' : (s * a1Id h1 x) * x = a1Id h1 x := by
      rw [mul_assoc, a1Id_mul h1 x, hsx]
    exact ⟨huniq (a1Id h1 x * s) ⟨hL, hL'⟩, huniq (s * a1Id h1 x) ⟨hR, hR'⟩⟩
  have hes : a1Id h1 s = a1Id h1 x := by
    refine (a1Id_unique h1 hes_eq.2 hes_eq.1 fun f hsf hfs ↦ ?_).symm
    exact ⟨by rw [← hxs, mul_assoc, hsf], by rw [← hsx, ← mul_assoc, hfs]⟩
  exact ⟨s, hxs, hsx, hes⟩

/-- Under `HasAssemblyA1` and `HasAssemblyA2`, the canonical local inverse `a2Inv h1 h2 x`. -/
noncomputable def a2Inv (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2 h1) (x : S) : S :=
  Classical.choose (h2 x)

@[simp, grind =]
theorem mul_a2Inv (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2 h1) (x : S) :
    x * a2Inv h1 h2 x = a1Id h1 x :=
  (Classical.choose_spec (h2 x)).1

@[simp, grind =]
theorem a2Inv_mul (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2 h1) (x : S) :
    a2Inv h1 h2 x * x = a1Id h1 x :=
  (Classical.choose_spec (h2 x)).2.1

@[simp, grind =]
theorem a1Id_a2Inv (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2 h1) (x : S) :
    a1Id h1 (a2Inv h1 h2 x) = a1Id h1 x :=
  (Classical.choose_spec (h2 x)).2.2

/-- Condition $(A_3)$: the local-identity map `a1Id h1` is multiplicative:
$e(xy) = e(x)e(y)$ for all $x, y \in S$. -/
def HasAssemblyA3 (h1 : HasAssemblyA1 S) : Prop :=
  ∀ x y : S, a1Id h1 (x * y) = a1Id h1 x * a1Id h1 y

end A1API

section AssemblyClass

/-- An **assembly** is a nonempty semigroup $(S, \cdot)$ satisfying $(A_1)$, $(A_2)$, and $(A_3)$.
Equivalently, it is an orthodox band of groups. -/
class IsAssembly (S : Type*) [Semigroup S] : Prop where
  /-- The underlying semigroup is nonempty. -/
  nonempty' : Nonempty S
  /-- Axiom $(A_1)$: every element admits an absorbing two-sided local identity. -/
  a1' : HasAssemblyA1 S
  /-- Axiom $(A_2)$: every element admits a two-sided local inverse in the same fiber. -/
  a2' : HasAssemblyA2 a1'
  /-- Axiom $(A_3)$: the local-identity map is a semigroup homomorphism. -/
  a3' : HasAssemblyA3 a1'

namespace Assembly

/-- Every assembly is nonempty. -/
theorem nonempty (S : Type*) [Semigroup S] [IsAssembly S] : Nonempty S :=
  IsAssembly.nonempty'

section Basic

variable {S : Type*} [Semigroup S] [IsAssembly S]

/-- The unique absorbing two-sided local identity $e(x) = x^0$ of $x$ in an assembly. -/
noncomputable def e (x : S) : S :=
  a1Id IsAssembly.a1' x

lemma e_def (x : S) : e x = a1Id IsAssembly.a1' x := rfl

/-- The unique two-sided local inverse $s(x) = x^{-1}$ of $x$ in an assembly. -/
noncomputable def s (x : S) : S :=
  a2Inv IsAssembly.a1' IsAssembly.a2' x

lemma s_def (x : S) : s x = a2Inv IsAssembly.a1' IsAssembly.a2' x := rfl

/-- Right local identity law $x \cdot e(x) = x$. -/
@[simp, grind =]
theorem mul_e (x : S) : x * e x = x :=
  mul_a1Id IsAssembly.a1' x

/-- Left local identity law $e(x) \cdot x = x$. -/
@[simp, grind =]
theorem e_mul (x : S) : e x * x = x :=
  a1Id_mul IsAssembly.a1' x

/-- Absorption law for any two-sided local identity $f$ of $x$. -/
theorem e_absorb {x f : S} (hxf : x * f = x) (hfx : f * x = x) :
    e x * f = e x ∧ f * e x = e x :=
  a1Id_absorb IsAssembly.a1' hxf hfx

/-- Uniqueness of the absorbing two-sided local identity `e x`. -/
theorem e_unique {x f : S} (hxf : x * f = x) (hfx : f * x = x)
    (hab : ∀ g : S, x * g = x → g * x = x → f * g = f ∧ g * f = f) :
    f = e x :=
  a1Id_unique IsAssembly.a1' hxf hfx hab

/-- Every local identity is idempotent: $e(x)^2 = e(x)$. -/
@[simp, grind =]
theorem e_mul_e (x : S) : e x * e x = e x :=
  a1Id_mul_a1Id IsAssembly.a1' x

/-- Applying `e` is idempotent: $e(e(x)) = e(x)$. -/
@[simp, grind =]
theorem e_e (x : S) : e (e x) = e x :=
  a1Id_eq_self_of_idem IsAssembly.a1' (e_mul_e x)

/-- Every idempotent $f \in E(S)$ satisfies $e(f) = f$. -/
theorem e_eq_self_of_idem {f : S} (hf : f * f = f) : e f = f :=
  a1Id_eq_self_of_idem IsAssembly.a1' hf

/-- Right local inverse law $x \cdot s(x) = e(x)$. -/
@[simp, grind =]
theorem mul_s (x : S) : x * s x = e x :=
  mul_a2Inv IsAssembly.a1' IsAssembly.a2' x

/-- Left local inverse law $s(x) \cdot x = e(x)$. -/
@[simp, grind =]
theorem s_mul (x : S) : s x * x = e x :=
  a2Inv_mul IsAssembly.a1' IsAssembly.a2' x

/-- An element and its local inverse share the same local identity: $e(s(x)) = e(x)$. -/
@[simp, grind =]
theorem e_s (x : S) : e (s x) = e x :=
  a1Id_a2Inv IsAssembly.a1' IsAssembly.a2' x

/-- Uniqueness of the local inverse `s x`. -/
theorem s_unique {x y : S} (hxy : x * y = e x) (hyx : y * x = e x) (hey : e y = e x) :
    y = s x :=
  hasAssemblyA2_unique IsAssembly.a1' ⟨mul_s x, s_mul x, e_s x⟩ ⟨hxy, hyx, hey⟩

/-- The local inverse of $e(x)$ is $e(x)$ itself. -/
@[simp, grind =]
theorem s_e (x : S) : s (e x) = e x :=
  (s_unique (by simp) (by simp) (by simp)).symm

/-- Local inversion is an involution: $s(s(x)) = x$. -/
@[simp, grind =]
theorem s_s (x : S) : s (s x) = x :=
  (s_unique (by simp) (by simp) (by simp)).symm

/-- Multiplicativity of `e` (Axiom $(A_3)$): $e(xy) = e(x)e(y)$. -/
@[simp, grind =]
theorem e_mul_eq (x y : S) : e (x * y) = e x * e y :=
  IsAssembly.a3' x y

/-- In an assembly, the image of `e` coincides with `idempotents S`. -/
theorem range_e_eq_idempotents : Set.range (e (S := S)) = idempotents S :=
  range_a1Id_eq_idempotents IsAssembly.a1'

/-- An element $x$ is idempotent if and only if $e(x) = x$. -/
@[simp]
theorem e_eq_self_iff {x : S} : e x = x ↔ x * x = x :=
  ⟨fun h ↦ h ▸ e_mul_e x, e_eq_self_of_idem⟩

/-- In an assembly, the set of idempotents is closed under multiplication. -/
theorem mul_mem_idempotents {a b : S} (ha : a ∈ idempotents S) (hb : b ∈ idempotents S) :
    a * b ∈ idempotents S := by
  rw [mem_idempotents_iff] at ha hb ⊢
  rw [← e_eq_self_of_idem ha, ← e_eq_self_of_idem hb, ← e_mul_eq, e_mul_e]

/-- Same-fiber antiautomorphism law: if $e(x) = e(y)$, then $s(xy) = s(y) s(x)$. -/
theorem s_mul_of_e_eq {x y : S} (hxy : e x = e y) : s (x * y) = s y * s x := by
  have hexy : e (x * y) = e x := by rw [e_mul_eq, hxy, e_mul_e]
  refine (s_unique ?_ ?_ ?_).symm
  · calc
      (x * y) * (s y * s x) = x * (y * s y) * s x := by simp only [mul_assoc]
      _ = x * e x * s x := by rw [mul_s, hxy]
      _ = e (x * y) := by rw [mul_e, mul_s, hexy]
  · calc
      (s y * s x) * (x * y) = s y * (s x * x) * y := by simp only [mul_assoc]
      _ = s y * e y * y := by rw [s_mul, hxy]
      _ = e (x * y) := by rw [← e_s y, mul_e, s_mul, ← hxy, hexy]
  · rw [e_mul_eq, e_s, e_s, ← hxy, e_mul_e, hexy]

/-- When idempotents are central in an assembly, $s(xy) = s(y) s(x)$ holds globally. -/
theorem s_mul_of_idem_central (hc : ∀ f ∈ idempotents S, ∀ x : S, f * x = x * f)
    (x y : S) : s (x * y) = s y * s x := by
  have h1 : e y * s x = s x * e y := hc (e y) (e_mul_e y) (s x)
  have h2 : e x * y = y * e x := hc (e x) (e_mul_e x) y
  refine (s_unique ?_ ?_ ?_).symm
  · calc
      (x * y) * (s y * s x) = x * (e y * s x) := by
        rw [mul_assoc, ← mul_assoc y (s y) (s x), mul_s]
      _ = x * (s x * e y) := by rw [h1]
      _ = e (x * y) := by rw [← mul_assoc, mul_s, e_mul_eq]
  · calc
      (s y * s x) * (x * y) = s y * (e x * y) := by rw [mul_assoc, ← mul_assoc (s x), s_mul]
      _ = s y * (y * e x) := by rw [h2]
      _ = e (x * y) := by rw [← mul_assoc, s_mul, hc (e y) (e_mul_e y) (e x), e_mul_eq]
  · rw [e_mul_eq, e_s, e_s, hc (e y) (e_mul_e y) (e x), e_mul_eq]

/-- The **Clifford component** $S_f = \{a \in S \mid e(a) = f\}$ at $f \in S$. -/
def cliffordComponent (f : S) : Set S :=
  {a : S | e a = f}

lemma cliffordComponent_def (f : S) : cliffordComponent f = {a : S | e a = f} := rfl

@[simp, grind =]
theorem mem_cliffordComponent_iff {f a : S} :
    a ∈ cliffordComponent f ↔ e a = f := Iff.rfl

/-- Every Clifford component at an idempotent $f \in E(S)$ is a subgroup set of $S$. -/
theorem isSubgroupSet_cliffordComponent {f : S} (hf : f ∈ idempotents S) :
    IsSubgroupSet (cliffordComponent f) := by
  refine ⟨f, e_eq_self_of_idem hf, hf, fun g hg ↦ ?_, fun x hx y hy ↦ ?_, fun g hg ↦ ?_⟩
  · rw [mem_cliffordComponent_iff] at hg
    exact ⟨hg ▸ e_mul g, hg ▸ mul_e g⟩
  · rw [mem_cliffordComponent_iff] at hx hy ⊢
    rw [e_mul_eq, hx, hy, hf]
  · refine ⟨s g, ?_, ?_, ?_⟩
    · rw [mem_cliffordComponent_iff] at hg ⊢
      rw [e_s, hg]
    · rw [mul_s, mem_cliffordComponent_iff.mp hg]
    · rw [s_mul, mem_cliffordComponent_iff.mp hg]

end Basic

/-- The local-identity map `e : S →ₙ* S` as a semigroup homomorphism (by $(A_3)$). -/
noncomputable def eHom (S : Type*) [Semigroup S] [IsAssembly S] : S →ₙ* S where
  toFun := e
  map_mul' := e_mul_eq

@[simp, grind =]
theorem eHom_apply {S : Type*} [Semigroup S] [IsAssembly S] (x : S) : eHom S x = e x := rfl

section StrongAssembly

/-- A **strong assembly** is an assembly satisfying $e(xy) = e(x)$ or $e(xy) = e(y)$ for all
$x, y \in S$. -/
def IsStrongAssembly (S : Type*) [Semigroup S] [IsAssembly S] : Prop :=
  ∀ x y : S, Assembly.e (x * y) = Assembly.e x ∨ Assembly.e (x * y) = Assembly.e y

lemma isStrongAssembly_def (S : Type*) [Semigroup S] [IsAssembly S] :
    IsStrongAssembly S = ∀ x y : S, Assembly.e (x * y) = Assembly.e x ∨
      Assembly.e (x * y) = Assembly.e y := rfl

@[simp, grind =]
theorem isStrongAssembly_iff {S : Type*} [Semigroup S] [IsAssembly S] :
    IsStrongAssembly S ↔
      ∀ x y : S, Assembly.e (x * y) = Assembly.e x ∨ Assembly.e (x * y) = Assembly.e y :=
  Iff.rfl

/-- Repaired strong-assembly characterization: when the idempotents of an assembly $S$ commute,
$S$ is strong if and only if $E(S)$ is totally ordered by $x \le y \iff x y = y$ (equivalently
$x y = x$). -/
theorem isStrongAssembly_iff_totalOrder_of_comm {S : Type*} [Semigroup S] [IsAssembly S]
    (hcomm : ∀ f g : S, f ∈ idempotents S → g ∈ idempotents S → f * g = g * f) :
    IsStrongAssembly S ↔
      ∀ f g : S, f ∈ idempotents S → g ∈ idempotents S → f * g = g ∨ g * f = f := by
  constructor
  · intro hS f g hf hg
    rcases hS f g with h | h
    · rw [Assembly.e_mul_eq, Assembly.e_eq_self_of_idem hf, Assembly.e_eq_self_of_idem hg] at h
      exact Or.inr ((hcomm f g hf hg).symm.trans h)
    · rw [Assembly.e_mul_eq, Assembly.e_eq_self_of_idem hf, Assembly.e_eq_self_of_idem hg] at h
      exact Or.inl h
  · intro h x y
    rcases h (Assembly.e x) (Assembly.e y) (Assembly.e_mul_e x) (Assembly.e_mul_e y) with hxy | hyx
    · exact Or.inr ((Assembly.e_mul_eq x y).trans hxy)
    · rw [Assembly.e_mul_eq, hcomm (Assembly.e x) (Assembly.e y) (Assembly.e_mul_e x)
        (Assembly.e_mul_e y), hyx]
      exact Or.inl rfl

end StrongAssembly

end Assembly

end AssemblyClass

section UnionOfGroups

variable {S : Type*} [Semigroup S]

/-- Under `(A₁) ∧ (A₂)`, each fiber `{a : S | a1Id h1 a = f}` at an idempotent `f ∈ E(S)` is
a subgroup set of `S`. -/
theorem isSubgroupSet_fiber_of_a1_a2 (h1 : HasAssemblyA1 S) (h2 : HasAssemblyA2 h1)
    {f : S} (hf : f ∈ idempotents S) : IsSubgroupSet {a : S | a1Id h1 a = f} := by
  have hfe : a1Id h1 f = f := a1Id_eq_self_of_idem h1 hf
  refine ⟨f, hfe, hf, fun g hg ↦ ?_, fun a ha b hb ↦ ?_, fun g hg ↦ ?_⟩
  · change a1Id h1 g = f at hg
    exact ⟨hg ▸ a1Id_mul h1 g, hg ▸ mul_a1Id h1 g⟩
  · change a1Id h1 a = f at ha
    change a1Id h1 b = f at hb
    change a1Id h1 (a * b) = f
    refine (a1Id_unique h1 ?_ ?_ fun u habu huab ↦ ?_).symm.trans ha
    · rw [mul_assoc, ha, ← hb, mul_a1Id h1 b]
    · rw [← mul_assoc, a1Id_mul h1 a]
    · have hbu : b * u = b := by
        calc
          b * u = (a1Id h1 b * b) * u := by rw [a1Id_mul h1 b]
          _ = (a2Inv h1 h2 a * a) * (b * u) := by rw [mul_assoc, a2Inv_mul h1 h2 a, ha, hb]
          _ = a2Inv h1 h2 a * ((a * b) * u) := by simp only [mul_assoc]
          _ = a2Inv h1 h2 a * (a * b) := by rw [habu]
          _ = a1Id h1 a * b := by rw [← mul_assoc, a2Inv_mul h1 h2 a]
          _ = b := by rw [ha, ← hb, a1Id_mul h1 b]
      have hub : u * b = b := by
        have hua : u * a = a := by
          calc
            u * a = u * (a * a1Id h1 b) := by rw [hb, ← ha, mul_a1Id h1 a]
            _ = u * (a * (b * a2Inv h1 h2 b)) := by rw [mul_a2Inv h1 h2 b]
            _ = (u * (a * b)) * a2Inv h1 h2 b := by simp only [mul_assoc]
            _ = (a * b) * a2Inv h1 h2 b := by rw [huab]
            _ = a * a1Id h1 b := by rw [mul_assoc, mul_a2Inv h1 h2 b]
            _ = a := by rw [hb, ← ha, mul_a1Id h1 a]
        calc
          u * b = u * (a1Id h1 a * b) := by rw [ha, ← hb, a1Id_mul h1 b]
          _ = u * ((a * a2Inv h1 h2 a) * b) := by rw [mul_a2Inv h1 h2 a]
          _ = (u * a) * (a2Inv h1 h2 a * b) := by simp only [mul_assoc]
          _ = (a * a2Inv h1 h2 a) * b := by rw [hua, mul_assoc]
          _ = b := by rw [mul_a2Inv h1 h2 a, ha, ← hb, a1Id_mul h1 b]
      have hres := a1Id_absorb h1 hbu hub
      rw [hb, ← ha] at hres
      exact hres
  · change a1Id h1 g = f at hg
    refine ⟨a2Inv h1 h2 g, ?_, ?_, ?_⟩
    · change a1Id h1 (a2Inv h1 h2 g) = f
      rw [a1Id_a2Inv h1 h2 g, hg]
    · rw [mul_a2Inv h1 h2 g, hg]
    · rw [a2Inv_mul h1 h2 g, hg]

/-- Repaired Proposition 2.6: `(A₁) ∧ (A₂)` holds on a semigroup $S$ if and only if $S$ is a
union of groups (`Semigroup.IsUnionOfGroups S`). -/
theorem hasAssemblyA1_and_a2_iff_isUnionOfGroups :
    (∃ h1 : HasAssemblyA1 S, HasAssemblyA2 h1) ↔ IsUnionOfGroups S := by
  constructor
  · rintro ⟨h1, h2⟩ x
    exact ⟨{y : S | a1Id h1 y = a1Id h1 x},
      isSubgroupSet_fiber_of_a1_a2 h1 h2 (a1Id_mul_a1Id h1 x), rfl⟩
  · intro hU
    choose G hG hxG using hU
    have hid : ∀ x : S, ∃ e : S, x * e = x ∧ e * x = x ∧
        ∀ f : S, x * f = x → f * x = x → e * f = e ∧ f * e = e := by
      intro x
      obtain ⟨e, heG, _, hid, _, hinv⟩ := hG x
      obtain ⟨s, _, hxs, hsx⟩ := hinv x (hxG x)
      refine ⟨e, (hid x (hxG x)).2, (hid x (hxG x)).1, fun f hxf hfx ↦ ?_⟩
      exact ⟨by rw [← hsx, mul_assoc, hxf], by rw [← hxs, ← mul_assoc, hfx]⟩
    have h1 : HasAssemblyA1 S := hid
    refine ⟨h1, fun x ↦ ?_⟩
    obtain ⟨e, heG, he_idem, hid_e, _, hinv⟩ := hG x
    obtain ⟨s, hsG, hxs, hsx⟩ := hinv x (hxG x)
    have hex : e = a1Id h1 x := by
      refine a1Id_unique h1 (hid_e x (hxG x)).2 (hid_e x (hxG x)).1 fun f hxf hfx ↦ ?_
      exact ⟨by rw [← hsx, mul_assoc, hxf], by rw [← hxs, ← mul_assoc, hfx]⟩
    have hes : a1Id h1 s = e := by
      refine (a1Id_unique h1 (hid_e s hsG).2 (hid_e s hsG).1 fun f hsf hfs ↦ ?_).symm
      exact ⟨by rw [← hxs, mul_assoc, hsf], by rw [← hsx, ← mul_assoc, hfs]⟩
    exact ⟨s, hex ▸ hxs, hex ▸ hsx, hes.trans hex⟩

/-- Repaired Proposition 2.6 (component form): `(A₁) ∧ (A₂)` holds on `S` if and only if `S` is
partitioned into pairwise disjoint subgroup sets `{a : S | a1Id h1 a = e}` indexed by `e ∈ E(S)`
(equivalently, `S` admits an idempotent-valued decomposition into subgroup-set fibers). -/
theorem hasAssemblyA1_and_a2_iff_cliffordComponents :
    (∃ h1 : HasAssemblyA1 S, HasAssemblyA2 h1) ↔
      ∃ efn : S → S, (∀ x, efn x ∈ idempotents S) ∧ (∀ x, efn (efn x) = efn x) ∧
        (∀ f ∈ idempotents S, IsSubgroupSet {a : S | efn a = f}) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨a1Id h1, fun x ↦ a1Id_mul_a1Id h1 x,
      fun x ↦ a1Id_eq_self_of_idem h1 (a1Id_mul_a1Id h1 x),
      fun _ hf ↦ isSubgroupSet_fiber_of_a1_a2 h1 h2 hf⟩
  · rintro ⟨efn, he_idem, _, hsub⟩
    exact hasAssemblyA1_and_a2_iff_isUnionOfGroups.mpr fun x ↦
      ⟨{a : S | efn a = efn x}, hsub (efn x) (he_idem x), rfl⟩

/-- If `S` is a union of groups whose idempotents commute, then every idempotent of `S` is central
(Clifford's Lemma 3.1). -/
theorem idem_central_of_isUnionOfGroups_of_idem_comm (hU : IsUnionOfGroups S)
    (hcomm : ∀ f g : S, f ∈ idempotents S → g ∈ idempotents S → f * g = g * f) :
    ∀ f ∈ idempotents S, ∀ x : S, f * x = x * f := by
  intro f hf x
  obtain ⟨h1, h2⟩ := hasAssemblyA1_and_a2_iff_isUnionOfGroups.mpr hU
  let g := f * x
  let eg := a1Id h1 g
  have heg : eg ∈ idempotents S := a1Id_mul_a1Id h1 g
  have hfg : f * g = g := by dsimp [g]; rw [← mul_assoc, hf]
  have hfeg : f * eg = eg := by
    calc
      f * eg = f * (g * a2Inv h1 h2 g) := by rw [mul_a2Inv h1 h2 g]
      _ = (f * g) * a2Inv h1 h2 g := (mul_assoc f g _).symm
      _ = g * a2Inv h1 h2 g := by rw [hfg]
      _ = eg := mul_a2Inv h1 h2 g
  have hegf : eg * f = eg := (hcomm f eg hf heg).symm.trans hfeg
  let h := x * f
  let eh := a1Id h1 h
  have heh : eh ∈ idempotents S := a1Id_mul_a1Id h1 h
  have hhf : h * f = h := by dsimp [h]; rw [mul_assoc, hf]
  have hehf : eh * f = eh := by
    calc
      eh * f = (a2Inv h1 h2 h * h) * f := by rw [a2Inv_mul h1 h2 h]
      _ = a2Inv h1 h2 h * (h * f) := mul_assoc _ h f
      _ = a2Inv h1 h2 h * h := by rw [hhf]
      _ = eh := a2Inv_mul h1 h2 h
  have hfeh : f * eh = eh := (hcomm eh f heh hf).symm.trans hehf
  have hfxf : f * x * f = f * x := by
    calc
      f * x * f = g * f := rfl
      _ = (g * eg) * f := by rw [mul_a1Id h1 g]
      _ = g * (eg * f) := mul_assoc g eg f
      _ = g * eg := by rw [hegf]
      _ = g := mul_a1Id h1 g
  -- 2. Symmetrically, `h * f = h`, so `eh * f = eh`, hence `f * eh = eh`.
  --    Thus `f * (x * f) = f * h = f * (eh * h) = (f * eh) * h = eh * h = h = x * f`.
  have hfx_eq : f * (x * f) = x * f := by
    calc
      f * (x * f) = f * h := rfl
      _ = f * (eh * h) := by rw [a1Id_mul h1 h]
      _ = (f * eh) * h := (mul_assoc f eh h).symm
      _ = eh * h := by rw [hfeh]
      _ = h := a1Id_mul h1 h
  -- 3. Combine: `f * x = f * x * f = f * (x * f) = x * f`.
  exact hfxf.symm.trans ((mul_assoc f x f).trans hfx_eq)

/-- Every union of groups whose idempotents commute is an assembly (with central idempotents). -/
theorem isAssembly_of_isUnionOfGroups_of_idem_comm [Nonempty S] (hU : IsUnionOfGroups S)
    (hcomm : ∀ f g : S, f ∈ idempotents S → g ∈ idempotents S → f * g = g * f) :
    IsAssembly S := by
  obtain ⟨h1, h2⟩ := hasAssemblyA1_and_a2_iff_isUnionOfGroups.mpr hU
  have hcent := idem_central_of_isUnionOfGroups_of_idem_comm hU hcomm
  refine ⟨‹Nonempty S›, h1, h2, fun x y ↦ ?_⟩
  have hxy_e : (x * y) * (a1Id h1 x * a1Id h1 y) = x * y := by
    calc
      (x * y) * (a1Id h1 x * a1Id h1 y) = x * (y * a1Id h1 x) * a1Id h1 y := by
        simp only [mul_assoc]
      _ = x * (a1Id h1 x * y) * a1Id h1 y := by
        rw [hcent (a1Id h1 x) (a1Id_mul_a1Id h1 x) y]
      _ = (x * a1Id h1 x) * (y * a1Id h1 y) := by simp only [mul_assoc]
      _ = x * y := by rw [mul_a1Id h1 x, mul_a1Id h1 y]
  have he_xy : (a1Id h1 x * a1Id h1 y) * (x * y) = x * y := by
    calc
      (a1Id h1 x * a1Id h1 y) * (x * y) = a1Id h1 x * (a1Id h1 y * x) * y := by
        simp only [mul_assoc]
      _ = a1Id h1 x * (x * a1Id h1 y) * y := by
        rw [hcent (a1Id h1 y) (a1Id_mul_a1Id h1 y) x]
      _ = (a1Id h1 x * x) * (a1Id h1 y * y) := by simp only [mul_assoc]
      _ = x * y := by rw [a1Id_mul h1 x, a1Id_mul h1 y]
  refine (a1Id_unique h1 hxy_e he_xy fun f hxyf hfxy ↦ ?_).symm
  -- Multiply `(x * y) * f = x * y` on the left by `sy * sx` to obtain `(ex * ey) * f = ex * ey`.
  have hinv_prod : (a2Inv h1 h2 y * a2Inv h1 h2 x) * (x * y) = a1Id h1 x * a1Id h1 y := by
    calc
      (a2Inv h1 h2 y * a2Inv h1 h2 x) * (x * y) =
          a2Inv h1 h2 y * (a2Inv h1 h2 x * x) * y := by simp only [mul_assoc]
      _ = a2Inv h1 h2 y * (a1Id h1 x * y) := by rw [a2Inv_mul h1 h2 x, mul_assoc]
      _ = a2Inv h1 h2 y * (y * a1Id h1 x) := by rw [hcent _ (a1Id_mul_a1Id h1 x) y]
      _ = (a2Inv h1 h2 y * y) * a1Id h1 x := (mul_assoc _ y _).symm
      _ = a1Id h1 y * a1Id h1 x := by rw [a2Inv_mul h1 h2 y]
      _ = a1Id h1 x * a1Id h1 y := hcomm _ _ (a1Id_mul_a1Id h1 y) (a1Id_mul_a1Id h1 x)
  have hprod_inv : (x * y) * (a2Inv h1 h2 y * a2Inv h1 h2 x) = a1Id h1 x * a1Id h1 y := by
    calc
      (x * y) * (a2Inv h1 h2 y * a2Inv h1 h2 x) =
          x * (y * a2Inv h1 h2 y) * a2Inv h1 h2 x := by simp only [mul_assoc]
      _ = x * (a1Id h1 y * a2Inv h1 h2 x) := by rw [mul_a2Inv h1 h2 y, mul_assoc]
      _ = x * (a2Inv h1 h2 x * a1Id h1 y) := by rw [hcent _ (a1Id_mul_a1Id h1 y)]
      _ = (x * a2Inv h1 h2 x) * a1Id h1 y := (mul_assoc x _ _).symm
      _ = a1Id h1 x * a1Id h1 y := by rw [mul_a2Inv h1 h2 x]
  exact ⟨by rw [← hinv_prod, mul_assoc, hxyf], by rw [← hprod_inv, ← mul_assoc, hfxy]⟩

end UnionOfGroups

section BandsOfGroups

universe u

/-- A semigroup `S` is a **band of groups** if there exists a band `B` and a semigroup
homomorphism `φ : S →ₙ* B` whose fibers `φ ⁻¹' {b}` are subgroup sets of `S`. -/
def IsBandOfGroups (S : Type u) [Semigroup S] : Prop :=
  ∃ (B : Type u) (_ : Semigroup B) (φ : S →ₙ* B),
    IsBand B ∧ ∀ b : B, IsSubgroupSet (φ ⁻¹' {b})

/-- A semigroup `S` is an **orthodox band of groups** if it is a band of groups whose set of
idempotents is closed under multiplication (equivalently, the fiber-identity map into `S` is a
homomorphism). -/
def IsOrthodoxBandOfGroups (S : Type u) [Semigroup S] : Prop :=
  IsBandOfGroups S ∧ ∀ e f : S, e ∈ idempotents S → f ∈ idempotents S → e * f ∈ idempotents S

/-- A semigroup `S` is a **semilattice of groups** if there exists a commutative band (semilattice)
`B` and a semigroup homomorphism `φ : S →ₙ* B` whose fibers `φ ⁻¹' {b}` are subgroup sets of `S`. -/
def IsSemilatticeOfGroups (S : Type u) [Semigroup S] : Prop :=
  ∃ (B : Type u) (_ : CommSemigroup B) (φ : S →ₙ* B),
    IsBand B ∧ ∀ b : B, IsSubgroupSet (φ ⁻¹' {b})

/-- Every assembly is a band of groups (forward direction of Theorem `assemb`). -/
theorem IsAssembly.isBandOfGroups {S : Type u} [Semigroup S] [IsAssembly S] :
    IsBandOfGroups S := by
  let E := {e : S // e ∈ idempotents S}
  let instE : Semigroup E :=
    { mul := fun a b ↦ ⟨a.1 * b.1, Assembly.mul_mem_idempotents a.2 b.2⟩
      mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1) }
  let φ : S →ₙ* E :=
    { toFun := fun x ↦ ⟨Assembly.e x, Assembly.e_mul_e x⟩
      map_mul' := fun x y ↦ Subtype.ext (Assembly.e_mul_eq x y) }
  refine ⟨E, instE, φ, fun b ↦ Subtype.ext b.2, fun b ↦ ?_⟩
  have hpre : φ ⁻¹' {b} = Assembly.cliffordComponent b.1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, MulHom.coe_mk,
      Assembly.mem_cliffordComponent_iff]
    exact Subtype.ext_iff
  rw [hpre]
  exact Assembly.isSubgroupSet_cliffordComponent b.2

/-- Every orthodox band of groups is an assembly (the valid converse to Theorem `assemb`). -/
theorem isAssembly_of_isOrthodoxBandOfGroups {S : Type u} [Semigroup S] [Nonempty S]
    (h : IsOrthodoxBandOfGroups S) : IsAssembly S := by
  rcases h with ⟨⟨B, instB, φ, hB, hfib⟩, hE_closed⟩
  have hU : IsUnionOfGroups S := fun x ↦ ⟨φ ⁻¹' {φ x}, hfib (φ x), rfl⟩
  obtain ⟨h1, h2⟩ := hasAssemblyA1_and_a2_iff_isUnionOfGroups.mpr hU
  refine ⟨‹Nonempty S›, h1, h2, fun x y ↦ ?_⟩
  -- For any `a ∈ S`, `a` and `a1Id h1 a` lie in the same fiber `φ ⁻¹' {φ a}`.
  have ha_fib : ∀ a : S, φ (a1Id h1 a) = φ a := by
    intro a
    obtain ⟨e, he_mem, _, hid, _, hinv⟩ := hfib (φ a)
    obtain ⟨sa, _, has, hsa⟩ := hinv a rfl
    have he_eq : e = a1Id h1 a :=
      a1Id_unique h1 (hid a rfl).2 (hid a rfl).1 fun f haf hfa ↦
        ⟨by rw [← hsa, mul_assoc, haf], by rw [← has, ← mul_assoc, hfa]⟩
    exact (he_eq ▸ he_mem)
  -- Since `a1Id h1 x` and `a1Id h1 y` are idempotent, their product `p := a1Id h1 x * a1Id h1 y`
  -- is idempotent by `hE_closed`, and lies in `φ ⁻¹' {φ (x * y)}`.
  let p := a1Id h1 x * a1Id h1 y
  have hp_idem : p * p = p := hE_closed _ _ (a1Id_mul_a1Id h1 x) (a1Id_mul_a1Id h1 y)
  have hp_fib : φ p = φ (x * y) := by
    dsimp [p]
    rw [map_mul, ha_fib x, ha_fib y, ← map_mul]
  -- Every fiber `φ ⁻¹' {b}` has a unique idempotent, namely `a1Id h1 a` for any `a` in the fiber.
  obtain ⟨e, he_mem, _, hid, _, hinv⟩ := hfib (φ (x * y))
  have he_eq_xy : e = a1Id h1 (x * y) := by
    obtain ⟨sxy, _, h1s, h2s⟩ := hinv (x * y) rfl
    exact a1Id_unique h1 (hid _ rfl).2 (hid _ rfl).1 fun f hf1 hf2 ↦
      ⟨by rw [← h2s, mul_assoc, hf1], by rw [← h1s, ← mul_assoc, hf2]⟩
  have hep : e = p := by
    obtain ⟨sp, _, hps, _⟩ := hinv p hp_fib
    calc
      e = p * sp := hps.symm
      _ = (p * p) * sp := by rw [hp_idem]
      _ = p * (p * sp) := mul_assoc p p sp
      _ = p * e := by rw [hps]
      _ = p := (hid p hp_fib).2
  exact he_eq_xy.symm.trans hep

/-- Repaired Theorem `assemb`: a nonempty semigroup is an assembly if and only if it is an
orthodox band of groups (a band of groups whose idempotents form a subsemigroup). -/
theorem isAssembly_iff_isOrthodoxBandOfGroups {S : Type u} [Semigroup S] [Nonempty S] :
    IsAssembly S ↔ IsOrthodoxBandOfGroups S :=
  ⟨fun h ↦ ⟨@IsAssembly.isBandOfGroups S _ h,
      fun _ _ ha hb ↦ @Assembly.mul_mem_idempotents S _ h _ _ ha hb⟩,
    isAssembly_of_isOrthodoxBandOfGroups⟩

/-- Corollary `assemb+`: for a nonempty semigroup `S`, the following are equivalent:
1. `S` is an assembly whose idempotents commute;
2. `S` is an assembly whose idempotents are central;
3. `S` is a semilattice of groups. -/
theorem semilatticeOfGroups_tfae (S : Type u) [Semigroup S] [Nonempty S] :
    List.TFAE
      [∃ _ : IsAssembly S, ∀ e f : S, e ∈ idempotents S → f ∈ idempotents S → e * f = f * e,
        ∃ _ : IsAssembly S, ∀ e ∈ idempotents S, ∀ x : S, e * x = x * e,
        IsSemilatticeOfGroups S] := by
  tfae_have 1 → 2 := by
    rintro ⟨hA, hcomm⟩
    have hU : IsUnionOfGroups S :=
      hasAssemblyA1_and_a2_iff_isUnionOfGroups.mp ⟨hA.a1', hA.a2'⟩
    exact ⟨hA, idem_central_of_isUnionOfGroups_of_idem_comm hU hcomm⟩
  tfae_have 2 → 3 := by
    rintro ⟨hA, hcent⟩
    let E := {e : S // e ∈ idempotents S}
    let instE : CommSemigroup E :=
      { mul := fun a b ↦ ⟨a.1 * b.1, @Assembly.mul_mem_idempotents S _ hA _ _ a.2 b.2⟩
        mul_assoc := fun a b c ↦ Subtype.ext (mul_assoc a.1 b.1 c.1)
        mul_comm := fun a b ↦ Subtype.ext (hcent a.1 a.2 b.1) }
    let φ : S →ₙ* E :=
      { toFun := fun x ↦ ⟨@Assembly.e S _ hA x, @Assembly.e_mul_e S _ hA x⟩
        map_mul' := fun x y ↦ Subtype.ext (@Assembly.e_mul_eq S _ hA x y) }
    refine ⟨E, instE, φ, fun b ↦ Subtype.ext b.2, fun b ↦ ?_⟩
    have hpre : φ ⁻¹' {b} = @Assembly.cliffordComponent S _ hA b.1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, MulHom.coe_mk,
        Assembly.mem_cliffordComponent_iff]
      exact Subtype.ext_iff
    rw [hpre]
    exact @Assembly.isSubgroupSet_cliffordComponent S _ hA b.1 b.2
  tfae_have 3 → 1 := by
    rintro ⟨B, instB, φ, hB, hfib⟩
    have hU : IsUnionOfGroups S := fun x ↦ ⟨φ ⁻¹' {φ x}, hfib (φ x), rfl⟩
    have hcomm : ∀ e f : S, e ∈ idempotents S → f ∈ idempotents S → e * f = f * e := by
      intro e f he hf
      let b := φ e * φ f
      have hb_eq : φ f * φ e = b := mul_comm (φ f) (φ e)
      obtain ⟨eb, heb_mem, heb_idem, hid, _, hinv⟩ := hfib b
      have hef_fib : e * f ∈ φ ⁻¹' {b} := by
        change φ (e * f) = b
        rw [map_mul]
      have hfe_fib : f * e ∈ φ ⁻¹' {b} := by
        change φ (f * e) = b
        rw [map_mul, hb_eq]
      -- Show `e * eb = eb` and `eb * e = eb`:
      have he_eb_fib : e * eb ∈ φ ⁻¹' {b} := by
        change φ (e * eb) = b
        rw [map_mul, heb_mem]
        dsimp [b]
        rw [← mul_assoc, hB (φ e)]
      have heb_e_fib : eb * e ∈ φ ⁻¹' {b} := by
        change φ (eb * e) = b
        rw [map_mul, heb_mem]
        dsimp [b]
        rw [mul_comm (φ e) (φ f), mul_assoc, hB (φ e), mul_comm (φ f) (φ e)]
      have he_eb_comm : e * eb = eb * e := by
        calc
          e * eb = (e * eb) * eb := (hid _ he_eb_fib).2.symm
          _ = e * (eb * eb) := mul_assoc e eb eb
          _ = e * eb := by rw [heb_idem]
          _ = eb * (e * eb) := (hid _ he_eb_fib).1.symm
          _ = (eb * e) * eb := (mul_assoc eb e eb).symm
          _ = eb * e := (hid _ heb_e_fib).2
      have he_eb_idem : (e * eb) * (e * eb) = e * eb := by
        calc
          (e * eb) * (e * eb) = e * (eb * e) * eb := by simp only [mul_assoc]
          _ = e * (e * eb) * eb := by rw [← he_eb_comm]
          _ = (e * e) * (eb * eb) := by simp only [mul_assoc]
          _ = e * eb := by rw [he, heb_idem]
      have he_eb_eq : e * eb = eb := by
        obtain ⟨s, _, hs1, _⟩ := hinv (e * eb) he_eb_fib
        calc
          e * eb = (e * eb) * eb := (hid _ he_eb_fib).2.symm
          _ = (e * eb) * ((e * eb) * s) := by rw [hs1]
          _ = ((e * eb) * (e * eb)) * s := (mul_assoc _ _ s).symm
          _ = (e * eb) * s := by rw [he_eb_idem]
          _ = eb := hs1
      -- Symmetrically `f * eb = eb` and `eb * f = eb`.
      have hf_eb_fib : f * eb ∈ φ ⁻¹' {b} := by
        change φ (f * eb) = b
        rw [map_mul, heb_mem]
        dsimp [b]
        rw [mul_comm (φ e) (φ f), ← mul_assoc, hB (φ f), mul_comm (φ f) (φ e)]
      have heb_f_fib : eb * f ∈ φ ⁻¹' {b} := by
        change φ (eb * f) = b
        rw [map_mul, heb_mem]
        dsimp [b]
        rw [mul_assoc, hB (φ f)]
      have hf_eb_comm : f * eb = eb * f := by
        calc
          f * eb = (f * eb) * eb := (hid _ hf_eb_fib).2.symm
          _ = f * (eb * eb) := mul_assoc f eb eb
          _ = f * eb := by rw [heb_idem]
          _ = eb * (f * eb) := (hid _ hf_eb_fib).1.symm
          _ = (eb * f) * eb := (mul_assoc eb f eb).symm
          _ = eb * f := (hid _ heb_f_fib).2
      have hf_eb_idem : (f * eb) * (f * eb) = f * eb := by
        calc
          (f * eb) * (f * eb) = f * (eb * f) * eb := by simp only [mul_assoc]
          _ = f * (f * eb) * eb := by rw [← hf_eb_comm]
          _ = (f * f) * (eb * eb) := by simp only [mul_assoc]
          _ = f * eb := by rw [hf, heb_idem]
      have hf_eb_eq : f * eb = eb := by
        obtain ⟨s, _, hs1, _⟩ := hinv (f * eb) hf_eb_fib
        calc
          f * eb = (f * eb) * eb := (hid _ hf_eb_fib).2.symm
          _ = (f * eb) * ((f * eb) * s) := by rw [hs1]
          _ = ((f * eb) * (f * eb)) * s := (mul_assoc _ _ s).symm
          _ = (f * eb) * s := by rw [hf_eb_idem]
          _ = eb := hs1
      have heb_f_eq : eb * f = eb := hf_eb_comm.symm.trans hf_eb_eq
      have heb_e_eq : eb * e = eb := he_eb_comm.symm.trans he_eb_eq
      have hef_eq : e * f = eb := by
        calc
          e * f = (e * f) * eb := (hid _ hef_fib).2.symm
          _ = e * (f * eb) := mul_assoc e f eb
          _ = e * eb := by rw [hf_eb_eq]
          _ = eb := he_eb_eq
      have hfe_eq : f * e = eb := by
        calc
          f * e = (f * e) * eb := (hid _ hfe_fib).2.symm
          _ = f * (e * eb) := mul_assoc f e eb
          _ = f * eb := by rw [he_eb_eq]
          _ = eb := hf_eb_eq
      exact hef_eq.trans hfe_eq.symm
    exact ⟨isAssembly_of_isUnionOfGroups_of_idem_comm hU hcomm, hcomm⟩
  tfae_finish

end BandsOfGroups

end Papers.arxiv_2309_11078
