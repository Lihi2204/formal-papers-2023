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
public import Papers.arxiv_2307_03540.Section2StructureYBE

/-!
# Ideals and Quotients of Dual Weak Braces

Formalization of Section 3 ("Ideals of dual weak braces") of Catino, Mazzotta, and Stefanelli
(`arXiv:2307.03540`), under standard Lean axioms.

## Main declarations

- `IsNormalAddSubsemigroup`, `IsNormalMulSubsemigroup`, `IsDualWeakBraceIdeal`,
  `isDualWeakBraceIdeal_iff_exists_ideal`, `ideal_sup_coe_eq_add_eq_mul`: ideal characterization
  (`def:ideal-dwb`), trivial ideals `⊥`/`⊤`, `WeakLeftBrace.socle`, and
  $I \sqcup J = I + J = I \circ J$.
- `teo_descr_ideali_orderIso`, `isInvariantIdealFamily_iff`, `idealBundle`,
  `teo_descr_ideali_forward`, `teo_descr_ideali_converse`, `teo_descr_ideali`,
  `dualIdealOrderIso`, `teo_descr_ideali_dual`: structure of ideals (`teo_descr_ideali`).
- `socle_subset_fiberSocle`, `socle_eq_of_isIdeal`, `exC3Sym3_socle_strict_subset`: socle
  inclusion, equality criterion (`soc-ideale`), and strict inclusion on `ExC3Sym3`.
- `WeakLeftBraceHom.mem_ker_iff_exists_idem`, `teo_omo_ker_ideal`, `HomRange`,
  `rangeWeakLeftBrace`, `range_eq_weakSubbrace_iff`, `teo_omo_part1_counterexample`,
  `teo_omo_factorization`, `teo_omo_part3_counterexample`: quotient congruence, kernel, and
  first isomorphism theorem (`teo_omo`) with sharp image/factorization repairs and
  counterexamples.
- `sumWeakSubbrace`, `idealComapSum`, `idealInterWeakSubbrace`, `secondIsoTheorem`,
  `idealMapQuotient`, `thirdIsoTheorem`, `idealCorrespondenceOrderIso`: second, third, and
  correspondence isomorphism theorems for dual weak left braces.
-/

public section

namespace Papers.arxiv_2307_03540

open PaperLib

open scoped Pointwise DualFiber Papers.arxiv_2307_03540
open WeakLeftBrace AddInverseSemigroup InverseSemigroup

/-! ### 1. Normal Subsemigroups, Ideals, Socle, and Sum = Product (`def:ideal-dwb`) -/

section IdealsBasics

variable {S : Type*} [WeakLeftBrace S]

private lemma add_idem_eq_self_of_mul_idem {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    AddInverseSemigroup.idem e = e := by
  have hea := mem_add_idempotents_iff_mem_mul_idempotents.mpr he
  rw [idem_eq_add_neg, neg_eq_self_of_mem_idempotents hea,
    AddInverseSemigroup.mem_idempotents_iff.mp hea]

private lemma add_idem_comm_elt (a b : S) :
    AddInverseSemigroup.idem a + b = b + AddInverseSemigroup.idem a :=
  isAddCliffordSemigroup_iff.mp (isAddCliffordSemigroup S) _ (idem_mem_idempotents a) b

/-- A subset $N \subseteq S$ is a **normal additive subsemigroup** of $(S, +)$ if
$E_+(S) \subseteq N$, $N$ is closed under $+$ and $-$, and $-a + x + a \in N$ for all
$a \in S, x \in N$. -/
def IsNormalAddSubsemigroup (N : Set S) : Prop :=
  AddInverseSemigroup.idempotents S ⊆ N ∧
    (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a + b ∈ N) ∧
    (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧
    (∀ (a : S) ⦃x : S⦄, x ∈ N → -a + x + a ∈ N)

/-- Definitional unfolding of `IsNormalAddSubsemigroup`. -/
theorem isNormalAddSubsemigroup_def (N : Set S) :
    IsNormalAddSubsemigroup N =
      (AddInverseSemigroup.idempotents S ⊆ N ∧ (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a + b ∈ N) ∧
        (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧ (∀ (a : S) ⦃x : S⦄, x ∈ N → -a + x + a ∈ N)) := by rfl

/-- Membership characterization of `IsNormalAddSubsemigroup`. -/
@[simp, grind =] theorem isNormalAddSubsemigroup_iff {N : Set S} :
    IsNormalAddSubsemigroup N ↔
      AddInverseSemigroup.idempotents S ⊆ N ∧ (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a + b ∈ N) ∧
        (∀ ⦃a : S⦄, a ∈ N → -a ∈ N) ∧ (∀ (a : S) ⦃x : S⦄, x ∈ N → -a + x + a ∈ N) := by rfl

/-- Equivalence between `IsNormalAddSubsemigroup` and `AddInverseSemigroup.IsNormalSubset`. -/
theorem isNormalAddSubsemigroup_iff_isNormalSubset {N : Set S} :
    IsNormalAddSubsemigroup N ↔ AddInverseSemigroup.IsNormalSubset N := by
  refine ⟨fun ⟨hE, hadd, hneg, hconj⟩ ↦
      (StrongLeftIdeal.isAddNormalSubset_iff_conj hE hadd hneg).mpr hconj, fun hN ↦ ?_⟩
  have hM := isNormalSubset_iff_multiplicative.mp hN
  exact ⟨hN.1, fun _ _ ha hb ↦ hM.mul_mem ha hb, fun _ ha ↦ hN.2.1 ha,
    fun a _ hx ↦ hM.star_conj_mem hx (Multiplicative.ofAdd a)⟩

/-- A subset $N \subseteq S$ is a **normal multiplicative subsemigroup** of $(S, \cdot)$ if
$E(S) \subseteq N$, $N$ is closed under $\cdot$ and `star`, and $a^* x a \in N$ for all
$a \in S, x \in N$. -/
def IsNormalMulSubsemigroup (N : Set S) : Prop :=
  InverseSemigroup.idempotents S ⊆ N ∧
    (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a * b ∈ N) ∧
    (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧
    (∀ (a : S) ⦃x : S⦄, x ∈ N → star a * x * a ∈ N)

/-- Definitional unfolding of `IsNormalMulSubsemigroup`. -/
theorem isNormalMulSubsemigroup_def (N : Set S) :
    IsNormalMulSubsemigroup N =
      (InverseSemigroup.idempotents S ⊆ N ∧ (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a * b ∈ N) ∧
        (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧ (∀ (a : S) ⦃x : S⦄, x ∈ N → star a * x * a ∈ N)) := by
  rfl

/-- Membership characterization of `IsNormalMulSubsemigroup`. -/
@[simp, grind =] theorem isNormalMulSubsemigroup_iff {N : Set S} :
    IsNormalMulSubsemigroup N ↔
      InverseSemigroup.idempotents S ⊆ N ∧ (∀ ⦃a b : S⦄, a ∈ N → b ∈ N → a * b ∈ N) ∧
        (∀ ⦃a : S⦄, a ∈ N → star a ∈ N) ∧ (∀ (a : S) ⦃x : S⦄, x ∈ N → star a * x * a ∈ N) := by
  rfl

/-- In a dual weak brace, `IsNormalMulSubsemigroup` coincides with
`InverseSemigroup.IsNormalSubset`. -/
theorem isNormalMulSubsemigroup_iff_isNormalSubset (hD : IsDual S) {N : Set S} :
    IsNormalMulSubsemigroup N ↔ InverseSemigroup.IsNormalSubset N := by
  rw [hD.toClifford.isNormalSubset_iff, isNormalMulSubsemigroup_iff, isInverseSubsemigroup_iff]
  exact ⟨fun ⟨hE, hm, hs, hc⟩ ↦ ⟨hE, ⟨hm, hs⟩, fun _ hx a ↦ hc a hx⟩,
    fun ⟨hE, ⟨hm, hs⟩, hc⟩ ↦ ⟨hE, hm, hs, fun a _ hx ↦ hc hx a⟩⟩

/-- Subset predicate for an **ideal** of a dual weak brace (`def:ideal-dwb`). -/
def IsDualWeakBraceIdeal (I : Set S) : Prop :=
  IsNormalAddSubsemigroup I ∧ (∀ (a : S) ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I) ∧
    IsNormalMulSubsemigroup I

/-- Definitional unfolding of `IsDualWeakBraceIdeal`. -/
theorem isDualWeakBraceIdeal_def (I : Set S) :
    IsDualWeakBraceIdeal I = (IsNormalAddSubsemigroup I ∧
      (∀ (a : S) ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I) ∧ IsNormalMulSubsemigroup I) := by rfl

/-- Characterization of `IsDualWeakBraceIdeal`. -/
@[simp, grind =] theorem isDualWeakBraceIdeal_iff {I : Set S} :
    IsDualWeakBraceIdeal I ↔ IsNormalAddSubsemigroup I ∧
      (∀ (a : S) ⦃x : S⦄, x ∈ I → lambdaFun a x ∈ I) ∧ IsNormalMulSubsemigroup I := by rfl

/-- Every bundled `WeakLeftBrace.Ideal S` satisfies `IsDualWeakBraceIdeal`. -/
theorem Ideal.isDualWeakBraceIdeal_coe (I : WeakLeftBrace.Ideal S) :
    IsDualWeakBraceIdeal (I : Set S) :=
  ⟨⟨fun _ he ↦ I.idempotent_mem (mem_add_idempotents_iff_mem_mul_idempotents.mp he),
      fun _ _ ha hb ↦ I.add_mem ha hb, fun _ ha ↦ I.neg_mem ha,
      fun a _ hx ↦ I.add_conj_mem hx a⟩,
    I.lambda_mem',
    ⟨I.idempotents_subset, fun _ _ ha hb ↦ I.mul_mem ha hb, fun _ ha ↦ I.star_mem ha,
      fun a _ hx ↦ I.mul_conj_mem hx a⟩⟩

/-- A subset $N \subseteq S$ satisfies `IsDualWeakBraceIdeal N` iff it is the carrier of some
`WeakLeftBrace.Ideal S`. -/
theorem isDualWeakBraceIdeal_iff_exists_ideal {N : Set S} :
    IsDualWeakBraceIdeal N ↔ ∃ I : WeakLeftBrace.Ideal S, (I : Set S) = N :=
  ⟨fun ⟨hAdd, hLam, hMul⟩ ↦
      ⟨⟨⟨⟨N, hMul.1, hAdd.2.1, hAdd.2.2.1, hLam⟩, hAdd.2.2.2⟩, hMul.2.2.2⟩, rfl⟩,
    fun ⟨I, hEq⟩ ↦ hEq ▸ Ideal.isDualWeakBraceIdeal_coe I⟩

/-- Every ideal $I$ contains $E(S)$ and forms a dual weak sub-brace of $S$. -/
theorem ideal_idempotents_subset_and_dualSubbrace (hD : IsDual S) (I : WeakLeftBrace.Ideal S) :
    InverseSemigroup.idempotents S ⊆ I ∧ (I.toWeakSubbrace : Set S) = (I : Set S) ∧
      IsDual I ∧ IsDual I.toWeakSubbrace :=
  ⟨I.idempotents_subset, Ideal.coe_toWeakSubbrace I,
    Ideal.isDual_subtype hD I, WeakSubbrace.isDual_subtype hD I.toWeakSubbrace⟩

/-- The set of idempotents $E(S)$ (`⊥`) and the whole brace $S$ (`⊤`) are trivial ideals. -/
theorem trivialIdeals_coe :
    ((⊥ : WeakLeftBrace.Ideal S) : Set S) = InverseSemigroup.idempotents S ∧
      ((⊤ : WeakLeftBrace.Ideal S) : Set S) = Set.univ ∧
      IsDualWeakBraceIdeal (InverseSemigroup.idempotents S) ∧
      IsDualWeakBraceIdeal (Set.univ : Set S) :=
  ⟨Ideal.coe_bot (S := S), Ideal.coe_top (S := S),
    Ideal.coe_bot (S := S) ▸ Ideal.isDualWeakBraceIdeal_coe (⊥ : Ideal S),
    Ideal.coe_top (S := S) ▸ Ideal.isDualWeakBraceIdeal_coe (⊤ : Ideal S)⟩

/-- In a dual weak brace $S$, `WeakLeftBrace.socle S hD` is an ideal whose carrier equals
$\{a \in S \mid \forall b \in S,\, a + b = a \cdot b \land a + b = b + a\}$. -/
theorem socle_ideal_props (hD : IsDual S) :
    (socle S hD : Set S) = {a : S | ∀ b : S, a + b = a * b ∧ a + b = b + a} ∧
      IsDualWeakBraceIdeal (socle S hD : Set S) :=
  ⟨Set.ext fun _ ↦ mem_socle_iff S hD, Ideal.isDualWeakBraceIdeal_coe (socle S hD)⟩

/-- Sum and product of two ideals $I, J$ coincide with their join $I \sqcup J$. -/
theorem ideal_sup_coe_eq_add_eq_mul (hD : IsDual S) (I J : WeakLeftBrace.Ideal S) :
    ((I ⊔ J : WeakLeftBrace.Ideal S) : Set S) = (I : Set S) + (J : Set S) ∧
      (I : Set S) + (J : Set S) = (I : Set S) * (J : Set S) ∧
      IsDualWeakBraceIdeal ((I : Set S) + (J : Set S)) ∧
      IsDualWeakBraceIdeal ((I : Set S) * (J : Set S)) := by
  have h1 := Ideal.coe_sup_add hD I J
  have h2 := h1.symm.trans (Ideal.coe_sup_mul hD I J)
  exact ⟨h1, h2, h1 ▸ Ideal.isDualWeakBraceIdeal_coe (I ⊔ J),
    (h1.trans h2) ▸ Ideal.isDualWeakBraceIdeal_coe (I ⊔ J)⟩

end IdealsBasics

/-! ### 2. Description of Ideals of Dual Weak Braces (`teo_descr_ideali`) -/

section IdealDescription

open WeakLeftBrace (StrongSemilattice)

/-- Order isomorphism classifying ideals of a strong semilattice of skew left braces. -/
def teo_descr_ideali_orderIso {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    Ideal (StrongSemilattice ℬ) ≃o
      {K : ∀ α : Y, SkewLeftBrace.Ideal (B α) //
        StrongSemilattice.IsInvariantIdealFamily ℬ K} :=
  StrongSemilattice.idealOrderIso ℬ

private def idealFromFamilyRaw {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃a : B α⦄, a ∈ K α → ℬ.map h a ∈ K β) :
    Ideal (StrongSemilattice ℬ) where
  carrier := {x : StrongSemilattice ℬ | x.val ∈ K x.idx}
  idempotents_subset' _ hx := by
    change _ ∈ K _
    rw [StrongSemilattice.mem_idempotents_iff.mp hx, SkewLeftBrace.one_eq_zero]
    exact zero_mem _
  add_mem' {_ _} hx hy := add_mem (hK inf_le_left hx) (hK inf_le_right hy)
  neg_mem' {_} hx := neg_mem hx
  lambda_mem' c {_} hx := by
    change (lambdaFun c _).val ∈ K _
    rw [StrongSemilattice.lambdaFun_apply]
    exact SkewLeftBrace.Ideal.lambdaFun_mem _ (hK inf_le_right hx)
  add_normal' c {_} hx := by
    simpa [StrongSemilattice.add_val, StrongSemilattice.neg_val, map_add, _root_.map_neg,
      ℬ.map_comp] using SkewLeftBrace.Ideal.add_conj_mem (hK _ hx) (-(ℬ.map inf_le_right c.val))
  mul_normal' c {_} hx := by
    simpa [StrongSemilattice.mul_val, StrongSemilattice.star_val, map_mul, map_inv,
      ℬ.map_comp] using SkewLeftBrace.Ideal.mul_conj_mem (hK _ hx) (ℬ.map inf_le_right c.val)⁻¹

/-- Explicit characterization of `StrongSemilattice.IsInvariantIdealFamily`. -/
@[simp, grind =] theorem isInvariantIdealFamily_iff {Y : Type*} [SemilatticeInf Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α)) :
    StrongSemilattice.IsInvariantIdealFamily ℬ K ↔
      ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃a : B α⦄, a ∈ K α → ℬ.map h a ∈ K β := by
  refine ⟨fun hinv α β h a ha ↦ ?_, fun hK ↦ ?_⟩
  · let I := (StrongSemilattice.idealOrderIso ℬ).symm ⟨K, hinv⟩
    have hx := (StrongSemilattice.mem_idealOrderIso_symm_iff ℬ ⟨K, hinv⟩ ⟨α, a⟩).mpr ha
    have hz := (StrongSemilattice.mem_idealOrderIso_symm_iff ℬ ⟨K, hinv⟩ ⟨β, 0⟩).mpr
      (zero_mem (K β))
    have hsum := I.add_mem hx hz
    rw [StrongSemilattice.add_of_le h, _root_.add_zero] at hsum
    exact (StrongSemilattice.mem_idealOrderIso_symm_iff ℬ ⟨K, hinv⟩ ⟨β, ℬ.map h a⟩).mp hsum
  · let I := idealFromFamilyRaw ℬ K hK
    have hEq : (StrongSemilattice.idealOrderIso ℬ I).1 = K := by
      funext α
      exact SkewLeftBrace.Ideal.ext fun a ↦ StrongSemilattice.mem_idealOrderIso_iff ℬ I α a
    exact hEq ▸ (StrongSemilattice.idealOrderIso ℬ I).2

/-- Equivalence between `β ≤ α` and strict inequality `β < α` in `IsInvariantIdealFamily`. -/
theorem isInvariantIdealFamily_iff_lt {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α)) :
    StrongSemilattice.IsInvariantIdealFamily ℬ K ↔
      ∀ ⦃α β : Y⦄ (h : β < α) ⦃a : B α⦄, a ∈ K α → ℬ.map h.le a ∈ K β := by
  rw [isInvariantIdealFamily_iff]
  refine ⟨fun hK _ _ hlt _ ha ↦ hK hlt.le ha, fun hK α β hle a ha ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact hK hlt ha
  · simpa only [ℬ.map_refl] using ha

/-- The ideal of `StrongSemilattice ℬ` corresponding to an invariant family of fiber ideals. -/
def idealOfInvariantFamily {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K) : Ideal (StrongSemilattice ℬ) :=
  (StrongSemilattice.idealOrderIso ℬ).symm ⟨K, hK⟩

@[simp, grind =] theorem mem_idealOfInvariantFamily_iff {Y : Type*} [SemilatticeInf Y]
    {B : Y → Type*} [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K) (x : StrongSemilattice ℬ) :
    x ∈ idealOfInvariantFamily ℬ K hK ↔ x.val ∈ K x.idx :=
  StrongSemilattice.mem_idealOrderIso_symm_iff ℬ ⟨K, hK⟩ x

/-- Restricted strong semilattice bundle $[Y; I_\alpha; \psi_{\alpha,\beta}]$ built from an
invariant family of fiber ideals $(I_\alpha)_{\alpha \in Y}$. -/
def idealBundle {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K) :
    StrongSemilatticeBundle Y (fun α ↦ K α) where
  map {_ _} h :=
    { toFun := fun x ↦ ⟨ℬ.map h x.1, (isInvariantIdealFamily_iff ℬ K).mp hK h x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  map_refl _ x := Subtype.ext (ℬ.map_refl _ x.1)
  map_comp := fun {_ _ _} h₁ h₂ x ↦ Subtype.ext (ℬ.map_comp h₁ h₂ x.1)

@[simp, grind =] theorem idealBundle_map_apply {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K) {α β : Y} (h : β ≤ α) (x : K α) :
    ((idealBundle ℬ K hK).map h x : B β) = ℬ.map h x.1 := by
  rfl

/-- Canonical isomorphism between `StrongSemilattice (idealBundle ℬ K hK)` and the subtype
`idealOfInvariantFamily ℬ K hK`. -/
def idealBundleEquivIdeal {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K) :
    WeakLeftBraceEquiv (StrongSemilattice (idealBundle ℬ K hK))
      (idealOfInvariantFamily ℬ K hK) where
  toFun p := ⟨⟨p.idx, p.val.1⟩,
    (mem_idealOfInvariantFamily_iff ℬ K hK ⟨p.idx, p.val.1⟩).mpr p.val.2⟩
  invFun q := ⟨q.1.idx, ⟨q.1.val, (mem_idealOfInvariantFamily_iff ℬ K hK q.1).mp q.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' p q := Subtype.ext <| by
    let I := idealOfInvariantFamily ℬ K hK
    let x : I := ⟨⟨p.idx, p.val.1⟩,
      (mem_idealOfInvariantFamily_iff ℬ K hK ⟨p.idx, p.val.1⟩).mpr p.val.2⟩
    let y : I := ⟨⟨q.idx, q.val.1⟩,
      (mem_idealOfInvariantFamily_iff ℬ K hK ⟨q.idx, q.val.1⟩).mpr q.val.2⟩
    change (⟨(p + q).idx, (p + q).val.1⟩ : StrongSemilattice ℬ) =
      ((x + y : I) : StrongSemilattice ℬ)
    rw [← WeakLeftBrace.Ideal.subtype_apply I (x + y), (WeakLeftBrace.Ideal.subtype I).map_add,
      WeakLeftBrace.Ideal.subtype_apply, WeakLeftBrace.Ideal.subtype_apply]
    refine StrongSemilattice.ext rfl (heq_of_eq ?_)
    rw [StrongSemilattice.add_val, StrongSemilattice.add_val]
    exact congrArg₂ (· + ·) (idealBundle_map_apply ℬ K hK inf_le_left p.val)
      (idealBundle_map_apply ℬ K hK inf_le_right q.val)
  map_mul' p q := Subtype.ext <| by
    let I := idealOfInvariantFamily ℬ K hK
    let x : I := ⟨⟨p.idx, p.val.1⟩,
      (mem_idealOfInvariantFamily_iff ℬ K hK ⟨p.idx, p.val.1⟩).mpr p.val.2⟩
    let y : I := ⟨⟨q.idx, q.val.1⟩,
      (mem_idealOfInvariantFamily_iff ℬ K hK ⟨q.idx, q.val.1⟩).mpr q.val.2⟩
    change (⟨(p * q).idx, (p * q).val.1⟩ : StrongSemilattice ℬ) =
      ((x * y : I) : StrongSemilattice ℬ)
    rw [← WeakLeftBrace.Ideal.subtype_apply I (x * y), (WeakLeftBrace.Ideal.subtype I).map_mul,
      WeakLeftBrace.Ideal.subtype_apply, WeakLeftBrace.Ideal.subtype_apply]
    refine StrongSemilattice.ext rfl (heq_of_eq ?_)
    rw [StrongSemilattice.mul_val, StrongSemilattice.mul_val]
    exact congrArg₂ (· * ·) (idealBundle_map_apply ℬ K hK inf_le_left p.val)
      (idealBundle_map_apply ℬ K hK inf_le_right q.val)

@[simp, grind =] theorem idealBundleEquivIdeal_apply {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K)
    (p : StrongSemilattice (idealBundle ℬ K hK)) :
    ((idealBundleEquivIdeal ℬ K hK p : idealOfInvariantFamily ℬ K hK) : StrongSemilattice ℬ) =
      ⟨p.idx, p.val.1⟩ := by
  rfl

/-- Forward direction of `teo_descr_ideali`: an invariant family $(I_\alpha)_{\alpha \in Y}$ of
fiber ideals yields an ideal of `StrongSemilattice ℬ` isomorphic to
$[Y; I_\alpha; \psi_{\alpha,\beta}]$. -/
theorem teo_descr_ideali_forward {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (K : ∀ α : Y, SkewLeftBrace.Ideal (B α))
    (hK : ∀ ⦃α β : Y⦄ (h : β < α) ⦃a : B α⦄, a ∈ K α → ℬ.map h.le a ∈ K β) :
    let hinv : StrongSemilattice.IsInvariantIdealFamily ℬ K :=
      (isInvariantIdealFamily_iff_lt ℬ K).mpr hK
    ∃ I : Ideal (StrongSemilattice ℬ),
      (I : Set (StrongSemilattice ℬ)) = {x : StrongSemilattice ℬ | x.val ∈ K x.idx} ∧
        Nonempty (WeakLeftBraceEquiv (StrongSemilattice (idealBundle ℬ K hinv)) I) :=
  let hinv := (isInvariantIdealFamily_iff_lt ℬ K).mpr hK
  ⟨idealOfInvariantFamily ℬ K hinv,
    Set.ext fun x ↦ mem_idealOfInvariantFamily_iff ℬ K hinv x,
    ⟨idealBundleEquivIdeal ℬ K hinv⟩⟩

/-- Converse direction of `teo_descr_ideali`: every ideal $I$ of `StrongSemilattice ℬ` arises
from the invariant family $I_\alpha = \{a \in B_\alpha \mid \langle \alpha, a \rangle \in I\}$. -/
theorem teo_descr_ideali_converse {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (I : Ideal (StrongSemilattice ℬ)) :
    let K := (StrongSemilattice.idealOrderIso ℬ I).1
    let hinv := (StrongSemilattice.idealOrderIso ℬ I).2
    (∀ α (a : B α), a ∈ K α ↔ (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I) ∧
      StrongSemilattice.IsInvariantIdealFamily ℬ K ∧
      (I : Set (StrongSemilattice ℬ)) = {x : StrongSemilattice ℬ | x.val ∈ K x.idx} ∧
      Nonempty (WeakLeftBraceEquiv (StrongSemilattice (idealBundle ℬ K hinv)) I) := by
  intro K hinv
  have hka := fun α (a : B α) ↦ StrongSemilattice.mem_idealOrderIso_iff ℬ I α a
  have heq : I = idealOfInvariantFamily ℬ K hinv :=
    ((StrongSemilattice.idealOrderIso ℬ).symm_apply_apply I).symm
  exact ⟨hka, hinv, Set.ext fun ⟨α, a⟩ ↦ (hka α a).symm,
    ⟨heq ▸ idealBundleEquivIdeal ℬ K hinv⟩⟩

/-- Combined statement of `teo_descr_ideali` for strong semilattices of skew left braces. -/
theorem teo_descr_ideali {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    (∀ (K : ∀ α : Y, SkewLeftBrace.Ideal (B α)),
        (∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃a : B α⦄, a ∈ K α → ℬ.map h a ∈ K β) →
        ∃ I : Ideal (StrongSemilattice ℬ),
          (I : Set (StrongSemilattice ℬ)) = {x | x.val ∈ K x.idx}) ∧
      (∀ I : Ideal (StrongSemilattice ℬ),
        ∃ (K : ∀ α : Y, SkewLeftBrace.Ideal (B α)),
          (∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃a : B α⦄, a ∈ K α → ℬ.map h a ∈ K β) ∧
          (∀ α a, a ∈ K α ↔ (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I) ∧
          (I : Set (StrongSemilattice ℬ)) = {x | x.val ∈ K x.idx}) :=
  ⟨fun K hK ↦ let hinv := (isInvariantIdealFamily_iff ℬ K).mpr hK
      ⟨idealOfInvariantFamily ℬ K hinv,
        Set.ext fun x ↦ mem_idealOfInvariantFamily_iff ℬ K hinv x⟩,
    fun I ↦ ⟨(StrongSemilattice.idealOrderIso ℬ I).1,
      (isInvariantIdealFamily_iff ℬ _).mp (StrongSemilattice.idealOrderIso ℬ I).2,
      fun α a ↦ StrongSemilattice.mem_idealOrderIso_iff ℬ I α a,
      Set.ext fun ⟨α, a⟩ ↦ (StrongSemilattice.mem_idealOrderIso_iff ℬ I α a).symm⟩⟩

private def idealComapAux {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (J : Ideal T) : Ideal S where
  carrier := f ⁻¹' (J : Set T)
  idempotents_subset' _ he := J.idempotent_mem <| InverseSemigroup.mem_idempotents_iff.mpr <| by
    rw [← f.map_mul, InverseSemigroup.mem_idempotents_iff.mp he]
  add_mem' {_ _} ha hb := by change f (_ + _) ∈ J; rw [f.map_add]; exact J.add_mem ha hb
  neg_mem' {_} ha := by change f (-_) ∈ J; rw [f.map_neg]; exact J.neg_mem ha
  lambda_mem' c {_} ha := by
    change f (lambdaFun c _) ∈ J; rw [f.map_lambdaFun]; exact J.lambdaFun_mem (f c) ha
  add_normal' c {_} ha := by
    change f (-c + _ + c) ∈ J; rw [f.map_add, f.map_add, f.map_neg]; exact J.add_conj_mem ha (f c)
  mul_normal' c {_} ha := by
    change f (star c * _ * c) ∈ J; rw [f.map_mul, f.map_mul, f.map_star]
    exact J.mul_conj_mem ha (f c)

/-- Order isomorphism between `Ideal S` and `Ideal T` induced by a `WeakLeftBraceEquiv S T`. -/
def idealOrderIsoOfEquiv {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (e : WeakLeftBraceEquiv S T) : Ideal S ≃o Ideal T where
  toFun I := idealComapAux e.symm.toWeakLeftBraceHom I
  invFun J := idealComapAux e.toWeakLeftBraceHom J
  left_inv I := WeakLeftBrace.Ideal.ext fun a ↦ by
    change e.symm.toWeakLeftBraceHom (e.toWeakLeftBraceHom a) ∈ I ↔ a ∈ I
    rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, WeakLeftBraceEquiv.toWeakLeftBraceHom_apply,
      e.symm_apply_apply]
  right_inv J := WeakLeftBrace.Ideal.ext fun b ↦ by
    change e.toWeakLeftBraceHom (e.symm.toWeakLeftBraceHom b) ∈ J ↔ b ∈ J
    rw [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, WeakLeftBraceEquiv.toWeakLeftBraceHom_apply,
      e.apply_symm_apply]
  map_rel_iff' {I₁ I₂} := ⟨fun h a ha ↦ by
    have hmem : e.symm.toWeakLeftBraceHom (e a) ∈ I₂ := h <| by
      change e.symm.toWeakLeftBraceHom (e a) ∈ I₁
      rwa [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, e.symm_apply_apply]
    rwa [WeakLeftBraceEquiv.toWeakLeftBraceHom_apply, e.symm_apply_apply] at hmem,
    fun h _ hb ↦ h hb⟩

@[simp, grind =] theorem mem_idealOrderIsoOfEquiv_iff {S T : Type*} [WeakLeftBrace S]
    [WeakLeftBrace T] (e : WeakLeftBraceEquiv S T) (I : Ideal S) (b : T) :
    b ∈ idealOrderIsoOfEquiv e I ↔ e.symm b ∈ I :=
  WeakLeftBraceEquiv.toWeakLeftBraceHom_apply e.symm b ▸ Iff.rfl

@[simp, grind =] theorem mem_idealOrderIsoOfEquiv_symm_iff {S T : Type*} [WeakLeftBrace S]
    [WeakLeftBrace T] (e : WeakLeftBraceEquiv S T) (J : Ideal T) (a : S) :
    a ∈ (idealOrderIsoOfEquiv e).symm J ↔ e a ∈ J :=
  WeakLeftBraceEquiv.toWeakLeftBraceHom_apply e a ▸ Iff.rfl

/-- Order isomorphism classifying ideals of an arbitrary dual weak brace $S$ via its fibers. -/
def dualIdealOrderIso (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    let _ : Fact (IsDual S) := ⟨hD⟩
    Ideal S ≃o {K : ∀ e : Semigroup.IdempotentPoset S, SkewLeftBrace.Ideal (DualFiber S e) //
      StrongSemilattice.IsInvariantIdealFamily (dualBundle S hD) K} :=
  let _ : Fact (IsDual S) := ⟨hD⟩
  (idealOrderIsoOfEquiv (equivStrongSemilattice S hD)).trans
    (StrongSemilattice.idealOrderIso (dualBundle S hD))

/-- Arbitrary-dual-weak-brace form of `teo_descr_ideali` via `equivStrongSemilattice`. -/
theorem teo_descr_ideali_dual (S : Type*) [WeakLeftBrace S] (hD : IsDual S) :
    let _ : Fact (IsDual S) := ⟨hD⟩
    let ℬ := dualBundle S hD
    (∀ (K : ∀ e : Semigroup.IdempotentPoset S, SkewLeftBrace.Ideal (DualFiber S e))
        (hK : StrongSemilattice.IsInvariantIdealFamily ℬ K),
        ∃ I : Ideal S, ∀ a : S,
          a ∈ I ↔ equivStrongSemilattice S hD a ∈ idealOfInvariantFamily ℬ K hK) ∧
      (∀ I : Ideal S,
        ∃ (K : ∀ e : Semigroup.IdempotentPoset S, SkewLeftBrace.Ideal (DualFiber S e)),
          StrongSemilattice.IsInvariantIdealFamily ℬ K ∧
          (∀ e (x : DualFiber S e), x ∈ K e ↔ x.val ∈ I) ∧
          (∀ a : S, a ∈ I ↔
            (equivStrongSemilattice S hD a).val ∈ K (equivStrongSemilattice S hD a).idx)) := by
  intro _ ℬ
  refine ⟨fun K hK ↦ ⟨(dualIdealOrderIso S hD).symm ⟨K, hK⟩, fun a ↦ ?_⟩, fun I ↦ ?_⟩
  · rw [dualIdealOrderIso, OrderIso.symm_trans_apply, mem_idealOrderIsoOfEquiv_symm_iff]; rfl
  let K := (dualIdealOrderIso S hD I).1
  let hK := (dualIdealOrderIso S hD I).2
  refine ⟨K, hK, fun e x ↦ ?_, fun a ↦ ?_⟩
  · have h1 := StrongSemilattice.mem_idealOrderIso_iff ℬ
      (idealOrderIsoOfEquiv (equivStrongSemilattice S hD) I) e x
    change x ∈ K e ↔ _ at h1
    rw [h1, mem_idealOrderIsoOfEquiv_iff, equivStrongSemilattice_symm_apply]
  · have h1 : (equivStrongSemilattice S hD a).val ∈ K (equivStrongSemilattice S hD a).idx ↔
        equivStrongSemilattice S hD a ∈ idealOrderIsoOfEquiv (equivStrongSemilattice S hD) I := by
      rw [← StrongSemilattice.mem_idealOrderIso_symm_iff ℬ ⟨K, hK⟩]
      exact (StrongSemilattice.idealOrderIso ℬ).symm_apply_apply
        (idealOrderIsoOfEquiv (equivStrongSemilattice S hD) I) ▸ Iff.rfl
    rw [h1, mem_idealOrderIsoOfEquiv_iff, WeakLeftBraceEquiv.symm_apply_apply]

end IdealDescription

/-! ### 3. Socle of Strong Semilattices and `ExC3Sym3` Gap (`soc-ideale`) -/

section SocleCharacterizations

open WeakLeftBrace (StrongSemilattice)

/-- Union of the fiber socles $\bigcup_{\alpha \in Y} \mathrm{Soc}(B_\alpha)$ inside
`StrongSemilattice ℬ`. -/
def fiberSocleSet {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    Set (StrongSemilattice ℬ) :=
  {x : StrongSemilattice ℬ | x.val ∈ SkewLeftBrace.socle (B x.idx)}

/-- Definitional unfolding of `fiberSocleSet`. -/
theorem fiberSocleSet_def {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    fiberSocleSet ℬ = {x : StrongSemilattice ℬ | x.val ∈ SkewLeftBrace.socle (B x.idx)} := by rfl

@[simp, grind =] theorem mem_fiberSocleSet_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) (x : StrongSemilattice ℬ) :
    x ∈ fiberSocleSet ℬ ↔ x.val ∈ SkewLeftBrace.socle (B x.idx) := by rfl

/-- Inclusion $\mathrm{Soc}(S) \subseteq \bigcup_{\alpha \in Y} \mathrm{Soc}(B_\alpha)$. -/
theorem socle_subset_fiberSocle {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) {x : StrongSemilattice ℬ}
    (hx : x ∈ socle (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ)) :
    x.val ∈ SkewLeftBrace.socle (B x.idx) := by
  have h0 := (StrongSemilattice.mem_socle_iff ℬ).mp hx le_rfl; rwa [ℬ.map_refl] at h0

/-- `fiberSocleSet ℬ` is the carrier of an ideal of `StrongSemilattice ℬ` iff the fiber socles
form an invariant family under connecting maps. -/
theorem fiberSocle_isIdeal_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    (∃ I : Ideal (StrongSemilattice ℬ), (I : Set (StrongSemilattice ℬ)) = fiberSocleSet ℬ) ↔
      StrongSemilattice.IsInvariantIdealFamily ℬ (fun α ↦ SkewLeftBrace.socle (B α)) := by
  rw [isInvariantIdealFamily_iff]
  refine ⟨fun ⟨I, hI⟩ α β h a ha ↦ ?_, fun hinv ↦ ?_⟩
  · have haI : (⟨α, a⟩ : StrongSemilattice ℬ) ∈ I := by rw [← SetLike.mem_coe, hI]; exact ha
    have hzI : (⟨β, (0 : B β)⟩ : StrongSemilattice ℬ) ∈ I := by
      rw [← SetLike.mem_coe, hI]; exact zero_mem (SkewLeftBrace.socle (B β))
    have hsum := I.add_mem haI hzI
    rwa [StrongSemilattice.add_of_le h, _root_.add_zero, ← SetLike.mem_coe, hI] at hsum
  · have hinv' := (isInvariantIdealFamily_iff ℬ (fun α ↦ SkewLeftBrace.socle (B α))).mpr hinv
    exact ⟨idealOfInvariantFamily ℬ _ hinv',
      Set.ext fun x ↦ mem_idealOfInvariantFamily_iff ℬ _ hinv' x⟩

/-- Proposition (`soc-ideale`): if `{x | x.val ∈ SkewLeftBrace.socle (B x.idx)}` is an ideal
of `StrongSemilattice ℬ`, then it equals $\mathrm{Soc}(S)$. -/
theorem socle_eq_of_isIdeal {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (hI : ∃ I : Ideal (StrongSemilattice ℬ),
      (I : Set (StrongSemilattice ℬ)) = {x | x.val ∈ SkewLeftBrace.socle (B x.idx)}) :
    (socle (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) : Set (StrongSemilattice ℬ)) =
      {x | x.val ∈ SkewLeftBrace.socle (B x.idx)} := by
  have hinv := (isInvariantIdealFamily_iff ℬ _).mp ((fiberSocle_isIdeal_iff ℬ).mp hI)
  ext x
  refine ⟨fun hx ↦ socle_subset_fiberSocle ℬ hx, fun hx ↦ ?_⟩
  rw [SetLike.mem_coe, StrongSemilattice.mem_socle_iff]
  exact fun _ hle ↦ hinv hle hx

/-- Bundled ideal equality form of `soc-ideale`. -/
theorem socle_eq_ideal_of_coe {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B)
    (I : Ideal (StrongSemilattice ℬ))
    (hI : (I : Set (StrongSemilattice ℬ)) = {x | x.val ∈ SkewLeftBrace.socle (B x.idx)}) :
    I = socle (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) :=
  SetLike.coe_injective (hI.trans (socle_eq_of_isIdeal ℬ ⟨I, hI⟩).symm)

/-- Necessary and sufficient criterion for
$\mathrm{Soc}(S) = \bigcup_\alpha \mathrm{Soc}(B_\alpha)$. -/
theorem socle_eq_fiberSocle_iff {Y : Type*} [SemilatticeInf Y] {B : Y → Type*}
    [∀ α, SkewLeftBrace (B α)] (ℬ : StrongSemilatticeBundle Y B) :
    (socle (StrongSemilattice ℬ) (StrongSemilattice.isDual ℬ) : Set (StrongSemilattice ℬ)) =
      {x | x.val ∈ SkewLeftBrace.socle (B x.idx)} ↔
      StrongSemilattice.IsInvariantIdealFamily ℬ (fun α ↦ SkewLeftBrace.socle (B α)) :=
  ⟨fun h ↦ (fiberSocle_isIdeal_iff ℬ).mp ⟨_, h⟩,
    fun h ↦ socle_eq_of_isIdeal ℬ ((fiberSocle_isIdeal_iff ℬ).mpr h)⟩

/-- Strict inclusion $\mathrm{Soc}(S) \subsetneq \bigcup_{\alpha \in Y} \mathrm{Soc}(B_\alpha)$
for `ExC3Sym3` (`ex_C3_sym3`). -/
theorem exC3Sym3_socle_strict_subset :
    ((socle ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ⊂
        {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.socle (ExC3Sym3Fiber x.idx)}) ∧
      (socle ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ≠
        {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.socle (ExC3Sym3Fiber x.idx)} := by
  have hsub : (socle ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ⊆
      {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.socle (ExC3Sym3Fiber x.idx)} :=
    fun _ hx ↦ socle_subset_fiberSocle exC3Sym3Bundle hx
  obtain ⟨x, hx_soc, hx_not⟩ := ex_C3_sym3.2.2.2.2
  have hssub : (socle ExC3Sym3 (StrongSemilattice.isDual exC3Sym3Bundle) : Set ExC3Sym3) ⊂
      {x : ExC3Sym3 | x.val ∈ SkewLeftBrace.socle (ExC3Sym3Fiber x.idx)} :=
    ⟨hsub, fun h ↦ hx_not (h hx_soc)⟩
  exact ⟨hssub, hssub.ne⟩

end SocleCharacterizations

/-! ### 4. Quotient Congruence, First Isomorphism Theorem (`teo_omo`), and Sharp Repairs -/

section HomomorphismTheorem

/-- `Ideal.con hD I` is idempotent-separating, and `WeakLeftBrace.Ideal.Quotient hD I` is a dual
weak brace with $E(S/I) \simeq_o E(S)$. -/
theorem quotient_con_properties {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : Ideal S) :
    (Ideal.con hD I).IsIdempotentSeparating ∧ IsDual (WeakLeftBrace.Ideal.Quotient hD I) ∧
      Nonempty
        (Semigroup.IdempotentPoset S ≃o
          Semigroup.IdempotentPoset (WeakLeftBrace.Ideal.Quotient hD I)) := by
  refine ⟨fun {e f} he hf hcon ↦ ?_, WeakLeftBrace.Ideal.Quotient.isDual hD I,
    ⟨WeakLeftBrace.Ideal.Quotient.idempotentOrderIso hD I⟩⟩
  have hid := ((Ideal.con_rel_iff hD I).mp hcon).1
  rwa [add_idem_eq_self_of_mul_idem he, add_idem_eq_self_of_mul_idem hf] at hid

/-- Characterization of `WeakLeftBraceHom.ker` (`teo_omo`):
$a \in \ker \phi \iff \exists e \in E(S),\, \phi(a) = \phi(e)$. -/
theorem WeakLeftBraceHom.mem_ker_iff_exists_idem {S T : Type*} [WeakLeftBrace S]
    [WeakLeftBrace T] (f : WeakLeftBraceHom S T) {a : S} :
    a ∈ f.ker ↔ ∃ e ∈ InverseSemigroup.idempotents S, f a = f e := by
  rw [WeakLeftBraceHom.mem_ker]
  refine ⟨fun ha ↦ ⟨AddInverseSemigroup.idem a,
      mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents a),
      by rw [f.map_add_idem, add_idem_eq_self_of_mul_idem ha]⟩,
    fun ⟨e, he, hfa⟩ ↦ by
      rw [hfa, InverseSemigroup.mem_idempotents_iff, ← f.map_mul,
        InverseSemigroup.mem_idempotents_iff.mp he]⟩

/-- Kernel ideal characterization (`teo_omo`): `f.ker` is an ideal of $S$ equal to
$\{a \in S \mid \exists e \in E(S),\, f(a) = f(e)\}$. -/
theorem teo_omo_ker_ideal {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) :
    (f.ker : Set S) = {a : S | ∃ e ∈ InverseSemigroup.idempotents S, f a = f e} ∧
      IsDualWeakBraceIdeal (f.ker : Set S) :=
  ⟨Set.ext fun _ ↦ WeakLeftBraceHom.mem_ker_iff_exists_idem f, Ideal.isDualWeakBraceIdeal_coe f.ker⟩

/-- Additive inverse subsemigroup closure of `Set.range f` (repairing the image claim of
`teo_omo`). -/
theorem isAddInverseSubsemigroup_range {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) : IsAddInverseSubsemigroup (Set.range f) :=
  isAddInverseSubsemigroup_iff.mpr
    ⟨by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, f.map_add a b⟩,
     by rintro _ ⟨a, rfl⟩; exact ⟨-a, f.map_neg a⟩⟩

/-- Multiplicative inverse subsemigroup closure of `Set.range f` (repairing the image claim of
`teo_omo`). -/
theorem isInverseSubsemigroup_range {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) : IsInverseSubsemigroup (Set.range f) :=
  isInverseSubsemigroup_iff.mpr
    ⟨by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, f.map_mul a b⟩,
     by rintro _ ⟨a, rfl⟩; exact ⟨star a, f.map_star a⟩⟩

/-- Wrapper type for `Set.range f`, carrying canonical `WeakLeftBrace` and `IsDual` structures
even when $E(T) \not\subseteq \mathrm{Im}\,f$. -/
@[ext] structure HomRange {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) where
  /-- Underlying element of $T$. -/
  val : T
  /-- Membership witness `val ∈ Set.range f`. -/
  mem : val ∈ Set.range f

namespace HomRange

variable {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T] (f : WeakLeftBraceHom S T)

/-- Equivalence between `HomRange f` and `Set.range f`. -/
def equivRange : HomRange f ≃ Set.range f := ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩,
  fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivRange_apply_val (x : HomRange f) :
    (equivRange f x : T) = x.val := by rfl

/-- Canonical `WeakLeftBrace` instance on `HomRange f`. -/
scoped instance instWeakLeftBrace : WeakLeftBrace (HomRange f) where
  add x y := ⟨x.1 + y.1, (isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_range f)).1 x.2 y.2⟩
  neg x := ⟨-x.1, (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).2 x.2⟩
  sub x y := ⟨x.1 - y.1, AddInverseSemigroup.sub_eq_add_neg x.1 y.1 ▸
    (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).1 x.2
      ((isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).2 y.2)⟩
  mul x y := ⟨x.1 * y.1, (isInverseSubsemigroup_iff.mp
    (isInverseSubsemigroup_range f)).1 x.2 y.2⟩
  star x := ⟨star x.1, (isInverseSubsemigroup_iff.mp (isInverseSubsemigroup_range f)).2 x.2⟩
  add_assoc _ _ _ := HomRange.ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := HomRange.ext (AddInverseSemigroup.sub_eq_add_neg _ _)
  neg_neg _ := HomRange.ext (AddInverseSemigroup.neg_neg _)
  neg_add_rev _ _ := HomRange.ext (AddInverseSemigroup.neg_add_rev _ _)
  add_neg_add_self _ := HomRange.ext (add_neg_add_self _)
  add_comm_of_idempotent {_ _} he hf := HomRange.ext <|
    add_comm_of_idempotent (congrArg val he) (congrArg val hf)
  mul_assoc _ _ _ := HomRange.ext (mul_assoc _ _ _)
  star_involutive _ := HomRange.ext (star_star _)
  star_mul _ _ := HomRange.ext (star_mul _ _)
  mul_star_mul_self _ := HomRange.ext (mul_star_mul_self _)
  comm_of_idempotent {_ _} he hf := HomRange.ext <|
    comm_of_idempotent (congrArg val he) (congrArg val hf)
  mul_add _ _ _ := HomRange.ext (WeakLeftBrace.mul_add _ _ _)
  mul_star_self _ := HomRange.ext (WeakLeftBrace.mul_star_self _)

@[simp, grind =] theorem val_add (x y : HomRange f) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_neg (x : HomRange f) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem val_sub (x y : HomRange f) : (x - y).val = x.val - y.val := by rfl
@[simp, grind =] theorem val_mul (x y : HomRange f) : (x * y).val = x.val * y.val := by rfl
@[simp, grind =] theorem val_star (x : HomRange f) : (star x).val = star x.val := by rfl

/-- Canonical injective inclusion `HomRange f → T`. -/
def subtype : WeakLeftBraceHom (HomRange f) T := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem subtype_apply (x : HomRange f) : subtype f x = x.val := by rfl

/-- Canonical surjective restriction `S → HomRange f`. -/
def rangeRestrict : WeakLeftBraceHom S (HomRange f) where
  toFun a := ⟨f a, ⟨a, rfl⟩⟩
  map_add' _ _ := HomRange.ext (f.map_add _ _)
  map_mul' _ _ := HomRange.ext (f.map_mul _ _)

@[simp, grind =] theorem rangeRestrict_apply_val (a : S) : (rangeRestrict f a).val = f a := by rfl

theorem rangeRestrict_surjective : Function.Surjective (rangeRestrict f) :=
  fun ⟨_, ⟨a, ha⟩⟩ ↦ ⟨a, HomRange.ext ha⟩

/-- When $S$ is dual, `HomRange f` is a dual weak left brace. -/
theorem isDual_of_dom (hDS : IsDual S) : IsDual (HomRange f) :=
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ by
    rcases x with ⟨_, ⟨a, rfl⟩⟩
    exact HomRange.ext <| by
      rw [val_mul, val_star, val_mul, val_star, ← f.map_star, ← f.map_mul, ← f.map_mul,
        hDS.mul_star_eq_star_mul a]

/-- When $T$ is dual, `HomRange f` is a dual weak left brace. -/
theorem isDual_of_cod (hDT : IsDual T) : IsDual (HomRange f) :=
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ HomRange.ext (hDT.mul_star_eq_star_mul x.val)

end HomRange

open scoped HomRange

/-- Direct `WeakLeftBrace` structure on the subtype `Set.range f` (non-instance). -/
@[instance_reducible]
def rangeWeakLeftBrace {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) : WeakLeftBrace (Set.range f) where
  add x y := ⟨x.1 + y.1, (isAddInverseSubsemigroup_iff.mp
    (isAddInverseSubsemigroup_range f)).1 x.2 y.2⟩
  neg x := ⟨-x.1, (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).2 x.2⟩
  sub x y := ⟨x.1 - y.1, AddInverseSemigroup.sub_eq_add_neg x.1 y.1 ▸
    (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).1 x.2
      ((isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).2 y.2)⟩
  mul x y := ⟨x.1 * y.1, (isInverseSubsemigroup_iff.mp
    (isInverseSubsemigroup_range f)).1 x.2 y.2⟩
  star x := ⟨star x.1, (isInverseSubsemigroup_iff.mp (isInverseSubsemigroup_range f)).2 x.2⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := Subtype.ext (AddInverseSemigroup.sub_eq_add_neg _ _)
  neg_neg _ := Subtype.ext (AddInverseSemigroup.neg_neg _)
  neg_add_rev _ _ := Subtype.ext (AddInverseSemigroup.neg_add_rev _ _)
  add_neg_add_self _ := Subtype.ext (add_neg_add_self _)
  add_comm_of_idempotent {_ _} he hf := Subtype.ext <|
    add_comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  star_involutive _ := Subtype.ext (star_star _)
  star_mul _ _ := Subtype.ext (star_mul _ _)
  mul_star_mul_self _ := Subtype.ext (mul_star_mul_self _)
  comm_of_idempotent {_ _} he hf := Subtype.ext <|
    comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf)
  mul_add _ _ _ := Subtype.ext (WeakLeftBrace.mul_add _ _ _)
  mul_star_self _ := Subtype.ext (WeakLeftBrace.mul_star_self _)

/-- `Set.range f` with `rangeWeakLeftBrace f` is dual when $S$ is dual. -/
theorem range_isDual_of_dom {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) :
    let _ := rangeWeakLeftBrace f; IsDual (Set.range f) :=
  let _ := rangeWeakLeftBrace f
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ by
    rcases x with ⟨_, ⟨a, rfl⟩⟩
    exact Subtype.ext <| by
      change f a * star (f a) = star (f a) * f a
      rw [← f.map_star, ← f.map_mul, ← f.map_mul, hDS.mul_star_eq_star_mul a]

/-- `Set.range f` with `rangeWeakLeftBrace f` is dual when $T$ is dual. -/
theorem range_isDual_of_cod {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDT : IsDual T) (f : WeakLeftBraceHom S T) :
    let _ := rangeWeakLeftBrace f; IsDual (Set.range f) :=
  let _ := rangeWeakLeftBrace f
  isDual_iff_mul_star_eq_star_mul.mpr fun x ↦ Subtype.ext (hDT.mul_star_eq_star_mul x.1)

/-- Sharp criterion for `Set.range f` to be the carrier of a `WeakSubbrace T` (repairing the
image claim of `teo_omo`): `idempotents T ⊆ Set.range f`. -/
theorem range_eq_weakSubbrace_iff {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) :
    (∃ H : WeakSubbrace T, (H : Set T) = Set.range f) ↔
      InverseSemigroup.idempotents T ⊆ Set.range f :=
  ⟨fun ⟨H, hH⟩ ↦ hH ▸ H.idempotents_subset, fun hid ↦
    ⟨⟨Set.range f, hid,
      (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).1,
      (isAddInverseSubsemigroup_iff.mp (isAddInverseSubsemigroup_range f)).2,
      (isInverseSubsemigroup_iff.mp (isInverseSubsemigroup_range f)).1,
      (isInverseSubsemigroup_iff.mp (isInverseSubsemigroup_range f)).2⟩, rfl⟩⟩

/-- The canonical factorization map $\widetilde{\phi} : S / \ker \phi \to T$ (`teo_omo`). -/
def teo_omo_lift {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T] (hDS : IsDual S)
    (f : WeakLeftBraceHom S T) :
    WeakLeftBraceHom (WeakLeftBrace.Ideal.Quotient hDS f.ker) T :=
  WeakLeftBrace.Ideal.Quotient.lift hDS f.ker f le_rfl

@[simp, grind =] theorem teo_omo_lift_mk {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) (a : S) :
    teo_omo_lift hDS f (WeakLeftBrace.Ideal.Quotient.mk hDS f.ker a) = f a :=
  WeakLeftBrace.Ideal.Quotient.lift_mk hDS f.ker f le_rfl a

/-- Commutative diagram $\widetilde{\phi} \circ \chi = \phi$ (`teo_omo`). -/
theorem teo_omo_lift_comp_mk {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) :
    (teo_omo_lift hDS f).comp (WeakLeftBrace.Ideal.Quotient.mk hDS f.ker) = f :=
  DFunLike.ext _ _ fun a ↦ by rw [WeakLeftBraceHom.comp_apply, teo_omo_lift_mk]

/-- Image equality $\mathrm{Im}\,\widetilde{\phi} = \mathrm{Im}\,\phi$ (`teo_omo`). -/
theorem teo_omo_lift_range {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) :
    Set.range (teo_omo_lift hDS f) = Set.range f := by
  ext y
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hDS f.ker q
    exact ⟨a, (teo_omo_lift_mk hDS f a).symm.trans hq⟩
  · exact ⟨WeakLeftBrace.Ideal.Quotient.mk hDS f.ker a, (teo_omo_lift_mk hDS f a).trans ha⟩

private theorem lift_injective_iff {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (I : Ideal S) (f : WeakLeftBraceHom S T) (hf : I ≤ f.ker) :
    Function.Injective (WeakLeftBrace.Ideal.Quotient.lift hDS I f hf) ↔ f.ker ≤ I ∧
      ∀ e₁ ∈ InverseSemigroup.idempotents S, ∀ e₂ ∈ InverseSemigroup.idempotents S,
        f e₁ = f e₂ → e₁ = e₂ := by
  let g := WeakLeftBrace.Ideal.Quotient.lift hDS I f hf
  refine ⟨fun hinj ↦ ⟨fun a ha ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩, fun ⟨hker, hid⟩ x y hxy ↦ ?_⟩
  · rw [WeakLeftBraceHom.mem_ker] at ha
    have hfeq : g (WeakLeftBrace.Ideal.Quotient.mk hDS I (AddInverseSemigroup.idem a)) =
        g (WeakLeftBrace.Ideal.Quotient.mk hDS I a) := by
      dsimp [g]
      rw [WeakLeftBrace.Ideal.Quotient.lift_mk, WeakLeftBrace.Ideal.Quotient.lift_mk,
        f.map_add_idem, add_idem_eq_self_of_mul_idem ha]
    have hmem := ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDS I).mp (hinj hfeq)).2
    rwa [neg_idem, idem_add_self] at hmem
  · have hgeq : g (WeakLeftBrace.Ideal.Quotient.mk hDS I e₁) =
        g (WeakLeftBrace.Ideal.Quotient.mk hDS I e₂) := by
      dsimp [g]; rwa [WeakLeftBrace.Ideal.Quotient.lift_mk, WeakLeftBrace.Ideal.Quotient.lift_mk]
    have hidem := ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDS I).mp (hinj hgeq)).1
    rwa [add_idem_eq_self_of_mul_idem he₁, add_idem_eq_self_of_mul_idem he₂] at hidem
  · obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hDS I x
    obtain ⟨b, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hDS I y
    have hfab : f a = f b := by simpa only [WeakLeftBrace.Ideal.Quotient.lift_mk] using hxy
    have ha := mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents a)
    have hb := mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents b)
    have hsub : -a + b ∈ f.ker := by
      rw [WeakLeftBraceHom.mem_ker, f.map_add, f.map_neg, hfab, ← idem_eq_neg_add]
      exact mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents (f b))
    exact (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDS I).mpr
      ⟨hid _ ha _ hb (by rw [f.map_add_idem, f.map_add_idem, hfab]), hker hsub⟩

/-- Injectivity characterization for $\widetilde{\phi}$: injective iff $f$ separates
idempotents on $E(S)$. -/
theorem teo_omo_lift_injective_iff {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) :
    Function.Injective (teo_omo_lift hDS f) ↔
      ∀ e₁ ∈ InverseSemigroup.idempotents S, ∀ e₂ ∈ InverseSemigroup.idempotents S,
        f e₁ = f e₂ → e₁ = e₂ := by
  simpa [teo_omo_lift, le_rfl] using lift_injective_iff hDS f.ker f le_rfl

/-- Sharp factorization repair for `teo_omo`: `tildePhi` always exists with `tildePhi ∘ mk = f`
and `Set.range tildePhi = Set.range f`, and `tildePhi` is injective iff $f$ is injective on
$E(S)$. -/
theorem teo_omo_factorization {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T) :
    ∃ tildePhi : WeakLeftBraceHom (WeakLeftBrace.Ideal.Quotient hDS f.ker) T,
      (tildePhi ∘ WeakLeftBrace.Ideal.Quotient.mk hDS f.ker = f) ∧
      Set.range tildePhi = Set.range f ∧
      (Function.Injective tildePhi ↔
        ∀ e₁ ∈ InverseSemigroup.idempotents S, ∀ e₂ ∈ InverseSemigroup.idempotents S,
          f e₁ = f e₂ → e₁ = e₂) :=
  ⟨teo_omo_lift hDS f, funext fun a ↦ teo_omo_lift_mk hDS f a,
    teo_omo_lift_range hDS f, teo_omo_lift_injective_iff hDS f⟩

private noncomputable def quotientEquivOfKerIdemSurj {S T : Type*} [WeakLeftBrace S]
    [WeakLeftBrace T] (hDS : IsDual S) (I : Ideal S) (f : WeakLeftBraceHom S T) (hI : I = f.ker)
    (hid : ∀ e₁ ∈ InverseSemigroup.idempotents S, ∀ e₂ ∈ InverseSemigroup.idempotents S,
      f e₁ = f e₂ → e₁ = e₂) (hsurj : Function.Surjective f) :
    WeakLeftBraceEquiv (WeakLeftBrace.Ideal.Quotient hDS I) T :=
  { toEquiv := Equiv.ofBijective (WeakLeftBrace.Ideal.Quotient.lift hDS I f hI.le)
      ⟨(lift_injective_iff hDS I f hI.le).mpr ⟨hI.symm.le, hid⟩,
        fun y ↦ let ⟨a, ha⟩ := hsurj y
          ⟨WeakLeftBrace.Ideal.Quotient.mk hDS I a,
            (WeakLeftBrace.Ideal.Quotient.lift_mk hDS I f hI.le a).trans ha⟩⟩
    map_add' := (WeakLeftBrace.Ideal.Quotient.lift hDS I f hI.le).map_add
    map_mul' := (WeakLeftBrace.Ideal.Quotient.lift hDS I f hI.le).map_mul }

/-- When $f : S \to T$ separates idempotents on $E(S)$, $S / \ker f \simeq \mathrm{Im}\,f$. -/
noncomputable def quotientKerEquivHomRange {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (hDS : IsDual S) (f : WeakLeftBraceHom S T)
    (hid : ∀ e₁ ∈ InverseSemigroup.idempotents S, ∀ e₂ ∈ InverseSemigroup.idempotents S,
      f e₁ = f e₂ → e₁ = e₂) :
    WeakLeftBraceEquiv (WeakLeftBrace.Ideal.Quotient hDS f.ker) (HomRange f) :=
  quotientEquivOfKerIdemSurj hDS f.ker (HomRange.rangeRestrict f)
    (WeakLeftBrace.Ideal.ext fun a ↦ by
      rw [WeakLeftBraceHom.mem_ker, WeakLeftBraceHom.mem_ker, InverseSemigroup.mem_idempotents_iff,
        InverseSemigroup.mem_idempotents_iff, HomRange.ext_iff, HomRange.val_mul,
        HomRange.rangeRestrict_apply_val])
    (fun e₁ he₁ e₂ he₂ heq ↦ hid e₁ he₁ e₂ he₂ (congrArg HomRange.val heq))
    (HomRange.rangeRestrict_surjective f)

/-- Canonical `InverseSemigroup` structure on `PUnit`. -/
@[instance_reducible]
def punitInverseSemigroup : InverseSemigroup PUnit where
  mul _ _ := PUnit.unit; mul_assoc _ _ _ := rfl; star _ := PUnit.unit
  star_involutive _ := rfl; star_mul _ _ := rfl; mul_star_mul_self _ := rfl
  comm_of_idempotent _ _ := rfl

/-- `PUnit` under `punitInverseSemigroup` is a Clifford semigroup. -/
theorem punit_isClifford :
    let _ := punitInverseSemigroup; Semigroup.IsCliffordSemigroup PUnit :=
  let _ := punitInverseSemigroup; Semigroup.isCliffordSemigroup_iff.mpr fun _ _ _ ↦ rfl

/-- Canonical `InverseSemigroup` structure on `Bool` given by boolean conjunction (`&&`). -/
@[instance_reducible]
def boolMeetInverseSemigroup : InverseSemigroup Bool where
  mul := (· && ·); mul_assoc := Bool.and_assoc; star x := x; star_involutive _ := rfl
  star_mul := Bool.and_comm; mul_star_mul_self a := by cases a <;> rfl
  comm_of_idempotent {e f} _ _ := Bool.and_comm e f

/-- `Bool` under `boolMeetInverseSemigroup` is a Clifford semigroup. -/
theorem boolMeet_isClifford :
    let _ := boolMeetInverseSemigroup; Semigroup.IsCliffordSemigroup Bool :=
  let _ := boolMeetInverseSemigroup
  Semigroup.isCliffordSemigroup_iff.mpr fun e _ x ↦ Bool.and_comm e x

/-- Counterexample showing the image claim of `teo_omo` fails without full idempotent inclusion:
for $S = \mathrm{TrivialWeakLeftBrace}\,\mathrm{PUnit}$,
$T = \mathrm{TrivialWeakLeftBrace}\,\mathrm{Bool}$, and $f(*) = \mathrm{false}$,
$\mathrm{Im}\,f$ omits `⟨true⟩ ∈ E(T)` and hence is not a `WeakSubbrace T`. -/
theorem teo_omo_part1_counterexample :
    let _ : InverseSemigroup PUnit := punitInverseSemigroup
    let _ : InverseSemigroup Bool := boolMeetInverseSemigroup
    let _ : WeakLeftBrace (TrivialWeakLeftBrace PUnit) :=
      TrivialWeakLeftBrace.weakLeftBrace punit_isClifford
    let _ : WeakLeftBrace (TrivialWeakLeftBrace Bool) :=
      TrivialWeakLeftBrace.weakLeftBrace boolMeet_isClifford
    ∃ f : WeakLeftBraceHom (TrivialWeakLeftBrace PUnit) (TrivialWeakLeftBrace Bool),
      f ⟨PUnit.unit⟩ = ⟨false⟩ ∧
      IsDual (TrivialWeakLeftBrace PUnit) ∧ IsDual (TrivialWeakLeftBrace Bool) ∧
      ¬ ∃ H : WeakSubbrace (TrivialWeakLeftBrace Bool),
        (H : Set (TrivialWeakLeftBrace Bool)) = Set.range f := by
  let _ : InverseSemigroup PUnit := punitInverseSemigroup
  let _ : InverseSemigroup Bool := boolMeetInverseSemigroup
  let _ : WeakLeftBrace (TrivialWeakLeftBrace PUnit) :=
    TrivialWeakLeftBrace.weakLeftBrace punit_isClifford
  let _ : WeakLeftBrace (TrivialWeakLeftBrace Bool) :=
    TrivialWeakLeftBrace.weakLeftBrace boolMeet_isClifford
  let f : WeakLeftBraceHom (TrivialWeakLeftBrace PUnit) (TrivialWeakLeftBrace Bool) :=
    ⟨⟨fun _ ↦ ⟨false⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨f, rfl, TrivialWeakLeftBrace.isDual punit_isClifford,
    TrivialWeakLeftBrace.isDual boolMeet_isClifford, fun ⟨H, hH⟩ ↦ ?_⟩
  have hmem : (⟨true⟩ : TrivialWeakLeftBrace Bool) ∈ Set.range f :=
    hH ▸ H.idempotent_mem
      (rfl : (⟨true⟩ : TrivialWeakLeftBrace Bool) ∈ InverseSemigroup.idempotents _)
  rcases hmem with ⟨_, hEq⟩
  exact Bool.false_ne_true (congrArg TrivialWeakLeftBrace.val hEq)

/-- Counterexample showing the quotient map $\widetilde{\phi} : S / \ker f \to T$ of `teo_omo`
need not be injective: for $S = \mathrm{TrivialWeakLeftBrace}\,\mathrm{Bool}$,
$T = \mathrm{TrivialWeakLeftBrace}\,\mathrm{PUnit}$, and constant $f$, no injective
homomorphism $S / \ker f \to T$ exists. -/
theorem teo_omo_part3_counterexample :
    let _ : InverseSemigroup Bool := boolMeetInverseSemigroup
    let _ : InverseSemigroup PUnit := punitInverseSemigroup
    let _ : WeakLeftBrace (TrivialWeakLeftBrace Bool) :=
      TrivialWeakLeftBrace.weakLeftBrace boolMeet_isClifford
    let _ : WeakLeftBrace (TrivialWeakLeftBrace PUnit) :=
      TrivialWeakLeftBrace.weakLeftBrace punit_isClifford
    let hDS : IsDual (TrivialWeakLeftBrace Bool) := TrivialWeakLeftBrace.isDual boolMeet_isClifford
    ∃ f : WeakLeftBraceHom (TrivialWeakLeftBrace Bool) (TrivialWeakLeftBrace PUnit),
      IsDual (TrivialWeakLeftBrace PUnit) ∧
      ¬ ∃ g : WeakLeftBraceHom (WeakLeftBrace.Ideal.Quotient hDS f.ker)
          (TrivialWeakLeftBrace PUnit),
        Function.Injective g := by
  let _ : InverseSemigroup Bool := boolMeetInverseSemigroup
  let _ : InverseSemigroup PUnit := punitInverseSemigroup
  let _ : WeakLeftBrace (TrivialWeakLeftBrace Bool) :=
    TrivialWeakLeftBrace.weakLeftBrace boolMeet_isClifford
  let _ : WeakLeftBrace (TrivialWeakLeftBrace PUnit) :=
    TrivialWeakLeftBrace.weakLeftBrace punit_isClifford
  let hDS : IsDual (TrivialWeakLeftBrace Bool) := TrivialWeakLeftBrace.isDual boolMeet_isClifford
  let f : WeakLeftBraceHom (TrivialWeakLeftBrace Bool) (TrivialWeakLeftBrace PUnit) :=
    ⟨⟨fun _ ↦ ⟨PUnit.unit⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨f, TrivialWeakLeftBrace.isDual punit_isClifford, fun ⟨g, hg⟩ ↦ ?_⟩
  have hid := ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDS f.ker).mp
    (hg (TrivialWeakLeftBrace.ext rfl :
      g (WeakLeftBrace.Ideal.Quotient.mk hDS f.ker ⟨false⟩) =
        g (WeakLeftBrace.Ideal.Quotient.mk hDS f.ker ⟨true⟩)))).1
  have hval := congrArg TrivialWeakLeftBrace.val hid
  rw [AddInverseSemigroup.idem_def, AddInverseSemigroup.idem_def,
    TrivialWeakLeftBrace.val_sub, TrivialWeakLeftBrace.val_sub] at hval
  exact Bool.false_ne_true hval

end HomomorphismTheorem

/-! ### 5. Second, Third, and Correspondence Isomorphism Theorems -/

section HomomorphismCorollaries

/-- Preimage ideal `idealComap f J` of an ideal `J` along a weak left brace homomorphism `f`. -/
def idealComap {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (J : Ideal T) : Ideal S :=
  idealComapAux f J

@[simp, grind =] theorem mem_idealComap {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    (f : WeakLeftBraceHom S T) (J : Ideal T) {a : S} :
    a ∈ idealComap f J ↔ f a ∈ J := by rfl

/-- Forward image ideal `idealMap hf I` of an ideal `I` along a surjective homomorphism `f`. -/
def idealMap {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    {f : WeakLeftBraceHom S T} (hf : Function.Surjective f) (I : Ideal S) : Ideal T where
  carrier := f '' (I : Set S)
  idempotents_subset' e he := by
    obtain ⟨a, ha⟩ := hf e
    refine ⟨AddInverseSemigroup.idem a,
      I.idempotent_mem (mem_add_idempotents_iff_mem_mul_idempotents.mp
        (idem_mem_idempotents a)), ?_⟩
    rw [f.map_add_idem, ha, add_idem_eq_self_of_mul_idem he]
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, f.map_add a b⟩
  neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, f.map_neg a⟩
  lambda_mem' := by
    rintro b _ ⟨x, hx, rfl⟩; obtain ⟨a, rfl⟩ := hf b
    exact ⟨lambdaFun a x, I.lambdaFun_mem a hx, f.map_lambdaFun a x⟩
  add_normal' := by
    rintro b _ ⟨x, hx, rfl⟩; obtain ⟨a, rfl⟩ := hf b
    exact ⟨-a + x + a, I.add_conj_mem hx a, by rw [f.map_add, f.map_add, f.map_neg]⟩
  mul_normal' := by
    rintro b _ ⟨x, hx, rfl⟩; obtain ⟨a, rfl⟩ := hf b
    exact ⟨star a * x * a, I.mul_conj_mem hx a, by rw [f.map_mul, f.map_mul, f.map_star]⟩

@[simp, grind =] theorem mem_idealMap {S T : Type*} [WeakLeftBrace S] [WeakLeftBrace T]
    {f : WeakLeftBraceHom S T} (hf : Function.Surjective f) (I : Ideal S) {b : T} :
    b ∈ idealMap hf I ↔ ∃ a ∈ I, f a = b := by rfl

private lemma swap_ideal_weakSubbrace_add {S : Type*} [WeakLeftBrace S] (I : Ideal S)
    (H : WeakSubbrace S) {h u : S} (hh : h ∈ H) (hu : u ∈ I) :
    h + u ∈ (I : Set S) + (H : Set S) := by
  have heq : (h + u - h) + h = h + u := by
    rw [AddInverseSemigroup.sub_eq_add_neg, add_assoc, ← idem_eq_neg_add,
      add_assoc, ← add_idem_comm_elt h u, ← add_assoc, add_idem_self]
  exact Set.mem_add.mpr ⟨h + u - h, AddInverseSemigroup.sub_eq_add_neg (h + u) h ▸
    I.conj_add_mem h hu, h, hh, heq⟩

private lemma ideal_add_weakSubbrace_comm {S : Type*} [WeakLeftBrace S] (I : Ideal S)
    (H : WeakSubbrace S) : (I : Set S) + (H : Set S) = (H : Set S) + (I : Set S) := by
  ext x; simp only [Set.mem_add]
  refine ⟨fun ⟨u, hu, h, hh, hEq⟩ ↦ ⟨h, hh, -h + u + h, I.add_conj_mem hu h, ?_⟩,
    fun ⟨h, hh, u, hu, hEq⟩ ↦ ?_⟩
  · rw [add_assoc (-h) u h, ← add_assoc h (-h) (u + h), ← idem_eq_add_neg,
      ← add_assoc, add_idem_comm_elt h u, add_assoc, idem_add_self, hEq]
  · obtain ⟨u', hu', h', hh', hsw⟩ := Set.mem_add.mp (swap_ideal_weakSubbrace_add I H hh hu)
    exact ⟨u', hu', h', hh', hsw.trans hEq⟩

private lemma weakSubbrace_add_ideal_eq_mul {S : Type*} [WeakLeftBrace S] (I : Ideal S)
    (H : WeakSubbrace S) : (H : Set S) + (I : Set S) = (H : Set S) * (I : Set S) := by
  ext x; simp only [Set.mem_add, Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨h, hh, u, hu, hx⟩ ↦ ⟨h, hh, lambdaFun (star h) u, I.lambdaFun_mem (star h) hu,
      hx ▸ (add_eq_mul_lambdaFun_star h u).symm⟩,
    fun ⟨h, hh, u, hu, hx⟩ ↦ ⟨h, hh, lambdaFun h u, I.lambdaFun_mem h hu,
      hx ▸ (mul_eq_add_lambdaFun h u).symm⟩⟩

private lemma ideal_mul_weakSubbrace_comm {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) : (I : Set S) * (H : Set S) = (H : Set S) * (I : Set S) := by
  ext x; simp only [Set.mem_mul, SetLike.mem_coe]
  refine ⟨fun ⟨u, hu, h, hh, hx⟩ ↦ ⟨h, hh, star h * u * h, I.mul_conj_mem hu h, ?_⟩,
    fun ⟨h, hh, u, hu, hx⟩ ↦ ⟨h * u * star h, I.conj_mul_mem h hu, h, hh, ?_⟩⟩
  · rw [← hx, ← mul_assoc h (star h * u) h, ← mul_assoc h (star h) u,
      ← InverseSemigroup.idem_def h, ← idem_eq_mul_star_self, hD.idem_comm h u,
      mul_assoc u _ h, WeakLeftBrace.idem_mul_self]
  · rw [← hx, mul_assoc (h * u) (star h) h, ← hD.idem_eq_star_mul,
      mul_assoc h u (AddInverseSemigroup.idem h), ← hD.idem_comm h u, ← mul_assoc h,
      hD.mul_idem_self]

/-- The weak sub-brace `sumWeakSubbrace hD I H` with carrier $(I : \mathrm{Set}\, S) + H$. -/
def sumWeakSubbrace {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : Ideal S)
    (H : WeakSubbrace S) : WeakSubbrace S where
  carrier := (I : Set S) + (H : Set S)
  idempotents_subset' e he := Set.mem_add.mpr ⟨e, I.idempotent_mem he, e, H.idempotent_mem he,
    AddInverseSemigroup.mem_idempotents_iff.mp (mem_add_idempotents_iff_mem_mul_idempotents.mpr he)⟩
  add_mem' {_ _} hx hy := by
    obtain ⟨u₁, hu₁, h₁, hh₁, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u₂, hu₂, h₂, hh₂, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨u', hu', h', hh', hsw⟩ := Set.mem_add.mp (swap_ideal_weakSubbrace_add I H hh₁ hu₂)
    exact Set.mem_add.mpr ⟨u₁ + u', I.add_mem hu₁ hu', h' + h₂, H.add_mem hh' hh₂,
      by simp only [add_assoc]; rw [← add_assoc u', hsw]; simp only [add_assoc]⟩
  neg_mem' {_} hx := by
    obtain ⟨u, hu, h, hh, rfl⟩ := Set.mem_add.mp hx
    rw [AddInverseSemigroup.neg_add_rev, ideal_add_weakSubbrace_comm I H]
    exact Set.mem_add.mpr ⟨-h, H.neg_mem hh, -u, I.neg_mem hu, rfl⟩
  mul_mem' {_ _} hx hy := by
    have heq : (I : Set S) + (H : Set S) = (I : Set S) * (H : Set S) :=
      (ideal_add_weakSubbrace_comm I H).trans
        ((weakSubbrace_add_ideal_eq_mul I H).trans (ideal_mul_weakSubbrace_comm hD I H).symm)
    rw [heq] at hx hy ⊢
    obtain ⟨u₁, hu₁, h₁, hh₁, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨u₂, hu₂, h₂, hh₂, rfl⟩ := Set.mem_mul.mp hy
    have hsw : h₁ * u₂ ∈ (I : Set S) * (H : Set S) := by
      rw [ideal_mul_weakSubbrace_comm hD I H]; exact Set.mul_mem_mul hh₁ hu₂
    obtain ⟨u', hu', h', hh', hmul⟩ := Set.mem_mul.mp hsw
    exact Set.mem_mul.mpr ⟨u₁ * u', I.mul_mem hu₁ hu', h' * h₂, H.mul_mem hh' hh₂,
      by simp only [mul_assoc]; rw [← mul_assoc u', hmul]; simp only [mul_assoc]⟩
  star_mem' {_} hx := by
    have heq : (I : Set S) + (H : Set S) = (I : Set S) * (H : Set S) :=
      (ideal_add_weakSubbrace_comm I H).trans
        ((weakSubbrace_add_ideal_eq_mul I H).trans (ideal_mul_weakSubbrace_comm hD I H).symm)
    rw [heq] at hx ⊢
    obtain ⟨u, hu, h, hh, rfl⟩ := Set.mem_mul.mp hx
    rw [star_mul, ideal_mul_weakSubbrace_comm hD I H]
    exact Set.mul_mem_mul (H.star_mem hh) (I.star_mem hu)

@[simp, grind =] theorem coe_sumWeakSubbrace {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) :
    (sumWeakSubbrace hD I H : Set S) = (I : Set S) + (H : Set S) := by rfl

@[simp, grind =] theorem mem_sumWeakSubbrace {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) {a : S} :
    a ∈ sumWeakSubbrace hD I H ↔ a ∈ (I : Set S) + (H : Set S) := by rfl

/-- Equality of additive and multiplicative forms $(I : \mathrm{Set}\, S) + H = I \cdot H$ for
`sumWeakSubbrace hD I H`. -/
theorem coe_sumWeakSubbrace_eq_mul {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) :
    (sumWeakSubbrace hD I H : Set S) = (I : Set S) * (H : Set S) :=
  (coe_sumWeakSubbrace hD I H).trans <| (ideal_add_weakSubbrace_comm I H).trans
    ((weakSubbrace_add_ideal_eq_mul I H).trans (ideal_mul_weakSubbrace_comm hD I H).symm)

/-- In a dual weak left brace $S$, `sumWeakSubbrace hD I H` is a dual weak sub-brace. -/
theorem sumWeakSubbrace_isDual {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) : IsDual (sumWeakSubbrace hD I H) :=
  WeakSubbrace.isDual_subtype hD (sumWeakSubbrace hD I H)

/-- Every element of `H` lies in `sumWeakSubbrace hD I H`. -/
theorem mem_sumWeakSubbrace_of_mem_right {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) {h : S} (hh : h ∈ H) :
    h ∈ sumWeakSubbrace hD I H :=
  (mem_sumWeakSubbrace hD I H).mpr <| Set.mem_add.mpr ⟨AddInverseSemigroup.idem h,
    I.idempotent_mem (mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents h)),
    h, hh, idem_add_self h⟩

/-- Every element of `I` lies in `sumWeakSubbrace hD I H`. -/
theorem mem_sumWeakSubbrace_of_mem_left {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) {u : S} (hu : u ∈ I) :
    u ∈ sumWeakSubbrace hD I H :=
  (mem_sumWeakSubbrace hD I H).mpr <| Set.mem_add.mpr ⟨u, hu, AddInverseSemigroup.idem u,
    H.idempotent_mem (mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents u)),
    add_idem_self u⟩

/-- The ideal $I$ viewed as an ideal of `sumWeakSubbrace hD I H`. -/
def idealComapSum {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : Ideal S)
    (H : WeakSubbrace S) : Ideal (sumWeakSubbrace hD I H) :=
  idealComap (sumWeakSubbrace hD I H).subtype I

@[simp, grind =] theorem mem_idealComapSum {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) {x : sumWeakSubbrace hD I H} :
    x ∈ idealComapSum hD I H ↔ x.1 ∈ I := by
  rw [idealComapSum, mem_idealComap, WeakSubbrace.subtype_apply]

/-- The ideal $I \cap H$ viewed as an ideal of $H$ via `idealComap H.subtype`. -/
def idealInterWeakSubbrace {S : Type*} [WeakLeftBrace S] (I : Ideal S) (H : WeakSubbrace S) :
    Ideal H :=
  idealComap H.subtype I

@[simp, grind =] theorem mem_idealInterWeakSubbrace {S : Type*} [WeakLeftBrace S] (I : Ideal S)
    (H : WeakSubbrace S) {x : H} : x ∈ idealInterWeakSubbrace I H ↔ x.1 ∈ I := by
  rw [idealInterWeakSubbrace, mem_idealComap, WeakSubbrace.subtype_apply]

/-- Second Isomorphism Theorem for dual weak braces:
$H / (I \cap H) \simeq (I + H) / I$. -/
noncomputable def secondIsoTheorem {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : Ideal S)
    (H : WeakSubbrace S) :
    WeakLeftBraceEquiv
      (WeakLeftBrace.Ideal.Quotient (WeakSubbrace.isDual_subtype hD H)
        (idealInterWeakSubbrace I H))
      (WeakLeftBrace.Ideal.Quotient (WeakSubbrace.isDual_subtype hD (sumWeakSubbrace hD I H))
        (idealComapSum hD I H)) :=
  let hDH := WeakSubbrace.isDual_subtype hD H
  let hDSum := WeakSubbrace.isDual_subtype hD (sumWeakSubbrace hD I H)
  let I_H := idealInterWeakSubbrace I H
  let I_sum := idealComapSum hD I H
  let inc : WeakLeftBraceHom H (sumWeakSubbrace hD I H) :=
    ⟨⟨fun x ↦ ⟨x.1, mem_sumWeakSubbrace_of_mem_right hD I H x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let φ : WeakLeftBraceHom H (WeakLeftBrace.Ideal.Quotient hDSum I_sum) :=
    (WeakLeftBrace.Ideal.Quotient.mk hDSum I_sum).comp inc
  quotientEquivOfKerIdemSurj hDH I_H φ
    (WeakLeftBrace.Ideal.ext fun x ↦ by
      rw [WeakLeftBraceHom.mem_ker, WeakLeftBraceHom.comp_apply,
        ← WeakLeftBraceHom.mem_ker (WeakLeftBrace.Ideal.Quotient.mk hDSum I_sum),
        WeakLeftBrace.Ideal.Quotient.ker_mk]
      dsimp only [I_H, I_sum, inc]
      rw [mem_idealInterWeakSubbrace, mem_idealComapSum]; exact Iff.rfl)
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      dsimp only [φ] at heq
      rw [WeakLeftBraceHom.comp_apply, WeakLeftBraceHom.comp_apply] at heq
      have hval := congrArg Subtype.val
        ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDSum I_sum).mp heq).1
      have he1S : e₁.1 ∈ InverseSemigroup.idempotents S := by
        simpa [InverseSemigroup.mem_idempotents_iff] using
          congrArg Subtype.val (InverseSemigroup.mem_idempotents_iff.mp he₁)
      have he2S : e₂.1 ∈ InverseSemigroup.idempotents S := by
        simpa [InverseSemigroup.mem_idempotents_iff] using
          congrArg Subtype.val (InverseSemigroup.mem_idempotents_iff.mp he₂)
      change AddInverseSemigroup.idem e₁.1 = AddInverseSemigroup.idem e₂.1 at hval
      rw [add_idem_eq_self_of_mul_idem he1S, add_idem_eq_self_of_mul_idem he2S] at hval
      exact Subtype.ext hval)
    (fun q ↦ by
      obtain ⟨z, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hDSum I_sum q
      obtain ⟨u, hu, h, hh, hz⟩ := Set.mem_add.mp ((mem_sumWeakSubbrace hD I H).mp z.2)
      have h'_mem : AddInverseSemigroup.idem u + h ∈ H := H.add_mem (H.idempotent_mem
        (mem_add_idempotents_iff_mem_mul_idempotents.mp (idem_mem_idempotents u))) hh
      refine ⟨⟨AddInverseSemigroup.idem u + h, h'_mem⟩, ?_⟩
      dsimp only [φ]
      rw [WeakLeftBraceHom.comp_apply]
      refine (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hDSum I_sum).mpr ⟨Subtype.ext ?_, ?_⟩
      · change AddInverseSemigroup.idem (AddInverseSemigroup.idem u + h) =
          AddInverseSemigroup.idem z.1
        rw [← hz, idem_add, idem_add, AddInverseSemigroup.idem_idem]
      · dsimp only [I_sum]; rw [mem_idealComapSum]
        change -(AddInverseSemigroup.idem u + h) + z.1 ∈ I
        rw [← hz, AddInverseSemigroup.neg_add_rev, neg_idem,
          add_assoc (-h) (AddInverseSemigroup.idem u) (u + h),
          ← add_assoc (AddInverseSemigroup.idem u) u h, idem_add_self, ← add_assoc]
        exact I.add_conj_mem hu h)

@[simp, grind =] theorem secondIsoTheorem_mk {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    (I : Ideal S) (H : WeakSubbrace S) (x : H) :
    secondIsoTheorem hD I H
        (WeakLeftBrace.Ideal.Quotient.mk (WeakSubbrace.isDual_subtype hD H)
          (idealInterWeakSubbrace I H) x) =
      WeakLeftBrace.Ideal.Quotient.mk
        (WeakSubbrace.isDual_subtype hD (sumWeakSubbrace hD I H)) (idealComapSum hD I H)
        ⟨x.1, mem_sumWeakSubbrace_of_mem_right hD I H x.2⟩ := by
  dsimp only [secondIsoTheorem, quotientEquivOfKerIdemSurj]
  change WeakLeftBrace.Ideal.Quotient.lift _ _ _ _ (WeakLeftBrace.Ideal.Quotient.mk _ _ x) = _
  rw [WeakLeftBrace.Ideal.Quotient.lift_mk, WeakLeftBraceHom.comp_apply]
  rfl

/-- Image $I / J$ of an ideal $I$ inside $S / J$. -/
def idealMapQuotient {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (J I : Ideal S) :
    Ideal (WeakLeftBrace.Ideal.Quotient hD J) :=
  idealMap (WeakLeftBrace.Ideal.Quotient.mk_surjective hD J) I

@[simp, grind =] theorem mem_idealMapQuotient_of_le {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) {J I : Ideal S} (hJI : J ≤ I) (a : S) :
    WeakLeftBrace.Ideal.Quotient.mk hD J a ∈ idealMapQuotient hD J I ↔ a ∈ I := by
  rw [idealMapQuotient, mem_idealMap]
  refine ⟨fun ⟨b, hb, hba⟩ ↦ ?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have hmk := (WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD J).mp hba
  have heq : b + (-b + a) = a := by rw [← add_assoc, ← idem_eq_add_neg, hmk.1, idem_add_self]
  exact heq ▸ I.add_mem hb (hJI hmk.2)

/-- Third Isomorphism Theorem for dual weak braces: $(S / J) / (I / J) \simeq S / I$. -/
noncomputable def thirdIsoTheorem {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {J I : Ideal S} (hJI : J ≤ I) :
    WeakLeftBraceEquiv
      (WeakLeftBrace.Ideal.Quotient (WeakLeftBrace.Ideal.Quotient.isDual hD J)
        (idealMapQuotient hD J I))
      (WeakLeftBrace.Ideal.Quotient hD I) :=
  let qJ := WeakLeftBrace.Ideal.Quotient.mk hD J
  let qI := WeakLeftBrace.Ideal.Quotient.mk hD I
  let ψ := WeakLeftBrace.Ideal.Quotient.lift hD J qI
    (by rw [WeakLeftBrace.Ideal.Quotient.ker_mk]; exact hJI)
  quotientEquivOfKerIdemSurj (WeakLeftBrace.Ideal.Quotient.isDual hD J) (idealMapQuotient hD J I) ψ
    (WeakLeftBrace.Ideal.ext fun q ↦ by
      obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD J q
      rw [mem_idealMapQuotient_of_le hD hJI, WeakLeftBraceHom.mem_ker]
      dsimp only [ψ]
      rw [WeakLeftBrace.Ideal.Quotient.lift_mk, ← WeakLeftBraceHom.mem_ker qI,
        WeakLeftBrace.Ideal.Quotient.ker_mk])
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      obtain ⟨a₁, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD J e₁
      obtain ⟨a₂, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD J e₂
      have hid1 : qJ (AddInverseSemigroup.idem a₁) = qJ a₁ := by
        rw [qJ.map_add_idem, add_idem_eq_self_of_mul_idem he₁]
      have hid2 : qJ (AddInverseSemigroup.idem a₂) = qJ a₂ := by
        rw [qJ.map_add_idem, add_idem_eq_self_of_mul_idem he₂]
      have hqI : qI (AddInverseSemigroup.idem a₁) = qI (AddInverseSemigroup.idem a₂) := by
        have h1 : ψ (qJ (AddInverseSemigroup.idem a₁)) = qI _ :=
          WeakLeftBrace.Ideal.Quotient.lift_mk hD J qI _ _
        have h2 : ψ (qJ (AddInverseSemigroup.idem a₂)) = qI _ :=
          WeakLeftBrace.Ideal.Quotient.lift_mk hD J qI _ _
        rw [← h1, ← h2, hid1, hid2, heq]
      have hid := ((WeakLeftBrace.Ideal.Quotient.mk_eq_mk_iff hD I).mp hqI).1
      rw [AddInverseSemigroup.idem_idem, AddInverseSemigroup.idem_idem] at hid
      rw [← hid1, ← hid2, hid])
    (fun q ↦ let ⟨a, ha⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I q
      ⟨qJ a, (WeakLeftBrace.Ideal.Quotient.lift_mk hD J qI _ a).trans ha⟩)

@[simp, grind =] theorem thirdIsoTheorem_mk {S : Type*} [WeakLeftBrace S] (hD : IsDual S)
    {J I : Ideal S} (hJI : J ≤ I) (a : S) :
    thirdIsoTheorem hD hJI
        (WeakLeftBrace.Ideal.Quotient.mk (WeakLeftBrace.Ideal.Quotient.isDual hD J)
          (idealMapQuotient hD J I) (WeakLeftBrace.Ideal.Quotient.mk hD J a)) =
      WeakLeftBrace.Ideal.Quotient.mk hD I a :=
  (WeakLeftBrace.Ideal.Quotient.lift_mk _ _ _ _ _).trans
    (WeakLeftBrace.Ideal.Quotient.lift_mk _ _ _ _ _)

/-- Correspondence (Fourth) Isomorphism Theorem for dual weak braces: order isomorphism
between ideals of $S / I$ and ideals of $S$ containing $I$. -/
def idealCorrespondenceOrderIso {S : Type*} [WeakLeftBrace S] (hD : IsDual S) (I : Ideal S) :
    Ideal (WeakLeftBrace.Ideal.Quotient hD I) ≃o Set.Ici I where
  toFun K := ⟨idealComap (WeakLeftBrace.Ideal.Quotient.mk hD I) K, fun a ha ↦ by
    rw [mem_idealComap]
    refine K.idempotent_mem ?_
    rw [← WeakLeftBraceHom.mem_ker (WeakLeftBrace.Ideal.Quotient.mk hD I),
      WeakLeftBrace.Ideal.Quotient.ker_mk]
    exact ha⟩
  invFun J := idealMapQuotient hD I J.1
  left_inv K := WeakLeftBrace.Ideal.ext fun q ↦ by
    obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I q
    dsimp only; rw [idealMapQuotient, mem_idealMap]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ by rw [mem_idealComap] at hb; rwa [← hba], fun ha ↦ ⟨a, ha, rfl⟩⟩
  right_inv J := Subtype.ext <| WeakLeftBrace.Ideal.ext fun a ↦ by
    dsimp only; rw [mem_idealComap]; exact mem_idealMapQuotient_of_le hD J.2 a
  map_rel_iff' {K₁ K₂} := ⟨fun h q hq ↦ by
    obtain ⟨a, rfl⟩ := WeakLeftBrace.Ideal.Quotient.mk_surjective hD I q
    exact h hq, fun h _ ha ↦ h ha⟩

@[simp, grind =] theorem idealCorrespondenceOrderIso_apply {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (I : Ideal S) (K : Ideal (WeakLeftBrace.Ideal.Quotient hD I)) :
    (idealCorrespondenceOrderIso hD I K : Ideal S) =
      idealComap (WeakLeftBrace.Ideal.Quotient.mk hD I) K := by rfl

@[simp, grind =] theorem idealCorrespondenceOrderIso_symm_apply {S : Type*} [WeakLeftBrace S]
    (hD : IsDual S) (I : Ideal S) (J : Set.Ici I) :
    (idealCorrespondenceOrderIso hD I).symm J = idealMapQuotient hD I J.1 := by rfl

end HomomorphismCorollaries

end Papers.arxiv_2307_03540
