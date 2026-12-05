module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.SerialSubbraces

import Mathlib.Data.Fintype.Pigeonhole

/-!
# The Index of a Subbrace and Large Ideals from Finite-Index Subbraces

Second half of Section 4.2 (`\label{sec:index}`, lines 740–827) of arXiv:2310.07474:
finite index and the brace index $|B : C|$ (L744–746); Lemma `\label{basicpropertiesindex}`
(L752–759); Lemma `\label{ascendantindex}` (L765–778); Theorem `\label{indexexists}` (L785–802);
and the Theorem (L813–826) proving that $B / \zeta_2(B)$ finite implies $B / C_B$ finite for any
finite-index subbrace $C \le B$.

## Main declarations and source correspondence

- `main.tex` (arXiv:2310.07474):
  - **Definition (L744–746)**: `HasFiniteIndex`, `HasBraceIndex`, `braceIndex`.
  - **Lemma `\label{basicpropertiesindex}` (L752–759)**: `HasFiniteIndex.inf`,
    `HasFiniteIndex.of_comap_subtype`, `HasBraceIndex.of_comap_subtype`,
    `hasBraceIndex_ideal_of_finite_quotient`, `hasBraceIndex_ideal_of_hasFiniteIndex`.
  - **Lemma `\label{ascendantindex}` (L765–778)**: `IsSerial.index_tfae`,
    `IsSerial.hasBraceIndex_of_addIndex_ne_zero`, `IsSerial.hasBraceIndex_of_mulIndex_ne_zero`.
  - **Theorem `\label{indexexists}` (L785–802)**: `IsAscendingIdealChain`,
    `index_tfae_of_ascending_finite_or_locallyCentrallyNilpotent`.
  - **Theorem (L813–826)**: `finite_quotient_idealCore_of_finite_quotient_upperCentralSeries_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Finite Index, Brace Index, and Lemma `\label{basicpropertiesindex}` (L744–759) -/

section BasicIndex

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- A subbrace $C$ of $A$ has **finite index** if both $|(A, +) : (C, +)|$ and
$|(A, \cdot) : (C, \cdot)|$ are finite. -/
def HasFiniteIndex (C : Subbrace A) : Prop :=
  C.toAddSubgroup.index ≠ 0 ∧ C.toSubgroup.index ≠ 0
@[simp, grind =] theorem hasFiniteIndex_iff {C : Subbrace A} :
    HasFiniteIndex C ↔ C.toAddSubgroup.index ≠ 0 ∧ C.toSubgroup.index ≠ 0 := Iff.rfl

/-- `C.toAddSubgroup.index ≠ 0` is equivalent to `Finite (A ⧸ C.toAddSubgroup)`. -/
theorem addIndex_ne_zero_iff_finite {C : Subbrace A} :
    C.toAddSubgroup.index ≠ 0 ↔ Finite (A ⧸ C.toAddSubgroup) :=
  ⟨fun h ↦ Nat.finite_of_card_ne_zero h, fun _ ↦ Nat.card_pos.ne'⟩

/-- `C.toSubgroup.index ≠ 0` is equivalent to `Finite (A ⧸ C.toSubgroup)`. -/
theorem mulIndex_ne_zero_iff_finite {C : Subbrace A} :
    C.toSubgroup.index ≠ 0 ↔ Finite (A ⧸ C.toSubgroup) :=
  ⟨fun h ↦ Nat.finite_of_card_ne_zero h, fun _ ↦ Nat.card_pos.ne'⟩

/-- `HasFiniteIndex C` is equivalent to both coset spaces being finite. -/
theorem hasFiniteIndex_iff_finite {C : Subbrace A} :
    HasFiniteIndex C ↔ Finite (A ⧸ C.toAddSubgroup) ∧ Finite (A ⧸ C.toSubgroup) := by
  rw [hasFiniteIndex_iff, addIndex_ne_zero_iff_finite, mulIndex_ne_zero_iff_finite]

/-- A subbrace $C$ of $A$ has a well-defined **brace index** $|A : C|$ when $C$ has finite index
and its additive and multiplicative indices agree. -/
def HasBraceIndex (C : Subbrace A) : Prop :=
  HasFiniteIndex C ∧ C.toAddSubgroup.index = C.toSubgroup.index
@[simp, grind =] theorem hasBraceIndex_iff {C : Subbrace A} :
    HasBraceIndex C ↔ HasFiniteIndex C ∧ C.toAddSubgroup.index = C.toSubgroup.index := Iff.rfl

/-- The **brace index** $|A : C|$ (`braceIndex C : ℕ`). -/
noncomputable def braceIndex (C : Subbrace A) : ℕ := C.toAddSubgroup.index
theorem braceIndex_def (C : Subbrace A) : braceIndex C = C.toAddSubgroup.index := by rfl

/-- When `HasBraceIndex C`, `braceIndex C` also equals `C.toSubgroup.index`. -/
theorem HasBraceIndex.braceIndex_eq_mulIndex {C : Subbrace A} (hC : HasBraceIndex C) :
    braceIndex C = C.toSubgroup.index := hC.2

/-- **Lemma `\label{basicpropertiesindex}` (1)**: the intersection of two finite-index subbraces
has finite index. -/
theorem HasFiniteIndex.inf {C D : Subbrace A} (hC : HasFiniteIndex C) (hD : HasFiniteIndex D) :
    HasFiniteIndex (C ⊓ D) := by
  have hadd : (C ⊓ D).toAddSubgroup = C.toAddSubgroup ⊓ D.toAddSubgroup := by ext; rfl
  have hmul : (C ⊓ D).toSubgroup = C.toSubgroup ⊓ D.toSubgroup := by ext; rfl
  exact ⟨hadd ▸ AddSubgroup.index_inf_ne_zero hC.1 hD.1,
    hmul ▸ Subgroup.index_inf_ne_zero hC.2 hD.2⟩

private lemma addIndex_eq_mul_of_le {C D : Subbrace A} (hCD : C ≤ D) :
    C.toAddSubgroup.index = D.toAddSubgroup.index * (C.comap D.subtype).toAddSubgroup.index := by
  change _ = _ * C.toAddSubgroup.relIndex D.toAddSubgroup
  rw [mul_comm]; exact (AddSubgroup.relIndex_mul_index (show C.toAddSubgroup ≤ D.toAddSubgroup
    from hCD)).symm

private lemma mulIndex_eq_mul_of_le {C D : Subbrace A} (hCD : C ≤ D) :
    C.toSubgroup.index = D.toSubgroup.index * (C.comap D.subtype).toSubgroup.index := by
  change _ = _ * C.toSubgroup.relIndex D.toSubgroup
  rw [mul_comm]; exact (Subgroup.relIndex_mul_index (show C.toSubgroup ≤ D.toSubgroup
    from hCD)).symm

/-- **Lemma `\label{basicpropertiesindex}` (2)** (finite index): if $C \le D$, $C$ has finite
index in $D$, and $D$ has finite index in $A$, then $C$ has finite index in $A$. -/
theorem HasFiniteIndex.of_comap_subtype {C D : Subbrace A} (hCD : C ≤ D)
    (hC : HasFiniteIndex (C.comap D.subtype)) (hD : HasFiniteIndex D) : HasFiniteIndex C := by
  rw [hasFiniteIndex_iff, addIndex_eq_mul_of_le hCD, mulIndex_eq_mul_of_le hCD]
  exact ⟨mul_ne_zero hD.1 hC.1, mul_ne_zero hD.2 hC.2⟩

/-- **Lemma `\label{basicpropertiesindex}` (2)** (brace index): if $C \le D$, $|D : C|$ exists,
and $|A : D|$ exists, then $|A : C|$ exists and equals $|A : D| \cdot |D : C|$. -/
theorem HasBraceIndex.of_comap_subtype {C D : Subbrace A} (hCD : C ≤ D)
    (hC : HasBraceIndex (C.comap D.subtype)) (hD : HasBraceIndex D) :
    HasBraceIndex C ∧ braceIndex C = braceIndex D * braceIndex (C.comap D.subtype) :=
  ⟨⟨hC.1.of_comap_subtype hCD hD.1, by
    rw [addIndex_eq_mul_of_le hCD, mulIndex_eq_mul_of_le hCD, hD.2, hC.2]⟩,
    addIndex_eq_mul_of_le hCD⟩

/-- **Lemma `\label{basicpropertiesindex}` (3)**: if $I$ is an ideal of $A$ with finite quotient,
then $|A : I|$ exists and equals $|A / I|$. -/
theorem hasBraceIndex_ideal_of_finite_quotient (I : Ideal A)
    (hfin : Finite (A ⧸ I.toAddSubgroup)) :
    HasBraceIndex I.toSubbrace ∧ braceIndex I.toSubbrace = Nat.card (A ⧸ I.toAddSubgroup) :=
  have hEq : I.toSubbrace.toAddSubgroup.index = I.toSubbrace.toSubgroup.index :=
    I.isIdeal_toSubbrace.1.isLeftIdeal.addIndex_eq_index
  have hadd : I.toSubbrace.toAddSubgroup.index ≠ 0 := addIndex_ne_zero_iff_finite.mpr hfin
  ⟨⟨⟨hadd, hEq ▸ hadd⟩, hEq⟩, rfl⟩

/-- **Lemma `\label{basicpropertiesindex}` (3)** (from `HasFiniteIndex`): if $I$ is an ideal of
finite index, then $|A : I|$ exists and equals $|A / I|$. -/
theorem hasBraceIndex_ideal_of_hasFiniteIndex (I : Ideal A) (hI : HasFiniteIndex I.toSubbrace) :
    HasBraceIndex I.toSubbrace ∧ braceIndex I.toSubbrace = Nat.card (A ⧸ I.toAddSubgroup) :=
  hasBraceIndex_ideal_of_finite_quotient I (addIndex_ne_zero_iff_finite.mp hI.1)

/-- In a finite skew left brace, every subbrace has a well-defined brace index. -/
theorem hasBraceIndex_of_finite [Finite A] (C : Subbrace A) : HasBraceIndex C :=
  ⟨hasFiniteIndex_iff_finite.mpr ⟨inferInstance, inferInstance⟩, Subbrace.addIndex_eq_index C⟩

end BasicIndex

/-! ### 2. Lemma `\label{ascendantindex}`: Index of Serial Subbraces (L765–778) -/

section SerialIndex

variable {A : Type u} [SkewLeftBrace A]

private lemma finite_serialChain_of_finite_addQuot {C : Subbrace A} {𝒞 : Set (Subbrace A)}
    (h𝒞 : IsSerialChain C 𝒞) (hfin : Finite (A ⧸ C.toAddSubgroup)) : 𝒞.Finite := by
  obtain ⟨_, _, _, _, hCle, _⟩ := isSerialChain_iff.mp h𝒞
  let φ : 𝒞 → Set (A ⧸ C.toAddSubgroup) := fun K ↦
    (QuotientAddGroup.mk : A → A ⧸ C.toAddSubgroup) '' (K.1 : Set A)
  refine Set.finite_coe_iff.mp (Finite.of_injective φ fun K₁ K₂ hEq ↦ Subtype.ext <|
    Subbrace.ext fun a ↦ ?_)
  have hmem : ∀ K : 𝒞, a ∈ K.1 ↔ (QuotientAddGroup.mk a : A ⧸ C.toAddSubgroup) ∈ φ K := fun K ↦
    ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ (by simp : a = b + (-b + a)) ▸
      K.1.add_mem' hb (hCle K.1 K.2 (QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hba)))⟩
  rw [hmem K₁, hmem K₂, hEq]

private lemma finite_serialChain_of_finite_mulQuot {C : Subbrace A} {𝒞 : Set (Subbrace A)}
    (h𝒞 : IsSerialChain C 𝒞) (hfin : Finite (A ⧸ C.toSubgroup)) : 𝒞.Finite := by
  obtain ⟨_, _, _, _, hCle, _⟩ := isSerialChain_iff.mp h𝒞
  let φ : 𝒞 → Set (A ⧸ C.toSubgroup) := fun K ↦
    (QuotientGroup.mk : A → A ⧸ C.toSubgroup) '' (K.1 : Set A)
  refine Set.finite_coe_iff.mp (Finite.of_injective φ fun K₁ K₂ hEq ↦ Subtype.ext <|
    Subbrace.ext fun a ↦ ?_)
  have hmem : ∀ K : 𝒞, a ∈ K.1 ↔ (a : A ⧸ C.toSubgroup) ∈ φ K := fun K ↦
    ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ (by group : a = b * (b⁻¹ * a)) ▸
      K.1.mul_mem' hb (hCle K.1 K.2 (QuotientGroup.leftRel_apply.mp (Quotient.exact' hba)))⟩
  rw [hmem K₁, hmem K₂, hEq]

private lemma isSubideal_of_finite_serialChain {C : Subbrace A} {𝒞 : Set (Subbrace A)}
    (h𝒞 : IsSerialChain C 𝒞) (hfin : 𝒞.Finite) : IsSubideal C := by
  classical
  obtain ⟨_, _, hCmem, htopmem, _, hconsec⟩ := isSerialChain_iff.mp h𝒞
  let s : Finset (Subbrace A) := hfin.toFinset
  have hs_mem : ∀ K, K ∈ s ↔ K ∈ 𝒞 := fun _ ↦ hfin.mem_toFinset
  have hstep : ∀ (n : ℕ) (D : Subbrace A), D ∈ s → (s.filter (fun E ↦ D < E)).card = n →
      ∃ (k : ℕ) (f : Fin (k + 1) → Subbrace A),
        f 0 = D ∧ f (Fin.last k) = ⊤ ∧ ∀ i : Fin k, IsIdealIn (f i.castSucc) (f i.succ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D hDs hcard
      let T : Finset (Subbrace A) := s.filter (fun E ↦ D < E)
      by_cases hT : T.Nonempty
      · obtain ⟨E, hET, hE_min⟩ := T.exists_minimal hT
        obtain ⟨hEs, hDE⟩ := Finset.mem_filter.mp hET
        have hDE_id : IsIdealIn D E := hconsec D E <| isConsecutive_iff.mpr
          ⟨(hs_mem D).mp hDs, (hs_mem E).mp hEs, hDE, fun F hF ⟨hDF, hFE⟩ ↦
            not_le_of_gt hFE (hE_min (Finset.mem_filter.mpr ⟨(hs_mem F).mpr hF, hDF⟩) hFE.le)⟩
        have hsub : s.filter (fun F ↦ E < F) ⊂ T := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun F hF ↦ let ⟨hFs, hEF⟩ := Finset.mem_filter.mp hF
             Finset.mem_filter.mpr ⟨hFs, hDE.trans hEF⟩,
           fun hEq ↦ (lt_irrefl E) (Finset.mem_filter.mp (hEq ▸ hET)).2⟩
        obtain ⟨k, f, hf0, hflast, hfstep⟩ := ih _ (hcard ▸ Finset.card_lt_card hsub) E hEs rfl
        exact ⟨k + 1, Fin.cons D f, rfl, by simpa using hflast,
          Fin.cases (by simpa [hf0] using hDE_id) fun j ↦ by simpa using hfstep j⟩
      · have hD : D = ⊤ := by_contra fun hne ↦
          hT ⟨⊤, Finset.mem_filter.mpr ⟨(hs_mem ⊤).mpr htopmem, lt_top_iff_ne_top.mpr hne⟩⟩
        exact ⟨0, fun _ ↦ ⊤, hD.symm, rfl, Fin.elim0⟩
  exact isSubideal_iff.mpr (hstep _ C ((hs_mem C).mpr hCmem) rfl)

private lemma hasBraceIndex_of_isSubideal {n : ℕ} :
    ∀ {B : Type u} [SkewLeftBrace B] {C : Subbrace B},
      IsSubideal C → subidealDefect C ≤ n →
      (C.toAddSubgroup.index ≠ 0 ∨ C.toSubgroup.index ≠ 0) → HasBraceIndex C := by
  induction n with
  | zero =>
    intro B _ C hC hdef _
    have hC_top : C = ⊤ := by
      have h := idealClosureSeries_subidealDefect C hC
      rw [Nat.eq_zero_of_le_zero hdef, Nat.cast_zero, idealClosureSeries_zero] at h; exact h.symm
    subst hC_top; exact ⟨⟨by simp, by simp⟩, by simp⟩
  | succ m ih =>
    intro B _ C hC hdef hor
    let I : Ideal B := Ideal.closure (C : Set B)
    have hCI : C ≤ I.toSubbrace := fun _ hx ↦ Ideal.subset_closure hx
    obtain ⟨hC'_sub, hC'_def⟩ := hC.subidealDefect_comap_idealClosure
    have hI_eq : I.toSubbrace.toAddSubgroup.index = I.toSubbrace.toSubgroup.index :=
      I.isIdeal_toSubbrace.1.isLeftIdeal.addIndex_eq_index
    have hstep : I.toSubbrace.toAddSubgroup.index ≠ 0 →
        ((C.comap I.subtype).toAddSubgroup.index ≠ 0 ∨ (C.comap I.subtype).toSubgroup.index ≠ 0) →
        HasBraceIndex C := fun hI_add hC' ↦
      ((ih hC'_sub (by omega) hC').of_comap_subtype hCI
        (hasBraceIndex_ideal_of_finite_quotient I (addIndex_ne_zero_iff_finite.mp hI_add)).1).1
    rcases hor with hadd | hmul
    · have hmul_eq := addIndex_eq_mul_of_le hCI
      exact hstep (fun h0 ↦ hadd (by rw [hmul_eq, h0]; simp))
        (Or.inl fun h0 ↦ hadd (by rw [hmul_eq]; exact Nat.mul_eq_zero.mpr (Or.inr h0)))
    · have hmul_eq := mulIndex_eq_mul_of_le hCI
      exact hstep (hI_eq.symm ▸ fun h0 ↦ hmul (by rw [hmul_eq, h0]; simp))
        (Or.inr fun h0 ↦ hmul (by rw [hmul_eq]; exact Nat.mul_eq_zero.mpr (Or.inr h0)))

/-- **Lemma `\label{ascendantindex}`** ((1) ⇒ (4)): a serial subbrace with finite additive index
has a well-defined brace index. -/
theorem IsSerial.hasBraceIndex_of_addIndex_ne_zero {C : Subbrace A} (hC : IsSerial C)
    (hadd : C.toAddSubgroup.index ≠ 0) : HasBraceIndex C :=
  let ⟨_, h𝒞⟩ := isSerial_iff.mp hC
  hasBraceIndex_of_isSubideal (isSubideal_of_finite_serialChain h𝒞
    (finite_serialChain_of_finite_addQuot h𝒞 (addIndex_ne_zero_iff_finite.mp hadd)))
    le_rfl (Or.inl hadd)

/-- **Lemma `\label{ascendantindex}`** ((2) ⇒ (4)): a serial subbrace with finite multiplicative
index has a well-defined brace index. -/
theorem IsSerial.hasBraceIndex_of_mulIndex_ne_zero {C : Subbrace A} (hC : IsSerial C)
    (hmul : C.toSubgroup.index ≠ 0) : HasBraceIndex C :=
  let ⟨_, h𝒞⟩ := isSerial_iff.mp hC
  hasBraceIndex_of_isSubideal (isSubideal_of_finite_serialChain h𝒞
    (finite_serialChain_of_finite_mulQuot h𝒞 (mulIndex_ne_zero_iff_finite.mp hmul)))
    le_rfl (Or.inr hmul)

/-- **Lemma `\label{ascendantindex}`**: for a serial subbrace $C$ of $A$, the four conditions
(1) finite additive index, (2) finite multiplicative index, (3) finite index, and (4) existence
of the brace index $|A : C|$ are pairwise equivalent. -/
theorem IsSerial.index_tfae {C : Subbrace A} (hC : IsSerial C) :
    List.TFAE [C.toAddSubgroup.index ≠ 0, C.toSubgroup.index ≠ 0,
      HasFiniteIndex C, HasBraceIndex C] := by
  tfae_have 1 → 4 := hC.hasBraceIndex_of_addIndex_ne_zero
  tfae_have 2 → 4 := hC.hasBraceIndex_of_mulIndex_ne_zero
  tfae_have 3 → 4 := fun h ↦ hC.hasBraceIndex_of_addIndex_ne_zero h.1
  tfae_have 4 → 1 := fun h ↦ h.1.1; tfae_have 4 → 2 := fun h ↦ h.1.2
  tfae_have 4 → 3 := fun h ↦ h.1; tfae_finish

end SerialIndex

/-! ### 3. Theorem `\label{indexexists}` (L785–802) -/

section IndexExists

variable {A : Type u} [SkewLeftBrace A]

/-- An **ascending chain of ideals** $0 = I_0 \le I_1 \le \dots \le I_\mu = A$ of length $\mu$
with limit continuity $I_o = \bigsqcup_{\alpha < o} I_\alpha$ at every limit ordinal $o \le \mu$. -/
def IsAscendingIdealChain (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A) : Prop :=
  Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧ ∀ o ≤ μ, Order.IsSuccLimit o → I o = ⨆ α < o, I α
@[simp, grind =] theorem isAscendingIdealChain_iff {μ : Ordinal.{u}} {I : Ordinal.{u} → Ideal A} :
    IsAscendingIdealChain μ I ↔ Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧
      ∀ o ≤ μ, Order.IsSuccLimit o → I o = ⨆ α < o, I α := Iff.rfl

private lemma mem_iSup_limit_ideal {I : Ordinal.{u} → Ideal A} (hmono : Monotone I)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) {a : A} :
    a ∈ (⨆ α < o, I α) ↔ ∃ α < o, a ∈ I α := by
  have heq : (⨆ α < o, I α) = sSup {K : Ideal A | ∃ α < o, K = I α} :=
    le_antisymm (iSup₂_le fun α hα ↦ le_sSup ⟨α, hα, rfl⟩)
      (sSup_le fun _ ⟨α, hα, hEq⟩ ↦ hEq ▸ le_iSup₂ (f := fun α (_ : α < o) ↦ I α) α hα)
  rw [heq, mem_sSup_limit_ideal_iff hmono ho]

private lemma mem_supIdeal_add_left {C : Subbrace A} {I : Ideal A} {x : A} :
    x ∈ C.supIdeal I ↔ ∃ u ∈ I, ∃ c ∈ C, u + c = x := by
  rw [Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]
  exact ⟨fun ⟨c, hc, u, hu, e⟩ ↦ ⟨c + u + -c, I.add_conj_mem hu c, c, hc, by simp [add_assoc, e]⟩,
    fun ⟨u, hu, c, hc, e⟩ ↦ ⟨c, hc, -c + u + c, (by simp : -c + u + c = (-c) + u + -(-c)) ▸
      I.add_conj_mem hu (-c), by simp [add_assoc, e]⟩⟩

private lemma mem_supIdeal_mul_left {C : Subbrace A} {I : Ideal A} {x : A} :
    x ∈ C.supIdeal I ↔ ∃ u ∈ I, ∃ c ∈ C, u * c = x := by
  rw [Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]
  exact ⟨fun ⟨c, hc, u, hu, e⟩ ↦ ⟨c * lambdaFun c⁻¹ u * c⁻¹,
      I.mul_conj_mem (I.lambdaFun_mem c⁻¹ hu) c, c, hc, by
        rw [← e, add_eq_mul_lambdaFun_inv c u]; group⟩,
    fun ⟨u, hu, c, hc, e⟩ ↦ ⟨c, hc, lambdaFun c (c⁻¹ * u * c),
      I.lambdaFun_mem c (by simpa using I.mul_conj_mem hu c⁻¹), by
        rw [← e, ← mul_eq_add_lambdaFun]; group⟩⟩

private lemma index_supIdeal_add_mul (C : Subbrace A) (I : Ideal A) :
    (C.comap (C.supIdeal I).subtype).toAddSubgroup.index = (C.comap I.subtype).toAddSubgroup.index ∧
    (C.comap (C.supIdeal I).subtype).toSubgroup.index = (C.comap I.subtype).toSubgroup.index :=
  ⟨(Nat.card_congr (Equiv.ofBijective (Quotient.lift
      (fun x : I ↦ QuotientAddGroup.mk (s := (C.comap (C.supIdeal I).subtype).toAddSubgroup)
        ⟨x.1, AddSubgroup.mem_sup_right x.2⟩)
      fun x y h ↦ Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr
        (show (-x.1 + y.1 : A) ∈ C from QuotientAddGroup.leftRel_apply.mp h)))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y h ↦ Quotient.sound' <|
      QuotientAddGroup.leftRel_apply.mpr (show (-x.1 + y.1 : A) ∈ C from
        QuotientAddGroup.leftRel_apply.mp (Quotient.exact' h)),
    fun q ↦ Quotient.inductionOn' q fun ⟨_, ha⟩ ↦
      let ⟨u, hu, _, hc, e⟩ := mem_supIdeal_add_left.mp ha
      ⟨QuotientAddGroup.mk ⟨u, hu⟩, Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr
        (by subst e; change -u + (u + _) ∈ C; rwa [neg_add_cancel_left]))⟩⟩)).symm,
    (Nat.card_congr (Equiv.ofBijective (Quotient.lift
      (fun x : I ↦ QuotientGroup.mk (s := (C.comap (C.supIdeal I).subtype).toSubgroup)
        ⟨x.1, AddSubgroup.mem_sup_right x.2⟩)
      fun x y h ↦ Quotient.sound' (QuotientGroup.leftRel_apply.mpr
        (show (x.1⁻¹ * y.1 : A) ∈ C from QuotientGroup.leftRel_apply.mp h)))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun x y h ↦ Quotient.sound' <|
      QuotientGroup.leftRel_apply.mpr (show (x.1⁻¹ * y.1 : A) ∈ C from
        QuotientGroup.leftRel_apply.mp (Quotient.exact' h)),
    fun q ↦ Quotient.inductionOn' q fun ⟨_, ha⟩ ↦
      let ⟨u, hu, _, hc, e⟩ := mem_supIdeal_mul_left.mp ha
      ⟨QuotientGroup.mk ⟨u, hu⟩, Quotient.sound' (QuotientGroup.leftRel_apply.mpr
        (by subst e; change u⁻¹ * (u * _) ∈ C; rwa [inv_mul_cancel_left]))⟩⟩)).symm⟩

private lemma index_quotient_supIdeal {B : Type*} [SkewLeftBrace B] (C : Subbrace B) (I : Ideal B) :
    (C.supIdeal I).toAddSubgroup.index = (C.map (Ideal.Quotient.mk I)).toAddSubgroup.index ∧
      (C.supIdeal I).toSubgroup.index = (C.map (Ideal.Quotient.mk I)).toSubgroup.index := by
  let q := Ideal.Quotient.mk I
  refine ⟨Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun a : B ↦ QuotientAddGroup.mk (s := (C.map q).toAddSubgroup) (q a))
        fun a b hab ↦ Quotient.sound' <| by
          obtain ⟨c, hc, u, hu, e⟩ := (AddSubgroup.mem_sup_of_normal_right
            (s := C.toAddSubgroup)).mp (QuotientAddGroup.leftRel_apply.mp hab)
          exact QuotientAddGroup.leftRel_apply.mpr ⟨c, hc, by
            change q c = -q a + q b
            rw [← q.map_neg, ← q.map_add, ← e, q.map_add, (Ideal.Quotient.mk_eq_zero_iff I).mpr hu,
              add_zero]⟩)
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun a b h ↦ Quotient.sound' <| by
          obtain ⟨c, hc, hce⟩ := QuotientAddGroup.leftRel_apply.mp (Quotient.exact'
            (show (QuotientAddGroup.mk (q a) :
              (B ⧸ I.toAddSubgroup) ⧸ (C.map q).toAddSubgroup) = QuotientAddGroup.mk (q b) from h))
          exact QuotientAddGroup.leftRel_apply.mpr <| (AddSubgroup.mem_sup_of_normal_right
            (s := C.toAddSubgroup) (t := I.toAddSubgroup)).mpr ⟨c, hc, -c + (-a + b),
              (Ideal.Quotient.mk_eq_zero_iff I).mp <| by
                rw [q.map_add, q.map_neg, q.map_add, q.map_neg, hce, neg_add_cancel], by simp⟩,
        fun y ↦ Quotient.inductionOn' y fun x ↦
          let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective I x
          ⟨QuotientAddGroup.mk a, congrArg QuotientAddGroup.mk ha⟩⟩),
    Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun a : B ↦ QuotientGroup.mk (s := (C.map q).toSubgroup) (q a))
        fun a b hab ↦ Quotient.sound' <| by
          obtain ⟨u, hu, c, hc, e⟩ := mem_supIdeal_mul_left.mp (QuotientGroup.leftRel_apply.mp hab)
          exact QuotientGroup.leftRel_apply.mpr ⟨c, hc, by
            rw [← q.map_inv, ← q.map_mul, ← e, q.map_mul, (Ideal.Quotient.mk_eq_one_iff I).mpr hu,
              one_mul]⟩)
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun a b h ↦ Quotient.sound' <| by
          obtain ⟨c, hc, hce⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact'
            (show (QuotientGroup.mk (q a) :
              (B ⧸ I.toAddSubgroup) ⧸ (C.map q).toSubgroup) = QuotientGroup.mk (q b) from h))
          exact QuotientGroup.leftRel_apply.mpr <| mem_supIdeal_mul_left.mpr ⟨(a⁻¹ * b) * c⁻¹,
            (Ideal.Quotient.mk_eq_one_iff I).mp <| by
              rw [q.map_mul, q.map_mul, q.map_inv, q.map_inv, ← hce]; group, c, hc, by group⟩,
        fun y ↦ Quotient.inductionOn' y fun x ↦
          let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective I x
          ⟨QuotientGroup.mk a, congrArg QuotientGroup.mk ha⟩⟩)⟩

private lemma restrict_ascending_chain {B : Type u} [SkewLeftBrace B]
    {μ α : Ordinal.{u}} {I : Ordinal.{u} → Ideal B} (hI : IsAscendingIdealChain μ I)
    (hfac : ∀ β < μ, Finite ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))) ∨
      IsLocallyCentrallyNilpotent ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))))
    (hα : α < μ) :
    IsAscendingIdealChain α (fun β ↦ (I β).comap (I α).subtype) ∧
    ∀ β < α, Finite ((((I (β + 1)).comap (I α).subtype)).map
        (Ideal.Quotient.mk_surjective ((I β).comap (I α).subtype))) ∨
      IsLocallyCentrallyNilpotent ((((I (β + 1)).comap (I α).subtype)).map
        (Ideal.Quotient.mk_surjective ((I β).comap (I α).subtype))) := by
  obtain ⟨hmono, h0, _, hlim⟩ := isAscendingIdealChain_iff.mp hI
  let J : Ideal B := I α
  have hJ_mono : Monotone (fun β ↦ (I β).comap J.subtype) := fun _ _ h _ hx ↦ hmono h hx
  refine ⟨⟨hJ_mono, Ideal.ext fun x ↦ by
      simp only [Ideal.mem_comap, Ideal.subtype_apply, h0, Ideal.mem_bot, Subtype.ext_iff]; rfl,
    Ideal.ext fun x ↦ by
      simp only [Ideal.mem_comap, Ideal.subtype_apply, Ideal.mem_top, iff_true]; exact x.2,
    fun o hoα ho ↦ Ideal.ext fun x ↦ by
      rw [mem_iSup_limit_ideal hJ_mono ho]
      change x.1 ∈ I o ↔ ∃ β < o, x.1 ∈ I β
      rw [hlim o (hoα.trans hα.le) ho, mem_iSup_limit_ideal hmono ho]⟩, fun β hβ ↦ ?_⟩
  have hβ1_le : I (β + 1) ≤ J := hmono (Order.add_one_le_of_lt hβ)
  let f : SkewLeftBraceHom (J ⧸ ((I β).comap J.subtype).toAddSubgroup) (B ⧸ (I β).toAddSubgroup) :=
    Ideal.Quotient.lift ((I β).comap J.subtype) ((Ideal.Quotient.mk (I β)).comp J.subtype)
      fun x hx ↦ (Ideal.Quotient.mk_eq_zero_iff (I β)).mpr hx
  have hf_mk : ∀ x : J, f (Ideal.Quotient.mk ((I β).comap J.subtype) x) =
      Ideal.Quotient.mk (I β) x.1 := fun x ↦
    Ideal.Quotient.lift_mk ((I β).comap J.subtype) ((Ideal.Quotient.mk (I β)).comp J.subtype) _ x
  let φ : SkewLeftBraceHom
      ((((I (β + 1)).comap J.subtype)).map (Ideal.Quotient.mk_surjective ((I β).comap J.subtype)))
      ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))) :=
    { toFun := fun q ↦ ⟨f q.1, let ⟨x, hx, hEq⟩ := q.2; ⟨x.1, hx, by rw [← hEq, hf_mk]⟩⟩
      map_zero' := Subtype.ext f.map_zero, map_add' := fun x y ↦ Subtype.ext (f.map_add x.1 y.1)
      map_one' := Subtype.ext f.map_one, map_mul' := fun x y ↦ Subtype.ext (f.map_mul x.1 y.1) }
  have hφ_bij : Function.Bijective φ := ⟨fun x y hxy ↦ Subtype.ext <| by
      obtain ⟨u, _, hu⟩ := x.2; obtain ⟨v, _, hv⟩ := y.2
      have hEq : Ideal.Quotient.mk (I β) u.1 = Ideal.Quotient.mk (I β) v.1 := by
        have hval : f x.1 = f y.1 := congrArg Subtype.val hxy
        rw [← hu, ← hv, hf_mk, hf_mk] at hval; exact hval
      rw [← hu, ← hv]
      exact Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr <|
        (Ideal.Quotient.mk_eq_zero_iff (I β)).mp <| by
          rw [J.subtype.map_add, J.subtype.map_neg, (Ideal.Quotient.mk (I β)).map_add,
            (Ideal.Quotient.mk (I β)).map_neg, Ideal.subtype_apply, Ideal.subtype_apply,
            hEq, neg_add_cancel]),
    fun ⟨q, a, ha, hqa⟩ ↦ ⟨⟨Ideal.Quotient.mk ((I β).comap J.subtype) ⟨a, hβ1_le ha⟩,
      ⟨⟨a, hβ1_le ha⟩, ha, rfl⟩⟩, Subtype.ext <| by
        change f (Ideal.Quotient.mk ((I β).comap J.subtype) ⟨a, hβ1_le ha⟩) = q
        rw [hf_mk]; exact hqa⟩⟩
  let e := SkewLeftBraceEquiv.ofBijective φ hφ_bij
  exact (hfac β (hβ.trans hα)).elim (fun _ ↦ Or.inl (Finite.of_equiv _ e.toEquiv.symm))
    fun hloc ↦ Or.inr (hloc.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective)

private lemma limit_index_eq {μ : Ordinal.{u}} {Q₁ Q₂ : Type u} {P₁ P₂ : Ordinal.{u} → Type u}
    (f₁ : ∀ α, P₁ α → Q₁) (f₂ : ∀ α, P₂ α → Q₂)
    (hf₁ : ∀ α, Function.Injective (f₁ α)) (hf₂ : ∀ α, Function.Injective (f₂ α))
    (hcov : ∀ (S₁ : Finset Q₁) (S₂ : Finset Q₂), ∃ α < μ,
      (∀ q ∈ S₁, ∃ p, f₁ α p = q) ∧ (∀ q ∈ S₂, ∃ p, f₂ α p = q))
    (heq : ∀ α < μ, Finite (P₁ α) → Finite (P₂ α) ∧ Nat.card (P₁ α) = Nat.card (P₂ α))
    (hQ₁ : Finite Q₁) : Finite Q₂ ∧ Nat.card Q₁ = Nat.card Q₂ := by
  classical
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  have hQ₂ : Finite Q₂ := by
    by_contra hinf
    have : Infinite Q₂ := not_finite_iff_infinite.mp hinf
    obtain ⟨E, hE⟩ := Infinite.exists_subset_card_eq Q₂ (Nat.card Q₁ + 1)
    obtain ⟨α, hα, h1, h2⟩ := hcov Finset.univ E
    have e₁ := Equiv.ofBijective (f₁ α) ⟨hf₁ α, fun q ↦ h1 q (Finset.mem_univ q)⟩
    have : Finite (P₁ α) := Finite.of_equiv Q₁ e₁.symm
    obtain ⟨_, h12⟩ := heq α hα ‹_›
    let ι : E → P₂ α := fun q ↦ (h2 q.1 q.2).choose
    have hι : Function.Injective ι := fun a b hab ↦ Subtype.ext <| by
      simpa only [ι, (h2 a.1 a.2).choose_spec, (h2 b.1 b.2).choose_spec] using congrArg (f₂ α) hab
    have hle := Nat.card_le_card_of_injective ι hι
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hE, ← h12, Nat.card_congr e₁] at hle; omega
  let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  obtain ⟨α, hα, h1, h2⟩ := hcov Finset.univ Finset.univ
  have e₁ := Equiv.ofBijective (f₁ α) ⟨hf₁ α, fun q ↦ h1 q (Finset.mem_univ q)⟩
  have e₂ := Equiv.ofBijective (f₂ α) ⟨hf₂ α, fun q ↦ h2 q (Finset.mem_univ q)⟩
  have : Finite (P₁ α) := Finite.of_equiv Q₁ e₁.symm
  exact ⟨hQ₂, (Nat.card_congr e₁).symm.trans ((heq α hα ‹_›).2.trans (Nat.card_congr e₂))⟩

private lemma hasBraceIndex_of_ascending_aux : ∀ (μ : Ordinal.{u}) {B : Type u} [SkewLeftBrace B]
    {I : Ordinal.{u} → Ideal B}, IsAscendingIdealChain μ I →
    (∀ β < μ, Finite ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))) ∨
      IsLocallyCentrallyNilpotent ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β)))) →
    ∀ C : Subbrace B, (C.toAddSubgroup.index ≠ 0 ∨ C.toSubgroup.index ≠ 0) → HasBraceIndex C := by
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    intro B _ I hI hfac C hor
    obtain ⟨hmono, h0, hμ, hlim⟩ := isAscendingIdealChain_iff.mp hI
    rcases ordinal_zero_or_succ_or_limit μ with rfl | ⟨⟨ν, rfl⟩ | hlimμ⟩
    · have : Subsingleton B := ⟨fun a b ↦
        (Ideal.mem_bot.mp (h0 ▸ hμ.symm ▸ Ideal.mem_top a)).trans
          (Ideal.mem_bot.mp (h0 ▸ hμ.symm ▸ Ideal.mem_top b)).symm⟩
      exact hasBraceIndex_of_finite C
    · have hν_lt : ν < ν + 1 := Order.succ_eq_add_one ν ▸ Order.lt_succ ν
      let J : Ideal B := I ν
      obtain ⟨hJ_chain, hJ_fac⟩ := restrict_ascending_chain hI hfac hν_lt
      have hQ_fac : Finite (B ⧸ J.toAddSubgroup) ∨
          IsLocallyCentrallyNilpotent (B ⧸ J.toAddSubgroup) := by
        have htop_map : (I (ν + 1)).map (Ideal.Quotient.mk_surjective J) = ⊤ := by
          rw [hμ, eq_top_iff]; intro q _; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective J q
          exact ⟨a, Ideal.mem_top a, rfl⟩
        let e := SkewLeftBraceEquiv.ofBijective
          ((I (ν + 1)).map (Ideal.Quotient.mk_surjective J)).subtype
          ⟨Subtype.val_injective, fun q ↦ ⟨⟨q, htop_map ▸ Ideal.mem_top q⟩, rfl⟩⟩
        exact (hfac ν hν_lt).elim (fun _ ↦ Or.inl (Finite.of_equiv _ e.toEquiv))
          fun hloc ↦ Or.inr (hloc.of_surjective e.toSkewLeftBraceHom e.surjective)
      have hCI_le : C ≤ C.supIdeal J := fun _ hx ↦ AddSubgroup.mem_sup_left hx
      have hQ_tfae : ∀ D : Subbrace (B ⧸ J.toAddSubgroup),
          (D.toAddSubgroup.index ≠ 0 ∨ D.toSubgroup.index ≠ 0) → HasBraceIndex D := fun D hD ↦
        hQ_fac.elim (fun _ ↦ hasBraceIndex_of_finite D) fun hloc ↦
          hD.elim (hloc.subbrace_isSerial D).hasBraceIndex_of_addIndex_ne_zero
            (hloc.subbrace_isSerial D).hasBraceIndex_of_mulIndex_ne_zero
      have hq := index_quotient_supIdeal C J
      obtain ⟨hadd_sup, hmul_sup⟩ := index_supIdeal_add_mul C J
      have hmk : HasBraceIndex (C.map (Ideal.Quotient.mk J)) →
          HasBraceIndex (C.comap J.subtype) → HasBraceIndex C := fun hQ_br hJ_br ↦
        (HasBraceIndex.of_comap_subtype hCI_le
          ⟨⟨hadd_sup.symm ▸ hJ_br.1.1, hmul_sup.symm ▸ hJ_br.1.2⟩,
            hadd_sup.trans (hJ_br.2.trans hmul_sup.symm)⟩
          ⟨⟨hq.1.symm ▸ hQ_br.1.1, hq.2.symm ▸ hQ_br.1.2⟩,
            hq.1.trans (hQ_br.2.trans hq.2.symm)⟩).1
      rcases hor with hadd | hmul
      · have hmul_eq := addIndex_eq_mul_of_le hCI_le
        exact hmk (hQ_tfae _ (Or.inl (hq.1 ▸ fun h0 ↦ hadd (by rw [hmul_eq, h0]; simp))))
          (ih ν hν_lt hJ_chain hJ_fac _ (Or.inl (hadd_sup ▸ fun h0 ↦
            hadd (by rw [hmul_eq]; exact Nat.mul_eq_zero.mpr (Or.inr h0)))))
      · have hmul_eq := mulIndex_eq_mul_of_le hCI_le
        exact hmk (hQ_tfae _ (Or.inr (hq.2 ▸ fun h0 ↦ hmul (by rw [hmul_eq, h0]; simp))))
          (ih ν hν_lt hJ_chain hJ_fac _ (Or.inr (hmul_sup ▸ fun h0 ↦
            hmul (by rw [hmul_eq]; exact Nat.mul_eq_zero.mpr (Or.inr h0)))))
    · classical
      have hstep_ih : ∀ α < μ, ∀ (D : Subbrace (I α)),
          (D.toAddSubgroup.index ≠ 0 ∨ D.toSubgroup.index ≠ 0) → HasBraceIndex D := fun α hα ↦
        let ⟨hα_ch, hα_f⟩ := restrict_ascending_chain hI hfac hα; ih α hα hα_ch hα_f
      have hex_cover : ∀ S : Finset B, ∃ α < μ, ∀ x ∈ S, x ∈ I α := fun S ↦ by
        induction S using Finset.induction with
        | empty => exact ⟨0, hlimμ.bot_lt, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | insert a s _ ihs =>
          obtain ⟨α₁, hα₁, hs⟩ := ihs
          obtain ⟨α₂, hα₂, ha₂⟩ := (mem_iSup_limit_ideal hmono hlimμ).mp
            (hlim μ le_rfl hlimμ ▸ hμ ▸ Ideal.mem_top a)
          exact ⟨max α₁ α₂, max_lt hα₁ hα₂, fun x hx ↦ (Finset.mem_insert.mp hx).elim
            (fun h ↦ h ▸ hmono (le_max_right _ _) ha₂) (fun h ↦ hmono (le_max_left _ _) (hs x h))⟩
      let fAdd : ∀ α, I α ⧸ (C.comap (I α).subtype).toAddSubgroup → B ⧸ C.toAddSubgroup :=
        fun _ ↦ Quotient.lift (fun x ↦ QuotientAddGroup.mk x.1) fun x y h ↦ Quotient.sound'
          (QuotientAddGroup.leftRel_apply.mpr (show (-x.1 + y.1 : B) ∈ C from
            QuotientAddGroup.leftRel_apply.mp h))
      let fMul : ∀ α, I α ⧸ (C.comap (I α).subtype).toSubgroup → B ⧸ C.toSubgroup :=
        fun _ ↦ Quotient.lift (fun x ↦ QuotientGroup.mk x.1) fun x y h ↦ Quotient.sound'
          (QuotientGroup.leftRel_apply.mpr (show (x.1⁻¹ * y.1 : B) ∈ C from
            QuotientGroup.leftRel_apply.mp h))
      have hadd_inj : ∀ α, Function.Injective (fAdd α) := fun _ q₁ q₂ ↦
        Quotient.inductionOn₂' q₁ q₂ fun x y h ↦ Quotient.sound' <|
          QuotientAddGroup.leftRel_apply.mpr (show (-x.1 + y.1 : B) ∈ C from
            QuotientAddGroup.leftRel_apply.mp (Quotient.exact'
              (show QuotientAddGroup.mk x.1 = QuotientAddGroup.mk y.1 from h)))
      have hmul_inj : ∀ α, Function.Injective (fMul α) := fun _ q₁ q₂ ↦
        Quotient.inductionOn₂' q₁ q₂ fun x y h ↦ Quotient.sound' <|
          QuotientGroup.leftRel_apply.mpr (show (x.1⁻¹ * y.1 : B) ∈ C from
            QuotientGroup.leftRel_apply.mp (Quotient.exact'
              (show QuotientGroup.mk x.1 = QuotientGroup.mk y.1 from h)))
      have hcov_am : ∀ (S₁ : Finset (B ⧸ C.toAddSubgroup)) (S₂ : Finset (B ⧸ C.toSubgroup)),
          ∃ α < μ, (∀ q ∈ S₁, ∃ p, fAdd α p = q) ∧ (∀ q ∈ S₂, ∃ p, fMul α p = q) := fun S₁ S₂ ↦
        let ⟨α, hα, h⟩ := hex_cover (S₁.image Quotient.out ∪ S₂.image Quotient.out)
        ⟨α, hα, fun q hq ↦ ⟨QuotientAddGroup.mk ⟨Quotient.out q,
            h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))⟩, Quotient.out_eq q⟩,
          fun q hq ↦ ⟨QuotientGroup.mk ⟨Quotient.out q,
            h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))⟩, Quotient.out_eq q⟩⟩
      rcases hor with hadd | hmul
      · obtain ⟨hfin, heq⟩ := limit_index_eq fAdd fMul hadd_inj hmul_inj hcov_am
          (fun α hα hf ↦ let hbr := hstep_ih α hα _ (Or.inl (addIndex_ne_zero_iff_finite.mpr hf))
            ⟨mulIndex_ne_zero_iff_finite.mp hbr.1.2, hbr.2⟩) (addIndex_ne_zero_iff_finite.mp hadd)
        exact ⟨⟨hadd, mulIndex_ne_zero_iff_finite.mpr hfin⟩, heq⟩
      · obtain ⟨hfin, heq⟩ := limit_index_eq fMul fAdd hmul_inj hadd_inj
          (fun S₁ S₂ ↦ let ⟨α, hα, h2, h1⟩ := hcov_am S₂ S₁; ⟨α, hα, h1, h2⟩)
          (fun α hα hf ↦ let hbr := hstep_ih α hα _ (Or.inr (mulIndex_ne_zero_iff_finite.mpr hf))
            ⟨addIndex_ne_zero_iff_finite.mp hbr.1.1, hbr.2.symm⟩)
          (mulIndex_ne_zero_iff_finite.mp hmul)
        exact ⟨⟨addIndex_ne_zero_iff_finite.mpr hfin, hmul⟩, heq.symm⟩

/-- **Theorem `\label{indexexists}`**: if $A$ has an ascending chain of ideals $I$ with
consecutive quotients $I_{\beta+1}/I_\beta$ each finite or locally centrally nilpotent, then for
every subbrace $C$, finite additive index, finite multiplicative index, finite index, and
existence of $|A : C|$ are pairwise equivalent. -/
theorem index_tfae_of_ascending_finite_or_locallyCentrallyNilpotent
    {μ : Ordinal.{u}} {I : Ordinal.{u} → Ideal A} (hI : IsAscendingIdealChain μ I)
    (hfac : ∀ β < μ,
      Finite ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))) ∨
        IsLocallyCentrallyNilpotent ((I (β + 1)).map (Ideal.Quotient.mk_surjective (I β))))
    (C : Subbrace A) :
    List.TFAE [C.toAddSubgroup.index ≠ 0, C.toSubgroup.index ≠ 0,
      HasFiniteIndex C, HasBraceIndex C] := by
  tfae_have 1 → 4 := fun h ↦ hasBraceIndex_of_ascending_aux μ hI hfac C (Or.inl h)
  tfae_have 2 → 4 := fun h ↦ hasBraceIndex_of_ascending_aux μ hI hfac C (Or.inr h)
  tfae_have 3 → 4 := fun h ↦ hasBraceIndex_of_ascending_aux μ hI hfac C (Or.inl h.1)
  tfae_have 4 → 1 := fun h ↦ h.1.1; tfae_have 4 → 2 := fun h ↦ h.1.2
  tfae_have 4 → 3 := fun h ↦ h.1; tfae_finish

end IndexExists

/-! ### 4. Theorem (L813–826): Large Ideal Core when $B / \zeta_2(B)$ Is Finite -/

section LargeIdealCore

variable {A : Type*} [SkewLeftBrace A]

private lemma isIdeal_of_le_center {S : Subbrace A} (hS : S ≤ (center A).toSubbrace) :
    S.IsIdeal := by
  rw [Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff, Subbrace.isLeftIdeal_iff]
  exact ⟨⟨fun a x hx ↦ (sub_eq_zero.mp (star_eq_lambdaFun_sub a x ▸
      (mem_center_iff_star_eq_zero.mp (hS hx)).2.1 a)).symm ▸ hx,
    ⟨fun n hn g ↦ by
      rw [← (mem_center_iff.mp (hS hn)).2.1 g, add_assoc, add_neg_cancel, add_zero]; exact hn⟩⟩,
    fun u hu a ↦ by rw [(mem_center_iff_star_eq_zero.mp (hS hu)).1 a]; exact S.zero_mem'⟩

private lemma map_upperCentralSeries_two_le {B : Type*} [SkewLeftBrace B]
    {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) :
    (upperCentralSeries A 2).map hf ≤ upperCentralSeries B 2 := by
  have h1 : (upperCentralSeries A 1).map hf ≤ upperCentralSeries B 1 := by
    rw [upperCentralSeries_one, upperCentralSeries_one]; exact map_center_le hf
  rintro _ ⟨a, ha, rfl⟩
  have ha' := (mem_upperCentralSeries_succ_iff (n := 1)).mp ha
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff]
  exact ⟨fun b ↦ let ⟨x, hx⟩ := hf b; hx ▸ f.map_star a x ▸ h1 ⟨_, ha'.1 x, rfl⟩,
    fun b ↦ let ⟨x, hx⟩ := hf b; hx ▸ f.map_star x a ▸ h1 ⟨_, ha'.2.1 x, rfl⟩,
    fun b ↦ let ⟨x, hx⟩ := hf b
      hx ▸ (by rw [← f.map_add, ← f.map_sub, ← f.map_sub]; exact h1 ⟨_, ha'.2.2 x, rfl⟩)⟩

private lemma finite_of_idealCore_eq_bot {B : Type*} [SkewLeftBrace B]
    (hZ2 : Finite (B ⧸ (upperCentralSeries B 2).toAddSubgroup))
    {C : Subbrace B} (hC : HasFiniteIndex C) (hcore : idealCore C = ⊥) : Finite B := by
  classical
  let C₂ : Subbrace B := C ⊓ (upperCentralSeries B 2).toSubbrace
  have hC₂_fin : HasFiniteIndex C₂ :=
    hC.inf (hasBraceIndex_ideal_of_finite_quotient (upperCentralSeries B 2) hZ2).1.1
  have hdisj : C₂ ⊓ (center B).toSubbrace = ⊥ := by
    have hle : Ideal.ofSubbrace (C₂ ⊓ (center B).toSubbrace) (isIdeal_of_le_center inf_le_right) ≤
        idealCore C₂ := le_idealCore_iff.mpr inf_le_left
    rw [le_bot_iff.mp ((idealCore_mono inf_le_left).trans hcore.le)] at hle
    exact le_bot_iff.mp (show C₂ ⊓ (center B).toSubbrace ≤ (⊥ : Ideal B).toSubbrace from hle)
  have : Finite (B ⧸ C₂.toAddSubgroup) := addIndex_ne_zero_iff_finite.mp hC₂_fin.1
  have : Finite (center B) := Finite.of_injective
    (fun z : center B ↦ QuotientAddGroup.mk (s := C₂.toAddSubgroup) z.1) fun z₁ z₂ hEq ↦
      Subtype.ext <| neg_add_eq_zero.mp (Subbrace.mem_bot.mp (hdisj ▸
        ⟨QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq), add_mem (neg_mem z₁.2) z₂.2⟩))
  let qZ := Ideal.Quotient.mk (center B)
  have hC₂_map_le : C₂.map qZ ≤ (center (B ⧸ (center B).toAddSubgroup)).toSubbrace := by
    rintro _ ⟨c, hc, rfl⟩
    have hc2 : c ∈ upperCentralSeries B 2 := hc.2
    rw [upperCentralSeries_succ, upperCentralSeries_one] at hc2; exact hc2
  let K : Ideal B := (Ideal.ofSubbrace (C₂.map qZ) (isIdeal_of_le_center hC₂_map_le)).comap qZ
  have hK_eq_sup : K.toSubbrace = C₂.supIdeal (center B) := by
    ext x; simp only [K, Ideal.mem_toSubbrace, Ideal.mem_comap, Ideal.mem_ofSubbrace,
      Subbrace.mem_map, Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]
    exact ⟨fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, -c + x,
        QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hce), by simp⟩,
      fun ⟨c, hc, z, hz, hEq⟩ ↦ ⟨c, hc, by
        rw [← hEq, qZ.map_add, (Ideal.Quotient.mk_eq_zero_iff (center B)).mpr hz, add_zero]⟩⟩
  have hC₂_le_K : C₂ ≤ K.toSubbrace := hK_eq_sup ▸ fun _ hx ↦ AddSubgroup.mem_sup_left hx
  have : Finite (B ⧸ K.toAddSubgroup) := Finite.of_surjective
    (show B ⧸ C₂.toAddSubgroup → B ⧸ K.toAddSubgroup from
      Quotient.lift (fun b : B ↦ QuotientAddGroup.mk (s := K.toAddSubgroup) b) fun _ _ hab ↦
        Quotient.sound' (QuotientAddGroup.leftRel_apply.mpr
          (hC₂_le_K (QuotientAddGroup.leftRel_apply.mp hab))))
    fun y ↦ Quotient.inductionOn' y fun b ↦ ⟨QuotientAddGroup.mk b, rfl⟩
  have hC₂_abel : ∀ x ∈ C₂, ∀ y ∈ C₂, x + y = y + x ∧ x * y = y * x ∧ x * y = x + y ∧
      star x y = 0 := fun x hx y hy ↦ by
    have hq_mem : qZ x ∈ center (B ⧸ (center B).toAddSubgroup) := hC₂_map_le ⟨x, hx, rfl⟩
    have hstar0 : star x y = 0 := Subbrace.mem_bot.mp (hdisj ▸ ⟨C₂.star_mem hx hy,
      (Ideal.Quotient.mk_eq_zero_iff (center B)).mp (qZ.map_star x y ▸
        (mem_center_iff_star_eq_zero.mp hq_mem).1 (qZ y))⟩)
    have hcomm0 : x + y - x - y = 0 := Subbrace.mem_bot.mp (hdisj ▸
      ⟨sub_mem (sub_mem (C₂.add_mem' hx hy) hx) hy, (Ideal.Quotient.mk_eq_zero_iff (center B)).mp
        (by rw [qZ.map_sub, qZ.map_sub, qZ.map_add]; exact (mem_center_iff_star_eq_zero.mp
          hq_mem).2.2 (qZ y))⟩)
    have hmc1 : x * y * x⁻¹ * y⁻¹ = 0 := Subbrace.mem_bot.mp (hdisj ▸
      ⟨C₂.mul_mem' (C₂.mul_mem' (C₂.mul_mem' hx hy) (C₂.inv_mem' hx)) (C₂.inv_mem' hy),
        (Ideal.Quotient.mk_eq_one_iff (center B)).mp (by
          rw [qZ.map_mul, qZ.map_mul, qZ.map_mul, qZ.map_inv, qZ.map_inv,
            (mem_center_iff.mp hq_mem).2.2 (qZ y)]; group)⟩)
    exact ⟨sub_eq_iff_eq_add.mp (sub_eq_zero.mp hcomm0),
      by calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = y * x := by rw [hmc1.trans one_eq_zero.symm, one_mul],
      by rw [mul_eq_add_star_add, hstar0, add_zero], hstar0⟩
  have hfin_C₂ : Finite C₂ := by
    by_contra hinf
    have : Infinite C₂ := not_finite_iff_infinite.mp hinf
    let _ : Fintype (B ⧸ K.toAddSubgroup) := Fintype.ofFinite _
    let S : Finset B := Finset.univ.image (fun q : B ⧸ K.toAddSubgroup ↦ Quotient.out q)
    have hZ2_mem : ∀ (c : C₂) (b : B),
        -c.1 - b + c.1 + b ∈ center B ∧ c.1⁻¹ * b⁻¹ * c.1 * b ∈ center B ∧
        star c.1 b ∈ center B ∧ star b c.1 ∈ center B := fun c b ↦
      have hq : qZ c.1 ∈ center (B ⧸ (center B).toAddSubgroup) := hC₂_map_le ⟨c.1, c.2, rfl⟩
      ⟨(Ideal.Quotient.mk_eq_zero_iff (center B)).mp <| by
          rw [qZ.map_add, qZ.map_add, qZ.map_sub, qZ.map_neg, sub_eq_add_neg,
            add_assoc (-qZ c.1), ((mem_center_iff.mp hq).2.1 (-qZ b)).symm]; simp,
        (Ideal.Quotient.mk_eq_one_iff (center B)).mp <| by
          rw [qZ.map_mul, qZ.map_mul, qZ.map_mul, qZ.map_inv, qZ.map_inv, mul_assoc (qZ c.1)⁻¹,
            ((mem_center_iff.mp hq).2.2 (qZ b)⁻¹).symm]; group,
        (Ideal.Quotient.mk_eq_zero_iff (center B)).mp
          (qZ.map_star c.1 b ▸ (mem_center_iff_star_eq_zero.mp hq).1 (qZ b)),
        (Ideal.Quotient.mk_eq_zero_iff (center B)).mp
          (qZ.map_star b c.1 ▸ (mem_center_iff_star_eq_zero.mp hq).2.1 (qZ b))⟩
    let Φ : C₂ → (S → center B × center B × center B × center B) := fun c s ↦
      (⟨_, (hZ2_mem c s.1).1⟩, ⟨_, (hZ2_mem c s.1).2.1⟩,
       ⟨_, (hZ2_mem c s.1).2.2.1⟩, ⟨_, (hZ2_mem c s.1).2.2.2⟩)
    obtain ⟨c₁, c₂, hne, hΦ⟩ := Finite.exists_ne_map_eq_of_infinite Φ
    let d : B := c₁.1 - c₂.1; have hd_mem : d ∈ C₂ := sub_mem c₁.2 c₂.2
    have hc₂_inv : c₂.1⁻¹ = -c₂.1 := inv_eq_of_mul_eq_one_right <|
      ((hC₂_abel c₂.1 c₂.2 (-c₂.1) (C₂.neg_mem' c₂.2)).2.2.1).trans
        ((add_neg_cancel c₂.1).trans one_eq_zero.symm)
    have hd_mul : d = c₁.1 * c₂.1⁻¹ := by
      rw [hc₂_inv, (hC₂_abel c₁.1 c₁.2 (-c₂.1) (C₂.neg_mem' c₂.2)).2.2.1]; exact sub_eq_add_neg _ _
    have hd_S : ∀ s ∈ S, d + s = s + d ∧ d * s = s * d ∧ star d s = 0 ∧ star s d = 0 :=
      fun s hs ↦ by
        have hEq := congrFun hΦ ⟨s, hs⟩
        have h1 : -c₁.1 - s + c₁.1 + s = -c₂.1 - s + c₂.1 + s := congrArg (fun t ↦ (t.1 : B)) hEq
        have h2 : c₁.1⁻¹ * s⁻¹ * c₁.1 * s = c₂.1⁻¹ * s⁻¹ * c₂.1 * s :=
          congrArg (fun t ↦ (t.2.1 : B)) hEq
        have h3 : star c₁.1 s = star c₂.1 s := congrArg (fun t ↦ (t.2.2.1 : B)) hEq
        have h4 : star s c₁.1 = star s c₂.1 := congrArg (fun t ↦ (t.2.2.2 : B)) hEq
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hinv : -s + d + s = d := by
            rw [show -s + d + s = (c₁.1 + (-c₁.1 - s + c₁.1 + s)) + -(c₂.1 + (-c₂.1 - s + c₂.1 + s))
              by simp [d, sub_eq_add_neg, add_assoc], h1, neg_add_rev]; simp [d, sub_eq_add_neg,
              add_assoc]
          rw [show d + s = s + (-s + d + s) by simp [add_assoc], hinv]
        · have hinv : s⁻¹ * d * s = d := by
            rw [show s⁻¹ * d * s = (c₁.1 * (c₁.1⁻¹ * s⁻¹ * c₁.1 * s)) *
              (c₂.1 * (c₂.1⁻¹ * s⁻¹ * c₂.1 * s))⁻¹ by rw [hd_mul]; group,
              mul_inv_rev, ← h2, hd_mul]; group
          rw [show d * s = s * (s⁻¹ * d * s) by group, hinv]
        · have hlam : lambdaFun c₁.1 s = lambdaFun c₂.1 s := by
            rw [lambdaFun_eq_star_add, lambdaFun_eq_star_add, h3]
          rw [star_eq_lambdaFun_sub, show d = c₂.1⁻¹ * c₁.1 by
              rw [hd_mul, (hC₂_abel c₁.1 c₁.2 c₂.1⁻¹ (C₂.inv_mem' c₂.2)).2.1],
            lambdaFun_mul, hlam, lambdaFun_inv_self, sub_self]
        · rw [star_eq_lambdaFun_sub, show d = c₁.1 - c₂.1 from rfl, lambdaFun_sub,
            lambdaFun_eq_star_add, lambdaFun_eq_star_add,
            (mem_center_iff.mp (hZ2_mem c₁ s).2.2.2).2.1 c₁.1,
            (mem_center_iff.mp (hZ2_mem c₂ s).2.2.2).2.1 c₂.1, h4]; simp
    have hd_center : d ∈ center B := by
      have hcomm_K : ∀ k ∈ K, d + k = k + d ∧ d * k = k * d ∧ star d k = 0 ∧ star k d = 0 :=
        fun k hk ↦ by
          obtain ⟨c, hc, z, hz, rfl⟩ := (AddSubgroup.mem_sup_of_normal_right
            (s := C₂.toAddSubgroup) (t := (center B).toAddSubgroup)).mp
            (hK_eq_sup ▸ (show k ∈ K.toSubbrace from hk))
          have hcz_mul : c + z = c * z := by
            rw [(mem_center_iff_eq.mp hz c).2.1.symm, (mem_center_iff_eq.mp hz c).1.symm,
              (mem_center_iff_eq.mp hz c).2.2]
          have hdc := hC₂_abel d hd_mem c hc; have hcd := hC₂_abel c hc d hd_mem
          have hdz := mem_center_iff_eq.mp hz d; have hdzs := mem_center_iff_star_eq_zero.mp hz
          exact ⟨by rw [← add_assoc, hdc.1, add_assoc, ← hdz.2.1, ← add_assoc],
            by rw [hcz_mul, ← mul_assoc, hdc.2.1, mul_assoc, ← hdz.2.2, ← mul_assoc],
            by rw [star_add, hdc.2.2.2, zero_add, hdzs.2.1 d, add_zero, sub_self],
            by rw [hcz_mul, mul_star, hdzs.1 d, star_zero_right, add_zero, hcd.2.2.2, zero_add]⟩
      have hd_all : ∀ b : B, d + b = b + d ∧ d * b = b * d ∧ star d b = 0 ∧ star b d = 0 :=
        fun b ↦ by
          let s : B := Quotient.out (Ideal.Quotient.mk K b)
          have hEq : Ideal.Quotient.mk K b = Ideal.Quotient.mk K s := (Quotient.out_eq _).symm
          have hba : b = (b - s) + s := (by simp); have hbm : b = (b * s⁻¹) * s := (by group)
          have hds := hd_S s (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hdk_a := hcomm_K (b - s) ((Ideal.Quotient.mk_eq_zero_iff K).mp <| by
            rw [(Ideal.Quotient.mk K).map_sub, hEq, sub_self])
          have hdk_m := hcomm_K (b * s⁻¹) ((Ideal.Quotient.mk_eq_one_iff K).mp <| by
            rw [(Ideal.Quotient.mk K).map_mul, (Ideal.Quotient.mk K).map_inv, hEq, mul_inv_cancel])
          exact ⟨by conv_lhs => rw [hba]; rw [← add_assoc, hdk_a.1, add_assoc, hds.1, ← add_assoc,
              ← hba],
            by conv_lhs => rw [hbm]; rw [← mul_assoc, hdk_m.2.1, mul_assoc, hds.2.1, ← mul_assoc,
              ← hbm],
            by rw [hba, star_add, hdk_a.2.2.1, zero_add, hds.2.2.1, add_zero, sub_self],
            by rw [hbm, mul_star, hds.2.2.2, star_zero_right, add_zero, hdk_m.2.2.2, zero_add]⟩
      exact mem_center_iff_star_eq_zero.mpr ⟨fun b ↦ (hd_all b).2.2.1, fun b ↦ (hd_all b).2.2.2,
        fun b ↦ by rw [(hd_all b).1, add_sub_cancel_right, sub_self]⟩
    exact hne (Subtype.ext (sub_eq_zero.mp (Subbrace.mem_bot.mp (hdisj ▸ ⟨hd_mem, hd_center⟩))))
  have : Finite C₂.toAddSubgroup := hfin_C₂
  exact Nat.finite_of_card_ne_zero (by
    rw [← C₂.toAddSubgroup.card_mul_index]; exact mul_ne_zero Nat.card_pos.ne' hC₂_fin.1)

/-- **Theorem (lines 813–826)**: if $A / \zeta_2(A)$ is finite and $C$ is any finite-index
subbrace of $A$, then $A / C_A$ is finite. -/
theorem finite_quotient_idealCore_of_finite_quotient_upperCentralSeries_two
    (hZ2 : Finite (A ⧸ (upperCentralSeries A 2).toAddSubgroup))
    {C : Subbrace A} (hC : HasFiniteIndex C) :
    Finite (A ⧸ (idealCore C).toAddSubgroup) := by
  let I : Ideal A := idealCore C; let q := Ideal.Quotient.mk I
  have hsup_eq : C.supIdeal I = C := by
    ext a; rw [Subbrace.mem_supIdeal, AddSubgroup.mem_sup_of_normal_right]
    exact ⟨fun ⟨c, hc, _, hu, hEq⟩ ↦ hEq ▸ C.add_mem' hc (idealCore_le C hu),
      fun ha ↦ ⟨a, ha, 0, I.zero_mem', add_zero a⟩⟩
  have hq := index_quotient_supIdeal C I; rw [hsup_eq] at hq
  have hZ2_quot : Finite ((A ⧸ I.toAddSubgroup) ⧸
      (upperCentralSeries (A ⧸ I.toAddSubgroup) 2).toAddSubgroup) :=
    Finite.of_surjective (show A ⧸ (upperCentralSeries A 2).toAddSubgroup →
        (A ⧸ I.toAddSubgroup) ⧸ (upperCentralSeries (A ⧸ I.toAddSubgroup) 2).toAddSubgroup from
      Quotient.lift (fun a : A ↦ QuotientAddGroup.mk (q a)) fun a b hab ↦ Quotient.sound' <| by
        have hmem : q (-a + b) ∈ upperCentralSeries (A ⧸ I.toAddSubgroup) 2 :=
          map_upperCentralSeries_two_le (Ideal.Quotient.mk_surjective I)
            ⟨-a + b, QuotientAddGroup.leftRel_apply.mp hab, rfl⟩
        rw [QuotientAddGroup.leftRel_apply]; simpa [q.map_add, q.map_neg] using hmem)
      fun y ↦ Quotient.inductionOn' y fun x ↦
        let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective I x
        ⟨QuotientAddGroup.mk a, congrArg QuotientAddGroup.mk ha⟩
  exact finite_of_idealCore_eq_bot hZ2_quot ⟨hq.1 ▸ hC.1, hq.2 ▸ hC.2⟩ (idealCore_quotient_eq_bot C)

end LargeIdealCore

end Papers.arxiv_2310_07474
