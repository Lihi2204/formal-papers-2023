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

public import PaperLib.Algebra.SkewBrace.JordanHolder

/-!
# Preliminaries for Central Nilpotency of Left Skew Braces

Foundational definitions and structural APIs from Section 2 of
arXiv:2310.07474, isolated inside `namespace Papers.arxiv_2310_07474` and built on the canonical
`SkewLeftBrace` carriers of `PaperLib.Algebra.SkewBrace`.

## Main declarations

- **Fixed-point left ideal, ideal core, minimality/maximality, and left+strong join**:
  `Papers.arxiv_2310_07474.fixSubbrace`, `Papers.arxiv_2310_07474.isLeftIdeal_fixSubbrace`,
  `Papers.arxiv_2310_07474.center_eq_socle_inf_fix`, `Papers.arxiv_2310_07474.idealCore`,
  `Papers.arxiv_2310_07474.IsMinimalSubbrace`, `Papers.arxiv_2310_07474.IsMaximalSubbrace`,
  `Papers.arxiv_2310_07474.IsMaximalLeftIdeal`, `Papers.arxiv_2310_07474.IsMaximalIdeal`,
  `Papers.arxiv_2310_07474.supStrongLeftIdeal`.
- **Finite generation and finite-support closure**: `Papers.arxiv_2310_07474.IsFGSubbrace`,
  `Papers.arxiv_2310_07474.IsFG`,
  `Papers.arxiv_2310_07474.mem_subbrace_closure_iff_exists_finset`,
  `Papers.arxiv_2310_07474.mem_ideal_closure_iff_exists_fg`.
- **Derived series and solvability**: `Papers.arxiv_2310_07474.derivedSeries`,
  `Papers.arxiv_2310_07474.derivedIdeal`, `Papers.arxiv_2310_07474.IsSolvableIdeal`,
  `Papers.arxiv_2310_07474.IsSolvable`, `Papers.arxiv_2310_07474.derivedLength`,
  `Papers.arxiv_2310_07474.isAbelian_iff_derivedIdeal_eq_bot`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - `\label{sec:prelim}` (Preliminaries): `fixSubbrace`, `idealCore`, `IsMinimalSubbrace`,
    `IsMaximalSubbrace`, `IsMaximalLeftIdeal`, `IsMaximalIdeal`, `supStrongLeftIdeal`,
    `IsFGSubbrace`, `IsFG`, `derivedSeries`, `derivedIdeal`, `IsSolvableIdeal`, `IsSolvable`,
    `derivedLength`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Fixed-Point Left Ideal, Ideal Core, Minimality/Maximality, and Left+Strong Join -/

section Preliminaries

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- The **fixed-point left ideal** $\mathrm{Fix}(A) = \{a \in A \mid \forall b \in A,\;
\lambda_b(a) = a\}$ of a skew left brace $A$, bundled as a subbrace. -/
def fixSubbrace : Subbrace A where
  carrier := {a : A | ∀ b : A, lambdaFun b a = a}
  zero_mem' b := lambdaFun_zero_right b
  add_mem' {x y} hx hy b := by rw [lambdaFun_add, hx b, hy b]
  neg_mem' {x} hx b := by rw [lambdaFun_neg, hx b]
  mul_mem' {x y} hx hy b := by rw [mul_eq_add_lambdaFun, hy x, lambdaFun_add, hx b, hy b]
  inv_mem' {x} hx b := by
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, lambdaFun_neg, hx x⁻¹]
    rw [hinv, lambdaFun_neg, hx b]

variable (A) in
theorem fixSubbrace_def :
    (fixSubbrace A : Set A) = {a : A | ∀ b : A, lambdaFun b a = a} := by rfl

@[simp, grind =]
theorem mem_fixSubbrace_iff {a : A} : a ∈ fixSubbrace A ↔ ∀ b : A, lambdaFun b a = a := Iff.rfl

/-- Elementwise star-product characterization of `fixSubbrace A`. -/
theorem mem_fixSubbrace_iff_star_eq_zero {a : A} :
    a ∈ fixSubbrace A ↔ ∀ b : A, star b a = 0 := by
  rw [mem_fixSubbrace_iff]
  exact forall_congr' fun _ ↦ by rw [star_eq_lambdaFun_sub, sub_eq_zero]

/-- `fixSubbrace A` is a left ideal of $A$. -/
theorem isLeftIdeal_fixSubbrace : (fixSubbrace A).IsLeftIdeal := fun a _ hx b ↦ by rw [hx a, hx b]

/-- $\zeta(A) = \mathrm{Soc}(A) \cap \mathrm{Fix}(A)$. -/
theorem center_eq_socle_inf_fix :
    (center A).toSubbrace = (socle A).toSubbrace ⊓ fixSubbrace A := by
  ext a
  simp only [Ideal.mem_toSubbrace, Subbrace.mem_inf, mem_center_iff_star_eq_zero,
    mem_socle_iff_star_eq_zero, mem_fixSubbrace_iff_star_eq_zero]
  tauto

/-- The **ideal core** $S_A$ (`idealCore S : Ideal A`) of a subbrace $S$ of $A$. -/
noncomputable def idealCore (S : Subbrace A) : Ideal A :=
  sSup {I : Ideal A | I.toSubbrace ≤ S}

theorem idealCore_def (S : Subbrace A) :
    idealCore S = sSup {I : Ideal A | I.toSubbrace ≤ S} := by rfl

private lemma sSup_ideal_toSubbrace_le {𝒮 : Set (Ideal A)} {S : Subbrace A}
    (h𝒮 : ∀ I ∈ 𝒮, I.toSubbrace ≤ S) : (sSup 𝒮).toSubbrace ≤ S := by
  classical
  let U : Ideal A :=
    { carrier := {x : A | ∃ F : Finset (Ideal A), (F : Set (Ideal A)) ⊆ 𝒮 ∧ x ∈ F.sup id}
      zero_mem' := ⟨∅, by simp, zero_mem _⟩
      add_mem' := fun ⟨F₁, h₁, hx₁⟩ ⟨F₂, h₂, hx₂⟩ ↦ ⟨F₁ ∪ F₂,
        by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, by
          rw [Finset.sup_union]
          exact add_mem (le_sup_left (a := F₁.sup id) hx₁) (le_sup_right (b := F₂.sup id) hx₂)⟩
      neg_mem' := fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, neg_mem hx⟩
      mul_mem' := fun ⟨F₁, h₁, hx₁⟩ ⟨F₂, h₂, hx₂⟩ ↦ ⟨F₁ ∪ F₂,
        by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, by
          rw [Finset.sup_union]
          exact mul_mem (le_sup_left (a := F₁.sup id) hx₁) (le_sup_right (b := F₂.sup id) hx₂)⟩
      inv_mem' := fun ⟨F, hF, hx⟩ ↦ ⟨F, hF, inv_mem hx⟩
      add_normal' := fun _ ⟨F, hF, hn⟩ g ↦ ⟨F, hF, (F.sup id).add_conj_mem hn g⟩
      lambda_mem' := fun g _ ⟨F, hF, hx⟩ ↦ ⟨F, hF, (F.sup id).lambdaFun_mem g hx⟩
      star_right_mem' := fun _ ⟨F, hF, hu⟩ g ↦ ⟨F, hF, (F.sup id).star_mem_right hu g⟩ }
  have hle : sSup 𝒮 ≤ U := sSup_le fun I hI _ hx ↦
    ⟨{I}, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hI, by simpa⟩
  have hF_le : ∀ F : Finset (Ideal A), (F : Set (Ideal A)) ⊆ 𝒮 →
      (F.sup id).toAddSubgroup ≤ S.toAddSubgroup := fun F ↦ by
    induction F using Finset.induction with
    | empty => intro _; simp
    | insert I F _ ih =>
      intro hF; rw [Finset.sup_insert, Ideal.toAddSubgroup_sup]
      exact sup_le (h𝒮 I (hF (Finset.mem_insert_self I F)))
        (ih fun J hJ ↦ hF (Finset.mem_insert_of_mem hJ))
  exact fun _ hx ↦ let ⟨F, hF, hxF⟩ := hle hx; hF_le F hF hxF

/-- The ideal core $S_A$ is contained in $S$. -/
theorem idealCore_le (S : Subbrace A) : (idealCore S).toSubbrace ≤ S :=
  sSup_ideal_toSubbrace_le fun _ hI ↦ hI

@[simp, grind =]
theorem le_idealCore_iff {I : Ideal A} {S : Subbrace A} :
    I ≤ idealCore S ↔ I.toSubbrace ≤ S := ⟨fun h ↦ le_trans h (idealCore_le S), fun h ↦ le_sSup h⟩

/-- Monotonicity of `idealCore`. -/
theorem idealCore_mono {S T : Subbrace A} (hST : S ≤ T) : idealCore S ≤ idealCore T :=
  le_idealCore_iff.mpr ((idealCore_le S).trans hST)

@[simp, grind =]
theorem idealCore_ideal_eq_self (I : Ideal A) : idealCore I.toSubbrace = I :=
  le_antisymm (idealCore_le I.toSubbrace) (le_idealCore_iff.mpr le_rfl)

/-- In the quotient $A / S_A$, the image of $S$ has trivial ideal core. -/
theorem idealCore_quotient_eq_bot (S : Subbrace A) :
    idealCore (S.map (Ideal.Quotient.mk (idealCore S))) = ⊥ := by
  rw [eq_bot_iff]
  let K : Ideal A :=
    (idealCore (S.map (Ideal.Quotient.mk (idealCore S)))).comap (Ideal.Quotient.mk (idealCore S))
  have hK_le : K.toSubbrace ≤ S := fun a ha ↦ by
    obtain ⟨s, hs, hEq⟩ := (Subbrace.mem_map).mp
      (idealCore_le (S.map (Ideal.Quotient.mk (idealCore S))) ha)
    have hdiff : -s + a ∈ idealCore S := QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq)
    exact (by simp only [add_neg_cancel_left] : a = s + (-s + a)) ▸
      S.add_mem' hs (idealCore_le S hdiff)
  intro q hq; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (idealCore S) q
  exact Ideal.mem_bot.mpr
    ((Ideal.Quotient.mk_eq_zero_iff (idealCore S)).mpr (le_idealCore_iff.mpr hK_le hq))

/-- A subbrace $S$ of $A$ is **minimal** if it is an atom of `Subbrace A`. -/
def IsMinimalSubbrace (S : Subbrace A) : Prop := IsAtom S

theorem isMinimalSubbrace_def (S : Subbrace A) : IsMinimalSubbrace S = IsAtom S := by rfl

@[simp, grind =]
theorem isMinimalSubbrace_iff {S : Subbrace A} : IsMinimalSubbrace S ↔ IsAtom S := Iff.rfl

/-- A subbrace $S$ of $A$ is **maximal** if it is a coatom of `Subbrace A`. -/
def IsMaximalSubbrace (S : Subbrace A) : Prop := IsCoatom S

theorem isMaximalSubbrace_def (S : Subbrace A) : IsMaximalSubbrace S = IsCoatom S := by rfl

@[simp, grind =]
theorem isMaximalSubbrace_iff {S : Subbrace A} : IsMaximalSubbrace S ↔ IsCoatom S := Iff.rfl

/-- A subbrace $S$ of $A$ is a **maximal left ideal** if $S$ is a proper left ideal and no proper
left ideal strictly contains $S$. -/
def IsMaximalLeftIdeal (S : Subbrace A) : Prop :=
  S.IsLeftIdeal ∧ S ≠ ⊤ ∧ ∀ T : Subbrace A, T.IsLeftIdeal → S < T → T = ⊤

theorem isMaximalLeftIdeal_def (S : Subbrace A) : IsMaximalLeftIdeal S =
    (S.IsLeftIdeal ∧ S ≠ ⊤ ∧ ∀ T : Subbrace A, T.IsLeftIdeal → S < T → T = ⊤) := by rfl

@[simp, grind =]
theorem isMaximalLeftIdeal_iff {S : Subbrace A} :
    IsMaximalLeftIdeal S ↔
      S.IsLeftIdeal ∧ S ≠ ⊤ ∧ ∀ T : Subbrace A, T.IsLeftIdeal → S < T → T = ⊤ := Iff.rfl

/-- An ideal $I$ of $A$ is **maximal** if it is a coatom of `Ideal A`. -/
def IsMaximalIdeal (I : Ideal A) : Prop := IsCoatom I

theorem isMaximalIdeal_def (I : Ideal A) : IsMaximalIdeal I = IsCoatom I := by rfl

@[simp, grind =]
theorem isMaximalIdeal_iff {I : Ideal A} : IsMaximalIdeal I ↔ IsCoatom I := Iff.rfl

/-- Join `supStrongLeftIdeal hL hI` of a left ideal $L$ and a strong left ideal $I$, forming a
left ideal with underlying set $L + I = L \cdot I$. -/
def supStrongLeftIdeal {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) : Subbrace A :=
  Subbrace.ofLambdaInvariant (L.toAddSubgroup ⊔ I.toAddSubgroup) fun a _ hx ↦ by
    have : I.toAddSubgroup.Normal := hI.addNormal
    obtain ⟨l, hl, u, hu, rfl⟩ :=
      (AddSubgroup.mem_sup_of_normal_right (s := L.toAddSubgroup) (t := I.toAddSubgroup)).mp hx
    rw [lambdaFun_add]
    exact (L.toAddSubgroup ⊔ I.toAddSubgroup).add_mem
      (AddSubgroup.mem_sup_left (hL a l hl)) (AddSubgroup.mem_sup_right (hI.isLeftIdeal a u hu))

theorem supStrongLeftIdeal_def {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) :
    (supStrongLeftIdeal hL hI).toAddSubgroup = L.toAddSubgroup ⊔ I.toAddSubgroup := by rfl

@[simp, grind =]
theorem mem_supStrongLeftIdeal_iff {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) {x : A} :
    x ∈ supStrongLeftIdeal hL hI ↔ x ∈ L.toAddSubgroup ⊔ I.toAddSubgroup := Iff.rfl

/-- `supStrongLeftIdeal hL hI` is a left ideal of $A$. -/
theorem isLeftIdeal_supStrongLeftIdeal {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) : (supStrongLeftIdeal hL hI).IsLeftIdeal :=
  Subbrace.isLeftIdeal_ofLambdaInvariant _ _

/-- The underlying set of `supStrongLeftIdeal hL hI` equals `(L : Set A) + (I : Set A)`. -/
theorem coe_supStrongLeftIdeal_add {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) :
    ((supStrongLeftIdeal hL hI : Subbrace A) : Set A) = (L : Set A) + (I : Set A) := by
  have : I.toAddSubgroup.Normal := hI.addNormal
  exact AddSubgroup.add_normal L.toAddSubgroup I.toAddSubgroup

/-- The underlying set of `supStrongLeftIdeal hL hI` equals `(L : Set A) * (I : Set A)`. -/
theorem coe_supStrongLeftIdeal_mul {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) :
    ((supStrongLeftIdeal hL hI : Subbrace A) : Set A) = (L : Set A) * (I : Set A) := by
  rw [coe_supStrongLeftIdeal_add hL hI]; ext x
  simp only [Set.mem_add, Set.mem_mul, SetLike.mem_coe]
  exact ⟨fun ⟨l, hl, u, hu, h⟩ ↦ ⟨l, hl, lambdaFun l⁻¹ u, hI.isLeftIdeal l⁻¹ u hu,
      by rw [← add_eq_mul_lambdaFun_inv, h]⟩,
    fun ⟨l, hl, u, hu, h⟩ ↦ ⟨l, hl, lambdaFun l u, hI.isLeftIdeal l u hu,
      by rw [← mul_eq_add_lambdaFun, h]⟩⟩

/-- `supStrongLeftIdeal hL hI` coincides with `L ⊔ I` in `Subbrace A`. -/
theorem supStrongLeftIdeal_eq_sup {L I : Subbrace A} (hL : L.IsLeftIdeal)
    (hI : I.IsStrongLeftIdeal) : supStrongLeftIdeal hL hI = L ⊔ I := by
  refine le_antisymm ?_ (sup_le (fun _ hx ↦ AddSubgroup.mem_sup_left hx)
    (fun _ hx ↦ AddSubgroup.mem_sup_right hx))
  change (L.toAddSubgroup ⊔ I.toAddSubgroup) ≤ (L ⊔ I : Subbrace A).toAddSubgroup
  exact sup_le (fun _ hx ↦ (le_sup_left : L ≤ L ⊔ I) hx) (fun _ hx ↦ (le_sup_right : I ≤ L ⊔ I) hx)

end Preliminaries

/-! ### 2. Finite Generation and Finite-Support Closure Lemmas -/

section FiniteGeneration

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- A subbrace $S$ of $A$ is **finitely generated** (`IsFGSubbrace S`) if $S = \langle s \rangle$
for some `s : Finset A`. -/
def IsFGSubbrace (S : Subbrace A) : Prop := ∃ s : Finset A, Subbrace.closure (s : Set A) = S

theorem isFGSubbrace_def (S : Subbrace A) :
    IsFGSubbrace S = (∃ s : Finset A, Subbrace.closure (s : Set A) = S) := by rfl

@[simp, grind =]
theorem isFGSubbrace_iff {S : Subbrace A} :
    IsFGSubbrace S ↔ ∃ s : Finset A, Subbrace.closure (s : Set A) = S := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **finitely generated** if `(⊤ : Subbrace A)` is finitely generated. -/
def IsFG : Prop := IsFGSubbrace (⊤ : Subbrace A)

variable (A) in
theorem isFG_def : IsFG A = IsFGSubbrace (⊤ : Subbrace A) := by rfl

variable (A) in
@[simp, grind =]
theorem isFG_iff : IsFG A ↔ IsFGSubbrace (⊤ : Subbrace A) := Iff.rfl

/-- Characterization of `IsFGSubbrace` via finite subsets of $A$. -/
theorem isFGSubbrace_iff_exists_finite_closure {S : Subbrace A} :
    IsFGSubbrace S ↔ ∃ X : Set A, X.Finite ∧ Subbrace.closure X = S := by
  classical
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨(s : Set A), s.finite_toSet, hs⟩,
    fun ⟨X, hX, hcl⟩ ↦ ⟨hX.toFinset, by rwa [Set.Finite.coe_toFinset]⟩⟩

/-- Characterization of `IsFG A` via finite generating subsets. -/
theorem isFG_iff_exists_finite_closure :
    IsFG A ↔ ∃ X : Set A, X.Finite ∧ Subbrace.closure X = ⊤ :=
  isFGSubbrace_iff_exists_finite_closure

/-- Skew left brace homomorphisms transport `Subbrace.closure`. -/
theorem map_subbrace_closure (f : SkewLeftBraceHom A B) (X : Set A) :
    (Subbrace.closure X).map f = Subbrace.closure (f '' X) := by
  refine le_antisymm ?_ (Subbrace.closure_le.mpr fun _ ⟨x, hx, hEq⟩ ↦
    hEq ▸ ⟨x, Subbrace.subset_closure hx, rfl⟩)
  rintro _ ⟨a, ha, rfl⟩
  exact (Subbrace.closure_le.mpr fun x hx ↦ Subbrace.subset_closure ⟨x, hx, rfl⟩ :
    Subbrace.closure X ≤ (Subbrace.closure (f '' X)).comap f) ha

/-- Homomorphic images of finitely generated subbraces are finitely generated. -/
theorem IsFGSubbrace.map {S : Subbrace A} (hS : IsFGSubbrace S) (f : SkewLeftBraceHom A B) :
    IsFGSubbrace (S.map f) := by
  classical
  obtain ⟨s, rfl⟩ := hS; exact ⟨s.image f, by rw [Finset.coe_image, ← map_subbrace_closure]⟩

/-- Binary joins of finitely generated subbraces are finitely generated. -/
theorem IsFGSubbrace.sup {S T : Subbrace A} (hS : IsFGSubbrace S) (hT : IsFGSubbrace T) :
    IsFGSubbrace (S ⊔ T) := by
  classical
  obtain ⟨s, rfl⟩ := hS; obtain ⟨t, rfl⟩ := hT
  refine ⟨s ∪ t, le_antisymm ?_
    (sup_le (Subbrace.closure_mono (by simp)) (Subbrace.closure_mono (by simp)))⟩
  rw [Subbrace.closure_le, Finset.coe_union]
  exact Set.union_subset
    (Subbrace.subset_closure.trans (le_sup_left : Subbrace.closure (s : Set A) ≤ _))
    (Subbrace.subset_closure.trans (le_sup_right : Subbrace.closure (t : Set A) ≤ _))

/-- **Finite-support membership in `Subbrace.closure`**. -/
theorem mem_subbrace_closure_iff_exists_finset {X : Set A} {x : A} :
    x ∈ Subbrace.closure X ↔
      ∃ s : Finset A, (s : Set A) ⊆ X ∧ x ∈ Subbrace.closure (s : Set A) := by
  classical
  let U : Subbrace A :=
    { carrier := {y : A | ∃ s : Finset A, (s : Set A) ⊆ X ∧ y ∈ Subbrace.closure (s : Set A)}
      zero_mem' := ⟨∅, by simp, zero_mem _⟩
      add_mem' := fun ⟨s₁, h₁, hx₁⟩ ⟨s₂, h₂, hx₂⟩ ↦ ⟨s₁ ∪ s₂,
        by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
        add_mem (Subbrace.closure_mono (by simp) hx₁) (Subbrace.closure_mono (by simp) hx₂)⟩
      neg_mem' := fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, neg_mem hx⟩
      mul_mem' := fun ⟨s₁, h₁, hx₁⟩ ⟨s₂, h₂, hx₂⟩ ↦ ⟨s₁ ∪ s₂,
        by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂,
        mul_mem (Subbrace.closure_mono (by simp) hx₁) (Subbrace.closure_mono (by simp) hx₂)⟩
      inv_mem' := fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, inv_mem hx⟩ }
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs, hx⟩ ↦ Subbrace.closure_mono hs hx⟩
  exact (Subbrace.closure_le (S := U).mpr fun y hy ↦
    ⟨{y}, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hy,
      Subbrace.subset_closure (by simp)⟩) hx

/-- **Finite-support membership in `Ideal.closure`**. -/
theorem mem_ideal_closure_iff_exists_fg {X : Set A} {x : A} (hx : x ∈ Ideal.closure X) :
    ∃ (s : Finset A) (F : Subbrace A) (hxF : x ∈ F),
      (s : Set A) ⊆ X ∧ (s : Set A) ⊆ F ∧ IsFGSubbrace F ∧
        (⟨x, hxF⟩ : F) ∈ Ideal.closure ({y : F | y.1 ∈ s} : Set F) := by
  classical
  have hlift : ∀ {s₁ s₂ : Finset A} {F₁ F₂ : Subbrace A} (hs : s₁ ⊆ s₂) (hF : F₁ ≤ F₂)
      {a : A} (ha₁ : a ∈ F₁),
      (⟨a, ha₁⟩ : F₁) ∈ Ideal.closure ({y : F₁ | y.1 ∈ s₁} : Set F₁) →
        (⟨a, hF ha₁⟩ : F₂) ∈ Ideal.closure ({y : F₂ | y.1 ∈ s₂} : Set F₂) := by
    intro s₁ s₂ F₁ F₂ hs hF a ha₁ hmem
    let ι : SkewLeftBraceHom F₁ F₂ :=
      { toFun := fun y ↦ ⟨y.1, hF y.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact (Ideal.closure_le.mpr fun y hy ↦ Ideal.subset_closure (hs hy) :
      Ideal.closure ({y : F₁ | y.1 ∈ s₁} : Set F₁) ≤
        (Ideal.closure ({y : F₂ | y.1 ∈ s₂} : Set F₂)).comap ι) hmem
  have hstep : ∀ (s : Finset A) (F : Subbrace A),
      (s : Set A) ⊆ F → IsFGSubbrace F → ∀ g : A,
        ∃ G : Subbrace A, F ≤ G ∧ g ∈ G ∧ (s : Set A) ⊆ G ∧ IsFGSubbrace G :=
    fun s F hF hfg g ↦ by
      let G : Subbrace A := F ⊔ Subbrace.closure ({g} : Set A)
      have hFG : F ≤ G := le_sup_left
      have hgG : g ∈ G := (le_sup_right : Subbrace.closure ({g} : Set A) ≤ G)
        (Subbrace.subset_closure rfl)
      exact ⟨G, hFG, hgG, hF.trans hFG, hfg.sup ⟨{g}, by rw [Finset.coe_singleton]⟩⟩
  let U : Ideal A :=
    { carrier := {a : A | ∃ (s : Finset A) (F : Subbrace A) (haF : a ∈ F),
        (s : Set A) ⊆ X ∧ (s : Set A) ⊆ F ∧ IsFGSubbrace F ∧
          (⟨a, haF⟩ : F) ∈ Ideal.closure ({y : F | y.1 ∈ s} : Set F)}
      zero_mem' := ⟨∅, ⊥, zero_mem ⊥, by simp, by simp,
        ⟨∅, le_antisymm (Subbrace.closure_le.mpr (by simp)) bot_le⟩, zero_mem _⟩
      add_mem' := by
        rintro a b ⟨s₁, F₁, ha₁, hs₁, hF₁, hfg₁, hm₁⟩ ⟨s₂, F₂, hb₂, hs₂, hF₂, hfg₂, hm₂⟩
        have h1 : F₁ ≤ F₁ ⊔ F₂ := le_sup_left; have h2 : F₂ ≤ F₁ ⊔ F₂ := le_sup_right
        refine ⟨s₁ ∪ s₂, F₁ ⊔ F₂, add_mem (h1 ha₁) (h2 hb₂), ?_, ?_, hfg₁.sup hfg₂,
          add_mem (hlift Finset.subset_union_left h1 ha₁ hm₁)
            (hlift Finset.subset_union_right h2 hb₂ hm₂)⟩
        · rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
        · rw [Finset.coe_union]; exact Set.union_subset (hF₁.trans h1) (hF₂.trans h2)
      neg_mem' := fun ⟨s, F, haF, hs, hF, hfg, hm⟩ ↦ ⟨s, F, neg_mem haF, hs, hF, hfg, neg_mem hm⟩
      mul_mem' := by
        rintro a b ⟨s₁, F₁, ha₁, hs₁, hF₁, hfg₁, hm₁⟩ ⟨s₂, F₂, hb₂, hs₂, hF₂, hfg₂, hm₂⟩
        have h1 : F₁ ≤ F₁ ⊔ F₂ := le_sup_left; have h2 : F₂ ≤ F₁ ⊔ F₂ := le_sup_right
        refine ⟨s₁ ∪ s₂, F₁ ⊔ F₂, mul_mem (h1 ha₁) (h2 hb₂), ?_, ?_, hfg₁.sup hfg₂,
          mul_mem (hlift Finset.subset_union_left h1 ha₁ hm₁)
            (hlift Finset.subset_union_right h2 hb₂ hm₂)⟩
        · rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
        · rw [Finset.coe_union]; exact Set.union_subset (hF₁.trans h1) (hF₂.trans h2)
      inv_mem' := fun ⟨s, F, haF, hs, hF, hfg, hm⟩ ↦ ⟨s, F, inv_mem haF, hs, hF, hfg, inv_mem hm⟩
      add_normal' := by
        rintro a ⟨s, F, haF, hs, hF, hfg, hm⟩ g
        obtain ⟨G, hFG, hgG, hsG, hGfg⟩ := hstep s F hF hfg g
        exact ⟨s, G, G.add_mem' (G.add_mem' hgG (hFG haF)) (G.neg_mem' hgG), hs, hsG, hGfg,
          (Ideal.closure _).add_conj_mem (hlift Finset.Subset.rfl hFG haF hm) ⟨g, hgG⟩⟩
      lambda_mem' := by
        rintro g a ⟨s, F, haF, hs, hF, hfg, hm⟩
        obtain ⟨G, hFG, hgG, hsG, hGfg⟩ := hstep s F hF hfg g
        have hmem := (Ideal.closure _).lambdaFun_mem ⟨g, hgG⟩ (hlift Finset.Subset.rfl hFG haF hm)
        exact ⟨s, G, G.lambdaFun_mem hgG (hFG haF), hs, hsG, hGfg, hmem⟩
      star_right_mem' := by
        rintro a ⟨s, F, haF, hs, hF, hfg, hm⟩ g
        obtain ⟨G, hFG, hgG, hsG, hGfg⟩ := hstep s F hF hfg g
        have hmem := (Ideal.closure _).star_mem_right (hlift Finset.Subset.rfl hFG haF hm) ⟨g, hgG⟩
        exact ⟨s, G, G.star_mem (hFG haF) hgG, hs, hsG, hGfg, hmem⟩ }
  refine (Ideal.closure_le (I := U).mpr fun a ha ↦ ?_) hx
  let F : Subbrace A := Subbrace.closure ({a} : Set A)
  have haF : a ∈ F := Subbrace.subset_closure rfl
  exact ⟨{a}, F, haF, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact ha,
    by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact haF,
    ⟨{a}, by rw [Finset.coe_singleton]⟩, Ideal.subset_closure (by simp)⟩

end FiniteGeneration

/-! ### 3. Derived Series, Solvability, and Derived Length -/

section DerivedSeries

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- The **derived series** $\partial_n(I)$ (`derivedSeries I n : Ideal A`) of an ideal $I$ with
respect to $A$. -/
def derivedSeries (I : Ideal A) : ℕ → Ideal A
  | 0 => I
  | n + 1 => idealCommutator (derivedSeries I n) (derivedSeries I n)

theorem derivedSeries_def (I : Ideal A) (n : ℕ) :
    derivedSeries I n = Nat.rec I (fun _ K ↦ idealCommutator K K) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun K ↦ idealCommutator K K) ih

@[simp, grind =]
theorem derivedSeries_zero (I : Ideal A) : derivedSeries I 0 = I := by rfl

@[simp, grind =]
theorem derivedSeries_succ (I : Ideal A) (n : ℕ) :
    derivedSeries I (n + 1) = idealCommutator (derivedSeries I n) (derivedSeries I n) := by rfl

variable (A) in
/-- The **derived ideal** $\partial(A) = [\top, \top]^A$ (`derivedIdeal A : Ideal A`) of $A$. -/
def derivedIdeal : Ideal A := derivedSeries (⊤ : Ideal A) 1

variable (A) in
theorem derivedIdeal_def : derivedIdeal A = idealCommutator (⊤ : Ideal A) ⊤ := by rfl

/-- Antitonicity of `derivedSeries I`. -/
theorem derivedSeries_antitone (I : Ideal A) : Antitone (derivedSeries I) :=
  antitone_nat_of_succ_le fun n ↦ idealCommutator_le_left (derivedSeries I n) (derivedSeries I n)

/-- Monotonicity of `derivedSeries` in the ideal argument. -/
theorem derivedSeries_mono {I J : Ideal A} (hIJ : I ≤ J) (n : ℕ) :
    derivedSeries I n ≤ derivedSeries J n := by
  induction n with
  | zero => exact hIJ
  | succ _ ih => exact idealCommutator_mono ih ih

/-- Surjective skew left brace homomorphisms preserve `derivedSeries`. -/
theorem map_derivedSeries {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (I : Ideal A) (n : ℕ) : (derivedSeries I n).map hf = derivedSeries (I.map hf) n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [derivedSeries_succ, map_idealCommutator hf, ih, derivedSeries_succ]

/-- For any subbrace $S \le A$, `derivedSeries (⊤ : Ideal S) n` maps into
`derivedSeries (⊤ : Ideal A) n`. -/
theorem derivedSeries_subbrace_le (S : Subbrace A) (n : ℕ) :
    (derivedSeries (⊤ : Ideal S) n).toSubbrace.map S.subtype ≤
      (derivedSeries (⊤ : Ideal A) n).toSubbrace := by
  induction n with
  | zero => intro _ _; exact Ideal.mem_top _
  | succ n ih =>
    rintro _ ⟨x, hx, rfl⟩
    have hle : idealCommutator (derivedSeries (⊤ : Ideal S) n) (derivedSeries (⊤ : Ideal S) n) ≤
        (derivedSeries (⊤ : Ideal A) (n + 1)).comap S.subtype := by
      rw [idealCommutator_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
      exact ⟨fun u hu v hv ↦ star_mem_idealCommutator_left (ih ⟨u, hu, rfl⟩) (ih ⟨v, hv, rfl⟩),
        fun v hv u hu ↦ star_mem_idealCommutator_right (ih ⟨u, hu, rfl⟩) (ih ⟨v, hv, rfl⟩),
        fun u hu v hv ↦ addComm_mem_idealCommutator (ih ⟨u, hu, rfl⟩) (ih ⟨v, hv, rfl⟩)⟩
    exact hle hx

/-- A skew left brace $A$ is abelian if and only if its derived ideal $\partial(A)$ is trivial. -/
theorem isAbelian_iff_derivedIdeal_eq_bot : IsAbelian A ↔ derivedIdeal A = ⊥ := by
  rw [isAbelian_iff, derivedIdeal_def, ← le_bot_iff, ← map_quotient_le_center_iff]
  have hiff : ∀ a : A, a ∈ center A ↔ Ideal.Quotient.mk (⊥ : Ideal A) a ∈
      center (A ⧸ (⊥ : Ideal A).toAddSubgroup) := fun a ↦ by
    change a ∈ center A ↔ a ∈ upperCentralSeries A 1; rw [upperCentralSeries_one]
  exact ⟨fun htop _ ⟨a, _, hEq⟩ ↦ hEq ▸ (hiff a).mp (htop ▸ Ideal.mem_top a),
    fun hle ↦ eq_top_iff.mpr fun a _ ↦ (hiff a).mpr (hle ⟨a, Ideal.mem_top a, rfl⟩)⟩

/-- An ideal $I$ of $A$ is **solvable** if $\partial_n(I) = \bot$ for some $n \in \mathbb{N}$. -/
def IsSolvableIdeal (I : Ideal A) : Prop := ∃ n : ℕ, derivedSeries I n = ⊥

theorem isSolvableIdeal_def (I : Ideal A) :
    IsSolvableIdeal I = (∃ n : ℕ, derivedSeries I n = ⊥) := by rfl

@[simp, grind =]
theorem isSolvableIdeal_iff {I : Ideal A} :
    IsSolvableIdeal I ↔ ∃ n : ℕ, derivedSeries I n = ⊥ := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **solvable** if `(⊤ : Ideal A)` is solvable. -/
def IsSolvable : Prop := IsSolvableIdeal (⊤ : Ideal A)

variable (A) in
theorem isSolvable_def : IsSolvable A = IsSolvableIdeal (⊤ : Ideal A) := by rfl

variable (A) in
@[simp, grind =]
theorem isSolvable_iff :
    IsSolvable A ↔ ∃ n : ℕ, derivedSeries (⊤ : Ideal A) n = ⊥ := Iff.rfl

variable (A) in
/-- The **derived length** `derivedLength A : ℕ` of a skew left brace $A$. -/
noncomputable def derivedLength : ℕ := sInf {n : ℕ | derivedSeries (⊤ : Ideal A) n = ⊥}

variable (A) in
theorem derivedLength_def :
    derivedLength A = sInf {n : ℕ | derivedSeries (⊤ : Ideal A) n = ⊥} := by rfl

/-- In a solvable skew left brace $A$, $\partial_{\mathrm{dl}(A)}(A) = \bot$. -/
theorem derivedSeries_derivedLength_eq_bot (hA : IsSolvable A) :
    derivedSeries (⊤ : Ideal A) (derivedLength A) = ⊥ :=
  Nat.sInf_mem (s := {n : ℕ | derivedSeries (⊤ : Ideal A) n = ⊥}) hA

/-- Minimality of `derivedLength A`. -/
theorem derivedLength_le_of_derivedSeries_eq_bot {n : ℕ}
    (hn : derivedSeries (⊤ : Ideal A) n = ⊥) : derivedLength A ≤ n :=
  Nat.sInf_le hn

/-- Surjective skew left brace homomorphisms preserve solvability. -/
theorem IsSolvable.of_surjective (hA : IsSolvable A) (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsSolvable B := by
  obtain ⟨n, hn⟩ := hA
  have htop : (⊤ : Ideal A).map hf = ⊤ := eq_top_iff.mpr fun b _ ↦
    let ⟨a, ha⟩ := hf b; ⟨a, Ideal.mem_top a, ha⟩
  refine ⟨n, ?_⟩; rw [← htop, ← map_derivedSeries hf, hn]; ext b
  simp only [Ideal.mem_map, Ideal.mem_bot]
  exact ⟨fun ⟨_, ha, hfa⟩ ↦ hfa ▸ ha ▸ f.map_zero, fun hb ↦ ⟨0, rfl, hb ▸ f.map_zero⟩⟩

/-- Every quotient of a solvable skew left brace is solvable. -/
theorem IsSolvable.quotient (hA : IsSolvable A) (I : Ideal A) :
    IsSolvable (A ⧸ I.toAddSubgroup) :=
  hA.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Every subbrace of a solvable skew left brace is solvable. -/
theorem IsSolvable.subbrace (hA : IsSolvable A) (S : Subbrace A) : IsSolvable S := by
  obtain ⟨n, hn⟩ := hA; refine ⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : S.subtype x ∈ (derivedSeries (⊤ : Ideal A) n).toSubbrace :=
    derivedSeries_subbrace_le S n ⟨x, hx, rfl⟩
  rw [hn, Ideal.toSubbrace_bot, Subbrace.mem_bot] at hmem
  exact Ideal.mem_bot.mpr (S.subtype_injective hmem)

end DerivedSeries

end Papers.arxiv_2310_07474
