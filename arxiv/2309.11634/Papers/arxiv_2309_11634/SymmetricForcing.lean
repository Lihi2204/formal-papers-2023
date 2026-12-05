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

public import Papers.arxiv_2309_11634.SymmetricNames
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingTruth

/-!
# Symmetric Forcing Relation, Definability, Truth Lemma, and Symmetry

Hereditarily symmetric submodel `symSubmodel n M₀ G` and symmetric weak forcing relation
`ForcesHS` over Cohen's $n$-socks forcing poset (`cohenSocksPoset n`), together with internal
first-order definability in `M₀`, the Symmetric Truth Lemma, and permutation invariance under
`GPerm n` for `arXiv:2309.11634`.

## Source correspondence
- `conway_dividing.tex`: §2 `thm-sock_division` (lines 111–114)
  symmetric forcing relation, definability, truth lemma, and automorphism symmetry lemma.

## Formalization Notes
None.
-/

public section

universe v

namespace Papers.arxiv_2309_11634

open FirstOrder FirstOrder.Language
open ZFClass (StDef pair_left_mem pair_right_mem)

/-! ### 1. Hereditarily Symmetric Names Class and Symmetric Submodel -/

/-- Class of hereditarily symmetric `cohenSocksPoset n`-names belonging to `M₀`. -/
def HSClass (n : ℕ) (M₀ : ZFClass.{0}) : ZFClass.{0} :=
  { τ : ZFSet.{0} | τ ∈ M₀ ∧ IsHS n τ }

theorem hsClass_def (n : ℕ) (M₀ : ZFClass.{0}) :
    HSClass n M₀ = { τ : ZFSet.{0} | τ ∈ M₀ ∧ IsHS n τ } := by rfl

@[simp] theorem mem_HSClass_iff {n : ℕ} {M₀ : ZFClass.{0}} {τ : ZFSet.{0}} :
    τ ∈ HSClass n M₀ ↔ τ ∈ M₀ ∧ IsHS n τ := by rfl

/-- Symmetric submodel $M_0[G]_{\mathrm{HS}}$ consisting of `nameVal G τ` for all
hereditarily symmetric names `τ ∈ HSClass n M₀`. -/
def symSubmodel (n : ℕ) (M₀ : ZFClass.{0}) (G : Set ZFSet.{0}) : ZFClass.{0} :=
  (HSClass n M₀).genericExtension G

theorem symSubmodel_def (n : ℕ) (M₀ : ZFClass.{0}) (G : Set ZFSet.{0}) :
    symSubmodel n M₀ G = (HSClass n M₀).genericExtension G := by rfl

@[simp] theorem mem_symSubmodel_iff {n : ℕ} {M₀ : ZFClass.{0}} {G : Set ZFSet.{0}}
    {x : ZFSet.{0}} :
    x ∈ symSubmodel n M₀ G ↔ ∃ τ ∈ M₀, IsHS n τ ∧ ZFSet.nameVal G τ = x := by
  simp only [symSubmodel, ZFClass.mem_genericExtension_iff, mem_HSClass_iff, and_assoc]

/-- The symmetric submodel `symSubmodel n M₀ G` of a transitive class `M₀` is transitive. -/
theorem symSubmodel_isTransitiveClass {n : ℕ} {M₀ : ZFClass.{0}}
    (hM₀ : M₀.IsTransitiveClass) (G : Set ZFSet.{0}) :
    (symSubmodel n M₀ G).IsTransitiveClass := by
  rintro x hx y hy
  obtain ⟨τ, hτM, hτHS, rfl⟩ := mem_symSubmodel_iff.mp hx
  obtain ⟨σ, p, _, hσp, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
  obtain ⟨σ', _, hEq, _, hσ'HS⟩ := (isHS_iff.mp hτHS).1 (ZFSet.pair σ p) hσp
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
  exact mem_symSubmodel_iff.mpr
    ⟨σ, pair_left_mem hM₀ (hM₀.mem_of_mem hτM hσp), hσ'HS, rfl⟩

/-! ### 2. Symmetric Weak Forcing Relation `ForcesHS` -/

/-- Symmetric weak forcing relation $p \Vdash^{\mathrm{HS}}_n \varphi(\vec{\tau})$ over
`M₀ : ZFClass.{0}`, where universal quantifiers range over hereditarily symmetric names
`τ : M₀` satisfying `IsHS n τ.1`. -/
def ForcesHS (n : ℕ) (M₀ : ZFClass.{0}) {α : Type v} (v : α → M₀) :
    ∀ {k : ℕ}, Language.set.BoundedFormula α k → ZFSet.{0} → (Fin k → M₀) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, p, xs =>
      ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p
        (ZFClass.evalNameM t₁ v xs).1 (ZFClass.evalNameM t₂ v xs).1
  | _, .rel .mem ts, p, xs =>
      ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) p
        (ZFClass.evalNameM (ts 0) v xs).1 (ZFClass.evalNameM (ts 1) v xs).1
  | _, .imp φ ψ, p, xs =>
      p ∈ cohenSocksPoset n ∧ ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n →
        ForcesHS n M₀ v φ q xs → ForcesHS n M₀ v ψ q xs
  | _, .all φ, p, xs =>
      p ∈ cohenSocksPoset n ∧ ∀ τ : M₀, IsHS n τ.1 → ForcesHS n M₀ v φ p (Fin.snoc xs τ)

@[simp] theorem forcesHS_falsum {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (⊥ : Language.set.BoundedFormula α k) p xs ↔ False := by rfl

@[simp] theorem forcesHS_equal {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {t₁ t₂ : Language.set.Term (α ⊕ Fin k)} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (t₁.bdEqual t₂) p xs ↔
      ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p
        (ZFClass.evalNameM t₁ v xs).1 (ZFClass.evalNameM t₂ v xs).1 := by rfl

@[simp] theorem forcesHS_bdMem {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {t₁ t₂ : Language.set.Term (α ⊕ Fin k)} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (t₁.bdMem t₂) p xs ↔
      ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) p
        (ZFClass.evalNameM t₁ v xs).1 (ZFClass.evalNameM t₂ v xs).1 := by rfl

@[simp] theorem forcesHS_imp {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ ψ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (φ.imp ψ) p xs ↔
      p ∈ cohenSocksPoset n ∧ ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n →
        ForcesHS n M₀ v φ q xs → ForcesHS n M₀ v ψ q xs := by rfl

@[simp] theorem forcesHS_all {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α (k + 1)} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v φ.all p xs ↔
      p ∈ cohenSocksPoset n ∧
        ∀ τ : M₀, IsHS n τ.1 → ForcesHS n M₀ v φ p (Fin.snoc xs τ) := by rfl

theorem ForcesHS.mem_poset {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀}
    (h : ForcesHS n M₀ v φ p xs) : p ∈ cohenSocksPoset n := by
  cases φ with
  | falsum => exact h.elim
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.mem_poset h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.mem_poset h
  | imp _ _ => exact h.1
  | all _ => exact h.1

/-- Monotonicity of `ForcesHS`: stronger conditions force every formula forced by `p`. -/
theorem ForcesHS.mono {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p q : ZFSet.{0}} {φ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀}
    (hq : q ∈ cohenSocksPoset n) (hqp : ZFSet.pair q p ∈ cohenSocksLe n)
    (h : ForcesHS n M₀ v φ p xs) : ForcesHS n M₀ v φ q xs := by
  have hP := isZFForcingPoset_cohenSocks n
  induction φ generalizing p q with
  | falsum => exact h
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.mono hP hq hqp h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.mono hP hq hqp h
  | imp φ ψ _ _ =>
    refine ⟨hq, fun q' hq' hq'q hφ ↦ ?_⟩
    exact (forcesHS_imp.mp h).2 q' hq'
      (hP.2.2.2.1 q' hq' q hq p (forcesHS_imp.mp h).1 hq'q hqp) hφ
  | all φ ih =>
    exact forcesHS_all.mpr ⟨hq, fun τ hτ ↦ ih hq hqp ((forcesHS_all.mp h).2 τ hτ)⟩

/-- Density (separative closure) of `ForcesHS`: if `φ` is forced densely below `p`, then
`p` forces `φ`. -/
theorem ForcesHS.dense {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀}
    (hp : p ∈ cohenSocksPoset n)
    (h : ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n →
      ∃ r ∈ cohenSocksPoset n, ZFSet.pair r q ∈ cohenSocksLe n ∧ ForcesHS n M₀ v φ r xs) :
    ForcesHS n M₀ v φ p xs := by
  have hP := isZFForcingPoset_cohenSocks n
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, _, hf⟩ := h p hp (hP.2.2.1 p hp)
    exact hf
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.dense hP hp h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.dense hP hp h
  | imp φ ψ _ ihψ =>
    refine forcesHS_imp.mpr ⟨hp, fun q hq hqp hφ ↦ ihψ hq fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', hri⟩ := h q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    have hrq := hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q
    exact ⟨r, hr, hrq', (forcesHS_imp.mp hri).2 r hr (hP.2.2.1 r hr) (hφ.mono hr hrq)⟩
  | all φ ih =>
    refine forcesHS_all.mpr ⟨hp, fun τ hτ ↦ ih hp fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq, hra⟩ := h q hq hqp
    exact ⟨r, hr, hrq, (forcesHS_all.mp hra).2 τ hτ⟩

/-- Extensional congruence of `ForcesHS` under `StFrcsEq`-equivalent names. -/
theorem ForcesHS.congr {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α k} {v₁ v₂ : α → M₀} {xs₁ xs₂ : Fin k → M₀}
    (hv : ∀ a, ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p (v₁ a).1 (v₂ a).1)
    (hxs : ∀ i, ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p (xs₁ i).1 (xs₂ i).1)
    (h : ForcesHS n M₀ v₁ φ p xs₁) : ForcesHS n M₀ v₂ φ p xs₂ := by
  have hP := isZFForcingPoset_cohenSocks n
  induction φ generalizing p v₁ v₂ with
  | falsum => exact h
  | equal t₁ t₂ =>
    have heval : ∀ (t : Language.set.Term (α ⊕ Fin _)),
        ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p
          (ZFClass.evalNameM t v₁ xs₁).1 (ZFClass.evalNameM t v₂ xs₂).1 := fun t ↦ by
      cases t with
      | var x => cases x with
        | inl a => exact hv a
        | inr i => exact hxs i
      | func f _ => exact Empty.elim f
    exact ((heval t₁).symm.trans hP h).trans hP (heval t₂)
  | rel r ts =>
    cases r
    have heval : ∀ (t : Language.set.Term (α ⊕ Fin _)),
        ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p
          (ZFClass.evalNameM t v₁ xs₁).1 (ZFClass.evalNameM t v₂ xs₂).1 := fun t ↦ by
      cases t with
      | var x => cases x with
        | inl a => exact hv a
        | inr i => exact hxs i
      | func f _ => exact Empty.elim f
    exact (ZFSet.StFrcsMem.congr_left hP (heval (ts 0)) h).congr_right hP (heval (ts 1))
  | imp φ ψ ihφ ihψ =>
    obtain ⟨hp, himp⟩ := forcesHS_imp.mp h
    refine forcesHS_imp.mpr ⟨hp, fun q hq hqp hφ2 ↦ ?_⟩
    have hvq : ∀ a, ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) q (v₁ a).1 (v₂ a).1 :=
      fun a ↦ (hv a).mono hP hq hqp
    have hxsq : ∀ i,
        ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) q (xs₁ i).1 (xs₂ i).1 :=
      fun i ↦ (hxs i).mono hP hq hqp
    exact ihψ hvq hxsq (himp q hq hqp (ihφ (fun a ↦ (hvq a).symm) (fun i ↦ (hxsq i).symm) hφ2))
  | all φ ih =>
    obtain ⟨hp, hall⟩ := forcesHS_all.mp h
    refine forcesHS_all.mpr ⟨hp, fun τ hτ ↦ ih hv (fun i ↦ ?_) (hall τ hτ)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact ZFSet.StFrcsEq.refl hP hp τ.1
    · simp only [Fin.snoc_castSucc]; exact hxs j

/-- Negation characterization for `ForcesHS`. -/
theorem forcesHS_not_iff {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (∼φ) p xs ↔
      p ∈ cohenSocksPoset n ∧
        ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n → ¬ ForcesHS n M₀ v φ q xs := by
  rfl

/-- Conjunction characterization for `ForcesHS`. -/
theorem forcesHS_inf_iff {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ ψ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (φ ⊓ ψ) p xs ↔ ForcesHS n M₀ v φ p xs ∧ ForcesHS n M₀ v ψ p xs := by
  have hP := isZFForcingPoset_cohenSocks n
  change ForcesHS n M₀ v (∼(φ.imp (∼ψ))) p xs ↔ _
  rw [forcesHS_not_iff]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨ForcesHS.dense hp fun q hq hqp ↦ ?_,
      ForcesHS.dense hp fun q hq hqp ↦ ?_⟩,
    fun ⟨hφ, hψ⟩ ↦ ⟨hφ.mem_poset, fun q hq hqp hqimp ↦ ?_⟩⟩
  · by_contra hno
    exact h q hq hqp ⟨hq, fun r hr hrq hφr ↦ (hno ⟨r, hr, hrq, hφr⟩).elim⟩
  · by_contra hno
    exact h q hq hqp ⟨hq, fun r hr hrq _ ↦ ⟨hr, fun w hw hwr hψw ↦
      hno ⟨w, hw, hP.2.2.2.1 w hw r hr q hq hwr hrq, hψw⟩⟩⟩
  · exact ((forcesHS_imp.mp hqimp).2 q hq (hP.2.2.1 q hq) (hφ.mono hq hqp)).2
      q hq (hP.2.2.1 q hq) (hψ.mono hq hqp)

/-- Disjunction characterization for `ForcesHS`. -/
theorem forcesHS_sup_iff {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ ψ : Language.set.BoundedFormula α k} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v (φ ⊔ ψ) p xs ↔
      p ∈ cohenSocksPoset n ∧ ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n →
        ∃ r ∈ cohenSocksPoset n, ZFSet.pair r q ∈ cohenSocksLe n ∧
          (ForcesHS n M₀ v φ r xs ∨ ForcesHS n M₀ v ψ r xs) := by
  have hP := isZFForcingPoset_cohenSocks n
  change ForcesHS n M₀ v ((∼φ).imp ψ) p xs ↔ _
  rw [forcesHS_imp]
  refine and_congr_right fun hp ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp hnotφ ↦ ?_⟩
  · by_cases hφ : ∃ r ∈ cohenSocksPoset n,
        ZFSet.pair r q ∈ cohenSocksLe n ∧ ForcesHS n M₀ v φ r xs
    · obtain ⟨r, hr, hrq, hφr⟩ := hφ; exact ⟨r, hr, hrq, .inl hφr⟩
    · exact ⟨q, hq, hP.2.2.1 q hq,
        .inr (h q hq hqp ⟨hq, fun r hr hrq hφr ↦ hφ ⟨r, hr, hrq, hφr⟩⟩)⟩
  · refine ForcesHS.dense hq fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', hdisj⟩ := h q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    rcases hdisj with hφr | hψr
    · exact ((forcesHS_not_iff.mp hnotφ).2 r hr
        (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) hφr).elim
    · exact ⟨r, hr, hrq', hψr⟩

/-- Existential quantifier characterization for `ForcesHS`. -/
theorem forcesHS_ex_iff {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {p : ZFSet.{0}} {φ : Language.set.BoundedFormula α (k + 1)} {v : α → M₀} {xs : Fin k → M₀} :
    ForcesHS n M₀ v φ.ex p xs ↔
      p ∈ cohenSocksPoset n ∧ ∀ q ∈ cohenSocksPoset n, ZFSet.pair q p ∈ cohenSocksLe n →
        ∃ r ∈ cohenSocksPoset n, ZFSet.pair r q ∈ cohenSocksLe n ∧
          ∃ τ : M₀, IsHS n τ.1 ∧ ForcesHS n M₀ v φ r (Fin.snoc xs τ) := by
  change ForcesHS n M₀ v (∼(∼φ).all) p xs ↔ _
  rw [forcesHS_not_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp hall ↦ ?_⟩
  · by_contra hno
    exact h q hq hqp
      ⟨hq, fun τ hτ ↦ ⟨hq, fun r hr hrq hφ ↦ hno ⟨r, hr, hrq, τ, hτ, hφ⟩⟩⟩
  · obtain ⟨r, hr, hrq, τ, hτ, hφ⟩ := h q hq hqp
    exact ((forcesHS_all.mp hall).2 τ hτ).2 r hr hrq hφ

/-! ### 3. First-Order Definability of `ForcesHS` in `M₀` -/

private lemma isDef_substTermHS {M₀ : ZFClass.{0}} {α : Type v} {m k : ℕ}
    (t : Language.set.Term (α ⊕ Fin m)) (v : α → M₀)
    {P : (Fin (k + 1) → M₀) → Prop} (hP : M₀.StDef (k + 1) P)
    (f : Fin k → Fin (m + 1)) :
    M₀.StDef (m + 1) (fun xs ↦
      P (Matrix.vecCons (ZFClass.evalNameM t v (fun i ↦ xs ⟨i.1 + 1, by omega⟩)) (xs ∘ f))) := by
  cases t with
  | var x =>
    cases x with
    | inl a => exact (hP.fix (v a)).relabel f
    | inr i =>
      exact (hP.relabel (Matrix.vecCons ⟨i.1 + 1, by omega⟩ f)).congr fun xs ↦ by
        refine iff_of_eq (congrArg P (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
  | func g _ => exact Empty.elim g

/-- Uniform first-order definability of `ForcesHS` in `(p, xs)` over any transitive `ZF`-model
class `M₀`. -/
theorem isDef_forcesHS {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ)
    {α : Type v} {k : ℕ} (φ : Language.set.BoundedFormula α k) (v : α → M₀) :
    M₀.StDef (k + 1)
      (fun xs ↦ ForcesHS n M₀ v φ (xs 0).1 (fun i ↦ xs ⟨i.1 + 1, by omega⟩)) := by
  let htr := hZF.isTransitiveClass
  let pM : M₀ := ⟨cohenSocksPoset n, cohenSocksPoset_mem hZF n⟩
  let leM : M₀ := ⟨cohenSocksLe n, cohenSocksLe_mem hZF n⟩
  induction φ with
  | falsum => exact StDef.of_false
  | equal t₁ t₂ =>
    have hEq3 : M₀.StDef 3 (fun ys ↦ ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n)
        (ys 0).1 (ys 1).1 (ys 2).1) :=
      ((ZFClass.isDef_forcesEq hZF).fix pM).fix leM
    cases t₁ with
    | var x₁ =>
      cases x₁ with
      | inl a₁ =>
        exact (isDef_substTermHS t₂ v ((hEq3.relabel ![2, 0, 1]).fix (v a₁)) ![0]).congr
          fun xs ↦ by
            simp only [ForcesHS, ZFClass.evalNameM_var_inl, Function.comp_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      | inr i₁ =>
        exact (isDef_substTermHS t₂ v (hEq3.relabel ![1, 2, 0])
            ![0, ⟨i₁.1 + 1, by omega⟩]).congr fun xs ↦ by
          simp only [ForcesHS, ZFClass.evalNameM_var_inr, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    | func g _ => exact Empty.elim g
  | rel r ts =>
    cases r
    have hMem3 : M₀.StDef 3 (fun ys ↦ ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n)
        (ys 0).1 (ys 1).1 (ys 2).1) :=
      ((ZFClass.isDef_forcesMem hZF).fix pM).fix leM
    cases hts0 : ts 0 with
    | var x₁ =>
      cases x₁ with
      | inl a₁ =>
        exact (isDef_substTermHS (ts 1) v ((hMem3.relabel ![2, 0, 1]).fix (v a₁)) ![0]).congr
          fun xs ↦ by
            simp only [ForcesHS, hts0, ZFClass.evalNameM_var_inl, Function.comp_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      | inr i₁ =>
        exact (isDef_substTermHS (ts 1) v (hMem3.relabel ![1, 2, 0])
            ![0, ⟨i₁.1 + 1, by omega⟩]).congr fun xs ↦ by
          simp only [ForcesHS, hts0, ZFClass.evalNameM_var_inr, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    | func g _ => exact Empty.elim g
  | @imp m φ ψ ihφ ihψ =>
    let idx : Fin (m + 1) → Fin (m + 2) := fun r ↦ if r.1 = 0 then 0 else r.succ
    have hDef : M₀.StDef (m + 1) (fun xs ↦
        (xs 0).1 ∈ cohenSocksPoset n ∧
        ∀ q : M₀, q.1 ∈ cohenSocksPoset n → ZFSet.pair q.1 (xs 0).1 ∈ cohenSocksLe n →
          ForcesHS n M₀ v φ q.1 (fun i ↦ xs ⟨i.1 + 1, by omega⟩) →
          ForcesHS n M₀ v ψ q.1 (fun i ↦ xs ⟨i.1 + 1, by omega⟩)) :=
      ((StDef.of_mem_const 0 pM).and <| StDef.all ((StDef.of_mem_const 0 pM).imp
        ((ZFClass.stDef_pairMem_const htr leM 0 1).imp
          ((ihφ.relabel idx).imp (ihψ.relabel idx))))).congr fun xs ↦ by
        refine and_congr_right fun _ ↦ forall_congr' fun q ↦
          imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
        have h0 : Matrix.vecCons q xs (idx 0) = q := rfl
        have hi : (fun i : Fin m ↦ Matrix.vecCons q xs (idx ⟨i.1 + 1, by omega⟩)) =
            (fun i : Fin m ↦ xs ⟨i.1 + 1, by omega⟩) := by
          funext i
          have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
          simp only [idx, hne, ↓reduceIte, Matrix.cons_val_succ]
        simp only [Function.comp_apply, h0, hi]
    exact hDef.congr fun xs ↦ by
      simp only [forcesHS_imp]
      refine and_congr_right fun _ ↦
        ⟨fun h q hq hqp hφ ↦ h q.1 hq hqp hφ,
         fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem pM.2 hq⟩ hq hqp hφ⟩
  | @all m φ ih =>
    let idx : Fin ((m + 1) + 1) → Fin (m + 2) := fun r ↦
      if h : r.1 < m + 1 then ⟨r.1 + 1, by omega⟩ else 0
    exact ((StDef.of_mem_const 0 pM).and
        (StDef.all (((isDef_isHS hZF n).relabel ![0]).imp (ih.relabel idx)))).congr fun xs ↦ by
      simp only [forcesHS_all]
      refine and_congr_right fun _ ↦ forall_congr' fun τ ↦ imp_congr_right fun _ ↦ ?_
      have h0 : Matrix.vecCons τ xs (idx 0) = xs 0 := by simp [idx]
      have hsnoc : (fun i : Fin (m + 1) ↦ Matrix.vecCons τ xs (idx ⟨i.1 + 1, by omega⟩)) =
          Fin.snoc (fun i : Fin m ↦ xs ⟨i.1 + 1, by omega⟩) τ := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [idx, Fin.snoc_last]
        · simp [idx, Fin.snoc_castSucc]
      simp only [Function.comp_apply, h0, hsnoc]

/-- Every fixed-parameter symmetric forcing predicate `p ↦ ForcesHS n M₀ v φ p xs` is
first-order definable over `M₀`. -/
theorem stDef_forcesHS_fixed {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ)
    {α : Type v} {k : ℕ} (v : α → M₀) (φ : Language.set.BoundedFormula α k)
    (xs : Fin k → M₀) :
    M₀.StDef 1 (fun ys ↦ ForcesHS n M₀ v φ (ys 0).1 xs) := by
  have h0 : M₀.StDef (k + 1) (fun zs ↦
      ForcesHS n M₀ v φ (zs 0).1 (fun i : Fin k ↦ zs ⟨i.1 + 1, by omega⟩)) :=
    isDef_forcesHS hZF n φ v
  let rec fixTail : ∀ j : ℕ, (hj : j ≤ k) →
      M₀.StDef (j + 1) (fun zs ↦ ForcesHS n M₀ v φ (zs 0).1
        (fun i : Fin k ↦ if h : i.1 < j then zs ⟨i.1 + 1, by omega⟩ else xs i)) := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      exact h0.congr fun zs ↦ iff_of_eq <| congrArg
        (ForcesHS n M₀ v φ (zs 0).1)
        (funext fun i ↦ by simp only [i.2, ↓reduceDIte])
    · have hlt : j < k := lt_of_le_of_ne hj hjk
      have hnext := fixTail (j + 1) hlt
      let idx : Fin (j + 2) → Fin (j + 2) := fun r ↦
        if h : r.1 < j + 1 then ⟨r.1 + 1, by omega⟩ else 0
      exact ((hnext.relabel idx).fix (xs ⟨j, hlt⟩)).congr fun zs ↦ by
        have h0' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 0) = zs 0 := by
          have hidx0 : idx 0 = (0 : Fin (j + 1)).succ := Fin.ext (by simp [idx])
          rw [hidx0, Matrix.cons_val_succ]
        have hfun : (fun i : Fin k ↦
            if h : i.1 < j + 1 then
              Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx ⟨i.1 + 1, by omega⟩)
            else xs i) =
            (fun i : Fin k ↦
              if h : i.1 < j then zs ⟨i.1 + 1, by omega⟩ else xs i) := by
          funext i
          by_cases hij : i.1 < j
          · have hij1 : i.1 < j + 1 := by omega
            have hlt1 : i.1 + 1 < j + 1 := by omega
            simp only [hij, hij1, ↓reduceDIte, idx, hlt1]
            rfl
          · by_cases heq : i.1 = j
            · have hij1 : i.1 < j + 1 := by omega
              have hnlt1 : ¬ i.1 + 1 < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte, idx, hnlt1, Matrix.cons_val_zero]
              exact congrArg xs (Fin.ext heq.symm)
            · have hij1 : ¬ i.1 < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte]
        simp only [Function.comp_apply, h0', hfun]
  exact (fixTail 0 (Nat.zero_le k)).congr fun ys ↦ by
    have hfun : (fun i : Fin k ↦ if h : i.1 < 0 then ys ⟨i.1 + 1, by omega⟩ else xs i) = xs :=
      funext fun i ↦ dite_eq_right (fun h ↦ (Nat.not_lt_zero i.1 h).elim)
    rw [hfun]

/-- Every fixed-prefix symmetric forcing predicate
`(τ, p) ↦ ForcesHS n M₀ v φ p (Fin.snoc xs τ)` is first-order definable over `M₀`. -/
theorem isDef_forcesHS_fixed_snoc {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (n : ℕ)
    {α : Type v} {k : ℕ} (v : α → M₀) (φ : Language.set.BoundedFormula α (k + 1))
    (xs : Fin k → M₀) :
    M₀.StDef 2 (fun ys ↦ ForcesHS n M₀ v φ (ys 1).1 (Fin.snoc xs (ys 0))) := by
  have h0 : M₀.StDef (k + 2) (fun zs ↦
      ForcesHS n M₀ v φ (zs 0).1 (fun i : Fin (k + 1) ↦ zs ⟨i.1 + 1, by omega⟩)) :=
    isDef_forcesHS hZF n φ v
  let rec fixPrefix : ∀ j : ℕ, (hj : j ≤ k) →
      M₀.StDef (j + 2) (fun zs ↦
        ForcesHS n M₀ v φ (zs 1).1
          (Fin.snoc (fun i : Fin k ↦
            if h : i.1 < j then zs ⟨i.1 + 2, by omega⟩ else xs i) (zs 0))) := by
    intro j hj
    by_cases hjk : j = k
    · cases hjk.symm
      let idx : Fin (k + 2) → Fin (k + 2) := fun r ↦
        if r.1 = 0 then 1
        else if h : r.1 < k + 1 then ⟨r.1 + 1, by omega⟩
        else 0
      exact (h0.relabel idx).congr fun zs ↦ by
        have h0' : zs (idx 0) = zs 1 := rfl
        have hfun : (fun i : Fin (k + 1) ↦ zs (idx ⟨i.1 + 1, by omega⟩)) =
            Fin.snoc (fun i : Fin k ↦
              if h : i.1 < k then zs ⟨i.1 + 2, by omega⟩ else xs i) (zs 0) := by
          funext i
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simp [idx, Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, r.2, ↓reduceDIte, idx]
            exact congrArg zs (Fin.ext (by simp))
        simp only [Function.comp_apply, h0', hfun]
    · have hlt : j < k := lt_of_le_of_ne hj hjk
      have hnext := fixPrefix (j + 1) hlt
      let idx : Fin (j + 3) → Fin (j + 3) := fun r ↦
        if h : r.1 < j + 2 then ⟨r.1 + 1, by omega⟩ else 0
      exact ((hnext.relabel idx).fix (xs ⟨j, hlt⟩)).congr fun zs ↦ by
        have h0' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 0) = zs 0 := by
          have hidx0 : idx 0 = (0 : Fin (j + 2)).succ := Fin.ext (by simp [idx])
          rw [hidx0, Matrix.cons_val_succ]
        have h1' : Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx 1) = zs 1 := by
          have hidx1 : idx 1 = (1 : Fin (j + 2)).succ :=
            Fin.ext (by
              simp [idx, Nat.mod_eq_of_lt (show 1 < j + 3 by omega),
                Nat.mod_eq_of_lt (show 2 < j + 3 by omega)])
          rw [hidx1, Matrix.cons_val_succ]
        have hfun : (fun i : Fin k ↦
            if h : i.1 < j + 1 then
              Matrix.vecCons (xs ⟨j, hlt⟩) zs (idx ⟨i.1 + 2, by omega⟩)
            else xs i) =
            (fun i : Fin k ↦
              if h : i.1 < j then zs ⟨i.1 + 2, by omega⟩ else xs i) := by
          funext i
          by_cases hij : i.1 < j
          · have hij1 : i.1 < j + 1 := by omega
            have hlt2 : i.1 + 2 < j + 2 := by omega
            simp only [hij, hij1, ↓reduceDIte, idx, hlt2]
            rfl
          · by_cases heq : i.1 = j
            · have hij1 : i.1 < j + 1 := by omega
              have hnlt2 : ¬ i.1 + 2 < j + 2 := by omega
              simp only [hij, hij1, ↓reduceDIte, idx, hnlt2, Matrix.cons_val_zero]
              exact congrArg xs (Fin.ext heq.symm)
            · have hij1 : ¬ i.1 < j + 1 := by omega
              simp only [hij, hij1, ↓reduceDIte]
        simp only [Function.comp_apply, h0', h1', hfun]
  exact (fixPrefix 0 (Nat.zero_le k)).congr fun zs ↦ by
    have hfun : (fun i : Fin k ↦ if h : i.1 < 0 then zs ⟨i.1 + 2, by omega⟩ else xs i) = xs :=
      funext fun i ↦ dite_eq_right (fun h ↦ (Nat.not_lt_zero i.1 h).elim)
    rw [hfun]

/-! ### 4. Symmetric Forcing Truth Lemma -/

private lemma realize_term_nameValHS {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {G : Set ZFSet.{0}} (t : Language.set.Term (α ⊕ Fin k))
    {v : α → M₀} (hv : ∀ a, IsHS n (v a).1) {xs : Fin k → M₀} (hxs : ∀ i, IsHS n (xs i).1) :
    (t.realize
      (Sum.elim
        (fun a ↦ (⟨ZFSet.nameVal G (v a).1,
          mem_symSubmodel_iff.mpr ⟨(v a).1, (v a).2, hv a, rfl⟩⟩ : symSubmodel n M₀ G))
        (fun i ↦ (⟨ZFSet.nameVal G (xs i).1,
          mem_symSubmodel_iff.mpr ⟨(xs i).1, (xs i).2, hxs i, rfl⟩⟩ :
            symSubmodel n M₀ G)))).1 =
      ZFSet.nameVal G (ZFClass.evalNameM t v xs).1 := by
  cases t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => rfl
  | func f _ => exact Empty.elim f

/-- **Symmetric Forcing Truth Lemma**: for any `M₀`-generic filter `G` on `cohenSocksPoset n`
and hereditarily symmetric names `v`, `xs` in `M₀`, satisfaction in `symSubmodel n M₀ G` is
equivalent to being forced by some condition `p ∈ G` under `ForcesHS`. -/
theorem forcesHS_truth_iff {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {G : Set ZFSet.{0}} (hZF : M₀.IsZFModel)
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (φ : Language.set.BoundedFormula α k)
    (v : α → M₀) (hv : ∀ a, IsHS n (v a).1)
    (xs : Fin k → M₀) (hxs : ∀ i, IsHS n (xs i).1) :
    φ.Realize
      (fun a ↦ (⟨ZFSet.nameVal G (v a).1,
        mem_symSubmodel_iff.mpr ⟨(v a).1, (v a).2, hv a, rfl⟩⟩ : symSubmodel n M₀ G))
      (fun i ↦ (⟨ZFSet.nameVal G (xs i).1,
        mem_symSubmodel_iff.mpr ⟨(xs i).1, (xs i).2, hxs i, rfl⟩⟩ : symSubmodel n M₀ G)) ↔
      ∃ p ∈ G, ForcesHS n M₀ v φ p xs := by
  let htr := hZF.isTransitiveClass
  have hP := isZFForcingPoset_cohenSocks n
  have hpM := cohenSocksPoset_mem hZF n
  have hleM := cohenSocksLe_mem hZF n
  let valHS : (τ : M₀) → IsHS n τ.1 → symSubmodel n M₀ G := fun τ hτ ↦
    ⟨ZFSet.nameVal G τ.1, mem_symSubmodel_iff.mpr ⟨τ.1, τ.2, hτ, rfl⟩⟩
  induction φ with
  | falsum =>
    simp only [BoundedFormula.Realize]
    exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    rw [Subtype.ext_iff, realize_term_nameValHS t₁ hv hxs, realize_term_nameValHS t₂ hv hxs]
    exact ZFClass.forcesEq_truth_iff hZF hP hpM hleM hG
      (ZFClass.evalNameM t₁ v xs).2 (ZFClass.evalNameM t₂ v xs).2
  | rel r ts =>
    cases r
    simp only [BoundedFormula.Realize, ZFClass.relMap_memSymb]
    rw [realize_term_nameValHS (ts 0) hv hxs, realize_term_nameValHS (ts 1) hv hxs]
    exact ZFClass.forcesMem_truth_iff hZF hP hpM hleM hG
      (ZFClass.evalNameM (ts 0) v xs).2 (ZFClass.evalNameM (ts 1) v xs).2
  | @imp m φ ψ ihφ ihψ =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro himp
      by_contra hno
      let Q : ZFSet.{0} → Prop := fun p ↦
        ForcesHS n M₀ v (φ.imp ψ) p xs ∨
          (ForcesHS n M₀ v φ p xs ∧ ForcesHS n M₀ v (∼ψ) p xs)
      have hQDef : M₀.StDef 1 (fun ys ↦ Q (ys 0).1) :=
        (stDef_forcesHS_fixed hZF n v (φ.imp ψ) xs).or
          ((stDef_forcesHS_fixed hZF n v φ xs).and
            (stDef_forcesHS_fixed hZF n v (∼ψ) xs))
      have hDM : (cohenSocksPoset n).sep Q ∈ M₀ :=
        hQDef.sep_mem htr hZF.satisfiesComprehension hpM
      have hDdense : ∀ q ∈ cohenSocksPoset n, ZFSet.pair q cohenSocksOne ∈ cohenSocksLe n →
          ∃ d ∈ (cohenSocksPoset n).sep Q, ZFSet.pair d q ∈ cohenSocksLe n := by
        intro q hq _
        by_cases hf : ForcesHS n M₀ v (φ.imp ψ) q xs
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl hf⟩, hP.2.2.1 q hq⟩
        · rw [forcesHS_imp] at hf
          push Not at hf
          obtain ⟨r, hr, hrq, hφr, hnotψr⟩ := hf hq
          have hnotd : ¬ ∀ u ∈ cohenSocksPoset n, ZFSet.pair u r ∈ cohenSocksLe n →
              ∃ w ∈ cohenSocksPoset n,
                ZFSet.pair w u ∈ cohenSocksLe n ∧ ForcesHS n M₀ v ψ w xs :=
            fun hd ↦ hnotψr (ForcesHS.dense hr hd)
          push Not at hnotd
          obtain ⟨u, hu, hur, hnotψu⟩ := hnotd
          exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inr ⟨hφr.mono hu hur,
            forcesHS_not_iff.mpr ⟨hu, hnotψu⟩⟩⟩, hP.2.2.2.1 u hu r hr q hq hur hrq⟩
      obtain ⟨p, hpG, hpD, _⟩ :=
        hG.exists_dense_below hZF hP hpM hleM hDM ZFSet.sep_subset hG.2.1 hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hf | ⟨hφp, hnotψp⟩
      · exact hno ⟨p, hpG, hf⟩
      · obtain ⟨q, hqG, hψq⟩ := (ihψ xs hxs).mp (himp ((ihφ xs hxs).mpr ⟨p, hpG, hφp⟩))
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (forcesHS_not_iff.mp hnotψp).2 r (hG.1 r hrG) hrp
          (hψq.mono (hG.1 r hrG) hrq)
    · rintro ⟨p, hpG, hf⟩ hφR
      obtain ⟨q, hqG, hφq⟩ := (ihφ xs hxs).mp hφR
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      exact (ihψ xs hxs).mpr ⟨r, hrG,
        (forcesHS_imp.mp hf).2 r (hG.1 r hrG) hrp (hφq.mono (hG.1 r hrG) hrq)⟩
  | @all m φ ih =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro hall
      by_contra hno
      let Q : ZFSet.{0} → Prop := fun p ↦
        ForcesHS n M₀ v φ.all p xs ∨
          ∃ τ : M₀, IsHS n τ.1 ∧ ForcesHS n M₀ v (∼φ) p (Fin.snoc xs τ)
      have hQDef : M₀.StDef 1 (fun zs ↦ Q (zs 0).1) :=
        (stDef_forcesHS_fixed hZF n v φ.all xs).or
          (StDef.ex (((isDef_isHS hZF n).relabel ![0]).and
            (isDef_forcesHS_fixed_snoc hZF n v (∼φ) xs)))
      have hDM : (cohenSocksPoset n).sep Q ∈ M₀ :=
        hQDef.sep_mem htr hZF.satisfiesComprehension hpM
      have hDdense : ∀ q ∈ cohenSocksPoset n, ZFSet.pair q cohenSocksOne ∈ cohenSocksLe n →
          ∃ d ∈ (cohenSocksPoset n).sep Q, ZFSet.pair d q ∈ cohenSocksLe n := by
        intro q hq _
        by_cases hf : ForcesHS n M₀ v φ.all q xs
        · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inl hf⟩, hP.2.2.1 q hq⟩
        · rw [forcesHS_all] at hf
          push Not at hf
          obtain ⟨τ, hτ, hnotφ⟩ := hf hq
          have hnotd : ¬ ∀ u ∈ cohenSocksPoset n, ZFSet.pair u q ∈ cohenSocksLe n →
              ∃ w ∈ cohenSocksPoset n,
                ZFSet.pair w u ∈ cohenSocksLe n ∧ ForcesHS n M₀ v φ w (Fin.snoc xs τ) :=
            fun hd ↦ hnotφ (ForcesHS.dense hq hd)
          push Not at hnotd
          obtain ⟨u, hu, huq, hnotφu⟩ := hnotd
          exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inr ⟨τ, hτ, forcesHS_not_iff.mpr ⟨hu, hnotφu⟩⟩⟩, huq⟩
      obtain ⟨p, hpG, hpD, _⟩ :=
        hG.exists_dense_below hZF hP hpM hleM hDM ZFSet.sep_subset hG.2.1 hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hf | ⟨τ, hτ, hnotφp⟩
      · exact hno ⟨p, hpG, hf⟩
      · have hsnoc_hs : ∀ i : Fin (m + 1), IsHS n ((Fin.snoc xs τ : Fin (m + 1) → M₀) i).1 :=
          Fin.lastCases (by simpa only [Fin.snoc_last] using hτ)
            (fun j ↦ by simpa only [Fin.snoc_castSucc] using hxs j)
        have hsnoc : Fin.snoc (fun i ↦ valHS (xs i) (hxs i)) (valHS τ hτ) =
            fun i ↦ valHS ((Fin.snoc xs τ : Fin (m + 1) → M₀) i) (hsnoc_hs i) := by
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        have hφR : φ.Realize (fun a ↦ valHS (v a) (hv a))
            (fun i ↦ valHS ((Fin.snoc xs τ : Fin (m + 1) → M₀) i) (hsnoc_hs i)) :=
          hsnoc ▸ hall (valHS τ hτ)
        obtain ⟨q, hqG, hφq⟩ := (ih (Fin.snoc xs τ) hsnoc_hs).mp hφR
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (forcesHS_not_iff.mp hnotφp).2 r (hG.1 r hrG) hrp
          (hφq.mono (hG.1 r hrG) hrq)
    · rintro ⟨p, hpG, hf⟩ y
      obtain ⟨τ, hτM, hτHS, hτy⟩ := mem_symSubmodel_iff.mp y.2
      have hsnoc_hs :
          ∀ i : Fin (m + 1), IsHS n ((Fin.snoc xs (⟨τ, hτM⟩ : M₀) : Fin (m + 1) → M₀) i).1 :=
        Fin.lastCases (by simpa only [Fin.snoc_last] using hτHS)
          (fun j ↦ by simpa only [Fin.snoc_castSucc] using hxs j)
      have hyEq : valHS ⟨τ, hτM⟩ hτHS = y := Subtype.ext hτy
      have hsnoc : Fin.snoc (fun i ↦ valHS (xs i) (hxs i)) y =
          fun i ↦ valHS ((Fin.snoc xs (⟨τ, hτM⟩ : M₀) : Fin (m + 1) → M₀) i) (hsnoc_hs i) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hyEq]
        · simp
      rw [hsnoc]
      exact (ih (Fin.snoc xs ⟨τ, hτM⟩) hsnoc_hs).mpr
        ⟨p, hpG, (forcesHS_all.mp hf).2 ⟨τ, hτM⟩ hτHS⟩

/-- Symmetric Forcing Truth Lemma phrased for arbitrary assignments `vG` and `xsG` into
`symSubmodel n M₀ G` together with matching hereditarily symmetric names `v` and `xs` in `M₀`. -/
theorem forcesHS_truth_iff_of_val {n : ℕ} {M₀ : ZFClass.{0}} {α : Type v} {k : ℕ}
    {G : Set ZFSet.{0}} (hZF : M₀.IsZFModel)
    (hG : M₀.IsGenericFilter (cohenSocksPoset n) (cohenSocksLe n) cohenSocksOne G)
    (φ : Language.set.BoundedFormula α k)
    {v : α → M₀} (hvHS : ∀ a, IsHS n (v a).1) {vG : α → symSubmodel n M₀ G}
    (hv : ∀ a, ZFSet.nameVal G (v a).1 = (vG a).1)
    {xs : Fin k → M₀} (hxsHS : ∀ i, IsHS n (xs i).1) {xsG : Fin k → symSubmodel n M₀ G}
    (hxs : ∀ i, ZFSet.nameVal G (xs i).1 = (xsG i).1) :
    φ.Realize vG xsG ↔ ∃ p ∈ G, ForcesHS n M₀ v φ p xs := by
  have hvEq : (fun a ↦ (⟨ZFSet.nameVal G (v a).1,
      mem_symSubmodel_iff.mpr ⟨(v a).1, (v a).2, hvHS a, rfl⟩⟩ :
        symSubmodel n M₀ G)) = vG := funext fun a ↦ Subtype.ext (hv a)
  have hxsEq : (fun i ↦ (⟨ZFSet.nameVal G (xs i).1,
      mem_symSubmodel_iff.mpr ⟨(xs i).1, (xs i).2, hxsHS i, rfl⟩⟩ :
        symSubmodel n M₀ G)) = xsG := funext fun i ↦ Subtype.ext (hxs i)
  rw [← hvEq, ← hxsEq]
  exact forcesHS_truth_iff hZF hG φ v hvHS xs hxsHS

/-! ### 5. Automorphism Symmetry Lemma (`actCond` / `actName` Invariance) -/

private lemma actCond_inv_cancel_right (n : ℕ) (g : GPerm n) (p : ZFSet.{0}) :
    actCond n g (actCond n g⁻¹ p) = p := by
  rw [← actCond_mul, mul_inv_cancel, actCond_one]

private lemma actName_inv_cancel_right (n : ℕ) (g : GPerm n) (τ : ZFSet.{0}) :
    actName n g (actName n g⁻¹ τ) = τ := by
  rw [← actName_mul, mul_inv_cancel, actName_one]

private lemma actCond_mem_poset_iff {n : ℕ} {g : GPerm n} {p : ZFSet.{0}} :
    actCond n g p ∈ cohenSocksPoset n ↔ p ∈ cohenSocksPoset n :=
  ⟨fun h ↦ actCond_inv_cancel n g p ▸ actCond_mem_poset g⁻¹ h, actCond_mem_poset g⟩

/-- Invariance of the forcing order `cohenSocksLe n` under `actCond n g`. -/
theorem pair_mem_cohenSocksLe_actCond_iff {n : ℕ} {g : GPerm n} {p q : ZFSet.{0}} :
    ZFSet.pair (actCond n g q) (actCond n g p) ∈ cohenSocksLe n ↔
      ZFSet.pair q p ∈ cohenSocksLe n := by
  simp only [pair_mem_cohenSocksLe_iff, actCond_mem_poset_iff]
  refine ⟨fun ⟨hq, hp, hsub⟩ ↦ ⟨hq, hp, ?_⟩,
    fun ⟨hq, hp, hsub⟩ ↦ ⟨hq, hp, actCond_mono hsub⟩⟩
  rw [← actCond_inv_cancel n g p, ← actCond_inv_cancel n g q]
  exact actCond_mono hsub

private lemma pair_actCond_inv_mem_cohenSocksLe {n : ℕ} {g : GPerm n} {q p : ZFSet.{0}}
    (h : ZFSet.pair q (actCond n g p) ∈ cohenSocksLe n) :
    ZFSet.pair (actCond n g⁻¹ q) p ∈ cohenSocksLe n :=
  (pair_mem_cohenSocksLe_actCond_iff (g := g)).mp (by rwa [actCond_inv_cancel_right])

private lemma pair_actCond_mem_cohenSocksLe_right {n : ℕ} {g : GPerm n} {r q : ZFSet.{0}}
    (h : ZFSet.pair r (actCond n g⁻¹ q) ∈ cohenSocksLe n) :
    ZFSet.pair (actCond n g r) q ∈ cohenSocksLe n := by
  simpa only [actCond_inv_cancel_right] using (pair_mem_cohenSocksLe_actCond_iff (g := g)).mpr h

private lemma stFrcsEq_actName_mp {n : ℕ} :
    ∀ (x : ZFSet.{0} × ZFSet.{0}) (g : GPerm n) (p : ZFSet.{0}),
      ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p x.1 x.2 →
      ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n)
        (actCond n g p) (actName n g x.1) (actName n g x.2) := by
  intro x
  induction x using ZFSet.pairRank_wf.induction with
  | h x ih =>
    rcases x with ⟨τ₁, τ₂⟩
    intro g p hfeq
    obtain ⟨hp, hL, hR⟩ := ZFSet.stFrcsEq_iff.mp hfeq
    refine ZFSet.stFrcsEq_iff.mpr
      ⟨actCond_mem_poset g hp, fun σ s hσs hs q hq hqp hqs ↦ ?_,
        fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩
    · have hσ₀s₀ : ZFSet.pair (actName n g⁻¹ σ) (actCond n g⁻¹ s) ∈ τ₁ :=
        (pair_mem_actName_iff hs).mp hσs
      have hq₀s₀ : ZFSet.pair (actCond n g⁻¹ q) (actCond n g⁻¹ s) ∈ cohenSocksLe n :=
        (pair_mem_cohenSocksLe_actCond_iff (g := g)).mp
          (by simpa only [actCond_inv_cancel_right] using hqs)
      obtain ⟨r₀, hr₀, hr₀q₀, σ₀', s₀', hσ₀'s₀', hs₀', hr₀s₀', hr₀eq⟩ :=
        hL _ _ hσ₀s₀ (actCond_mem_poset g⁻¹ hs) _ (actCond_mem_poset g⁻¹ hq)
          (pair_actCond_inv_mem_cohenSocksLe hqp) hq₀s₀
      refine ⟨actCond n g r₀, actCond_mem_poset g hr₀,
        pair_actCond_mem_cohenSocksLe_right hr₀q₀, actName n g σ₀', actCond n g s₀',
        mem_actName_iff.mpr (.inl ⟨σ₀', s₀', hσ₀'s₀', hs₀', rfl⟩),
        actCond_mem_poset g hs₀', pair_mem_cohenSocksLe_actCond_iff.mpr hr₀s₀', ?_⟩
      have hlt := ZFSet.pairRank_lt_of_pair_mem hσ₀s₀ hσ₀'s₀'
      simpa only [actName_inv_cancel_right] using ih (_, _) hlt g r₀ hr₀eq
    · have hσ₀'s₀' : ZFSet.pair (actName n g⁻¹ σ') (actCond n g⁻¹ s') ∈ τ₂ :=
        (pair_mem_actName_iff hs').mp hσ's'
      have hq₀s₀' : ZFSet.pair (actCond n g⁻¹ q) (actCond n g⁻¹ s') ∈ cohenSocksLe n :=
        (pair_mem_cohenSocksLe_actCond_iff (g := g)).mp
          (by simpa only [actCond_inv_cancel_right] using hqs')
      obtain ⟨r₀, hr₀, hr₀q₀, σ₀, s₀, hσ₀s₀, hs₀, hr₀s₀, hr₀eq⟩ :=
        hR _ _ hσ₀'s₀' (actCond_mem_poset g⁻¹ hs') _ (actCond_mem_poset g⁻¹ hq)
          (pair_actCond_inv_mem_cohenSocksLe hqp) hq₀s₀'
      refine ⟨actCond n g r₀, actCond_mem_poset g hr₀,
        pair_actCond_mem_cohenSocksLe_right hr₀q₀, actName n g σ₀, actCond n g s₀,
        mem_actName_iff.mpr (.inl ⟨σ₀, s₀, hσ₀s₀, hs₀, rfl⟩),
        actCond_mem_poset g hs₀, pair_mem_cohenSocksLe_actCond_iff.mpr hr₀s₀, ?_⟩
      have hlt := ZFSet.pairRank_lt_swap_of_pair_mem hσ₀s₀ hσ₀'s₀'
      simpa only [actName_inv_cancel_right] using ih (_, _) hlt g r₀ hr₀eq

/-- Symmetry invariance of equality forcing `StFrcsEq` under `GPerm n`. -/
theorem stFrcsEq_actName {n : ℕ} (g : GPerm n) {p τ₁ τ₂ : ZFSet.{0}} :
    ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n) p τ₁ τ₂ ↔
      ZFSet.StFrcsEq (cohenSocksPoset n) (cohenSocksLe n)
        (actCond n g p) (actName n g τ₁) (actName n g τ₂) :=
  ⟨stFrcsEq_actName_mp (_, _) g p, fun h ↦ by
    simpa only [actCond_inv_cancel, actName_inv_cancel] using
      stFrcsEq_actName_mp (_, _) g⁻¹ (actCond n g p) h⟩

private lemma stFrcsMem_actName_mp {n : ℕ} (g : GPerm n) {p τ₁ τ₂ : ZFSet.{0}}
    (h : ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) p τ₁ τ₂) :
    ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n)
      (actCond n g p) (actName n g τ₁) (actName n g τ₂) := by
  obtain ⟨hp, hmem⟩ := ZFSet.stFrcsMem_iff.mp h
  refine ZFSet.stFrcsMem_iff.mpr ⟨actCond_mem_poset g hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀q₀, σ₀, s₀, hσ₀s₀, hs₀, hr₀s₀, hr₀eq⟩ :=
    hmem _ (actCond_mem_poset g⁻¹ hq) (pair_actCond_inv_mem_cohenSocksLe hqp)
  exact ⟨actCond n g r₀, actCond_mem_poset g hr₀, pair_actCond_mem_cohenSocksLe_right hr₀q₀,
    actName n g σ₀, actCond n g s₀, mem_actName_iff.mpr (.inl ⟨σ₀, s₀, hσ₀s₀, hs₀, rfl⟩),
    actCond_mem_poset g hs₀, pair_mem_cohenSocksLe_actCond_iff.mpr hr₀s₀,
    (stFrcsEq_actName g).mp hr₀eq⟩

/-- Symmetry invariance of membership forcing `StFrcsMem` under `GPerm n`. -/
theorem stFrcsMem_actName {n : ℕ} (g : GPerm n) {p τ₁ τ₂ : ZFSet.{0}} :
    ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n) p τ₁ τ₂ ↔
      ZFSet.StFrcsMem (cohenSocksPoset n) (cohenSocksLe n)
        (actCond n g p) (actName n g τ₁) (actName n g τ₂) :=
  ⟨stFrcsMem_actName_mp g, fun h ↦ by
    simpa only [actCond_inv_cancel, actName_inv_cancel] using stFrcsMem_actName_mp g⁻¹ h⟩

/-- Action of `GPerm n` on internal elements of a transitive `ZF`-model `M₀`. -/
noncomputable def actNameM {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : GPerm n) (τ : M₀) : M₀ :=
  ⟨actName n g τ.1, IsZFModel.actName_mem hZF g τ.2⟩

theorem actNameM_def {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : GPerm n) (τ : M₀) :
    actNameM hZF g τ = ⟨actName n g τ.1, IsZFModel.actName_mem hZF g τ.2⟩ := by rfl

@[simp] theorem coe_actNameM {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : GPerm n) (τ : M₀) :
    (actNameM hZF g τ).1 = actName n g τ.1 := by rfl

@[simp] theorem actNameM_inv_cancel {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : GPerm n) (τ : M₀) :
    actNameM hZF g⁻¹ (actNameM hZF g τ) = τ :=
  Subtype.ext (actName_inv_cancel n g τ.1)

@[simp] theorem actNameM_inv_cancel_right {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) {n : ℕ}
    (g : GPerm n) (τ : M₀) :
    actNameM hZF g (actNameM hZF g⁻¹ τ) = τ :=
  Subtype.ext (actName_inv_cancel_right n g τ.1)

private lemma evalNameM_actNameM {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel)
    (g : GPerm n) {α : Type v} {k : ℕ} (t : Language.set.Term (α ⊕ Fin k))
    (v : α → M₀) (xs : Fin k → M₀) :
    (ZFClass.evalNameM t (actNameM hZF g ∘ v) (actNameM hZF g ∘ xs)).1 =
      actName n g (ZFClass.evalNameM t v xs).1 := by
  cases t with
  | var x =>
    cases x with
    | inl a => rfl
    | inr i => rfl
  | func f _ => exact Empty.elim f

/-- **Symmetry Lemma**: symmetric weak forcing `ForcesHS` is invariant under the action of
`GPerm n` on conditions and parameter/variable names. -/
theorem forcesHS_actName {n : ℕ} {M₀ : ZFClass.{0}} (hZF : M₀.IsZFModel) (g : GPerm n)
    {α : Type v} {k : ℕ} {v : α → M₀} {φ : Language.set.BoundedFormula α k}
    {p : ZFSet.{0}} {xs : Fin k → M₀} :
    ForcesHS n M₀ v φ p xs ↔
      ForcesHS n M₀ (actNameM hZF g ∘ v) φ (actCond n g p) (actNameM hZF g ∘ xs) := by
  induction φ generalizing p with
  | falsum => simp only [ForcesHS]
  | equal t₁ t₂ =>
    simp only [ForcesHS, evalNameM_actNameM]
    exact stFrcsEq_actName g
  | rel r ts =>
    cases r
    simp only [ForcesHS, evalNameM_actNameM]
    exact stFrcsMem_actName g
  | imp φ ψ ihφ ihψ =>
    simp only [forcesHS_imp]
    refine and_congr actCond_mem_poset_iff.symm
      ⟨fun h q hq hqp hφ ↦ ?_, fun h q hq hqp hφ ↦ ?_⟩
    · have hφ' : ForcesHS n M₀ v φ (actCond n g⁻¹ q) xs :=
        ihφ.mpr (by simpa only [actCond_inv_cancel_right] using hφ)
      simpa only [actCond_inv_cancel_right] using ihψ.mp
        (h _ (actCond_mem_poset g⁻¹ hq) (pair_actCond_inv_mem_cohenSocksLe hqp) hφ')
    · exact ihψ.mpr (h (actCond n g q) (actCond_mem_poset g hq)
        (pair_mem_cohenSocksLe_actCond_iff.mpr hqp) (ihφ.mp hφ))
  | all φ ih =>
    simp only [forcesHS_all]
    refine and_congr actCond_mem_poset_iff.symm
      ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ?_⟩
    · let τ₀ := actNameM hZF g⁻¹ τ
      have hτ₀ : IsHS n τ₀.1 := by
        dsimp only [τ₀]; rw [coe_actNameM]; exact isHS_actName g⁻¹ hτ
      have hsnoc : Fin.snoc (actNameM hZF g ∘ xs) τ = actNameM hZF g ∘ Fin.snoc xs τ₀ := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [τ₀]
      rw [hsnoc]
      exact ih.mp (h τ₀ hτ₀)
    · have hτ' : IsHS n (actNameM hZF g τ).1 := by
        rw [coe_actNameM]; exact isHS_actName g hτ
      exact ih.mpr (by rw [Fin.comp_snoc]; exact h (actNameM hZF g τ) hτ')

end Papers.arxiv_2309_11634
