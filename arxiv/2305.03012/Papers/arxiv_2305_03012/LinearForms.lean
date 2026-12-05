module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.GowersUniformity
import Mathlib.Data.Finset.Sort

/-!
# Base Variable Sets, Cut-Type Seminorms, and Dual Linear Forms

This module formalizes the variable-index machinery, cut-type seminorms, and dual linear forms
from Davi Castro-Silva, *Quasirandom additive sets and Cayley hypergraphs* (`arXiv:2305.03012v1`,
Section 3), proved under standard Lean axioms:

1. **Base and auxiliary variable blocks**: `baseVars`, `stepVars`, `formWeight`, `systemWeight`,
   and `systemVars`.
2. **Sub-form evaluation and cut-type seminorm**: `evalSubForm`, `expect_evalSubForm_superset`,
   and `systemCutNorm`.
3. **Dual linear forms**: `heavyBaseElem`, `dualForm`, weight reduction `formWeight_dualForm_lt`,
   injectivity `dualForm_injective`, and the averaging identity `dualFun_eq_expect_prod_dualForm`.

## Main declarations

* `Papers.arxiv_2305_03012.baseVars`, `Papers.arxiv_2305_03012.stepVars`,
  `Papers.arxiv_2305_03012.formWeight`, `Papers.arxiv_2305_03012.systemWeight`,
  `Papers.arxiv_2305_03012.systemVars`.
* `Papers.arxiv_2305_03012.evalSubForm`,
  `Papers.arxiv_2305_03012.expect_evalSubForm_superset`,
  `Papers.arxiv_2305_03012.systemCutNorm`.
* `Papers.arxiv_2305_03012.heavyBaseElem`, `Papers.arxiv_2305_03012.dualForm`,
  `Papers.arxiv_2305_03012.dualFun_eq_expect_prod_dualForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset AddCommGroup
open scoped BigOperators

/-! ### Base Variables, Auxiliary Step Variables, and System Weights -/

section BaseVarsAndCutNorm

/-- Base index set $V_0 = \{(0, 1), \dots, (0, k)\} \subset \mathbb{N} \times \mathbb{N}$. -/
def baseVars (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).map ⟨fun j ↦ (0, j + 1), fun _ _ h ↦ by injection h with _ h'; omega⟩

/-- Definitional unfolding of `baseVars`. -/
lemma baseVars_def (k : ℕ) : baseVars k =
    (Finset.range k).map ⟨fun j ↦ (0, j + 1), fun _ _ h ↦ by injection h with _ h'; omega⟩ := by
  rfl

/-- Membership characterization for `baseVars`. -/
@[simp, grind =]
lemma mem_baseVars {k : ℕ} {v : ℕ × ℕ} :
    v ∈ baseVars k ↔ v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 ≤ k := by
  simp only [baseVars, mem_map, mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    have hj1 : 0 = v.1 := congrArg Prod.fst h
    have hj2 : j + 1 = v.2 := congrArg Prod.snd h
    exact ⟨hj1.symm, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨v.2 - 1, by omega, Prod.ext h1.symm (by change v.2 - 1 + 1 = v.2; omega)⟩

/-- Cardinality `#(baseVars k) = k`. -/
@[simp, grind =]
lemma card_baseVars (k : ℕ) : #(baseVars k) = k := by simp [baseVars]

/-- Auxiliary fresh variable block $I_{t, d} = \{(t + 1, 1), \dots, (t + 1, d + 1)\}$. -/
def stepVars (t d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1)).map
    ⟨fun i ↦ (t + 1, i + 1), fun _ _ h ↦ by injection h with _ h'; omega⟩

/-- Definitional unfolding of `stepVars`. -/
lemma stepVars_def (t d : ℕ) : stepVars t d =
    (Finset.range (d + 1)).map
      ⟨fun i ↦ (t + 1, i + 1), fun _ _ h ↦ by injection h with _ h'; omega⟩ := by
  rfl

/-- Membership characterization for `stepVars`. -/
@[simp, grind =]
lemma mem_stepVars {t d : ℕ} {v : ℕ × ℕ} :
    v ∈ stepVars t d ↔ v.1 = t + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ d + 1 := by
  simp only [stepVars, mem_map, mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    have hi1 : t + 1 = v.1 := congrArg Prod.fst h
    have hi2 : i + 1 = v.2 := congrArg Prod.snd h
    exact ⟨hi1.symm, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨v.2 - 1, by omega, Prod.ext h1.symm (by change v.2 - 1 + 1 = v.2; omega)⟩

/-- Cardinality `#(stepVars t d) = d + 1`. -/
@[simp, grind =]
lemma card_stepVars (t d : ℕ) : #(stepVars t d) = d + 1 := by simp [stepVars]

/-- `baseVars k` and `stepVars t d` are always disjoint. -/
lemma disjoint_baseVars_stepVars (k t d : ℕ) : Disjoint (baseVars k) (stepVars t d) := by
  rw [disjoint_left]
  intro v hv1 hv2
  have h1 := (mem_baseVars.mp hv1).1
  have h2 := (mem_stepVars.mp hv2).1
  omega

/-- Distinct auxiliary variable blocks `stepVars t₁ d` and `stepVars t₂ d` are disjoint. -/
lemma disjoint_stepVars {t₁ t₂ d : ℕ} (ht : t₁ ≠ t₂) :
    Disjoint (stepVars t₁ d) (stepVars t₂ d) := by
  rw [disjoint_left]
  intro v hv1 hv2
  have h1 := (mem_stepVars.mp hv1).1
  have h2 := (mem_stepVars.mp hv2).1
  omega

/-- Base weight $w_0(\phi) = |\phi \cap V_0|$ of a $\{0, 1\}$-linear form $\phi$. -/
def formWeight (k : ℕ) (φ : Finset (ℕ × ℕ)) : ℕ := #(φ ∩ baseVars k)

/-- Definitional unfolding of `formWeight`. -/
lemma formWeight_def (k : ℕ) (φ : Finset (ℕ × ℕ)) :
    formWeight k φ = #(φ ∩ baseVars k) := by rfl

/-- The base linear form $V_0$ has weight $k$. -/
@[simp, grind =]
lemma formWeight_baseVars (k : ℕ) : formWeight k (baseVars k) = k := by simp [formWeight]

/-- System weight $w_0(\Phi) = \max_{\phi \in \Phi} w_0(\phi)$ (and $0$ when $\Phi = \emptyset$). -/
def systemWeight (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ))) : ℕ :=
  Φ.sup (formWeight k)

/-- Definitional unfolding of `systemWeight`. -/
lemma systemWeight_def (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ))) :
    systemWeight k Φ = Φ.sup (formWeight k) := by rfl

/-- Upper bound `formWeight k φ ≤ systemWeight k Φ` for every $\phi \in \Phi$. -/
lemma formWeight_le_systemWeight {k : ℕ} {Φ : Finset (Finset (ℕ × ℕ))} {φ : Finset (ℕ × ℕ)}
    (hφ : φ ∈ Φ) : formWeight k φ ≤ systemWeight k Φ :=
  Finset.le_sup hφ

/-- A finite system $\Phi$ has weight at most $d$ iff every form in $\Phi$ has weight at most
$d$. -/
@[simp, grind =]
lemma systemWeight_le_iff {k d : ℕ} {Φ : Finset (Finset (ℕ × ℕ))} :
    systemWeight k Φ ≤ d ↔ ∀ φ ∈ Φ, formWeight k φ ≤ d :=
  Finset.sup_le_iff

/-- If $\Phi$ is nonempty, some form $\phi \in \Phi$ attains `systemWeight k Φ`. -/
lemma exists_formWeight_eq_systemWeight {k : ℕ} {Φ : Finset (Finset (ℕ × ℕ))}
    (hΦ : Φ.Nonempty) : ∃ φ ∈ Φ, formWeight k φ = systemWeight k Φ := by
  obtain ⟨φ, hφ, hmax⟩ := Finset.exists_max_image Φ (formWeight k) hΦ
  exact ⟨φ, hφ, le_antisymm (formWeight_le_systemWeight hφ)
    (Finset.sup_le fun ψ hψ ↦ hmax ψ hψ)⟩

/-- Active variable set $V(\Phi) = V_0 \cup \bigcup_{\phi \in \Phi} \phi$ associated to a linear
system $\Phi$ on $\mathbb{N} \times \mathbb{N}$. -/
def systemVars (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ))) : Finset (ℕ × ℕ) :=
  baseVars k ∪ Φ.biUnion id

/-- Definitional unfolding of `systemVars`. -/
lemma systemVars_def (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ))) :
    systemVars k Φ = baseVars k ∪ Φ.biUnion id := by rfl

/-- Membership characterization for `systemVars`. -/
@[grind =]
lemma mem_systemVars {k : ℕ} {Φ : Finset (Finset (ℕ × ℕ))} {v : ℕ × ℕ} :
    v ∈ systemVars k Φ ↔ v ∈ baseVars k ∨ ∃ φ ∈ Φ, v ∈ φ := by
  simp [systemVars_def]

/-- The base set $V_0$ is contained in `systemVars k Φ`. -/
lemma baseVars_subset_systemVars (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ))) :
    baseVars k ⊆ systemVars k Φ := subset_union_left

/-- Every constituent form $\phi \in \Phi$ is contained in `systemVars k Φ`. -/
lemma subset_systemVars {k : ℕ} {Φ : Finset (Finset (ℕ × ℕ))} {φ : Finset (ℕ × ℕ)}
    (hφ : φ ∈ Φ) : φ ⊆ systemVars k Φ :=
  (Finset.subset_biUnion_of_mem id hφ).trans subset_union_right

/-- Evaluation of a $\{0, 1\}$-linear form $\phi$ on a tuple $x : \mathord{\uparrow}W \to G$
indexed by a finite variable domain $W$. -/
def evalSubForm {G : Type*} [AddCommMonoid G] (W φ : Finset (ℕ × ℕ)) (x : ↥W → G) : G :=
  ∑ v : ↥W, if v.1 ∈ φ then x v else 0

/-- Definitional unfolding of `evalSubForm`. -/
lemma evalSubForm_def {G : Type*} [AddCommMonoid G] (W φ : Finset (ℕ × ℕ)) (x : ↥W → G) :
    evalSubForm W φ x = ∑ v : ↥W, if v.1 ∈ φ then x v else 0 := by rfl

/-- When $\phi \subseteq W$, `evalSubForm W φ x` sums the coordinates of $x$ over $\phi$
extended by $0$ outside $W$. -/
lemma evalSubForm_eq_evalLinearForm_extend {G : Type*} [AddCommMonoid G]
    {W φ : Finset (ℕ × ℕ)} (hφW : φ ⊆ W) (x : ↥W → G) :
    evalSubForm W φ x =
      evalLinearForm φ (fun v ↦ if hv : v ∈ W then x ⟨v, hv⟩ else 0) := by
  rw [evalSubForm_def, evalLinearForm_def,
    ← sum_filter (p := fun v : ↥W ↦ v.1 ∈ φ) (f := x)]
  refine sum_bij (fun (v : ↥W) _ ↦ v.1) (fun _ hv ↦ (mem_filter.mp hv).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, hφW hv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)
    (fun v _ ↦ by simp [v.2])

/-- Marginalization over extra coordinates `W \ V`: replacing `systemVars k Φ` by any superset
`W ⊇ systemVars k Φ` leaves the expectation of any product over `baseVars k` and `φ ∈ Φ`
unchanged. -/
theorem expect_evalSubForm_superset {k : ℕ} {Φ : Finset (Finset (ℕ × ℕ))}
    {W : Finset (ℕ × ℕ)} (hW : systemVars k Φ ⊆ W)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (u : Finset (ℕ × ℕ) → G → ℝ) :
    (𝔼 x : ↥W → G,
      f (evalSubForm W (baseVars k) x) * ∏ φ ∈ Φ, u φ (evalSubForm W φ x)) =
      𝔼 y : ↥(systemVars k Φ) → G,
        f (evalSubForm (systemVars k Φ) (baseVars k) y) *
          ∏ φ ∈ Φ, u φ (evalSubForm (systemVars k Φ) φ y) := by
  let V := systemVars k Φ
  let e : (↥W → G) ≃ (↥V → G) × (↥(W \ V) → G) :=
    { toFun x := (fun v ↦ x ⟨v.1, hW v.2⟩, fun w ↦ x ⟨w.1, (mem_sdiff.mp w.2).1⟩)
      invFun p v :=
        if hv : v.1 ∈ V then p.1 ⟨v.1, hv⟩
        else p.2 ⟨v.1, mem_sdiff.mpr ⟨v.2, hv⟩⟩
      left_inv x := by
        ext v
        by_cases hv : v.1 ∈ V <;> simp [hv]
      right_inv p := by
        ext v
        · simp [v.2]
        · have hv : v.1 ∉ V := (mem_sdiff.mp v.2).2
          simp [hv] }
  have heval {φ : Finset (ℕ × ℕ)} (hφV : φ ⊆ V) (p : (↥V → G) × (↥(W \ V) → G)) :
      evalSubForm W φ (e.symm p) = evalSubForm V φ p.1 := by
    rw [evalSubForm_eq_evalLinearForm_extend (hφV.trans hW),
      evalSubForm_eq_evalLinearForm_extend hφV, evalLinearForm_def, evalLinearForm_def]
    refine sum_congr rfl fun v hv ↦ ?_
    have hvV : v ∈ V := hφV hv
    have hvW : v ∈ W := hW hvV
    simp [e, hvV, hvW]
  rw [← Fintype.expect_equiv e.symm
    (fun p ↦ f (evalSubForm W (baseVars k) (e.symm p)) *
      ∏ φ ∈ Φ, u φ (evalSubForm W φ (e.symm p)))
    (fun x ↦ f (evalSubForm W (baseVars k) x) * ∏ φ ∈ Φ, u φ (evalSubForm W φ x))
    (fun _ ↦ rfl), ← univ_product_univ, expect_product]
  refine expect_congr rfl fun y _ ↦ ?_
  have hc (z : ↥(W \ V) → G) :
      f (evalSubForm W (baseVars k) (e.symm (y, z))) *
        ∏ φ ∈ Φ, u φ (evalSubForm W φ (e.symm (y, z))) =
        f (evalSubForm V (baseVars k) y) * ∏ φ ∈ Φ, u φ (evalSubForm V φ y) := by
    rw [heval (baseVars_subset_systemVars k Φ) (y, z)]
    congr 1
    exact prod_congr rfl fun φ hφ ↦ by rw [heval (subset_systemVars hφ) (y, z)]
  simp_rw [hc]
  exact Fintype.expect_const _

/-- Cut-type seminorm $\|f\|_{\square(\Phi)}$ associated to a linear system $\Phi$ on
$G^{V(\Phi)}$: the supremum over $1$-bounded functions $u_\phi : G \to [-1, 1]$ ($\phi \in \Phi$)
of $\mathbb{E}_{x \in G^{V(\Phi)}} f(\Sigma_{V_0}(x)) \prod_{\phi \in \Phi} u_\phi(\phi(x))$. -/
noncomputable def systemCutNorm (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) : ℝ :=
  sSup (Set.range fun u : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1} ↦
    𝔼 x : ↥(systemVars k Φ) → G,
      f (evalSubForm (systemVars k Φ) (baseVars k) x) *
        ∏ φ ∈ Φ, (u φ (evalSubForm (systemVars k Φ) φ x)).1)

/-- Definitional unfolding of `systemCutNorm`. -/
lemma systemCutNorm_def (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    systemCutNorm k Φ f =
      sSup (Set.range fun u : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1} ↦
        𝔼 x : ↥(systemVars k Φ) → G,
          f (evalSubForm (systemVars k Φ) (baseVars k) x) *
            ∏ φ ∈ Φ, (u φ (evalSubForm (systemVars k Φ) φ x)).1) := by rfl

private lemma abs_expect_prod_bounded_le_expect_abs (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ)
    (u : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1}) :
    |𝔼 x : ↥(systemVars k Φ) → G,
      f (evalSubForm (systemVars k Φ) (baseVars k) x) *
        ∏ φ ∈ Φ, (u φ (evalSubForm (systemVars k Φ) φ x)).1| ≤
      𝔼 x : ↥(systemVars k Φ) → G, |f (evalSubForm (systemVars k Φ) (baseVars k) x)| := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun x _ ↦ ?_)
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun φ _ ↦ (u φ _).2)

private lemma bddAbove_systemCutNorm_range (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    BddAbove (Set.range fun u : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1} ↦
      𝔼 x : ↥(systemVars k Φ) → G,
        f (evalSubForm (systemVars k Φ) (baseVars k) x) *
          ∏ φ ∈ Φ, (u φ (evalSubForm (systemVars k Φ) φ x)).1) := by
  refine ⟨𝔼 x : ↥(systemVars k Φ) → G, |f (evalSubForm (systemVars k Φ) (baseVars k) x)|, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (le_abs_self _).trans (abs_expect_prod_bounded_le_expect_abs k Φ f u)

/-- Any family of $1$-bounded functions $u_\phi : G \to [-1, 1]$ ($\phi \in \Phi$) gives a lower
bound for `systemCutNorm k Φ f`. -/
theorem le_systemCutNorm (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ)
    (u : Finset (ℕ × ℕ) → G → ℝ) (hu : ∀ φ ∈ Φ, ∀ z, |u φ z| ≤ 1) :
    (𝔼 x : ↥(systemVars k Φ) → G,
      f (evalSubForm (systemVars k Φ) (baseVars k) x) *
        ∏ φ ∈ Φ, u φ (evalSubForm (systemVars k Φ) φ x)) ≤
      systemCutNorm k Φ f := by
  classical
  let u' : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1} := fun φ z ↦
    if hφ : φ ∈ Φ then ⟨u φ z, hu φ hφ z⟩ else ⟨0, by norm_num⟩
  have heq :
      (𝔼 x : ↥(systemVars k Φ) → G,
        f (evalSubForm (systemVars k Φ) (baseVars k) x) *
          ∏ φ ∈ Φ, u φ (evalSubForm (systemVars k Φ) φ x)) =
        𝔼 x : ↥(systemVars k Φ) → G,
          f (evalSubForm (systemVars k Φ) (baseVars k) x) *
            ∏ φ ∈ Φ, (u' φ (evalSubForm (systemVars k Φ) φ x)).1 := by
    refine expect_congr rfl fun x _ ↦ ?_
    congr 1
    exact prod_congr rfl fun φ hφ ↦ by simp [u', hφ]
  rw [heq, systemCutNorm_def]
  exact le_csSup (bddAbove_systemCutNorm_range k Φ f) ⟨u', rfl⟩

/-- Nonnegativity $0 \le \|f\|_{\square(\Phi)}$ whenever $\Phi \ne \emptyset$. -/
theorem systemCutNorm_nonneg (k : ℕ) {Φ : Finset (Finset (ℕ × ℕ))} (hΦ : Φ.Nonempty)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    0 ≤ systemCutNorm k Φ f := by
  obtain ⟨φ₀, hφ₀⟩ := hΦ
  have h0 := le_systemCutNorm k Φ f (fun _ _ ↦ 0) (fun _ _ _ ↦ by norm_num)
  have hz : (𝔼 x : ↥(systemVars k Φ) → G,
      f (evalSubForm (systemVars k Φ) (baseVars k) x) * ∏ φ ∈ Φ, (0 : ℝ)) = 0 :=
    expect_eq_zero fun x _ ↦ by rw [prod_eq_zero hφ₀ rfl, mul_zero]
  rw [hz] at h0
  exact h0

/-- Upper-bound characterization of `systemCutNorm` for thresholds $M \in \mathbb{R}$. -/
theorem systemCutNorm_le_iff (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) {M : ℝ} :
    systemCutNorm k Φ f ≤ M ↔
      ∀ (u : Finset (ℕ × ℕ) → G → ℝ), (∀ φ ∈ Φ, ∀ z, |u φ z| ≤ 1) →
        (𝔼 x : ↥(systemVars k Φ) → G,
          f (evalSubForm (systemVars k Φ) (baseVars k) x) *
            ∏ φ ∈ Φ, u φ (evalSubForm (systemVars k Φ) φ x)) ≤ M := by
  refine ⟨fun hle u hu ↦ (le_systemCutNorm k Φ f u hu).trans hle, fun hbound ↦ ?_⟩
  rw [systemCutNorm_def]
  have hne : (Set.range fun u : Finset (ℕ × ℕ) → G → {r : ℝ // |r| ≤ 1} ↦
      𝔼 x : ↥(systemVars k Φ) → G,
        f (evalSubForm (systemVars k Φ) (baseVars k) x) *
          ∏ φ ∈ Φ, (u φ (evalSubForm (systemVars k Φ) φ x)).1).Nonempty :=
    ⟨_, ⟨fun _ _ ↦ ⟨0, by norm_num⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨u, rfl⟩
  exact hbound (fun φ z ↦ (u φ z).1) (fun φ _ z ↦ (u φ z).2)

/-- Upper bound $\|f\|_{\square(\Phi)} \le 1$ whenever $|f| \le 1$. -/
theorem systemCutNorm_le_one (k : ℕ) (Φ : Finset (Finset (ℕ × ℕ)))
    {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    systemCutNorm k Φ f ≤ 1 := by
  rw [systemCutNorm_le_iff k Φ f]
  intro u hu
  refine (le_abs_self _).trans ((abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ ↦ ?_))
  rw [abs_mul, abs_prod]
  have hp : ∏ φ ∈ Φ, |u φ (evalSubForm (systemVars k Φ) φ x)| ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun φ hφ ↦ hu φ hφ _
  exact (mul_le_mul (hf _) hp (prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private def natPairLexLE (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private lemma natPairLexLE_iff_toLex (a b : ℕ × ℕ) :
    natPairLexLE a b ↔ toLex a ≤ toLex b :=
  Prod.Lex.toLex_le_toLex.symm

private local instance instDecidableRelNatPairLexLE : DecidableRel natPairLexLE := fun a b ↦
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

private local instance instIsTransNatPairLexLE : IsTrans (ℕ × ℕ) natPairLexLE where
  trans a b c hab hbc :=
    (natPairLexLE_iff_toLex a c).mpr
      (((natPairLexLE_iff_toLex a b).mp hab).trans ((natPairLexLE_iff_toLex b c).mp hbc))

private local instance instAntisymmNatPairLexLE : Std.Antisymm natPairLexLE where
  antisymm a b hab hba :=
    toLex.injective
      (le_antisymm ((natPairLexLE_iff_toLex a b).mp hab) ((natPairLexLE_iff_toLex b a).mp hba))

private local instance instTotalNatPairLexLE : Std.Total natPairLexLE where
  total a b := by
    rcases le_total (toLex a) (toLex b) with h | h
    · exact Or.inl ((natPairLexLE_iff_toLex a b).mpr h)
    · exact Or.inr ((natPairLexLE_iff_toLex b a).mpr h)

private def heavyBaseList (k : ℕ) (φ : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (φ ∩ baseVars k).sort natPairLexLE

private lemma heavyBaseList_def (k : ℕ) (φ : Finset (ℕ × ℕ)) :
    heavyBaseList k φ = (φ ∩ baseVars k).sort natPairLexLE := rfl

private lemma length_heavyBaseList (k : ℕ) (φ : Finset (ℕ × ℕ)) :
    (heavyBaseList k φ).length = formWeight k φ := by
  rw [heavyBaseList_def, Finset.length_sort, formWeight_def]

private lemma heavyBaseList_nodup (k : ℕ) (φ : Finset (ℕ × ℕ)) : (heavyBaseList k φ).Nodup := by
  rw [heavyBaseList_def]
  exact Finset.sort_nodup (φ ∩ baseVars k) natPairLexLE

private lemma mem_heavyBaseList {k : ℕ} {φ : Finset (ℕ × ℕ)} {v : ℕ × ℕ} :
    v ∈ heavyBaseList k φ ↔ v ∈ φ ∩ baseVars k := by
  rw [heavyBaseList_def]
  exact Finset.mem_sort natPairLexLE

/-- When $d + 1 \le w_0(\phi)$, the first $d + 1$ base variables in $\phi \cap V_0$ indexed by
`i : Fin (d + 1)`. -/
def heavyBaseElem (k d : ℕ) (φ : Finset (ℕ × ℕ)) (hφ : d + 1 ≤ formWeight k φ)
    (i : Fin (d + 1)) : ℕ × ℕ :=
  (heavyBaseList k φ)[i.1]'(by rw [length_heavyBaseList]; omega)

/-- `heavyBaseElem` lies in `φ ∩ baseVars k`. -/
lemma heavyBaseElem_mem {k d : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (i : Fin (d + 1)) : heavyBaseElem k d φ hφ i ∈ φ ∩ baseVars k := by
  rw [← mem_heavyBaseList]
  exact List.getElem_mem _

/-- `heavyBaseElem` is injective on `Fin (d + 1)`. -/
lemma heavyBaseElem_injective {k d : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ) :
    Function.Injective (heavyBaseElem k d φ hφ) := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff (heavyBaseList_nodup k φ)).mp hij)

/-- The dual linear form $\mathfrak{D}^\omega \phi$ created at step $t$ from a heavy form $\phi$
($w_0(\phi) \ge d + 1$): removes `(0, j_i)` and inserts `(t + 1, i + 1)` for each
$i \in \mathrm{Fin}(d + 1)$ with $\omega_i = \mathrm{true}$. -/
def dualForm (k d t : ℕ) (φ : Finset (ℕ × ℕ)) (ω : Fin (d + 1) → Bool) : Finset (ℕ × ℕ) :=
  if hφ : d + 1 ≤ formWeight k φ then
    (φ \ ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true).image
      (heavyBaseElem k d φ hφ))) ∪
    ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true).image fun i ↦ (t + 1, i.1 + 1))
  else φ

/-- Definitional unfolding of `dualForm` when $d + 1 \le w_0(\phi)$. -/
lemma dualForm_def_of_le {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (ω : Fin (d + 1) → Bool) :
    dualForm k d t φ ω =
      (φ \ ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true).image
        (heavyBaseElem k d φ hφ))) ∪
      ((Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true).image fun i ↦ (t + 1, i.1 + 1)) := by
  rw [dualForm, dite_eq_left hφ]

/-- Support containment of `dualForm`: every variable in `dualForm k d t φ ω` belongs to
$\phi \cup I_{t, d}$. -/
lemma dualForm_subset_union {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (ω : Fin (d + 1) → Bool) :
    dualForm k d t φ ω ⊆ φ ∪ stepVars t d := by
  by_cases hφ : d + 1 ≤ formWeight k φ
  · rw [dualForm_def_of_le hφ]
    refine union_subset (sdiff_subset.trans subset_union_left) fun v hv ↦ ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact mem_union_right _ (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)
  · rw [dualForm, dite_eq_right hφ]
    exact subset_union_left

/-- Base-variable membership in `dualForm k d t φ ω` for $v \in V_0$. -/
lemma mem_dualForm_inter_baseVars {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (ω : Fin (d + 1) → Bool) {v : ℕ × ℕ} :
    v ∈ dualForm k d t φ ω ∩ baseVars k ↔
      v ∈ φ ∩ baseVars k ∧
        ∀ i : Fin (d + 1), ω i = true → heavyBaseElem k d φ hφ i ≠ v := by
  simp only [dualForm_def_of_le hφ, mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨⟨hvφ, hnot⟩ | himg, hv0⟩
    · exact ⟨⟨hvφ, hv0⟩, fun i hi heq ↦
        hnot (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, heq⟩)⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp himg
      have h0 := (mem_baseVars.mp hv0).1
      simp at h0
  · rintro ⟨⟨hvφ, hv0⟩, hne⟩
    refine ⟨Or.inl ⟨hvφ, fun himg ↦ ?_⟩, hv0⟩
    obtain ⟨i, hi, heq⟩ := mem_image.mp himg
    exact hne i (mem_filter.mp hi).2 heq

/-- Auxiliary-variable membership in `dualForm k d t φ ω` for `(t + 1, i + 1) ∈ stepVars t d`,
assuming $\phi \cap I_{t, d} = \emptyset$. -/
lemma mem_dualForm_stepVar {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (hdisj : Disjoint φ (stepVars t d)) (ω : Fin (d + 1) → Bool) (i : Fin (d + 1)) :
    (t + 1, i.1 + 1) ∈ dualForm k d t φ ω ↔ ω i = true := by
  rw [dualForm_def_of_le hφ, mem_union, mem_sdiff]
  constructor
  · rintro (⟨hmem, _⟩ | himg)
    · exact absurd (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩) (disjoint_left.mp hdisj hmem)
    · obtain ⟨j, hj, heq⟩ := mem_image.mp himg
      obtain rfl : j = i := Fin.ext (by injection heq with _ h'; omega)
      exact (mem_filter.mp hj).2
  · exact fun hi ↦ Or.inr (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩)

/-- Exact weight formula $w_0(\mathfrak{D}^\omega \phi) = w_0(\phi) - |\omega|_1$ when
$d + 1 \le w_0(\phi)$. -/
theorem formWeight_dualForm {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (ω : Fin (d + 1) → Bool) :
    formWeight k (dualForm k d t φ ω) = formWeight k φ - cubeWeight ω := by
  rw [formWeight_def, formWeight_def, dualForm_def_of_le hφ]
  let S := Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true
  have hdisj_step : Disjoint (S.image fun i ↦ (t + 1, i.1 + 1)) (baseVars k) := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv1
    have h0 := (mem_baseVars.mp hv2).1
    simp at h0
  have hinter :
      ((φ \ S.image (heavyBaseElem k d φ hφ)) ∪ S.image fun i ↦ (t + 1, i.1 + 1)) ∩ baseVars k =
        (φ ∩ baseVars k) \ S.image (heavyBaseElem k d φ hφ) := by
    ext v
    simp only [mem_inter, mem_union, mem_sdiff]
    exact ⟨fun ⟨hv, hv0⟩ ↦ hv.elim (fun h ↦ ⟨⟨h.1, hv0⟩, h.2⟩)
        (fun h ↦ absurd h (disjoint_left.mp hdisj_step.symm hv0)),
      fun ⟨⟨hvφ, hv0⟩, hnot⟩ ↦ ⟨Or.inl ⟨hvφ, hnot⟩, hv0⟩⟩
  have hsub : S.image (heavyBaseElem k d φ hφ) ⊆ φ ∩ baseVars k := fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact heavyBaseElem_mem hφ i
  rw [hinter, card_sdiff_of_subset hsub,
    card_image_of_injective _ (heavyBaseElem_injective hφ), cubeWeight_def]

/-- When $\omega \in \{0, 1\}^{d+1} \setminus \{0\}$ and $d + 1 \le w_0(\phi)$, the dual form
$\mathfrak{D}^\omega \phi$ has strictly smaller weight than $\phi$. -/
lemma formWeight_dualForm_lt {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    {ω : Fin (d + 1) → Bool} (hω : ω ∈ puncturedCube (d + 1)) :
    formWeight k (dualForm k d t φ ω) < formWeight k φ := by
  rw [formWeight_dualForm hφ]
  have hpos : 0 < cubeWeight ω := one_le_cubeWeight_of_mem_puncturedCube hω
  omega

/-- Injectivity of $\omega \mapsto \mathfrak{D}^\omega \phi$ on $\{0, 1\}^{d+1}$ when
$\phi \cap I_{t, d} = \emptyset$ and $d + 1 \le w_0(\phi)$. -/
theorem dualForm_injective {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    (hdisj : Disjoint φ (stepVars t d)) :
    Function.Injective (dualForm k d t φ) := by
  intro ω₁ ω₂ heq
  ext i
  have h1 := mem_dualForm_stepVar hφ hdisj ω₁ i
  have h2 := mem_dualForm_stepVar hφ hdisj ω₂ i
  rw [heq] at h1
  exact Bool.eq_iff_iff.mpr (h1.symm.trans h2)

/-- Punctured-cube injectivity corollary for $\omega \mapsto \mathfrak{D}^\omega \phi$. -/
theorem dualForm_injective_on_puncturedCube {k d t : ℕ} {φ : Finset (ℕ × ℕ)}
    (hφ : d + 1 ≤ formWeight k φ) (hdisj : Disjoint φ (stepVars t d)) :
    Set.InjOn (dualForm k d t φ) (puncturedCube (d + 1)) :=
  fun _ _ _ _ heq ↦ dualForm_injective hφ hdisj heq

/-- Every dual form $\mathfrak{D}^\omega \phi$ with $\omega \ne 0$ is distinct from $\phi$
when $\phi \cap I_{t, d} = \emptyset$ and $d + 1 \le w_0(\phi)$. -/
lemma dualForm_ne_self {k d t : ℕ} {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ)
    {ω : Fin (d + 1) → Bool} (hω : ω ∈ puncturedCube (d + 1)) :
    dualForm k d t φ ω ≠ φ := by
  intro heq
  have hlt := formWeight_dualForm_lt (t := t) hφ hω
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma evalSubForm_dualForm_eq_add_cubeShift {k d t : ℕ} {W : Finset (ℕ × ℕ)}
    {φ : Finset (ℕ × ℕ)} (hφ : d + 1 ≤ formWeight k φ) (hφW : φ ⊆ W)
    (hstepW : stepVars t d ⊆ W) (hdisj : Disjoint φ (stepVars t d))
    {G : Type*} [AddCommGroup G] (y : ↥W → G) (ω : Fin (d + 1) → Bool) :
    let h : Fin (d + 1) → G := fun i ↦
      y ⟨(t + 1, i.1 + 1), hstepW (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)⟩ -
      y ⟨heavyBaseElem k d φ hφ i, hφW (inter_subset_left (heavyBaseElem_mem hφ i))⟩
    evalSubForm W (dualForm k d t φ ω) y = evalSubForm W φ y + cubeShift ω h := by
  intro h
  let S_i : Finset (Fin (d + 1)) := Finset.univ.filter fun i : Fin (d + 1) ↦ ω i = true
  let R : Finset (ℕ × ℕ) := S_i.image (heavyBaseElem k d φ hφ)
  let A : Finset (ℕ × ℕ) := S_i.image fun i ↦ (t + 1, i.1 + 1)
  have hRsub : R ⊆ φ := fun v hv ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact inter_subset_left (heavyBaseElem_mem hφ i)
  have hAdisj : Disjoint (φ \ R) A := by
    rw [disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv2
    exact (disjoint_left.mp hdisj (mem_sdiff.mp hv1).1)
      (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)
  have hdual_sum (x : ↥W → G) (T : Finset (ℕ × ℕ)) (hTW : T ⊆ W) :
      evalSubForm W T x = ∑ v ∈ T, if hv : v ∈ W then x ⟨v, hv⟩ else 0 := by
    rw [evalSubForm_eq_evalLinearForm_extend hTW, evalLinearForm_def]
  have h1 := hdual_sum y (dualForm k d t φ ω)
    ((dualForm_subset_union ω).trans (union_subset hφW hstepW))
  have h2 := hdual_sum y φ hφW
  rw [h1, h2, dualForm_def_of_le hφ]
  change (∑ v ∈ (φ \ R) ∪ A, if hv : v ∈ W then y ⟨v, hv⟩ else 0) =
    (∑ v ∈ φ, if hv : v ∈ W then y ⟨v, hv⟩ else 0) + cubeShift ω h
  rw [sum_union hAdisj]
  have hφ_split :
      (∑ v ∈ φ, if hv : v ∈ W then y ⟨v, hv⟩ else 0) =
        (∑ v ∈ φ \ R, if hv : v ∈ W then y ⟨v, hv⟩ else 0) +
        (∑ v ∈ R, if hv : v ∈ W then y ⟨v, hv⟩ else 0) :=
    (sum_sdiff hRsub).symm
  have hR_eval :
      (∑ v ∈ R, if hv : v ∈ W then y ⟨v, hv⟩ else 0) =
        ∑ i ∈ S_i,
          y ⟨heavyBaseElem k d φ hφ i, hφW (inter_subset_left (heavyBaseElem_mem hφ i))⟩ := by
    change (∑ v ∈ S_i.image (heavyBaseElem k d φ hφ),
        if hv : v ∈ W then y ⟨v, hv⟩ else 0) = _
    rw [sum_image (fun a _ b _ hab ↦ heavyBaseElem_injective hφ hab)]
    exact sum_congr rfl fun i _ ↦
      dite_eq_left (hφW (inter_subset_left (heavyBaseElem_mem hφ i)))
  have hA_eval :
      (∑ v ∈ A, if hv : v ∈ W then y ⟨v, hv⟩ else 0) =
        ∑ i ∈ S_i, y ⟨(t + 1, i.1 + 1), hstepW (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)⟩ := by
    change (∑ v ∈ S_i.image (fun i ↦ (t + 1, i.1 + 1)),
        if hv : v ∈ W then y ⟨v, hv⟩ else 0) = _
    rw [sum_image (fun a _ b _ hab ↦ Fin.ext (by injection hab with _ h'; omega))]
    exact sum_congr rfl fun i _ ↦
      dite_eq_left (hstepW (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩))
  have hcube :
      cubeShift ω h =
        (∑ i ∈ S_i, y ⟨(t + 1, i.1 + 1), hstepW (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)⟩) -
        (∑ i ∈ S_i, y ⟨heavyBaseElem k d φ hφ i,
          hφW (inter_subset_left (heavyBaseElem_mem hφ i))⟩) := by
    rw [cubeShift_def, ← sum_filter, show (univ.filter fun i : Fin (d + 1) ↦ ω i) = S_i from rfl,
      ← sum_sub_distrib]
  rw [hφ_split, hA_eval, hR_eval, hcube]
  abel

/-- **Dual-form averaging identity**: for any form $\phi \subseteq V$ with $w_0(\phi) \ge d + 1$
and variable domain $V$ disjoint from $I_{t, d} = \mathrm{stepVars}\,t\,d$, averaging the punctured
hypercube product of dual forms over $x_{I_{t, d}} \in G^{I_{t, d}}$ recovers
$(\mathcal{D}_{d+1} f)(\phi(x_V))$. -/
theorem dualFun_eq_expect_prod_dualForm {k d t : ℕ} {V φ : Finset (ℕ × ℕ)}
    (hφ : d + 1 ≤ formWeight k φ) (hφV : φ ⊆ V) (hVdisj : Disjoint V (stepVars t d))
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (xV : ↥V → G) :
    dualFun (d + 1) f (evalSubForm V φ xV) =
      𝔼 xI : ↥(stepVars t d) → G,
        ∏ ω ∈ puncturedCube (d + 1),
          f (evalSubForm (V ∪ stepVars t d) (dualForm k d t φ ω)
            (fun v ↦ if hv : v.1 ∈ V then xV ⟨v.1, hv⟩
              else xI ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩)) := by
  let W := V ∪ stepVars t d
  let y : (↥(stepVars t d) → G) → ↥W → G := fun xI v ↦
    if hv : v.1 ∈ V then xV ⟨v.1, hv⟩ else xI ⟨v.1, (mem_union.mp v.2).resolve_left hv⟩
  have hφW : φ ⊆ W := hφV.trans subset_union_left
  have hstepW : stepVars t d ⊆ W := subset_union_right
  have hdisj_φ : Disjoint φ (stepVars t d) := disjoint_of_subset_left hφV hVdisj
  have hy_φ (xI : ↥(stepVars t d) → G) : evalSubForm W φ (y xI) = evalSubForm V φ xV := by
    rw [evalSubForm_eq_evalLinearForm_extend hφW, evalSubForm_eq_evalLinearForm_extend hφV,
      evalLinearForm_def, evalLinearForm_def]
    refine sum_congr rfl fun v hv ↦ ?_
    have hvV : v ∈ V := hφV hv
    have hvW : v ∈ W := hφW hv
    simp [y, hvV, hvW]
  let b : Fin (d + 1) → G := fun i ↦
    xV ⟨heavyBaseElem k d φ hφ i, hφV (inter_subset_left (heavyBaseElem_mem hφ i))⟩
  let e : (↥(stepVars t d) → G) ≃ (Fin (d + 1) → G) :=
    { toFun xI i :=
        xI ⟨(t + 1, i.1 + 1), mem_stepVars.mpr ⟨rfl, by simp, by omega⟩⟩ - b i
      invFun h v :=
        h ⟨v.1.2 - 1, by have := (mem_stepVars.mp v.2); omega⟩ +
        b ⟨v.1.2 - 1, by have := (mem_stepVars.mp v.2); omega⟩
      left_inv xI := by
        ext v
        have hv := mem_stepVars.mp v.2
        have hsub : (t + 1, (v.1.2 - 1) + 1) = v.1 := Prod.ext hv.1.symm (by omega)
        simp only [sub_add_cancel]
        congr 1
        exact Subtype.ext hsub
      right_inv h := by ext i; simp }
  rw [dualFun_apply]
  refine Fintype.expect_equiv e.symm
    (fun h ↦ ∏ ω ∈ puncturedCube (d + 1), f (evalSubForm V φ xV + cubeShift ω h))
    (fun xI ↦ ∏ ω ∈ puncturedCube (d + 1), f (evalSubForm W (dualForm k d t φ ω) (y xI)))
    fun h ↦ prod_congr rfl fun ω _ ↦ ?_
  have heval := evalSubForm_dualForm_eq_add_cubeShift hφ hφW hstepW hdisj_φ (y (e.symm h)) ω
  rw [hy_φ (e.symm h)] at heval
  have hshift_eq : (fun i : Fin (d + 1) ↦
      y (e.symm h) ⟨(t + 1, i.1 + 1), hstepW (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)⟩ -
      y (e.symm h) ⟨heavyBaseElem k d φ hφ i, hφW (inter_subset_left (heavyBaseElem_mem hφ i))⟩) =
      h := by
    ext i
    have hnotV : (t + 1, i.1 + 1) ∉ V := fun hv ↦
      (disjoint_left.mp hVdisj hv) (mem_stepVars.mpr ⟨rfl, by simp, by omega⟩)
    have hmemV : heavyBaseElem k d φ hφ i ∈ V := hφV (inter_subset_left (heavyBaseElem_mem hφ i))
    simp only [y, e, Equiv.coe_fn_symm_mk, dite_eq_right hnotV, dite_eq_left hmemV,
      Nat.add_sub_cancel, b]
    abel
  rw [hshift_eq] at heval
  rw [heval]

end BaseVarsAndCutNorm

end Papers.arxiv_2305_03012
