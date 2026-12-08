module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Nullstellensatz and Unstructured Extended Nullstellensatz Proof Systems

Structured (`ENS`) and unstructured (`UENS`) Extended Nullstellensatz proof systems over
$\mathbb{Z}/p\mathbb{Z}$ and their algebraic soundness:

1. **Companion extension polynomials, disjunctions, and stratified ENS**
   (`companionFactor`, `companionExtPoly`, `IsCompanionFactor`, `disjPoly`, `ExtensionBlock`,
   `AreLevelsStratified`, `AreLevelsStratifiedRec`, `areLevelsStratified_iff`, `extFieldAxioms`,
   `ENSRefutation`, `ENSRefutation.isUnsolvable`).
2. **Unstructured extension polynomials and UENS**
   (`UnstructuredExtPoly`, `UENSRefutation`, `UENSRefutation.isUnsolvable`).

## Main declarations

- `ProofComplexity.companionFactor`, `ProofComplexity.companionExtPoly`,
  `ProofComplexity.IsCompanionFactor`, `ProofComplexity.disjPoly`,
  `ProofComplexity.ExtensionBlock`, `ProofComplexity.AreLevelsStratified`,
  `ProofComplexity.AreLevelsStratifiedRec`, `ProofComplexity.areLevelsStratified_iff`,
  `ProofComplexity.extFieldAxioms`, `ProofComplexity.ENSRefutation`,
  `ProofComplexity.ENSRefutation.isUnsolvable`.
- `ProofComplexity.UnstructuredExtPoly`, `ProofComplexity.UENSRefutation`,
  `ProofComplexity.UENSRefutation.isUnsolvable`.
-/

namespace ProofComplexity

section Helpers

private lemma eval_congr_vars {R : Type*} [CommRing R] {σ : Type*}
    {a₁ a₂ : σ → R} {f : MvPolynomial σ R} (h : ∀ x ∈ f.vars, a₁ x = a₂ x) :
    MvPolynomial.eval a₁ f = MvPolynomial.eval a₂ f :=
  MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ ↦ h x hx) rfl

private lemma totalDegree_X_le_one' {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma totalDegree_prod_of_isDomain {R : Type*} [CommRing R] [IsDomain R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, MvPolynomial.totalDegree_mul_of_isDomain
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs0), ih hs0,
      Finset.sum_insert ha]

private lemma one_sub_div_pow_le_exp_neg {p : ℕ} (hp : 0 < p) (h : ℕ) :
    (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ h ≤ Real.exp (-((h : ℝ) / (p : ℝ))) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hbase : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one, sub_div, div_self hpR.ne']
  have hstep : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
    rw [hbase]; linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  calc (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ^ h ≤ (Real.exp (-(1 / (p : ℝ)))) ^ h :=
        pow_le_pow_left₀ (by positivity) hstep h
    _ = Real.exp ((h : ℝ) * (-(1 / (p : ℝ)))) := (Real.exp_nat_mul _ h).symm
    _ = Real.exp (-((h : ℝ) / (p : ℝ))) := by ring_nf

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma split_assign_card {p h : ℕ} [Fact p.Prime] {τ : Type*} [DecidableEq τ]
    (R_vars : Finset τ) (extVar : Fin h → τ) (hinj : Function.Injective extVar)
    (hsub : Finset.univ.image extVar ⊆ R_vars) (P : (τ → ZMod p) → Prop) [DecidablePred P]
    (hfib : ∀ b₀ : τ → ZMod p,
      ((Finset.univ.filter fun w : Fin h → ZMod p ↦
        P (fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
          (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ r))).card) ≤ (p - 1) ^ h) :
    ((Finset.univ.filter fun b : R_vars → ZMod p ↦
        P (fun r ↦ if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0)).card : ℝ) ≤
      Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
  classical
  set S_u : Finset R_vars := Finset.univ.image fun u : Fin h ↦
    ⟨extVar u, hsub (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
  set S_rest : Finset R_vars := Finset.univ \ S_u
  let emb : Fin h ↪ R_vars :=
    ⟨fun u ↦ ⟨extVar u, hsub (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩,
      fun _ _ heq ↦ hinj (Subtype.mk.inj heq)⟩
  let splitE : (R_vars → ZMod p) ≃ ((Fin h → ZMod p) × (S_rest → ZMod p)) :=
    { toFun := fun b ↦ (fun u ↦ b (emb u), fun x ↦ b x.1)
      invFun := fun ⟨w, rest⟩ x ↦ if hx : x ∈ S_u then w (Classical.choose (Finset.mem_image.mp hx))
        else rest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      left_inv := fun b ↦ by
        ext x; dsimp only; split_ifs with hx
        · exact congrArg b (Classical.choose_spec (Finset.mem_image.mp hx)).2
        · rfl
      right_inv := fun ⟨w, rest⟩ ↦ by
        ext1
        · ext u; dsimp only
          have hx : emb u ∈ S_u := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
          rw [dite_eq_left hx]
          exact congrArg w (emb.injective (Classical.choose_spec (Finset.mem_image.mp hx)).2)
        · ext ⟨x, hx⟩; dsimp only; rw [dite_eq_right (Finset.mem_sdiff.mp hx).2] }
  let extA (b : R_vars → ZMod p) (r : τ) : ZMod p := if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0
  have hcard_eq : (Finset.univ.filter fun b : R_vars → ZMod p ↦ P (extA b)).card =
      (Finset.univ.filter fun pair : (Fin h → ZMod p) × (S_rest → ZMod p) ↦
        P (extA (splitE.symm pair))).card :=
    Finset.card_bij (fun b _ ↦ splitE b) (fun _ hb ↦ by simpa using Finset.mem_filter.mp hb)
      (fun _ _ _ _ h ↦ splitE.injective h)
      (fun pair hp ↦ ⟨splitE.symm pair, by simpa using Finset.mem_filter.mp hp, by simp⟩)
  have hprod_le : (Finset.univ.filter fun pair : (Fin h → ZMod p) × (S_rest → ZMod p) ↦
        P (extA (splitE.symm pair))).card ≤ (p - 1) ^ h * Fintype.card (S_rest → ZMod p) := by
    rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product_right]
    simp_rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hstep : ∀ rest : S_rest → ZMod p, (Finset.univ.filter fun w : Fin h → ZMod p ↦
        P (extA (splitE.symm (w, rest)))).card ≤ (p - 1) ^ h := fun rest ↦ by
      have heq_fn : ∀ w : Fin h → ZMod p, extA (splitE.symm (w, rest)) =
          fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
            (fun hmem ↦ w (Classical.choose hmem))
            (fun _ ↦ extA (splitE.symm (0, rest)) r) := fun w ↦ by
        ext r; by_cases hmem : ∃ u, extVar u = r
        · rw [dite_eq_left hmem]; set u := Classical.choose hmem
          have hu := Classical.choose_spec hmem; rw [← hu]
          have hmem' : extVar u ∈ R_vars := (emb u).2
          dsimp only [extA]; rw [dite_eq_left hmem']
          exact congrFun (congrArg Prod.fst (splitE.apply_symm_apply (w, rest))) u
        · rw [dite_eq_right hmem]; dsimp only [extA]; split_ifs with hr
          · have hnot : (⟨r, hr⟩ : R_vars) ∉ S_u := fun hs ↦ by
              obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hs; exact hmem ⟨u, Subtype.mk.inj heq⟩
            simp [splitE, dite_eq_right hnot]
          · rfl
      have hsub_w : (Finset.univ.filter fun w : Fin h → ZMod p ↦ P (extA (splitE.symm (w, rest)))) =
          (Finset.univ.filter fun w : Fin h → ZMod p ↦
            P (fun r ↦ @dite _ (∃ u, extVar u = r) (Classical.propDecidable _)
              (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ extA (splitE.symm (0, rest)) r))) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [heq_fn w]
      rw [hsub_w]; exact hfib (extA (splitE.symm (0, rest)))
    calc (∑ rest : S_rest → ZMod p, _) ≤ ∑ _ : S_rest → ZMod p, (p - 1) ^ h :=
          Finset.sum_le_sum fun rest _ ↦ hstep rest
      _ = (p - 1) ^ h * Fintype.card (S_rest → ZMod p) := by simp [mul_comm]
  have htotal : Fintype.card (R_vars → ZMod p) = p ^ h * Fintype.card (S_rest → ZMod p) := by
    rw [Fintype.card_congr splitE, Fintype.card_prod, Fintype.card_pi_const, ZMod.card]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hexp := one_sub_div_pow_le_exp_neg hp_pos h
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp_pos) h)] at hexp
  calc ((Finset.univ.filter fun b : R_vars → ZMod p ↦ P (extA b)).card : ℝ)
      ≤ ((p - 1 : ℕ) : ℝ) ^ h * (Fintype.card (S_rest → ZMod p) : ℝ) := by
        exact_mod_cast hcard_eq ▸ hprod_le
    _ ≤ (Real.exp (-((h : ℝ) / (p : ℝ))) * (p : ℝ) ^ h) * _ :=
        mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
    _ = Real.exp (-((h : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
        rw [htotal]; push_cast; ring

end Helpers

@[expose] public section

section CompanionAndENS

/-- The inner linear-form factor $1 - \sum_{j} r_{u, j} g_j$ of a companion extension polynomial. -/
noncomputable def companionFactor {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (u : Fin h) :
    MvPolynomial (σ ⊕ τ) (ZMod p) :=
  1 - ∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j

/-- Definitional expansion of `companionFactor`. -/
theorem companionFactor_def {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (u : Fin h) :
    companionFactor g r u = 1 - ∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j := rfl

/-- The companion extension polynomial $E_{i, \overline{g}} = g_i \prod_{u < h} (1 - \sum_j r_{u,j}
g_j)$ of accuracy `h` over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def companionExtPoly {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m) :
    MvPolynomial (σ ⊕ τ) (ZMod p) :=
  g i * ∏ u : Fin h, companionFactor g r u

/-- Definitional expansion of `companionExtPoly`. -/
theorem companionExtPoly_def {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m) :
    companionExtPoly g r i =
      g i * ∏ u : Fin h, (1 - ∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j) := rfl

/-- Predicate characterizing the $h + 1$ factor polynomials of $E_{i, \overline{g}}$. -/
def IsCompanionFactor {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m)
    (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : Prop :=
  q = g i ∨ ∃ u : Fin h, q = companionFactor g r u

/-- Characterization of membership in `IsCompanionFactor`. -/
theorem isCompanionFactor_iff {p m h : ℕ} {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ} {i : Fin m}
    {q : MvPolynomial (σ ⊕ τ) (ZMod p)} :
    IsCompanionFactor g r i q ↔ q = g i ∨ ∃ u : Fin h, q = companionFactor g r u := Iff.rfl

/-- Low-degree disjunction polynomial $\mathsf{disj}_{\overline{g}} = 1 - \prod_{u < h}
(1 - \sum_j r_{u, j} g_j)$. -/
noncomputable def disjPoly {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    MvPolynomial (σ ⊕ τ) (ZMod p) :=
  1 - ∏ u : Fin h, companionFactor g r u

/-- Definitional expansion of `disjPoly`. -/
theorem disjPoly_def {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    disjPoly g r = 1 - ∏ u : Fin h, companionFactor g r u := rfl

/-- Identity $g_i (1 - \mathsf{disj}_{\overline{g}}) = E_{i, \overline{g}}$. -/
theorem mul_one_sub_disjPoly {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) (i : Fin m) :
    g i * (1 - disjPoly g r) = companionExtPoly g r i := by simp [disjPoly, companionExtPoly]

/-- When all $g_j$ vanish at `v`, $\mathsf{disj}_{\overline{g}}$ evaluates to `0`. -/
theorem eval_disjPoly_of_forall_eq_zero {p m h : ℕ} {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ}
    {v : σ ⊕ τ → ZMod p} (hz : ∀ j : Fin m, MvPolynomial.eval v (g j) = 0) :
    MvPolynomial.eval v (disjPoly g r) = 0 := by
  simp [disjPoly, companionFactor, map_prod, map_sub, map_sum, hz]

/-- Over $\mathbb{F}_p$, if $g_i(v) \ne 0$ and $E_{i, \overline{g}}(v) = 0$, then
$\mathsf{disj}_{\overline{g}}(v) = 1$. -/
theorem eval_disjPoly_of_ne_zero {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ} {i : Fin m}
    {v : σ ⊕ τ → ZMod p} (hgi : MvPolynomial.eval v (g i) ≠ 0)
    (hE : MvPolynomial.eval v (companionExtPoly g r i) = 0) :
    MvPolynomial.eval v (disjPoly g r) = 1 := by
  have hmul : MvPolynomial.eval v (g i) * (1 - MvPolynomial.eval v (disjPoly g r)) = 0 := by
    simpa [map_mul, map_sub] using
      (congrArg (MvPolynomial.eval v) (mul_one_sub_disjPoly g r i)).trans hE
  exact (mul_eq_zero.mp hmul).elim (fun h0 ↦ False.elim (hgi h0)) fun h1 ↦ (sub_eq_zero.mp h1).symm

/-- Total-degree upper bound $\deg(\mathsf{disj}_{\overline{g}}) \le h (1 + \max_j \deg(g_j))$. -/
theorem totalDegree_disjPoly_le {p m h : ℕ} {σ τ : Type*}
    (g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)) (r : Fin h → Fin m → τ) :
    (disjPoly g r).totalDegree ≤ h * (1 + Finset.univ.sup fun j ↦ (g j).totalDegree) := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc (∑ u : Fin h, (companionFactor g r u).totalDegree) ≤
        ∑ _u : Fin h, (1 + Finset.univ.sup fun j ↦ (g j).totalDegree) := by
        refine Finset.sum_le_sum fun u _ ↦
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans ?_
        exact Nat.add_le_add (totalDegree_X_le_one' _)
          (Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j))
    _ = h * (1 + Finset.univ.sup fun j ↦ (g j).totalDegree) := by simp

/-- Exact total degree of $E_{i, \overline{g}}$ when $r_{u, j}$ are pairwise distinct extension
variables fresh for all $g_k$ and $g_i \ne 0$. -/
theorem totalDegree_companionExtPoly_eq {p m h : ℕ} [Fact p.Prime] {σ τ : Type*}
    {g : Fin m → MvPolynomial (σ ⊕ τ) (ZMod p)} {r : Fin h → Fin m → τ}
    (hr_inj : Function.Injective2 r) (hr_fresh : ∀ u j k, Sum.inr (r u j) ∉ (g k).vars)
    {i : Fin m} (hgi : g i ≠ 0) :
    (companionExtPoly g r i).totalDegree =
      (g i).totalDegree + h * (1 + Finset.univ.sup fun j ↦ (g j).totalDegree) := by
  classical
  have hfac_eq : ∀ u : Fin h,
      ((companionFactor g r u).totalDegree = 1 + Finset.univ.sup fun j ↦ (g j).totalDegree) ∧
        companionFactor g r u ≠ 0 := by
    intro u
    have hle : (companionFactor g r u).totalDegree ≤
        1 + Finset.univ.sup fun j ↦ (g j).totalDegree := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one' _)
        (Finset.le_sup (f := fun k ↦ (g k).totalDegree) (Finset.mem_univ j)))
    obtain ⟨j₀, hj₀mem, hj₀max⟩ := (Finset.univ.filter (fun j : Fin m ↦ g j ≠ 0)).exists_mem_eq_sup
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩⟩ (fun j ↦ (g j).totalDegree)
    have hj₀_deg : (g j₀).totalDegree = Finset.univ.sup fun j ↦ (g j).totalDegree := by
      rw [← hj₀max]
      refine le_antisymm
        (Finset.sup_mono (Finset.filter_subset (fun j : Fin m ↦ g j ≠ 0) Finset.univ))
        (Finset.sup_le fun j _ ↦ ?_)
      by_cases hj : g j = 0 <;> [simp [hj]; exact Finset.le_sup
        (f := fun k ↦ (g k).totalDegree) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
    obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := (g j₀).support.exists_mem_eq_sup
      (MvPolynomial.support_nonempty.mpr (Finset.mem_filter.mp hj₀mem).2)
      (fun d ↦ d.sum fun _ e ↦ e)
    set m₁ : (σ ⊕ τ) →₀ ℕ := m₀ + Finsupp.single (Sum.inr (r u j₀)) 1
    have hcoeff_sum : (∑ j : Fin m, MvPolynomial.X (Sum.inr (r u j)) * g j).coeff m₁ =
        (g j₀).coeff m₀ := by
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
      · have hm₁_eq : m₁ = Finsupp.single (Sum.inr (r u j₀)) 1 + m₀ := add_comm _ _
        rw [hm₁_eq, MvPolynomial.coeff_X_mul]
      · intro j _ hne; by_contra hcj
        have hr1 : m₁ (Sum.inr (r u j₀)) = 1 := by
          simp [m₁, MvPolynomial.mem_support_notMem_vars_zero hm₀_supp (hr_fresh u j₀ j₀)]
        have hmem_v : Sum.inr (r u j₀) ∈ (MvPolynomial.X (Sum.inr (r u j)) * g j).vars :=
          (MvPolynomial.mem_vars_iff_mem_support _).mpr
            ⟨m₁, MvPolynomial.mem_support_iff.mpr hcj, by simp [hr1]⟩
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem_v) with hX | hg_v
        · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq, hr_inj.eq_iff] at hX
          exact hne hX.2.symm
        · exact hr_fresh u j₀ j hg_v
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    have hm₁_ne_zero : m₁ ≠ 0 := fun h0 ↦ by
      have h1 : m₁ (Sum.inr (r u j₀)) = 0 := by simp [h0]
      simp [m₁] at h1
    have hfac_m₁ : m₁ ∈ (companionFactor g r u).support := by
      rw [MvPolynomial.mem_support_iff, companionFactor, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_one, ite_eq_right hm₁_ne_zero.symm, zero_sub, hcoeff_sum, neg_ne_zero]
      exact MvPolynomial.mem_support_iff.mp hm₀_supp
    have hm₁_sum : (m₁.sum fun _ e ↦ e) = 1 + (g j₀).totalDegree := by
      have hm₀_eq : m₀.sum (fun _ e ↦ e) = (g j₀).totalDegree := by
        rw [MvPolynomial.totalDegree, ← hm₀_deg]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hm₀_eq,
        Finsupp.sum_single_index rfl, add_comm]
    exact ⟨le_antisymm hle (hj₀_deg ▸ hm₁_sum ▸ MvPolynomial.le_totalDegree hfac_m₁),
      MvPolynomial.support_nonempty.mp ⟨m₁, hfac_m₁⟩⟩
  rw [companionExtPoly_def]
  change (g i * ∏ u : Fin h, companionFactor g r u).totalDegree = _
  rw [MvPolynomial.totalDegree_mul_of_isDomain hgi
      (Finset.prod_ne_zero_iff.mpr fun u _ ↦ (hfac_eq u).2),
    totalDegree_prod_of_isDomain Finset.univ _ (fun u _ ↦ (hfac_eq u).2)]
  simp [(hfac_eq _).1]

/-- A companion block of accuracy `h` over $\mathbb{F}_p$. -/
structure ExtensionBlock (p : ℕ) (σ τ : Type*) (h : ℕ) where
  /-- Arity $m$ of the companion tuple $\overline{g} = (g_1, \dots, g_m)$. -/
  arity : ℕ
  /-- Base polynomials $g_j \in \mathbb{F}_p[\sigma \oplus \tau]$. -/
  g : Fin arity → MvPolynomial (σ ⊕ τ) (ZMod p)
  /-- Distinct extension variables $r_{u, j} \in \tau$. -/
  extVar : Fin h → Fin arity → τ
  /-- Pairwise distinctness of the extension variables $r_{u, j}$. -/
  extVar_injective : Function.Injective2 extVar

/-- The finite set of $m$ companion extension polynomials $E_{i, \overline{g}}$ of `B`. -/
noncomputable def ExtensionBlock.polys {p h : ℕ} {σ τ : Type*}
    (B : ExtensionBlock p σ τ h) : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  Finset.univ.image (companionExtPoly B.g B.extVar)

/-- The finite set of extension variables $\{r_{u, j}\}$ introduced by `B`. -/
noncomputable def ExtensionBlock.usedExtVars {p h : ℕ} {σ τ : Type*}
    (B : ExtensionBlock p σ τ h) : Finset τ :=
  let _ := Classical.decEq τ; Finset.univ.biUnion fun u : Fin h ↦ Finset.univ.image (B.extVar u)

/-- Membership characterization for `ExtensionBlock.usedExtVars`. -/
theorem ExtensionBlock.mem_usedExtVars_iff {p h : ℕ} {σ τ : Type*}
    {B : ExtensionBlock p σ τ h} {r : τ} :
    r ∈ B.usedExtVars ↔ ∃ u j, B.extVar u j = r := by
  classical simp [ExtensionBlock.usedExtVars]

/-- Membership characterization for `ExtensionBlock.polys`. -/
theorem ExtensionBlock.mem_polys_iff {p h : ℕ} {σ τ : Type*}
    {B : ExtensionBlock p σ τ h} {E : MvPolynomial (σ ⊕ τ) (ZMod p)} :
    E ∈ B.polys ↔ ∃ i : Fin B.arity, companionExtPoly B.g B.extVar i = E := by
  classical simp [ExtensionBlock.polys]

/-- Global stratification of a leveled hierarchy of extension blocks. -/
def AreLevelsStratified {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) : Prop :=
  (∀ t₁ (ht₁ : t₁ < levels.length) t₂ (ht₂ : t₂ < levels.length)
    i₁ (hi₁ : i₁ < (levels[t₁]).length) i₂ (hi₂ : i₂ < (levels[t₂]).length),
      (t₁, i₁) ≠ (t₂, i₂) →
        Disjoint ((levels[t₁])[i₁]).usedExtVars ((levels[t₂])[i₂]).usedExtVars) ∧
  (∀ t (ht : t < levels.length) i (hi : i < (levels[t]).length)
      (j : Fin ((levels[t])[i]).arity) (r : τ),
      Sum.inr r ∈ (((levels[t])[i]).g j).vars →
        ∃ s, ∃ hs : s < t, ∃ k, ∃ hk : k < (levels[s]).length, r ∈ ((levels[s])[k]).usedExtVars)

/-- Recursive level-by-level stratification of extension blocks. -/
def AreLevelsStratifiedRec {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) : Prop :=
  ∀ t (ht : t < levels.length) i (hi : i < (levels[t]).length),
    (∀ (j : Fin ((levels[t])[i]).arity) (r : τ),
      Sum.inr r ∈ (((levels[t])[i]).g j).vars →
        ∃ s, ∃ hs : s < t, ∃ k, ∃ hk : k < (levels[s]).length,
          r ∈ ((levels[s])[k]).usedExtVars) ∧
    (∀ s (hs : s < t) k (hk : k < (levels[s]).length),
      Disjoint ((levels[t])[i]).usedExtVars ((levels[s])[k]).usedExtVars) ∧
    (∀ i' (hi' : i' < (levels[t]).length), i ≠ i' →
      Disjoint ((levels[t])[i]).usedExtVars ((levels[t])[i']).usedExtVars)

/-- Equivalence between `AreLevelsStratified` and `AreLevelsStratifiedRec`. -/
theorem areLevelsStratified_iff {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) :
    AreLevelsStratified levels ↔ AreLevelsStratifiedRec levels := by
  refine ⟨fun ⟨hdisj, hvars⟩ t ht i hi ↦ ⟨hvars t ht i hi,
    fun s hs k hk ↦ hdisj t ht s (hs.trans ht) i hi k hk (by intro heq; cases heq; omega),
    fun i' hi' hne ↦ hdisj t ht t ht i hi i' hi' (by intro heq; exact hne (Prod.mk.inj heq).2)⟩,
    fun hrec ↦ ⟨fun t₁ ht₁ t₂ ht₂ i₁ hi₁ i₂ hi₂ hne ↦ ?_, fun t ht i hi ↦ (hrec t ht i hi).1⟩⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact ((hrec t₂ ht₂ i₂ hi₂).2.1 t₁ hlt i₁ hi₁).symm
  · exact (hrec t₁ ht₁ i₁ hi₁).2.2 i₂ hi₂ (fun h ↦ hne (congrArg _ h))
  · exact (hrec t₁ ht₁ i₁ hi₁).2.1 t₂ hgt i₂ hi₂

/-- Sequential stratification of a flattened list of extension blocks. -/
def AreBlocksStratified {p h : ℕ} {σ τ : Type*}
    (blocks : List (ExtensionBlock p σ τ h)) : Prop :=
  (∀ idx₁ (h₁ : idx₁ < blocks.length) idx₂ (h₂ : idx₂ < blocks.length), idx₁ ≠ idx₂ →
    Disjoint (blocks[idx₁]).usedExtVars (blocks[idx₂]).usedExtVars) ∧
  (∀ idx (hidx : idx < blocks.length) (j : Fin (blocks[idx]).arity) (r : τ),
    Sum.inr r ∈ ((blocks[idx]).g j).vars →
      ∃ prev, ∃ hprev : prev < idx, r ∈ (blocks[prev]).usedExtVars)

private lemma exists_var_of_block_eq {p h : ℕ} {σ τ : Type*}
    {B₁ B₂ : ExtensionBlock p σ τ h} (heq : B₁ = B₂) (j : Fin B₁.arity) (r : τ)
    (hr : Sum.inr r ∈ (B₁.g j).vars) :
    ∃ j' : Fin B₂.arity, Sum.inr r ∈ (B₂.g j').vars := by
  subst heq; exact ⟨j, hr⟩

private lemma areBlocksStratified_of_levels {p h : ℕ} {σ τ : Type*}
    {levels : List (List (ExtensionBlock p σ τ h))} (hstrat : AreLevelsStratified levels) :
    AreBlocksStratified levels.flatten := by
  induction levels using List.reverseRecOn with
  | nil => simp [AreBlocksStratified]
  | append_singleton init last ih =>
    have hinit : AreLevelsStratified init := by
      refine ⟨fun t₁ ht₁ t₂ ht₂ i₁ hi₁ i₂ hi₂ hne ↦ ?_, fun t ht i hi j r hr ↦ ?_⟩
      · have ht₁' : t₁ < (init ++ [last]).length := by simp; omega
        have ht₂' : t₂ < (init ++ [last]).length := by simp; omega
        have hi₁' : i₁ < ((init ++ [last])[t₁]).length := by
          simpa [List.getElem_append_left ht₁] using hi₁
        have hi₂' : i₂ < ((init ++ [last])[t₂]).length := by
          simpa [List.getElem_append_left ht₂] using hi₂
        have hd := hstrat.1 t₁ ht₁' t₂ ht₂' i₁ hi₁' i₂ hi₂' hne
        simpa [List.getElem_append_left ht₁, List.getElem_append_left ht₂] using hd
      · have ht' : t < (init ++ [last]).length := by simp; omega
        have hi' : i < ((init ++ [last])[t]).length := by
          simpa [List.getElem_append_left ht] using hi
        have heq_blk : init[t][i] = (init ++ [last])[t][i] := by
          simp [List.getElem_append_left ht]
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq heq_blk j r hr
        obtain ⟨s, hs, k, hk, hmem⟩ := hstrat.2 t ht' i hi' j' r hr'
        exact ⟨s, hs, k, by simpa [List.getElem_append_left (hs.trans ht)] using hk,
          by simpa [List.getElem_append_left (hs.trans ht)] using hmem⟩
    have ihB := ih hinit
    rw [List.flatten_append, List.flatten_singleton]
    have hlast_idx : init.length < (init ++ [last]).length := by simp
    have hlast_eq : (init ++ [last])[init.length] = last := by simp
    refine ⟨fun idx₁ h₁ idx₂ h₂ hne ↦ ?_, fun idx hidx j r hr ↦ ?_⟩
    · rw [List.length_append] at h₁ h₂
      by_cases hb₁ : idx₁ < init.flatten.length <;> by_cases hb₂ : idx₂ < init.flatten.length
      · simpa [List.getElem_append_left hb₁, List.getElem_append_left hb₂] using
          ihB.1 idx₁ hb₁ idx₂ hb₂ hne
      · rw [List.getElem_append_left hb₁, List.getElem_append_right (Nat.le_of_not_lt hb₂)]
        obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp (List.getElem_mem hb₁)
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := List.getElem_of_mem hlvl_mem; rw [← ht₁_eq] at hBlvl
        obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.getElem_of_mem hBlvl
        have hi₂ : idx₂ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 t₁ (by simp; omega) init.length hlast_idx i₁
          (by simpa [List.getElem_append_left ht₁] using hi₁) (idx₂ - init.flatten.length) hi₂
          (by intro heq; have := (Prod.mk.inj heq).1; omega)
        rw [← hi₁_eq]; simpa [List.getElem_append_left ht₁, hlast_eq] using hd
      · rw [List.getElem_append_right (Nat.le_of_not_lt hb₁), List.getElem_append_left hb₂]
        obtain ⟨lvl, hlvl_mem, hBlvl⟩ := List.mem_flatten.mp (List.getElem_mem hb₂)
        obtain ⟨t₂, ht₂, ht₂_eq⟩ := List.getElem_of_mem hlvl_mem; rw [← ht₂_eq] at hBlvl
        obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.getElem_of_mem hBlvl
        have hi₁ : idx₁ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 init.length hlast_idx t₂ (by simp; omega)
          (idx₁ - init.flatten.length) hi₁ i₂
          (by simpa [List.getElem_append_left ht₂] using hi₂)
          (by intro heq; have := (Prod.mk.inj heq).1; omega)
        rw [← hi₂_eq]; simpa [List.getElem_append_left ht₂, hlast_eq] using hd
      · have hi₁ : idx₁ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hi₂ : idx₂ - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have hd := hstrat.1 init.length hlast_idx init.length hlast_idx
          (idx₁ - init.flatten.length) hi₁ (idx₂ - init.flatten.length) hi₂
          (by intro heq; exact hne (by have := (Prod.mk.inj heq).2; omega))
        simpa [List.getElem_append_right (Nat.le_of_not_lt hb₁),
          List.getElem_append_right (Nat.le_of_not_lt hb₂), hlast_eq] using hd
    · rw [List.length_append] at hidx
      by_cases hb : idx < init.flatten.length
      · have heq_blk : (init.flatten ++ last)[idx] = init.flatten[idx] :=
          List.getElem_append_left hb
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq heq_blk j r hr
        obtain ⟨prev, hprev, hmem⟩ := ihB.2 idx hb j' r hr'
        exact ⟨prev, hprev, by simpa [List.getElem_append_left (hprev.trans hb)] using hmem⟩
      · have hi_last : idx - init.flatten.length < ((init ++ [last])[init.length]).length := by
          rw [hlast_eq]; omega
        have heq_blk : (init.flatten ++ last)[idx] =
            (init ++ [last])[init.length][idx - init.flatten.length] := by
          rw [List.getElem_append_right (Nat.le_of_not_lt hb)]
          simp [hlast_eq]
        obtain ⟨j', hr'⟩ := exists_var_of_block_eq heq_blk j r hr
        obtain ⟨s, hs, k, hk, hmem⟩ :=
          hstrat.2 init.length hlast_idx (idx - init.flatten.length) hi_last j' r hr'
        obtain ⟨prev, hprev_lt, hprev_eq⟩ := List.getElem_of_mem (List.mem_flatten.mpr
          ⟨init[s], List.getElem_mem hs,
            List.getElem_mem (by simpa [List.getElem_append_left hs] using hk)⟩)
        refine ⟨prev, lt_of_lt_of_le hprev_lt (Nat.le_of_not_lt hb), ?_⟩
        rw [List.getElem_append_left hprev_lt, hprev_eq]
        simpa [List.getElem_append_left hs] using hmem

/-- The set $\mathcal{R}(\mathcal{E})$ of field axioms $r^p - r$ for `extVars`. -/
noncomputable def extFieldAxioms (p : ℕ) {σ τ : Type*}
    (extVars : Finset τ) : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  extVars.image fun r ↦ fieldAxiom p (Sum.inr r)

/-- Membership characterization for `extFieldAxioms`. -/
theorem mem_extFieldAxioms_iff {p : ℕ} {σ τ : Type*} {extVars : Finset τ}
    {q : MvPolynomial (σ ⊕ τ) (ZMod p)} :
    q ∈ extFieldAxioms (σ := σ) p extVars ↔ ∃ r ∈ extVars, fieldAxiom p (Sum.inr r) = q := by
  classical simp [extFieldAxioms]

/-- All companion extension polynomials across a leveled list of blocks. -/
noncomputable def levelsPolys {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) : Finset (MvPolynomial (σ ⊕ τ) (ZMod p)) :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  (levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅

/-- All extension variables introduced across a leveled list of blocks. -/
noncomputable def levelsExtVars {p h : ℕ} {σ τ : Type*}
    (levels : List (List (ExtensionBlock p σ τ h))) : Finset τ :=
  let _ := Classical.decEq τ
  (levels.flatten.map ExtensionBlock.usedExtVars).foldr (· ∪ ·) ∅

/-- An Extended Nullstellensatz (`ENS`) refutation of `F` over $\mathbb{Z}/p\mathbb{Z}$. -/
structure ENSRefutation (p : ℕ) {σ : Type*} (τ : Type*)
    (F : Finset (MvPolynomial σ (ZMod p))) where
  /-- Accuracy parameter $h \ge 1$. -/
  accuracy : ℕ
  /-- Positivity of accuracy $1 \le h$. -/
  one_le_accuracy : 1 ≤ accuracy
  /-- Stratified levels $\mathcal{E}_1, \dots, \mathcal{E}_\ell$ of companion extension blocks. -/
  levels : List (List (ExtensionBlock p σ τ accuracy))
  /-- Nonempty level hierarchy $\ell \ge 1$. -/
  one_le_levels : 1 ≤ levels.length
  /-- Stratification of extension variables across levels. -/
  stratified : AreLevelsStratified levels
  /-- Underlying Nullstellensatz refutation of $\mathcal{F} \cup \mathcal{E} \cup \mathcal{R}$. -/
  refutation :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪
      levelsPolys levels ∪ extFieldAxioms p (levelsExtVars levels))

/-- Degree of an `ENSRefutation`. -/
noncomputable def ENSRefutation.degree {p : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F) : ℕ :=
  pf.refutation.degree

/-- Number $S = |\mathcal{E}|$ of extension polynomials in an `ENSRefutation`. -/
noncomputable def ENSRefutation.extCard {p : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F) : ℕ :=
  (levelsPolys pf.levels).card

/-- Soundness of ENS: if `F` admits an `ENSRefutation` over $\mathbb{F}_p$, then `F` is unsolvable.
-/
theorem ENSRefutation.isUnsolvable {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : ENSRefutation p τ F) : IsUnsolvable F := by
  classical
  rintro ⟨a, ha⟩
  set blocks := pf.levels.flatten
  have hBstrat : AreBlocksStratified blocks := areBlocksStratified_of_levels pf.stratified
  have hex_b : ∀ (k : ℕ) (hk : k ≤ blocks.length), ∃ b : τ → ZMod p,
      (∀ r : τ, (∀ idx (hidx : idx < k),
        r ∉ (blocks[idx]'(lt_of_lt_of_le hidx hk)).usedExtVars) → b r = 0) ∧
      (∀ idx (hidx : idx < k) (i : Fin (blocks[idx]'(lt_of_lt_of_le hidx hk)).arity),
        MvPolynomial.eval (Sum.elim a b)
          (companionExtPoly (blocks[idx]'(lt_of_lt_of_le hidx hk)).g
            (blocks[idx]'(lt_of_lt_of_le hidx hk)).extVar i) = 0) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ hidx ↦ by omega⟩
    | succ k ih =>
      obtain ⟨b₀, hb₀_zero, hb₀_sat⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < blocks.length := hk
      set B := blocks[k]
      set val_g : Fin B.arity → ZMod p := fun j ↦ MvPolynomial.eval (Sum.elim a b₀) (B.g j)
      let u₀ : Fin pf.accuracy := ⟨0, pf.one_le_accuracy⟩
      let b : τ → ZMod p := fun r ↦
        if hne : ∃ j : Fin B.arity, val_g j ≠ 0 then
          if r = B.extVar u₀ (Classical.choose hne) then (val_g (Classical.choose hne))⁻¹ else b₀ r
        else b₀ r
      have hb_agree_prev : ∀ idx (hidx : idx < k) (r : τ),
          r ∈ (blocks[idx]'(hidx.trans hk_lt)).usedExtVars → b r = b₀ r :=
        fun idx hidx r hr_mem ↦ by
        have hr_not_B : r ∉ B.usedExtVars :=
          Finset.disjoint_right.mp (hBstrat.1 k hk_lt idx (hidx.trans hk_lt) (by omega)) hr_mem
        dsimp only [b]; split_ifs with hne hr_eq
        · exact False.elim (hr_not_B (B.mem_usedExtVars_iff.mpr ⟨u₀, _, hr_eq.symm⟩))
        · rfl
        · rfl
      have hg_agree : ∀ j : Fin B.arity, MvPolynomial.eval (Sum.elim a b) (B.g j) = val_g j :=
        fun j ↦ eval_congr_vars fun z hz ↦ by
          cases z with
          | inl _ => rfl
          | inr r =>
            obtain ⟨prev, hprev, hrmem⟩ := hBstrat.2 k hk_lt j r hz
            exact hb_agree_prev prev hprev r hrmem
      refine ⟨b, fun r hr ↦ ?_, fun idx hidx i ↦ ?_⟩
      · have hrB : r ∉ B.usedExtVars := hr k (Nat.lt_succ_self k)
        have hrb₀ := hb₀_zero r fun idx hidx ↦ hr idx (Nat.lt_succ_of_lt hidx)
        dsimp only [b]; split_ifs with hne hr_eq
        · exact False.elim (hrB (B.mem_usedExtVars_iff.mpr ⟨u₀, _, hr_eq.symm⟩))
        · exact hrb₀
        · exact hrb₀
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | heq_k
        · rw [← hb₀_sat idx hlt i]
          refine eval_congr_vars fun z hz ↦ ?_
          cases z with
          | inl _ => rfl
          | inr r =>
            have hidx_lt : idx < blocks.length := lt_trans hlt hk_lt
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hz) with hg_i | hprod
            · obtain ⟨prev, hp, hm⟩ := hBstrat.2 idx hidx_lt i r hg_i
              exact hb_agree_prev prev (hp.trans hlt) r hm
            · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hprod)
              have hu' : Sum.inr r ∈
                  ((1 : MvPolynomial (σ ⊕ τ) (ZMod p)) - ∑ j : Fin (blocks[idx]'hidx_lt).arity,
                    MvPolynomial.X (Sum.inr ((blocks[idx]'hidx_lt).extVar u j)) *
                      (blocks[idx]'hidx_lt).g j).vars := hu
              rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := 1) hu') with h1 | hsum
              · rw [MvPolynomial.vars_one] at h1; exact False.elim (Finset.notMem_empty _ h1)
              · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hsum)
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with hX | hgj
                · rw [MvPolynomial.vars_X, Finset.mem_singleton, Sum.inr.injEq] at hX
                  exact hb_agree_prev idx hlt r
                    ((blocks[idx]'hidx_lt).mem_usedExtVars_iff.mpr ⟨u, j, hX.symm⟩)
                · obtain ⟨prev, hp, hm⟩ := hBstrat.2 idx hidx_lt j r hgj
                  exact hb_agree_prev prev (hp.trans hlt) r hm
        · subst heq_k
          change MvPolynomial.eval (Sum.elim a b) (companionExtPoly B.g B.extVar i) = 0
          rw [companionExtPoly, map_mul, hg_agree i]
          by_cases hne : ∃ j : Fin B.arity, val_g j ≠ 0
          · set j₀ := Classical.choose hne
            have hfac0 :
                MvPolynomial.eval (Sum.elim a b) (companionFactor B.g B.extVar u₀) = 0 := by
              rw [companionFactor, map_sub, map_one, map_sum, Finset.sum_eq_single j₀]
              · rw [map_mul, MvPolynomial.eval_X, Sum.elim_inr, hg_agree j₀]
                have hbj₀ : b (B.extVar u₀ j₀) = (val_g j₀)⁻¹ := by simp [b, dite_eq_left hne, j₀]
                rw [hbj₀, inv_mul_cancel₀ (Classical.choose_spec hne), sub_self]
              · intro j _ hne_j; rw [map_mul, MvPolynomial.eval_X, Sum.elim_inr, hg_agree j]
                have hne_var : B.extVar u₀ j ≠ B.extVar u₀ j₀ :=
                  fun heq ↦ hne_j (B.extVar_injective.eq_iff.mp heq).2
                have hbj0 : b₀ (B.extVar u₀ j) = 0 := hb₀_zero _ fun prev hprev hmem ↦
                  Finset.disjoint_left.mp (hBstrat.1 idx hk_lt prev (hprev.trans hk_lt) (by omega))
                    (B.mem_usedExtVars_iff.mpr ⟨u₀, j, rfl⟩) hmem
                simp [b, dite_eq_left hne, j₀, hne_var, hbj0]
              · intro h; exact False.elim (h (Finset.mem_univ j₀))
            rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ u₀) hfac0, mul_zero]
          · push Not at hne; rw [hne i, zero_mul]
  obtain ⟨b, _, hb_sat⟩ := hex_b blocks.length le_rfl
  refine pf.refutation.isUnsolvable ⟨Sum.elim a b, fun q hq ↦ ?_⟩
  have hq' : q ∈ F.image (MvPolynomial.rename Sum.inl) ∪ levelsPolys pf.levels ∪
      extFieldAxioms p (levelsExtVars pf.levels) := by convert hq
  rcases Finset.mem_union.mp hq' with hFE | hR
  · rcases Finset.mem_union.mp hFE with hF | hE
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
      rw [← eval_evalRight, evalRight_rename_inl, ha f hf]
    · have hE' : q ∈ (levelsPolys pf.levels) := hE
      rw [levelsPolys] at hE'
      have hE'' : q ∈ ((pf.levels.flatten.map ExtensionBlock.polys).foldr (· ∪ ·) ∅) := by
        convert hE'
      rw [mem_foldr_union_iff] at hE''
      obtain ⟨s, hs, hqs⟩ := hE''; obtain ⟨B, hBmem, rfl⟩ := List.mem_map.mp hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hBmem
      obtain ⟨i, rfl⟩ := (blocks[idx]).mem_polys_iff.mp hqs; exact hb_sat idx hidx i
  · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR; exact eval_fieldAxiom_eq_zero _ _

end CompanionAndENS

section UENS

/-- An unstructured extension polynomial $(g_1 - r_1) \cdots (g_h - r_h)$ of accuracy `h` over
$\mathbb{F}_p$. -/
structure UnstructuredExtPoly (p : ℕ) (σ τ : Type*) (h : ℕ) where
  /-- Polynomials $g_u \in \mathbb{F}_p[\sigma \oplus \tau]$ for $u \in \mathrm{Fin}\, h$. -/
  g : Fin h → MvPolynomial (σ ⊕ τ) (ZMod p)
  /-- Distinct extension variables $r_u \in \tau$ for $u \in \mathrm{Fin}\, h$. -/
  extVar : Fin h → τ
  /-- Pairwise distinctness of $r_1, \dots, r_h$. -/
  extVar_injective : Function.Injective extVar
  /-- Absence of every $r_u$ from every $g_v$. -/
  not_mem_vars : ∀ u v : Fin h, Sum.inr (extVar u) ∉ (g v).vars

/-- The multivariate polynomial $\prod_{u < h} (g_u - r_u)$ represented by `U`. -/
noncomputable def UnstructuredExtPoly.poly {p h : ℕ} {σ τ : Type*}
    (U : UnstructuredExtPoly p σ τ h) : MvPolynomial (σ ⊕ τ) (ZMod p) :=
  ∏ u : Fin h, (U.g u - MvPolynomial.X (Sum.inr (U.extVar u)))

/-- Definitional expansion of `UnstructuredExtPoly.poly`. -/
theorem UnstructuredExtPoly.poly_def {p h : ℕ} {σ τ : Type*}
    (U : UnstructuredExtPoly p σ τ h) :
    U.poly = ∏ u : Fin h, (U.g u - MvPolynomial.X (Sum.inr (U.extVar u))) := rfl

/-- All extension variables occurring in `U.poly`. -/
noncomputable def UnstructuredExtPoly.allExtVars {p h : ℕ} {σ τ : Type*}
    (U : UnstructuredExtPoly p σ τ h) : Finset τ :=
  let _ := Classical.decEq τ; let _ := Classical.decEq σ
  Finset.univ.image U.extVar ∪ Finset.univ.biUnion fun u ↦
    (U.g u).vars.biUnion fun z ↦ Sum.casesOn z (fun _ ↦ ∅) (fun r ↦ {r})

/-- An Unstructured Extended Nullstellensatz (`UENS`) refutation of `F` over $\mathbb{F}_p$. -/
structure UENSRefutation (p : ℕ) {σ : Type*} (τ : Type*)
    (F : Finset (MvPolynomial σ (ZMod p))) where
  /-- Accuracy parameter $h \ge 1$. -/
  accuracy : ℕ
  /-- Positivity of accuracy $1 \le h$. -/
  one_le_accuracy : 1 ≤ accuracy
  /-- Collection of unstructured extension polynomials. -/
  extPolys : List (UnstructuredExtPoly p σ τ accuracy)
  /-- Finite set of extension variables covered by field axioms $\mathcal{R}(\mathcal{E})$. -/
  extVars : Finset τ
  /-- Every extension variable occurring in `extPolys` belongs to `extVars`. -/
  extVars_superset : ∀ U ∈ extPolys, U.allExtVars ⊆ extVars
  /-- Soundness cardinality bound $|\mathcal{E}| < e^{h / p}$. -/
  card_lt_exp :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    ((extPolys.map UnstructuredExtPoly.poly).toFinset.card : ℝ) <
      Real.exp ((accuracy : ℝ) / (p : ℝ))
  /-- Underlying Nullstellensatz refutation of $\mathcal{F} \cup \mathcal{E} \cup \mathcal{R}$. -/
  refutation :
    let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
    NSRefutation (F.image (MvPolynomial.rename Sum.inl) ∪
      (extPolys.map UnstructuredExtPoly.poly).toFinset ∪ extFieldAxioms p extVars)

/-- Degree of a `UENSRefutation`. -/
noncomputable def UENSRefutation.degree {p : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F) : ℕ :=
  pf.refutation.degree

/-- Number $S = |\mathcal{E}|$ of distinct unstructured extension polynomials in `pf`. -/
noncomputable def UENSRefutation.extCard {p : ℕ} {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F) : ℕ :=
  let _ := Classical.decEq (MvPolynomial (σ ⊕ τ) (ZMod p))
  (pf.extPolys.map UnstructuredExtPoly.poly).toFinset.card

/-- Soundness of UENS: if $|\mathcal{E}| < e^{h/p}$ and $\mathcal{F} \cup \mathcal{E} \cup
\mathcal{R}(\mathcal{E})$ has an NS-refutation over $\mathbb{F}_p$, then $\mathcal{F}$ is
unsolvable. -/
theorem UENSRefutation.isUnsolvable {p : ℕ} [Fact p.Prime] {σ τ : Type*}
    {F : Finset (MvPolynomial σ (ZMod p))} (pf : UENSRefutation p τ F) : IsUnsolvable F := by
  classical
  rintro ⟨a, ha⟩
  let E_set := (pf.extPolys.map UnstructuredExtPoly.poly).toFinset
  let R_vars := pf.extVars
  let extA (b : R_vars → ZMod p) (r : τ) : ZMod p := if hr : r ∈ R_vars then b ⟨r, hr⟩ else 0
  have hgood : ∃ b : R_vars → ZMod p, ∀ q ∈ E_set,
      MvPolynomial.eval (Sum.elim a (extA b)) q = 0 := by
    by_contra hnone; push Not at hnone
    let badSet (q : MvPolynomial (σ ⊕ τ) (ZMod p)) : Finset (R_vars → ZMod p) :=
      Finset.univ.filter fun b ↦ MvPolynomial.eval (Sum.elim a (extA b)) q ≠ 0
    have hcov : (Finset.univ : Finset (R_vars → ZMod p)) ⊆ E_set.biUnion badSet := fun b _ ↦ by
      obtain ⟨q, hq, hne⟩ := hnone b
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩⟩
    have hcard_le : (Fintype.card (R_vars → ZMod p) : ℝ) ≤ ∑ q ∈ E_set, ((badSet q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hbad : ∀ q ∈ E_set, ((badSet q).card : ℝ) ≤
        Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) * (Fintype.card (R_vars → ZMod p) : ℝ) := by
      intro q hq
      have hq_mem : q ∈ pf.extPolys.map UnstructuredExtPoly.poly := List.mem_toFinset.mp hq
      obtain ⟨U, hUmem, rfl⟩ := List.mem_map.mp hq_mem
      refine split_assign_card R_vars U.extVar U.extVar_injective
        (fun r hr ↦ pf.extVars_superset U hUmem (Finset.mem_union_left _ hr))
        (fun b ↦ MvPolynomial.eval (Sum.elim a b) U.poly ≠ 0) fun b₀ ↦ ?_
      set c : Fin pf.accuracy → ZMod p := fun u ↦ MvPolynomial.eval (Sum.elim a b₀) (U.g u)
      have hsub_pi : (Finset.univ.filter fun w : Fin pf.accuracy → ZMod p ↦
          MvPolynomial.eval (Sum.elim a fun r ↦ @dite _ (∃ u, U.extVar u = r)
            (Classical.propDecidable _) (fun hm ↦ w (Classical.choose hm))
            (fun _ ↦ b₀ r)) U.poly ≠ 0) ⊆
          Fintype.piFinset (fun u ↦ Finset.univ.erase (c u)) := by
        intro w hw; rw [Finset.mem_filter] at hw
        have hpw := hw.2
        rw [UnstructuredExtPoly.poly, map_prod, Finset.prod_ne_zero_iff] at hpw
        rw [Fintype.mem_piFinset]; intro u; have hu := hpw u (Finset.mem_univ u)
        have hg_eq : MvPolynomial.eval (Sum.elim a fun r ↦ @dite _ (∃ u', U.extVar u' = r)
            (Classical.propDecidable _) (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ r)) (U.g u) =
              c u := eval_congr_vars fun z hz ↦ by
          cases z with
          | inl _ => rfl
          | inr r =>
            have hnot : ¬ ∃ u', U.extVar u' = r := by rintro ⟨u', rfl⟩; exact U.not_mem_vars u' u hz
            simp [hnot]
        have hX_eq : (@dite _ (∃ u', U.extVar u' = U.extVar u) (Classical.propDecidable _)
            (fun hm ↦ w (Classical.choose hm)) (fun _ ↦ b₀ (U.extVar u))) = w u := by
          have hex : ∃ u', U.extVar u' = U.extVar u := ⟨u, rfl⟩
          rw [dite_eq_left hex]; exact congrArg w (U.extVar_injective (Classical.choose_spec hex))
        rw [map_sub, hg_eq, MvPolynomial.eval_X, Sum.elim_inr, hX_eq, sub_ne_zero] at hu
        exact Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ _⟩
      refine (Finset.card_le_card hsub_pi).trans_eq ?_
      rw [Fintype.card_piFinset]
      have herase : ∀ u, (Finset.univ.erase (c u)).card = p - 1 := fun u ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      simp [herase]
    have hpos : (0 : ℝ) < (Fintype.card (R_vars → ZMod p) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_le : (∑ q ∈ E_set, ((badSet q).card : ℝ)) ≤
        (E_set.card : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) *
          (Fintype.card (R_vars → ZMod p) : ℝ) :=
      (Finset.sum_le_sum hbad).trans (by simp [mul_assoc])
    have hlt1 : (E_set.card : ℝ) * Real.exp (-((pf.accuracy : ℝ) / (p : ℝ))) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      convert pf.card_lt_exp
    nlinarith
  obtain ⟨b, hb⟩ := hgood
  refine pf.refutation.isUnsolvable ⟨Sum.elim a (extA b), fun q hq ↦ ?_⟩
  have hq' : q ∈ F.image (MvPolynomial.rename Sum.inl) ∪ E_set ∪ extFieldAxioms p R_vars := by
    convert hq
  rcases Finset.mem_union.mp hq' with hFE | hR
  · rcases Finset.mem_union.mp hFE with hF | hE
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
      rw [← eval_evalRight, evalRight_rename_inl, ha f hf]
    · exact hb q hE
  · obtain ⟨r, _, rfl⟩ := mem_extFieldAxioms_iff.mp hR; exact eval_fieldAxiom_eq_zero _ _

end UENS

end

end ProofComplexity
