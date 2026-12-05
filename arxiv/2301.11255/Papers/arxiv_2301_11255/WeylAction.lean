module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.PolynomialWeyl

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Pairwise Stabilizers, Polynomial Sums, and Weyl Equidistribution in Action

Formalizes Lemma 5.1 (`lem:stabilizers_polynomials`, polynomiality of summands relative to
pairwise sums of stabilizers) and Lemma 5.2 (`lem:Weyl_in_action`, upgrading a sum of
nonnegative `(d - 1)`-periodic functions that is a polynomial modulo `1` on a finite-index
subgroup of `ℤ^d` to `(d - 1)`-periodicity on every coset of a finite-index subgroup) from
Section 5 of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles
in $\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis 2024:13), together with reusable
family-merging and coset-periodicity lemmas under standard Lean axioms.

## Main declarations

- `stabilizerPairwiseInf`, `stabilizers_polynomials_rel`, `stabilizers_polynomials_top`,
  `stabilizers_polynomials_zero`, `finiteIndex_stabilizerPairwiseInf`,
  `stabilizers_polynomials_finiteIndex`, `not_literal_stabilizers_polynomials`.
- `merge_pred_periodic_family`, `merge_pred_periodic_family_zd`, `finiteIndex_sup_inf_left`.
- `IsKPeriodicOnCoset`, `rank_inf_finiteIndex`,
  `exists_sum_nonneg_kPeriodic_of_isKPeriodicOnCoset`,
  `isPiecewiseKPeriodic_of_indicator_isKPeriodicOnCoset`, `weyl_in_action`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`):
- **Section 5**: `\label{lem:stabilizers_polynomials}`,
  `\eqref{eq:poly_induction}`, `\label{lem:Weyl_in_action}`.

## Formalization Notes

In `\label{lem:stabilizers_polynomials}` (`arXiv:2301.11255`, Section 5, line 944), the proof
writes $v = v_1 + v_2 \in (\mathrm{stab}(g_1) + \mathrm{stab}(g_2)) \cap \Gamma_0$ and asserts
$v_2 \in \Gamma_0$ so that $D_{v_2} g$ has degree at most $r - 1$ relative to $\Gamma_0$. When
$\Gamma_0 \ne \Gamma_1$, $v_1 + v_2 \in \Gamma_0$ does not imply $v_2 \in \Gamma_0$, and the
literal degree bound $\max\{m - 1, r\}$ need not hold (`not_literal_stabilizers_polynomials`
exhibits an explicit counterexample on $\mathbb{Z}^2$ with $m = 2$, $r = 1$). Since $D_{v_2} g$
still has degree at most $r$ relative to $\Gamma_0$ for any $v_2 \in \Gamma_1$, induction yields
the general bound $r + m - 1$ (`stabilizers_polynomials_rel`), the literal $\max\{m - 1, r\}$
bound holds whenever $\Gamma_0 = \top$ (`stabilizers_polynomials_top`), and the finite-index
polynomiality conclusion (`stabilizers_polynomials_finiteIndex`) used in Lemma 5.2 holds without
change.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Pairwise sums of stabilizers and polynomial summands (Lemma 5.1) -/

section StabilizersPolynomials

/-- For `gs : Fin m → Γ₁ → α` and `Γ₀ ≤ Γ₁`, the intersection of `Γ₀` with all pairwise sums
`funcStabilizer (gs i) ⊔ funcStabilizer (gs j)` (`i < j`). -/
def stabilizerPairwiseInf {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    (gs : Fin m → Γ₁ → α) (Γ₀ : AddSubgroup Γ₁) : AddSubgroup Γ₁ :=
  (⨅ (i : Fin m) (j : Fin m) (_ : i < j), funcStabilizer (gs i) ⊔ funcStabilizer (gs j)) ⊓ Γ₀

theorem stabilizerPairwiseInf_def {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    (gs : Fin m → Γ₁ → α) (Γ₀ : AddSubgroup Γ₁) :
    stabilizerPairwiseInf gs Γ₀ =
      (⨅ (i : Fin m) (j : Fin m) (_ : i < j),
        funcStabilizer (gs i) ⊔ funcStabilizer (gs j)) ⊓ Γ₀ := by rfl

@[simp, grind =]
theorem mem_stabilizerPairwiseInf_iff {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    {gs : Fin m → Γ₁ → α} {Γ₀ : AddSubgroup Γ₁} {v : Γ₁} :
    v ∈ stabilizerPairwiseInf gs Γ₀ ↔
      (∀ i j : Fin m, i < j → v ∈ funcStabilizer (gs i) ⊔ funcStabilizer (gs j)) ∧ v ∈ Γ₀ := by
  simp [stabilizerPairwiseInf_def, AddSubgroup.mem_iInf]

theorem mem_sup_of_mem_stabilizerPairwiseInf {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    {gs : Fin m → Γ₁ → α} {Γ₀ : AddSubgroup Γ₁} {v : Γ₁}
    (hv : v ∈ stabilizerPairwiseInf gs Γ₀) {i j : Fin m} (hij : i ≠ j) :
    v ∈ funcStabilizer (gs i) ⊔ funcStabilizer (gs j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (mem_stabilizerPairwiseInf_iff.mp hv).1 i j hlt
  · rw [sup_comm]; exact (mem_stabilizerPairwiseInf_iff.mp hv).1 j i hgt

theorem stabilizerPairwiseInf_comp_equiv {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    (σ : Fin m ≃ Fin m) (gs : Fin m → Γ₁ → α) (Γ₀ : AddSubgroup Γ₁) :
    stabilizerPairwiseInf (gs ∘ σ) Γ₀ = stabilizerPairwiseInf gs Γ₀ := by
  ext v
  refine ⟨fun hv ↦ mem_stabilizerPairwiseInf_iff.mpr ⟨fun i j hij ↦ ?_,
      (mem_stabilizerPairwiseInf_iff.mp hv).2⟩,
    fun hv ↦ mem_stabilizerPairwiseInf_iff.mpr ⟨fun i j hij ↦ ?_,
      (mem_stabilizerPairwiseInf_iff.mp hv).2⟩⟩
  · simpa [Function.comp_def] using
      mem_sup_of_mem_stabilizerPairwiseInf hv (σ.symm.injective.ne hij.ne)
  · exact mem_sup_of_mem_stabilizerPairwiseInf hv (σ.injective.ne hij.ne)

private theorem reduce_to_index_zero {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {k deg : ℕ} {gs : Fin (k + 2) → Γ₁ → Γ₂} {g : Γ₁ → Γ₂} {Γ₀ : AddSubgroup Γ₁}
    (hsum : ∑ j : Fin (k + 2), gs j = g)
    (h0 : ∀ gs' : Fin (k + 2) → Γ₁ → Γ₂, ∑ j, gs' j = g →
      IsPolyMapRel (stabilizerPairwiseInf gs' Γ₀) deg (gs' 0)) (i : Fin (k + 2)) :
    IsPolyMapRel (stabilizerPairwiseInf gs Γ₀) deg (gs i) := by
  let σ : Fin (k + 2) ≃ Fin (k + 2) := Equiv.swap 0 i
  have hres := h0 (gs ∘ σ) (by simpa [Function.comp_def] using (Equiv.sum_comp σ gs).trans hsum)
  rwa [stabilizerPairwiseInf_comp_equiv, Function.comp_apply, Equiv.swap_apply_left] at hres

private theorem discreteDeriv_tail_induction_step {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁]
    [AddCommGroup Γ₂] {k : ℕ} {gs : Fin (k + 2) → Γ₁ → Γ₂} {g : Γ₁ → Γ₂}
    {Γ₀ : AddSubgroup Γ₁} (hsum : ∑ i : Fin (k + 2), gs i = g)
    {v : Γ₁} (hv : v ∈ stabilizerPairwiseInf gs Γ₀) :
    ∃ (v₂ : Γ₁) (hs : Fin (k + 1) → Γ₁ → Γ₂), hs 0 = discreteDeriv v (gs 0) ∧
      (∑ j : Fin (k + 1), hs j = discreteDeriv v₂ g) ∧
      stabilizerPairwiseInf gs Γ₀ ≤ stabilizerPairwiseInf hs Γ₀ := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := AddSubgroup.mem_sup.mp
    ((mem_stabilizerPairwiseInf_iff.mp hv).1 0 1 (by simp))
  have hdv0 : discreteDeriv v (gs 0) = discreteDeriv v₂ (gs 0) := funext fun w ↦ by
    rw [← hv_eq, discreteDeriv_add_dir,
      discreteDeriv_eq_zero_iff_mem_funcStabilizer.mpr hv₁, Pi.zero_apply, zero_add]
  have hdv1 : discreteDeriv v₂ (gs 1) = 0 :=
    discreteDeriv_eq_zero_iff_mem_funcStabilizer.mpr hv₂
  let hs : Fin (k + 1) → Γ₁ → Γ₂ :=
    Fin.cons (discreteDeriv v (gs 0)) (fun j : Fin k ↦ discreteDeriv v₂ (gs j.succ.succ))
  refine ⟨v₂, hs, rfl, ?_, fun u hu ↦ mem_stabilizerPairwiseInf_iff.mpr
    ⟨fun a b hab ↦ ?_, (mem_stabilizerPairwiseInf_iff.mp hu).2⟩⟩
  · have hdsum : discreteDeriv v₂ g = ∑ i : Fin (k + 2), discreteDeriv v₂ (gs i) := by
      rw [← hsum, discreteDeriv_sum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, ← hdv0, hdv1,
      zero_add] at hdsum
    simpa [hs, Fin.sum_univ_succ] using hdsum.symm
  · let idx : Fin (k + 1) → Fin (k + 2) := Fin.cons 0 (fun j : Fin k ↦ j.succ.succ)
    have hidx_lt : idx a < idx b := by
      cases a using Fin.cases with
      | zero => cases b using Fin.cases with
        | zero => exact (lt_irrefl _ hab).elim
        | succ b => simp [idx]
      | succ a => cases b using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hab).elim
        | succ b => simpa [idx, Fin.succ_lt_succ_iff] using Fin.succ_lt_succ_iff.mp hab
    have hstab : ∀ c : Fin (k + 1), funcStabilizer (gs (idx c)) ≤ funcStabilizer (hs c) := by
      intro c; cases c using Fin.cases with
      | zero => exact funcStabilizer_le_discreteDeriv v (gs 0)
      | succ c => exact funcStabilizer_le_discreteDeriv v₂ (gs c.succ.succ)
    exact sup_le_sup (hstab a) (hstab b)
      ((mem_stabilizerPairwiseInf_iff.mp hu).1 (idx a) (idx b) hidx_lt)

/-- General subgroup degree bound: if `∑ i : Fin m, gs i = g` and `g` has degree at most `r`
relative to `Γ₀ ≤ Γ₁`, then each `gs i` has degree at most `r + m - 1` relative to
`stabilizerPairwiseInf gs Γ₀`. -/
theorem stabilizers_polynomials_rel {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {m r : ℕ} {gs : Fin m → Γ₁ → Γ₂} {g : Γ₁ → Γ₂} {Γ₀ : AddSubgroup Γ₁}
    (hsum : ∑ i : Fin m, gs i = g) (hg : IsPolyMapRel Γ₀ r g) (i : Fin m) :
    IsPolyMapRel (stabilizerPairwiseInf gs Γ₀) (r + m - 1) (gs i) := by
  induction m generalizing r g with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases m with _ | k
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; have hg0 : gs 0 = g := by simpa using hsum
      rw [show r + 1 - 1 = r by omega, hg0]; exact hg.anti_subgroup inf_le_right
    · refine reduce_to_index_zero hsum (fun gs' hsum' ↦ ?_) i
      rw [show r + (k + 2) - 1 = (r + (k + 1) - 1) + 1 by omega, isPolyMapRel_succ]; intro v hv
      obtain ⟨v₂, hs, hhs0, hhs_sum, hle⟩ := discreteDeriv_tail_induction_step hsum' hv
      exact hhs0 ▸ (ih hhs_sum (hg.discreteDeriv_any v₂) 0).anti_subgroup hle

/-- Sharp global bound (`Γ₀ = ⊤`): if `∑ i : Fin m, gs i = g` and `g` has degree at most `r` on
`Γ₁`, then each `gs i` has degree at most `max (m - 1) r` relative to
`stabilizerPairwiseInf gs ⊤`. -/
theorem stabilizers_polynomials_top {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {m r : ℕ} {gs : Fin m → Γ₁ → Γ₂} {g : Γ₁ → Γ₂}
    (hsum : ∑ i : Fin m, gs i = g) (hg : IsPolyMap r g) (i : Fin m) :
    IsPolyMapRel (stabilizerPairwiseInf gs ⊤) (max (m - 1) r) (gs i) := by
  induction m generalizing r g with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rcases m with _ | k
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0; have hg0 : gs 0 = g := by simpa using hsum
      simpa [hg0] using (isPolyMap_iff.mp hg).anti_subgroup le_top
    · refine reduce_to_index_zero hsum (fun gs' hsum' ↦ ?_) i
      rcases r with _ | r'
      · rw [show max (k + 1 + 1 - 1) 0 = k + 1 by omega, isPolyMapRel_succ]; intro v hv
        obtain ⟨v₂, hs, hhs0, hhs_sum, hle⟩ := discreteDeriv_tail_induction_step hsum' hv
        have hdv₂ : discreteDeriv v₂ g = 0 :=
          isPolyMapRel_zero.mp (isPolyMap_iff.mp hg) v₂ trivial
        have h0poly : IsPolyMap 0 (discreteDeriv v₂ g) :=
          hdv₂ ▸ isPolyMap_iff.mpr (isPolyMapRel_zero_func ⊤ 0)
        simpa [hhs0] using (ih hhs_sum h0poly 0).anti_subgroup hle
      · rw [show max (k + 1 + 1 - 1) (r' + 1) = max k r' + 1 by omega, isPolyMapRel_succ]
        intro v hv
        obtain ⟨v₂, hs, hhs0, hhs_sum, hle⟩ := discreteDeriv_tail_induction_step hsum' hv
        have hdv₂ : IsPolyMap r' (discreteDeriv v₂ g) :=
          isPolyMap_iff.mpr ((isPolyMapRel_succ.mp (isPolyMap_iff.mp hg)) v₂ trivial)
        simpa [hhs0] using (ih hhs_sum hdv₂ 0).anti_subgroup hle

/-- Zero-sum specialization: if `∑ i : Fin m, gs i = 0`, then every `gs i` is a polynomial map of
degree at most `m - 1` relative to `stabilizerPairwiseInf gs ⊤`. -/
theorem stabilizers_polynomials_zero {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {m : ℕ} {gs : Fin m → Γ₁ → Γ₂} (hsum : ∑ i : Fin m, gs i = 0) (i : Fin m) :
    IsPolyMapRel (stabilizerPairwiseInf gs ⊤) (m - 1) (gs i) := by
  simpa using stabilizers_polynomials_top hsum (isPolyMap_iff.mpr (isPolyMapRel_zero_func ⊤ 0)) i

/-- If `Γ₀` and every pairwise sum `funcStabilizer (gs i) ⊔ funcStabilizer (gs j)` (`i < j`)
have finite index in `Γ₁`, then `stabilizerPairwiseInf gs Γ₀` has finite index in `Γ₁`. -/
theorem finiteIndex_stabilizerPairwiseInf {Γ₁ α : Type*} [AddCommGroup Γ₁] {m : ℕ}
    {gs : Fin m → Γ₁ → α} {Γ₀ : AddSubgroup Γ₁} (hΓ₀ : Γ₀.FiniteIndex)
    (hL : ∀ i j : Fin m, i < j → (funcStabilizer (gs i) ⊔ funcStabilizer (gs j)).FiniteIndex) :
    (stabilizerPairwiseInf gs Γ₀).FiniteIndex := by
  rw [stabilizerPairwiseInf_def]
  have _ : Γ₀.FiniteIndex := hΓ₀
  have _ : (⨅ (i : Fin m) (j : Fin m) (_ : i < j),
      funcStabilizer (gs i) ⊔ funcStabilizer (gs j)).FiniteIndex :=
    AddSubgroup.finiteIndex_iInf fun i ↦ AddSubgroup.finiteIndex_iInf fun j ↦ by
      by_cases hij : i < j
      · simpa [hij] using hL i j hij
      · simp only [hij, not_false_eq_true, iInf_neg]; infer_instance
  infer_instance

/-- Finite-index corollary: if `∑ i : Fin m, gs i = g`, `g` is a polynomial map relative to a
finite-index subgroup `Γ₀ ≤ Γ₁`, and `funcStabilizer (gs i) ⊔ funcStabilizer (gs j)` has finite
index for all `i < j`, then `stabilizerPairwiseInf gs Γ₀` has finite index in `Γ₁` and each
`gs i` is a polynomial map relative to `stabilizerPairwiseInf gs Γ₀`. -/
theorem stabilizers_polynomials_finiteIndex {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    {m : ℕ} {gs : Fin m → Γ₁ → Γ₂} {g : Γ₁ → Γ₂} {Γ₀ : AddSubgroup Γ₁}
    (hsum : ∑ i : Fin m, gs i = g) (hg : IsAnyPolyMapRel Γ₀ g) (hΓ₀ : Γ₀.FiniteIndex)
    (hL : ∀ i j : Fin m, i < j → (funcStabilizer (gs i) ⊔ funcStabilizer (gs j)).FiniteIndex) :
    (stabilizerPairwiseInf gs Γ₀).FiniteIndex ∧
      ∀ i : Fin m, IsAnyPolyMapRel (stabilizerPairwiseInf gs Γ₀) (gs i) := by
  obtain ⟨r, hgr⟩ := isAnyPolyMapRel_iff.mp hg
  exact ⟨finiteIndex_stabilizerPairwiseInf hΓ₀ hL,
    fun i ↦ isAnyPolyMapRel_iff.mpr ⟨r + m - 1, stabilizers_polynomials_rel hsum hgr i⟩⟩

/-- Counterexample showing that for a proper subgroup `Γ₀ ≤ Γ₁`, the degree bound
`max (m - 1) r` need not hold: on `Γ₁ = Fin 2 → ℤ` and `Γ₂ = ℤ` with `Γ₀ = {v | v 0 = 0}`,
`m = 2`, `r = 1`, `g₁ v = (v 1) ^ 2`, `g₂ v = -(v 0 - v 1) ^ 2`, and `g = g₁ + g₂`, `g` has
degree at most `1` relative to `Γ₀` and `funcStabilizer g₁ ⊔ funcStabilizer g₂ = ⊤`, yet `g₁`
does not have degree at most `max (2 - 1) 1 = 1` relative to
`stabilizerPairwiseInf ![g₁, g₂] Γ₀ = Γ₀`. -/
theorem not_literal_stabilizers_polynomials :
    let Γ₀ : AddSubgroup (Fin 2 → ℤ) :=
      { carrier := {v : Fin 2 → ℤ | v 0 = 0}, zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
        neg_mem' := fun {a} ha ↦ by change -a 0 = 0; rw [ha, neg_zero] }
    let g₁ : (Fin 2 → ℤ) → ℤ := fun v ↦ (v 1) ^ 2
    let g₂ : (Fin 2 → ℤ) → ℤ := fun v ↦ -(v 0 - v 1) ^ 2
    let g : (Fin 2 → ℤ) → ℤ := g₁ + g₂
    (∑ i : Fin 2, ![g₁, g₂] i = g) ∧ IsPolyMapRel Γ₀ 1 g ∧
    (funcStabilizer g₁ ⊔ funcStabilizer g₂ = ⊤) ∧ stabilizerPairwiseInf ![g₁, g₂] Γ₀ = Γ₀ ∧
    ¬ IsPolyMapRel (stabilizerPairwiseInf ![g₁, g₂] Γ₀) (max (2 - 1) 1) g₁ := by
  intro Γ₀ g₁ g₂ g
  have hsup : funcStabilizer g₁ ⊔ funcStabilizer g₂ = ⊤ := by
    rw [eq_top_iff]; intro w _
    refine AddSubgroup.mem_sup.mpr ⟨![w 0 - w 1, 0], ?_, ![w 1, w 1], ?_, ?_⟩
    · rw [mem_funcStabilizer_iff]; intro x; dsimp only [g₁]; rw [Pi.add_apply]; simp
    · rw [mem_funcStabilizer_iff]; intro x; dsimp only [g₂]
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · ext i; fin_cases i <;> simp
  have hinf : stabilizerPairwiseInf ![g₁, g₂] Γ₀ = Γ₀ := by
    ext v; rw [mem_stabilizerPairwiseInf_iff]
    refine ⟨And.right, fun hv ↦ ⟨fun i j hij ↦ ?_, hv⟩⟩; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨by simp [Fin.sum_univ_two, g], ?_, hsup, hinf, ?_⟩
  · rw [isPolyMapRel_succ]; intro u hu; rw [isPolyMapRel_zero]; intro v hv
    have hu0 : u 0 = 0 := hu; have hv0 : v 0 = 0 := hv; ext w
    simp only [discreteDeriv_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
      g, g₁, g₂, hu0, hv0]; ring
  · rw [hinf, show max (2 - 1) 1 = 1 by omega]; intro hpoly
    have he₁ : (![0, 1] : Fin 2 → ℤ) ∈ Γ₀ := rfl
    have hzero := congrFun (isPolyMapRel_zero.mp
      ((isPolyMapRel_succ.mp hpoly) ![0, 1] he₁) ![0, 1] he₁) 0
    simp [discreteDeriv_apply, g₁] at hzero

end StabilizersPolynomials

/-! ### 2. Merging families of `(d - 1)`-periodic functions and finite-index lattice lemmas -/

section MergePeriodicFamily

private theorem funcStabilizer_inf_le_add {Γ M : Type*} [AddCommGroup Γ] [AddCommMonoid M]
    (f₁ f₂ : Γ → M) : funcStabilizer f₁ ⊓ funcStabilizer f₂ ≤ funcStabilizer (f₁ + f₂) :=
  fun _ ⟨hv₁, hv₂⟩ ↦ mem_funcStabilizer_iff.mpr fun x ↦ by
    rw [Pi.add_apply, Pi.add_apply, mem_funcStabilizer_iff.mp hv₁ x,
      mem_funcStabilizer_iff.mp hv₂ x]

/-- **Rank-`(d - 1)` family merging lemma**: in any finitely generated abelian group `Γ` of
`ℤ`-rank `d`, any finite family `f : Fin m → Γ → M` of `(d - 1)`-periodic functions can be
partitioned and summed into a family `h : Fin m' → Γ → M` of `(d - 1)`-periodic functions whose
stabilizers satisfy `(funcStabilizer (h i) ⊔ funcStabilizer (h j)).FiniteIndex` for `i ≠ j`. -/
theorem merge_pred_periodic_family {Γ M : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]
    [AddCommMonoid M] {d m : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal))
    (f : Fin m → Γ → M) (hf : ∀ i : Fin m, IsKPeriodicFunc (d - 1) (f i)) :
    ∃ (m' : ℕ) (h : Fin m' → Γ → M) (P : Fin m' → Finset (Fin m)),
      (∀ j : Fin m', (P j).Nonempty) ∧
      Pairwise (fun j₁ j₂ : Fin m' ↦ Disjoint (P j₁) (P j₂)) ∧
      Finset.univ.biUnion P = Finset.univ ∧ (∀ j : Fin m', h j = ∑ i ∈ P j, f i) ∧
      (∀ j : Fin m', IsKPeriodicFunc (d - 1) (h j)) ∧
      (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
        (funcStabilizer (h j₁) ⊔ funcStabilizer (h j₂)).FiniteIndex) := by
  classical
  suffices haux : ∀ (k : ℕ) (P : Fin k → Finset (Fin m)), (∀ j : Fin k, (P j).Nonempty) →
      Pairwise (fun j₁ j₂ : Fin k ↦ Disjoint (P j₁) (P j₂)) →
      Finset.univ.biUnion P = Finset.univ →
      (∀ j : Fin k, IsKPeriodicFunc (d - 1) (∑ i ∈ P j, f i)) →
      ∃ (m' : ℕ) (h : Fin m' → Γ → M) (P' : Fin m' → Finset (Fin m)),
        (∀ j : Fin m', (P' j).Nonempty) ∧
        Pairwise (fun j₁ j₂ : Fin m' ↦ Disjoint (P' j₁) (P' j₂)) ∧
        Finset.univ.biUnion P' = Finset.univ ∧ (∀ j : Fin m', h j = ∑ i ∈ P' j, f i) ∧
        (∀ j : Fin m', IsKPeriodicFunc (d - 1) (h j)) ∧
        (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
          (funcStabilizer (h j₁) ⊔ funcStabilizer (h j₂)).FiniteIndex) from
    haux m (fun i ↦ {i}) (fun i ↦ Finset.singleton_nonempty i)
      (fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij) (by ext x; simp)
      (fun i ↦ by simpa using hf i)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hne hdisj hbi hper
    let g : Fin k → Γ → M := fun j ↦ ∑ i ∈ P j, f i
    by_cases hfin : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        (funcStabilizer (g j₁) ⊔ funcStabilizer (g j₂)).FiniteIndex
    · exact ⟨k, g, P, hne, hdisj, hbi, fun _ ↦ rfl, hper, hfin⟩
    · push Not at hfin; obtain ⟨j₁, j₂, hjne, hnot⟩ := hfin
      rcases k with _ | _ | k₀
      · exact Fin.elim0 j₁
      · exact (hjne (Fin.ext (by omega))).elim
      · let e₁ : Fin (k₀ + 2) ≃ Fin (k₀ + 2) := Equiv.swap 0 j₁
        have hj₂_ne0 : e₁.symm j₂ ≠ 0 := fun h0 ↦
          hjne ((by simpa [e₁] using congrArg e₁ h0 : j₂ = j₁).symm)
        let e₂ : Fin (k₀ + 2) ≃ Fin (k₀ + 2) := Equiv.swap 1 (e₁.symm j₂)
        let e : Fin (k₀ + 2) ≃ Fin (k₀ + 2) := e₂.trans e₁
        have he₂0 : e₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hj₂_ne0.symm
        have he0 : e 0 = j₁ := by simp [e, he₂0, e₁]
        have he1 : e 1 = j₂ := by simp [e, e₂]
        let Q : Fin (k₀ + 2) → Finset (Fin m) := P ∘ e
        have hQ_disj : Pairwise (fun a b : Fin (k₀ + 2) ↦ Disjoint (Q a) (Q b)) :=
          fun a b hab ↦ hdisj (e.injective.ne hab)
        let Q' : Fin (k₀ + 1) → Finset (Fin m) :=
          Fin.cons (Q 0 ∪ Q 1) (fun t : Fin k₀ ↦ Q t.succ.succ)
        refine ih (k₀ + 1) (by omega) Q' ?_ ?_ ?_ ?_
        · intro t; cases t using Fin.cases with
          | zero => exact (hne (e 0)).mono Finset.subset_union_left
          | succ t => exact hne (e t.succ.succ)
        · intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => exact (hab rfl).elim
            | succ b =>
              exact Finset.disjoint_union_left.mpr ⟨hQ_disj (Fin.succ_ne_zero _).symm,
                hQ_disj (by intro h; simp [Fin.ext_iff] at h)⟩
          | succ a =>
            cases b using Fin.cases with
            | zero =>
              exact Finset.disjoint_union_right.mpr ⟨hQ_disj (Fin.succ_ne_zero _),
                hQ_disj (by intro h; simp [Fin.ext_iff] at h)⟩
            | succ b => exact hQ_disj (by simpa [Fin.succ_inj] using hab)
        · rw [Finset.eq_univ_iff_forall]; intro x
          obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hbi.symm ▸ Finset.mem_univ x)
          have hxe : x ∈ Q (e.symm j) := by simpa [Q] using hxj
          refine Finset.mem_biUnion.mpr ?_
          cases s : e.symm j using Fin.cases with
          | zero => exact ⟨0, Finset.mem_univ _, Finset.mem_union_left _ (by rwa [← s])⟩
          | succ t =>
            cases t using Fin.cases with
            | zero =>
              have h1 : (Fin.succ 0 : Fin (k₀ + 2)) = 1 := Fin.succ_zero_eq_one
              exact ⟨0, Finset.mem_univ _, Finset.mem_union_right _ (by rwa [← h1, ← s])⟩
            | succ t' => exact ⟨t'.succ, Finset.mem_univ _, by simpa [Q', ← s] using hxe⟩
        · intro t; cases t using Fin.cases with
          | zero =>
            change IsKPeriodicFunc (d - 1) (∑ i ∈ Q 0 ∪ Q 1, f i)
            rw [Finset.sum_union (hQ_disj (by simp)),
              show (∑ i ∈ Q 0, f i) = g j₁ by simp [Q, g, he0],
              show (∑ i ∈ Q 1, f i) = g j₂ by simp [Q, g, he1]]
            have hrank_inf := (rank_inf_ge_pred_or_sup_finiteIndex_of_fg hΓ
              (isKPeriodicFunc_iff.mp (hper j₁)) (isKPeriodicFunc_iff.mp (hper j₂))).resolve_right
              hnot
            exact isKPeriodicFunc_iff.mpr <| hrank_inf.trans <| Submodule.rank_mono
              (show (funcStabilizer (g j₁) ⊓ funcStabilizer (g j₂)).toIntSubmodule ≤
                (funcStabilizer (g j₁ + g j₂)).toIntSubmodule from
                funcStabilizer_inf_le_add (g j₁) (g j₂))
          | succ t => simpa [Q', Q] using hper (e t.succ.succ)

/-- Specialization of `merge_pred_periodic_family` to `Γ = Fin d → ℤ`. -/
theorem merge_pred_periodic_family_zd {M : Type*} [AddCommMonoid M] {d m : ℕ}
    (f : Fin m → (Fin d → ℤ) → M) (hf : ∀ i : Fin m, IsKPeriodicFunc (d - 1) (f i)) :
    ∃ (m' : ℕ) (h : Fin m' → (Fin d → ℤ) → M) (P : Fin m' → Finset (Fin m)),
      (∀ j : Fin m', (P j).Nonempty) ∧
      Pairwise (fun j₁ j₂ : Fin m' ↦ Disjoint (P j₁) (P j₂)) ∧
      Finset.univ.biUnion P = Finset.univ ∧ (∀ j : Fin m', h j = ∑ i ∈ P j, f i) ∧
      (∀ j : Fin m', IsKPeriodicFunc (d - 1) (h j)) ∧
      (∀ j₁ j₂ : Fin m', j₁ ≠ j₂ →
        (funcStabilizer (h j₁) ⊔ funcStabilizer (h j₂)).FiniteIndex) :=
  merge_pred_periodic_family (rank_int_pi_fin d) f hf

/-- If `H₁ ⊔ H₂` and `K` have finite index in `Γ`, so does `(H₁ ⊓ K) ⊔ H₂`. -/
theorem finiteIndex_sup_inf_left {Γ : Type*} [AddCommGroup Γ] {H₁ H₂ K : AddSubgroup Γ}
    (hH : (H₁ ⊔ H₂).FiniteIndex) (hK : K.FiniteIndex) :
    ((H₁ ⊓ K) ⊔ H₂).FiniteIndex := by
  classical
  have _ : Finite (Γ ⧸ (H₁ ⊔ H₂)) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hH
  have _ : Finite (Γ ⧸ K) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hK
  let N : AddSubgroup Γ := (H₁ ⊓ K) ⊔ H₂
  let R : Set (Γ ⧸ K) := Set.range (fun h : H₁ ↦ (h.1 : Γ ⧸ K))
  let s₁ : R → H₁ := fun r ↦ Classical.choose r.2
  have hs₁ : ∀ r : R, ((s₁ r).1 : Γ ⧸ K) = r.1 := fun r ↦ Classical.choose_spec r.2
  let Φ : R × (Γ ⧸ (H₁ ⊔ H₂)) → Γ ⧸ N :=
    fun p ↦ QuotientAddGroup.mk ((s₁ p.1).1 + Quotient.out p.2)
  refine AddSubgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective Φ fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let q₂ : Γ ⧸ (H₁ ⊔ H₂) := QuotientAddGroup.mk x
  obtain ⟨h₁, hh₁, h₂, hh₂, hh_eq⟩ := AddSubgroup.mem_sup.mp
    (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq q₂).symm)
  let r : R := ⟨(h₁ : Γ ⧸ K), ⟨⟨h₁, hh₁⟩, rfl⟩⟩
  have hr : h₁ - (s₁ r).1 ∈ H₁ ⊓ K :=
    ⟨H₁.sub_mem hh₁ (s₁ r).2, QuotientAddGroup.eq_iff_sub_mem.mp (hs₁ r).symm⟩
  refine ⟨(r, q₂), QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  rw [show ((s₁ r).1 + Quotient.out q₂) - x = -((h₁ - (s₁ r).1) + h₂) by
    calc ((s₁ r).1 + Quotient.out q₂) - x = (s₁ r).1 - (x - Quotient.out q₂) := by abel
      _ = (s₁ r).1 - (h₁ + h₂) := by rw [← hh_eq]
      _ = -((h₁ - (s₁ r).1) + h₂) := by abel]
  exact N.neg_mem (AddSubgroup.mem_sup.mpr ⟨h₁ - (s₁ r).1, hr, h₂, hh₂, rfl⟩)

end MergePeriodicFamily

/-! ### 3. Coset `k`-periodicity and Weyl equidistribution in action (Lemma 5.2) -/

section WeylInAction

/-- A function `g : G → α` is **`k`-periodic on the coset `u + Γ`** if there exists a subgroup
`L ≤ Γ` of `ℤ`-rank at least `k` stabilizing `g` at every point of `u + Γ`. -/
def IsKPeriodicOnCoset (k : ℕ) {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (u : G)
    {α : Type*} (g : G → α) : Prop :=
  ∃ L : AddSubgroup G, L ≤ Γ ∧ (k : Cardinal) ≤ Module.rank ℤ L ∧
    ∀ w : G, w - u ∈ Γ → ∀ l ∈ L, g (w + l) = g w

theorem isKPeriodicOnCoset_def (k : ℕ) {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) (u : G)
    {α : Type*} (g : G → α) :
    IsKPeriodicOnCoset k Γ u g = ∃ L : AddSubgroup G, L ≤ Γ ∧ (k : Cardinal) ≤ Module.rank ℤ L ∧
      ∀ w : G, w - u ∈ Γ → ∀ l ∈ L, g (w + l) = g w := by rfl

@[simp, grind =]
theorem isKPeriodicOnCoset_iff {k : ℕ} {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G} {u : G}
    {α : Type*} {g : G → α} :
    IsKPeriodicOnCoset k Γ u g ↔ ∃ L : AddSubgroup G, L ≤ Γ ∧ (k : Cardinal) ≤ Module.rank ℤ L ∧
      ∀ w : G, w - u ∈ Γ → ∀ l ∈ L, g (w + l) = g w := by rfl

/-- Intersecting `H ≤ G` with a finite-index subgroup `Γ ≤ G` preserves `ℤ`-rank. -/
theorem rank_inf_finiteIndex {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {Γ : AddSubgroup G} (hΓ : Γ.FiniteIndex) :
    Module.rank ℤ (H ⊓ Γ : AddSubgroup G) = Module.rank ℤ H := by
  have _ : Γ.FiniteIndex := hΓ
  let N : Submodule ℤ H := (Γ.addSubgroupOf H).toIntSubmodule
  let eQ : (H ⧸ N) ≃+ (H ⧸ Γ.addSubgroupOf H) :=
    QuotientAddGroup.congr N.toAddSubgroup (Γ.addSubgroupOf H) (AddEquiv.refl H) (by simp [N])
  have _ : Finite (H ⧸ N) := eQ.toEquiv.finite_iff.mpr inferInstance
  have hrank0 : Module.rank ℤ (H ⧸ N) = 0 :=
    Module.rank_eq_zero_iff_isTorsion.mpr
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  let eN : N ≃ₗ[ℤ] (H ⊓ Γ : AddSubgroup G).toIntSubmodule :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsum := Submodule.rank_quotient_add_rank N
  rwa [hrank0, zero_add, eN.rank_eq] at hsum

/-- If `Γ` has finite index in `G`, `g : G → ℝ` is nonnegative, and `g` is `k`-periodic on every
coset of `Γ`, then `g` decomposes as a finite sum of nonnegative `k`-periodic functions on `G`. -/
theorem exists_sum_nonneg_kPeriodic_of_isKPeriodicOnCoset {k : ℕ} {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} {g : G → ℝ} (hΓ : Γ.FiniteIndex) (hnonneg : ∀ x : G, 0 ≤ g x)
    (hcoset : ∀ u : G, IsKPeriodicOnCoset k Γ u g) :
    ∃ (m : ℕ) (gs : Fin m → G → ℝ),
      (∀ i x, 0 ≤ gs i x) ∧ (∀ i, IsKPeriodicFunc k (gs i)) ∧ g = ∑ i, gs i := by
  classical
  have _ : Finite (G ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ
  let _ : Fintype (G ⧸ Γ) := Fintype.ofFinite (G ⧸ Γ)
  let e : Fin (Fintype.card (G ⧸ Γ)) ≃ G ⧸ Γ := (Fintype.equivFin (G ⧸ Γ)).symm
  let gs : Fin (Fintype.card (G ⧸ Γ)) → G → ℝ :=
    fun i x ↦ if QuotientAddGroup.mk x = e i then g x else 0
  refine ⟨Fintype.card (G ⧸ Γ), gs, fun i x ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [gs]; split_ifs; exacts [hnonneg x, le_rfl]
  · let u : G := Quotient.out (e i)
    obtain ⟨L, hLΓ, hrank, hper⟩ := isKPeriodicOnCoset_iff.mp (hcoset u)
    refine isKPeriodicFunc_iff_exists_subgroup.mpr ⟨L, hrank,
      isSubgroupPeriodic_iff_forall.mpr fun x l hl ↦ ?_⟩
    have hmk : (QuotientAddGroup.mk (x + l) : G ⧸ Γ) = QuotientAddGroup.mk x :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hLΓ hl)
    dsimp only [gs]; rw [hmk]; split_ifs with hx
    · exact hper x
        (QuotientAddGroup.eq_iff_sub_mem.mp (hx.trans (Quotient.out_eq (e i)).symm)) l hl
    · rfl
  · ext x; rw [Finset.sum_apply, Finset.sum_eq_single (e.symm (QuotientAddGroup.mk x))]
    · simp [gs]
    · intro i _ hne
      have hmk : QuotientAddGroup.mk x ≠ e i := fun h ↦ hne (e.symm_apply_eq.mpr h).symm
      simp [gs, hmk]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- If `Γ` has finite index in `G` and `1_A : G → ℝ` is `k`-periodic on every coset of `Γ`, then
`A` is piecewise `k`-periodic. -/
theorem isPiecewiseKPeriodic_of_indicator_isKPeriodicOnCoset {k : ℕ} {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} {A : Set G} (hΓ : Γ.FiniteIndex)
    (hcoset : ∀ u : G, IsKPeriodicOnCoset k Γ u (Set.indicator A (1 : G → ℝ))) :
    IsPiecewiseKPeriodic k A := by
  classical
  have _ : Finite (G ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΓ
  let _ : Fintype (G ⧸ Γ) := Fintype.ofFinite (G ⧸ Γ)
  let e : Fin (Fintype.card (G ⧸ Γ)) ≃ G ⧸ Γ := (Fintype.equivFin (G ⧸ Γ)).symm
  let B : Fin (Fintype.card (G ⧸ Γ)) → Set G :=
    fun i ↦ {x : G | x ∈ A ∧ QuotientAddGroup.mk x = e i}
  refine isPiecewiseKPeriodic_iff.mpr
    ⟨Fintype.card (G ⧸ Γ), B, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hij (e.injective (hxi.2.symm.trans hxj.2)), ?_, fun i ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, B]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hxA ↦ ⟨e.symm (QuotientAddGroup.mk x), hxA, by simp⟩⟩
  · let u : G := Quotient.out (e i)
    obtain ⟨L, hLΓ, hrank, hper⟩ := isKPeriodicOnCoset_iff.mp (hcoset u)
    refine isKPeriodicSet_iff.mpr ⟨L, hrank, add_coe_eq_self_iff.mpr fun c l hl ↦ ?_⟩
    have hmk : (QuotientAddGroup.mk (c + l) : G ⧸ Γ) = QuotientAddGroup.mk c :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hLΓ hl)
    change (c + l ∈ A ∧ QuotientAddGroup.mk (c + l) = e i) ↔ (c ∈ A ∧ QuotientAddGroup.mk c = e i)
    rw [hmk]; by_cases hc : QuotientAddGroup.mk c = e i
    · have hind := hper c
        (QuotientAddGroup.eq_iff_sub_mem.mp (hc.trans (Quotient.out_eq (e i)).symm)) l hl
      refine ⟨fun ⟨hclA, _⟩ ↦ ⟨?_, hc⟩, fun ⟨hcA, _⟩ ↦ ⟨?_, hc⟩⟩ <;> by_contra hnot
      · rw [Set.indicator_of_mem hclA, Pi.one_apply, Set.indicator_of_notMem hnot] at hind
        norm_num at hind
      · rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hcA, Pi.one_apply] at hind
        norm_num at hind
    · simp [hc]

private theorem eq_of_unitAddCircle_eq_of_Ico {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (heq : (a : UnitAddCircle) = (b : UnitAddCircle)) : a = b := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp heq)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk0 : k = 0 := by
    have hlo : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
    have hhi : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  subst hk0; simp at hk; linarith

private theorem isPeriodicOnCoset_real_of_mod_one {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {u : Fin d → ℤ} {f : (Fin d → ℤ) → ℝ} (hf : ∀ w, w - u ∈ Γ → 0 ≤ f w ∧ f w < 1)
    (hper : IsPeriodicOnCoset Γ u (fun w ↦ (f w : UnitAddCircle))) :
    IsPeriodicOnCoset Γ u f := by
  obtain ⟨L, hLΓ, hLfin, hLper⟩ := isPeriodicOnCoset_iff.mp hper
  refine isPeriodicOnCoset_iff.mpr ⟨L, hLΓ, hLfin, fun w hw l hl ↦ ?_⟩
  have hwl : (w + l) - u ∈ Γ := by
    rw [show (w + l) - u = (w - u) + l by abel]; exact Γ.add_mem hw (hLΓ hl)
  exact eq_of_unitAddCircle_eq_of_Ico (hf (w + l) hwl).1 (hf (w + l) hwl).2
    (hf w hw).1 (hf w hw).2 (hLper w hw l hl)

private theorem finite_coset_image_of_isPeriodicOnCoset {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {u : Fin d → ℤ} {f : (Fin d → ℤ) → ℝ} (hper : IsPeriodicOnCoset Γ u f) :
    {y : ℝ | ∃ w : Fin d → ℤ, w - u ∈ Γ ∧ f w = y}.Finite := by
  classical
  obtain ⟨L, _, hLfin, hLper⟩ := isPeriodicOnCoset_iff.mp hper
  have _ : Finite ((Fin d → ℤ) ⧸ L) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hLfin
  let rep : ((Fin d → ℤ) ⧸ L) → Fin d → ℤ := fun q ↦
    if h : ∃ w : Fin d → ℤ, w - u ∈ Γ ∧ QuotientAddGroup.mk w = q then Classical.choose h else u
  refine (Set.finite_range (fun q ↦ f (rep q))).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  let q : (Fin d → ℤ) ⧸ L := QuotientAddGroup.mk w
  have hq : ∃ w' : Fin d → ℤ, w' - u ∈ Γ ∧ QuotientAddGroup.mk w' = q := ⟨w, hw, rfl⟩
  have hrep : rep q - u ∈ Γ ∧ QuotientAddGroup.mk (rep q) = q := by
    dsimp only [rep]; split_ifs; exact Classical.choose_spec hq
  have hstep := hLper (rep q) hrep.1 (w - rep q) (QuotientAddGroup.eq_iff_sub_mem.mp hrep.2.symm)
  rw [add_sub_cancel] at hstep; exact ⟨q, hstep.symm⟩

/-- If `g : (Fin d → ℤ) → ℝ` takes values in `[0, 1]`, is a polynomial modulo `1` relative to a
finite-index subgroup of `ℤ^d`, and is a finite sum of nonnegative `(d - 1)`-periodic functions,
then there exists a finite-index subgroup `Γ ≤ ℤ^d` such that `g` is `(d - 1)`-periodic on every
coset of `Γ`. -/
theorem weyl_in_action {d : ℕ} {g : (Fin d → ℤ) → ℝ}
    (hg01 : ∀ x : Fin d → ℤ, 0 ≤ g x ∧ g x ≤ 1)
    (hpoly : ∃ Γ₀ : AddSubgroup (Fin d → ℤ),
      Γ₀.FiniteIndex ∧ IsAnyPolyMapRel Γ₀ (fun x ↦ (g x : UnitAddCircle)))
    (hsum : ∃ (m : ℕ) (gs : Fin m → (Fin d → ℤ) → ℝ),
      (∀ i x, 0 ≤ gs i x) ∧ (∀ i, IsKPeriodicFunc (d - 1) (gs i)) ∧ g = ∑ i, gs i) :
    ∃ Γ : AddSubgroup (Fin d → ℤ),
      Γ.FiniteIndex ∧ ∀ u : Fin d → ℤ, IsKPeriodicOnCoset (d - 1) Γ u g := by
  classical
  obtain ⟨Γ₁, hΓ₁_fin, hpoly₁⟩ := hpoly
  obtain ⟨m₀, gs₀, hgs₀_nonneg, hgs₀_per, hg_sum₀⟩ := hsum
  obtain ⟨m, h, P, _, hP_disj, hP_bi, hh_def, hh_per, hh_pw⟩ :=
    merge_pred_periodic_family_zd gs₀ hgs₀_per
  have hh_nonneg : ∀ i x, 0 ≤ h i x := fun i x ↦ by
    rw [hh_def i, Finset.sum_apply]; exact Finset.sum_nonneg fun j _ ↦ hgs₀_nonneg j x
  have hg_sum : g = ∑ i : Fin m, h i := funext fun x ↦ by
    rw [hg_sum₀, Finset.sum_apply, Finset.sum_apply, ← hP_bi,
      Finset.sum_biUnion (fun i _ j _ hij ↦ hP_disj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hh_def i, Finset.sum_apply]
  have hsum_le1 : ∀ x : Fin d → ℤ, ∑ k : Fin m, h k x ≤ 1 := fun x ↦ by
    rw [← Finset.sum_apply, ← hg_sum]; exact (hg01 x).2
  let hMod : Fin m → (Fin d → ℤ) → UnitAddCircle := fun i x ↦ (h i x : UnitAddCircle)
  have hMod_sum : (∑ i : Fin m, hMod i) = fun x ↦ (g x : UnitAddCircle) := funext fun x ↦ by
    rw [hg_sum, Finset.sum_apply, Finset.sum_apply]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun i : Fin m ↦ h i x) Finset.univ).symm
  have hMod_pw : ∀ i j : Fin m, i < j →
      (funcStabilizer (hMod i) ⊔ funcStabilizer (hMod j)).FiniteIndex := fun i j hij ↦ by
    have hle : ∀ k : Fin m, funcStabilizer (h k) ≤ funcStabilizer (hMod k) := fun k v hv ↦
      mem_funcStabilizer_iff.mpr fun x ↦ congrArg (fun t : ℝ ↦ (t : UnitAddCircle))
        (mem_funcStabilizer_iff.mp hv x)
    have _ : (funcStabilizer (h i) ⊔ funcStabilizer (h j)).FiniteIndex := hh_pw i j hij.ne
    exact AddSubgroup.finiteIndex_of_le (sup_le_sup (hle i) (hle j))
  obtain ⟨hΓ₀_fin, hMod_poly₀⟩ :=
    stabilizers_polynomials_finiteIndex hMod_sum hpoly₁ hΓ₁_fin hMod_pw
  let Γ₀ : AddSubgroup (Fin d → ℤ) := stabilizerPairwiseInf hMod Γ₁
  let Γ : AddSubgroup (Fin d → ℤ) := stabilizerPairwiseInf h Γ₀
  have hΓ_fin : Γ.FiniteIndex :=
    finiteIndex_stabilizerPairwiseInf hΓ₀_fin fun i j hij ↦ hh_pw i j hij.ne
  refine ⟨Γ, hΓ_fin, fun u ↦ ?_⟩
  have hdichot : ∀ i : Fin m,
      IsEquidistributedOnCoset Γ u (hMod i) ∨ IsPeriodicOnCoset Γ u (hMod i) := fun i ↦ by
    obtain ⟨r, hr⟩ := isAnyPolyMapRel_iff.mp (hMod_poly₀ i)
    exact @weyl_equidistribution_zd d Γ hΓ_fin r (hMod i) (hr.anti_subgroup inf_le_right) u
  have hpair_le : ∀ v w : Fin d → ℤ, v - u ∈ Γ → w - u ∈ Γ →
      ∀ i j : Fin m, j ≠ i → h i v + h j w ≤ 1 := fun v w hv hw i j hji ↦ by
    have hwv : w - v ∈ Γ := by
      rw [show w - v = (w - u) - (v - u) by abel]; exact Γ.sub_mem hw hv
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩ := AddSubgroup.mem_sup.mp
      (mem_sup_of_mem_stabilizerPairwiseInf hwv hji.symm)
    have hhi : h i (v + w₁) = h i v := mem_funcStabilizer_iff.mp hw₁ v
    have hhj : h j w = h j (v + w₁) := by
      rw [show w = (v + w₁) + w₂ by rw [← add_sub_cancel v w, ← hw_eq]; abel,
        mem_funcStabilizer_iff.mp hw₂ (v + w₁)]
    rw [← hhi, hhj, (Finset.sum_pair (f := fun k ↦ h k (v + w₁)) hji.symm).symm]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ hh_nonneg k (v + w₁)).trans (hsum_le1 (v + w₁))
  have hsingle_coset : ∀ i : Fin m,
      (∀ w : Fin d → ℤ, w - u ∈ Γ → ∀ j : Fin m, j ≠ i → h j w = 0) →
      IsKPeriodicOnCoset (d - 1) Γ u g := fun i hzero ↦ by
    have hg_eq_hi : ∀ w : Fin d → ℤ, w - u ∈ Γ → g w = h i w := fun w hw ↦ by
      rw [hg_sum, Finset.sum_apply, Finset.sum_eq_single i (fun j _ hji ↦ hzero w hw j hji)
        (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)]
    refine isKPeriodicOnCoset_iff.mpr ⟨funcStabilizer (h i) ⊓ Γ, inf_le_right, ?_,
      fun w hw l hl ↦ ?_⟩
    · rw [rank_inf_finiteIndex (funcStabilizer (h i)) hΓ_fin]
      exact isKPeriodicFunc_iff.mp (hh_per i)
    · have hwl : (w + l) - u ∈ Γ := by
        rw [show (w + l) - u = (w - u) + l by abel]; exact Γ.add_mem hw hl.2
      rw [hg_eq_hi (w + l) hwl, hg_eq_hi w hw, mem_funcStabilizer_iff.mp hl.1 w]
  by_cases hcase1 : ∃ i : Fin m, ∃ v : Fin d → ℤ, v - u ∈ Γ ∧ h i v = 1
  · obtain ⟨i, v, hv, hiv⟩ := hcase1
    exact hsingle_coset i fun w hw j hji ↦ by linarith [hpair_le v w hv hw i j hji, hh_nonneg j w]
  · push Not at hcase1
    have hlt1 : ∀ j : Fin m, ∀ w : Fin d → ℤ, w - u ∈ Γ → 0 ≤ h j w ∧ h j w < 1 := fun j w hw ↦
      ⟨hh_nonneg j w, lt_of_le_of_ne ((Finset.single_le_sum (fun k _ ↦ hh_nonneg k w)
        (Finset.mem_univ j)).trans (hsum_le1 w)) (hcase1 j w hw)⟩
    by_cases hcase2 : ∃ i : Fin m, IsEquidistributedOnCoset Γ u (hMod i)
    · obtain ⟨i, heq_i⟩ := hcase2
      let S : Set ℝ := ⋃ (j : Fin m) (_ : IsPeriodicOnCoset Γ u (hMod j)),
        {y : ℝ | (∃ w : Fin d → ℤ, w - u ∈ Γ ∧ h j w = y) ∧ 0 < y}
      have hS_fin : S.Finite := Set.finite_iUnion fun j ↦ Set.finite_iUnion fun hp ↦
        (finite_coset_image_of_isPeriodicOnCoset
          (isPeriodicOnCoset_real_of_mod_one (hlt1 j) hp)).subset fun _ hy ↦ hy.1
      let T : Finset ℝ := insert 1 hS_fin.toFinset
      let mT : ℝ := T.min' (Finset.insert_nonempty 1 _)
      have hmT_pos : 0 < mT := by
        rcases Finset.mem_insert.mp (Finset.min'_mem T (Finset.insert_nonempty 1 _)) with
          hmT1 | hmem
        · linarith
        · have hmemS : mT ∈ S := hS_fin.mem_toFinset.mp hmem
          simp only [S, Set.mem_iUnion] at hmemS; obtain ⟨_, _, _, hpos⟩ := hmemS; exact hpos
      have hmT_le1 : mT ≤ 1 := Finset.min'_le T 1 (Finset.mem_insert_self 1 _)
      let ε : ℝ := mT / 2
      obtain ⟨v, hv, hiv⟩ := exists_gt_one_sub_of_isEquidistributedOnCoset (hlt1 i) heq_i
        (ε := ε) (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
      have hj_lt : ∀ j : Fin m, j ≠ i → ∀ w : Fin d → ℤ, w - u ∈ Γ → h j w < ε :=
        fun j hji w hw ↦ by linarith [hpair_le v w hv hw i j hji]
      refine hsingle_coset i fun w hw j hji ↦ ?_
      have hj_per : IsPeriodicOnCoset Γ u (hMod j) :=
        (hdichot j).resolve_left fun heq_j ↦ by
          obtain ⟨w₀, hw₀, hw₀_gt⟩ := exists_gt_one_sub_of_isEquidistributedOnCoset (hlt1 j)
            heq_j (ε := 1 - ε) (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
          linarith [hj_lt j hji w₀ hw₀]
      by_contra hj_ne0
      have hj_pos : 0 < h j w := lt_of_le_of_ne (hh_nonneg j w) (Ne.symm hj_ne0)
      have hj_memS : h j w ∈ S :=
        Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj_per, ⟨w, hw, rfl⟩, hj_pos⟩⟩
      have hmT_le : mT ≤ h j w :=
        Finset.min'_le T (h j w) (Finset.mem_insert_of_mem (hS_fin.mem_toFinset.mpr hj_memS))
      have hlt := hj_lt j hji w hw
      dsimp only [ε] at hlt; linarith
    · push Not at hcase2
      have hall_per : ∀ j : Fin m, IsPeriodicOnCoset Γ u (h j) := fun j ↦
        isPeriodicOnCoset_real_of_mod_one (hlt1 j) ((hdichot j).resolve_left (hcase2 j))
      choose L _ hLfin hLper using fun j ↦ isPeriodicOnCoset_iff.mp (hall_per j)
      let L₀ : AddSubgroup (Fin d → ℤ) := (⨅ j : Fin m, L j) ⊓ Γ
      have hL₀_fin : L₀.FiniteIndex := by
        have _ : (⨅ j : Fin m, L j).FiniteIndex := AddSubgroup.finiteIndex_iInf hLfin
        have _ : Γ.FiniteIndex := hΓ_fin
        exact inferInstance
      refine isKPeriodicOnCoset_iff.mpr ⟨L₀, inf_le_right,
        (Nat.cast_le.mpr (Nat.sub_le d 1)).trans ((finiteIndex_iff_le_rank L₀).mp hL₀_fin),
        fun w hw l hl ↦ ?_⟩
      rw [hg_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hLper j w hw l ((AddSubgroup.mem_iInf.mp hl.1) j)

end WeylInAction

end Papers.arxiv_2301_11255
