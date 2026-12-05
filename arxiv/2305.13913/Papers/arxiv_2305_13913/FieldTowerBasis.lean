module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Field Tower Bases, Power-Coset Transversals, and Finite Field Towers

This module develops the finite-field tower and linear-independence infrastructure for Section 3 of
Li, Liu, and Mesnager (`arXiv:2305.13913v1`), using `IntermediateField.adjoin`, `GaloisField`,
`IntermediateField.frobeniusPow`, and `TauCeti.FiniteField` under standard Lean axioms:

1. **Power-basis linear independence**: `linearIndependent_powers_of_root_irreducible`,
   `eq_zero_of_sum_finset_powers_eq_zero`, and the component-extraction corollaries
   `eq_of_linear_two_powers_eq`, `eq_of_linear_three_powers_eq`,
   `eq_of_linear_four_powers_eq`, `eq_of_linear_five_consecutive_powers_eq`,
   `eq_zero_of_linear_six_powers_eq`, and `eq_zero_of_linear_five_powers_same_eq`.
2. **Coset transversals of `(Eˣ)^{q - 1}` in `Eˣ`**: `IsPowTransversal`,
   `isPowTransversal_def`, `isPowTransversal_iff`, `exists_isPowTransversal`,
   `powUnitsSubgroup`, `natCard_quotient_powUnitsSubgroup`, and
   `isPowTransversal_iff_bijective_quotient`.
3. **Finite field towers**: `exists_fieldTower_and_irreducible_root`,
   `exists_not_mem_baseField`, and `exists_pow_natCard_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

open scoped IntermediateField Polynomial

section PowerBasisIndependence

/-- If $\gamma \in K$ is a root of an irreducible polynomial of degree $r$ over $E$, then the
powers $1, \gamma, \dots, \gamma^{r-1}$ are $E$-linearly independent. -/
theorem linearIndependent_powers_of_root_irreducible {E K : Type*} [Field E] [Field K] [Finite K]
    [Algebra E K] {r : ℕ} (hr : Module.finrank E K = r) {γ : K}
    (hγ : ∃ p : E[X], Irreducible p ∧ p.natDegree = r ∧ Polynomial.aeval γ p = 0) :
    LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)) := by
  rcases hγ with ⟨p, hp_irr, hp_deg, hp_eval⟩
  have hx : IsIntegral E γ := Algebra.IsIntegral.isIntegral γ
  have hmin : p * Polynomial.C p.leadingCoeff⁻¹ = minpoly E γ :=
    minpoly.eq_of_irreducible hp_irr hp_eval
  have hlc : p.leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_irr.ne_zero)
  have hdeg : (minpoly E γ).natDegree = r := by
    rw [← hmin, Polynomial.natDegree_mul_C hlc, hp_deg]
  set pb := IntermediateField.adjoin.powerBasis hx
  have hdim : pb.dim = r := by rw [IntermediateField.adjoin.powerBasis_dim, hdeg]
  have hpb := pb.basis.linearIndependent.map' (E⟮γ⟯.val : E⟮γ⟯ →ₗ[E] K)
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hfun : (fun i : Fin pb.dim ↦ (E⟮γ⟯.val (pb.basis i) : K)) =
      (fun i : Fin pb.dim ↦ γ ^ (i : ℕ)) := by
    funext i
    rw [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hli : LinearIndependent E (fun i : Fin pb.dim ↦ γ ^ (i : ℕ)) := hfun ▸ hpb
  generalize hd : pb.dim = d at hli
  rw [hd] at hdim
  subst hdim
  exact hli

/-- Any $E$-linear relation among powers $\gamma^i$ ($i \in S$) with $\max S < r$ forces all
coefficients $c_i$ ($i \in S$) to vanish. -/
theorem eq_zero_of_sum_finset_powers_eq_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < r) (c : ℕ → E)
    (hsum : ∑ i ∈ S, algebraMap E K (c i) * γ ^ i = 0) : ∀ i ∈ S, c i = 0 := by
  classical
  let d : Fin r → E := fun j ↦ if (j : ℕ) ∈ S then c j else 0
  have hd : ∑ j : Fin r, d j • γ ^ (j : ℕ) = 0 := by
    have hite : ∀ j : Fin r,
        algebraMap E K (if (j : ℕ) ∈ S then c j else 0) * γ ^ (j : ℕ) =
          if (j : ℕ) ∈ S then algebraMap E K (c j) * γ ^ (j : ℕ) else 0 :=
      fun j ↦ by split_ifs <;> simp
    have hbij : ∑ j : Fin r, d j • γ ^ (j : ℕ) = ∑ i ∈ S, algebraMap E K (c i) * γ ^ i := by
      simp only [d, Algebra.smul_def, hite]
      rw [← Finset.sum_filter (p := fun j : Fin r ↦ (j : ℕ) ∈ S)
        (f := fun j : Fin r ↦ algebraMap E K (c j) * γ ^ (j : ℕ))]
      exact Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, hS i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    exact hbij.trans hsum
  intro i hi
  simpa [d, hi] using Fintype.linearIndependent_iff.mp hlin d hd ⟨i, hS i hi⟩

private lemma eq_zero_of_list_powers_eq_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    (xs : List (ℕ × E)) (hnodup : (xs.map Prod.fst).Nodup) (hlt : ∀ p ∈ xs, p.1 < r)
    (hsum : (xs.map (fun p ↦ algebraMap E K p.2 * γ ^ p.1)).sum = 0) :
    ∀ p ∈ xs, p.2 = 0 := by
  classical
  let S : Finset ℕ := (xs.map Prod.fst).toFinset
  let c : ℕ → E := fun k ↦ (xs.map (fun p ↦ if p.1 = k then p.2 else 0)).sum
  have hc_mem : ∀ p ∈ xs, c p.1 = p.2 := by
    intro p hp
    clear hsum hlt
    induction xs with
    | nil => cases hp
    | cons q qs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      rcases List.mem_cons.mp hp with rfl | hp_qs
      · have hzero : (qs.map (fun x ↦ if x.1 = p.1 then x.2 else 0)).sum = 0 :=
          List.sum_eq_zero fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hne : x.1 ≠ p.1 := fun h ↦ hnodup.1 ⟨x, hx, h⟩
            simp [hne]
        simp [c, hzero]
      · have hne : q.1 ≠ p.1 := fun h ↦ hnodup.1 ⟨p, hp_qs, h.symm⟩
        simpa [c, hne] using ih hnodup.2 hp_qs
  have hS : ∀ k ∈ S, k < r := fun k hk ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hk) with ⟨p, hp, rfl⟩
    exact hlt p hp
  have hsumS : ∑ k ∈ S, algebraMap E K (c k) * γ ^ k = 0 := by
    have h1 : S.sum (fun k ↦ algebraMap E K (c k) * γ ^ k) =
        (xs.map (fun p ↦ algebraMap E K (c p.1) * γ ^ p.1)).sum := by
      simpa [List.map_map, Function.comp_def] using List.sum_toFinset _ hnodup
    have h2 : xs.map (fun p ↦ algebraMap E K (c p.1) * γ ^ p.1) =
        xs.map (fun p ↦ algebraMap E K p.2 * γ ^ p.1) :=
      List.map_congr_left fun p hp ↦ by rw [hc_mem p hp]
    rw [h1, h2, hsum]
  intro p hp
  rw [← hc_mem p hp]
  exact eq_zero_of_sum_finset_powers_eq_zero hlin S hS c hsumS p.1
    (List.mem_toFinset.mpr (List.mem_map_of_mem hp))

/-- Equating coefficients of $1$ and $\gamma^l$ when $0 < l < r$. -/
theorem eq_of_linear_two_powers_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {l : ℕ} (hl0 : 0 < l) (hlr : l < r) {a₀ a₁ b₀ b₁ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ ^ l =
      algebraMap E K b₀ + algebraMap E K b₁ * γ ^ l) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  have hz := eq_zero_of_list_powers_eq_zero hlin [(0, a₀ - b₀), (l, a₁ - b₁)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self, and_true]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.lt_trans hl0 hlr, hlr⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, mul_one, map_sub, sub_mul]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sub_eq_zero] using hz

/-- Equating coefficients of $1, \gamma^{l_1}, \gamma^{l_2}$ when $0 < l_1 < l_2 < r$. -/
theorem eq_of_linear_three_powers_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {l₁ l₂ : ℕ} (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂) (hl₂ : l₂ < r)
    {a₀ a₁ a₂ b₀ b₁ b₂ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ ^ l₁ + algebraMap E K a₂ * γ ^ l₂ =
      algebraMap E K b₀ + algebraMap E K b₁ * γ ^ l₁ + algebraMap E K b₂ * γ ^ l₂) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have hz := eq_zero_of_list_powers_eq_zero hlin
    [(0, a₀ - b₀), (l₁, a₁ - b₁), (l₂, a₂ - b₂)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
        refine ⟨⟨by omega, by omega⟩, by omega⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by omega, by omega, hl₂⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, mul_one, map_sub, sub_mul]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sub_eq_zero] using hz

/-- Equating coefficients of $1, \gamma^{l_1}, \gamma^{l_2}, \gamma^{l_1 + l_2}$ when
$l_1, l_2 > 0$, $l_1 \neq l_2$, and $l_1 + l_2 < r$. -/
theorem eq_of_linear_four_powers_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {l₁ l₂ : ℕ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hne : l₁ ≠ l₂) (hlr : l₁ + l₂ < r)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ ^ l₁ + algebraMap E K a₂ * γ ^ l₂ +
        algebraMap E K a₃ * γ ^ (l₁ + l₂) =
      algebraMap E K b₀ + algebraMap E K b₁ * γ ^ l₁ + algebraMap E K b₂ * γ ^ l₂ +
        algebraMap E K b₃ * γ ^ (l₁ + l₂)) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hz := eq_zero_of_list_powers_eq_zero hlin
    [(0, a₀ - b₀), (l₁, a₁ - b₁), (l₂, a₂ - b₂), (l₁ + l₂, a₃ - b₃)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
        refine ⟨⟨by omega, by omega, by omega⟩, ⟨hne, by omega⟩, by omega⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by omega, by omega, by omega, hlr⟩)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, mul_one, map_sub, sub_mul]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sub_eq_zero] using hz

/-- Equating coefficients of $1, \gamma, \gamma^2, \gamma^3, \gamma^4$ when $4 < r$. -/
theorem eq_of_linear_five_consecutive_powers_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    (hr : 4 < r) {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2 +
        algebraMap E K a₃ * γ ^ 3 + algebraMap E K a₄ * γ ^ 4 =
      algebraMap E K b₀ + algebraMap E K b₁ * γ + algebraMap E K b₂ * γ ^ 2 +
        algebraMap E K b₃ * γ ^ 3 + algebraMap E K b₄ * γ ^ 4) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  have hz := eq_zero_of_list_powers_eq_zero hlin
    [(0, a₀ - b₀), (1, a₁ - b₁), (2, a₂ - b₂), (3, a₃ - b₃), (4, a₄ - b₄)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self]; decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, pow_one, mul_one, map_sub, sub_mul]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sub_eq_zero] using hz

/-- Vanishing of coefficients of $1, \gamma, \gamma^2, \gamma^{l_1}, \gamma^{l_2},
\gamma^{l_1+1}, \gamma^{l_2+1}, \gamma^{l_1+l_2}$ when $3 \le l_1, l_2$, $l_1 \neq l_2$,
$l_1 + 1 \neq l_2$, $l_2 + 1 \neq l_1$, and $l_1 + l_2 < r$. -/
theorem eq_zero_of_linear_six_powers_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {l₁ l₂ : ℕ} (hl₁ : 3 ≤ l₁) (hl₂ : 3 ≤ l₂) (hne : l₁ ≠ l₂)
    (hne₁ : l₁ + 1 ≠ l₂) (hne₂ : l₂ + 1 ≠ l₁) (hlr : l₁ + l₂ < r)
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2 +
        algebraMap E K a₃ * γ ^ l₁ + algebraMap E K a₄ * γ ^ l₂ +
        algebraMap E K a₅ * γ ^ (l₁ + 1) + algebraMap E K a₆ * γ ^ (l₂ + 1) +
        algebraMap E K a₇ * γ ^ (l₁ + l₂) = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 ∧ a₅ = 0 ∧ a₆ = 0 ∧ a₇ = 0 := by
  have hz := eq_zero_of_list_powers_eq_zero hlin
    [(0, a₀), (1, a₁), (2, a₂), (l₁, a₃), (l₂, a₄), (l₁ + 1, a₅), (l₂ + 1, a₆), (l₁ + l₂, a₇)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
        repeat' constructor <;> omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat' constructor <;> omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, pow_one, mul_one]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using hz

/-- Vanishing of coefficients of $1, \gamma, \gamma^2, \gamma^l, \gamma^{l+1}, \gamma^{2l}$
when $3 \le l$ and $2l < r$. -/
theorem eq_zero_of_linear_five_powers_same_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {l : ℕ} (hl : 3 ≤ l) (hlr : 2 * l < r) {a₀ a₁ a₂ a₃ a₄ a₅ : E}
    (h : algebraMap E K a₀ + algebraMap E K a₁ * γ + algebraMap E K a₂ * γ ^ 2 +
        algebraMap E K a₃ * γ ^ l + algebraMap E K a₄ * γ ^ (l + 1) +
        algebraMap E K a₅ * γ ^ (2 * l) = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 ∧ a₅ = 0 := by
  have hz := eq_zero_of_list_powers_eq_zero hlin
    [(0, a₀), (1, a₁), (2, a₂), (l, a₃), (l + 1, a₄), (2 * l, a₅)]
    (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
        repeat' constructor <;> omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat' constructor <;> omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_zero, pow_one, mul_one]; linear_combination h)
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using hz

end PowerBasisIndependence

section PowerCosetTransversal

/-- A finite subset $T \subseteq E$ is a *$(q - 1)$-power coset transversal* if all its elements
are nonzero, $|T| = q - 1$, and distinct elements of $T$ lie in distinct cosets of
$(E^\times)^{q - 1}$. -/
def IsPowTransversal (q : ℕ) {E : Type*} [Field E] (T : Finset E) : Prop :=
  (∀ τ ∈ T, τ ≠ 0) ∧ T.card = q - 1 ∧
    ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ≠ τ₂ → ∀ w : E, w ≠ 0 → τ₁ ≠ τ₂ * w ^ (q - 1)

/-- Definitional characterization of `IsPowTransversal`. -/
lemma isPowTransversal_def (q : ℕ) {E : Type*} [Field E] (T : Finset E) :
    IsPowTransversal q T ↔
      (∀ τ ∈ T, τ ≠ 0) ∧ T.card = q - 1 ∧
        ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ≠ τ₂ → ∀ w : E, w ≠ 0 → τ₁ ≠ τ₂ * w ^ (q - 1) :=
  Iff.rfl

/-- Simp characterization of `IsPowTransversal`. -/
@[simp, grind =]
lemma isPowTransversal_iff {q : ℕ} {E : Type*} [Field E] {T : Finset E} :
    IsPowTransversal q T ↔
      (∀ τ ∈ T, τ ≠ 0) ∧ T.card = q - 1 ∧
        ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ≠ τ₂ → ∀ w : E, w ≠ 0 → τ₁ ≠ τ₂ * w ^ (q - 1) :=
  Iff.rfl

/-- The subgroup $(E^\times)^{q - 1} \le E^\times$ of $(q - 1)$-st powers of units. -/
def powUnitsSubgroup (q : ℕ) (E : Type*) [Field E] : Subgroup Eˣ :=
  (powMonoidHom (q - 1) : Eˣ →* Eˣ).range

/-- The quotient $E^\times / (E^\times)^{q - 1}$ has cardinality $q - 1 = |F| - 1$. -/
theorem natCard_quotient_powUnitsSubgroup (F E : Type*) [Field F] [Field E]
    [Finite E] [Algebra F E] :
    Nat.card (Eˣ ⧸ powUnitsSubgroup (Nat.card F) E) = Nat.card F - 1 := by
  have hker : powUnitsSubgroup (Nat.card F) E = (Units.map (Algebra.norm F (S := E))).ker := by
    ext u
    exact (FiniteField.units_norm_eq_one_iff_exists_pow_natCard_sub_one u).symm
  rw [hker]
  have heq := QuotientGroup.quotientKerEquivOfSurjective
    (Units.map (Algebra.norm F (S := E))) (FiniteField.unitsMap_norm_surjective F E)
  rw [Nat.card_congr heq.toEquiv, Nat.card_units]

/-- A finite subset $T \subseteq E$ is a $(|F| - 1)$-power coset transversal if and only if
$T \subseteq \{x : E \mid x \neq 0\}$ and the induced map $T \to E^\times / (E^\times)^{|F| - 1}$
is bijective. -/
theorem isPowTransversal_iff_bijective_quotient (F : Type*) {E : Type*} [Field F]
    [Field E] [Finite E] [Algebra F E] (T : Finset E) :
    IsPowTransversal (Nat.card F) T ↔
      ∃ hT : (T : Set E) ⊆ {x : E | x ≠ 0},
        Function.Bijective (fun τ : T ↦
          (QuotientGroup.mk (Units.mk0 (τ : E) (hT τ.2)) :
            Eˣ ⧸ powUnitsSubgroup (Nat.card F) E)) := by
  constructor
  · rintro ⟨h0, hcard, hdisj⟩
    have hT : (T : Set E) ⊆ {x : E | x ≠ 0} := fun τ hτ ↦ h0 τ hτ
    refine ⟨hT, ?_⟩
    let φ : T → Eˣ ⧸ powUnitsSubgroup (Nat.card F) E :=
      fun τ ↦ QuotientGroup.mk (Units.mk0 (τ : E) (hT τ.2))
    have hinj : Function.Injective φ := by
      intro τ₁ τ₂ heq
      rw [QuotientGroup.eq] at heq
      rcases heq with ⟨w, hw⟩
      have hmul : (τ₁ : E) = (τ₂ : E) * ((w⁻¹ : Eˣ) : E) ^ (Nat.card F - 1) := by
        have hunit : Units.mk0 (τ₁ : E) (hT τ₁.2) =
            Units.mk0 (τ₂ : E) (hT τ₂.2) * (w⁻¹) ^ (Nat.card F - 1) := by
          have hw' : w ^ (Nat.card F - 1) =
              (Units.mk0 (τ₁ : E) (hT τ₁.2))⁻¹ * Units.mk0 (τ₂ : E) (hT τ₂.2) := hw
          rw [inv_pow, hw', mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
        simpa using congrArg Units.val hunit
      by_contra hne
      exact hdisj τ₁.1 τ₁.2 τ₂.1 τ₂.2 (fun h ↦ hne (Subtype.ext h))
        ((w⁻¹ : Eˣ) : E) (Units.ne_zero _) hmul
    let _ := Fintype.ofFinite (Eˣ ⧸ powUnitsSubgroup (Nat.card F) E)
    have hcard_eq : Fintype.card T = Fintype.card (Eˣ ⧸ powUnitsSubgroup (Nat.card F) E) := by
      rw [Fintype.card_coe, hcard, ← Nat.card_eq_fintype_card, natCard_quotient_powUnitsSubgroup]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  · rintro ⟨hT, hbij⟩
    refine ⟨fun τ hτ ↦ hT hτ, ?_, ?_⟩
    · have hcard_eq := Nat.card_congr (Equiv.ofBijective _ hbij)
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe,
        natCard_quotient_powUnitsSubgroup] at hcard_eq
    · intro τ₁ hτ₁ τ₂ hτ₂ hne w hw heq
      have hquot : (QuotientGroup.mk (Units.mk0 τ₂ (hT hτ₂)) :
          Eˣ ⧸ powUnitsSubgroup (Nat.card F) E) =
          QuotientGroup.mk (Units.mk0 τ₁ (hT hτ₁)) := by
        rw [QuotientGroup.eq]
        exact ⟨Units.mk0 w hw, by ext; simp [heq]⟩
      have hinj := hbij.injective (a₁ := ⟨τ₂, hτ₂⟩) (a₂ := ⟨τ₁, hτ₁⟩) hquot
      exact hne (congrArg Subtype.val hinj).symm

/-- Existence of a $(|F| - 1)$-power coset transversal $T \subseteq E^\times$ via powers of a
primitive element $\xi \in E^\times$. -/
theorem exists_isPowTransversal (F E : Type*) [Field F] [Field E] [Finite E]
    [Algebra F E] : ∃ T : Finset E, IsPowTransversal (Nat.card F) T := by
  classical
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf ξ = Nat.card Eˣ := orderOf_eq_card_of_forall_mem_zpowers hξ
  have hdvd : Nat.card F - 1 ∣ orderOf ξ := by
    rw [hord, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E)]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (Module.finrank F E)
  have hle : Nat.card F - 1 ≤ orderOf ξ := Nat.le_of_dvd (hord ▸ Nat.card_pos) hdvd
  let T : Finset E := (Finset.range (Nat.card F - 1)).image (fun i ↦ (ξ : E) ^ i)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
    exact pow_ne_zero _ (Units.ne_zero ξ)
  · simp only [T]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    exact (pow_eq_pow_iff_modEq.mp (Units.ext (by simpa using heq))).eq_of_lt_of_lt
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hle) (lt_of_lt_of_le (Finset.mem_range.mp hj) hle)
  · intro τ₁ hτ₁ τ₂ hτ₂ hne w hw heq
    rcases Finset.mem_image.mp hτ₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hτ₂ with ⟨j, hj, rfl⟩
    obtain ⟨m_int, hm_int⟩ := hξ (Units.mk0 w hw)
    dsimp only at hm_int
    set m : ℕ := (m_int % (orderOf ξ : ℤ)).toNat
    have hm : ξ ^ m = Units.mk0 w hw := by
      have hpos : 0 ≤ m_int % (orderOf ξ : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (orderOf_pos ξ).ne')
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf, hm_int]
    have heq_unit : ξ ^ i = ξ ^ (j + m * (Nat.card F - 1)) := by
      apply Units.ext
      calc ((ξ ^ i : Eˣ) : E) = (ξ : E) ^ i := by simp
        _ = (ξ : E) ^ j * w ^ (Nat.card F - 1) := heq
        _ = ((ξ ^ j : Eˣ) : E) * ((ξ ^ m : Eˣ) : E) ^ (Nat.card F - 1) := by simp [hm]
        _ = ((ξ ^ (j + m * (Nat.card F - 1)) : Eˣ) : E) := by simp [pow_add, pow_mul]
    have hmod : i ≡ j [MOD (Nat.card F - 1)] := by
      simpa [Nat.ModEq] using (pow_eq_pow_iff_modEq.mp heq_unit).of_dvd hdvd
    exact hne (by rw [hmod.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)])

end PowerCosetTransversal

section FiniteFieldTower

/-- Existence of a finite field tower $\mathbb{F}_p \subseteq F \subseteq E \subseteq K$ with
$|F| = p^m$, $[E : F] = k$, $[K : E] = r$, $[K : F] = rk$, and a root $\gamma \in K$ of an
irreducible polynomial of degree $r$ over $E$. -/
theorem exists_fieldTower_and_irreducible_root (p : ℕ) [Fact p.Prime] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod p) K)
      (F : IntermediateField (ZMod p) K) (E : IntermediateField F K),
      Nat.card F = p ^ m ∧ Module.finrank F E = k ∧ Module.finrank E K = r ∧
      Module.finrank F K = r * k ∧
      ∃ γ : K, ∃ poly : E[X], Irreducible poly ∧ poly.natDegree = r ∧
        Polynomial.aeval γ poly = 0 := by
  let K := GaloisField p (m * k * r)
  have hmkr : m * k * r ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
  have hfin_K : Module.finrank (ZMod p) K = m * k * r := GaloisField.finrank p hmkr
  let F : IntermediateField (ZMod p) K := IntermediateField.frobeniusPow (ZMod p) K m
  have hm_dvd : m ∣ Module.finrank (ZMod p) K := ⟨k * r, by rw [hfin_K]; ring⟩
  have hfin_F : Module.finrank (ZMod p) F = m :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod p) (L := K) hm_dvd
  have hcard_F : Nat.card F = p ^ m := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := K) hm_dvd,
      Nat.card_zmod]
  have hfin_FK : Module.finrank F K = r * k := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F K
    rw [hfin_F, hfin_K] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) (hmul.trans (by ring))
  have _ : Finite F := Subtype.finite
  let E : IntermediateField F K := IntermediateField.frobeniusPow F K k
  have hk_dvd : k ∣ Module.finrank F K := ⟨r, by rw [hfin_FK, mul_comm]⟩
  have hfin_E : Module.finrank F E = k :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := K) hk_dvd
  have hfin_EK : Module.finrank E K = r := by
    have hmul := Module.finrank_mul_finrank F E K
    rw [hfin_E, hfin_FK] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) (hmul.trans (mul_comm r k))
  obtain ⟨γ₀, hγ₀⟩ := IsCyclic.exists_generator (α := Kˣ)
  let γ : K := (γ₀ : K)
  have hx : IsIntegral E γ := Algebra.IsIntegral.isIntegral γ
  have htop : E⟮γ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    · obtain ⟨n, hn⟩ := hγ₀ (Units.mk0 x hx0)
      have hpow : γ ^ n = x := by simpa [γ] using congrArg (fun u : Kˣ ↦ (u : K)) hn
      rw [← hpow]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self E γ) n
  have hdeg : (minpoly E γ).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hx, htop, IntermediateField.finrank_top', hfin_EK]
  exact ⟨K, inferInstance, inferInstance, inferInstance, F, E,
    hcard_F, hfin_E, hfin_EK, hfin_FK,
    γ, minpoly E γ, minpoly.irreducible hx, hdeg, minpoly.aeval E γ⟩

/-- If $[E : F] \ge 2$ in a finite field extension $E / F$, then $E$ contains an element outside
the image of $F$. -/
theorem exists_not_mem_baseField {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] (hk : 2 ≤ Module.finrank F E) :
    ∃ u : E, u ∉ Set.range (algebraMap F E) := by
  by_contra h
  push Not at h
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have hcard : Nat.card F = Nat.card E :=
    Nat.card_congr (Equiv.ofBijective _ ⟨(algebraMap F E).injective, h⟩)
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E)] at hcard
  have h1 : Module.finrank F E = 1 :=
    Nat.pow_right_injective Finite.one_lt_card (hcard.symm.trans (pow_one (Nat.card F)).symm)
  omega

/-- If $[E : F] \ge 2$ in a finite field extension $E / F$, then $E$ contains an element outside
the image of $F$ that is not fixed by the $|F|$-power Frobenius map. -/
theorem exists_pow_natCard_ne {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] (hk : 2 ≤ Module.finrank F E) :
    ∃ u : E, u ∉ Set.range (algebraMap F E) ∧ u ^ Nat.card F ≠ u := by
  obtain ⟨u, hu⟩ := exists_not_mem_baseField hk
  exact ⟨u, hu, TauCeti.FiniteField.pow_natCard_ne hu⟩

end FiniteFieldTower

end Papers.arxiv_2305_13913
