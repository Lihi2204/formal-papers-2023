module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Combinatorial One-Step Expectations and Tail Bounds

This module proves the finite combinatorial one-step expectations, isolated-vertex exponential
approximation, and large-deviation tail bounds on uniform `m`-edge simple graphs on a vertex
subset `V : Finset (Fin n)` with independent uniform edge colorings `c : E → C` used in Sections 2
and 3 of Bennett, Cooper, and Frieze, *Rainbow Greedy Matching Algorithms* (`arXiv:2307.00657`).

## Main declarations

- `pairsOn`, `pairsOn_def`, `mem_pairsOn`, `card_pairsOn`: non-diagonal unordered pairs on `V`.
- `greedyStepAvg`, `greedyStepAvg_def`, `modGreedyStepAvg`, `modGreedyStepAvg_def`: uniform
  combinatorial one-step averages for GREEDY and MODIFIED GREEDY.
- `isoProb`, `isoProb_def`: exact isolated-vertex probability `C(C(ν - 1, 2), m) / C(C(ν, 2), m)`.
- `greedyStepAvg_id`: exact GREEDY one-step edge expectation (`\eqref{eqn:trend1}`,
  `main.tex:323-334`).
- `modGreedyStepAvg_verts`, `modGreedyStepAvg_edges`: exact MODIFIED GREEDY one-step vertex and
  edge expectations (`\eqref{eqn:ntrend}`, `\eqref{eqn:mtrend}`, `main.tex:626-627`).
- `abs_isoProb_sub_exp_le`: explicit `O(m / ν² + m² / ν³)` error bound between `isoProb ν m` and
  `exp(-2m / ν)` (`main.tex:605-612`).
- `greedyStepAvg_tail_le`, `modGreedyStepAvg_tail_le`, `modGreedyStepAvg_verts_tail_zero`:
  one-step large-deviation tail bounds (`\eqref{eqn:gamma}`, `main.tex:383-389`, `677`).
-/

public section

namespace Papers.arxiv_2307_00657

open scoped Finset

/-! ### 0. Shared Definitions and Double-Counting Helpers -/

/-- Non-diagonal unordered pairs of vertices in `V`. -/
def pairsOn {n : ℕ} (V : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun e : Sym2 (Fin n) ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V

/-- Definitional unfolding of `pairsOn`. -/
theorem pairsOn_def {n : ℕ} (V : Finset (Fin n)) :
    pairsOn V = Finset.univ.filter fun e : Sym2 (Fin n) ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V := by
  rfl

/-- Membership characterization for `pairsOn`. -/
@[simp]
theorem mem_pairsOn {n : ℕ} {V : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ pairsOn V ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ V := by
  simp [pairsOn]

/-- Cardinality of `pairsOn V` is `V.card.choose 2`. -/
@[simp]
theorem card_pairsOn {n : ℕ} (V : Finset (Fin n)) :
    (pairsOn V).card = V.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 V]
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he; rw [mem_pairsOn] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he; rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair he.1⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he.2 _ (Sym2.mem_mk_left _ _)
      · rw [Finset.mem_singleton.mp hx]; exact he.2 _ (Sym2.mem_mk_right _ _)
  · intro e₁ he₁ e₂ he₂ h; rw [mem_pairsOn] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        simp only [Sym2.toFinset_mk_eq] at h; rw [Sym2.mk_isDiag_iff] at he₁ he₂
        have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a₁ {b₁}
        have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
        rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
          first | rfl | exact Sym2.eq_swap | exact absurd rfl he₁.1
  · intro s hs; rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
    refine ⟨s(a, b), mem_pairsOn.mpr ⟨fun h ↦ hab (Sym2.mk_isDiag_iff.mp h), fun v hv ↦ ?_⟩,
      Sym2.toFinset_mk_eq⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hs.1 (Finset.mem_insert_self _ _)
    · exact hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Uniform average of `Φ` applied to the next edge count in one GREEDY step from `(V, C, m)`. -/
noncomputable def greedyStepAvg {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m : ℕ) (Φ : ℕ → ℝ) : ℝ :=
  let P := (pairsOn V).powersetCard m
  (P.card : ℝ)⁻¹ * ∑ E ∈ P,
    (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C,
      (E.card : ℝ)⁻¹ * ∑ e : E,
        Φ (Finset.univ.filter (fun f : E ↦ (∀ v ∈ f.1, v ∉ e.1) ∧ c f ≠ c e)).card

/-- Definitional unfolding of `greedyStepAvg`. -/
theorem greedyStepAvg_def {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m : ℕ) (Φ : ℕ → ℝ) :
    greedyStepAvg V C m Φ =
      let P := (pairsOn V).powersetCard m
      (P.card : ℝ)⁻¹ * ∑ E ∈ P,
        (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C,
          (E.card : ℝ)⁻¹ * ∑ e : E,
            Φ (Finset.univ.filter (fun f : E ↦ (∀ v ∈ f.1, v ∉ e.1) ∧ c f ≠ c e)).card := by
  rfl

/-- Uniform average of `Φ` applied to `(ν', μ')` in one MODIFIED GREEDY step from `(V, C, m)`. -/
noncomputable def modGreedyStepAvg {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m : ℕ) (Φ : ℕ → ℕ → ℝ) : ℝ :=
  let P := (pairsOn V).powersetCard m
  (P.card : ℝ)⁻¹ * ∑ E ∈ P,
    (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C,
      (V.card : ℝ)⁻¹ * ∑ v ∈ V,
        let inc := Finset.univ.filter (fun e : E ↦ v ∈ e.1)
        if inc.Nonempty then
          (inc.card : ℝ)⁻¹ * ∑ e ∈ inc,
            Φ (V.card - 2)
              (Finset.univ.filter (fun f : E ↦ (∀ w ∈ f.1, w ∉ e.1) ∧ c f ≠ c e)).card
        else
          Φ (V.card - 1) E.card

/-- Definitional unfolding of `modGreedyStepAvg`. -/
theorem modGreedyStepAvg_def {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m : ℕ) (Φ : ℕ → ℕ → ℝ) :
    modGreedyStepAvg V C m Φ =
      let P := (pairsOn V).powersetCard m
      (P.card : ℝ)⁻¹ * ∑ E ∈ P,
        (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C,
          (V.card : ℝ)⁻¹ * ∑ v ∈ V,
            let inc := Finset.univ.filter (fun e : E ↦ v ∈ e.1)
            if inc.Nonempty then
              (inc.card : ℝ)⁻¹ * ∑ e ∈ inc,
                Φ (V.card - 2)
                  (Finset.univ.filter (fun f : E ↦ (∀ w ∈ f.1, w ∉ e.1) ∧ c f ≠ c e)).card
            else
              Φ (V.card - 1) E.card := by
  rfl

/-- Isolated-vertex probability `p₀(ν, m) = C(C(ν - 1, 2), m) / C(C(ν, 2), m)`. -/
noncomputable def isoProb (ν m : ℕ) : ℝ :=
  (((ν - 1).choose 2).choose m : ℝ) / ((ν.choose 2).choose m : ℝ)

/-- Definitional unfolding of `isoProb`. -/
theorem isoProb_def (ν m : ℕ) :
    isoProb ν m = (((ν - 1).choose 2).choose m : ℝ) / ((ν.choose 2).choose m : ℝ) := by
  rfl

/-- Surviving edges in `E` disjoint from `e` and not sharing `c e`. -/
private def survCard {n q : ℕ} {E : Finset (Sym2 (Fin n))} {C : Finset (Fin q)}
    (c : E → C) (e : E) : ℕ :=
  (Finset.univ.filter (fun f : E ↦ (∀ w ∈ f.1, w ∉ e.1) ∧ c f ≠ c e)).card

/-- Edges in `E` distinct from `e` sharing `c e`. -/
private def sameColCard {n q : ℕ} {E : Finset (Sym2 (Fin n))} {C : Finset (Fin q)}
    (c : E → C) (e : E) : ℕ :=
  (Finset.univ.filter (fun f : E ↦ f ≠ e ∧ c f = c e)).card

/-- Edges in `E` not containing `v` that share the other endpoint of `e`. -/
private def otherInc {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) (e : Sym2 (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  E.filter (fun f ↦ v ∉ f ∧ ∃ w ∈ e, w ≠ v ∧ w ∈ f)

/-- Cardinality of `(pairsOn V).powersetCard m`. -/
private theorem card_powersetCard_pairsOn {n : ℕ} (V : Finset (Fin n)) (m : ℕ) :
    ((pairsOn V).powersetCard m).card = (V.card.choose 2).choose m := by
  rw [Finset.card_powersetCard, card_pairsOn]

/-- Non-diagonal pairs in `pairsOn V` have `e.toFinset.card = 2`. -/
private theorem card_toFinset_of_mem_pairsOn {n : ℕ} {V : Finset (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ pairsOn V) : e.toFinset.card = 2 := by
  have hnd := (mem_pairsOn.mp he).1
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.mk_isDiag_iff] at hnd; rw [Sym2.toFinset_mk_eq, Finset.card_pair hnd]

/-- Swap two scaled finite sums. -/
private theorem avg_swap {α β : Type*} (s : Finset α) (t : Finset β) (a b : ℝ)
    (f : α → β → ℝ) :
    a * ∑ x ∈ s, b * ∑ y ∈ t, f x y = b * ∑ y ∈ t, a * ∑ x ∈ s, f x y := by
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm a b, mul_assoc, Finset.mul_sum]

/-- Average of a constant over a nonempty `Finset` equals the constant. -/
private theorem avg_const {α : Type*} (s : Finset α) (hs : (s.card : ℝ) ≠ 0) (x : ℝ) :
    (s.card : ℝ)⁻¹ * ∑ _ ∈ s, x = x := by
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- Average of a constant over `c : E → C` equals the constant when `1 ≤ C.card`. -/
private theorem avg_colorings_const {n q : ℕ} (E : Finset (Sym2 (Fin n))) (C : Finset (Fin q))
    (hC : 1 ≤ C.card) (x : ℝ) :
    (C.card ^ E.card : ℝ)⁻¹ * ∑ _ : E → C, x = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    nsmul_eq_mul]
  have hne : (C.card ^ E.card : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  push_cast; field_simp [hne]

/-- For `E ⊆ U`, filtering `E` by `p` agrees with `E ∩ U.filter p`. -/
private theorem card_filter_eq_inter_of_subset {α : Type*} [DecidableEq α]
    {E U : Finset α} (hEU : E ⊆ U) (p : α → Prop) [DecidablePred p] :
    (E.filter p).card = (E ∩ U.filter p).card := by
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨h.1, hEU h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- Standard absorption identity `m * C(N, m) = N * C(N - 1, m - 1)` for `1 ≤ N, m`. -/
private theorem mul_choose_eq_mul_choose_pred {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    m * N.choose m = N * (N - 1).choose (m - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨a, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq a r).symm

/-- Number of `m`-subsets of `U` containing a fixed subset `A ⊆ U`. -/
private theorem card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (U A : Finset α) (m : ℕ) (hAU : A ⊆ U) (hAm : A.card ≤ m) :
    ((U.powersetCard m).filter (fun E ↦ A ⊆ E)).card = (U.card - A.card).choose (m - A.card) := by
  rw [← Finset.card_sdiff_of_subset hAU, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun E _ ↦ E \ A) ?_ ?_ ?_
  · intro E hE; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE ⊢
    exact ⟨Finset.sdiff_subset_sdiff hE.1.1 (Finset.Subset.refl A),
      by rw [Finset.card_sdiff_of_subset hE.2, hE.1.2]⟩
  · intro E₁ hE₁ E₂ hE₂ h; simp only [Finset.mem_filter] at hE₁ hE₂
    rw [← Finset.sdiff_union_of_subset hE₁.2, ← Finset.sdiff_union_of_subset hE₂.2, h]
  · intro E' hE'; simp only [Finset.mem_powersetCard] at hE'
    have hd : Disjoint E' A := Finset.disjoint_of_subset_left hE'.1 Finset.sdiff_disjoint
    refine ⟨E' ∪ A, ?_, Finset.union_sdiff_cancel_right hd⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.union_subset (hE'.1.trans Finset.sdiff_subset) hAU,
      by rw [Finset.card_union_of_disjoint hd, hE'.2, Nat.sub_add_cancel hAm]⟩,
      Finset.subset_union_right⟩

/-- Hypergeometric `k`-th binomial moment on `U.powersetCard m` for `S ⊆ U`. -/
private theorem sum_powersetCard_choose_inter {α : Type*} [DecidableEq α]
    (U S : Finset α) (m k : ℕ) (hSU : S ⊆ U) (hkm : k ≤ m) :
    ∑ E ∈ U.powersetCard m, ((E ∩ S).card.choose k) =
      S.card.choose k * (U.card - k).choose (m - k) := by
  have h1 : ∀ E ∈ U.powersetCard m,
      (E ∩ S).card.choose k = ∑ A ∈ S.powersetCard k, if A ⊆ E then 1 else 0 := by
    intro E _; rw [← Finset.card_powersetCard, ← Finset.card_filter]; congr 1; ext A
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]; tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc
    _ = ∑ _ ∈ S.powersetCard k, (U.card - k).choose (m - k) :=
        Finset.sum_congr rfl fun A hA ↦ by
          rw [Finset.mem_powersetCard] at hA
          rw [← Finset.card_filter,
            card_powersetCard_filter_subset U A m (hA.1.trans hSU) (hA.2 ▸ hkm), hA.2]
    _ = S.card.choose k * (U.card - k).choose (m - k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Average of `|E ∩ S|` over `E ∈ U.powersetCard m`. -/
private theorem avg_powersetCard_inter {α : Type*} [DecidableEq α]
    (U S : Finset α) (m : ℕ) (hSU : S ⊆ U) (hU : 1 ≤ U.card) (hm1 : 1 ≤ m) (hm2 : m ≤ U.card) :
    ((U.powersetCard m).card : ℝ)⁻¹ * ∑ E ∈ U.powersetCard m, ((E ∩ S).card : ℝ) =
      (S.card : ℝ) * (m : ℝ) / (U.card : ℝ) := by
  have hsum : ∑ E ∈ U.powersetCard m, (E ∩ S).card = S.card * (U.card - 1).choose (m - 1) := by
    simpa [Nat.choose_one_right] using sum_powersetCard_choose_inter U S m 1 hSU hm1
  rw [show (∑ E ∈ U.powersetCard m, ((E ∩ S).card : ℝ)) =
      (S.card : ℝ) * (((U.card - 1).choose (m - 1) : ℕ) : ℝ) by
    rw [← Nat.cast_sum, hsum, Nat.cast_mul], Finset.card_powersetCard]
  have hcho : (U.card.choose m : ℝ) * (m : ℝ) =
      (U.card : ℝ) * (((U.card - 1).choose (m - 1) : ℕ) : ℝ) := by
    have hnat := mul_choose_eq_mul_choose_pred hU hm1
    exact_mod_cast (by linarith : U.card.choose m * m = U.card * (U.card - 1).choose (m - 1))
  field_simp [Nat.cast_ne_zero.mpr (by omega : U.card ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne']
  linear_combination -(S.card : ℝ) * hcho

/-- Colorings `c : E → C` matching `c e` on `A` (`e ∉ A`) number `C.card ^ (E.card - A.card)`. -/
private theorem card_colorings_eq_on {n q : ℕ} (E : Finset (Sym2 (Fin n))) (C : Finset (Fin q))
    (e : E) (A : Finset E) (heA : e ∉ A) :
    (Finset.univ.filter fun c : E → C ↦ ∀ f ∈ A, c f = c e).card = C.card ^ (E.card - A.card) := by
  let g : {c : E → C // ∀ f ∈ A, c f = c e} ≃ ({x : E // x ∉ A} → C) :=
    { toFun := fun c x ↦ c.1 x.1
      invFun := fun d ↦ ⟨fun x ↦ if hx : x ∈ A then d ⟨e, heA⟩ else d ⟨x, hx⟩,
        fun f hf ↦ by simp [hf, heA]⟩
      left_inv := fun c ↦ by ext x; by_cases hx : x ∈ A <;> simp [hx, c.2]
      right_inv := fun d ↦ by ext x; simp [x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr g, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]

/-- For `c : E → C` ranging uniformly, `c f ≠ c e` holds for `(C.card - 1) * C.card ^ (E.card - 1)`
colorings whenever `f ≠ e`. -/
private theorem card_colorings_ne {n q : ℕ} (E : Finset (Sym2 (Fin n))) (C : Finset (Fin q))
    (e f : E) (hfe : f ≠ e) (hC : 1 ≤ C.card) :
    ((Finset.univ.filter fun c : E → C ↦ c f ≠ c e).card : ℝ) =
      (C.card ^ E.card : ℝ) * (1 - 1 / (C.card : ℝ)) := by
  have heq : (Finset.univ.filter fun c : E → C ↦ c f = c e).card = C.card ^ (E.card - 1) := by
    simpa using card_colorings_eq_on E C e {f} (Finset.notMem_singleton.mpr hfe.symm)
  have hcomp : (Finset.univ.filter fun c : E → C ↦ c f ≠ c e).card +
      (Finset.univ.filter fun c : E → C ↦ c f = c e).card = C.card ^ E.card := by
    simpa [add_comm] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (E → C))) (p := fun c : E → C ↦ c f = c e)
  have hpow : C.card ^ E.card = C.card * C.card ^ (E.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨e.1, e.2⟩), pow_succ']
  have hsub : (Finset.univ.filter fun c : E → C ↦ c f ≠ c e).card =
      C.card ^ E.card - C.card ^ (E.card - 1) := by omega
  rw [hsub, Nat.cast_sub (by omega : C.card ^ (E.card - 1) ≤ C.card ^ E.card)]
  have hpowR : (C.card : ℝ) ^ E.card = (C.card : ℝ) * (C.card : ℝ) ^ (E.card - 1) := by
    exact_mod_cast hpow
  push_cast; rw [hpowR]; field_simp [Nat.cast_ne_zero.mpr (by omega : C.card ≠ 0)]

/-- Average over uniform colorings `c : E → C` of the number of edges `f ∈ E` disjoint from `e`
with `c f ≠ c e`. -/
private theorem colorAvg_surviving {n q : ℕ} (E : Finset (Sym2 (Fin n))) (C : Finset (Fin q))
    (e : E) (hC : 1 ≤ C.card) :
    (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (survCard c e : ℝ) =
      ((Finset.univ.filter (fun f : E ↦ ∀ v ∈ f.1, v ∉ e.1)).card : ℝ) *
        (1 - 1 / (C.card : ℝ)) := by
  have hrew : ∀ c : E → C, (survCard c e : ℝ) =
      ∑ f ∈ Finset.univ.filter (fun f : E ↦ ∀ v ∈ f.1, v ∉ e.1),
        if c f ≠ c e then (1 : ℝ) else 0 := fun c ↦ by
    rw [survCard, Finset.sum_boole, Finset.filter_filter]
  simp_rw [hrew]; rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : E ↦ ∀ v ∈ f.1, v ∉ e.1),
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (if c f ≠ c e then (1 : ℝ) else 0) =
        1 - 1 / (C.card : ℝ) := by
    intro f hf; rw [Finset.mem_filter] at hf
    have hfe : f ≠ e := by
      rintro rfl; rcases f with ⟨fv, _⟩
      induction fv using Sym2.ind with
      | _ a b => exact hf.2 a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
    have hpos : (C.card ^ E.card : ℝ) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    rw [Finset.sum_boole, card_colorings_ne E C e f hfe hC]; field_simp [hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- The pairs in `pairsOn V` disjoint from a fixed pair `e ∈ pairsOn V` have cardinality
`(V.card - 2).choose 2`. -/
private theorem card_pairsOn_disjoint {n : ℕ} (V : Finset (Fin n)) (e : Sym2 (Fin n))
    (he : e ∈ pairsOn V) :
    ((pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card = (V.card - 2).choose 2 := by
  have heq : (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e) = pairsOn (V \ e.toFinset) := by
    ext f; simp only [Finset.mem_filter, mem_pairsOn, Finset.mem_sdiff, Sym2.mem_toFinset]
    exact ⟨fun ⟨⟨hnd, hV⟩, hd⟩ ↦ ⟨hnd, fun v hv ↦ ⟨hV v hv, hd v hv⟩⟩,
      fun ⟨hnd, h⟩ ↦ ⟨⟨hnd, fun v hv ↦ (h v hv).1⟩, fun v hv ↦ (h v hv).2⟩⟩
  have hsub : e.toFinset ⊆ V := fun x hx ↦ (mem_pairsOn.mp he).2 x (Sym2.mem_toFinset.mp hx)
  rw [heq, card_pairsOn, Finset.card_sdiff_of_subset hsub, card_toFinset_of_mem_pairsOn he]

/-- For fixed `v ∈ V` and `e ∈ pairsOn V` with `v ∈ e`, the other endpoint lies in `V.erase v`. -/
private theorem exists_other_endpoint {n : ℕ} {V : Finset (Fin n)} {v : Fin n}
    {e : Sym2 (Fin n)} (he : e ∈ pairsOn V) (hv : v ∈ e) :
    ∃ u ∈ V.erase v, e = s(v, u) := by
  rw [mem_pairsOn] at he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at he; rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, Finset.mem_erase.mpr ⟨Ne.symm he.1, he.2 b (Sym2.mem_mk_right _ _)⟩, rfl⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨he.1, he.2 a (Sym2.mem_mk_left _ _)⟩, Sym2.eq_swap⟩

/-- Pairs in `pairsOn V` containing a fixed vertex `v ∈ V` have cardinality `V.card - 1`. -/
private theorem card_pairsOn_inc {n : ℕ} (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V) :
    ((pairsOn V).filter (fun e ↦ v ∈ e)).card = V.card - 1 := by
  rw [← Finset.card_erase_of_mem hv]; symm
  refine Finset.card_bij (fun u _ ↦ s(v, u)) ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_erase] at hu
    simp only [Finset.mem_filter, mem_pairsOn, Sym2.mk_isDiag_iff, Sym2.mem_iff, true_or, and_true]
    exact ⟨Ne.symm hu.1, fun w hw ↦ hw.elim (fun h ↦ h ▸ hv) (fun h ↦ h ▸ hu.2)⟩
  · intro u₁ hu₁ u₂ hu₂ h; rw [Sym2.eq_iff] at h; rw [Finset.mem_erase] at hu₁ hu₂
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
    · rfl
    · exact absurd h1.symm hu₂.1
  · intro e he; rw [Finset.mem_filter] at he
    rcases exists_other_endpoint he.1 he.2 with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

/-- Sum over `Finset.univ.filter (fun e : E ↦ p e.1)` equals sum over `E.filter p`. -/
private theorem sum_subtype_filter {α : Type*} (E : Finset α)
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : E ↦ p e.1), f e.1 = ∑ e ∈ E.filter p, f e :=
  Finset.sum_bij (fun e _ ↦ e.1)
    (fun e he ↦ Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Cardinality of `Finset.univ.filter (fun e : E ↦ p e.1)` equals `(E.filter p).card`. -/
private theorem card_subtype_filter {α : Type*} (E : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : E ↦ p e.1)).card = (E.filter p).card := by
  have h := sum_subtype_filter E p (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact_mod_cast h

/-- Number of edges in `E ⊆ pairsOn V` disjoint from `e ∈ E` equals `(E ∩ disjointPairs).card`. -/
private theorem card_filter_disjoint_eq_inter {n : ℕ} (V : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (hEV : E ⊆ pairsOn V) (e : E) :
    (Finset.univ.filter (fun f : E ↦ ∀ v ∈ f.1, v ∉ e.1)).card =
      (E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e.1)).card := by
  rw [card_subtype_filter E (fun f ↦ ∀ v ∈ f, v ∉ e.1), card_filter_eq_inter_of_subset hEV]

/-- Real cast of `k.choose 2`: `(k.choose 2 : ℝ) = k * (k - 1) / 2` for `1 ≤ k`. -/
private theorem choose_two_cast {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hmul : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hR := congrArg (fun t : ℕ ↦ (t : ℝ)) hmul
  push_cast [Nat.cast_sub hk] at hR; linarith

/-- Nonemptiness of subtype incidence filter equals nonemptiness of `E.filter (v ∈ ·)`. -/
private theorem nonempty_subtype_inc_iff {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    (Finset.univ.filter (fun e : E ↦ v ∈ e.1)).Nonempty ↔ (E.filter (fun e ↦ v ∈ e)).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_subtype_filter E (fun e ↦ v ∈ e)]

/-- When `e = s(v, u)` with `u ≠ v`, `otherInc E v e` is `E.filter (fun f ↦ v ∉ f ∧ u ∈ f)`. -/
private theorem otherInc_eq_filter {n : ℕ} (E : Finset (Sym2 (Fin n))) {v u : Fin n}
    {e : Sym2 (Fin n)} (he : e = s(v, u)) (huv : u ≠ v) :
    otherInc E v e = E.filter (fun f ↦ v ∉ f ∧ u ∈ f) := by
  ext f; simp only [otherInc, Finset.mem_filter, he, Sym2.mem_iff]
  exact ⟨fun ⟨hf, hnv, _, hw, hne', hwf⟩ ↦
      hw.elim (fun h ↦ absurd h hne') (fun h ↦ ⟨hf, hnv, h ▸ hwf⟩),
    fun ⟨hf, hnv, huf⟩ ↦ ⟨hf, hnv, u, Or.inr rfl, huv, huf⟩⟩

/-- When `e = s(v, u)` with `u ≠ v`, filtering `E'` for edges hitting `e \ {v}` picks `u ∈ f`. -/
private theorem filter_other_eq_mem {n : ℕ} (E' : Finset (Sym2 (Fin n))) {v u : Fin n}
    {e : Sym2 (Fin n)} (he : e = s(v, u)) (huv : u ≠ v) :
    E'.filter (fun f ↦ ∃ w ∈ e, w ≠ v ∧ w ∈ f) = E'.filter (fun f ↦ u ∈ f) := by
  ext f; simp only [Finset.mem_filter, he, Sym2.mem_iff]
  exact ⟨fun ⟨hf, _, hw, hne', hwf⟩ ↦ hw.elim (fun h ↦ absurd h hne') (fun h ↦ ⟨hf, h ▸ hwf⟩),
    fun ⟨hf, huf⟩ ↦ ⟨hf, u, Or.inr rfl, huv, huf⟩⟩

/-! ### 1. Exact GREEDY One-Step Expectation -/

/-- Exact one-step edge expectation for GREEDY (`\eqref{eqn:trend1}`, `main.tex:323-334`). -/
theorem greedyStepAvg_id {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q)) (m : ℕ)
    (hV : 2 ≤ V.card) (hm1 : 1 ≤ m) (hm2 : m ≤ V.card.choose 2) (hC : 1 ≤ C.card) :
    greedyStepAvg V C m (fun k ↦ (k : ℝ)) =
      ((m : ℝ) - 1 - 4 * ((m : ℝ) - 1) / ((V.card : ℝ) + 1)) * (1 - 1 / (C.card : ℝ)) := by
  rw [greedyStepAvg_def]; dsimp only
  set P := (pairsOn V).powersetCard m
  have hPcard : P.card = (V.card.choose 2).choose m := card_powersetCard_pairsOn V m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ E ∈ P,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (E.card : ℝ)⁻¹ * ∑ e : E, (survCard c e : ℝ) =
      ((m : ℝ)⁻¹ * ∑ e ∈ E, ((E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card : ℝ)) *
        (1 - 1 / (C.card : ℝ)) := fun E hE ↦ by
    have hE' := Finset.mem_powersetCard.mp hE; rw [hE'.2, avg_swap]
    have hcol : ∀ e : E, (C.card ^ m : ℝ)⁻¹ * ∑ c : E → C, (survCard c e : ℝ) =
        ((E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e.1)).card : ℝ) *
          (1 - 1 / (C.card : ℝ)) := fun e ↦ by
      rw [← hE'.2, colorAvg_surviving E C e hC, card_filter_disjoint_eq_inter V E hE'.1 e]
    simp_rw [hcol, ← Finset.sum_mul, ← mul_assoc]; congr 2
    exact Finset.sum_coe_sort E
      (fun e ↦ ((E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card : ℝ))
  dsimp only [survCard] at hinner
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← mul_assoc]; congr 1
  have hdisj_ne : ∀ e f : Sym2 (Fin n), (∀ v ∈ f, v ∉ e) → e ≠ f := by
    rintro e f h rfl
    induction e using Sym2.ind with
    | _ a b => exact h a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
  have hdouble : ∑ E ∈ P, ∑ e ∈ E, (E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card =
      if m = 1 then 0 else
        V.card.choose 2 * (V.card - 2).choose 2 * (V.card.choose 2 - 2).choose (m - 2) := by
    have hstep1 : ∑ E ∈ P, ∑ e ∈ E, (E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card =
        ∑ e ∈ pairsOn V, ∑ f ∈ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e),
          (P.filter (fun E ↦ ({e, f} : Finset (Sym2 (Fin n))) ⊆ E)).card := by
      have h1 : ∀ E ∈ P, ∑ e ∈ E, (E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card =
          ∑ e ∈ pairsOn V, ∑ f ∈ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e),
            if ({e, f} : Finset (Sym2 (Fin n))) ⊆ E then 1 else 0 := fun E hE ↦ by
        rw [← Finset.sum_subset (Finset.mem_powersetCard.mp hE).1 (fun e _ heE ↦
          Finset.sum_eq_zero fun f _ ↦ ite_eq_right_iff.mpr fun hsub ↦
            absurd (hsub (Finset.mem_insert_self e {f})) heE)]
        refine Finset.sum_congr rfl fun e he ↦ ?_; rw [← Finset.card_filter]; congr 1; ext f
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]; tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
    rw [hstep1]; split_ifs with hm1eq
    · subst hm1eq; refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun f hf ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro E hE hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (hdisj_ne e f (Finset.mem_filter.mp hf).2),
        (Finset.mem_powersetCard.mp hE).2] at hle; omega
    · have hterm : ∀ e ∈ pairsOn V, ∀ f ∈ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e),
          (P.filter (fun E ↦ ({e, f} : Finset (Sym2 (Fin n))) ⊆ E)).card =
            (V.card.choose 2 - 2).choose (m - 2) := fun e he f hf ↦ by
        have hsub : ({e, f} : Finset (Sym2 (Fin n))) ⊆ pairsOn V :=
          Finset.insert_subset_iff.mpr
            ⟨he, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hf).1⟩
        have h2 := Finset.card_pair (hdisj_ne e f (Finset.mem_filter.mp hf).2)
        rw [card_powersetCard_filter_subset (pairsOn V) {e, f} m hsub (by omega), card_pairsOn, h2]
      calc _ = ∑ e ∈ pairsOn V, (V.card - 2).choose 2 * (V.card.choose 2 - 2).choose (m - 2) :=
            Finset.sum_congr rfl fun e he ↦ by
              rw [Finset.sum_congr rfl fun f hf ↦ hterm e he f hf, Finset.sum_const,
                card_pairsOn_disjoint V e he, smul_eq_mul]
        _ = _ := by rw [Finset.sum_const, card_pairsOn, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, show (∑ E ∈ P, ∑ e ∈ E,
      ((E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card : ℝ)) =
      ((∑ E ∈ P, ∑ e ∈ E, (E ∩ (pairsOn V).filter (fun f ↦ ∀ v ∈ f, v ∉ e)).card : ℕ) : ℝ) by
    push_cast; rfl, hdouble]
  split_ifs with hm1eq
  · subst hm1eq; simp
  · have hV3 : 3 ≤ V.card := by
      by_contra hlt; have hV2 : V.card = 2 := by omega
      rw [hV2] at hm2; norm_num [Nat.choose] at hm2; omega
    have hcho_id : (V.card.choose 2).choose m * m * (m - 1) =
        V.card.choose 2 * (V.card.choose 2 - 1) * (V.card.choose 2 - 2).choose (m - 2) := by
      have h1 := mul_choose_eq_mul_choose_pred (by omega : 1 ≤ V.card.choose 2) hm1
      have h2 := mul_choose_eq_mul_choose_pred (by omega : 1 ≤ V.card.choose 2 - 1)
        (by omega : 1 ≤ m - 1); simp only [Nat.sub_sub] at h2
      calc _ = (m * (V.card.choose 2).choose m) * (m - 1) := by ring
        _ = V.card.choose 2 * ((m - 1) * (V.card.choose 2 - 1).choose (m - 1)) := by rw [h1]; ring
        _ = _ := by rw [h2]; ring
    have hcho_idR : ((V.card.choose 2).choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) =
        (V.card.choose 2 : ℝ) * ((V.card.choose 2 : ℝ) - 1) *
          (((V.card.choose 2 - 2).choose (m - 2) : ℕ) : ℝ) := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ)) hcho_id
      push_cast [Nat.cast_sub hm1, Nat.cast_sub (by omega : 1 ≤ V.card.choose 2)] at h; exact h
    have hcV := choose_two_cast (by omega : 1 ≤ V.card)
    have hcV2 : (((V.card - 2).choose 2 : ℕ) : ℝ) =
        ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) / 2 := by
      rw [choose_two_cast (by omega : 1 ≤ V.card - 2), Nat.cast_sub (by omega : 2 ≤ V.card)]
      push_cast; ring
    have hV2pos : (0 : ℝ) < (V.card : ℝ) - 2 := by
      have : (3 : ℝ) ≤ V.card := by exact_mod_cast hV3
      linarith
    have hcsub : (V.card.choose 2 : ℝ) - 1 = ((V.card : ℝ) + 1) * ((V.card : ℝ) - 2) / 2 := by
      rw [hcV]; ring
    rw [hPcard]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne', hm0,
      show (V.card : ℝ) + 1 ≠ 0 by positivity]
    have hratio : (((V.card - 2).choose 2 : ℕ) : ℝ) * ((V.card : ℝ) + 1) =
        ((V.card.choose 2 : ℝ) - 1) * ((V.card : ℝ) - 3) := by rw [hcV2, hcsub]; ring
    apply mul_right_cancel₀ (show (V.card.choose 2 : ℝ) - 1 ≠ 0 by rw [hcsub]; positivity)
    linear_combination -((V.card : ℝ) + 1) * (((V.card - 2).choose 2 : ℕ) : ℝ) * hcho_idR +
      (((V.card.choose 2).choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1)) * hratio

/-! ### 2. Exact MODIFIED GREEDY One-Step Expectations -/

/-- For `v ∈ V`, `E ∈ (pairsOn V).powersetCard m` has no edge incident to `v` iff
`E ∈ (pairsOn (V.erase v)).powersetCard m`. -/
private theorem filter_no_inc_eq_powersetCard_erase {n : ℕ} (V : Finset (Fin n)) (v : Fin n)
    (m : ℕ) :
    ((pairsOn V).powersetCard m).filter (fun E ↦ ¬ (E.filter (fun e ↦ v ∈ e)).Nonempty) =
      (pairsOn (V.erase v)).powersetCard m := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.Nonempty, not_exists, not_and]
  constructor
  · rintro ⟨⟨hEV, hcard⟩, hno⟩
    refine ⟨fun e he ↦ ?_, hcard⟩
    have hmem := mem_pairsOn.mp (hEV he)
    exact mem_pairsOn.mpr
      ⟨hmem.1, fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ hno e he (h ▸ hw), hmem.2 w hw⟩⟩
  · rintro ⟨hEV, hcard⟩
    refine ⟨⟨fun e he ↦ ?_, hcard⟩, fun e he hv ↦
      (Finset.mem_erase.mp ((mem_pairsOn.mp (hEV he)).2 v hv)).1 rfl⟩
    have hmem := mem_pairsOn.mp (hEV he)
    exact mem_pairsOn.mpr ⟨hmem.1, fun w hw ↦ (Finset.mem_erase.mp (hmem.2 w hw)).2⟩

/-- Number of `E ∈ (pairsOn V).powersetCard m` with no edge incident to `v ∈ V`. -/
private theorem card_isolated_at {n : ℕ} (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V) (m : ℕ) :
    (((pairsOn V).powersetCard m).filter
      (fun E ↦ ¬ (E.filter (fun e ↦ v ∈ e)).Nonempty)).card =
      ((V.card - 1).choose 2).choose m := by
  rw [filter_no_inc_eq_powersetCard_erase, Finset.card_powersetCard, card_pairsOn,
    Finset.card_erase_of_mem hv]

/-- Handshaking lemma on `E ⊆ pairsOn V`: `∑ v ∈ V, (E.filter (v ∈ ·)).card = 2 * E.card`. -/
private theorem sum_degree_eq_two_mul_card {n : ℕ} (V : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (hEV : E ⊆ pairsOn V) :
    ∑ v ∈ V, (E.filter (fun e ↦ v ∈ e)).card = 2 * E.card := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have h2 : ∀ e ∈ E, (∑ v ∈ V, if v ∈ e then 1 else 0) = 2 := fun e he ↦ by
    rw [← Finset.card_filter]
    have heq : V.filter (fun v ↦ v ∈ e) = e.toFinset := by
      ext v; simp only [Finset.mem_filter, Sym2.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨(mem_pairsOn.mp (hEV he)).2 v hv, hv⟩⟩
    rw [heq, card_toFinset_of_mem_pairsOn (hEV he)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact one-step vertex expectation for MODIFIED GREEDY
(`\eqref{eqn:ntrend}`, `main.tex:626`). -/
theorem modGreedyStepAvg_verts {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q)) (m : ℕ)
    (hV : 2 ≤ V.card) (hm2 : m ≤ V.card.choose 2) (hC : 1 ≤ C.card) :
    modGreedyStepAvg V C m (fun ν' _ ↦ (ν' : ℝ)) = (V.card : ℝ) - 2 + isoProb V.card m := by
  rw [modGreedyStepAvg_def, isoProb_def]; dsimp only
  set P := (pairsOn V).powersetCard m
  have hPcard : P.card = (V.card.choose 2).choose m := card_powersetCard_pairsOn V m
  have hPne : (P.card : ℝ) ≠ 0 := hPcard ▸ Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne'
  have hVne : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEstep : ∀ E ∈ P,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ _ : E → C, (V.card : ℝ)⁻¹ * ∑ v ∈ V,
        (if (Finset.univ.filter (fun e : E ↦ v ∈ e.1)).Nonempty then
          ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ)⁻¹ *
            ∑ _ ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1), ((V.card - 2 : ℕ) : ℝ)
        else ((V.card - 1 : ℕ) : ℝ)) =
      ((V.card : ℝ) - 2) + (V.card : ℝ)⁻¹ * ∑ v ∈ V,
        if ¬ (E.filter (fun e ↦ v ∈ e)).Nonempty then (1 : ℝ) else 0 := fun E _ ↦ by
    rw [avg_colorings_const E C hC,
      Finset.sum_congr rfl fun v _ ↦ (show _ = ((V.card : ℝ) - 2) +
          (if ¬ (E.filter (fun e ↦ v ∈ e)).Nonempty then (1 : ℝ) else 0) by
        simp only [nonempty_subtype_inc_iff]
        by_cases hne : (E.filter (fun e ↦ v ∈ e)).Nonempty
        · simp only [hne, ↓reduceIte, not_true_eq_false, add_zero]
          have hpos : ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ) ≠ 0 := by
            rw [card_subtype_filter E (fun e ↦ v ∈ e)]
            exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
          rw [avg_const _ hpos, Nat.cast_sub hV]; norm_num
        · simp only [hne, ↓reduceIte, not_false_eq_true, Nat.cast_sub (by omega : 1 ≤ V.card)]
          push_cast; ring),
      Finset.sum_add_distrib, mul_add, avg_const V hVne]
  rw [Finset.sum_congr rfl hEstep, Finset.sum_add_distrib, mul_add, avg_const P hPne]; congr 1
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun v hv ↦ by
      rw [Finset.sum_boole, card_isolated_at V v hv m],
    Finset.sum_const, nsmul_eq_mul, hPcard]; field_simp [hVne, hPne]

/-- Partition of `E` relative to an edge `e = s(v, u) ∈ E`. -/
private theorem card_disjoint_add_inc_add_other {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (v u : Fin n) (e : E) (he : e.1 = s(v, u)) :
    (Finset.univ.filter (fun f : E ↦ ∀ w ∈ f.1, w ∉ e.1)).card +
      (E.filter (fun f ↦ v ∈ f)).card + (E.filter (fun f ↦ v ∉ f ∧ u ∈ f)).card = E.card := by
  rw [card_subtype_filter E (fun f ↦ ∀ w ∈ f, w ∉ e.1), show E.filter (fun f ↦ ∀ w ∈ f, w ∉ e.1) =
      E.filter (fun f ↦ v ∉ f ∧ u ∉ f) by
    ext f; simp only [Finset.mem_filter, he, Sym2.mem_iff]
    exact ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun hv ↦ h v hv (Or.inl rfl), fun hu ↦ h u hu (Or.inr rfl)⟩,
      fun ⟨hf, hnv, hnu⟩ ↦
        ⟨hf, fun w hw hw' ↦ hw'.elim (fun h ↦ hnv (h ▸ hw)) (fun h ↦ hnu (h ▸ hw))⟩⟩]
  have h1 := Finset.card_filter_add_card_filter_not (s := E.filter (fun f ↦ v ∉ f))
    (p := fun f ↦ u ∈ f)
  simp only [Finset.filter_filter] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := E) (p := fun f ↦ v ∈ f)
  linarith

/-- Decomposition of a sum over `E ∈ (pairsOn V).powersetCard m` by splitting `E` into edges
incident to `v` and edges in `pairsOn (V.erase v)`. -/
private theorem sum_powersetCard_split_vertex {n : ℕ} (V : Finset (Fin n)) (v : Fin n) (m : ℕ)
    (g : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → ℝ) :
    ∑ E ∈ (pairsOn V).powersetCard m, g (E.filter (fun e ↦ v ∈ e)) (E.filter (fun e ↦ v ∉ e)) =
    ∑ S ∈ ((pairsOn V).filter (fun e ↦ v ∈ e)).powerset,
      ∑ E' ∈ (pairsOn (V.erase v)).powersetCard (m - S.card), if S.card ≤ m then g S E' else 0 := by
  set Iv := (pairsOn V).filter (fun e ↦ v ∈ e); set Jv := pairsOn (V.erase v)
  have hdisj : Disjoint Iv Jv := Finset.disjoint_left.mpr fun e heI heJ ↦
    (Finset.mem_erase.mp ((mem_pairsOn.mp heJ).2 v (Finset.mem_filter.mp heI).2)).1 rfl
  have hmap : ∀ E ∈ (pairsOn V).powersetCard m, E.filter (fun e ↦ v ∈ e) ∈ Iv.powerset :=
    fun E hE ↦ Finset.mem_powerset.mpr fun e he ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hE).1 (Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [Finset.mem_powerset] at hS
  by_cases hSm : S.card ≤ m
  · simp only [hSm, ↓reduceIte]
    refine Finset.sum_bij (fun E _ ↦ E.filter (fun e ↦ v ∉ e)) ?_ ?_ ?_
      (fun E hE ↦ by rw [(Finset.mem_filter.mp hE).2])
    · intro E hE; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE ⊢
      refine ⟨fun e he ↦ ?_, ?_⟩
      · rw [Finset.mem_filter] at he; have hmem := mem_pairsOn.mp (hE.1.1 he.1)
        exact mem_pairsOn.mpr
          ⟨hmem.1, fun w hw ↦ Finset.mem_erase.mpr ⟨fun h ↦ he.2 (h ▸ hw), hmem.2 w hw⟩⟩
      · have htot := Finset.card_filter_add_card_filter_not (s := E) (p := fun e ↦ v ∈ e)
        rw [hE.2, hE.1.2] at htot; omega
    · intro E₁ hE₁ E₂ hE₂ h
      have h1 : E₁ = E₁.filter (fun e ↦ v ∈ e) ∪ E₁.filter (fun e ↦ v ∉ e) := by ext e; simp; tauto
      have h2 : E₂ = E₂.filter (fun e ↦ v ∈ e) ∪ E₂.filter (fun e ↦ v ∉ e) := by ext e; simp; tauto
      rw [h1, h2, (Finset.mem_filter.mp hE₁).2, (Finset.mem_filter.mp hE₂).2, h]
    · intro E' hE'; rw [Finset.mem_powersetCard] at hE'
      have hd : Disjoint S E' := Disjoint.mono hS hE'.1 hdisj
      have hnv : ∀ e ∈ E', v ∉ e := fun e he hv ↦
        (Finset.mem_erase.mp ((mem_pairsOn.mp (hE'.1 he)).2 v hv)).1 rfl
      have hfilt1 : (S ∪ E').filter (fun e ↦ v ∈ e) = S := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h, hv⟩ ↦ h.elim id (fun h' ↦ absurd hv (hnv e h')),
          fun h ↦ ⟨Or.inl h, (Finset.mem_filter.mp (hS h)).2⟩⟩
      have hfilt2 : (S ∪ E').filter (fun e ↦ v ∉ e) = E' := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨h, hv⟩ ↦ h.elim (fun h' ↦ absurd (Finset.mem_filter.mp (hS h')).2 hv) id,
          fun h ↦ ⟨Or.inr h, hnv e h⟩⟩
      refine ⟨S ∪ E', ?_, hfilt2⟩; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.union_subset (hS.trans (Finset.filter_subset _ _)) (fun e he ↦ ?_),
        by rw [Finset.card_union_of_disjoint hd, hE'.2, add_comm, Nat.sub_add_cancel hSm]⟩, hfilt1⟩
      have hmem := mem_pairsOn.mp (hE'.1 he)
      exact mem_pairsOn.mpr ⟨hmem.1, fun w hw ↦ (Finset.mem_erase.mp (hmem.2 w hw)).2⟩
  · simp only [hSm, ↓reduceIte, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun E hE ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE
    have hle : S.card ≤ E.card := by rw [← hE.2]; exact Finset.card_filter_le E _
    rw [hE.1.2] at hle; exact absurd hle hSm

/-- Condition a sum of `otherInc E v e` functionals on the incident edge set `S` at `v`. -/
private theorem sum_otherInc_split {n : ℕ} (V : Finset (Fin n)) (v : Fin n) (m : ℕ) (φ : ℕ → ℝ) :
    ∑ E ∈ (pairsOn V).powersetCard m,
      (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
        ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ *
          ∑ e ∈ E.filter (fun e ↦ v ∈ e), φ (otherInc E v e).card else 0) =
    ∑ S ∈ ((pairsOn V).filter (fun e ↦ v ∈ e)).powerset,
      if S.card ≤ m ∧ S.Nonempty then (S.card : ℝ)⁻¹ * ∑ e ∈ S,
        ∑ E' ∈ (pairsOn (V.erase v)).powersetCard (m - S.card),
          φ (E'.filter (fun f ↦ ∃ w ∈ e, w ≠ v ∧ w ∈ f)).card else 0 := by
  let g : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → ℝ := fun S E' ↦
    if S.Nonempty then (S.card : ℝ)⁻¹ * ∑ e ∈ S,
      φ (E'.filter (fun f ↦ ∃ w ∈ e, w ≠ v ∧ w ∈ f)).card else 0
  rw [Finset.sum_congr rfl fun E _ ↦ (show _ = g (E.filter (fun e ↦ v ∈ e))
        (E.filter (fun e ↦ v ∉ e)) by
      dsimp only [g]; split_ifs
      · congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
          congr 2; ext f; simp [otherInc, Finset.mem_filter, and_assoc]
      · rfl),
    sum_powersetCard_split_vertex V v m g]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; dsimp only [g]
  by_cases hSm : S.card ≤ m
  · by_cases hSne : S.Nonempty
    · simp only [hSm, hSne, and_self, ↓reduceIte, ← Finset.mul_sum]; rw [Finset.sum_comm]
    · simp [hSm, hSne]
  · simp [hSm]

/-- Sum of `|(E'.filter (u ∈ ·))|` over `E' ∈ (pairsOn (V.erase v)).powersetCard r`. -/
private theorem sum_other_degree_eq {n : ℕ} (V : Finset (Fin n)) (v u : Fin n)
    (hv : v ∈ V) (hu : u ∈ V.erase v) (hV : 3 ≤ V.card) (r : ℕ) :
    ∑ E' ∈ (pairsOn (V.erase v)).powersetCard r, ((E'.filter (fun f ↦ u ∈ f)).card : ℝ) =
      (((pairsOn (V.erase v)).powersetCard r).card : ℝ) * (2 * (r : ℝ) / ((V.card : ℝ) - 1)) := by
  set Jv := pairsOn (V.erase v); set Su := Jv.filter (fun f ↦ u ∈ f)
  have hJv_card : Jv.card = (V.card - 1).choose 2 := by
    rw [card_pairsOn, Finset.card_erase_of_mem hv]
  have hSu_card : Su.card = V.card - 2 := by
    rw [card_pairsOn_inc (V.erase v) u hu, Finset.card_erase_of_mem hv]; omega
  rw [Finset.sum_congr rfl fun E' hE' ↦ by
    rw [card_filter_eq_inter_of_subset (Finset.mem_powersetCard.mp hE').1]]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hrle : r ≤ Jv.card
    · have havg := avg_powersetCard_inter Jv Su r (Finset.filter_subset _ _) (by omega)
        (by omega) hrle
      have hPne : ((Jv.powersetCard r).card : ℝ) ≠ 0 := by
        rw [Finset.card_powersetCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hrle).ne'
      rw [show ∑ E' ∈ Jv.powersetCard r, ((E' ∩ Su).card : ℝ) =
          ((Jv.powersetCard r).card : ℝ) * ((Su.card : ℝ) * (r : ℝ) / (Jv.card : ℝ)) by
        rw [← havg, ← mul_assoc, mul_inv_cancel₀ hPne, one_mul]]; congr 1
      have hcho : (Jv.card : ℝ) = ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) / 2 := by
        rw [hJv_card, choose_two_cast (by omega : 1 ≤ V.card - 1),
          Nat.cast_sub (by omega : 1 ≤ V.card)]; push_cast; ring
      have hSuR : (Su.card : ℝ) = (V.card : ℝ) - 2 := by
        rw [hSu_card, Nat.cast_sub (by omega : 2 ≤ V.card)]; push_cast; ring
      have hV3 : (3 : ℝ) ≤ V.card := by exact_mod_cast hV
      rw [hSuR, hcho]; field_simp [show (V.card : ℝ) - 1 ≠ 0 by linarith,
        show (V.card : ℝ) - 2 ≠ 0 by linarith]
    · simp [Finset.powersetCard_eq_empty.mpr (by omega : Jv.card < r)]

/-- Exact one-step edge expectation for MODIFIED GREEDY
(`\eqref{eqn:mtrend}`, `main.tex:627`). -/
theorem modGreedyStepAvg_edges {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q)) (m : ℕ)
    (hV : 3 ≤ V.card) (hm2 : m ≤ V.card.choose 2) (hC : 1 ≤ C.card) :
    let p₀ := isoProb V.card m
    let lam := 2 * (m : ℝ) / (V.card : ℝ)
    modGreedyStepAvg V C m (fun _ μ' ↦ (μ' : ℝ)) =
      (m : ℝ) -
        (lam + (2 * (m : ℝ) / ((V.card : ℝ) - 1)) * (1 - p₀) -
          2 * lam / ((V.card : ℝ) - 1)) * (1 - 1 / (C.card : ℝ)) -
        ((m : ℝ) / (C.card : ℝ)) * (1 - p₀) := by
  dsimp only; rw [modGreedyStepAvg_def, isoProb_def]; dsimp only
  set P := (pairsOn V).powersetCard m
  set p₀ : ℝ := (((V.card - 1).choose 2).choose m : ℝ) / ((V.card.choose 2).choose m : ℝ)
  set lam : ℝ := 2 * (m : ℝ) / (V.card : ℝ)
  have hPcard : P.card = (V.card.choose 2).choose m := card_powersetCard_pairsOn V m
  have hPne : (P.card : ℝ) ≠ 0 := hPcard ▸ Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne'
  have hVne : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcolAvg : ∀ E ∈ P,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (V.card : ℝ)⁻¹ * ∑ v ∈ V,
        (if (Finset.univ.filter (fun e : E ↦ v ∈ e.1)).Nonempty then
          ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ)⁻¹ *
            ∑ e ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1), (survCard c e : ℝ)
        else (E.card : ℝ)) =
      (V.card : ℝ)⁻¹ * ∑ v ∈ V, let Sv := E.filter (fun e ↦ v ∈ e)
        if Sv.Nonempty then ((m : ℝ) - (Sv.card : ℝ) -
          (Sv.card : ℝ)⁻¹ * ∑ e ∈ Sv, ((otherInc E v e).card : ℝ)) * (1 - 1 / (C.card : ℝ))
        else (m : ℝ) := by
    intro E hE; have hE' := Finset.mem_powersetCard.mp hE
    rw [avg_swap]; congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only
    simp only [nonempty_subtype_inc_iff]
    by_cases hne : (E.filter (fun e ↦ v ∈ e)).Nonempty
    · simp only [hne, ↓reduceIte]; rw [avg_swap]
      have hterm : ∀ e ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1),
          (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (survCard c e : ℝ) =
          ((m : ℝ) - ((E.filter (fun f ↦ v ∈ f)).card : ℝ) - ((otherInc E v e.1).card : ℝ)) *
            (1 - 1 / (C.card : ℝ)) := by
        intro e he; rw [Finset.mem_filter] at he; rw [colorAvg_surviving E C e hC]; congr 1
        rcases exists_other_endpoint (hE'.1 e.2) he.2 with ⟨u, hu, he_eq⟩
        have hpart := card_disjoint_add_inc_add_other E v u e he_eq
        rw [hE'.2, ← otherInc_eq_filter E he_eq (Finset.mem_erase.mp hu).1] at hpart
        have hR : ((Finset.univ.filter (fun f : E ↦ ∀ w ∈ f.1, w ∉ e.1)).card : ℝ) +
            ((E.filter (fun f ↦ v ∈ f)).card : ℝ) + ((otherInc E v e.1).card : ℝ) = (m : ℝ) := by
          exact_mod_cast hpart
        linarith
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mul_assoc]; congr 1
      rw [card_subtype_filter E (fun e ↦ v ∈ e), sum_subtype_filter E (fun e ↦ v ∈ e) (fun e ↦
        (m : ℝ) - ((E.filter (fun f ↦ v ∈ f)).card : ℝ) - ((otherInc E v e).card : ℝ)),
        Finset.sum_sub_distrib, mul_sub,
        avg_const _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')]
    · simp only [hne, ↓reduceIte]; rw [avg_colorings_const E C hC, hE'.2]
  dsimp only [survCard] at hcolAvg
  rw [Finset.sum_congr rfl hcolAvg, ← Finset.mul_sum, Finset.sum_comm]
  have hfixed_v : ∀ v ∈ V,
      ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
          ((m : ℝ) - ((E.filter (fun e ↦ v ∈ e)).card : ℝ) -
            ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ *
              ∑ e ∈ E.filter (fun e ↦ v ∈ e), ((otherInc E v e).card : ℝ)) * (1 - 1 / (C.card : ℝ))
        else (m : ℝ)) =
      (P.card : ℝ) * ((m : ℝ) - ((m : ℝ) / (C.card : ℝ)) * (1 - p₀) -
          (2 * (m : ℝ) / ((V.card : ℝ) - 1)) * (1 - p₀) * (1 - 1 / (C.card : ℝ))) -
        (1 - 2 / ((V.card : ℝ) - 1)) * (1 - 1 / (C.card : ℝ)) *
          ∑ E ∈ P, ((E.filter (fun e ↦ v ∈ e)).card : ℝ) := fun v hv ↦ by
    have hother :
        ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
            ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ *
              ∑ e ∈ E.filter (fun e ↦ v ∈ e), ((otherInc E v e).card : ℝ) else 0) =
        ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
            2 * ((m : ℝ) - ((E.filter (fun e ↦ v ∈ e)).card : ℝ)) / ((V.card : ℝ) - 1) else 0) := by
      let gR : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → ℝ := fun S _ ↦
        if S.Nonempty then 2 * ((m : ℝ) - (S.card : ℝ)) / ((V.card : ℝ) - 1) else 0
      rw [sum_otherInc_split V v m (fun t ↦ (t : ℝ)),
        show _ = ∑ E ∈ (pairsOn V).powersetCard m,
          gR (E.filter (fun e ↦ v ∈ e)) (E.filter (fun e ↦ v ∉ e)) from rfl,
        sum_powersetCard_split_vertex V v m gR]
      refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [Finset.mem_powerset] at hS
      by_cases hSm : S.card ≤ m
      · by_cases hSne : S.Nonempty
        · simp only [hSm, hSne, and_self, ↓reduceIte, gR]
          rw [Finset.sum_congr rfl fun e he ↦ by
              have hmem := Finset.mem_filter.mp (hS he)
              rcases exists_other_endpoint hmem.1 hmem.2 with ⟨u, hu, he_eq⟩
              simp_rw [filter_other_eq_mem _ he_eq (Finset.mem_erase.mp hu).1]
              rw [sum_other_degree_eq V v u hv hu hV (m - S.card), Nat.cast_sub hSm],
            avg_const S (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'),
            Finset.sum_const, nsmul_eq_mul]
        · simp [hSm, hSne, gR]
      · simp [hSm, gR]
    have hzero : ∀ E : Finset (Sym2 (Fin n)), ¬ (E.filter (fun e ↦ v ∈ e)).Nonempty →
        ((E.filter (fun e ↦ v ∈ e)).card : ℝ) = 0 := fun E h ↦ by
      rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h), Nat.cast_zero]
    rw [Finset.sum_congr rfl fun E _ ↦ (show _ = (m : ℝ) -
          ((m : ℝ) / (C.card : ℝ)) * (if (E.filter (fun e ↦ v ∈ e)).Nonempty then (1 : ℝ) else 0) -
          (1 - 1 / (C.card : ℝ)) * ((E.filter (fun e ↦ v ∈ e)).card : ℝ) -
          (1 - 1 / (C.card : ℝ)) * (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
            ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ *
              ∑ e ∈ E.filter (fun e ↦ v ∈ e), ((otherInc E v e).card : ℝ) else 0) by
        by_cases hne : (E.filter (fun e ↦ v ∈ e)).Nonempty
        · simp only [hne, ↓reduceIte]; ring
        · simp only [hne, ↓reduceIte, hzero E hne]; ring),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hother]
    have hsplit : ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
          2 * ((m : ℝ) - ((E.filter (fun e ↦ v ∈ e)).card : ℝ)) / ((V.card : ℝ) - 1) else 0) =
        (2 * (m : ℝ) / ((V.card : ℝ) - 1)) *
          ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then (1 : ℝ) else 0) -
        (2 / ((V.card : ℝ) - 1)) * ∑ E ∈ P, ((E.filter (fun e ↦ v ∈ e)).card : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      by_cases hne : (E.filter (fun e ↦ v ∈ e)).Nonempty
      · simp only [hne, ↓reduceIte]; ring
      · simp only [hne, ↓reduceIte, hzero E hne]; ring
    have hnoniso : ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then (1 : ℝ) else 0) =
        (P.card : ℝ) * (1 - p₀) := by
      have hcast : ((P.filter (fun E ↦ (E.filter (fun e ↦ v ∈ e)).Nonempty)).card : ℝ) +
          (((V.card - 1).choose 2).choose m : ℝ) = (P.card : ℝ) := by
        rw [← card_isolated_at V v hv m]
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := P)
          (p := fun E ↦ (E.filter (fun e ↦ v ∈ e)).Nonempty)
      rw [Finset.sum_boole]; simp only [p₀]; rw [hPcard] at hcast ⊢
      field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne']; linarith
    rw [hsplit, hnoniso, Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hfixed_v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun E hE ↦ (show _ = 2 * (m : ℝ) by
      have hE' := Finset.mem_powersetCard.mp hE
      have := sum_degree_eq_two_mul_card V E hE'.1; rw [hE'.2] at this; exact_mod_cast this),
    Finset.sum_const, nsmul_eq_mul]
  simp only [lam, p₀]; field_simp [hPne, hVne]; ring

/-! ### 3. Isolated-Vertex Exponential Approximation -/

/-- Product representation of `isoProb ν m` for `m ≤ (ν - 1).choose 2`. -/
private theorem isoProb_eq_prod {ν m : ℕ} (hν : 2 ≤ ν) (hm : m ≤ (ν - 1).choose 2) :
    isoProb ν m =
      ∏ i ∈ Finset.range m, (1 - ((ν - 1 : ℕ) : ℝ) / (((ν.choose 2 : ℕ) : ℝ) - (i : ℝ))) := by
  have hcho_add : (ν - 1).choose 2 + (ν - 1) = ν.choose 2 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : ν ≠ 0) with ⟨k, rfl⟩
    simp [Nat.choose_succ_succ, add_comm]
  induction m with
  | zero => simp [isoProb_def]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), isoProb_def, isoProb_def]
    have hstep1R : (((ν - 1).choose 2).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        (((ν - 1).choose 2).choose r : ℝ) * (((ν - 1).choose 2 : ℝ) - (r : ℝ)) := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.choose_succ_right_eq ((ν - 1).choose 2) r)
      push_cast [Nat.cast_sub (by omega : r ≤ (ν - 1).choose 2)] at h; exact h
    have hstep2R : ((ν.choose 2).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        ((ν.choose 2).choose r : ℝ) * ((ν.choose 2 : ℝ) - (r : ℝ)) := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (Nat.choose_succ_right_eq (ν.choose 2) r)
      push_cast [Nat.cast_sub (by omega : r ≤ ν.choose 2)] at h; exact h
    have hdiff : ((ν.choose 2 : ℝ) - (r : ℝ)) - ((ν - 1 : ℕ) : ℝ) =
        ((ν - 1).choose 2 : ℝ) - (r : ℝ) := by
      have h := congrArg (fun k : ℕ ↦ (k : ℝ)) hcho_add; push_cast at h; linarith
    have hden3 : (ν.choose 2 : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (ν.choose 2 : ℝ) := by exact_mod_cast (by omega : r < ν.choose 2)
      linarith
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r + 1 ≤ ν.choose 2)).ne',
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : r ≤ ν.choose 2)).ne', hden3]
    apply mul_right_cancel₀ (by positivity : (r : ℝ) + 1 ≠ 0)
    linear_combination ((ν.choose 2).choose r : ℝ) * ((ν.choose 2 : ℝ) - (r : ℝ)) * hstep1R -
      (((ν - 1).choose 2).choose r : ℝ) * (((ν - 1).choose 2 : ℝ) - (r : ℝ)) * hstep2R -
      (((ν - 1).choose 2).choose r : ℝ) * ((ν.choose 2).choose (r + 1) : ℝ) * ((r : ℝ) + 1) * hdiff

/-- Elementary Lipschitz bound `|exp a - exp b| ≤ |a - b|` for `a, b ≤ 0`. -/
private theorem abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)), abs_of_nonpos (sub_nonpos.mpr hle)]
  have h1 : 1 + (a - b) ≤ Real.exp (a - b) := by simpa [add_comm] using Real.add_one_le_exp (a - b)
  have h2 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  have h3 : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have h4 : 0 ≤ 1 - Real.exp (a - b) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : a - b ≤ 0)]
  nlinarith

/-- Elementary logarithm bound `0 ≤ -log (1 - u) - u ≤ 2 * u ^ 2` for `u ≤ 1 / 2`. -/
private theorem neg_log_one_sub_bounds {u : ℝ} (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 - u := by linarith
  refine ⟨by linarith [Real.log_le_sub_one_of_pos hpos], ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h
  have hdiv : (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) := by field_simp [hpos.ne']; ring
  have hle : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg u]
  linarith

/-- Explicit exponential approximation for the isolated-vertex probability `isoProb ν m`
(`main.tex:605-612`). -/
theorem abs_isoProb_sub_exp_le {ν m : ℕ} (hν : 8 ≤ ν) (hm : 4 * m ≤ ν * (ν - 1)) :
    |isoProb ν m - Real.exp (-(2 * (m : ℝ) / (ν : ℝ)))| ≤
      32 * (m : ℝ) / (ν : ℝ) ^ 2 + 4 * (m : ℝ) ^ 2 / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := by
  have hcho_mul : 2 * ν.choose 2 = ν * (ν - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ν).two_dvd
  have hchoR : (ν.choose 2 : ℝ) = (ν : ℝ) * ((ν : ℝ) - 1) / 2 := choose_two_cast (by omega)
  have hm_pred : m ≤ (ν - 1).choose 2 := by
    have hcho_add : (ν - 1).choose 2 + (ν - 1) = ν.choose 2 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : ν ≠ 0) with ⟨k, rfl⟩
      simp [Nat.choose_succ_succ, add_comm]
    have : 4 * (ν - 1) ≤ ν * (ν - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [isoProb_eq_prod (by omega) hm_pred]
  set u : ℕ → ℝ := fun i ↦ ((ν - 1 : ℕ) : ℝ) / (((ν.choose 2 : ℕ) : ℝ) - (i : ℝ))
  have hνpos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  have hν8 : (8 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hν1pos : (0 : ℝ) < (ν : ℝ) - 1 := by linarith
  have hmR : 4 * (m : ℝ) ≤ (ν : ℝ) * ((ν : ℝ) - 1) := by
    have h : ((4 * m : ℕ) : ℝ) ≤ ((ν * (ν - 1) : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ ν)] at h; exact h
  have hu_bounds : ∀ i ∈ Finset.range m, 0 ≤ u i ∧ u i ≤ 4 / (ν : ℝ) ∧ u i ≤ 1 / 2 ∧
      0 ≤ u i - 2 / (ν : ℝ) ∧ u i - 2 / (ν : ℝ) ≤ 8 * (i : ℝ) / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := by
    intro i hi; rw [Finset.mem_range] at hi
    have hiR : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.le
    have hden_ge : (ν : ℝ) * ((ν : ℝ) - 1) / 4 ≤ (ν.choose 2 : ℝ) - (i : ℝ) := by
      rw [hchoR]; linarith
    have hden_pos : 0 < (ν.choose 2 : ℝ) - (i : ℝ) := by
      linarith [show 0 < (ν : ℝ) * ((ν : ℝ) - 1) / 4 by positivity]
    have hnum : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ ν)]; norm_num
    have hu4 : u i ≤ 4 / (ν : ℝ) := by
      dsimp only [u]; rw [hnum, div_le_div_iff₀ hden_pos hνpos]; nlinarith
    have hdiff_eq : u i - 2 / (ν : ℝ) = ((ν : ℝ) - 1) * (i : ℝ) /
        (((ν.choose 2 : ℝ) - (i : ℝ)) * ((ν : ℝ) * ((ν : ℝ) - 1) / 2)) := by
      dsimp only [u]; rw [hnum]
      field_simp [hden_pos.ne', hνpos.ne', show (ν : ℝ) * ((ν : ℝ) - 1) / 2 ≠ 0 by positivity]
      rw [hchoR]; ring
    refine ⟨by dsimp only [u]; positivity, hu4,
      hu4.trans (by rw [div_le_div_iff₀ hνpos (by norm_num : (0 : ℝ) < 2)]; linarith),
      by rw [hdiff_eq]; positivity, ?_⟩
    rw [hdiff_eq]
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ((ν : ℝ) - 1) * (i : ℝ))
      (by positivity : 0 < ((ν : ℝ) * ((ν : ℝ) - 1) / 4) * ((ν : ℝ) * ((ν : ℝ) - 1) / 2))
      (mul_le_mul_of_nonneg_right hden_ge (by positivity))
    have h2 : ((ν : ℝ) - 1) * (i : ℝ) /
          (((ν : ℝ) * ((ν : ℝ) - 1) / 4) * ((ν : ℝ) * ((ν : ℝ) - 1) / 2)) =
        8 * (i : ℝ) / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := by field_simp [hνpos.ne', hν1pos.ne']; ring
    linarith
  rw [show ∏ i ∈ Finset.range m, (1 - u i) = Real.exp (∑ i ∈ Finset.range m, Real.log (1 - u i)) by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi ↦
      (Real.exp_log (by linarith [(hu_bounds i hi).2.2.1])).symm]
  refine (abs_exp_sub_exp_le_of_nonpos (Finset.sum_nonpos fun i hi ↦ by
      have hb := hu_bounds i hi; linarith [(neg_log_one_sub_bounds hb.2.2.1).1])
    (neg_nonpos.mpr (by positivity))).trans ?_
  rw [show -(2 * (m : ℝ) / (ν : ℝ)) = ∑ _ ∈ Finset.range m, -(2 / (ν : ℝ)) by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring, ← Finset.sum_sub_distrib]
  have hterm_abs : ∀ i ∈ Finset.range m, |Real.log (1 - u i) - -(2 / (ν : ℝ))| ≤
      32 / (ν : ℝ) ^ 2 + 8 * (i : ℝ) / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := fun i hi ↦ by
    have hb := hu_bounds i hi; have hlog := neg_log_one_sub_bounds hb.2.2.1
    rw [abs_of_nonpos (by linarith)]
    have hsq : 2 * u i ^ 2 ≤ 32 / (ν : ℝ) ^ 2 := by
      have h1 : u i ^ 2 ≤ (4 / (ν : ℝ)) ^ 2 := by nlinarith [hb.1, hb.2.1]
      have h2 : 2 * (4 / (ν : ℝ)) ^ 2 = 32 / (ν : ℝ) ^ 2 := by ring
      linarith
    linarith [hlog.2, hb.2.2.2.2]
  calc _ ≤ ∑ i ∈ Finset.range m, |Real.log (1 - u i) - -(2 / (ν : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, (32 / (ν : ℝ) ^ 2 + 8 * (i : ℝ) / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1))) :=
        Finset.sum_le_sum hterm_abs
    _ = 32 * (m : ℝ) / (ν : ℝ) ^ 2 +
          8 * (∑ i ∈ Finset.range m, (i : ℝ)) / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum]; ring
    _ ≤ 32 * (m : ℝ) / (ν : ℝ) ^ 2 + 4 * (m : ℝ) ^ 2 / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) := by
        have hnat : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
          simpa [mul_comm] using Finset.sum_range_id_mul_two m
        have hR := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat; push_cast at hR
        have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hmul : 8 * (∑ i ∈ Finset.range m, (i : ℝ)) ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
        gcongr

/-! ### 4. One-Step Tail Bounds -/

/-- Surviving edges are at most `E.card`, so `|survCard c e - m| = m - survCard c e`. -/
private theorem survCard_le_and_abs {n q : ℕ} {E : Finset (Sym2 (Fin n))} {C : Finset (Fin q)}
    {m : ℕ} (hEm : E.card = m) (c : E → C) (e : E) :
    survCard c e ≤ m ∧ |(survCard c e : ℝ) - (m : ℝ)| = (m : ℝ) - (survCard c e : ℝ) := by
  have hle : survCard c e ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset E)
      (fun f : E ↦ (∀ w ∈ f.1, w ∉ e.1) ∧ c f ≠ c e)
    rw [Finset.card_univ, Fintype.card_coe, hEm] at this; exact this
  refine ⟨hle, ?_⟩
  rw [abs_of_nonpos (by linarith [show (survCard c e : ℝ) ≤ (m : ℝ) by exact_mod_cast hle])]; ring

/-- Upper bound `C(a, k) ≤ (a * e / k) ^ k` for `1 ≤ k`. -/
private theorem choose_le_pow_exp (a k : ℕ) (hk : 1 ≤ k) :
    (a.choose k : ℝ) ≤ ((a : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  have h1 : (a.choose k : ℝ) * (k.factorial : ℝ) ≤ (a : ℝ) ^ k := by
    have : a.choose k * k.factorial ≤ a ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow a k
    exact_mod_cast this
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)) (k + 1)
    have hterm := Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at hsum
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkpos k)]
  calc (a.choose k : ℝ) * (k : ℝ) ^ k ≤ ((a : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hfac).mpr h1) (by positivity)
    _ = (a : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ (a : ℝ) ^ k * (Real.exp 1) ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Hypergeometric `k`-th binomial moment bound on `U.powersetCard r`. -/
private theorem sum_powersetCard_filter_choose_le {α : Type*}
    (U : Finset α) (p : α → Prop) [DecidablePred p] (r k : ℕ) (hk1 : 1 ≤ k) (hkU : k < U.card) :
    ∑ E ∈ U.powersetCard r, ((E.filter p).card.choose k : ℝ) ≤
      ((U.powersetCard r).card : ℝ) *
        ((((U.filter p).card : ℝ) * (r : ℝ) * Real.exp 1) /
          ((k : ℝ) * ((U.card : ℝ) - (k : ℝ)))) ^ k := by
  classical
  set S := U.filter p
  rw [Finset.sum_congr rfl fun E hE ↦ by
    rw [card_filter_eq_inter_of_subset (Finset.mem_powersetCard.mp hE).1]]
  have hden_pos : (0 : ℝ) < (U.card : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (U.card : ℝ) := by exact_mod_cast hkU
    linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hkr : k ≤ r
  · by_cases hrU : r ≤ U.card
    · rw [← Nat.cast_sum, sum_powersetCard_choose_inter U S r k (Finset.filter_subset _ _) hkr,
        Nat.cast_mul, Finset.card_powersetCard]
      have hmulR : (U.card.choose r : ℝ) * (r.choose k : ℝ) =
          (U.card.choose k : ℝ) * (((U.card - k).choose (r - k) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := U.card) hkr
      have hUr_pos : (0 : ℝ) < (U.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrU
      have hUk : (U.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkU.le).ne'
      have hratio : (((U.card - k).choose (r - k) : ℕ) : ℝ) / (U.card.choose r : ℝ) ≤
          ((r : ℝ) / ((U.card : ℝ) - (k : ℝ))) ^ k := by
        have heq : (((U.card - k).choose (r - k) : ℕ) : ℝ) / (U.card.choose r : ℝ) =
            (r.descFactorial k : ℝ) / (U.card.descFactorial k : ℝ) := by
          have hd1 : (r.descFactorial k : ℝ) = (k.factorial : ℝ) * (r.choose k : ℝ) := by
            exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r k
          have hd2 : (U.card.descFactorial k : ℝ) = (k.factorial : ℝ) * (U.card.choose k : ℝ) := by
            exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose U.card k
          rw [hd1, hd2]; field_simp [hUr_pos.ne', hUk,
            Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']; linarith
        rw [heq, div_pow]
        have hbot_nat : (U.card - k) ^ k ≤ U.card.descFactorial k := by
          rw [Nat.descFactorial_eq_prod_range]
          calc (U.card - k) ^ k = ∏ _ ∈ Finset.range k, (U.card - k) := by
                rw [Finset.prod_const, Finset.card_range]
            _ ≤ ∏ i ∈ Finset.range k, (U.card - i) :=
                Finset.prod_le_prod fun i hi ↦ Nat.sub_le_sub_left (Finset.mem_range.mp hi).le _
        have hbot : ((U.card : ℝ) - (k : ℝ)) ^ k ≤ (U.card.descFactorial k : ℝ) := by
          have hle : (((U.card - k) ^ k : ℕ) : ℝ) ≤ (U.card.descFactorial k : ℝ) := by
            exact_mod_cast hbot_nat
          push_cast [Nat.cast_sub hkU.le] at hle; exact hle
        exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.descFactorial_le_pow r k)
          (pow_pos hden_pos k) hbot
      rw [show (S.card.choose k : ℝ) * (((U.card - k).choose (r - k) : ℕ) : ℝ) =
          (U.card.choose r : ℝ) * ((S.card.choose k : ℝ) *
            ((((U.card - k).choose (r - k) : ℕ) : ℝ) / (U.card.choose r : ℝ))) by
        field_simp [hUr_pos.ne']]
      refine mul_le_mul_of_nonneg_left ?_ hUr_pos.le
      calc _ ≤ ((S.card : ℝ) * Real.exp 1 / (k : ℝ)) ^ k *
              ((r : ℝ) / ((U.card : ℝ) - (k : ℝ))) ^ k :=
            mul_le_mul (choose_le_pow_exp S.card k hk1) hratio (by positivity) (by positivity)
        _ = (((S.card : ℝ) * (r : ℝ) * Real.exp 1) / ((k : ℝ) * ((U.card : ℝ) - (k : ℝ)))) ^ k := by
            rw [← mul_pow]; congr 1; field_simp [hkpos.ne', hden_pos.ne']
    · simp [Finset.powersetCard_eq_empty.mpr (by omega : U.card < r)]
  · rw [Finset.sum_eq_zero fun E hE ↦ by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := E) (s₂ := U.filter p))
      rw [(Finset.mem_powersetCard.mp hE).2] at hle
      rw [Nat.choose_eq_zero_of_lt (by omega : (E ∩ U.filter p).card < k), Nat.cast_zero]]
    positivity

/-- Uniform coloring `k`-th binomial moment bound for edges sharing `c e`. -/
private theorem colorAvg_choose_same_le {n q k : ℕ} (E : Finset (Sym2 (Fin n)))
    (C : Finset (Fin q)) (e : E) (hC : 1 ≤ C.card) (hk : 1 ≤ k) :
    (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, ((sameColCard c e).choose k : ℝ) ≤
      (((E.card : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k := by
  have hrew : ∀ c : E → C, ((sameColCard c e).choose k : ℝ) =
      ∑ A ∈ (Finset.univ.erase e).powersetCard k, if ∀ f ∈ A, c f = c e then (1 : ℝ) else 0 := by
    intro c; rw [sameColCard, ← Finset.card_powersetCard]
    have heq : (Finset.univ.filter (fun f : E ↦ f ≠ e ∧ c f = c e)).powersetCard k =
        ((Finset.univ.erase e).powersetCard k).filter (fun A ↦ ∀ f ∈ A, c f = c e) := by
      ext A; simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff,
        Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun x hx ↦ (h1 hx).1, h2⟩, fun x hx ↦ (h1 hx).2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun x hx ↦ ⟨h1 hx, h3 x hx⟩, h2⟩⟩
    rw [heq, Finset.sum_boole]
  simp_rw [hrew]; rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ A ∈ (Finset.univ.erase e).powersetCard k,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (if ∀ f ∈ A, c f = c e then (1 : ℝ) else 0) =
        ((C.card : ℝ)⁻¹) ^ k := fun A hA ↦ by
    rw [Finset.mem_powersetCard] at hA
    have heA : e ∉ A := fun h ↦ (Finset.mem_erase.mp (hA.1 h)).1 rfl
    have hkE : k ≤ E.card := by
      have := Finset.card_le_card hA.1
      rw [hA.2, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ,
        Fintype.card_coe] at this; omega
    rw [Finset.sum_boole, card_colorings_eq_on E C e A heA, hA.2]
    have hpow : (C.card : ℝ) ^ E.card = (C.card : ℝ) ^ (E.card - k) * (C.card : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkE]
    push_cast; rw [hpow, inv_pow]; field_simp [Nat.cast_ne_zero.mpr (by omega : C.card ≠ 0)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  calc (((E.card - 1).choose k : ℕ) : ℝ) * ((C.card : ℝ)⁻¹) ^ k
      ≤ (E.card.choose k : ℝ) * ((C.card : ℝ)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le _ 1))
          (by positivity)
    _ ≤ ((E.card : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * ((C.card : ℝ)⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (choose_le_pow_exp E.card k hk) (by positivity)
    _ = (((E.card : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k := by
        rw [← mul_pow]; congr 1; ring

/-- Monotonicity helper: `((a * (r : ℝ) * e) / (k * d)) ^ k ≤ ((a * (m : ℝ) * e) / (k * d)) ^ k`. -/
private theorem tail_base_mono {a d : ℝ} {r m k : ℕ} (ha : 0 ≤ a) (hrm : r ≤ m) (hk : 1 ≤ k)
    (hd : 0 < d) :
    ((a * (r : ℝ) * Real.exp 1) / ((k : ℝ) * d)) ^ k ≤
      ((a * (m : ℝ) * Real.exp 1) / ((k : ℝ) * d)) ^ k := by
  have hden : 0 < (k : ℝ) * d := mul_pos (by exact_mod_cast (by omega : 0 < k)) hd
  refine pow_le_pow_left₀ (div_nonneg (by positivity) hden.le) ?_ k
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hrm) ha)
      (Real.exp_pos 1).le) hden.le

/-- Edges disjoint from `e` that fail `c f ≠ c e` are a subset of `sameColCard c e`. -/
private theorem card_disjoint_sub_surv_le_sameCol {n q : ℕ} {E : Finset (Sym2 (Fin n))}
    {C : Finset (Fin q)} (c : E → C) (e : E) :
    (Finset.univ.filter (fun f : E ↦ ∀ w ∈ f.1, w ∉ e.1)).card - survCard c e ≤
      sameColCard c e := by
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun f : E ↦ ∀ w ∈ f.1, w ∉ e.1)) (p := fun f : E ↦ c f ≠ c e)
  simp only [Finset.filter_filter, not_not] at hcomp
  have hsub : Finset.univ.filter (fun f : E ↦ (∀ w ∈ f.1, w ∉ e.1) ∧ c f = c e) ⊆
      Finset.univ.filter (fun f : E ↦ f ≠ e ∧ c f = c e) := fun f hf ↦ by
    rw [Finset.mem_filter] at hf ⊢; refine ⟨Finset.mem_univ _, fun hEq ↦ ?_, hf.2.2⟩
    subst hEq; rcases f with ⟨fv, _⟩
    induction fv using Sym2.ind with
    | _ a b => exact hf.2.1 a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
  have := Finset.card_le_card hsub; dsimp only [survCard, sameColCard]; omega

/-- If `k ≤ x ∨ k ≤ y ∨ k ≤ z`, then `1 ≤ C(x, k) + C(y, k) + C(z, k)`. -/
private theorem one_le_choose_add_three {x y z k : ℕ} (h : k ≤ x ∨ k ≤ y ∨ k ≤ z) :
    (1 : ℝ) ≤ (x.choose k : ℝ) + (y.choose k : ℝ) + (z.choose k : ℝ) := by
  have hpos : ∀ t, k ≤ t → (1 : ℝ) ≤ (t.choose k : ℝ) := fun _ ht ↦ by
    exact_mod_cast Nat.choose_pos ht
  have hx : (0 : ℝ) ≤ (x.choose k : ℝ) := by positivity
  have hy : (0 : ℝ) ≤ (y.choose k : ℝ) := by positivity
  have hz : (0 : ℝ) ≤ (z.choose k : ℝ) := by positivity
  rcases h with h1 | h2 | h3 <;> linarith [hpos _ ‹_›]

/-- One-step tail bound for GREEDY edge count (`\eqref{eqn:gamma}`, `main.tex:383-389`). -/
theorem greedyStepAvg_tail_le {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m k : ℕ) (φ : ℝ) (hV : 3 ≤ V.card) (hm1 : 1 ≤ m) (hm2 : m ≤ V.card.choose 2)
    (hC : 1 ≤ C.card) (hk1 : 1 ≤ k) (hφ : (3 * k : ℝ) ≤ φ)
    (hk2 : k + 1 < V.card.choose 2) :
    greedyStepAvg V C m (fun μ' ↦ if φ < |(μ' : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      2 * ((((V.card - 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
        ((k : ℝ) * (((V.card.choose 2 : ℕ) : ℝ) - 1 - (k : ℝ)))) ^ k +
      (((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k := by
  rw [greedyStepAvg_def]; dsimp only
  set P := (pairsOn V).powersetCard m
  set B : ℝ := ((((V.card - 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
    ((k : ℝ) * (((V.card.choose 2 : ℕ) : ℝ) - 1 - (k : ℝ)))) ^ k
  set Bc : ℝ := (((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k
  have hPcard : P.card = (V.card.choose 2).choose m := card_powersetCard_pairsOn V m
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by rw [hPcard]; exact_mod_cast Nat.choose_pos hm2
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hind : ∀ E ∈ P, ∀ c : E → C, ∀ e : E,
      (if φ < |(survCard c e : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      (∑ u ∈ e.1.toFinset, (((E.erase e.1).filter (fun f ↦ u ∈ f)).card.choose k : ℝ)) +
        ((sameColCard c e).choose k : ℝ) := fun E hE c e ↦ by
    have hE' := Finset.mem_powersetCard.mp hE
    split_ifs with hlt
    · obtain ⟨hle_m, habs⟩ := survCard_le_and_abs hE'.2 c e; rw [habs] at hlt
      have h3k : 3 * k < m - survCard c e := by
        have : (3 * k : ℝ) < ((m - survCard c e : ℕ) : ℝ) := by rw [Nat.cast_sub hle_m]; linarith
        exact_mod_cast this
      obtain ⟨a, b, hab, heq⟩ : ∃ a b, a ≠ b ∧ e.1 = s(a, b) := by
        rcases e with ⟨ev, hev⟩; have hnd := (mem_pairsOn.mp (hE'.1 hev)).1
        induction ev using Sym2.ind with
        | _ a b => exact ⟨a, b, fun h ↦ hnd (Sym2.mk_isDiag_iff.mpr h), rfl⟩
      have hpart := card_disjoint_add_inc_add_other E a b e heq; rw [hE'.2] at hpart
      have hcol := card_disjoint_sub_surv_le_sameCol c e
      have hda : (E.filter (fun f ↦ a ∈ f)).card ≤
          1 + ((E.erase e.1).filter (fun f ↦ a ∈ f)).card := by
        have hsub : E.filter (fun f ↦ a ∈ f) ⊆
            insert e.1 ((E.erase e.1).filter (fun f ↦ a ∈ f)) := fun f hf ↦ by
          rw [Finset.mem_filter] at hf; rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
          by_cases hfe : f = e.1 <;> [exact Or.inl hfe; exact Or.inr ⟨⟨hfe, hf.1⟩, hf.2⟩]
        exact (Finset.card_le_card hsub).trans
          (by have := Finset.card_insert_le e.1 ((E.erase e.1).filter (fun f ↦ a ∈ f)); omega)
      have hdb : (E.filter (fun f ↦ a ∉ f ∧ b ∈ f)).card ≤
          ((E.erase e.1).filter (fun f ↦ b ∈ f)).card :=
        Finset.card_le_card fun f hf ↦ by
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ hf.2.1 (h ▸ heq ▸ Sym2.mem_mk_left a b), hf.1⟩, hf.2.2⟩
      rw [heq, Sym2.toFinset_mk_eq, Finset.sum_pair hab, ← heq]
      exact one_le_choose_add_three (by omega)
    · positivity
  have hEbound : ∀ E ∈ P,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (E.card : ℝ)⁻¹ * ∑ e : E,
        (if φ < |(survCard c e : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      ((m : ℝ)⁻¹ * ∑ e ∈ E, ∑ u ∈ e.toFinset,
        (((E.erase e).filter (fun f ↦ u ∈ f)).card.choose k : ℝ)) + Bc := fun E hE ↦ by
    have hE' := Finset.mem_powersetCard.mp hE
    have hle := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (E → C))) ↦
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset E)) ↦ hind E hE c e)
        (by positivity : (0 : ℝ) ≤ (E.card : ℝ)⁻¹)
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]
    rw [avg_colorings_const E C hC, hE'.2, Finset.sum_coe_sort E
      (fun e ↦ ∑ u ∈ e.toFinset, (((E.erase e).filter (fun f ↦ u ∈ f)).card.choose k : ℝ))]
    refine add_le_add le_rfl ?_; rw [avg_swap]
    calc _ ≤ (m : ℝ)⁻¹ * ∑ _ : E, Bc :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ by
            simpa [hE'.2, Bc] using colorAvg_choose_same_le E C e hC hk1) (by positivity)
      _ = Bc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hE'.2, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
  refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEbound) (by positivity)).trans (by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
      avg_const P hPpos.ne'])).trans (add_le_add ?_ le_rfl)
  have hswap : ∑ E ∈ P, ∑ e ∈ E, ∑ u ∈ e.toFinset,
        (((E.erase e).filter (fun f ↦ u ∈ f)).card.choose k : ℝ) =
      ∑ e ∈ pairsOn V, ∑ E' ∈ ((pairsOn V).erase e).powersetCard (m - 1),
        ∑ u ∈ e.toFinset, ((E'.filter (fun f ↦ u ∈ f)).card.choose k : ℝ) := by
    have h1 : ∀ E ∈ P, ∑ e ∈ E, ∑ u ∈ e.toFinset,
          (((E.erase e).filter (fun f ↦ u ∈ f)).card.choose k : ℝ) =
        ∑ e ∈ pairsOn V, if e ∈ E then
          ∑ u ∈ e.toFinset, (((E.erase e).filter (fun f ↦ u ∈ f)).card.choose k : ℝ) else 0 :=
      fun E hE ↦ by
        rw [← Finset.sum_subset (Finset.mem_powersetCard.mp hE).1 (fun _ _ h ↦ by simp [h])]
        exact Finset.sum_congr rfl fun _ he ↦ by simp [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun E _ ↦ E.erase e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro E hE; dsimp only [P] at hE
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hE ⊢
      exact ⟨Finset.erase_subset_erase e hE.1.1, by rw [Finset.card_erase_of_mem hE.2, hE.1.2]⟩
    · intro E₁ hE₁ E₂ hE₂ h
      rw [← Finset.insert_erase (Finset.mem_filter.mp hE₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hE₂).2, h]
    · intro E' hE'; rw [Finset.mem_powersetCard] at hE'
      have heE' : e ∉ E' := fun h ↦ (Finset.mem_erase.mp (hE'.1 h)).1 rfl
      refine ⟨insert e E', ?_, Finset.erase_insert heE'⟩
      dsimp only [P]; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset he (hE'.1.trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem heE', hE'.2, Nat.sub_add_cancel hm1]⟩,
        Finset.mem_insert_self e E'⟩
  rw [hswap]
  have he_bound : ∀ e ∈ pairsOn V,
      ∑ E' ∈ ((pairsOn V).erase e).powersetCard (m - 1),
        ∑ u ∈ e.toFinset, ((E'.filter (fun f ↦ u ∈ f)).card.choose k : ℝ) ≤
      (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) * (2 * B) := fun e he ↦ by
    rw [Finset.sum_comm]; set Ue := (pairsOn V).erase e
    have hUe_card : Ue.card = V.card.choose 2 - 1 := by
      rw [Finset.card_erase_of_mem he, card_pairsOn]
    have hden_sub : (0 : ℝ) < ((V.card.choose 2 : ℕ) : ℝ) - 1 - (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) < ((V.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      push_cast at this; linarith
    have hu_bound : ∀ u ∈ e.toFinset,
        ∑ E' ∈ Ue.powersetCard (m - 1), ((E'.filter (fun f ↦ u ∈ f)).card.choose k : ℝ) ≤
          (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) * B := fun u hu ↦ by
      have huV : u ∈ V := (mem_pairsOn.mp he).2 u (Sym2.mem_toFinset.mp hu)
      have hSu_card : (Ue.filter (fun f ↦ u ∈ f)).card = V.card - 2 := by
        have h1 : Ue.filter (fun f ↦ u ∈ f) = ((pairsOn V).filter (fun f ↦ u ∈ f)).erase e := by
          ext f; simp only [Ue, Finset.mem_filter, Finset.mem_erase]; tauto
        have hmem : e ∈ (pairsOn V).filter (fun f ↦ u ∈ f) :=
          Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hu⟩
        rw [h1, Finset.card_erase_of_mem hmem, card_pairsOn_inc V u huV]; omega
      refine (sum_powersetCard_filter_choose_le Ue (fun f ↦ u ∈ f) (m - 1) k hk1
        (by omega)).trans ?_
      rw [Finset.card_powersetCard, hUe_card, hSu_card,
        Nat.cast_sub (by omega : 1 ≤ V.card.choose 2)]; push_cast
      exact mul_le_mul_of_nonneg_left
        (tail_base_mono (by positivity) (Nat.sub_le m 1) hk1 hden_sub) (by positivity)
    calc _ ≤ ∑ _ ∈ e.toFinset, (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) * B :=
          Finset.sum_le_sum hu_bound
      _ = (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) * (2 * B) := by
          rw [Finset.sum_const, card_toFinset_of_mem_pairsOn he, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ (P.card : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ _ ∈ pairsOn V,
          (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) * (2 * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_bound) (by positivity)
    _ = ((P.card : ℝ)⁻¹ * (m : ℝ)⁻¹ *
          ((V.card.choose 2 : ℝ) * (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ))) *
            (2 * B) := by rw [Finset.sum_const, card_pairsOn, nsmul_eq_mul]; ring
    _ = 2 * B := by
        have habs : (m : ℝ) * ((V.card.choose 2).choose m : ℝ) =
            (V.card.choose 2 : ℝ) * (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast mul_choose_eq_mul_choose_pred (by omega : 1 ≤ V.card.choose 2) hm1
        rw [show (P.card : ℝ)⁻¹ * (m : ℝ)⁻¹ *
            ((V.card.choose 2 : ℝ) * (((V.card.choose 2 - 1).choose (m - 1) : ℕ) : ℝ)) = 1 by
          rw [hPcard]; field_simp [show ((V.card.choose 2).choose m : ℝ) ≠ 0 by
            rw [← hPcard]; exact hPpos.ne', hmpos.ne']; linarith, one_mul]

/-- One-step vertex-count tail bound for MODIFIED GREEDY (`|ν' - ν| ≤ 2` deterministically). -/
theorem modGreedyStepAvg_verts_tail_zero {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m : ℕ) (φ : ℝ) (hV : 2 ≤ V.card) (hφ : 2 ≤ φ) :
    modGreedyStepAvg V C m
      (fun ν' _ ↦ if φ < |(ν' : ℝ) - (V.card : ℝ)| then (1 : ℝ) else 0) = 0 := by
  rw [modGreedyStepAvg_def]; dsimp only
  have h1 : ¬ (φ < |((V.card - 2 : ℕ) : ℝ) - (V.card : ℝ)|) := by
    rw [Nat.cast_sub hV]; push_cast; rw [sub_sub_cancel_left, abs_neg]; norm_num; linarith
  have h2 : ¬ (φ < |((V.card - 1 : ℕ) : ℝ) - (V.card : ℝ)|) := by
    rw [Nat.cast_sub (by omega : 1 ≤ V.card)]; push_cast
    rw [sub_sub_cancel_left, abs_neg]; norm_num; linarith
  simp [h1, h2]

/-- One-step tail bound for MODIFIED GREEDY edge count (`main.tex:677`). -/
theorem modGreedyStepAvg_tail_le {n q : ℕ} (V : Finset (Fin n)) (C : Finset (Fin q))
    (m k : ℕ) (φ : ℝ) (hV : 4 ≤ V.card) (hm2 : m ≤ V.card.choose 2)
    (hC : 1 ≤ C.card) (hk1 : 1 ≤ k) (hφ : (3 * k : ℝ) ≤ φ)
    (hk2 : k < (V.card - 1).choose 2) :
    modGreedyStepAvg V C m (fun _ μ' ↦ if φ < |(μ' : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      ((((V.card - 1 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
        ((k : ℝ) * (((V.card.choose 2 : ℕ) : ℝ) - (k : ℝ)))) ^ k +
      ((((V.card - 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
        ((k : ℝ) * ((((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ)))) ^ k +
      (((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k := by
  rw [modGreedyStepAvg_def]; dsimp only
  set P := (pairsOn V).powersetCard m
  set B1 : ℝ := ((((V.card - 1 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
    ((k : ℝ) * (((V.card.choose 2 : ℕ) : ℝ) - (k : ℝ)))) ^ k
  set B2 : ℝ := ((((V.card - 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
    ((k : ℝ) * ((((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ)))) ^ k
  set Bc : ℝ := (((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))) ^ k
  have hPcard : P.card = (V.card.choose 2).choose m := card_powersetCard_pairsOn V m
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by rw [hPcard]; exact_mod_cast Nat.choose_pos hm2
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
  have hcho_lt : (V.card - 1).choose 2 < V.card.choose 2 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : V.card ≠ 0) with ⟨r, hr⟩
    rw [hr]; simp [Nat.choose_succ_succ]; omega
  have hind : ∀ E ∈ P, ∀ c : E → C, ∀ v ∈ V, ∀ e ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1),
      (if φ < |(survCard c e : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      ((E.filter (fun f ↦ v ∈ f)).card.choose k : ℝ) +
        ((otherInc E v e.1).card.choose k : ℝ) + ((sameColCard c e).choose k : ℝ) := by
    intro E hE c v _ e he; have hE' := Finset.mem_powersetCard.mp hE; rw [Finset.mem_filter] at he
    split_ifs with hlt
    · obtain ⟨hle_m, habs⟩ := survCard_le_and_abs hE'.2 c e; rw [habs] at hlt
      have h3k : 3 * k < m - survCard c e := by
        have : (3 * k : ℝ) < ((m - survCard c e : ℕ) : ℝ) := by rw [Nat.cast_sub hle_m]; linarith
        exact_mod_cast this
      rcases exists_other_endpoint (hE'.1 e.2) he.2 with ⟨u, hu, he_eq⟩
      have hpart := card_disjoint_add_inc_add_other E v u e he_eq
      rw [hE'.2, ← otherInc_eq_filter E he_eq (Finset.mem_erase.mp hu).1] at hpart
      have hcol := card_disjoint_sub_surv_le_sameCol c e
      exact one_le_choose_add_three (by omega)
    · positivity
  have hEstep : ∀ E ∈ P,
      (C.card ^ E.card : ℝ)⁻¹ * ∑ c : E → C, (V.card : ℝ)⁻¹ * ∑ v ∈ V,
        (if (Finset.univ.filter (fun e : E ↦ v ∈ e.1)).Nonempty then
          ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ)⁻¹ *
            ∑ e ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1),
              (if φ < |(survCard c e : ℝ) - (m : ℝ)| then (1 : ℝ) else 0)
        else if φ < |(E.card : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      (V.card : ℝ)⁻¹ * ∑ v ∈ V, (((E.filter (fun f ↦ v ∈ f)).card.choose k : ℝ) +
        (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
          ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ * ∑ e ∈ E.filter (fun e ↦ v ∈ e),
            ((otherInc E v e).card.choose k : ℝ) else 0) + Bc) := fun E hE ↦ by
    have hE' := Finset.mem_powersetCard.mp hE; rw [avg_swap]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ ?_) (by positivity)
    simp only [nonempty_subtype_inc_iff]
    by_cases hne : (E.filter (fun e ↦ v ∈ e)).Nonempty
    · simp only [hne, ↓reduceIte]
      have hle := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (E → C))) ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ hind E hE c v hv e he)
          (by positivity : (0 : ℝ) ≤ ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ)⁻¹)
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]
      rw [avg_colorings_const E C hC, avg_colorings_const E C hC]
      have hsub_ne : ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ) ≠ 0 := by
        rw [card_subtype_filter E (fun e ↦ v ∈ e)]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      rw [avg_const _ hsub_ne, card_subtype_filter E (fun e ↦ v ∈ e),
        sum_subtype_filter E (fun e ↦ v ∈ e) (fun e ↦ ((otherInc E v e).card.choose k : ℝ))]
      gcongr; rw [← card_subtype_filter E (fun e ↦ v ∈ e), avg_swap]
      calc _ ≤ ((Finset.univ.filter (fun e : E ↦ v ∈ e.1)).card : ℝ)⁻¹ *
              ∑ _ ∈ Finset.univ.filter (fun e : E ↦ v ∈ e.1), Bc :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ by
              simpa [hE'.2, Bc] using colorAvg_choose_same_le E C e hC hk1) (by positivity)
        _ = Bc := avg_const _ hsub_ne _
    · simp only [hne, ↓reduceIte, hE'.2, sub_self, abs_zero]
      have h0 : ¬ (φ < 0) := by linarith [show (0 : ℝ) ≤ (3 * k : ℝ) by positivity]
      simp only [h0, ↓reduceIte, Finset.sum_const_zero, mul_zero]; positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEstep) (by positivity)).trans ?_
  rw [avg_swap]
  have hv_bound : ∀ v ∈ V,
      (P.card : ℝ)⁻¹ * ∑ E ∈ P, (((E.filter (fun f ↦ v ∈ f)).card.choose k : ℝ) +
          (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
            ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ * ∑ e ∈ E.filter (fun e ↦ v ∈ e),
              ((otherInc E v e).card.choose k : ℝ) else 0) + Bc) ≤ B1 + B2 + Bc := fun v hv ↦ by
    simp_rw [Finset.sum_add_distrib, mul_add]; rw [avg_const P hPpos.ne']; gcongr
    · have hle := sum_powersetCard_filter_choose_le (pairsOn V) (fun f ↦ v ∈ f) m k hk1
        (by rw [card_pairsOn]; omega)
      rw [card_pairsOn, card_pairsOn_inc V v hv] at hle
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (by
        rw [← mul_assoc, inv_mul_cancel₀ hPpos.ne', one_mul])
    · have hden_sub : (0 : ℝ) < (((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (((V.card - 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast hk2
        linarith
      have hsum_le : ∑ E ∈ P, (if (E.filter (fun e ↦ v ∈ e)).Nonempty then
            ((E.filter (fun e ↦ v ∈ e)).card : ℝ)⁻¹ * ∑ e ∈ E.filter (fun e ↦ v ∈ e),
              ((otherInc E v e).card.choose k : ℝ) else 0) ≤
          ∑ _ ∈ (pairsOn V).powersetCard m, B2 := by
        rw [sum_otherInc_split V v m (fun t ↦ (t.choose k : ℝ)),
          sum_powersetCard_split_vertex V v m (fun _ _ ↦ B2)]
        refine Finset.sum_le_sum fun S hS ↦ ?_; rw [Finset.mem_powerset] at hS
        by_cases hSm : S.card ≤ m
        · by_cases hSne : S.Nonempty
          · simp only [hSm, hSne, and_self, ↓reduceIte]
            calc _ ≤ (S.card : ℝ)⁻¹ * ∑ _ ∈ S,
                    (((pairsOn (V.erase v)).powersetCard (m - S.card)).card : ℝ) * B2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ by
                    have hmem := Finset.mem_filter.mp (hS he)
                    rcases exists_other_endpoint hmem.1 hmem.2 with ⟨u, hu, he_eq⟩
                    set Jv := pairsOn (V.erase v)
                    have hJv : Jv.card = (V.card - 1).choose 2 := by
                      rw [card_pairsOn, Finset.card_erase_of_mem hv]
                    have hSu : (Jv.filter (fun f ↦ u ∈ f)).card = V.card - 2 := by
                      rw [card_pairsOn_inc (V.erase v) u hu, Finset.card_erase_of_mem hv]; omega
                    simp_rw [filter_other_eq_mem _ he_eq (Finset.mem_erase.mp hu).1]
                    refine (sum_powersetCard_filter_choose_le Jv (fun f ↦ u ∈ f) (m - S.card) k
                      hk1 (by omega)).trans ?_
                    rw [hJv, hSu]
                    exact mul_le_mul_of_nonneg_left
                      (tail_base_mono (by positivity) (Nat.sub_le m S.card) hk1 hden_sub)
                      (by positivity)) (by positivity)
              _ = ∑ _ ∈ (pairsOn (V.erase v)).powersetCard (m - S.card), B2 := by
                  rw [avg_const S (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'),
                    Finset.sum_const, nsmul_eq_mul]
          · simp only [hSm, hSne, and_false, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ ↦ by positivity
        · simp [hSm]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (avg_const P hPpos.ne' B2).le
  calc _ ≤ (V.card : ℝ)⁻¹ * ∑ _ ∈ V, (B1 + B2 + Bc) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_bound) (by positivity)
    _ = B1 + B2 + Bc := avg_const V hVpos.ne' _

end Papers.arxiv_2307_00657
